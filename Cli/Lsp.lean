module
prelude
public import Cli.Common
public import Cli.Setup
import Std.Sync.Mutex

public section
open System (FilePath)

namespace Qed.Cli.Lsp

/-! ### Minimal JSON Helpers over `Qed.Json` -/

private def jSet (j : Qed.Json) (k : String) (v : Qed.Json) : Qed.Json :=
  match j with
  | .obj ms =>
      if ms.any (·.1 == k) then .obj (ms.map fun (ek, ev) => if ek == k then (k, v) else (ek, ev))
      else .obj (ms ++ [(k, v)])
  | other => other

private def jNat? : Qed.Json → Option Nat
  | .num n => n.toInt?.bind fun i => if i >= 0 then some i.toNat else none
  | _ => none

private def jNat (n : Nat) : Qed.Json := .num ⟨Int.ofNat n, 0⟩

private def jIdKey? (j : Qed.Json) : Option String :=
  match j.get? "id" with
  | some (.num n) => n.toInt?.map (s!"n:{·}")
  | some (.str s) => some s!"s:{s}"
  | _ => none

/-! ### File URI Helpers -/

private def percentDecode (s : String) : String :=
  let rec go (acc : List Char) : List Char → String
    | '%' :: a :: b :: rest =>
        match Qed.unhexNat? a, Qed.unhexNat? b with
        | some hi, some lo => go (Char.ofNat (hi * 16 + lo) :: acc) rest
        | _, _ => go ('%' :: acc) (a :: b :: rest)
    | c :: rest => go (c :: acc) rest
    | [] => String.ofList acc.reverse
  go [] s.toList

private def percentEncodePath (s : String) : String :=
  let hex : Array Char := #['0','1','2','3','4','5','6','7','8','9','A','B','C','D','E','F']
  let bytes := s.toUTF8
  let rec go (i : Nat) (acc : String) : String :=
    if h : i < bytes.size then
      let b := bytes.get! i
      let c := Char.ofNat b.toNat
      let safe := c.isAlphanum || c == '/' || c == '-' || c == '_' || c == '.' || c == '~' || c == ':'
      let acc' := if safe then acc.push c
        else acc.push '%' |>.push hex[(b.toNat >>> 4) &&& 0xF]! |>.push hex[b.toNat &&& 0xF]!
      go (i + 1) acc'
    else acc
  go 0 ""

def uriToPath? (uri : String) : Option String :=
  if uri.startsWith "file://" then some (percentDecode (uri.drop 7).toString) else none

def pathToUri (path : String) : String := "file://" ++ percentEncodePath path

/-! ### LSP Coordinate & Semantic-Token Remapping -/

private def remapPos (toLean : Bool) (m : QedLineMap) (pos : Qed.Json) : Qed.Json :=
  match pos.natAt? "line", pos.natAt? "character" with
  | some ln, some ch =>
      let (ln', ch') := if toLean then (m.qedToLeanLine ln, m.qedToLeanCol ln ch) else (m.leanToQedLine ln, m.leanToQedCol ln ch)
      jSet (jSet pos "line" (jNat ln')) "character" (jNat ch')
  | _, _ => pos

private def remapRange (toLean : Bool) (m : QedLineMap) (rng : Qed.Json) : Qed.Json :=
  let r1 := match rng.get? "start" with | some p => jSet rng "start" (remapPos toLean m p) | none => rng
  match r1.get? "end" with | some p => jSet r1 "end" (remapPos toLean m p) | none => r1

def remapSemanticTokensData (m : QedLineMap) (data : List Qed.Json) : List Qed.Json :=
  let rec decode (prevL prevC : Nat) (acc : Array (Nat × Nat × Nat × Nat × Nat)) : List Qed.Json → Array (Nat × Nat × Nat × Nat × Nat)
    | dl :: dc :: len :: tt :: tm :: rest =>
        match jNat? dl, jNat? dc, jNat? len, jNat? tt, jNat? tm with
        | some dln, some dch, some l, some t, some md =>
            let absL := prevL + dln
            let absC := if dln == 0 then prevC + dch else dch
            let acc' := if absL < m.preLines || m.openInsertAt == some absL then acc
              else acc.push (m.leanToQedLine absL, m.leanToQedCol absL absC, l, t, md)
            decode absL absC acc' rest
        | _, _, _, _, _ => acc
    | _ => acc
  let (_, _, out) := (decode 0 0 #[] data).foldl (init := (0, 0, ([] : List Qed.Json))) fun (pL, pC, acc) (ln, ch, len, tt, md) =>
    let dL := ln - pL
    let dC := if dL == 0 then ch - pC else ch
    (ln, ch, jNat md :: jNat tt :: jNat len :: jNat dC :: jNat dL :: acc)
  out.reverse

/-! ### Instant Qed Document Symbols -/

private def mkLspRange (l0 c0 l1 c1 : Nat) : Qed.Json :=
  .obj [("start", .obj [("line", jNat l0), ("character", jNat c0)]),
        ("end", .obj [("line", jNat l1), ("character", jNat c1)])]

private def mkDocSymbol (name detail : String) (kind : Nat) (l0 c0 l1 c1 selEndCol : Nat) (children : List Qed.Json := []) : Qed.Json :=
  let base := [("name", .str name), ("detail", .str detail), ("kind", jNat kind),
    ("range", mkLspRange l0 c0 l1 c1), ("selectionRange", mkLspRange l0 c0 l0 selEndCol)]
  .obj (if children.isEmpty then base else base ++ [("children", .arr children)])

private def topDeclKind? : String → Option Nat
  | "component" | "server" | "service" | "database" | "fullstack" => some 5
  | "schema" | "enum" | "router" | "external" | "auth" | "deploy" => some 23
  | "style" | "tokens" => some 15
  | "fn" => some 12
  | "invariant" | "const" | "field" => some 14
  | _ => none

private def clauseKind? : String → Option Nat
  | "state" | "ephemeral" | "prop" | "bind" | "collection" | "session" | "key" | "port" | "route" | "table" => some 7
  | "action" | "fn" | "rpc" | "get" | "post" | "put" | "patch" | "delete" | "ws" | "channel" | "query" | "subscribe" | "view" => some 6
  | "invariant" | "policy" | "example" | "rejects" | "style" => some 14
  | _ => none

private def extractDeclPair (kw : String) (rest : List String) : String × String :=
  match kw, rest with
  | "view", _ => ("view", "view")
  | "policy", _ => ("policy", "policy")
  | _, nm :: _ => let c := takeIdentChars nm; (if c.isEmpty then kw else c, kw)
  | _, [] => (kw, kw)

def extractQedDocumentSymbols (src : String) : Qed.Json :=
  let lines := (src.splitOn "\n").toArray
  let rec go (i depth : Nat) (curTop? : Option (String × String × Nat × Nat × Nat × Nat × Array Qed.Json))
      (tops : Array Qed.Json) : Array Qed.Json :=
    let flush (t? : Option (String × String × Nat × Nat × Nat × Nat × Array Qed.Json)) (endLn : Nat) (acc : Array Qed.Json) :=
      match t? with
      | none => acc
      | some (nm, det, kind, sLn, sCol, selEnd, kids) =>
          let eLn := max sLn (if endLn > 0 then endLn - 1 else 0)
          acc.push (mkDocSymbol nm det kind sLn sCol eLn (lines[eLn]?.map (·.length) |>.getD 0) selEnd kids.toList)
    if h : i < lines.size then
      let raw := lines[i]
      let opens := (raw.splitOn "/-").length - 1
      let closes := (raw.splitOn "-/").length - 1
      if depth > 0 then go (i + 1) (depth + opens - closes) curTop? tops
      else
        let t := raw.cliTrim
        if t.isEmpty || t.startsWith "--" then go (i + 1) 0 curTop? tops
        else if t.startsWith "/-" then go (i + 1) (opens - closes) curTop? tops
        else
          let ind := raw.length - raw.trimAsciiStart.toString.length
          let toks' := match tokenizeCodeLine raw with | "private" :: r | "mut" :: r => r | r => r
          if ind == 0 then
            match toks' with
            | rawKw :: rest =>
                let kw := takeIdentChars rawKw
                match topDeclKind? kw with
                | some k =>
                    let (nm, det) := extractDeclPair kw rest
                    go (i + 1) 0 (some (nm, det, k, i, ind, raw.length, #[])) (flush curTop? i tops)
                | none => go (i + 1) 0 (if kw == "end" then none else curTop?) (if kw == "end" then flush curTop? i tops else tops)
            | [] => go (i + 1) 0 curTop? tops
          else if ind <= 4 then
            match curTop?, toks' with
            | some (tnm, tdet, tk, tsLn, tsCol, tSel, kids), rawKw :: rest =>
                let kw := takeIdentChars rawKw
                match clauseKind? kw with
                | some ck =>
                    let (cnm, cdet) := extractDeclPair kw rest
                    let kid := mkDocSymbol cnm cdet ck i ind i raw.length raw.length
                    go (i + 1) 0 (some (tnm, tdet, tk, tsLn, tsCol, tSel, kids.push kid)) tops
                | none => go (i + 1) 0 curTop? tops
            | _, _ => go (i + 1) 0 curTop? tops
          else go (i + 1) 0 curTop? tops
    else flush curTop? lines.size tops
  .arr (go 0 0 none #[]).toList

/-! ### LSP Framing over `IO.FS.Stream` -/

private partial def readExactStream (s : IO.FS.Stream) (want : Nat) (acc : ByteArray) : IO (Option ByteArray) := do
  if acc.size >= want then return some acc
  let chunk ← s.read (want - acc.size).toUSize
  if chunk.size == 0 then return none
  readExactStream s want (acc ++ chunk)

private partial def readHeadersLoop (s : IO.FS.Stream) (contentLen? : Option Nat) : IO (Option Nat) := do
  let line ← s.getLine
  if line.isEmpty then return none
  let t := line.cliTrim
  if t.isEmpty then return contentLen?
  let len' := if t.toLower.startsWith "content-length:" then (t.drop 15).toString.cliTrim.toNat? else contentLen?
  readHeadersLoop s len'

private def maxLspFrameBytes : Nat := 64 * 1024 * 1024

private def readLspFrame (s : IO.FS.Stream) : IO (Option String) := do
  let some len ← readHeadersLoop s none | return none
  if len > maxLspFrameBytes then return none
  let some bytes ← readExactStream s len ByteArray.empty | return none
  return String.fromUTF8? bytes

private def writeLspFrame (lock : Std.Mutex Unit) (s : IO.FS.Stream) (payload : String) : IO Unit := do
  let body := payload.toUTF8
  let frame := s!"Content-Length: {body.size}\r\n\r\n".toUTF8 ++ body
  lock.atomically do s.write frame; s.flush

/-! ### Stateful LSP Bridge (`qed lsp`) -/

private structure OpenQedDoc where
  qedUri   : String
  leanUri  : String
  leanPath : FilePath
  qedText  : String
  lineMap  : QedLineMap

private structure PendingReq where
  method  : String
  qedUri? : Option String

private structure BridgeState where
  rootReal  : String
  byQedUri  : Std.HashMap String OpenQedDoc := {}
  byLeanUri : Std.HashMap String String := {}
  pending   : Std.HashMap String PendingReq := {}

def qedUriToLeanTarget (rootReal qedUri : String) : Option (String × FilePath) := do
  let rawPath ← uriToPath? qedUri
  guard (rawPath.endsWith ".qed")
  let pfx := if rootReal.endsWith "/" then rootReal else rootReal ++ "/"
  guard (rawPath.startsWith pfx)
  let rel := (rawPath.drop pfx.length).toString
  guard (isSafeRelPath rel && !rel.any fun c => c.toNat < 32 || c.toNat == 127)
  let leanPath := FilePath.mk rootReal / qedSrcDir / ((rel.dropEnd 4).toString ++ ".lean")
  some (pathToUri leanPath.toString, leanPath)

private def writeStagedLspSource (rootReal : String) (lPath : FilePath) (content : String) : IO Bool := do
  let dstRoot := FilePath.mk rootReal / qedSrcDir
  let rel := relFromRoot dstRoot lPath
  if rel == lPath.toString then return false
  try
    match ← writeStagedRelFile dstRoot rel content with
    | .ok () => return true
    | .error _ => return false
  catch _ => return false

private def lookupLineMapByLeanUri (st : BridgeState) (leanUri : String) : IO (Option (String × QedLineMap)) := do
  if let some qUri := st.byLeanUri.get? leanUri then
    if let some doc := st.byQedUri.get? qUri then return some (qUri, doc.lineMap)
  match uriToPath? leanUri >>= stagedLeanToQedCandidate? with
  | some (qedCand, _) =>
      if ← (FilePath.mk qedCand).pathExists then
        let (_, lm) := translateQedSource (← IO.FS.readFile (FilePath.mk qedCand))
        return some (pathToUri qedCand, lm)
      else return none
  | none => return none

private def remapLocationLike (st : BridgeState) (loc : Qed.Json) : IO Qed.Json := do
  if let some uri := loc.strAt? "uri" then
    match ← lookupLineMapByLeanUri st uri with
    | some (qUri, lm) =>
        let l1 := jSet loc "uri" (.str qUri)
        return match l1.get? "range" with | some r => jSet l1 "range" (remapRange false lm r) | none => l1
    | none => return loc
  else if let some uri := loc.strAt? "targetUri" then
    match ← lookupLineMapByLeanUri st uri with
    | some (qUri, lm) =>
        let l1 := jSet loc "targetUri" (.str qUri)
        let l2 := match l1.get? "targetRange" with | some r => jSet l1 "targetRange" (remapRange false lm r) | none => l1
        return match l2.get? "targetSelectionRange" with | some r => jSet l2 "targetSelectionRange" (remapRange false lm r) | none => l2
    | none => return loc
  else return loc

private def remapLocResult (st : BridgeState) (res : Qed.Json) : IO Qed.Json := do
  match res with | .arr xs => return .arr (← xs.mapM (remapLocationLike st)) | .obj _ => remapLocationLike st res | other => return other

private def cleanHoverText (s : String) : String :=
  ((s.replace "_qed_s." "").replace "Qed.Field " "").replace "Qed.Ensured " ""

private def cleanHoverContents (v : Qed.Json) : Qed.Json :=
  match v with
  | .str s => .str (cleanHoverText s)
  | .obj _ => match v.strAt? "value" with | some s => jSet v "value" (.str (cleanHoverText s)) | none => v
  | .arr xs => .arr (xs.map cleanHoverContents)
  | other => other

private def remapTextEdit (lm : QedLineMap) (te : Qed.Json) : Qed.Json :=
  match te.get? "range" with | some r => jSet te "range" (remapRange false lm r) | none => te

private def remapCompletionItem (lm : QedLineMap) (item : Qed.Json) : Qed.Json :=
  let i1 := match item.get? "textEdit" with | some te => jSet item "textEdit" (remapTextEdit lm te) | none => item
  match i1.get? "additionalTextEdits" with
  | some (.arr es) => jSet i1 "additionalTextEdits" (.arr (es.map (remapTextEdit lm)))
  | _ => i1

private def forceFullSyncCapabilities (msg : Qed.Json) : Qed.Json :=
  match msg.get? "result" with
  | some res =>
      let caps := (res.get? "capabilities").getD (.obj [])
      let syncObj := match caps.get? "textDocumentSync" with
        | some (.obj ms) => jSet (.obj ms) "change" (jNat 1)
        | _ => .obj [("openClose", .bool true), ("change", jNat 1), ("save", .bool true)]
      jSet msg "result" (jSet res "capabilities" (jSet (jSet caps "textDocumentSync" syncObj) "documentSymbolProvider" (.bool true)))
  | none => msg

private def withLeanDocUri (params : Qed.Json) (leanUri : String) : Qed.Json :=
  jSet params "textDocument" (jSet ((params.get? "textDocument").getD (.obj [])) "uri" (.str leanUri))

private def handleClientMsg (stateM : Std.Mutex BridgeState) (clientOutLock : Std.Mutex Unit)
    (clientOut : IO.FS.Stream) (raw : String) : IO (Option String × Bool) := do
  let .ok msg := Qed.Json.parse raw | return (some raw, false)
  let method := (msg.strAt? "method").getD ""
  let isExit := method == "exit"
  let params := (msg.get? "params").getD (.obj [])
  let tdUri? := (params.get? "textDocument").bind (·.strAt? "uri")
  if let some idKey := jIdKey? msg then
    if method == "textDocument/documentSymbol" then
      if let some qUri := tdUri? then
        let doc? ← stateM.atomically do return (← get).byQedUri.get? qUri
        if let some doc := doc? then
          let resp : Qed.Json := .obj [("jsonrpc", .str "2.0"), ("id", (msg.get? "id").getD .null),
            ("result", extractQedDocumentSymbols doc.qedText)]
          writeLspFrame clientOutLock clientOut (Qed.Json.render resp)
          return (none, false)
    stateM.atomically do modify fun st => { st with pending := st.pending.insert idKey { method, qedUri? := tdUri? } }
  if method == "textDocument/didOpen" then
    let some td := params.get? "textDocument" | return (some raw, isExit)
    let some qUri := td.strAt? "uri" | return (some raw, isExit)
    let some text := td.strAt? "text" | return (some raw, isExit)
    let rootReal ← stateM.atomically do return (← get).rootReal
    let some (lUri, lPath) := qedUriToLeanTarget rootReal qUri | return (some raw, isExit)
    let (leanSrc, lmap) := translateQedSource text
    if !(← writeStagedLspSource rootReal lPath leanSrc) then return (some raw, isExit)
    stateM.atomically do
      modify fun st =>
        { st with
          byQedUri := st.byQedUri.insert qUri { qedUri := qUri, leanUri := lUri, leanPath := lPath, qedText := text, lineMap := lmap },
          byLeanUri := st.byLeanUri.insert lUri qUri }
    let td' := jSet (jSet (jSet td "uri" (.str lUri)) "languageId" (.str "lean4")) "text" (.str leanSrc)
    return (some (Qed.Json.render (jSet msg "params" (jSet params "textDocument" td'))), isExit)
  else if method == "textDocument/didChange" then
    let some qUri := tdUri? | return (some raw, isExit)
    let some doc ← stateM.atomically (do return (← get).byQedUri.get? qUri) | return (some raw, isExit)
    let some newText := (params.arrAt "contentChanges").head?.bind (·.strAt? "text") | return (some raw, isExit)
    let (leanSrc, lmap) := translateQedSource newText
    stateM.atomically do modify fun st => { st with byQedUri := st.byQedUri.insert qUri { doc with qedText := newText, lineMap := lmap } }
    let p' := jSet (withLeanDocUri params doc.leanUri) "contentChanges" (.arr [.obj [("text", .str leanSrc)]])
    return (some (Qed.Json.render (jSet msg "params" p')), isExit)
  else if method == "textDocument/didSave" then
    let some qUri := tdUri? | return (some raw, isExit)
    let some doc ← stateM.atomically (do return (← get).byQedUri.get? qUri) | return (some raw, isExit)
    let rootReal ← stateM.atomically do return (← get).rootReal
    let (leanSrc, _) := translateQedSource doc.qedText
    discard <| writeStagedLspSource rootReal doc.leanPath leanSrc
    let p0 := withLeanDocUri params doc.leanUri
    let p' := match p0.get? "text" with | some _ => jSet p0 "text" (.str leanSrc) | none => p0
    return (some (Qed.Json.render (jSet msg "params" p')), isExit)
  else if method == "textDocument/didClose" then
    let some qUri := tdUri? | return (some raw, isExit)
    let doc? ← stateM.atomically do
      let st ← get
      match st.byQedUri.get? qUri with
      | some doc => set { st with byQedUri := st.byQedUri.erase qUri, byLeanUri := st.byLeanUri.erase doc.leanUri }; return some doc
      | none => return none
    let some doc := doc? | return (some raw, isExit)
    return (some (Qed.Json.render (jSet msg "params" (withLeanDocUri params doc.leanUri))), isExit)
  else if let some qUri := tdUri? then
    let some doc ← stateM.atomically (do return (← get).byQedUri.get? qUri) | return (some raw, isExit)
    let p1 := withLeanDocUri params doc.leanUri
    let p2 := match p1.get? "position" with | some pos => jSet p1 "position" (remapPos true doc.lineMap pos) | none => p1
    let p3 := match p2.get? "range" with | some rng => jSet p2 "range" (remapRange true doc.lineMap rng) | none => p2
    return (some (Qed.Json.render (jSet msg "params" p3)), isExit)
  else return (some raw, isExit)

private def handleServerMsg (stateM : Std.Mutex BridgeState) (raw : String) : IO String := do
  let .ok msg := Qed.Json.parse raw | return raw
  let method := (msg.strAt? "method").getD ""
  if method == "textDocument/publishDiagnostics" then
    let some params := msg.get? "params" | return raw
    let some lUri := params.strAt? "uri" | return raw
    let st ← stateM.atomically get
    let some (qUri, lm) ← lookupLineMapByLeanUri st lUri | return raw
    let remapped ← (params.arrAt "diagnostics").filterMapM fun d => do
      if (d.strAt? "message").any isNoisyPlumbingMsg then return none
      let d1 := match d.get? "range" with | some r => jSet d "range" (remapRange false lm r) | none => d
      let d1 ← match d1.strAt? "message" with
        | some m => match ← unrootedQedHint? m with
            | some hint => pure (jSet d1 "message" (.str (m ++ "\n\n" ++ hint)))
            | none => pure d1
        | none => pure d1
      let d2 ← match d1.get? "relatedInformation" with
        | some (.arr ris) => do
            let ris' ← ris.mapM fun ri => do
              match ri.get? "location" with
              | some loc => return jSet ri "location" (← remapLocationLike st loc)
              | none => return ri
            return jSet d1 "relatedInformation" (.arr ris')
        | _ => pure d1
      return some d2
    return Qed.Json.render (jSet msg "params" (jSet (jSet params "uri" (.str qUri)) "diagnostics" (.arr remapped)))
  if let some idKey := jIdKey? msg then
    let (req?, st) ← stateM.atomically do
      let s ← get
      match s.pending.get? idKey with
      | some r => set { s with pending := s.pending.erase idKey }; return (some r, s)
      | none => return (none, s)
    let some req := req? | return raw
    if req.method == "initialize" then return Qed.Json.render (forceFullSyncCapabilities msg)
    let some res := msg.get? "result" | return raw
    if res matches .null then return raw
    let doc? := req.qedUri?.bind st.byQedUri.get?
    let res' ← match req.method with
      | "textDocument/hover" =>
          let r1 := match doc?, res.get? "range" with
            | some doc, some rng => jSet res "range" (remapRange false doc.lineMap rng)
            | _, _ => res
          pure (match r1.get? "contents" with | some c => jSet r1 "contents" (cleanHoverContents c) | none => r1)
      | "textDocument/definition" | "textDocument/declaration" | "textDocument/typeDefinition" | "textDocument/references" =>
          remapLocResult st res
      | "textDocument/semanticTokens/full" | "textDocument/semanticTokens/range" =>
          match doc?, res.get? "data" with
          | some doc, some (.arr arr) => pure (jSet res "data" (.arr (remapSemanticTokensData doc.lineMap arr)))
          | _, _ => pure res
      | "textDocument/completion" =>
          match doc? with
          | none => pure res
          | some doc =>
              match res with
              | .arr items => pure (.arr (items.map (remapCompletionItem doc.lineMap)))
              | .obj _ => match res.get? "items" with
                  | some (.arr items) => pure (jSet res "items" (.arr (items.map (remapCompletionItem doc.lineMap))))
                  | _ => pure res
              | other => pure other
      | _ => pure res
    return Qed.Json.render (jSet msg "result" res')
  return raw

private partial def pumpClientToServer (stateM : Std.Mutex BridgeState) (clientIn srvOut clientOut : IO.FS.Stream)
    (srvLock clientLock : Std.Mutex Unit) : IO Unit := do
  match ← readLspFrame clientIn with
  | none => return ()
  | some raw =>
      let (outMsg?, isExit) ← handleClientMsg stateM clientLock clientOut raw
      if let some outMsg := outMsg? then writeLspFrame srvLock srvOut outMsg
      if isExit then return ()
      pumpClientToServer stateM clientIn srvOut clientOut srvLock clientLock

private partial def pumpServerToClient (stateM : Std.Mutex BridgeState) (srvIn clientOut : IO.FS.Stream)
    (clientLock : Std.Mutex Unit) : IO Unit := do
  match ← readLspFrame srvIn with
  | none => return ()
  | some raw =>
      writeLspFrame clientLock clientOut (← handleServerMsg stateM raw)
      pumpServerToClient stateM srvIn clientOut clientLock

@[noinline] private def runClientPump (stateM : Std.Mutex BridgeState) (clientIn : IO.FS.Stream)
    (srvStdin : IO.FS.Handle) (clientOut : IO.FS.Stream) (srvLock clientLock : Std.Mutex Unit) : IO Unit :=
  pumpClientToServer stateM clientIn (IO.FS.Stream.ofHandle srvStdin) clientOut srvLock clientLock

@[noinline] def cmdLsp : IO UInt32 := do
  if !(← ensureProjectSdkLink) then return 1
  syncQedSources
  let rootReal := (← realPath? ".").map FilePath.toString |>.getD "."
  let child0 ← IO.Process.spawn {
    cmd := "lake", args := #["serve"], env := ← withMimallocDefaults,
    stdin := .piped, stdout := .piped, stderr := .inherit }
  let (srvStdin, child) ← child0.takeStdin
  let clientIn ← IO.getStdin
  let clientOut ← IO.getStdout
  let stateM ← Std.Mutex.new { rootReal : BridgeState }
  let clientLock ← Std.Mutex.new ()
  let srvLock ← Std.Mutex.new ()
  let tSrv ← IO.asTask (prio := .dedicated) (pumpServerToClient stateM (IO.FS.Stream.ofHandle child.stdout) clientOut clientLock)
  try
    runClientPump stateM clientIn srvStdin clientOut srvLock clientLock
  finally
    discard <| IO.wait tSrv
  child.wait

end Qed.Cli.Lsp
end
