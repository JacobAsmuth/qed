module
prelude
public import Qed.Server.Prim
public import Qed.Server.Http
public import Qed.Server.Net
public import Qed.Server.Db.PgWire
public import Qed.Proto.Lawful
public import Qed.Json.Lawful
public import Init.System.Platform
public import Init.Data.Range
import Std.Sync.Mutex

public section
open System (FilePath)
open Qed.Server Qed.Server.Http

namespace QedTests.Native
instance {ε α : Type} [BEq ε] [BEq α] : BEq (Except ε α) where beq | .ok a, .ok b => a == b | .error e, .error f => e == f | _, _ => false
instance : BEq ByteArray where beq a b := a.data == b.data
instance : Repr ByteArray where reprPrec b _ := s!"ByteArray({b.size} bytes)"

structure TestChecker where (name : String) (state : IO.Ref (Nat × Nat)) (startMs : Nat)
class ErrMsg (ε : Type) where errMsg : ε → String
instance : ErrMsg String where errMsg := id
instance : ErrMsg ApiError where errMsg := ApiError.message

def fmtDurationMs (ms : Nat) : String :=
  if ms < 1000 then s!"{ms}ms" else s!"{ms / 1000}.{(ms % 1000) / 100}s"

private initialize timingEnabledRef : IO.Ref Bool ← IO.mkRef false
def setTimingEnabled (b : Bool) : IO Unit := timingEnabledRef.set b

def logTiming (tag : String) (t0 : Nat) : IO Unit := do
  if ← timingEnabledRef.get then
    let dt := (← IO.monoMsNow) - t0
    IO.println s!"    [timing] {tag}: {fmtDurationMs dt}"
    (← IO.getStdout).flush

def mkChecker (name : String) : IO TestChecker := return { name, state := ← IO.mkRef (0, 0), startMs := ← IO.monoMsNow }
def hasAll (s : String) (xs : List String) : Bool := xs.all (s.contains ·)
@[noinline, nospecialize] def forList {α : Type} (xs : List α) (f : α → IO Unit) : IO Unit := xs.forM f
def TestChecker.check (c : TestChecker) (label : String) (ok : Bool) (detail : String := "") : IO Unit := do
  c.state.modify fun (p, f) => if ok then (p + 1, f) else (p, f + 1)
  if !ok then IO.eprintln s!"  FAIL  {label}{if detail.isEmpty then "" else s!": {detail}"}"
@[noinline] def TestChecker.checkAll (c : TestChecker) (cases : List (String × Bool)) : IO Unit := cases.forM fun (lbl, ok) => c.check lbl ok
@[noinline, nospecialize] def TestChecker.checkEq {α : Type} [BEq α] [Repr α] (c : TestChecker) (label : String) (got want : α) : IO Unit := c.check label (got == want) s!"got {reprStr got}, want {reprStr want}"
@[noinline, nospecialize] def TestChecker.expectOk {ε α : Type} [ErrMsg ε] (c : TestChecker) (label : String) (res : Except ε α) (k : α → IO Unit) : IO Unit := match res with | .ok v => k v | .error e => c.check label false (ErrMsg.errMsg e)
@[noinline, nospecialize] def TestChecker.checkOkBy {ε α β : Type} [ErrMsg ε] [BEq β] [Repr β] (c : TestChecker) (label : String) (res : Except ε α) (f : α → β) (want : β) : IO Unit := c.expectOk label res fun v => c.checkEq label (f v) want
@[noinline, nospecialize] def TestChecker.checkErrCode {α : Type} (c : TestChecker) (label : String) (res : Except ApiError α) (wantCode : Nat) (wantMsg? : Option String := none) : IO Unit :=
  match res with | .error e => if let some m := wantMsg? then c.checkEq label (e.code, e.message) (wantCode, m) else c.checkEq label e.code wantCode | .ok _ => c.check label false s!"expected ApiError {wantCode}, got ok"
@[noinline, nospecialize] def TestChecker.checkErrContains {ε α : Type} [ErrMsg ε] (c : TestChecker) (label : String) (res : Except ε α) (sub : String) : IO Unit :=
  match res with | .error e => let m := ErrMsg.errMsg e; c.check label (m.contains sub) m | .ok _ => c.check label false s!"expected error containing `{sub}`, got ok"
def TestChecker.finish (c : TestChecker) : IO Bool := do
  let dt := fmtDurationMs ((← IO.monoMsNow) - c.startMs)
  let (p, f) ← c.state.get
  if f == 0 then
    IO.println s!"  ✓ {c.name} ({p}, {dt})"; (← IO.getStdout).flush; return true
  IO.eprintln s!"  ✗ {c.name}: {f} failed ({p} passed, {dt})"; (← IO.getStderr).flush; return false

@[noinline, nospecialize] def decodeJson (α : Type) [Qed.FromJson α] (s : String) : Except String α := Qed.Json.parse s >>= Qed.fromJson
@[noinline, nospecialize] def jsonRt {α : Type} [Qed.ToJson α] [Qed.FromJson α] [BEq α] (x : α) : Bool := decodeJson α (Qed.toJson x).render == .ok x
@[noinline, nospecialize] def badJson (α : Type) [Qed.FromJson α] (s : String) : Bool := !(decodeJson α s).isOk

def runCmd (cmd : String) (args : Array String) (cwd : Option FilePath := none) (env : Array (String × Option String) := #[]) : IO (UInt32 × String × String) := do
  let o ← IO.Process.output { cmd, args, cwd, env }; return (o.exitCode, o.stdout, o.stderr)
@[noinline] def TestChecker.expectCmdOk (c : TestChecker) (label : String)
    (res : UInt32 × String × String) (k : String → IO Unit := fun _ => pure ()) : IO Unit := do
  let (code, out, err) := res
  if code == 0 then k out
  else c.check label false s!"exit {code}: {(out ++ err).trimAscii}"
private def buildBinPath (name : String) : IO String := return ((← IO.currentDir) / ".lake" / "build" / "bin" / name).toString
def qedBinPath : IO String := buildBinPath "qed"
def qedjsBinPath : IO String := buildBinPath "qedjs"
def getLeanPath : IO String := do
  if let some lp ← IO.getEnv "LEAN_PATH" then if !lp.isEmpty then return lp
  let (code, out, _) ← runCmd "lake" #["env", "printenv", "LEAN_PATH"]; return if code == 0 then out.trimAscii.toString else ""
def compileTempLeanMod (dir : FilePath) (modName src baseLp : String) : IO (UInt32 × String) := do
  IO.FS.createDirAll dir
  let (pCode, pOut, _) ← runCmd "lean" #["--print-prefix"]
  let leanBin := let p := pOut.trimAscii.toString; if pCode == 0 && !p.isEmpty then s!"{p}/bin/lean" else "lean"
  let shExt := if System.Platform.isOSX then "dylib" else "so"
  let libDir := (← IO.currentDir) / ".lake" / "build" / "lib"
  let mut pluginArgs : Array String := #[]
  let rtSh := libDir / s!"libqed_QedRuntime.{shExt}"
  let elabSh := libDir / s!"libqed_QedElab.{shExt}"
  if ← rtSh.pathExists then pluginArgs := pluginArgs.push s!"--load-dynlib={rtSh}"
  if ← elabSh.pathExists then pluginArgs := pluginArgs.push s!"--plugin={elabSh}"
  let fPath := (dir / s!"{modName}.lean").toString
  IO.FS.writeFile fPath src
  let (code, out, err) ← runCmd leanBin (pluginArgs ++ #["-R", dir.toString, "-o", (dir / s!"{modName}.olean").toString, fPath])
    (cwd := some dir) (env := #[("LEAN_PATH", some s!"{dir}:{baseLp}")])
  return (code, out ++ err)
private def buildDevApp (webRoot : String) : IO (Option String) := do
  let t0 ← IO.monoMsNow
  let cwd ← IO.currentDir; let outDir := (cwd / ".qed" / "test" / webRoot).toString
  let (code, out, err) ← runCmd (← qedBinPath) #["build", "--dev", "--no-verify", "--prebuilt", "--out", outDir, "--mod", webRoot] (cwd := some cwd)
    (env := #[("QED_HOME", some cwd.toString)])
  logTiming s!"buildDevApp({webRoot})" t0
  if code != 0 then IO.eprintln s!"buildDevApp({webRoot}) failed (exit {code}):\n{out}\n{err}"; return none
  return some outDir
def withDevApp (c : TestChecker) (webRoot : String) (k : String → IO Unit) : IO Unit := do
  match ← buildDevApp webRoot with | some dir => k dir | none => c.check s!"buildDevApp {webRoot}" false
def checkLeakGate (c : TestChecker) (modName : String) (decls : Array String) : IO Unit := do
  let (cwd, qedjs, lp) := (← IO.currentDir, ← qedjsBinPath, ← getLeanPath)
  let (code, out, err) ← runCmd qedjs (#["--check-leak-each", modName, "--"] ++ decls) (cwd := some cwd) (env := #[("LEAN_PATH", some lp)])
  let rows := (out.splitOn "\n").filterMap fun l => match l.splitOn "\t" with | st :: d :: rest => some (d, st, "\t".intercalate rest) | _ => none
  decls.forM fun decl =>
    match rows.find? (·.1 == decl) with
    | some (_, st, msg) => c.check s!"leak gate blocks {decl}" (code == 0 && st == "PASS" && msg.contains "client bundle leak gate") s!"exit={code}, status={st}, out={msg.take 160}"
    | none => c.check s!"leak gate blocks {decl}" false s!"exit={code}, missing result line: {(out ++ err).take 160}"
def emitTsClientForTest (outPath mod : String) (serverName? : Option String := none) : IO (UInt32 × String × String) := do
  let lp ← getLeanPath
  let args := #["--emit-ts-client", outPath, mod] ++ (serverName?.elim #[] fun s => #["--server", s])
  runCmd (← qedjsBinPath) args (env := #[("LEAN_PATH", some lp)])

private def signHmac (secret payload : String) : IO String := return s!"{payload}.{Qed.Proto.encodeHex (← Prim.hmacSha256 secret.toUTF8 payload.toUTF8)}"
def signLegacySessionToken (secret userId : String) : IO String := signHmac secret userId
def signExpiringSessionToken (secret userId : String) (expSec : Nat) : IO String := signHmac secret s!"v1.{expSec}.{userId}"
def signSessionToken (secret userId : String) : IO String := do signExpiringSessionToken secret userId ((← Prim.nowMs).toNat / 1000 + 3600)
def utf8Str (b : ByteArray) : String := (String.fromUTF8? b).getD ""
def dropChars (s : String) (n : Nat := 1) : String := String.ofList (s.toList.drop n)
def getHeader? (hdrs : Array (String × String)) (name : String) : Option String := let w := name.toLower; (hdrs.find? (·.1.toLower == w)).map Prod.snd
def jsonResp (st : Nat := 200) (j : Qed.Json := .obj []) : Nat × String × ByteArray := (st, "application/json", (Qed.Json.render j).toUTF8)
def jsonStrResp (st : Nat) (s : String) : Nat × String × ByteArray := (st, "application/json", s.toUTF8)
def txtResp (st : Nat) (s : String) : Nat × String × ByteArray := (st, "text/plain", s.toUTF8)
def jsonErrResp (st : Nat) (msg : String) : Nat × String × ByteArray := jsonResp st (.obj [("error", .str msg)])
def splitPathQuery (target : String) : String × String := match target.splitOn "?" with | [] => ("/", "") | [p] => (p, "") | p :: qs => (p, String.intercalate "?" qs)

private def readSocketUntilLoop (handle : UInt64) (done : ByteArray → Bool) (chunkSize : UInt32) : Nat → ByteArray → IO (Option ByteArray)
  | 0, b => pure (if done b then some b else none)
  | fuel + 1, b => do
      if done b then return some b
      match ← Prim.outboundReadSome handle chunkSize with
      | .ok c => if c.size == 0 then return none else readSocketUntilLoop handle done chunkSize fuel (b ++ c)
      | .error _ => return none
private def readSocketUntil (handle : UInt64) (buf : ByteArray) (done : ByteArray → Bool) (maxReads : Nat := 10000) (chunkSize : UInt32 := 16384) : IO (Option ByteArray) :=
  readSocketUntilLoop handle done chunkSize maxReads buf
def readHeadUntilCrlfCrlf (handle : UInt64) (maxReads : Nat := 64) : IO (Option (ByteArray × Nat)) := do
  return (← readSocketUntil handle ByteArray.empty (fun b => (Net.findCrlfCrlf b).isSome) maxReads).bind fun b => (Net.findCrlfCrlf b).map (b, ·)
def readExact (handle : UInt64) (buf : ByteArray) (n : Nat) : IO (Option ByteArray) := readSocketUntil handle buf (·.size >= n)
private def readAllSocketLoop (handle : UInt64) : Nat → ByteArray → IO ByteArray
  | 0, acc => pure acc
  | fuel + 1, acc => do
      match ← Prim.outboundReadSome handle 65536 with
      | .ok c => if c.size == 0 then return acc else readAllSocketLoop handle fuel (acc ++ c)
      | .error _ => return acc
private def readAllSocket (handle : UInt64) : IO ByteArray := readAllSocketLoop handle 100000 ByteArray.empty
def rawTcpReq (port : UInt16) (rawReq : ByteArray) : IO (Except String ByteArray) := do
  match ← Prim.outboundAcquire 0 "127.0.0.1" port 0 (fun _ => false) with
  | .error e => return .error e
  | .ok (hNat, _) =>
      let h := hNat.toUInt64
      let res ← match ← Prim.outboundWriteAll h rawReq with | .error e => pure (.error e) | .ok () => pure (.ok (← readAllSocket h))
      Prim.outboundRelease h 0; return res

structure HttpResp where (status : Nat) (headers : Array (String × String)) (body : ByteArray)
def HttpResp.header? (r : HttpResp) (name : String) : Option String := getHeader? r.headers name
def HttpResp.bodyStr (r : HttpResp) : String := utf8Str r.body
def HttpResp.cookies (r : HttpResp) : List String := r.headers.foldl (init := []) fun acc (k, v) => if k.toLower == "set-cookie" then acc ++ [v] else acc
def HttpResp.cookie? (r : HttpResp) (name : String) : Option String := r.cookies.findSome? fun sc => let p := ((sc.splitOn ";").headD "").trimAscii.toString; if p.startsWith (name ++ "=") then some p else none
def HttpResp.checkCookieFlag (r : HttpResp) (c : TestChecker) (label : String) (substrs : List String) : IO Unit := c.check label (r.cookies.any fun s => hasAll s substrs) ((r.header? "set-cookie").getD "")
def HttpResp.checkDefaultCsp (r : HttpResp) (c : TestChecker) (label : String) : IO Unit := let csp := (r.header? "content-security-policy").getD ""; c.check label (hasAll csp ["default-src 'self'", "script-src 'self'", "object-src 'none'", "base-uri 'none'", "form-action 'self'", "require-trusted-types-for 'script'"]) csp
def HttpResp.check (r : HttpResp) (c : TestChecker) (label : String) (status? : Option Nat := none) (headers : List (String × Option String) := [])
    (bodyEq? : Option String := none) (contains : List String := []) (notContains : List String := []) : IO Unit := do
  if let some st := status? then c.checkEq s!"{label} status {st}" r.status st
  headers.forM fun (k, want) => c.checkEq s!"{label} header {k}" (r.header? k) want
  if let some b := bodyEq? then c.checkEq s!"{label} body" r.bodyStr b
  contains.forM fun sub => c.check s!"{label} contains {sub}" (r.bodyStr.contains sub) r.bodyStr
  notContains.forM fun sub => c.check s!"{label} omits {sub}" (!r.bodyStr.contains sub) r.bodyStr

def parseHttpResp (raw : ByteArray) : Except String HttpResp := do
  let some hdrEnd := Net.findCrlfCrlf raw | .error "missing CRLFCRLF in HTTP response"
  let head ← Net.parseHttpResponseHead (raw.extract 0 hdrEnd)
  return { status := head.status, headers := head.headers, body := raw.extract (hdrEnd + 4) raw.size }
def formatRawHttpReq (port : UInt16) (method path : String) (headers : Array (String × String) := #[]) (body : ByteArray := ByteArray.empty)
    (httpVer : String := "HTTP/1.1") (close : Bool := false) (includeHost : Bool := true) : ByteArray :=
  let hostHdr := if includeHost then s!"Host: 127.0.0.1:{port}\r\n" else ""
  let cl := if body.size > 0 || method == "POST" then s!"Content-Length: {body.size}\r\n" else ""
  let connHdr := if close then "Connection: close\r\n" else ""
  let hdrStr := headers.foldl (init := "") fun acc (k, v) => acc ++ s!"{k}: {v}\r\n"
  s!"{method} {path} {httpVer}\r\n{hostHdr}{connHdr}{cl}{hdrStr}\r\n".toUTF8 ++ body
def rpcHeaders (tok? : Option String := none) (extraHdrs : Array (String × String) := #[]) : Array (String × String) :=
  #[("Content-Type", "application/x-protobuf")] ++ (tok?.map (fun t => #[("Authorization", s!"Bearer {t}")]) |>.getD #[]) ++ extraHdrs
def httpReq (port : UInt16) (method path : String) (headers : Array (String × String) := #[]) (body : ByteArray := ByteArray.empty) : IO (Except String HttpResp) := do
  return (← rawTcpReq port (formatRawHttpReq port method path headers body (close := true))).bind parseHttpResp
def httpRpc (port : UInt16) (srv fn : String) (body : ByteArray := ByteArray.empty) (tok? : Option String := none) (extraHdrs : Array (String × String) := #[]) : IO (Except String HttpResp) :=
  httpReq port "POST" s!"/_qed/rpc/{srv}/{fn}" (rpcHeaders tok? extraHdrs) body

structure KeepAliveConn where (handle : UInt64) (bufRef : IO.Ref ByteArray)
def KeepAliveConn.connect (port : UInt16) : IO (Except String KeepAliveConn) := do
  match ← Prim.outboundAcquire 0 "127.0.0.1" port 0 (fun _ => false) with
  | .error e => return .error e
  | .ok (hNat, _) => return .ok { handle := hNat.toUInt64, bufRef := ← IO.mkRef ByteArray.empty }
def KeepAliveConn.close (k : KeepAliveConn) : IO Unit := Prim.outboundRelease k.handle 0
def KeepAliveConn.writeRaw (k : KeepAliveConn) (bs : ByteArray) : IO (Except String Unit) := Prim.outboundWriteAll k.handle bs
def KeepAliveConn.writeChunks (k : KeepAliveConn) (chunks : List ByteArray) (delayMs : UInt32 := 2) : IO (Except String Unit) :=
  let rec go : List ByteArray → IO (Except String Unit)
    | [] => pure (.ok ())
    | [last] => Prim.outboundWriteAll k.handle last
    | c :: rest => do
        match ← Prim.outboundWriteAll k.handle c with
        | .error e => return .error e
        | .ok () => do if delayMs > 0 then IO.sleep delayMs
                       go rest
  go chunks
def KeepAliveConn.readResp (k : KeepAliveConn) (headOnly : Bool := false) : IO (Except String HttpResp) := do
  let buf0 ← k.bufRef.get
  let some buf ← readSocketUntil k.handle buf0 (fun b => (Net.findCrlfCrlf b).isSome) 64 | return .error "truncated HTTP response headers"
  let some hdrEnd := Net.findCrlfCrlf buf | return .error "missing CRLFCRLF in HTTP response"
  match Net.parseHttpResponseHead (buf.extract 0 hdrEnd) with
  | .error e => return .error e
  | .ok head =>
      let afterHdr := buf.extract (hdrEnd + 4) buf.size
      if headOnly || head.status == 204 || head.status == 304 then
        k.bufRef.set afterHdr
        return .ok { status := head.status, headers := head.headers, body := ByteArray.empty }
      else if let some cl := head.contentLen then
        match ← readExact k.handle afterHdr cl with
        | none => return .error s!"truncated HTTP response body (wanted {cl} bytes)"
        | some full =>
            k.bufRef.set (full.extract cl full.size)
            return .ok { status := head.status, headers := head.headers, body := full.extract 0 cl }
      else
        let body ← readAllSocketLoop k.handle 100000 afterHdr
        k.bufRef.set ByteArray.empty
        return .ok { status := head.status, headers := head.headers, body }
def KeepAliveConn.req (k : KeepAliveConn) (port : UInt16) (method path : String) (headers : Array (String × String) := #[]) (body : ByteArray := ByteArray.empty)
    (httpVer : String := "HTTP/1.1") (close : Bool := false) (includeHost : Bool := true) : IO (Except String HttpResp) := do
  match ← k.writeRaw (formatRawHttpReq port method path headers body httpVer close includeHost) with
  | .error e => return .error e
  | .ok () => k.readResp (headOnly := method == "HEAD")
def KeepAliveConn.rpc (k : KeepAliveConn) (port : UInt16) (srv fn : String) (body : ByteArray := ByteArray.empty) (tok? : Option String := none) (extraHdrs : Array (String × String) := #[]) : IO (Except String HttpResp) :=
  k.req port "POST" s!"/_qed/rpc/{srv}/{fn}" (rpcHeaders tok? extraHdrs) body
def waitUntil (maxTries : Nat) (delayMs : UInt32) (pred : IO Bool) : IO Bool :=
  let rec go : Nat → IO Bool
    | 0 => pure false
    | n + 1 => do if ← pred then return true else IO.sleep delayMs; go n
  go maxTries
def KeepAliveConn.waitClosed (k : KeepAliveConn) (maxTries : Nat := 25) : IO Bool := do
  if !(← k.bufRef.get).isEmpty then return false
  waitUntil maxTries 5 do
    if !(← Prim.outboundIsAlive k.handle) then
      return match ← Prim.outboundReadSome k.handle 1 with | .ok b => b.isEmpty | .error _ => true
    return false
@[noinline, nospecialize] def withKeepAliveConn (c : TestChecker) (label : String) (port : UInt16) (f : KeepAliveConn → IO Unit) : IO Unit := do
  c.expectOk label (← KeepAliveConn.connect port) fun conn => try f conn finally conn.close

def TestChecker.checkStatus (c : TestChecker) (label : String) (res : Except String HttpResp) (want : Nat) : IO Unit := c.expectOk label res fun r => c.checkEq label r.status want
def TestChecker.checkStatusAll (c : TestChecker) (cases : List (String × IO (Except String HttpResp) × Nat)) : IO Unit := cases.forM fun (lbl, act, want) => do c.checkStatus lbl (← act) want
def TestChecker.checkHttp (c : TestChecker) (label : String) (res : Except String HttpResp) (status? : Option Nat := some 200) (headers : List (String × Option String) := [])
    (bodyEq? : Option String := none) (contains : List String := []) (notContains : List String := []) (extra : HttpResp → IO Unit := fun _ => pure ()) : IO Unit :=
  c.expectOk label res fun r => do r.check c label status? headers bodyEq? contains notContains; extra r
def TestChecker.checkRawStatus (c : TestChecker) (port : UInt16) (label : String) (raw : ByteArray) (wantStatus : Nat) : IO Unit := do
  let want := s!"HTTP/1.1 {wantStatus} "
  c.expectOk label (← rawTcpReq port raw) fun resp => let s := utf8Str resp; c.check label (s.startsWith want) (s.take 80).toString
def TestChecker.checkRaw400 (c : TestChecker) (port : UInt16) (label raw : String) : IO Unit :=
  c.checkRawStatus port label raw.toUTF8 400
def TestChecker.checkRawNoLeak (c : TestChecker) (port : UInt16) (label reqPath forbidden : String) : IO Unit := do
  c.expectOk label (← rawTcpReq port s!"GET {reqPath} HTTP/1.1\r\nHost: 127.0.0.1:{port}\r\nConnection: close\r\n\r\n".toUTF8) fun resp => let s := utf8Str resp; c.check label (!s.contains forbidden) s
def TestChecker.checkCliCases (c : TestChecker) (run : Array String → IO (UInt32 × String)) (cases : List (String × Array String × Bool × List String × List String))
    (parallel : Bool := false) (maxConcurrency : Nat := 4) : IO Unit := do
  let verify (lbl : String) (rc : UInt32) (out : String) (wantOk : Bool) (has omits : List String) := c.check lbl ((rc == 0) == wantOk && hasAll out has && omits.all (!out.contains ·)) out
  let effConc := if System.Platform.isOSX then 1 else maxConcurrency
  if parallel && effConc > 1 then
    let rec go : Nat → List (String × Array String × Bool × List String × List String) → IO Unit
      | 0, _ | _, [] => pure ()
      | fuel + 1, rem => do
          let batch := rem.take effConc
          let ts ← batch.mapM fun (lbl, args, wantOk, has, omits) => return (lbl, wantOk, has, omits, ← IO.asTask (prio := .dedicated) (run args))
          ts.forM fun (lbl, wantOk, has, omits, t) => do match ← IO.wait t with | .ok (rc, out) => verify lbl rc out wantOk has omits | .error e => c.check lbl false (toString e)
          go fuel (rem.drop effConc)
    go cases.length cases
  else cases.forM fun (lbl, args, wantOk, has, omits) => do let (rc, out) ← run args; verify lbl rc out wantOk has omits

@[noinline, nospecialize] private def TestChecker.checkRpcDomain {ε E α : Type} [ErrMsg ε] [Qed.FromProto E] [Qed.FromProto α] (c : TestChecker) (label : String) (res : Except ε ByteArray) (k : Except (Qed.RpcDomainError E) α → IO Unit) : IO Unit :=
  c.expectOk label res fun bs => c.expectOk label (Qed.Proto.decode (α := Except (Qed.RpcDomainError E) α) bs) k
@[noinline, nospecialize] def TestChecker.checkRpcDomainOk {ε E α : Type} [ErrMsg ε] [Qed.FromProto E] [Qed.FromProto α] (c : TestChecker) (label : String) (res : Except ε ByteArray) (k : α → IO Unit) : IO Unit :=
  c.checkRpcDomain (E := E) (α := α) label res fun | .ok v => k v | .error err => c.check label false s!"unexpected domain error: {err.message}"
@[noinline, nospecialize] def TestChecker.checkRpcDomainErr {ε E α : Type} [ErrMsg ε] [Qed.FromProto E] [Qed.FromProto α] (c : TestChecker) (label : String) (res : Except ε ByteArray) (pred : Qed.RpcDomainError E → Bool := fun _ => true) : IO Unit :=
  c.checkRpcDomain (E := E) (α := α) label res fun | .error err => c.check label (pred err) s!"got domain error: {err.message}" | .ok _ => c.check label false "expected domain error, got ok"

def TestChecker.checkJsonPath (c : TestChecker) (label : String) (j : Qed.Json) (path : String) (pred : Qed.Json → Bool) (detail : String := "") : IO Unit :=
  match j.atPath path with | some v => c.check label (pred v) (if detail.isEmpty then Qed.Json.render v else detail) | none => c.check label false s!"missing JSON path `{path}`"
def TestChecker.checkJsonArr (c : TestChecker) (label : String) (j : Qed.Json) (path : String) (pred : List Qed.Json → Bool) (detail : String := "") : IO Unit := c.checkJsonPath label j path (fun | .arr xs => pred xs | _ => false) detail
def TestChecker.checkJsonStr (c : TestChecker) (label : String) (j : Qed.Json) (path want : String) : IO Unit := c.checkEq label (j.pathStr? path) (some want)
def TestChecker.checkJsonInt (c : TestChecker) (label : String) (j : Qed.Json) (path : String) (want : Int) : IO Unit := c.checkEq label (((j.atPath path).bind (·.num?)).bind (·.toInt?)) (some want)
@[noinline, nospecialize] def TestChecker.checkProtoBy {ε α β : Type} [ErrMsg ε] [Qed.FromProto α] [BEq β] [Repr β] (c : TestChecker) (label : String) (res : Except ε ByteArray) (f : α → β) (want : β) : IO Unit :=
  c.expectOk label res fun bs => c.expectOk label (Qed.Proto.decode (α := α) bs) fun v => c.checkEq label (f v) want
@[noinline, nospecialize] def TestChecker.checkProto {ε α : Type} [ErrMsg ε] [Qed.FromProto α] [BEq α] [Repr α] (c : TestChecker) (label : String) (res : Except ε ByteArray) (want : α) : IO Unit := c.checkProtoBy label res id want
@[noinline, nospecialize] def TestChecker.checkRpcProtoBy {α β : Type} [Qed.FromProto α] [BEq β] [Repr β] (c : TestChecker) (label : String) (res : Except String HttpResp) (f : α → β) (want : β) : IO Unit := c.checkProtoBy label (res.map (·.body)) f want
@[noinline, nospecialize] def TestChecker.checkRpcProto {α : Type} [Qed.FromProto α] [BEq α] [Repr α] (c : TestChecker) (label : String) (res : Except String HttpResp) (want : α) : IO Unit := c.checkProtoBy label (res.map (·.body)) id want

private initialize claimedTestPortsRef : IO.Ref (Array UInt16) ← IO.mkRef #[]
def tryClaimTestPort (p : UInt16) : IO Bool :=
  if p == 0 then pure false
  else claimedTestPortsRef.modifyGet fun ps => if ps.contains p then (false, ps) else (true, ps.push p)
def allocTestPort : IO UInt16 :=
  let rec go : Nat → IO UInt16
    | 0 => Prim.freePort
    | fuel + 1 => do
        let p ← Prim.freePort
        if ← tryClaimTestPort p then return p else go fuel
  go 32
abbrev ServerChild := IO.Process.Child ⟨.null, .null, .piped⟩
private def waitHealthLoop (port : UInt16) (child : ServerChild) (deadline : Nat) : Nat → IO (Except String Unit)
  | 0 => pure (.error s!"health check timed out on port {port}")
  | fuel + 1 => do
      if let .ok r ← httpReq port "GET" "/_qed/health" then if r.status == 200 then return .ok ()
      if let some code ← child.tryWait then return .error s!"server exited early (code {code}) on port {port}"
      if (← Prim.nowMs).toNat >= deadline then return .error s!"health check timed out on port {port}"
      else IO.sleep 30; waitHealthLoop port child deadline fuel
private def waitHealth (port : UInt16) (child : ServerChild) (timeoutMs : Nat := 15000) : IO (Except String Unit) := do
  waitHealthLoop port child ((← Prim.nowMs).toNat + timeoutMs) 500
private def spawnServerProc (cmd : String) (args : Array String) (env : Array (String × Option String)) (cwd? : Option System.FilePath := none) : IO ServerChild :=
  IO.Process.spawn { cmd, args, env, cwd := cwd?, stdin := .null, stdout := .null, stderr := .piped }

structure NativeServerProc where (port : UInt16) (cmd : String) (args : Array String) (env : Array (String × Option String)) (cwd? : Option System.FilePath := none) (childRef : IO.Ref ServerChild)
def NativeServerProc.stop (s : NativeServerProc) : IO Unit := do
  let ch ← s.childRef.get; (try ch.kill catch _ => pure ()); try discard <| ch.wait catch _ => pure ()
def NativeServerProc.restart (s : NativeServerProc) : IO Bool := do
  s.stop; IO.sleep 50
  let ch ← spawnServerProc s.cmd s.args s.env s.cwd?
  s.childRef.set ch
  return (← waitHealth s.port ch).isOk
private def withNativeEnv (extraEnv : Array (String × Option String)) : IO (Array (String × Option String)) := do
  match ← Qed.Server.Db.PgWire.LocalPg.getSharedBaseUrl? with
  | some baseUrl =>
      if extraEnv.any (·.1 == "QED_LOCAL_PG_URL") then pure extraEnv
      else pure (extraEnv.push ("QED_LOCAL_PG_URL", some baseUrl))
  | none => pure extraEnv
private def startNativeProc (bin : String) (args : Array String) (port : UInt16) (effEnv : Array (String × Option String)) (cwd? : Option System.FilePath := none) :
    IO (Except String NativeServerProc) := do
  let ch ← spawnServerProc bin args effEnv cwd?
  let srv : NativeServerProc := { port, cmd := bin, args, env := effEnv, cwd?, childRef := ← IO.mkRef ch }
  match ← waitHealth port ch with
  | .ok () => return .ok srv
  | .error msg =>
      srv.stop
      let err := (← try ch.stderr.readToEnd catch _ => pure "").trimAscii.toString
      return .error (if err.isEmpty then msg else s!"{msg}: {err}")
def withNativeBin (c : TestChecker) (label bin : String) (args : Array String) (port : UInt16) (extraEnv : Array (String × Option String) := #[]) (k : NativeServerProc → IO Unit) (cwd? : Option System.FilePath := none) : IO Unit := do
  let effEnv ← withNativeEnv extraEnv
  match ← startNativeProc bin args port effEnv cwd? with
  | .ok srv => try c.check label true; k srv finally srv.stop
  | .error err => c.check label false err
def withNativeServer (c : TestChecker) (label dir : String) (extraEnv : Array (String × Option String) := #[]) (dev : Bool := true) (workers : Nat := 0) (k : NativeServerProc → IO Unit) (extraArgs : Array String := #[]) : IO Unit := do
  let effEnv ← withNativeEnv extraEnv
  let rec attempt : Nat → IO Unit
    | 0 => pure ()
    | rem + 1 => do
        let port ← allocTestPort
        let args := #[dir, toString port] ++ (if dev then #["--dev"] else #[]) ++ (if workers > 0 then #["--workers", toString workers] else #[]) ++ extraArgs
        match ← startNativeProc (dir ++ "/server") args port effEnv none with
        | .ok srv => try c.check label true; k srv finally srv.stop
        | .error err =>
            if rem > 0 && err.contains "Address already in use" then attempt rem
            else c.check label false err
  attempt 3
/-- Provision a fresh isolated PostgreSQL database on the shared test cluster. -/
def mkTestPgDbUrl (dbPrefix : String) : IO (Except String String) := do
  let rand ← Prim.randomHex 4
  Qed.Server.Db.PgWire.LocalPg.resolveLocalUrl s!"{dbPrefix}_{rand}"
@[noinline, nospecialize] def withTestPgDb (c : TestChecker) (label dbPrefix : String) (k : String → IO Unit) : IO Unit := do
  c.expectOk label (← mkTestPgDbUrl dbPrefix) k
@[noinline, nospecialize] def withMockServer {α : Type} (c : TestChecker) (label : String) (start : IO (Except String α)) (stop : α → IO Unit) (k : α → IO Unit) : IO Unit := do c.expectOk label (← start) fun m => try k m finally stop m
private partial def acceptMockLoop (lid : UInt64) (runningRef : IO.Ref Bool) (concurrent : Bool) (handle : UInt64 → IO Unit) : IO Unit := do
  if !(← runningRef.get) then return
  match ← Prim.tcpAccept lid 100 with
  | .error "timeout" => acceptMockLoop lid runningRef concurrent handle
  | .error _ => return
  | .ok conn => (if concurrent then discard <| IO.asTask (prio := .dedicated) (handle conn) else handle conn); acceptMockLoop lid runningRef concurrent handle
def startMockTcpServer (onConn : UInt64 → IO Unit) (concurrent : Bool := false) : IO (Except String (UInt16 × IO Unit)) := do
  match ← Prim.tcpListen 0 with
  | .error e => return .error e
  | .ok (lid, port) =>
      let runningRef ← IO.mkRef true; let handle (conn : UInt64) : IO Unit := do (try onConn conn catch _ => pure ()); Prim.outboundRelease conn 0
      discard <| IO.asTask (prio := .dedicated) (acceptMockLoop lid runningRef concurrent handle)
      return .ok (port, do runningRef.set false; Prim.tcpCloseListener lid)
def startMockHttpServer (onReq : String → String → Array (String × String) → ByteArray → IO (Nat × String × ByteArray)) : IO (Except String (UInt16 × IO Unit)) :=
  startMockTcpServer fun conn => do
    let some (buf, hdrEnd) ← readHeadUntilCrlfCrlf conn | return
    let .ok h := Http.parseRequestHead (buf.extract 0 hdrEnd) | return
    let initBody := buf.extract (hdrEnd + 4) buf.size
    let body := ((← readExact conn initBody h.contentLen).getD initBody).extract 0 h.contentLen
    let (status, ctype, respBytes) ← onReq h.method h.target h.headers body
    discard <| Prim.outboundWriteAll conn (formatHttpResponse status ctype respBytes false false true)

set_option warn.classDefReducibility false in
@[noinline, nospecialize]
def withMockEnvInst (base : MonadServer IO) (getEnv : String → IO (Option String))
    (onHttp? : Option (OutboundReq → IO (Except ApiError OutboundResp)) := none) (onDecrypt? : Option (IO Unit) := none) : MonadServer IO :=
  let withKey (kEnv : String) (fb : Option String) (f : ByteArray → IO (Except String ByteArray)) : IO (Except ApiError ByteArray) := do
    match (← getEnv kEnv).orElse (fun _ => fb) with
    | some v => if v.isEmpty then return .error (ApiError.internal s!"empty key {kEnv}") else return (← f v.toUTF8).mapError ApiError.internal
    | none => return .error (ApiError.internal s!"missing required encryption key env var `{kEnv}`")
  { exec := fun
      | .readEnv v => getEnv v | .httpCall req => onHttp?.elim (base.exec (.httpCall req)) (· req)
      | .aeadEncrypt kEnv fb aad pt => withKey kEnv fb (Prim.aeadEncrypt · aad pt)
      | .aeadDecrypt kEnv fb aad ct => do
          if let some hook := onDecrypt? then hook
          withKey kEnv fb (Prim.aeadDecrypt · aad ct)
      | eff => base.exec eff }

def rmRf (path : String) : IO Unit := discard <| runCmd "rm" #["-rf", path]
@[noinline, nospecialize] def withTempDir {α : Type} (prefixStr : String) (k : String → IO α) : IO α := do let dir := s!"/tmp/{prefixStr}-{← Prim.randomHex 8}"; IO.FS.createDirAll dir; try k dir finally rmRf dir
def withSymlink (target link : String) (k : IO Unit) : IO Unit := do rmRf link; discard <| runCmd "ln" #["-sf", target, link]; try k finally rmRf link
def runParallelAllIdx (n : Nat) (f : Nat → IO Bool) : IO Bool := do
  let tasks ← (Array.range n).mapM fun i => IO.asTask (prio := .dedicated) (f i)
  tasks.allM fun t => return (← IO.wait t).toOption == some true
def runParallelAll (n : Nat) (f : IO Bool) : IO Bool := runParallelAllIdx n fun _ => f
def runTasks (acts : List (IO Unit)) (maxConcurrency : Nat := 4) : IO Unit := do
  let arr := acts.toArray
  let nWorkers := min (max 1 maxConcurrency) arr.size
  if nWorkers <= 1 then
    for act in arr do act
    return
  let nextIdx ← Std.Mutex.new (0 : Nat)
  let rec workerLoop : Nat → IO Unit
    | 0 => pure ()
    | fuel + 1 => do
        let idx ← nextIdx.atomically do
          let i ← get; set (i + 1); pure i
        if h : idx < arr.size then
          arr[idx]
          workerLoop fuel
  let workers ← (Array.range nWorkers).mapM fun _ =>
    (IO.asTask (prio := .dedicated) (workerLoop arr.size) : IO (Task (Except IO.Error Unit)))
  workers.forM fun t => do if let .error e ← IO.wait t then throw e

end QedTests.Native
end
