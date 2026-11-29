import Qed.Server.Core

namespace Qed.Server.Eval
open Qed Qed.Server Qed.Server.Db

/-! ## Pure Kernel-Reducible `ThreadProg` & In-Memory SQL Evaluator (`Qed.Server.Eval`) -/

private def prngBytesAux (seed : Nat) : Nat → List UInt8 → List UInt8
  | 0, acc => acc.reverse | n + 1, acc => prngBytesAux (seed + 1) n (UInt8.ofNat ((seed * 31 + n * 17 + 7) % 256) :: acc)
def mockRandomBytes (counter : Nat) (bytes : UInt32) : ByteArray := ByteArray.mk (prngBytesAux (counter + 1) bytes.toNat []).toArray
def mockRandomHex (counter : Nat) (bytes : UInt32) : String := Proto.encodeHex (mockRandomBytes counter bytes)

private def mix32List : List UInt8 → List UInt8 → Nat → List UInt8
  | [], acc, _ => acc
  | b :: rest, acc, i =>
      let idx := i % 32
      mix32List rest (acc.zipIdx.map fun (cur, j) =>
        if j == idx then UInt8.ofNat ((cur.toNat * 33 + b.toNat + i + 1) % 256)
        else if j == (idx + 13) % 32 then UInt8.ofNat ((cur.toNat ^^^ b.toNat + j) % 256) else cur) (i + 1)
def mockSha256 (data : ByteArray) : ByteArray :=
  let init := (List.range 32).map fun i => UInt8.ofNat ((i * 19 + 0x5A) % 256)
  ByteArray.mk (mix32List ([UInt8.ofNat (data.size % 256), UInt8.ofNat ((data.size / 256) % 256)] ++ data.data.toList) init 0).toArray
def mockHmacSha256 (key msg : ByteArray) : ByteArray :=
  mockSha256 (ByteArray.mk (key.data.toList ++ [0xFF, UInt8.ofNat (key.size % 256), UInt8.ofNat ((key.size / 256) % 256)] ++ msg.data.toList).toArray)

private def encodeLenPrefix (bs : List UInt8) : List UInt8 := [UInt8.ofNat ((bs.length / 256) % 256), UInt8.ofNat (bs.length % 256)] ++ bs
private def decodeLenPrefix : List UInt8 → Option (List UInt8 × List UInt8)
  | hi :: lo :: rest => let n := hi.toNat * 256 + lo.toNat; if rest.length < n then none else some (rest.take n, rest.drop n)
  | _ => none
private def resolveMockKey (envVars : List (String × String)) (keyEnv : String) (fallback? : Option String) : Except ApiError String :=
  ((envVars.lookup keyEnv).filter (!·.isEmpty) <|> fallback?.filter (!·.isEmpty)).elim (.error (ApiError.internal s!"missing required encryption key `{keyEnv}`")) .ok
def mockAeadEncrypt (envVars : List (String × String)) (keyEnv : String) (fallback? : Option String) (aad pt : ByteArray) : Except ApiError ByteArray := do
  let k ← resolveMockKey envVars keyEnv fallback?
  return ByteArray.mk (encodeLenPrefix k.toUTF8.data.toList ++ encodeLenPrefix aad.data.toList ++ pt.data.toList).toArray
def mockAeadDecrypt (envVars : List (String × String)) (keyEnv : String) (fallback? : Option String) (aad ct : ByteArray) : Except ApiError ByteArray := do
  let k ← resolveMockKey envVars keyEnv fallback?
  let some (kBytes, rest1) := decodeLenPrefix ct.data.toList | .error (ApiError.internal "aead decrypt failed: malformed ciphertext")
  if kBytes != k.toUTF8.data.toList then .error (ApiError.internal "aead decrypt failed: authentication tag mismatch")
  else match decodeLenPrefix rest1 with
    | none => .error (ApiError.internal "aead decrypt failed: malformed aad")
    | some (aadBytes, ptBytes) => if aadBytes != aad.data.toList then .error (ApiError.internal "aead decrypt failed: aad mismatch") else .ok (ByteArray.mk ptBytes.toArray)

/-! ### 2. Pure In-Memory SQL Database & `SqlQuery` Evaluator -/

structure MemTable where (name : String) (columns : List String) (rows : List DbRow := []) deriving Inhabited
abbrev MemDb := List MemTable

namespace MemDb
def findTable (db : MemDb) (name : String) : Option MemTable := db.find? (·.name == name)
def upsertTable : MemDb → MemTable → MemDb | [], tbl => [tbl] | t :: rest, tbl => if t.name == tbl.name then tbl :: rest else t :: upsertTable rest tbl
def ensureTables (db : MemDb) (schemas : List TableSchema) : MemDb :=
  schemas.foldl (init := db) fun acc ts => if (acc.findTable ts.name.raw).isSome then acc else acc ++ [{ name := ts.name.raw, columns := ts.columns.map (·.name.raw) }]
def countRows (db : MemDb) (tblName : String) : Nat := (db.findTable tblName).elim 0 (·.rows.length)
end MemDb

private def buildRowFromPairs (cols : List String) (pairs : List (SqlIdent × SqlVal)) : DbRow :=
  (cols.map fun c => (pairs.find? (·.1.raw == c)).map Prod.snd |>.getD .null).toArray
def MemDb.seedEncoded (db : MemDb) (tblName : String) (cols : List String) (encodedRows : List (List (SqlIdent × SqlVal))) : MemDb :=
  let newRows := encodedRows.map (buildRowFromPairs cols)
  match db.findTable tblName with
  | some existing => db.upsertTable { existing with rows := existing.rows ++ newRows }
  | none => db ++ [{ name := tblName, columns := cols, rows := newRows }]

private def getRowCol (cols : List String) (row : DbRow) (name : String) : SqlVal := (cols.findIdx? (· == name)).bind (row.toList[·]?) |>.getD .null
private def sqlValToBool : SqlVal → Bool | .bool b => b | .int i => i != 0 | .text s => s == "true" || s == "1" | _ => false
private def sqlValToInt? : SqlVal → Option Int | .int i => some i | .bool b => some (if b then 1 else 0) | .text s => Qed.Str.parseInt? s | _ => none
private def intToFloat (i : Int) : Float :=
  if i >= 0 then Float.ofNat i.toNat else -(Float.ofNat (-i).toNat)
private def sqlValToFloat? : SqlVal → Option Float
  | .float b => some (Float.ofBits b) | .int i => some (intToFloat i) | .text s => Qed.Str.parseFloat? s | _ => none
private def cmpFloat (a b : Float) : Ordering := if a < b then .lt else if a > b then .gt else .eq
private def sqlValCmp : SqlVal → SqlVal → Option Ordering
  | .int x, .int y => some (compare x y)
  | .float x, .float y => some (cmpFloat (Float.ofBits x) (Float.ofBits y))
  | .int x, .float y => some (cmpFloat (intToFloat x) (Float.ofBits y))
  | .float x, .int y => some (cmpFloat (Float.ofBits x) (intToFloat y))
  | .text x, .text y => some (compare x y) | .bool x, .bool y => some (compare x y) | _, _ => none
private def sqlValToArrElem : SqlVal → Option String
  | .null => none | .int i => some (toString i) | .bool b => some (if b then "t" else "f")
  | .float b => some (toString (Float.ofBits b)) | .text s => some s | .bytes bs => some ("\\x" ++ Proto.encodeHex bs)
private def parseVecFloats? (raw : String) : Option (Array Float) :=
  let t := Qed.Str.trim raw
  if !(t.startsWith "[" && t.endsWith "]") then none
  else
    let inner := Qed.Str.trim (Qed.Str.drop (Qed.Str.take t (t.length - 1)) 1)
    let parts := if inner.isEmpty then [] else Qed.Str.splitChar inner ','
    (parts.mapM Qed.Str.parseFloat?).map List.toArray
private def evalVecOp (op : SqlFn2) (a b : Array Float) : Float :=
  if a.size != b.size then 0.0
  else
    let rec go (i : Nat) (dot aa bb sq : Float) : Float × Float × Float × Float :=
      if h : i < a.size then
        let x := a[i]; let y := b[i]!; let d := x - y
        go (i + 1) (dot + x * y) (aa + x * x) (bb + y * y) (sq + d * d)
      else (dot, aa, bb, sq)
    let (dot, aa, bb, sq) := go 0 0.0 0.0 0.0 0.0
    match op with
    | .vecL2 => Float.sqrt sq
    | .vecIp => -dot
    | .vecCosine => let denom := Float.sqrt aa * Float.sqrt bb; if denom == 0.0 then 1.0 else 1.0 - dot / denom
    | _ => 0.0
private def lookupEnvCol (env : List (String × List String × DbRow)) (tbl? : Option String) (col : String) : SqlVal :=
  ((tbl?.bind fun t => env.find? (·.1 == t)) <|> env.head?).elim .null fun (_, cols, row) => getRowCol cols row col
private def evalBinOp (op : SqlBinOp) (lv rv : SqlVal) : SqlVal :=
  let cmpOk (ok : Ordering → Bool) := .bool ((sqlValCmp lv rv).map ok |>.getD false)
  let numOp (fi : Int → Int → Int) (ff : Float → Float → Float) : SqlVal :=
    match lv, rv with
    | .float _, _ | _, .float _ =>
        match sqlValToFloat? lv, sqlValToFloat? rv with | some a, some b => SqlVal.ofFloat (ff a b) | _, _ => .null
    | _, _ => match sqlValToInt? lv, sqlValToInt? rv with | some a, some b => .int (fi a b) | _, _ => .null
  match op with
  | .eq => .bool (lv == rv) | .ne => .bool (lv != rv) | .lt => cmpOk (· == .lt) | .le => cmpOk (· != .gt)
  | .gt => cmpOk (· == .gt) | .ge => cmpOk (· != .lt)
  | .add => numOp (· + ·) (· + ·) | .sub => numOp (· - ·) (· - ·) | .mul => numOp (· * ·) (· * ·)
  | .and | .or => .bool false
private def evalAggOnRows (k : SqlAggKind) (col? : Option SqlIdent) (sep : SqlVal) (cols : List String) (rows : List DbRow) : SqlVal :=
  match k with
  | .count =>
      match col? with
      | none => .int (Int.ofNat rows.length)
      | some c => .int (Int.ofNat (rows.filter fun r => getRowCol cols r c.raw != .null).length)
  | .sum =>
      let vs := rows.filterMap fun r => col?.bind fun c => match getRowCol cols r c.raw with | .null => none | v => some v
      if vs.isEmpty then .null
      else if vs.any fun | .float _ => true | _ => false then
        SqlVal.ofFloat ((vs.filterMap sqlValToFloat?).foldl (· + ·) 0.0)
      else .int ((vs.filterMap sqlValToInt?).foldl (· + ·) 0)
  | .avg =>
      let fs := rows.filterMap fun r => col?.bind fun c => sqlValToFloat? (getRowCol cols r c.raw)
      if fs.isEmpty then .null else SqlVal.ofFloat (fs.foldl (· + ·) 0.0 / Float.ofNat fs.length)
  | .min | .max =>
      let pick (a b : SqlVal) := match sqlValCmp a b, k with | some .lt, .min | some .gt, .max => a | _, _ => b
      let nonNull := rows.filterMap fun r => col?.bind fun c => match getRowCol cols r c.raw with | .null => none | v => some v
      match nonNull with | [] => .null | v :: vs => vs.foldl pick v
  | .arrayAgg =>
      if rows.isEmpty then .null
      else match col? with
        | none => .null
        | some c => .text (encodePgArray (rows.map fun r => getRowCol cols r c.raw))
  | .stringAgg =>
      let sepStr := match sep with | .text s => s | _ => ","
      let ss := rows.filterMap fun r => col?.bind fun c => match getRowCol cols r c.raw with | .text s => some s | _ => none
      if ss.isEmpty then .null else .text (String.intercalate sepStr ss)

private def evalSqlExpr (db : MemDb) (env : List (String × List String × DbRow)) (aggVal? : Option SqlVal := none)
    (grpCtx? : Option (String × List String × List DbRow) := none) : Nat → SqlExpr → SqlVal
  | 0, _ => .bool false
  | fuel + 1, e =>
      let recEv := evalSqlExpr db env aggVal? grpCtx? fuel
      let strOp (l r : SqlExpr) (f : String → String → Bool) : SqlVal := match recEv l, recEv r with | .text s, .text p => .bool (f s p) | _, _ => .bool false
      let ftsDoc (cs : List SqlIdent) : String :=
        String.intercalate " " (cs.map fun c => match lookupEnvCol env none c.raw with | .text s => s | _ => "")
      match e with
      | .litTrue => .bool true | .litFalse => .bool false | .param v => v
      | .col c => lookupEnvCol env none c.raw | .qualCol tbl c => lookupEnvCol env (some tbl.raw) c.raw
      | .not inner => .bool (!sqlValToBool (recEv inner)) | .isNull inner => .bool (recEv inner == .null) | .isNotNull inner => .bool (recEv inner != .null)
      | .strLen inner => match recEv inner with | .text s => .int (Int.ofNat s.length) | .bytes bs => .int (Int.ofNat bs.size) | _ => .int 0
      | .lower inner => match recEv inner with | .text s => .text (Qed.Str.toLower s) | v => v
      | .upper inner => match recEv inner with | .text s => .text (Qed.Str.toUpper s) | v => v
      | .startsWith l r => strOp l r Qed.Str.startsWith | .contains l r => strOp l r Qed.Str.contains
      | .like l r => strOp l r Qed.Str.like
      | .ilike l r => strOp l r Qed.Str.ilike
      | .inList l vs => let lv := recEv l; .bool (vs.any (· == lv))
      | .fn1 .neg inner => match recEv inner with
          | .int i => .int (-i) | .float b => SqlVal.ofFloat (-(Float.ofBits b)) | _ => .null
      | .fn1 .arrLen inner => match recEv inner with
          | .text s => match parsePgArray s with | .ok es => .int (Int.ofNat es.length) | .error _ => .int 0
          | _ => .int 0
      | .fn2 .coalesce l r => match recEv l with | .null => recEv r | v => v
      | .fn2 .regex l r => strOp l r Qed.Str.regexMatch
      | .fn2 .iregex l r => strOp l r Qed.Str.iregexMatch
      | .fn2 .jsonbGetText l r => match recEv l, recEv r with
          | .text js, .text k => match Qed.Json.parse js with | .ok j => (j.getText k).elim .null .text | .error _ => .null
          | _, _ => .null
      | .fn2 .jsonbHasKey l r => match recEv l, recEv r with
          | .text js, .text k => match Qed.Json.parse js with | .ok j => .bool (j.hasKey k) | .error _ => .bool false
          | _, _ => .bool false
      | .fn2 .jsonbContains l r => match recEv l, recEv r with
          | .text js, .text ss => match Qed.Json.parse js, Qed.Json.parse ss with | .ok j, .ok sub => .bool (j.contains sub) | _, _ => .bool false
          | _, _ => .bool false
      | .fn2 .arrElemIn l r => match recEv r with
          | .text s => match parsePgArray s with | .ok es => .bool (es.contains (sqlValToArrElem (recEv l))) | .error _ => .bool false
          | _ => .bool false
      | .fn2 .arrContains l r => match recEv l, recEv r with
          | .text sa, .text sb => match parsePgArray sa, parsePgArray sb with | .ok a, .ok b => .bool (b.all (a.contains ·)) | _, _ => .bool false
          | _, _ => .bool false
      | .fn2 .arrOverlaps l r => match recEv l, recEv r with
          | .text sa, .text sb => match parsePgArray sa, parsePgArray sb with | .ok a, .ok b => .bool (a.any (b.contains ·)) | _, _ => .bool false
          | _, _ => .bool false
      | .fn2 .trgmSim l r => match recEv l, recEv r with
          | .text a, .text b => SqlVal.ofFloat (Qed.Str.similar a b) | _, _ => SqlVal.ofFloat 0.0
      | .fn2 op l r => match recEv l, recEv r with
          | .text sa, .text sb => match parseVecFloats? sa, parseVecFloats? sb with
              | some va, some vb => SqlVal.ofFloat (evalVecOp op va vb) | _, _ => .null
          | _, _ => .null
      | .ftsMatch _ cs q => match recEv q with | .text qs => .bool (Qed.Str.ftsMatch (ftsDoc cs) qs) | _ => .bool false
      | .ftsRank _ cs q => match recEv q with | .text qs => SqlVal.ofFloat (Qed.Str.ftsRank (ftsDoc cs) qs) | _ => SqlVal.ofFloat 0.0
      | .existsSubquery subTbl al pred => (db.findTable subTbl.raw).elim (.bool false) fun st => .bool (st.rows.any fun r => sqlValToBool (evalSqlExpr db ((al.raw, st.columns, r) :: env) none none fuel pred))
      | .groupAgg _ _ => aggVal?.getD .null
      | .aggExpr k c? => match grpCtx? with | some (_, gCols, grp) => evalAggOnRows k c? (.text ",") gCols grp | none => .null
      | .aggFiltered k c? flt => match grpCtx? with
          | some (gTn, gCols, grp) => evalAggOnRows k c? (.text ",") gCols (grp.filter fun r => sqlValToBool (evalSqlExpr db [(gTn, gCols, r)] none none fuel flt))
          | none => .null
      | .aggString c sep => match grpCtx? with | some (_, gCols, grp) => evalAggOnRows .stringAgg (some c) sep gCols grp | none => .null
      | .binOp .and l r => .bool (sqlValToBool (recEv l) && sqlValToBool (recEv r))
      | .binOp .or l r => .bool (sqlValToBool (recEv l) || sqlValToBool (recEv r)) | .binOp op l r => evalBinOp op (recEv l) (recEv r)

private def insertSortedBy {α : Type} (lt : α → α → Bool) (x : α) : List α → List α | [] => [x] | y :: ys => if lt x y then x :: y :: ys else y :: insertSortedBy lt x ys
private def cmpSqlOrderVals (va vb : SqlVal) (dir : SqlOrderDir) (nulls : SqlNullsOrder := .default) : Option Bool :=
  match sqlValCmp va vb, dir with
  | some .lt, .asc | some .gt, .desc => some true
  | some .gt, .asc | some .lt, .desc => some false
  | some .eq, _ => none
  | none, _ =>
      if va == SqlVal.null && vb == SqlVal.null then none
      else
        let nullsFirst := match nulls with | .first => true | .last => false | .default => dir == SqlOrderDir.desc
        some (if nullsFirst then va == SqlVal.null else vb == SqlVal.null)
private def rowLtBy (cols : List String) (a b : DbRow) : List (SqlIdent × SqlOrderDir) → Bool
  | [] => false
  | (col, dir) :: rest =>
      match cmpSqlOrderVals (getRowCol cols a col.raw) (getRowCol cols b col.raw) dir with
      | some res => res | none => rowLtBy cols a b rest
private def rowLtBySpecs (db : MemDb) (tn : String) (cols : List String) (a b : DbRow) : List SqlOrderSpec → Bool
  | [] => false
  | spec :: rest =>
      let va := evalSqlExpr db [(tn, cols, a)] none none 64 spec.expr
      let vb := evalSqlExpr db [(tn, cols, b)] none none 64 spec.expr
      match cmpSqlOrderVals va vb spec.dir spec.nulls with
      | some res => res | none => rowLtBySpecs db tn cols a b rest
private def sortRowsBy (cols : List String) (obs : List (SqlIdent × SqlOrderDir)) (rows : List DbRow) : List DbRow :=
  if obs.isEmpty then rows else rows.foldl (init := []) fun acc r => insertSortedBy (fun a b => rowLtBy cols a b obs) r acc
private def sortRowsBySpecs (db : MemDb) (tn : String) (cols : List String) (oEs : List SqlOrderSpec) (rows : List DbRow) : List DbRow :=
  if oEs.isEmpty then rows else rows.foldl (init := []) fun acc r => insertSortedBy (fun a b => rowLtBySpecs db tn cols a b oEs) r acc
private def dedupeRowsAux : List DbRow → List DbRow → List DbRow
  | [], acc => acc.reverse
  | r :: rs, acc => if acc.any (· == r) then dedupeRowsAux rs acc else dedupeRowsAux rs (r :: acc)
private def dedupeRows (rows : List DbRow) : List DbRow := dedupeRowsAux rows []
private def sliceRows (limit? offset? : Option Nat) (rows : List DbRow) : List DbRow := let a := offset?.elim rows rows.drop; limit?.elim a a.take
private def projectRow (cols : List String) (proj : List SqlIdent) (row : DbRow) : DbRow := (proj.map (getRowCol cols row ·.raw)).toArray
private def conflictMatches (cols : List String) (conflictCols : List SqlIdent) (existing candidate : DbRow) : Bool :=
  !conflictCols.isEmpty && conflictCols.all fun cc =>
    let ev := getRowCol cols existing cc.raw; let cv := getRowCol cols candidate cc.raw
    ev != .null && ev == cv
private def transformRows (cols : List String) (ret : List SqlIdent) (step : DbRow → Option (Option DbRow × DbRow)) : List DbRow → List DbRow × List DbRow × Nat
  | [] => ([], [], 0)
  | r :: rs =>
      let (tailRows, tailRet, tailAff) := transformRows cols ret step rs
      match step r with
      | none => (r :: tailRows, tailRet, tailAff)
      | some (kept?, retSrc) => (kept?.elim tailRows (· :: tailRows), if ret.isEmpty then tailRet else projectRow cols ret retSrc :: tailRet, tailAff + 1)

private def tupleEnv (tuple : Array (Option (MemTable × DbRow))) : List (String × List String × DbRow) :=
  tuple.toList.zipIdx.map fun (entry?, i) =>
    match entry? with
    | some (t, r) => ("_j" ++ toString i, t.columns, r)
    | none => ("_j" ++ toString i, [], #[])

private def tupleLtBySpecs (db : MemDb) (a b : Array (Option (MemTable × DbRow))) : List SqlOrderSpec → Bool
  | [] => false
  | spec :: rest =>
      let va := evalSqlExpr db (tupleEnv a) none none 64 spec.expr
      let vb := evalSqlExpr db (tupleEnv b) none none 64 spec.expr
      match cmpSqlOrderVals va vb spec.dir spec.nulls with
      | some res => res | none => tupleLtBySpecs db a b rest

private def evalJoinSteps (db : MemDb) (idx : Nat) :
    List SqlJoinStep → List (Array (Option (MemTable × DbRow))) → Except ApiError (List (Array (Option (MemTable × DbRow))))
  | [], acc => .ok acc
  | st :: rest, acc =>
      match db.findTable st.rightTable.raw with
      | none => .error (ApiError.internal s!"unknown table `{st.rightTable.raw}` in in-memory evaluator")
      | some tR =>
          let rAl := "_j" ++ toString idx
          let validR := tR.rows.zipIdx.filter fun (rr, _) =>
            sqlValToBool (evalSqlExpr db [(rAl, tR.columns, rr), (st.rightTable.raw, tR.columns, rr)] none none 64 st.rightWhere)
          let stepMatch (tuple : Array (Option (MemTable × DbRow))) (rr : DbRow) : Bool :=
            let envBase := tupleEnv tuple
            match st.onExpr? with
            | some onE => sqlValToBool (evalSqlExpr db ((rAl, tR.columns, rr) :: (st.rightTable.raw, tR.columns, rr) :: envBase) none none 64 onE)
            | none =>
                let lv := match tuple[st.leftAliasIdx]? with
                  | some (some (tL, rL)) => getRowCol tL.columns rL st.leftJoinCol.raw
                  | _ => .null
                let rv := getRowCol tR.columns rr st.rightJoinCol.raw
                lv != .null && rv != .null && rv == lv
          let (nextAcc, matchedRIdxs) := acc.foldl (init := ([], ([] : List Nat))) fun (outAcc, seenR) tuple =>
            let hits := validR.filter fun (rr, _) => stepMatch tuple rr
            let seenR' := hits.foldl (init := seenR) fun s (_, ri) => if s.contains ri then s else ri :: s
            let rowsForTuple := match st.kind with
              | .inner => hits.map fun (rr, _) => tuple.push (some (tR, rr))
              | .left | .full => if hits.isEmpty then [tuple.push none] else hits.map fun (rr, _) => tuple.push (some (tR, rr))
            (outAcc ++ rowsForTuple, seenR')
          let withUnmatchedR := match st.kind with
            | .full =>
                let pad := Array.replicate idx (none : Option (MemTable × DbRow))
                nextAcc ++ (validR.filterMap fun (rr, ri) => if matchedRIdxs.contains ri then none else some (pad.push (some (tR, rr))))
            | _ => nextAcc
          evalJoinSteps db (idx + 1) rest withUnmatchedR

private def groupRowsByCols (cols : List String) (gCols : List SqlIdent) (rows : List DbRow) : List (List SqlVal × List DbRow) :=
  rows.foldl (init := []) fun acc r =>
    let k := gCols.map (getRowCol cols r ·.raw)
    if acc.any (·.1 == k) then acc.map fun (k', rs) => if k' == k then (k', rs ++ [r]) else (k', rs)
    else acc ++ [(k, [r])]

private def evalMultiAggRows (db : MemDb) (t : MemTable) (tn : SqlIdent) (gCols : List SqlIdent) (aggs : List SqlAggSpec)
    (w : SqlExpr) (hav? : Option SqlExpr) (oEs : List SqlOrderSpec) (lim off : Option Nat) : List DbRow :=
  let filtered := t.rows.filter fun r => sqlValToBool (evalSqlExpr db [(tn.raw, t.columns, r)] none none 64 w)
  let groups : List (List SqlVal × List DbRow) :=
    if gCols.isEmpty then [([], filtered)]
    else groupRowsByCols t.columns gCols filtered
  let gColNames := gCols.map (·.raw)
  let kept := groups.filter fun (k, grp) =>
    match hav? with
    | none => true
    | some h => sqlValToBool (evalSqlExpr db [(tn.raw, gColNames, k.toArray)] none (some (tn.raw, t.columns, grp)) 64 h)
  let rec grpLt (a b : List SqlVal × List DbRow) : List SqlOrderSpec → Bool
    | [] => false
    | spec :: rest =>
        let va := evalSqlExpr db [(tn.raw, gColNames, a.1.toArray)] none (some (tn.raw, t.columns, a.2)) 64 spec.expr
        let vb := evalSqlExpr db [(tn.raw, gColNames, b.1.toArray)] none (some (tn.raw, t.columns, b.2)) 64 spec.expr
        match cmpSqlOrderVals va vb spec.dir spec.nulls with
        | some res => res | none => grpLt a b rest
  let sorted := if oEs.isEmpty then kept else kept.foldl (init := []) fun acc g => insertSortedBy (fun a b => grpLt a b oEs) g acc
  let projected := sorted.map fun (k, grp) =>
    let aggVals := aggs.map fun a => evalSqlExpr db [] none (some (tn.raw, t.columns, grp)) 64 a.toSqlExpr
    (k ++ aggVals).toArray
  sliceRows lim off projected

private def evalWindowRows (db : MemDb) (t : MemTable) (tn : SqlIdent) (cols : List SqlIdent) (wins : List SqlWinSpec)
    (w : SqlExpr) (qualify? : Option SqlExpr) (oEs : List SqlOrderSpec) (lim off : Option Nat) : List DbRow :=
  let filtered := t.rows.filter fun r => sqlValToBool (evalSqlExpr db [(tn.raw, t.columns, r)] none none 64 w)
  let n := filtered.length
  let indexed := filtered.zipIdx
  let evalOneWin (win : SqlWinSpec) : Array SqlVal :=
    let parts : List (List SqlVal × List (DbRow × Nat)) := indexed.foldl (init := []) fun acc item =>
      let pk := win.partitionBy.map (getRowCol t.columns item.1 ·.raw)
      if acc.any (·.1 == pk) then acc.map fun (k', rs) => if k' == pk then (k', rs ++ [item]) else (k', rs)
      else acc ++ [(pk, [item])]
    parts.foldl (init := Array.replicate n SqlVal.null) fun outArr (_, part0) =>
      let part := if win.orderBy.isEmpty then part0
        else part0.foldl (init := []) fun acc item => insertSortedBy (fun a b => rowLtBySpecs db tn.raw t.columns a.1 b.1 win.orderBy) item acc
      let orderKeys : Array (List SqlVal) := (part.map fun (r, _) => win.orderBy.map fun sp => evalSqlExpr db [(tn.raw, t.columns, r)] none none 64 sp.expr).toArray
      let partRows := part.map Prod.fst
      let pArr := part.toArray
      (List.range pArr.size).foldl (init := outArr) fun arr pos =>
        let (_, origIdx) := pArr[pos]!
        let myKey := orderKeys[pos]!
        let firstSame := (List.range (pos + 1)).find? (fun j => orderKeys[j]! == myKey) |>.getD pos
        let lastSame := ((List.range pArr.size).reverse.find? (fun j => orderKeys[j]! == myKey)).getD pos
        let frameRows := if win.orderBy.isEmpty then partRows else partRows.take (lastSame + 1)
        let v : SqlVal := match win.kind with
          | .rowNumber => .int (Int.ofNat (pos + 1))
          | .rank => .int (Int.ofNat (firstSame + 1))
          | .denseRank =>
              let distinctBefore := (List.range pos).foldl (init := ([] : List (List SqlVal))) fun ds j =>
                let kj := orderKeys[j]!; if kj == myKey || ds.contains kj then ds else kj :: ds
              .int (Int.ofNat (distinctBefore.length + 1))
          | .lag =>
              let off := win.offset?.getD 1
              if pos >= off then win.col?.elim .null fun c => getRowCol t.columns pArr[pos - off]!.1 c.raw else .null
          | .lead =>
              let off := win.offset?.getD 1
              if pos + off < pArr.size then win.col?.elim .null fun c => getRowCol t.columns pArr[pos + off]!.1 c.raw else .null
          | .count => evalAggOnRows .count win.col? (.text ",") t.columns frameRows
          | .sum => evalAggOnRows .sum win.col? (.text ",") t.columns frameRows
          | .avg => evalAggOnRows .avg win.col? (.text ",") t.columns frameRows
          | .min => evalAggOnRows .min win.col? (.text ",") t.columns frameRows
          | .max => evalAggOnRows .max win.col? (.text ",") t.columns frameRows
        arr.set! origIdx v
  let winCols := wins.map evalOneWin
  let outColNames := cols.map (·.raw) ++ (List.range wins.length).map fun i => "_w" ++ toString i
  let enriched := indexed.map fun (r, idx) =>
    let base := cols.map (getRowCol t.columns r ·.raw)
    let wvs := winCols.map fun arr => arr[idx]?.getD .null
    (base ++ wvs).toArray
  let qualified := match qualify? with
    | none => enriched
    | some qE => enriched.filter fun r => sqlValToBool (evalSqlExpr db [("_w", outColNames, r)] none none 64 qE)
  let sorted := if oEs.isEmpty then qualified else sortRowsBySpecs db "_w" outColNames oEs qualified
  sliceRows lim off sorted

private def evalRecurseAux (db : MemDb) (t : MemTable) (cteCols : List SqlIdent) (cteColNames : List String)
    (joinOn recWhere : SqlExpr) : Nat → List DbRow → List DbRow → List DbRow
  | 0, _, visited => visited
  | rem + 1, frontier, visited =>
      if frontier.isEmpty then visited
      else
        let nextFrontier := frontier.foldl (init := ([] : List DbRow)) fun acc curRow =>
          t.rows.foldl (init := acc) fun acc2 nextRow =>
            let recOk := sqlValToBool (evalSqlExpr db [("_next", t.columns, nextRow), (t.name, t.columns, nextRow)] none none 64 recWhere)
            if !recOk then acc2
            else
              let onOk := sqlValToBool (evalSqlExpr db [("_cte", cteColNames, curRow), ("_next", t.columns, nextRow)] none none 64 joinOn)
              if !onOk then acc2
              else
                let proj := projectRow t.columns cteCols nextRow
                if visited.any (· == proj) || acc2.any (· == proj) then acc2 else acc2 ++ [proj]
        evalRecurseAux db t cteCols cteColNames joinOn recWhere rem nextFrontier (visited ++ nextFrontier)

private def materializeCtes (db : MemDb) : List SqlCteDef → Except ApiError MemDb
  | [] => .ok db
  | d :: rest =>
      match db.findTable d.table.raw with
      | none => .error (ApiError.internal s!"unknown table `{d.table.raw}` in CTE `{d.alias.raw}`")
      | some t =>
          let (cteCols, cteRows) :=
            if d.aggs.isEmpty then
              let filtered := t.rows.filter fun r => sqlValToBool (evalSqlExpr db [(d.table.raw, t.columns, r)] none none 64 d.whereExpr)
              let sorted := sortRowsBySpecs db d.table.raw t.columns d.orderBy filtered
              let proj := sorted.map (projectRow t.columns d.cols)
              let out := sliceRows d.limit? d.offset? (if d.distinct then dedupeRows proj else proj)
              (d.cols.map (·.raw), out)
            else
              let cols := d.cols.map (·.raw) ++ (List.range d.aggs.length).map fun i => "_a" ++ toString i
              let out := evalMultiAggRows db t d.table d.cols d.aggs d.whereExpr d.having? d.orderBy d.limit? d.offset?
              (cols, out)
          materializeCtes (db.upsertTable { name := d.alias.raw, columns := cteCols, rows := cteRows }) rest

private def projectJoinTuple (bCols : List SqlIdent) (joins : List SqlJoinStep) (tuple : Array (Option (MemTable × DbRow))) : DbRow :=
  let baseCells := match tuple[0]? with
    | some (some (t0, r0)) => bCols.map (getRowCol t0.columns r0 ·.raw)
    | _ => bCols.map fun _ => .null
  let joinCells := joins.zipIdx.flatMap fun (st, i) =>
    match tuple[i + 1]? with
    | some (some (tR, rR)) => st.rightCols.map (getRowCol tR.columns rR ·.raw)
    | _ => st.rightCols.map fun _ => .null
  (baseCells ++ joinCells).toArray

private def evalInsertManyRows (db : MemDb) (t : MemTable) (tn : SqlIdent) (colNames : List SqlIdent)
    (conflictCols ret : List SqlIdent) (ignoreConflicts : Bool) (guard? : Option SqlExpr)
    (hasSingle : List DbRow → DbRow → Bool) :
    List (List SqlVal) → List DbRow → List DbRow → Nat → Except ApiError (List DbRow × List DbRow × Nat)
  | [], curRows, retAcc, aff => .ok (curRows, retAcc.reverse, aff)
  | rowVals :: rest, curRows, retAcc, aff =>
      let newRow := buildRowFromPairs t.columns (colNames.zip rowVals)
      let guardOk := guard?.all fun g =>
        sqlValToBool (evalSqlExpr db [("_v", t.columns, newRow), (tn.raw, t.columns, newRow)] none none 64 g)
      if !guardOk then
        evalInsertManyRows db t tn colNames conflictCols ret ignoreConflicts guard? hasSingle rest curRows retAcc aff
      else if ignoreConflicts then
        let hit := if !conflictCols.isEmpty then curRows.any (conflictMatches t.columns conflictCols · newRow)
                   else hasSingle curRows newRow
        if hit then
          evalInsertManyRows db t tn colNames conflictCols ret ignoreConflicts guard? hasSingle rest curRows retAcc aff
        else
          let retAcc' := if ret.isEmpty then retAcc else projectRow t.columns ret newRow :: retAcc
          evalInsertManyRows db t tn colNames conflictCols ret ignoreConflicts guard? hasSingle rest (curRows ++ [newRow]) retAcc' (aff + 1)
      else
        if hasSingle curRows newRow then
          .error ⟨409, s!"unique constraint violation on `{tn.raw}`"⟩
        else
          let retAcc' := if ret.isEmpty then retAcc else projectRow t.columns ret newRow :: retAcc
          evalInsertManyRows db t tn colNames conflictCols ret ignoreConflicts guard? hasSingle rest (curRows ++ [newRow]) retAcc' (aff + 1)

def evalSqlQuery (cfg : DbConfig) (db0 : MemDb) (q : SqlQuery) : MemDb × Except ApiError DbResult :=
  let db := db0.ensureTables cfg.tables
  let withTbl (tn : SqlIdent) (f : MemTable → MemDb × Except ApiError DbResult) :=
    (db.findTable tn.raw).elim (db, .error (ApiError.internal s!"unknown table `{tn.raw}` in in-memory evaluator")) f
  let withSchemaTbl (sc tn : SqlIdent) (f : MemTable → MemDb × Except ApiError DbResult) :=
    ((db.findTable (sc.raw ++ "." ++ tn.raw)).orElse fun _ => db.findTable tn.raw).elim
      (db, .error (ApiError.internal s!"unknown table `{sc.raw}.{tn.raw}` in in-memory evaluator")) f
  let evalWhere (t : MemTable) (tn : SqlIdent) (w : SqlExpr) (r : DbRow) : Bool := sqlValToBool (evalSqlExpr db [(tn.raw, t.columns, r)] none none 64 w)
  let filterRows (t : MemTable) (tn : SqlIdent) (w : SqlExpr) : List DbRow := t.rows.filter (evalWhere t tn w)
  let uniqueKeySets (tn : SqlIdent) : List (List SqlIdent) :=
    (cfg.tables.find? (·.name.raw == tn.raw)).elim [] fun ts =>
      let pkSets := if !ts.primaryKey.isEmpty then [ts.primaryKey]
        else (ts.columns.filter (·.isPrimaryKey)).map fun c => [c.name]
      let colUniqs := (ts.columns.filter fun c => c.isUnique && !c.isPrimaryKey).map fun c => [c.name]
      let idxUniqs := ts.indexes.filterMap fun idx =>
        if idx.isUnique && idx.whereSql?.isNone && !idx.pureCols.isEmpty then some idx.pureCols else none
      pkSets ++ colUniqs ++ idxUniqs
  let hasKeyConflict (cols : List String) (rows : List DbRow) (keySets : List (List SqlIdent)) (newRow : DbRow) : Bool :=
    keySets.any fun ks => rows.any (conflictMatches cols ks · newRow)
  let appendRow (t : MemTable) (newRow : DbRow) (ret : List SqlIdent) : MemDb × Except ApiError DbResult :=
    (db.upsertTable { t with rows := t.rows ++ [newRow] }, .ok { rows := if ret.isEmpty then #[] else #[projectRow t.columns ret newRow], affected := 1 })
  let runSelectOn (t : MemTable) (tn : SqlIdent) (cols? : Option (List SqlIdent)) (w : SqlExpr)
      (ob : List (SqlIdent × SqlOrderDir)) (lim off : Option Nat) (distinct : Bool := false)
      (oEs : List SqlOrderSpec := []) (score? : Option SqlExpr := none) :=
    let filtered := filterRows t tn w
    let sorted := if oEs.isEmpty then sortRowsBy t.columns ob filtered else sortRowsBySpecs db tn.raw t.columns oEs filtered
    let proj := sorted.map fun r =>
      let base := cols?.elim r fun cols => projectRow t.columns cols r
      match score? with
      | some se => base.push (evalSqlExpr db [(tn.raw, t.columns, r)] none none 64 se)
      | none => base
    let out := sliceRows lim off (if distinct then dedupeRows proj else proj)
    (db, .ok { rows := out.toArray, affected := out.length })
  let runSelect (tn : SqlIdent) (cols? : Option (List SqlIdent)) (w : SqlExpr)
      (ob : List (SqlIdent × SqlOrderDir)) (lim off : Option Nat) (distinct : Bool := false)
      (oEs : List SqlOrderSpec := []) (score? : Option SqlExpr := none) :=
    withTbl tn fun t => runSelectOn t tn cols? w ob lim off distinct oEs score?
  let runTransform (t : MemTable) (ret : List SqlIdent) (useRetLen : Bool) (step : DbRow → Option (Option DbRow × DbRow)) :=
    let (outRows, retRows, aff) := transformRows t.columns ret step t.rows
    (db.upsertTable { t with rows := outRows }, .ok { rows := retRows.toArray, affected := if useRetLen then retRows.length else aff })
  let withInsertGuard (tn : SqlIdent) (guard? : Option SqlExpr) (f : MemTable → MemDb × Except ApiError DbResult) :=
    withTbl tn fun t => if guard?.all (fun g => sqlValToBool (evalSqlExpr db [] none none 64 g)) then f t else (db, .ok { rows := #[], affected := 0 })
  match q with
  | .select tn cols w ob lim off distinct _ oEs score? => runSelect tn (some cols) w ob lim off distinct oEs score?
  | .selectAll tn w ob lim off => runSelect tn none w ob lim off false
  | .selectSchema sc tn cols w ob lim off => withSchemaTbl sc tn fun t => runSelectOn t tn (if cols.isEmpty then none else some cols) w ob lim off false
  | .count tn w distinctCols => withTbl tn fun t =>
      let filtered := filterRows t tn w
      let n := if distinctCols.isEmpty then filtered.length
        else (dedupeRows ((filtered.map (projectRow t.columns distinctCols)).filter fun r => r.any (· != .null))).length
      (db, .ok { rows := #[#[.int (Int.ofNat n)]], affected := 1 })
  | .countSchema sc tn w => withSchemaTbl sc tn fun t => (db, .ok { rows := #[#[.int (Int.ofNat (filterRows t tn w).length)]], affected := 1 })
  | .aggregate op tn col w => withTbl tn fun t =>
      let vals := (filterRows t tn w).filterMap fun r => sqlValToInt? (getRowCol t.columns r col.raw)
      let aggVal : SqlVal := match op, vals with
        | .sum, vs => .int (vs.foldl (· + ·) 0) | .min, [] | .max, [] => .null | .min, v :: vs => .int (vs.foldl min v) | .max, v :: vs => .int (vs.foldl max v)
      (db, .ok { rows := #[#[aggVal]], affected := 1 })
  | .groupAggregate op tn gCols aggCol? w ob lim off having? => withTbl tn fun t =>
      let insertGrp (acc : List (List SqlVal × List DbRow)) (k : List SqlVal) (r : DbRow) : List (List SqlVal × List DbRow) :=
        if acc.any (·.1 == k) then acc.map fun (k', rs) => if k' == k then (k', rs ++ [r]) else (k', rs)
        else acc ++ [(k, [r])]
      let groups := (filterRows t tn w).foldl (init := []) fun acc r =>
        insertGrp acc (gCols.map (getRowCol t.columns r ·.raw)) r
      let aggOf (grp : List DbRow) : SqlVal := match op with
        | .count => .int (Int.ofNat grp.length)
        | .sum => .int ((grp.filterMap fun r => aggCol?.bind fun c => sqlValToInt? (getRowCol t.columns r c.raw)).foldl (· + ·) 0)
        | .min | .max =>
            let pick (a b : SqlVal) := match sqlValCmp a b, op with | some .lt, .min | some .gt, .max => a | _, _ => b
            let nonNull := grp.filterMap fun r => aggCol?.bind fun c => match getRowCol t.columns r c.raw with | .null => none | v => some v
            match nonNull with | [] => .null | v :: vs => vs.foldl pick v
      let aggIdent : SqlIdent := ⟨"__qed_agg", by decide⟩
      let gColNames := gCols.map (·.raw)
      let resCols := gColNames ++ [aggIdent.raw]
      let ob' := ob.map fun | .col c d => (c, d) | .agg d => (aggIdent, d)
      let kept := groups.filterMap fun (k, grp) =>
        let av := aggOf grp
        let pass := match having? with
          | none => true
          | some h => sqlValToBool (evalSqlExpr db [(tn.raw, gColNames, k.toArray)] (some av) none 64 h)
        if pass then some (k ++ [av]).toArray else none
      let out := sliceRows lim off (sortRowsBy resCols ob' kept)
      (db, .ok { rows := out.toArray, affected := out.length })
  | .multiAgg tn gCols aggs w hav? oEs lim off => withTbl tn fun t =>
      let out := evalMultiAggRows db t tn gCols aggs w hav? oEs lim off
      (db, .ok { rows := out.toArray, affected := out.length })
  | .windowSelect tn cols wins w qualify? oEs lim off => withTbl tn fun t =>
      let out := evalWindowRows db t tn cols wins w qualify? oEs lim off
      (db, .ok { rows := out.toArray, affected := out.length })
  | .setOp first rest oEs lim off =>
      let evalArm (a : SqlSelectArm) : Except ApiError (List DbRow) :=
        match db.findTable a.table.raw with
        | none => .error (ApiError.internal s!"unknown table `{a.table.raw}` in setOp")
        | some t =>
            let rows := (filterRows t a.table a.whereExpr).map (projectRow t.columns a.cols)
            .ok (if a.distinct then dedupeRows rows else rows)
      match evalArm first with
      | .error e => (db, .error e)
      | .ok initRows =>
          let combined := rest.foldlM (init := initRows) fun acc (op, arm) => do
            let armRows ← evalArm arm
            return match op with
              | .union => dedupeRows (acc ++ armRows)
              | .unionAll => acc ++ armRows
              | .intersect => dedupeRows (acc.filter fun r => armRows.any (· == r))
              | .except => dedupeRows (acc.filter fun r => !armRows.any (· == r))
          match combined with
          | .error e => (db, .error e)
          | .ok rows =>
              let colNames := first.cols.map (·.raw)
              let sorted := if oEs.isEmpty then rows else sortRowsBySpecs db first.table.raw colNames oEs rows
              let out := sliceRows lim off sorted
              (db, .ok { rows := out.toArray, affected := out.length })
  | .recurseSelect tn cteCols outCols seedWhere joinOn recWhere maxDepth oEs lim off => withTbl tn fun t =>
      let cteColNames := cteCols.map (·.raw)
      let seeds := dedupeRows ((filterRows t tn seedWhere).map (projectRow t.columns cteCols))
      let visited := evalRecurseAux db t cteCols cteColNames joinOn recWhere maxDepth seeds seeds
      let projected := visited.map (projectRow cteColNames outCols)
      let outColNames := outCols.map (·.raw)
      let sorted := if oEs.isEmpty then projected else sortRowsBySpecs db "_cte" outColNames oEs projected
      let out := sliceRows lim off sorted
      (db, .ok { rows := out.toArray, affected := out.length })
  | .joinSelect bt bCols bWhere joins ob lim off oEs ctes =>
      match materializeCtes db ctes with
      | .error e => (db, .error e)
      | .ok dbWithCtes =>
          match dbWithCtes.findTable bt.raw with
          | none => (db, .error (ApiError.internal s!"unknown table `{bt.raw}` in in-memory evaluator"))
          | some t0 =>
              let initTuples := t0.rows.filterMap fun r0 =>
                if sqlValToBool (evalSqlExpr dbWithCtes [("_j0", t0.columns, r0), (bt.raw, t0.columns, r0)] none none 64 bWhere) then
                  some #[some (t0, r0)]
                else none
              match evalJoinSteps dbWithCtes 1 joins initTuples with
              | .error e => (db, .error e)
              | .ok tuples =>
                  let sortedTuples := if oEs.isEmpty then tuples
                    else tuples.foldl (init := []) fun acc tup => insertSortedBy (fun a b => tupleLtBySpecs dbWithCtes a b oEs) tup acc
                  let allCols := bCols.map (·.raw) ++ joins.flatMap fun st => st.rightCols.map (·.raw)
                  let projected := sortedTuples.map (projectJoinTuple bCols joins)
                  let sortedProj := if oEs.isEmpty then sortRowsBy allCols ob projected else projected
                  let out := sliceRows lim off sortedProj
                  (db, .ok { rows := out.toArray, affected := out.length })
  | .insert tn pairs ret guard? _ => withInsertGuard tn guard? fun t =>
      let newRow := buildRowFromPairs t.columns pairs
      if hasKeyConflict t.columns t.rows (uniqueKeySets tn) newRow then (db, .error ⟨409, s!"unique constraint violation on `{tn.raw}`"⟩) else appendRow t newRow ret
  | .insertOrIgnore tn pairs conflictCols ret guard? _ => withInsertGuard tn guard? fun t =>
      let newRow := buildRowFromPairs t.columns pairs
      let hit := if !conflictCols.isEmpty then t.rows.any (conflictMatches t.columns conflictCols · newRow) else hasKeyConflict t.columns t.rows (uniqueKeySets tn) newRow
      if hit then (db, .ok { rows := #[], affected := 0 }) else appendRow t newRow ret
  | .insertMany tn colNames rows conflictCols ignoreConflicts ret guard? _ => withTbl tn fun t =>
      let kSets := uniqueKeySets tn
      let hasConf (curRows : List DbRow) (nr : DbRow) : Bool := hasKeyConflict t.columns curRows kSets nr
      match evalInsertManyRows db t tn colNames conflictCols ret ignoreConflicts guard? hasConf rows t.rows [] 0 with
      | .error e => (db, .error e)
      | .ok (outRows, retRows, aff) => (db.upsertTable { t with rows := outRows }, .ok { rows := retRows.toArray, affected := aff })
  | .upsert tn pairs conflictCols updateCols conflictWhere? ret => withTbl tn fun t =>
      let newRow := buildRowFromPairs t.columns pairs
      if t.rows.any (conflictMatches t.columns conflictCols · newRow) then
        runTransform t ret true fun r =>
          if conflictMatches t.columns conflictCols r newRow && conflictWhere?.elim true (evalWhere t tn · r) then
            let r' := (t.columns.zipIdx.map fun (c, i) => if updateCols.any (·.raw == c) then getRowCol t.columns newRow c else r.toList[i]?.getD .null).toArray
            some (some r', r')
          else none
      else appendRow t newRow ret
  | .update tn sets w ret => withTbl tn fun t => runTransform t ret false fun r =>
      if evalWhere t tn w r then
        let r' := (t.columns.zipIdx.map fun (c, i) => match sets.find? (·.1.raw == c) with | some (_, ex) => evalSqlExpr db [(tn.raw, t.columns, r)] none none 64 ex | none => r.toList[i]?.getD .null).toArray
        some (some r', r')
      else none
  | .delete tn w ret => withTbl tn fun t => runTransform t ret false fun r => if evalWhere t tn w r then some (none, r) else none

/-! ### 3. Pure `ThreadProg` Evaluator (`EvalEnv`, `EvalState`, `EvalTrace`, `evalProg`) -/

structure HttpStub where (method : String := "") (url : String) (resp : Except ApiError OutboundResp) (once : Bool := false) deriving Inhabited
def HttpStub.ok (method url : String) (status : UInt32 := 200) (body : String := "") (headers : List (String × String) := []) (once : Bool := false) : HttpStub :=
  { method, url, resp := .ok { status, body := body.toUTF8, headers }, once }
def HttpStub.err (method url : String) (code : Nat := 502) (msg : String := "upstream error") (once : Bool := false) : HttpStub :=
  { method, url, resp := .error { code, message := msg }, once }

private def stubMatches (s : HttpStub) (req : OutboundReq) : Bool :=
  (s.method.isEmpty || Qed.Str.toUpper s.method == Qed.Str.toUpper req.method) && (req.url == s.url || req.pathAndQuery == s.url || Qed.Str.startsWith req.url s.url)
private def matchHttpStub (req : OutboundReq) : List HttpStub → Option (Except ApiError OutboundResp × List HttpStub)
  | [] => none
  | s :: rest => if stubMatches s req then some (s.resp, if s.once || rest.any (stubMatches · req) then rest else s :: rest) else (matchHttpStub req rest).map fun (r, rest') => (r, s :: rest')

structure ProcStub where
  (cmd : String) (argsPrefix : List String := []) (resp : Except ApiError ProcOutput) (once : Bool := false)
deriving Inhabited

private def procStubMatches (s : ProcStub) (cmd : String) (args : Array String) : Bool :=
  s.cmd == cmd && (args.toList.take s.argsPrefix.length == s.argsPrefix)
private def matchProcStub (cmd : String) (args : Array String) : List ProcStub → Option (Except ApiError ProcOutput × List ProcStub)
  | [] => none
  | s :: rest =>
      if procStubMatches s cmd args then some (s.resp, if s.once || rest.any (procStubMatches · cmd args) then rest else s :: rest)
      else (matchProcStub cmd args rest).map fun (r, rest') => (r, s :: rest')

structure EvalEnv where (envVars : List (String × String) := []) (nowMs : UInt64 := 1700000000000) deriving Inhabited

structure EvalTrace where
  (httpCalls : List OutboundReq := []) (dbQueries : List SqlQuery := []) (cookies : List SetCookie := [])
  (sseEvents : List SseEvent := []) (wsBroadcasts : List WsEmit := []) (encryptCount decryptCount : Nat := 0)
  (sleptMs : Nat := 0) (procCalls : List (String × Array String × Option String) := [])
deriving Inhabited

structure EvalState (σ : Type) where
  (shared : σ) (db : MemDb := []) (httpStubs : List HttpStub := []) (txSaved : List (UInt64 × MemDb) := [])
  (nextTxId : UInt64 := 1) (rngCounter : Nat := 0) (nowOffsetMs : UInt64 := 0)
  (memFs : List (String × ByteArray) := []) (memDirs : List String := []) (procStubs : List ProcStub := []) (tmpCounter : Nat := 0)
  (trace : EvalTrace := {})
deriving Inhabited

structure EvalResult (σ α : Type) where (value : α) (state : EvalState σ) deriving Inhabited

private def stepEffect {σ : Type} (env : EvalEnv) (st : EvalState σ) (eff : ServerEffect) : EvalState σ × eff.Resp :=
  let withTr {α : Type} (f : EvalTrace → EvalTrace) (r : α) := ({ st with trace := f st.trace }, r)
  match eff with
  | .httpCall req =>
      let tr := { st.trace with httpCalls := st.trace.httpCalls ++ [req] }
      match matchHttpStub req st.httpStubs with
      | some (resp, stubs') => ({ st with httpStubs := stubs', trace := tr }, resp)
      | none => ({ st with trace := tr }, .error (ApiError.internal s!"unmocked HTTP {req.method} {req.url}"))
  | .dbExec cfg q _ | .dbTxExec cfg _ q => let (db', res) := evalSqlQuery cfg st.db q; ({ st with db := db', trace := { st.trace with dbQueries := st.trace.dbQueries ++ [q] } }, res)
  | .dbExecDdl cfg => ({ st with db := st.db.ensureTables cfg.tables }, .ok ())
  | .dbTxBegin cfg _ => let db' := st.db.ensureTables cfg.tables; let tid := st.nextTxId; ({ st with db := db', txSaved := (tid, db') :: st.txSaved, nextTxId := tid + 1 }, .ok tid)
  | .dbTxCommit _ tid => ({ st with txSaved := st.txSaved.filter (·.1 != tid) }, .ok ())
  | .dbTxRollback _ tid => (st.txSaved.lookup tid).elim (st, ()) fun saved => ({ st with db := saved, txSaved := st.txSaved.filter (·.1 != tid) }, ())
  | .setCookie c => withTr (fun t => { t with cookies := t.cookies ++ [c] }) ()
  | .sendSse ev => withTr (fun t => { t with sseEvents := t.sseEvents ++ [ev] }) ()
  | .wsBroadcast tp p => withTr (fun t => { t with wsBroadcasts := t.wsBroadcasts ++ [{ topic := tp, payload := p }] }) ()
  | .readEnv v => (st, env.envVars.lookup v) | .nowMs => (st, env.nowMs + st.nowOffsetMs)
  | .sleep ms => ({ st with nowOffsetMs := st.nowOffsetMs + ms.toUInt64, trace := { st.trace with sleptMs := st.trace.sleptMs + ms } }, ())
  | .randomHex n => ({ st with rngCounter := st.rngCounter + 1 }, mockRandomHex st.rngCounter n)
  | .randomBytes n => ({ st with rngCounter := st.rngCounter + 1 }, mockRandomBytes st.rngCounter n)
  | .hmacSha256 k m => (st, mockHmacSha256 k m) | .sha256 d => (st, mockSha256 d) | .constEq a b => (st, a == b)
  | .aeadEncrypt kEnv fb? aad pt => withTr (fun t => { t with encryptCount := t.encryptCount + 1 }) (mockAeadEncrypt env.envVars kEnv fb? aad pt)
  | .aeadDecrypt kEnv fb? aad ct => withTr (fun t => { t with decryptCount := t.decryptCount + 1 }) (mockAeadDecrypt env.envVars kEnv fb? aad ct)
  | .procExec cmd args cwd? _env =>
      let tr := { st.trace with procCalls := st.trace.procCalls ++ [(cmd, args, cwd?)] }
      match matchProcStub cmd args st.procStubs with
      | some (resp, stubs') => ({ st with procStubs := stubs', trace := tr }, resp)
      | none => ({ st with trace := tr }, .error (ApiError.internal s!"unmocked Proc.exec `{cmd}`"))
  | .fsRead path =>
      match st.memFs.lookup path with
      | some bs => (st, .ok bs)
      | none => (st, .error (ApiError.notFound s!"file not found: {path}"))
  | .fsWrite path data => ({ st with memFs := (path, data) :: st.memFs.filter (·.1 != path) }, .ok ())
  | .fsMkdirAll path => ({ st with memDirs := if st.memDirs.contains path then st.memDirs else path :: st.memDirs }, .ok ())
  | .fsRemoveAll path =>
      let pfx := path ++ "/"
      ({ st with memFs := st.memFs.filter fun (k, _) => k != path && !Qed.Str.startsWith k pfx,
                 memDirs := st.memDirs.filter fun d => d != path && !Qed.Str.startsWith d pfx }, .ok ())
  | .fsExists path => (st, st.memFs.any (·.1 == path) || st.memDirs.contains path)
  | .fsMktempDir pfx =>
      let dir := s!"/tmp/{pfx}{st.tmpCounter}"
      ({ st with tmpCounter := st.tmpCounter + 1, memDirs := dir :: st.memDirs }, .ok dir)

def evalProg {σ α : Type} (env : EvalEnv) (st : EvalState σ) : ThreadProg σ α → EvalResult σ α
  | .pure a => ⟨a, st⟩ | .io eff k => let (st', resp) := stepEffect env st eff; evalProg env st' (k resp)
  | .atomic step next => let s0 := st.shared; evalProg env { st with shared := step s0 } (next s0)

def setNow (e : EvalEnv) (ms : UInt64) : EvalEnv := { e with nowMs := ms }
def setEnvVar (e : EvalEnv) (k v : String) : EvalEnv := { e with envVars := (k, v) :: e.envVars }
def setSession (c : RequestCtx) (b : Bool) : RequestCtx :=
  c.withAuth (AuthToken.ofRaw c.auth.principal c.auth.claims (if b then .session else .bearer))
def setQuery (c : RequestCtx) (q : String) : RequestCtx := { c with query := q }
def setBody (c : RequestCtx) (b : String) : RequestCtx := { c with body := b }
def setHeader (c : RequestCtx) (k v : String) : RequestCtx := { c with headers := (k, v) :: c.headers }
def setRole (c : RequestCtx) (r : String) : RequestCtx :=
  c.withAuth (AuthToken.ofRaw c.auth.principal (("role", r) :: c.auth.claims) c.auth.authMethod)
def setUser (c : RequestCtx) : Option String → RequestCtx
  | none => c.withAuth (AuthToken.ofRaw .anonymous c.auth.claims .none)
  | some u => c.withAuth (AuthToken.ofRaw (.user u) c.auth.claims (if c.auth.authMethod == .none then .bearer else c.auth.authMethod))
def setPrincipal (c : RequestCtx) (p : Principal) : RequestCtx := c.withAuth (AuthToken.ofPrincipal p)
def setShared {σ : Type} (s : EvalState σ) (v : σ) : EvalState σ := { s with shared := v }
def pushHttpStub {σ : Type} (s : EvalState σ) (stub : HttpStub) : EvalState σ := { s with httpStubs := s.httpStubs ++ [stub] }
def pushProcStub {σ : Type} (s : EvalState σ) (stub : ProcStub) : EvalState σ := { s with procStubs := s.procStubs ++ [stub] }
def seedMemFile {σ : Type} (s : EvalState σ) (path content : String) : EvalState σ :=
  { s with memFs := (path, content.toUTF8) :: s.memFs.filter (·.1 != path) }
def seedDbRows {σ Row : Type} (s : EvalState σ) (tbl : String) (sch : TableSchema) (enc : Row → List (SqlIdent × SqlVal)) (rows : List Row) : EvalState σ :=
  { s with db := s.db.seedEncoded tbl (sch.columns.map (·.name.raw)) (rows.map enc) }
def httpStatus : Except ApiError (Option HttpResponse) → Nat | .ok (some r) => r.status | .ok none => 404 | .error e => e.code
def httpBody : Except ApiError (Option HttpResponse) → String | .ok (some r) => (String.fromUTF8? r.body).getD "" | .ok none => "" | .error e => e.message
def isOk {ε α : Type} : Except ε α → Bool | .ok _ => true | .error _ => false
def isOkEq {ε α : Type} [DecidableEq α] (v : α) : Except ε α → Bool | .ok x => decide (x = v) | .error _ => false
def isHttpOk {ε α : Type} : Except ε (Option α) → Bool | .ok (some _) => true | _ => false
def isHttpOkEq {ε α : Type} [DecidableEq α] (v : α) : Except ε (Option α) → Bool | .ok (some x) => decide (x = v) | _ => false
def isErr {ε α : Type} : Except ε α → Bool | .error _ => true | .ok _ => false
def isErrCode {α : Type} (code : Nat) : Except ApiError α → Bool | .error e => e.code == code | .ok _ => false

end Qed.Server.Eval
