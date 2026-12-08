module
prelude
public import Qed.Prelude
public import Qed.Server.Core

@[expose] public section

namespace Qed.Server.Eval
open Qed Qed.Server Qed.Server.Db

/-! ## Pure Kernel-Reducible `ThreadProg` & In-Memory SQL Evaluator (`Qed.Server.Eval`) -/

def prngBytesAux (seed : Nat) : Nat → List UInt8 → List UInt8
  | 0, acc => acc.reverse | n + 1, acc => prngBytesAux (seed + 1) n (UInt8.ofNat ((seed * 31 + n * 17 + 7) % 256) :: acc)
def mockRandomBytes (counter : Nat) (bytes : UInt32) : ByteArray := ByteArray.mk (prngBytesAux (counter + 1) bytes.toNat []).toArray
def mockRandomHex (counter : Nat) (bytes : UInt32) : String := Proto.encodeHex (mockRandomBytes counter bytes)

def encodeLenPrefix (bs : List UInt8) : List UInt8 := [UInt8.ofNat ((bs.length / 256) % 256), UInt8.ofNat (bs.length % 256)] ++ bs
def decodeLenPrefix : List UInt8 → Option (List UInt8 × List UInt8)
  | hi :: lo :: rest => let n := hi.toNat * 256 + lo.toNat; if rest.length < n then none else some (rest.take n, rest.drop n)
  | _ => none
def resolveMockKey (envVars : List (String × String)) (keyEnv : String) (fallback? : Option String) : Except ApiError String :=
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

def buildRowFromPairs (cols : List String) (pairs : List (SqlIdent × SqlVal)) : DbRow :=
  (cols.map fun c => (pairs.find? (·.1.raw == c)).map Prod.snd |>.getD .null).toArray
def MemDb.seedEncoded (db : MemDb) (tblName : String) (cols : List String) (encodedRows : List (List (SqlIdent × SqlVal))) : MemDb :=
  let newRows := encodedRows.map (buildRowFromPairs cols)
  match db.findTable tblName with
  | some existing => db.upsertTable { existing with rows := existing.rows ++ newRows }
  | none => db ++ [{ name := tblName, columns := cols, rows := newRows }]

def getRowCol (cols : List String) (row : DbRow) (name : String) : SqlVal := (cols.findIdx? (· == name)).bind (row.toList[·]?) |>.getD .null
def sqlValToBool : SqlVal → Bool | .bool b => b | .int i => i != 0 | .text s => s == "true" || s == "1" | _ => false
def sqlValToInt? : SqlVal → Option Int | .int i => some i | .bool b => some (if b then 1 else 0) | .text s => Qed.Str.parseInt? s | _ => none
def intToFloat (i : Int) : Float := if i >= 0 then Float.ofNat i.toNat else -(Float.ofNat (-i).toNat)
def sqlValToFloat? : SqlVal → Option Float
  | .float b => some (Float.ofBits b) | .int i => some (intToFloat i) | .text s => Qed.Str.parseFloat? s | _ => none
def cmpFloat (a b : Float) : Ordering := if a < b then .lt else if a > b then .gt else .eq
def sqlValCmp : SqlVal → SqlVal → Option Ordering
  | .int x, .int y => some (compare x y) | .float x, .float y => some (cmpFloat (Float.ofBits x) (Float.ofBits y))
  | .int x, .float y => some (cmpFloat (intToFloat x) (Float.ofBits y)) | .float x, .int y => some (cmpFloat (Float.ofBits x) (intToFloat y))
  | .text x, .text y => some (compare x y) | .bool x, .bool y => some (compare x y) | _, _ => none
def sqlValToArrElem : SqlVal → Option String
  | .null => none | .int i => some (toString i) | .bool b => some (if b then "t" else "f")
  | .float b => some (toString (Float.ofBits b)) | .text s => some s | .bytes bs => some ("\\x" ++ Proto.encodeHex bs)

def parseVecFloats? (raw : String) : Option (Array Float) :=
  let t := Qed.Str.trim raw
  if !(t.startsWith "[" && t.endsWith "]") then none
  else
    let inner := Qed.Str.trim (Qed.Str.drop (Qed.Str.take t (Qed.Str.charLen t - 1)) 1)
    ((if inner.isEmpty then [] else Qed.Str.splitChar inner ',').mapM Qed.Str.parseFloat?).map List.toArray

def evalVecOp (op : SqlFn2) (a b : Array Float) : Float :=
  if a.size != b.size then 0.0
  else
    let rec go (i : Nat) (dot aa bb sq : Float) : Float × Float × Float × Float :=
      if h : i < a.size then
        let (x, y) := (a[i], b[i]!); let d := x - y
        go (i + 1) (dot + x * y) (aa + x * x) (bb + y * y) (sq + d * d)
      else (dot, aa, bb, sq)
    let (dot, aa, bb, sq) := go 0 0.0 0.0 0.0 0.0
    match op with
    | .vecL2 => Float.sqrt sq | .vecIp => -dot
    | .vecCosine => let denom := Float.sqrt aa * Float.sqrt bb; if denom == 0.0 then 1.0 else 1.0 - dot / denom
    | _ => 0.0

def lookupEnvCol (env : List (String × List String × DbRow)) (tbl? : Option String) (col : String) : SqlVal :=
  ((tbl?.bind fun t => env.find? (·.1 == t)) <|> env.head?).elim .null fun (_, cols, row) => getRowCol cols row col

def evalBinOp (op : SqlBinOp) (lv rv : SqlVal) : SqlVal :=
  let cmpOk (ok : Ordering → Bool) := .bool ((sqlValCmp lv rv).map ok |>.getD false)
  let numOp (fi : Int → Int → Int) (ff : Float → Float → Float) : SqlVal :=
    match lv, rv with
    | .float _, _ | _, .float _ => match sqlValToFloat? lv, sqlValToFloat? rv with | some a, some b => SqlVal.ofFloat (ff a b) | _, _ => .null
    | _, _ => match sqlValToInt? lv, sqlValToInt? rv with | some a, some b => .int (fi a b) | _, _ => .null
  match op with
  | .eq => .bool (lv == rv) | .ne => .bool (lv != rv) | .lt => cmpOk (· == .lt) | .le => cmpOk (· != .gt)
  | .gt => cmpOk (· == .gt) | .ge => cmpOk (· != .lt)
  | .add => numOp (· + ·) (· + ·) | .sub => numOp (· - ·) (· - ·) | .mul => numOp (· * ·) (· * ·) | .and | .or => .bool false

def evalAggOnRows (k : SqlAggKind) (col? : Option SqlIdent) (sep : SqlVal) (cols : List String) (rows : List DbRow) (sumEmptyZero : Bool := false) : SqlVal :=
  let colNonNull := rows.filterMap fun r => col?.bind fun c => match getRowCol cols r c.raw with | .null => none | v => some v
  match k with
  | .count => .int (Int.ofNat (match col? with | none => rows.length | some _ => colNonNull.length))
  | .sum =>
      if colNonNull.isEmpty then if sumEmptyZero then .int 0 else .null
      else if colNonNull.any (· matches .float _) then SqlVal.ofFloat ((colNonNull.filterMap sqlValToFloat?).foldl (· + ·) 0.0)
      else .int ((colNonNull.filterMap sqlValToInt?).foldl (· + ·) 0)
  | .avg =>
      let fs := colNonNull.filterMap sqlValToFloat?
      if fs.isEmpty then .null else SqlVal.ofFloat (fs.foldl (· + ·) 0.0 / Float.ofNat fs.length)
  | .min | .max =>
      let pick (a b : SqlVal) := match sqlValCmp a b, k with | some .lt, .min | some .gt, .max => a | _, _ => b
      match colNonNull with | [] => .null | v :: vs => vs.foldl pick v
  | .arrayAgg => if rows.isEmpty then .null else col?.elim .null fun c => .text (encodePgArray (rows.map fun r => getRowCol cols r c.raw))
  | .stringAgg =>
      let sepStr := match sep with | .text s => s | _ => ","
      let ss := colNonNull.filterMap fun | .text s => some s | _ => none
      if ss.isEmpty then .null else .text (Qed.Str.intercalate sepStr ss)

def evalSqlExpr (db : MemDb) (env : List (String × List String × DbRow)) (aggVal? : Option SqlVal := none)
    (grpCtx? : Option (String × List String × List DbRow) := none) : Nat → SqlExpr → SqlVal
  | 0, _ => .bool false
  | fuel + 1, e =>
      let recEv := evalSqlExpr db env aggVal? grpCtx? fuel
      let text2 (l r : SqlExpr) (fb : SqlVal) (f : String → String → SqlVal) : SqlVal :=
        match recEv l, recEv r with | .text a, .text b => f a b | _, _ => fb
      let strOp (l r : SqlExpr) (f : String → String → Bool) : SqlVal := text2 l r (.bool false) fun a b => .bool (f a b)
      let arr2 (l r : SqlExpr) (f : List (Option String) → List (Option String) → Bool) : SqlVal :=
        text2 l r (.bool false) fun sa sb => match parsePgArray sa, parsePgArray sb with | .ok a, .ok b => .bool (f a b) | _, _ => .bool false
      let ftsDoc (cs : List SqlIdent) : String :=
        Qed.Str.intercalate " " (cs.map fun c => match lookupEnvCol env none c.raw with | .text s => s | _ => "")
      match e with
      | .litTrue => .bool true | .litFalse => .bool false | .param v => v
      | .col c => lookupEnvCol env none c.raw | .qualCol tbl c => lookupEnvCol env (some tbl.raw) c.raw
      | .not inner => .bool (!sqlValToBool (recEv inner)) | .isNull inner => .bool (recEv inner == .null) | .isNotNull inner => .bool (recEv inner != .null)
      | .strLen inner => match recEv inner with | .text s => .int (Int.ofNat (Qed.Str.charLen s)) | .bytes bs => .int (Int.ofNat bs.size) | _ => .int 0
      | .lower inner => match recEv inner with | .text s => .text (Qed.Str.toLower s) | v => v
      | .upper inner => match recEv inner with | .text s => .text (Qed.Str.toUpper s) | v => v
      | .startsWith l r => strOp l r Qed.Str.startsWith | .contains l r => strOp l r Qed.Str.contains
      | .like l r => strOp l r Qed.Str.like | .ilike l r => strOp l r Qed.Str.ilike
      | .inList l vs => let lv := recEv l; .bool (vs.any (· == lv))
      | .fn1 .neg inner => match recEv inner with | .int i => .int (-i) | .float b => SqlVal.ofFloat (-(Float.ofBits b)) | _ => .null
      | .fn1 .arrLen inner => match recEv inner with | .text s => (parsePgArray s).toOption.elim (.int 0) fun es => .int (Int.ofNat es.length) | _ => .int 0
      | .fn2 .coalesce l r => match recEv l with | .null => recEv r | v => v
      | .fn2 .regex l r => strOp l r Qed.Str.regexMatch | .fn2 .iregex l r => strOp l r Qed.Str.iregexMatch
      | .fn2 .jsonbGetText l r => text2 l r .null fun js k => (Qed.Json.parse js).toOption.bind (·.getText k) |>.elim .null .text
      | .fn2 .jsonbHasKey l r => text2 l r (.bool false) fun js k => .bool ((Qed.Json.parse js).toOption.any (·.hasKey k))
      | .fn2 .jsonbContains l r => text2 l r (.bool false) fun js ss => match Qed.Json.parse js, Qed.Json.parse ss with | .ok j, .ok sub => .bool (j.contains sub) | _, _ => .bool false
      | .fn2 .arrElemIn l r => match recEv r with | .text s => .bool ((parsePgArray s).toOption.any (·.contains (sqlValToArrElem (recEv l)))) | _ => .bool false
      | .fn2 .arrContains l r => arr2 l r fun a b => b.all (a.contains ·)
      | .fn2 .arrOverlaps l r => arr2 l r fun a b => a.any (b.contains ·)
      | .fn2 .trgmSim l r => text2 l r (SqlVal.ofFloat 0.0) fun a b => SqlVal.ofFloat (Qed.Str.similar a b)
      | .fn2 op l r => text2 l r .null fun sa sb => match parseVecFloats? sa, parseVecFloats? sb with | some va, some vb => SqlVal.ofFloat (evalVecOp op va vb) | _, _ => .null
      | .ftsMatch _ cs q => match recEv q with | .text qs => .bool (Qed.Str.ftsMatch (ftsDoc cs) qs) | _ => .bool false
      | .ftsRank _ cs q => match recEv q with | .text qs => SqlVal.ofFloat (Qed.Str.ftsRank (ftsDoc cs) qs) | _ => SqlVal.ofFloat 0.0
      | .existsSubquery subTbl al pred => (db.findTable subTbl.raw).elim (.bool false) fun st => .bool (st.rows.any fun r => sqlValToBool (evalSqlExpr db ((al.raw, st.columns, r) :: env) none none fuel pred))
      | .rlsFnCall0 _ fb | .rlsFnCall _ _ fb => recEv fb
      | .rlsArgPair _ _ => .null
      | .groupAgg _ _ => aggVal?.getD .null
      | .aggExpr k c? => grpCtx?.elim .null fun (_, gCols, grp) => evalAggOnRows k c? (.text ",") gCols grp
      | .aggFiltered k c? flt => grpCtx?.elim .null fun (gTn, gCols, grp) => evalAggOnRows k c? (.text ",") gCols (grp.filter fun r => sqlValToBool (evalSqlExpr db [(gTn, gCols, r)] none none fuel flt))
      | .aggString c sep => grpCtx?.elim .null fun (_, gCols, grp) => evalAggOnRows .stringAgg (some c) sep gCols grp
      | .binOp .and l r => .bool (sqlValToBool (recEv l) && sqlValToBool (recEv r))
      | .binOp .or l r => .bool (sqlValToBool (recEv l) || sqlValToBool (recEv r)) | .binOp op l r => evalBinOp op (recEv l) (recEv r)

def evalRow (db : MemDb) (env : List (String × List String × DbRow)) (e : SqlExpr) : SqlVal := evalSqlExpr db env none none 64 e
def evalPred (db : MemDb) (env : List (String × List String × DbRow)) (e : SqlExpr) : Bool := sqlValToBool (evalRow db env e)

@[noinline, nospecialize] def insertSortedBy {α : Type} (lt : α → α → Bool) (x : α) : List α → List α | [] => [x] | y :: ys => if lt x y then x :: y :: ys else y :: insertSortedBy lt x ys
@[noinline, nospecialize] def sortBy {α : Type} (lt : α → α → Bool) (xs : List α) : List α := xs.foldl (init := []) fun acc x => insertSortedBy lt x acc
def cmpSqlOrderVals (va vb : SqlVal) (dir : SqlOrderDir) (nulls : SqlNullsOrder := .default) : Option Bool :=
  match sqlValCmp va vb, dir with
  | some .lt, .asc | some .gt, .desc => some true | some .gt, .asc | some .lt, .desc => some false | some .eq, _ => none
  | none, _ =>
      if va == SqlVal.null && vb == SqlVal.null then none
      else some (if (match nulls with | .first => true | .last => false | .default => dir == SqlOrderDir.desc) then va == SqlVal.null else vb == SqlVal.null)
@[noinline, nospecialize] def lexLt {α β : Type} (valOf : α → β → SqlVal) (dirOf : β → SqlOrderDir) (nullsOf : β → SqlNullsOrder) (a b : α) : List β → Bool
  | [] => false
  | s :: rest => match cmpSqlOrderVals (valOf a s) (valOf b s) (dirOf s) (nullsOf s) with | some res => res | none => lexLt valOf dirOf nullsOf a b rest
def sortRowsBy (cols : List String) (obs : List (SqlIdent × SqlOrderDir)) (rows : List DbRow) : List DbRow :=
  if obs.isEmpty then rows else sortBy (fun a b => lexLt (fun r s => getRowCol cols r s.1.raw) (·.2) (fun _ => .default) a b obs) rows
@[noinline, nospecialize] def sortBySpecs {α : Type} (evalSpec : α → SqlExpr → SqlVal) (oEs : List SqlOrderSpec) (xs : List α) : List α :=
  if oEs.isEmpty then xs else sortBy (fun a b => lexLt (fun x s => evalSpec x s.expr) (·.dir) (·.nulls) a b oEs) xs
def sortRowsBySpecs (db : MemDb) (tn : String) (cols : List String) (oEs : List SqlOrderSpec) (rows : List DbRow) : List DbRow :=
  sortBySpecs (fun r e => evalRow db [(tn, cols, r)] e) oEs rows

@[noinline, nospecialize] def groupByKey {α κ : Type} [BEq κ] (keyOf : α → κ) (xs : List α) : List (κ × List α) :=
  xs.foldl (init := []) fun acc x =>
    let k := keyOf x
    if acc.any (·.1 == k) then acc.map fun (k', rs) => if k' == k then (k', rs ++ [x]) else (k', rs) else acc ++ [(k, [x])]
def dedupeRowsAux : List DbRow → List DbRow → List DbRow
  | [], acc => acc.reverse | r :: rs, acc => if acc.any (· == r) then dedupeRowsAux rs acc else dedupeRowsAux rs (r :: acc)
def dedupeRows (rows : List DbRow) : List DbRow := dedupeRowsAux rows []
def sliceRows (limit? offset? : Option Nat) (rows : List DbRow) : List DbRow := let a := offset?.elim rows rows.drop; limit?.elim a a.take
def projectRow (cols : List String) (proj : List SqlIdent) (row : DbRow) : DbRow := (proj.map (getRowCol cols row ·.raw)).toArray
def conflictMatches (cols : List String) (conflictCols : List SqlIdent) (existing candidate : DbRow) : Bool :=
  !conflictCols.isEmpty && conflictCols.all fun cc => let ev := getRowCol cols existing cc.raw; ev != .null && ev == getRowCol cols candidate cc.raw
def transformRows (cols : List String) (ret : List SqlIdent) (step : DbRow → Option (Option DbRow × DbRow)) : List DbRow → List DbRow × List DbRow × Nat
  | [] => ([], [], 0)
  | r :: rs =>
      let (tailRows, tailRet, tailAff) := transformRows cols ret step rs
      match step r with
      | none => (r :: tailRows, tailRet, tailAff)
      | some (kept?, retSrc) => (kept?.elim tailRows (· :: tailRows), if ret.isEmpty then tailRet else projectRow cols ret retSrc :: tailRet, tailAff + 1)

def tupleEnv (tuple : Array (Option (MemTable × DbRow))) : List (String × List String × DbRow) :=
  tuple.toList.zipIdx.map fun (entry?, i) => match entry? with | some (t, r) => ("_j" ++ toString i, t.columns, r) | none => ("_j" ++ toString i, [], #[])

def evalJoinSteps (db : MemDb) (idx : Nat) :
    List SqlJoinStep → List (Array (Option (MemTable × DbRow))) → Except ApiError (List (Array (Option (MemTable × DbRow))))
  | [], acc => .ok acc
  | st :: rest, acc =>
      (db.findTable st.rightTable.raw).elim (.error (ApiError.internal s!"unknown table `{st.rightTable.raw}` in in-memory evaluator")) fun tR =>
        let rAl := "_j" ++ toString idx
        let validR := tR.rows.zipIdx.filter fun (rr, _) => evalPred db [(rAl, tR.columns, rr), (st.rightTable.raw, tR.columns, rr)] st.rightWhere
        let stepMatch (tuple : Array (Option (MemTable × DbRow))) (rr : DbRow) : Bool := match st.onExpr? with
          | some onE => evalPred db ((rAl, tR.columns, rr) :: (st.rightTable.raw, tR.columns, rr) :: tupleEnv tuple) onE
          | none => let lv := match tuple[st.leftAliasIdx]? with | some (some (tL, rL)) => getRowCol tL.columns rL st.leftJoinCol.raw | _ => .null
                    let rv := getRowCol tR.columns rr st.rightJoinCol.raw; lv != .null && rv != .null && rv == lv
        let (nextAcc, matchedRIdxs) := acc.foldl (init := ([], ([] : List Nat))) fun (outAcc, seenR) tuple =>
          let hits := validR.filter fun (rr, _) => stepMatch tuple rr
          let seenR' := hits.foldl (init := seenR) fun s (_, ri) => if s.contains ri then s else ri :: s
          let rowsForTuple := if hits.isEmpty && !(st.kind matches .inner) then [tuple.push none] else hits.map fun (rr, _) => tuple.push (some (tR, rr))
          (outAcc ++ rowsForTuple, seenR')
        let withUnmatchedR := if !(st.kind matches .full) then nextAcc else
          let pad := Array.replicate idx (none : Option (MemTable × DbRow))
          nextAcc ++ validR.filterMap fun (rr, ri) => if matchedRIdxs.contains ri then none else some (pad.push (some (tR, rr)))
        evalJoinSteps db (idx + 1) rest withUnmatchedR

def evalMultiAggRows (db : MemDb) (t : MemTable) (tn : SqlIdent) (gCols : List SqlIdent) (aggs : List SqlAggSpec)
    (w : SqlExpr) (hav? : Option SqlExpr) (oEs : List SqlOrderSpec) (lim off : Option Nat) : List DbRow :=
  let (filtered, gColNames) := (t.rows.filter fun r => evalPred db [(tn.raw, t.columns, r)] w, gCols.map (·.raw))
  let groups := if gCols.isEmpty then [([], filtered)] else groupByKey (fun r => gCols.map (getRowCol t.columns r ·.raw)) filtered
  let evalGrp (g : List SqlVal × List DbRow) (e : SqlExpr) : SqlVal := evalSqlExpr db [(tn.raw, gColNames, g.1.toArray)] none (some (tn.raw, t.columns, g.2)) 64 e
  sliceRows lim off ((sortBySpecs evalGrp oEs (hav?.elim groups fun h => groups.filter fun g => sqlValToBool (evalGrp g h))).map fun (k, grp) =>
    (k ++ aggs.map fun a => evalSqlExpr db [] none (some (tn.raw, t.columns, grp)) 64 a.toSqlExpr).toArray)

def winKindToAgg? : SqlWinKind → Option SqlAggKind
  | .count => some .count | .sum => some .sum | .avg => some .avg | .min => some .min | .max => some .max | _ => none

def evalWindowRows (db : MemDb) (t : MemTable) (tn : SqlIdent) (cols : List SqlIdent) (wins : List SqlWinSpec)
    (w : SqlExpr) (qualify? : Option SqlExpr) (oEs : List SqlOrderSpec) (lim off : Option Nat) : List DbRow :=
  let indexed := (t.rows.filter fun r => evalPred db [(tn.raw, t.columns, r)] w).zipIdx
  let evalOneWin (win : SqlWinSpec) : Array SqlVal :=
    (groupByKey (fun item => win.partitionBy.map (getRowCol t.columns item.1 ·.raw)) indexed).foldl (init := Array.replicate indexed.length SqlVal.null) fun outArr (_, part0) =>
      let part := sortBySpecs (fun item e => evalRow db [(tn.raw, t.columns, item.1)] e) win.orderBy part0
      let (orderKeys, partRows, pArr) := ((part.map fun (r, _) => win.orderBy.map fun sp => evalRow db [(tn.raw, t.columns, r)] sp.expr).toArray, part.map Prod.fst, part.toArray)
      let off := win.offset?.getD 1
      (List.range pArr.size).foldl (init := outArr) fun arr pos =>
        let (_, origIdx) := pArr[pos]!
        let v : SqlVal := match winKindToAgg? win.kind, win.kind with
          | some ak, _ =>
              let rows := if win.orderBy.isEmpty then partRows else
                let myKey := orderKeys[pos]!
                let lastSame := (List.range pArr.size).reverse.find? (orderKeys[·]! == myKey) |>.getD pos
                partRows.take (lastSame + 1)
              evalAggOnRows ak win.col? (.text ",") t.columns rows
          | none, .rowNumber => .int (Int.ofNat (pos + 1))
          | none, .rank =>
              let myKey := orderKeys[pos]!
              let firstSame := (List.range (pos + 1)).find? (orderKeys[·]! == myKey) |>.getD pos
              .int (Int.ofNat (firstSame + 1))
          | none, .denseRank =>
              let myKey := orderKeys[pos]!
              .int (Int.ofNat (((List.range pos).foldl (init := ([] : List (List SqlVal))) fun ds j => let kj := orderKeys[j]!; if kj == myKey || ds.contains kj then ds else kj :: ds).length + 1))
          | none, .lag => if pos >= off then win.col?.elim .null fun c => getRowCol t.columns pArr[pos - off]!.1 c.raw else .null
          | none, .lead => if pos + off < pArr.size then win.col?.elim .null fun c => getRowCol t.columns pArr[pos + off]!.1 c.raw else .null
          | none, _ => .null
        arr.set! origIdx v
  let (winCols, outColNames) := (wins.map evalOneWin, cols.map (·.raw) ++ (List.range wins.length).map fun i => "_w" ++ toString i)
  let enriched := indexed.map fun (r, idx) => (cols.map (getRowCol t.columns r ·.raw) ++ winCols.map fun arr => arr[idx]?.getD .null).toArray
  sliceRows lim off (sortRowsBySpecs db "_w" outColNames oEs (qualify?.elim enriched fun qE => enriched.filter fun r => evalPred db [("_w", outColNames, r)] qE))

def evalRecurseAux (db : MemDb) (t : MemTable) (cteCols : List SqlIdent) (cteColNames : List String)
    (joinOn recWhere : SqlExpr) : Nat → List DbRow → List DbRow → List DbRow
  | 0, _, visited => visited
  | rem + 1, frontier, visited =>
      if frontier.isEmpty then visited else
        let nextFrontier := frontier.foldl (init := ([] : List DbRow)) fun acc curRow =>
          t.rows.foldl (init := acc) fun acc2 nextRow =>
            if !evalPred db [("_next", t.columns, nextRow), (t.name, t.columns, nextRow)] recWhere ||
               !evalPred db [("_cte", cteColNames, curRow), ("_next", t.columns, nextRow)] joinOn then acc2
            else let proj := projectRow t.columns cteCols nextRow; if visited.any (· == proj) || acc2.any (· == proj) then acc2 else acc2 ++ [proj]
        evalRecurseAux db t cteCols cteColNames joinOn recWhere rem nextFrontier (visited ++ nextFrontier)

def materializeCtes (db : MemDb) : List SqlCteDef → Except ApiError MemDb
  | [] => .ok db
  | d :: rest => (db.findTable d.table.raw).elim (.error (ApiError.internal s!"unknown table `{d.table.raw}` in CTE `{d.alias.raw}`")) fun t =>
      let (cteCols, cteRows) := if d.aggs.isEmpty then
          let proj := (sortRowsBySpecs db d.table.raw t.columns d.orderBy (t.rows.filter fun r => evalPred db [(d.table.raw, t.columns, r)] d.whereExpr)).map (projectRow t.columns d.cols)
          (d.cols.map (·.raw), sliceRows d.limit? d.offset? (if d.distinct then dedupeRows proj else proj))
        else (d.cols.map (·.raw) ++ (List.range d.aggs.length).map fun i => "_a" ++ toString i,
              evalMultiAggRows db t d.table d.cols d.aggs d.whereExpr d.having? d.orderBy d.limit? d.offset?)
      materializeCtes (db.upsertTable { name := d.alias.raw, columns := cteCols, rows := cteRows }) rest

def projectJoinTuple (bCols : List SqlIdent) (joins : List SqlJoinStep) (tuple : Array (Option (MemTable × DbRow))) : DbRow :=
  let projAt (idx : Nat) (cs : List SqlIdent) : List SqlVal :=
    match tuple[idx]? with | some (some (t, r)) => cs.map (getRowCol t.columns r ·.raw) | _ => cs.map fun _ => .null
  (projAt 0 bCols ++ joins.zipIdx.flatMap fun (st, i) => projAt (i + 1) st.rightCols).toArray

def evalInsertManyRows (db : MemDb) (t : MemTable) (tn : SqlIdent) (colNames conflictCols ret : List SqlIdent)
    (ignoreConflicts : Bool) (guard? : Option SqlExpr) (hasSingle : List DbRow → DbRow → Bool) :
    List (List SqlVal) → List DbRow → List DbRow → Nat → Except ApiError (List DbRow × List DbRow × Nat)
  | [], curRows, retAcc, aff => .ok (curRows, retAcc.reverse, aff)
  | rowVals :: rest, curRows, retAcc, aff =>
      let newRow := buildRowFromPairs t.columns (colNames.zip rowVals)
      let go := evalInsertManyRows db t tn colNames conflictCols ret ignoreConflicts guard? hasSingle rest
      if !guard?.all (evalPred db [("_v", t.columns, newRow), (tn.raw, t.columns, newRow)] ·) then go curRows retAcc aff
      else
        let hit := if ignoreConflicts && !conflictCols.isEmpty then curRows.any (conflictMatches t.columns conflictCols · newRow) else hasSingle curRows newRow
        if hit then if ignoreConflicts then go curRows retAcc aff else .error ⟨409, s!"unique constraint violation on `{tn.raw}`"⟩
        else go (curRows ++ [newRow]) (if ret.isEmpty then retAcc else projectRow t.columns ret newRow :: retAcc) (aff + 1)

def rebuildRow (cols : List String) (r : DbRow) (override : String → Option SqlVal) : DbRow :=
  (cols.zipIdx.map fun (c, i) => (override c).getD (r.toList[i]?.getD .null)).toArray

def evalSqlQuery (cfg : DbConfig) (db0 : MemDb) (q : SqlQuery) : MemDb × Except ApiError DbResult :=
  let db := db0.ensureTables cfg.tables
  let okRows (rows : List DbRow) := (db, .ok { rows := rows.toArray, affected := rows.length })
  let okScalar (v : SqlVal) := (db, .ok { rows := #[#[v]], affected := 1 })
  let errTbl (lbl : String) := ApiError.internal s!"unknown table `{lbl}` in in-memory evaluator"
  let withTbl (tn : SqlIdent) (f : MemTable → MemDb × Except ApiError DbResult) := (db.findTable tn.raw).elim (db, .error (errTbl tn.raw)) f
  let withSchemaTbl (sc tn : SqlIdent) (f : MemTable → MemDb × Except ApiError DbResult) := ((db.findTable (sc.raw ++ "." ++ tn.raw)).orElse fun _ => db.findTable tn.raw).elim (db, .error (errTbl s!"{sc.raw}.{tn.raw}")) f
  let evalWhere (t : MemTable) (tn : SqlIdent) (w : SqlExpr) (r : DbRow) := evalPred db [(tn.raw, t.columns, r)] w
  let filterRows (t : MemTable) (tn : SqlIdent) (w : SqlExpr) := t.rows.filter (evalWhere t tn w)
  let uniqueKeySets (tn : SqlIdent) : List (List SqlIdent) := (cfg.tables.find? (·.name.raw == tn.raw)).elim [] fun ts =>
    (if !ts.primaryKey.isEmpty then [ts.primaryKey] else (ts.columns.filter (·.isPrimaryKey)).map fun c => [c.name]) ++
    (ts.columns.filter fun c => c.isUnique && !c.isPrimaryKey).map (fun c => [c.name]) ++
    ts.indexes.filterMap fun idx => if idx.isUnique && idx.whereSql?.isNone && !idx.pureCols.isEmpty then some idx.pureCols else none
  let hasKeyConflict (cols : List String) (rows : List DbRow) (keySets : List (List SqlIdent)) (newRow : DbRow) := keySets.any fun ks => rows.any (conflictMatches cols ks · newRow)
  let appendRow (t : MemTable) (newRow : DbRow) (ret : List SqlIdent) := (db.upsertTable { t with rows := t.rows ++ [newRow] }, .ok { rows := if ret.isEmpty then #[] else #[projectRow t.columns ret newRow], affected := 1 })
  let runSelectOn (t : MemTable) (tn : SqlIdent) (cols? : Option (List SqlIdent)) (w : SqlExpr) (ob : List (SqlIdent × SqlOrderDir)) (lim off : Option Nat) (distinct := false) (oEs : List SqlOrderSpec := []) (score? : Option SqlExpr := none) :=
    let sorted := let f := filterRows t tn w; if oEs.isEmpty then sortRowsBy t.columns ob f else sortRowsBySpecs db tn.raw t.columns oEs f
    let proj := sorted.map fun r => let base := cols?.elim r (projectRow t.columns · r); score?.elim base fun se => base.push (evalRow db [(tn.raw, t.columns, r)] se)
    okRows (sliceRows lim off (if distinct then dedupeRows proj else proj))
  let runTransform (t : MemTable) (ret : List SqlIdent) (useRetLen : Bool) (step : DbRow → Option (Option DbRow × DbRow)) :=
    let (outRows, retRows, aff) := transformRows t.columns ret step t.rows
    (db.upsertTable { t with rows := outRows }, .ok { rows := retRows.toArray, affected := if useRetLen then retRows.length else aff })
  let runInsert (tn : SqlIdent) (pairs : List (SqlIdent × SqlVal)) (conflictCols ret : List SqlIdent) (guard? : Option SqlExpr) (ignoreConflicts : Bool) := withTbl tn fun t =>
    if !guard?.all (evalPred db [] ·) then (db, .ok { rows := #[], affected := 0 }) else
      let newRow := buildRowFromPairs t.columns pairs
      let hit := if ignoreConflicts && !conflictCols.isEmpty then t.rows.any (conflictMatches t.columns conflictCols · newRow) else hasKeyConflict t.columns t.rows (uniqueKeySets tn) newRow
      if hit then if ignoreConflicts then (db, .ok { rows := #[], affected := 0 }) else (db, .error ⟨409, s!"unique constraint violation on `{tn.raw}`"⟩) else appendRow t newRow ret
  match q with
  | .select tn cols w ob lim off distinct _ oEs score? => withTbl tn fun t => runSelectOn t tn (some cols) w ob lim off distinct oEs score?
  | .selectAll tn w ob lim off => withTbl tn fun t => runSelectOn t tn none w ob lim off
  | .selectSchema sc tn cols w ob lim off => withSchemaTbl sc tn fun t => runSelectOn t tn (if cols.isEmpty then none else some cols) w ob lim off
  | .count tn w distinctCols => withTbl tn fun t => let f := filterRows t tn w; okScalar (.int (Int.ofNat (if distinctCols.isEmpty then f.length else (dedupeRows ((f.map (projectRow t.columns distinctCols)).filter fun r => r.toList.any (· != .null))).length)))
  | .countSchema sc tn w => withSchemaTbl sc tn fun t => okScalar (.int (Int.ofNat (filterRows t tn w).length))
  | .aggregate op tn col w => withTbl tn fun t => okScalar (evalAggOnRows (match op with | .sum => .sum | .min => .min | .max => .max) (some col) (.text ",") t.columns (filterRows t tn w) (sumEmptyZero := true))
  | .groupAggregate op tn gCols aggCol? w ob lim off having? => withTbl tn fun t =>
      let (groups, k, aggIdent, gColNames) := (groupByKey (fun r => gCols.map (getRowCol t.columns r ·.raw)) (filterRows t tn w), match op with | .count => .count | .sum => .sum | .min => .min | .max => .max, (⟨"__qed_agg", by decide⟩ : SqlIdent), gCols.map (·.raw))
      let kept := groups.filterMap fun (gk, grp) => let av := evalAggOnRows k (if op matches .count then none else aggCol?) (.text ",") t.columns grp (sumEmptyZero := true)
        if having?.all (fun h => sqlValToBool (evalSqlExpr db [(tn.raw, gColNames, gk.toArray)] (some av) none 64 h)) then some (gk ++ [av]).toArray else none
      okRows (sliceRows lim off (sortRowsBy (gColNames ++ [aggIdent.raw]) (ob.map fun | .col c d => (c, d) | .agg d => (aggIdent, d)) kept))
  | .multiAgg tn gCols aggs w hav? oEs lim off => withTbl tn fun t => okRows (evalMultiAggRows db t tn gCols aggs w hav? oEs lim off)
  | .windowSelect tn cols wins w qualify? oEs lim off => withTbl tn fun t => okRows (evalWindowRows db t tn cols wins w qualify? oEs lim off)
  | .setOp first rest oEs lim off =>
      let evalArm (a : SqlSelectArm) : Except ApiError (List DbRow) := (db.findTable a.table.raw).elim (.error (errTbl a.table.raw)) fun t =>
        let rows := (filterRows t a.table a.whereExpr).map (projectRow t.columns a.cols); .ok (if a.distinct then dedupeRows rows else rows)
      (db, do
        let rows ← rest.foldlM (init := ← evalArm first) fun acc (op, arm) => do
          let ar ← evalArm arm; return match op with | .union => dedupeRows (acc ++ ar) | .unionAll => acc ++ ar | .intersect => dedupeRows (acc.filter fun r => ar.any (· == r)) | .except => dedupeRows (acc.filter fun r => !ar.any (· == r))
        let out := sliceRows lim off (sortRowsBySpecs db first.table.raw (first.cols.map (·.raw)) oEs rows); return { rows := out.toArray, affected := out.length })
  | .recurseSelect tn cteCols outCols seedWhere joinOn recWhere maxDepth oEs lim off => withTbl tn fun t =>
      let (cteColNames, seeds) := (cteCols.map (·.raw), dedupeRows ((filterRows t tn seedWhere).map (projectRow t.columns cteCols)))
      okRows (sliceRows lim off (sortRowsBySpecs db "_cte" (outCols.map (·.raw)) oEs ((evalRecurseAux db t cteCols cteColNames joinOn recWhere maxDepth seeds seeds).map (projectRow cteColNames outCols))))
  | .joinSelect bt bCols bWhere joins ob lim off oEs ctes => (db, do
      let dbC ← materializeCtes db ctes
      let some t0 := dbC.findTable bt.raw | .error (errTbl bt.raw)
      let tuples ← evalJoinSteps dbC 1 joins (t0.rows.filterMap fun r0 => if evalPred dbC [("_j0", t0.columns, r0), (bt.raw, t0.columns, r0)] bWhere then some #[some (t0, r0)] else none)
      let projected := (sortBySpecs (fun tup e => evalRow dbC (tupleEnv tup) e) oEs tuples).map (projectJoinTuple bCols joins)
      let out := sliceRows lim off (if oEs.isEmpty then sortRowsBy (bCols.map (·.raw) ++ joins.flatMap fun st => st.rightCols.map (·.raw)) ob projected else projected)
      return { rows := out.toArray, affected := out.length })
  | .insert tn pairs ret guard? _ => runInsert tn pairs [] ret guard? false | .insertOrIgnore tn pairs conflictCols ret guard? _ => runInsert tn pairs conflictCols ret guard? true
  | .insertMany tn colNames rows conflictCols ignoreConflicts ret guard? _ => withTbl tn fun t =>
      match evalInsertManyRows db t tn colNames conflictCols ret ignoreConflicts guard? (hasKeyConflict t.columns · (uniqueKeySets tn) ·) rows t.rows [] 0 with
      | .error e => (db, .error e) | .ok (outRows, retRows, aff) => (db.upsertTable { t with rows := outRows }, .ok { rows := retRows.toArray, affected := aff })
  | .upsert tn pairs conflictCols updateCols conflictWhere? ret => withTbl tn fun t =>
      let newRow := buildRowFromPairs t.columns pairs
      if t.rows.any (conflictMatches t.columns conflictCols · newRow) then runTransform t ret true fun r =>
        if conflictMatches t.columns conflictCols r newRow && conflictWhere?.elim true (evalWhere t tn · r) then
          let r' := rebuildRow t.columns r fun c => if updateCols.any (·.raw == c) then some (getRowCol t.columns newRow c) else none; some (some r', r')
        else none
      else appendRow t newRow ret
  | .update tn sets w ret => withTbl tn fun t => runTransform t ret false fun r =>
      if evalWhere t tn w r then let r' := rebuildRow t.columns r fun c => (sets.find? (·.1.raw == c)).map fun (_, ex) => evalRow db [(tn.raw, t.columns, r)] ex; some (some r', r') else none
  | .delete tn w ret => withTbl tn fun t => runTransform t ret false fun r => if evalWhere t tn w r then some (none, r) else none

/-! ### 3. Pure `ThreadProg` Evaluator (`EvalEnv`, `EvalState`, `EvalTrace`, `evalProg`) -/

structure HttpStub where (method : String := "") (url : String) (resp : Except ApiError OutboundResp) (once : Bool := false) deriving Inhabited
def HttpStub.ok (method url : String) (status : UInt32 := 200) (body : String := "") (headers : List (String × String) := []) (once : Bool := false) : HttpStub :=
  { method, url, resp := .ok { status, body := body.toUTF8, headers }, once }
def HttpStub.err (method url : String) (code : Nat := 502) (msg : String := "upstream error") (once : Bool := false) : HttpStub :=
  { method, url, resp := .error { code, message := msg }, once }

structure ProcStub where (cmd : String) (argsPrefix : List String := []) (resp : Except ApiError ProcOutput) (once : Bool := false) (pollsBeforeExit : Nat := 0) deriving Inhabited

structure OidcStub where (token : String) (resp : Except ApiError OidcTokenClaims) deriving Inhabited
def OidcStub.ok (token iss aud : String) (sub : String := "test-sub") (email? : Option String := none) (emailVerified : Bool := false) (exp : Nat := 1700003600) : OidcStub :=
  { token, resp := .ok { iss, sub, aud := [aud], exp, email?, emailVerified } }
def OidcStub.err (token : String) (code : Nat := 503) (msg : String := "OIDC provider unavailable") : OidcStub :=
  { token, resp := .error { code, message := msg } }

@[noinline, nospecialize] def matchStub {α β : Type} (pred : α → Bool) (getResp : α → β) (isOnce : α → Bool) : List α → Option (β × List α)
  | [] => none
  | s :: rest => if pred s then some (getResp s, if isOnce s || rest.any pred then rest else s :: rest) else (matchStub pred getResp isOnce rest).map fun (r, rest') => (r, s :: rest')

structure EvalEnv where (envVars : List (String × String) := []) (nowMs : UInt64 := 1700000000000) (oidcStubs : List OidcStub := []) deriving Inhabited

structure EvalTrace where
  (httpCalls : List OutboundReq := []) (dbQueries : List SqlQuery := []) (cookies : List SetCookie := [])
  (sseEvents : List SseEvent := []) (wsBroadcasts : List WsEmit := []) (encryptCount decryptCount : Nat := 0)
  (sleptMs : Nat := 0) (procCalls : List (String × Array String × Option String) := []) (procKills : Nat := 0)
deriving Inhabited

structure EvalState (σ : Type) where
  (shared : σ) (db : MemDb := []) (httpStubs : List HttpStub := []) (txSaved : List (UInt64 × MemDb) := [])
  (nextTxId : UInt64 := 1) (rngCounter : Nat := 0) (nowOffsetMs : UInt64 := 0)
  (memFs : List (String × ByteArray) := []) (memDirs : List String := []) (procStubs : List ProcStub := [])
  (activeProcs : List (UInt64 × Nat × Except ApiError ProcOutput) := []) (nextProcId : UInt64 := 1) (tmpCounter : Nat := 0)
  (trace : EvalTrace := {})
deriving Inhabited

structure EvalResult (σ α : Type) where (value : α) (state : EvalState σ) deriving Inhabited

def stepVerifyOidcJwt (env : EvalEnv) (nowOffsetMs : UInt64) (iss aud tok : String) : Except ApiError OidcTokenClaims :=
  match env.oidcStubs.find? (·.token == tok) with
  | none => .error (ApiError.unauthorized "invalid OIDC token")
  | some stub =>
      match stub.resp with
      | .error e => .error e
      | .ok c =>
          let nowSec := (env.nowMs + nowOffsetMs).toNat / 1000
          if c.iss != iss || !c.aud.contains aud || c.sub.isEmpty || !(nowSec < c.exp + 60) then
            .error (ApiError.unauthorized "invalid OIDC token")
          else .ok c

def stepEffect {σ : Type} (env : EvalEnv) (st : EvalState σ) (eff : ServerEffect) : EvalState σ × eff.Resp :=
  let withTr {α : Type} (f : EvalTrace → EvalTrace) (r : α) := ({ st with trace := f st.trace }, r)
  match eff with
  | .httpCall req =>
      let tr := { st.trace with httpCalls := st.trace.httpCalls ++ [req] }
      let pred (s : HttpStub) := (s.method.isEmpty || Qed.Str.toUpper s.method == Qed.Str.toUpper req.method) && (req.url == s.url || req.pathAndQuery == s.url || Qed.Str.startsWith req.url s.url)
      (matchStub pred (·.resp) (·.once) st.httpStubs).elim ({ st with trace := tr }, .error (ApiError.internal s!"unmocked HTTP {req.method} {req.url}")) fun (r, stubs') => ({ st with httpStubs := stubs', trace := tr }, r)
  | .dbExec cfg q _ | .dbTxExec cfg _ q => let (db', res) := evalSqlQuery cfg st.db q; ({ st with db := db', trace := { st.trace with dbQueries := st.trace.dbQueries ++ [q] } }, res)
  | .dbExecDdl cfg => ({ st with db := st.db.ensureTables cfg.tables }, .ok ())
  | .dbTxBegin cfg _ => let (db', tid) := (st.db.ensureTables cfg.tables, st.nextTxId); ({ st with db := db', txSaved := (tid, db') :: st.txSaved, nextTxId := tid + 1 }, .ok tid)
  | .dbTxCommit _ tid => ({ st with txSaved := st.txSaved.filter (·.1 != tid) }, .ok ())
  | .dbTxRollback _ tid => (st.txSaved.lookup tid).elim (st, ()) fun saved => ({ st with db := saved, txSaved := st.txSaved.filter (·.1 != tid) }, ())
  | .setCookie c => withTr (fun t => { t with cookies := t.cookies ++ [c] }) ()
  | .sendSse ev => withTr (fun t => { t with sseEvents := t.sseEvents ++ [ev] }) ()
  | .wsBroadcast tp p => withTr (fun t => { t with wsBroadcasts := t.wsBroadcasts ++ [{ topic := tp, payload := p }] }) ()
  | .readEnv v => (st, env.envVars.lookup v) | .nowMs => (st, env.nowMs + st.nowOffsetMs)
  | .sleep ms => ({ st with nowOffsetMs := st.nowOffsetMs + ms.toUInt64, trace := { st.trace with sleptMs := st.trace.sleptMs + ms } }, ())
  | .randomHex n => ({ st with rngCounter := st.rngCounter + 1 }, mockRandomHex st.rngCounter n)
  | .randomBytes n => ({ st with rngCounter := st.rngCounter + 1 }, mockRandomBytes st.rngCounter n)
  | .aeadEncrypt kEnv fb? aad pt => withTr (fun t => { t with encryptCount := t.encryptCount + 1 }) (mockAeadEncrypt env.envVars kEnv fb? aad pt)
  | .aeadDecrypt kEnv fb? aad ct => withTr (fun t => { t with decryptCount := t.decryptCount + 1 }) (mockAeadDecrypt env.envVars kEnv fb? aad ct)
  | .procExec cmd args cwd? _ =>
      let tr := { st.trace with procCalls := st.trace.procCalls ++ [(cmd, args, cwd?)] }
      (matchStub (fun s : ProcStub => s.cmd == cmd && args.toList.take s.argsPrefix.length == s.argsPrefix) (·.resp) (·.once) st.procStubs).elim
        ({ st with trace := tr }, .error (ApiError.internal s!"unmocked Proc.exec `{cmd}`")) fun (r, stubs') => ({ st with procStubs := stubs', trace := tr }, r)
  | .procSpawn cmd args cwd? _ =>
      let tr := { st.trace with procCalls := st.trace.procCalls ++ [(cmd, args, cwd?)] }
      (matchStub (fun s : ProcStub => s.cmd == cmd && args.toList.take s.argsPrefix.length == s.argsPrefix) (fun s => (s.pollsBeforeExit, s.resp)) (·.once) st.procStubs).elim
        ({ st with trace := tr }, .error (ApiError.internal s!"unmocked Proc.spawn `{cmd}`")) fun ((polls, r), stubs') =>
          let pid := st.nextProcId
          ({ st with procStubs := stubs', activeProcs := (pid, polls, r) :: st.activeProcs, nextProcId := pid + 1, trace := tr }, .ok ⟨pid⟩)
  | .procWait h timeoutMs =>
      match st.activeProcs.lookup h.id with
      | none => (st, .error (ApiError.internal "unknown or already finished process handle"))
      | some (0, resp) => ({ st with activeProcs := st.activeProcs.filter (·.1 != h.id) }, resp.map some)
      | some (polls + 1, resp) =>
          let procs' := (h.id, polls, resp) :: st.activeProcs.filter (·.1 != h.id)
          ({ st with activeProcs := procs', nowOffsetMs := st.nowOffsetMs + timeoutMs.toUInt64, trace := { st.trace with sleptMs := st.trace.sleptMs + timeoutMs } }, .ok none)
  | .procKill h =>
      match st.activeProcs.lookup h.id with
      | none => (st, .error (ApiError.internal "unknown or already finished process handle"))
      | some (polls, resp) =>
          let st' := { st with activeProcs := st.activeProcs.filter (·.1 != h.id), trace := { st.trace with procKills := st.trace.procKills + 1 } }
          let out := match polls, resp with | 0, .ok o => .ok o | _, .ok o => .ok { exitCode := 137, stdout := o.stdout, stderr := o.stderr } | _, .error e => .error e
          (st', out)
  | .fsRead path => (st, (st.memFs.lookup path).elim (.error (ApiError.notFound s!"file not found: {path}")) .ok)
  | .fsWrite path data => ({ st with memFs := (path, data) :: st.memFs.filter (·.1 != path) }, .ok ())
  | .fsMkdirAll path => ({ st with memDirs := if st.memDirs.contains path then st.memDirs else path :: st.memDirs }, .ok ())
  | .fsRemoveAll path => let pfx := path ++ "/"; ({ st with memFs := st.memFs.filter fun (k, _) => k != path && !Qed.Str.startsWith k pfx, memDirs := st.memDirs.filter fun d => d != path && !Qed.Str.startsWith d pfx }, .ok ())
  | .fsExists path => (st, st.memFs.any (·.1 == path) || st.memDirs.contains path)
  | .fsMktempDir pfx => let dir := s!"/tmp/{pfx}{st.tmpCounter}"; ({ st with tmpCounter := st.tmpCounter + 1, memDirs := dir :: st.memDirs }, .ok dir)
  | .verifyOidcJwt iss aud tok => (st, stepVerifyOidcJwt env st.nowOffsetMs iss aud tok)

def evalProg {σ α : Type} (env : EvalEnv) (st : EvalState σ) : ThreadProg σ α → EvalResult σ α
  | .pure a => ⟨a, st⟩ | .io eff k => let (st', resp) := stepEffect env st eff; evalProg env st' (k resp)
  | .atomic step next => let s0 := st.shared; evalProg env { st with shared := step s0 } (next s0)

def setNow (e : EvalEnv) (ms : UInt64) : EvalEnv := { e with nowMs := ms }
def setEnvVar (e : EvalEnv) (k v : String) : EvalEnv := { e with envVars := (k, v) :: e.envVars }
def pushOidcStub (e : EvalEnv) (stub : OidcStub) : EvalEnv := { e with oidcStubs := stub :: e.oidcStubs }
def setSession (c : RequestCtx) (b : Bool) : RequestCtx := c.withAuth (AuthToken.ofRaw c.auth.principal c.auth.claims (if b then .session else .bearer))
def setQuery (c : RequestCtx) (q : String) : RequestCtx := { c with query := q }
def setBody (c : RequestCtx) (b : String) : RequestCtx := { c with body := b }
def setHeader (c : RequestCtx) (k v : String) : RequestCtx := { c with headers := (k, v) :: c.headers }
def setCookie (c : RequestCtx) (k v : String) : RequestCtx := { c with cookies := (k, v) :: c.cookies }
def setRole (c : RequestCtx) (r : String) : RequestCtx := c.withAuth (AuthToken.ofRaw c.auth.principal (("role", r) :: c.auth.claims) c.auth.authMethod)
def setUser (c : RequestCtx) : Option String → RequestCtx
  | none => c.withAuth (AuthToken.ofRaw .anonymous c.auth.claims .none)
  | some u => c.withAuth (AuthToken.ofRaw (.user u) c.auth.claims (if c.auth.authMethod == .none then .bearer else c.auth.authMethod))
def setPrincipal (c : RequestCtx) (p : Principal) : RequestCtx := c.withAuth (AuthToken.ofPrincipal p)
def setShared {σ : Type} (s : EvalState σ) (v : σ) : EvalState σ := { s with shared := v }
def pushHttpStub {σ : Type} (s : EvalState σ) (stub : HttpStub) : EvalState σ := { s with httpStubs := s.httpStubs ++ [stub] }
def pushProcStub {σ : Type} (s : EvalState σ) (stub : ProcStub) : EvalState σ := { s with procStubs := s.procStubs ++ [stub] }
def seedMemFile {σ : Type} (s : EvalState σ) (path content : String) : EvalState σ := { s with memFs := (path, content.toUTF8) :: s.memFs.filter (·.1 != path) }
def seedDbRows {σ Row : Type} (s : EvalState σ) (tbl : String) (sch : TableSchema) (enc : Row → List (SqlIdent × SqlVal)) (rows : List Row) : EvalState σ :=
  { s with db := s.db.seedEncoded tbl (sch.columns.map (·.name.raw)) (rows.map enc) }
def httpStatus : Except ApiError (Option HttpResponse) → Nat | .ok (some r) => r.status | .ok none => 404 | .error e => e.code
def httpBody : Except ApiError (Option HttpResponse) → String | .ok (some r) => (Qed.Str.fromUtf8? r.body).getD "" | .ok none => "" | .error e => e.message
def isOk {ε α : Type} : Except ε α → Bool | .ok _ => true | .error _ => false
def isOkEq {ε α : Type} [DecidableEq α] (v : α) : Except ε α → Bool | .ok x => decide (x = v) | .error _ => false
def isHttpOk {ε α : Type} : Except ε (Option α) → Bool | .ok (some _) => true | _ => false
def isHttpOkEq {ε α : Type} [DecidableEq α] (v : α) : Except ε (Option α) → Bool | .ok (some x) => decide (x = v) | _ => false
def isErr {ε α : Type} : Except ε α → Bool | .error _ => true | .ok _ => false
def isErrCode {α : Type} (code : Nat) : Except ApiError α → Bool | .error e => e.code == code | .ok _ => false
def isErrMsg {α : Type} (msg : String) : Except ApiError α → Bool | .error e => e.message == msg | .ok _ => false
def isDomainOk {ε α : Type} : Except ApiError (Except (RpcDomainError ε) α) → Bool | .ok (.ok _) => true | _ => false
def isDomainOkEq {ε α : Type} [DecidableEq α] (v : α) : Except ApiError (Except (RpcDomainError ε) α) → Bool | .ok (.ok x) => decide (x = v) | _ => false
def isDomainErr {ε α : Type} : Except ApiError (Except (RpcDomainError ε) α) → Bool | .error _ | .ok (.error _) => true | .ok (.ok _) => false
def isDomainErrTag {ε α : Type} [DecidableEq ε] (tag : ε) (msg? : Option String) : Except ApiError (Except (RpcDomainError ε) α) → Bool
  | .ok (.error e) => decide (e.tag = tag) && (match msg? with | none => true | some m => e.message == m)
  | _ => false
def isDomainErrMsg {ε α : Type} (msg : String) : Except ApiError (Except (RpcDomainError ε) α) → Bool
  | .error e => e.message == msg | .ok (.error e) => e.message == msg | .ok (.ok _) => false

end Qed.Server.Eval

end
