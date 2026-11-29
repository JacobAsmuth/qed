import Lean
import Qed.Lang
import Qed.Diag
import Qed.Server.Registry
import Qed.Server.Core
import Qed.Server.Db.Core
import Qed.Server.Db.Runtime

namespace Qed.Server.Db
open Qed.Lang

/-! ## Dual Lean + Parameterized SQL Query Lowering for `server` `use db : <Database>` -/

syntax (name := qedDbProveTac) "qedDbProve" "[" ident,* "]" str str str : tactic

private def sqlCmpSpecs : Array (String × Lean.Name × String) := #[
  ("==", `Qed.Server.Db.SqlBinOp.eq, "="),  ("!=", `Qed.Server.Db.SqlBinOp.ne, "<>"),
  ("<",  `Qed.Server.Db.SqlBinOp.lt, "<"),  ("<=", `Qed.Server.Db.SqlBinOp.le, "<="),
  (">",  `Qed.Server.Db.SqlBinOp.gt, ">"),  (">=", `Qed.Server.Db.SqlBinOp.ge, ">=")]

def matchSqlCmpOp? (opStr : String) : Option (Lean.Name × String) :=
  (sqlCmpSpecs.find? (·.1 == opStr)).map fun (_, opNm, sqlOp) => (opNm, sqlOp)

private def sqlBinOps : Array (Lean.Name × Lean.Name) := #[
  (``qedAdd, `Qed.Server.Db.SqlBinOp.add), (``qedSub, `Qed.Server.Db.SqlBinOp.sub),
  (``qedMul, `Qed.Server.Db.SqlBinOp.mul), (``qedAnd, `Qed.Server.Db.SqlBinOp.and), (``qedOr, `Qed.Server.Db.SqlBinOp.or)]

private def sqlStrMethods : Array (String × Lean.Name) := #[
  ("startsWith", `Qed.Server.Db.SqlExpr.startsWith), ("contains", `Qed.Server.Db.SqlExpr.contains),
  ("like", `Qed.Server.Db.SqlExpr.like), ("ilike", `Qed.Server.Db.SqlExpr.ilike)]

private def sqlUnaryMethod? : String → Option Lean.Name
  | "length"  => some `Qed.Server.Db.SqlExpr.strLen
  | "toLower" => some `Qed.Server.Db.SqlExpr.lower
  | "toUpper" => some `Qed.Server.Db.SqlExpr.upper
  | _ => none

def isIdentNamed (s : Lean.Syntax) (p : Lean.Name → Bool) : Bool :=
  let u := unwrapParens1 s; u.getKind == ``qedIdent && p (u.getArg 0).getId.eraseMacroScopes

def isNoneIdent? (s : Lean.Syntax) : Bool := isIdentNamed s (· == `none)

def extractSomeCall? (s : Lean.Syntax) : Option Lean.Syntax :=
  let u := unwrapParens1 s
  if u.getKind == ``qedCall then
    let c := u.getArg 0; let args := (u.getArg 2).getSepArgs
    if c.getKind == ``qedIdent && (c.getArg 0).getId.eraseMacroScopes == `some && args.size == 1 && args[0]!.getKind == ``qedCallArgPos then
      some (args[0]!.getArg 0)
    else none
  else none

/-- Match a row column or `.length` reference (`col`, `rv.col`, `col.length`, `rv.col.length`). -/
def matchRowColRef? (hasScope hasUnqualCol : String → Bool) (u : Lean.Syntax) : Option (Option String × String × Bool) :=
  match extractDottedChain? (unwrapParens1 u) with
  | some [rv, col] => if hasScope rv then some (some rv, col, false) else if col == "length" && hasUnqualCol rv then some (none, rv, true) else none
  | some [col] => if hasUnqualCol col then some (none, col, false) else none
  | some [rv, col, "length"] => if hasScope rv then some (some rv, col, true) else none
  | _ => none

section PureBuilders
open Lean

@[noinline] def mkAppC (fn : Name) (args : Array Term) : PureQuotM Term := mkAppTermsPure (mkCIdent fn) args
@[noinline] def mkListTerm (ts : Array Term) : PureQuotM Term := if ts.isEmpty then pure (mkCIdent `List.nil) else `([$[$ts:term],*])
@[noinline] def mkOptTerm : Option Term → PureQuotM Term | none => pure (mkCIdent `Option.none) | some t => mkAppC `Option.some #[t]
@[noinline] def mkPairTerm (a b : Term) : PureQuotM Term := mkAppC `Prod.mk #[a, b]
@[noinline] def mkFieldProjLam (tyId fId : Ident) : PureQuotM Term := `(fun (_r : $tyId) => _r.$fId)
@[noinline] def mkSqlIdentTermPure (raw : String) : PureQuotM Term := mkAppC `Qed.Server.Db.SqlIdent.mk #[Syntax.mkStrLit raw, mkCIdent `rfl]

@[noinline] def mkTypedSqlParamTerm (rowTyId fId : Ident) (valT : Term) : PureQuotM Term := do
  mkAppC `Qed.Server.Db.SqlExpr.param #[← mkAppC `Qed.Server.Db.toSqlLike #[← mkFieldProjLam rowTyId fId, valT]]

@[noinline] def mkEncColSpecTerm (tableName colName : String) (ek : DbEncKeyInfo) : PureQuotM Term := do
  let prevTs ← Lang.mapPQ ek.prevKeys.toArray fun (k, fb?) => mkPairTerm (Syntax.mkStrLit k) (quote fb?)
  mkAppC `Qed.Server.Db.EncColSpec.mk #[Syntax.mkStrLit ek.keyEnv, quote ek.fallback?,
    ← mkAppC `String.toUTF8 #[Syntax.mkStrLit s!"{tableName}.{colName}"], quote ek.isBytes, ← mkListTerm prevTs]

@[noinline] def mkColsEncPairs (tableName : String) (cols : Array (String × Option DbEncKeyInfo)) (mkKey : String → Nat → Term) : PureQuotM (Array Term) := do
  return (← Lang.foldlPQ cols (#[], 0) fun (out, i) (colName, encKey?) => do
    match encKey? with
    | some ek => return (out.push (← mkPairTerm (mkKey colName i) (← mkEncColSpecTerm tableName colName ek)), i + 1)
    | none => return (out, i + 1)).1

@[noinline] def mkDecodeRowBody (valsVar : Ident) (colDecs : Array (Ident × String × Term)) (retTerm : Term) : PureQuotM Term := do
  let bindIds := colDecs.map (·.1)
  let decStmts ← Lang.mapIdxPQ colDecs fun (_, colName, decFn) idx =>
    `(match ($valsVar)[$(Syntax.mkNumLit (toString idx))]? with
      | some _v => $decFn _v | none => Except.error ("missing column `" ++ $(Syntax.mkStrLit colName) ++ "` in database row"))
  `(do
    $[let $bindIds:ident ← $decStmts:term]*
    return $retTerm)

@[noinline] private def mkDbProveTac (unfolds : Array Ident) (kind op hint : String) : PureQuotM Term :=
  `(by qedDbProve [$[$unfolds],*] $(Syntax.mkStrLit kind) $(Syntax.mkStrLit op) $(Syntax.mkStrLit hint))

@[noinline] private def mkTblSqlPartsPure (tbl : DbTableInfo) : PureQuotM (Term × Term) := do
  return (← mkSqlIdentTermPure tbl.tableName, ← mkListTerm (← Lang.mapPQ tbl.columns fun c => mkSqlIdentTermPure c.name))

@[noinline] private def mkTblEncReadPure (tbl : DbTableInfo) (colOffset : Nat := 0) : PureQuotM (Array Term) :=
  mkColsEncPairs tbl.tableName (tbl.columns.map fun c => (c.name, c.encKey?)) fun _ i => Syntax.mkNumLit (toString (colOffset + i))

@[noinline] private def mkTblEncWritePure (tbl : DbTableInfo) : PureQuotM Term := do
  mkListTerm (← mkColsEncPairs tbl.tableName (tbl.columns.map fun c => (c.name, c.encKey?)) fun c _ => Syntax.mkStrLit c)

@[noinline] private def mkSqlBinOpPure (op : Name) (l r : Term) : PureQuotM Term :=
  mkAppC `Qed.Server.Db.SqlExpr.binOp #[mkCIdent op, l, r]

private def mkArrElemType (s : String) : Term :=
  match s with
  | "BIGINT" => mkCIdent `Qed.Server.Db.SqlColType.int
  | "BOOLEAN" => mkCIdent `Qed.Server.Db.SqlColType.bool
  | "BYTEA" => mkCIdent `Qed.Server.Db.SqlColType.bytes
  | "DOUBLE PRECISION" => mkCIdent `Qed.Server.Db.SqlColType.float
  | "TIMESTAMPTZ" => mkCIdent `Qed.Server.Db.SqlColType.timestamptz
  | "UUID" => mkCIdent `Qed.Server.Db.SqlColType.uuid
  | "JSONB" => mkCIdent `Qed.Server.Db.SqlColType.jsonb
  | _ => mkCIdent `Qed.Server.Db.SqlColType.text

@[noinline] private def mkColTypesPure (tbl : DbTableInfo) : PureQuotM Term := do
  let ts ← Lang.mapPQ tbl.columns fun col => do
    if let some d := col.vectorDim? then
      mkAppC `Qed.Server.Db.SqlColType.vector #[Syntax.mkNumLit (toString d)]
    else if col.isArray then
      mkAppC `Qed.Server.Db.SqlColType.array #[mkArrElemType col.arrayElemType]
    else if col.isNat || col.isInt then pure (mkCIdent `Qed.Server.Db.SqlColType.int)
    else if col.isBool then pure (mkCIdent `Qed.Server.Db.SqlColType.bool)
    else if col.isBytes then pure (mkCIdent `Qed.Server.Db.SqlColType.bytes)
    else if col.isFloat then pure (mkCIdent `Qed.Server.Db.SqlColType.float)
    else if col.isTimestamp then pure (mkCIdent `Qed.Server.Db.SqlColType.timestamptz)
    else if col.isUuid then pure (mkCIdent `Qed.Server.Db.SqlColType.uuid)
    else if col.isJson then pure (mkCIdent `Qed.Server.Db.SqlColType.jsonb)
    else pure (mkCIdent `Qed.Server.Db.SqlColType.text)
  mkListTerm ts

@[noinline] private def mkSqlAndChainPure (cs : Array Term) : PureQuotM Term :=
  if h : 0 < cs.size then Lang.foldlPQ (cs.extract 1 cs.size) cs[0] (mkSqlBinOpPure `Qed.Server.Db.SqlBinOp.and)
  else pure (mkCIdent `Qed.Server.Db.SqlExpr.litTrue)

end PureBuilders

private partial def stxCollectRowCols (rowVar : String) (colNames : Array String) (stx : Lean.Syntax) : Array String :=
  let here : Array String :=
    match extractDottedChain? stx with
    | some (rv :: col :: _) => if rv == rowVar && colNames.contains col then #[col] else #[]
    | _ => #[]
  let fromFts : Array String :=
    if stx.getKind == ``qedCall then
      match matchMethodCall? stx with
      | some (recv, meth, args) =>
          if (meth == "search" || meth == "searchRank") && extractDottedChain? recv == some [rowVar] &&
             args.size >= 1 && args[0]!.getKind == ``qedCallArgPos then
            let u := unwrapParens1 (args[0]!.getArg 0)
            let items := if u.getKind == ``qedArrLit then (u.getArg 1).getSepArgs else #[u]
            items.foldl (init := #[]) fun acc it =>
              let iu := unwrapParens1 it
              if iu.getKind == ``qedLitStr then
                let s := (⟨iu.getArg 0⟩ : Lean.TSyntax `str).getString
                if colNames.contains s then pushUnique acc s else acc
              else acc
          else #[]
      | none => #[]
    else #[]
  stx.getArgs.foldl (init := fromFts.foldl pushUnique here) fun acc ch =>
    (stxCollectRowCols rowVar colNames ch).foldl pushUnique acc

private partial def stxCollectGroupCols (gVar : String) (colNames : Array String) (stx : Lean.Syntax) : Array String :=
  let here : Array String :=
    if stx.getKind == ``qedCall then
      match matchMethodCall? stx with
      | some (recv, meth, args) =>
          if extractDottedChain? (unwrapParens1 recv) == some [gVar] then
            let fromCol : Array String :=
              if ["sum", "sumWhere", "avg", "min", "max", "arrayAgg", "stringAgg"].contains meth &&
                 args.size >= 1 && args[0]!.getKind == ``qedCallArgPos then
                let a0 := unwrapParens1 (args[0]!.getArg 0)
                if a0.getKind == ``qedLitStr then
                  let s := (⟨a0.getArg 0⟩ : Lean.TSyntax `str).getString
                  if colNames.contains s then #[s] else #[]
                else if a0.getKind == ``qedLam1 then
                  let b := a0.getArg 0; let rv := if b.isIdent then b.getId.eraseMacroScopes.toString else "_r"
                  stxCollectRowCols rv colNames (a0.getArg 2)
                else #[]
              else #[]
            let fltIdx? : Option Nat := if meth == "countWhere" then some 0 else if meth == "sumWhere" then some 1 else none
            let fromFlt : Array String := match fltIdx? with
              | some idx =>
                  if args.size > idx && args[idx]!.getKind == ``qedCallArgPos then
                    let af := unwrapParens1 (args[idx]!.getArg 0)
                    if af.getKind == ``qedLam1 then
                      let b := af.getArg 0; let rv := if b.isIdent then b.getId.eraseMacroScopes.toString else "_r"
                      stxCollectRowCols rv colNames (af.getArg 2)
                    else #[]
                  else #[]
              | none => #[]
            fromFlt.foldl pushUnique fromCol
          else #[]
      | none => #[]
    else #[]
  stx.getArgs.foldl (init := here) fun acc ch =>
    (stxCollectGroupCols gVar colNames ch).foldl pushUnique acc

section QueryHelpers
open Lean Elab Command

@[noinline] def mkDbErr {α : Type} (ref : Syntax) (msg : String) : CommandElabM α := throwErrorAt ref msg

@[noinline] def mkSqlIdentTerm (ref : Syntax) (raw : String) : CommandElabM Term := do
  if !isSafeSqlIdent raw then
    mkDbErr ref s!"invalid SQL identifier `{raw}` (must start with an ASCII letter or `_` and contain only ASCII letters, digits, and `_`, max 63 chars)"
  return (← Lang.getPureQuotCtxCmd).runPure (mkSqlIdentTermPure raw)

@[noinline] private def findDbTable (ref : Syntax) (dbInfo : DatabaseInfo) (tblName : String) : CommandElabM DbTableInfo := do
  let some tbl := dbInfo.tables.find? (·.tableName == tblName)
    | mkDbErr ref s!"database `{dbInfo.shortName}` has no table `{tblName}`{Qed.Diag.didYouMean tblName (dbInfo.tables.map (·.tableName)).toList}"
  return tbl

@[noinline] def findDbCol (ref : Syntax) (tbl : DbTableInfo) (colName : String)
    (fmtErr : String → String → String := fun c t => s!"table `{t}` has no column `{c}`") : CommandElabM DbColumnInfo := do
  let some colInfo := tbl.columns.find? (·.name == colName)
    | mkDbErr ref s!"{fmtErr colName tbl.tableName}{Qed.Diag.didYouMean colName (tbl.columns.map (·.name)).toList}"
  return colInfo

private def parseStrLitArg? (stx : Syntax) : Option String :=
  let u := unwrapParens1 stx; if u.getKind == ``qedLitStr then some (⟨u.getArg 0⟩ : TSyntax `str).getString else none

private def mkPolHint (qualName opLabel label pfx : String) : String :=
  if label.isEmpty then
    s!"Table `{qualName}` has no `policy {opLabel}` (omitted policies default to deny). Add `policy {opLabel} requires ...` (or `policy read, write requires true` for an unrestricted table)."
  else s!"{pfx} `{label}`."

@[noinline] private def parseColNameList (tbl : DbTableInfo) (stx : Syntax) (label : String)
    (allowSingleStr : Bool) (forbidDup : Bool := false) (forbidEnc : Bool := false)
    (fmtErr : String → String → String := fun c t => s!"table `{t}` has no column `{c}`") : CommandElabM (Array (Syntax × DbColumnInfo)) := do
  let rawItems ←
    if allowSingleStr && (parseStrLitArg? stx).isSome then pure #[stx]
    else
      let u := unwrapParens1 stx
      unless u.getKind == ``qedArrLit do
        mkDbErr stx (if allowSingleStr then s!"{label} must be a column name string or list of column name strings (e.g. `\"id\"` or `[\"a\", \"b\"]`)"
          else s!"{label} must be a non-empty array of string column names (e.g. `[\"id\", \"title\"]`)")
      let elems := (u.getArg 1).getSepArgs
      if elems.isEmpty then mkDbErr stx s!"{label} must specify at least one column"
      pure elems
  return (← Lang.foldlCmd rawItems (#[], (#[] : Array String)) fun (out, seen) cs => do
    let some cn := parseStrLitArg? cs | mkDbErr cs s!"{label} entries must be string literal column names"
    let ci ← findDbCol cs tbl cn fmtErr
    if forbidDup && seen.contains cn then mkDbErr cs s!"duplicate column `{cn}` in {label}"
    if forbidEnc && ci.encKey?.isSome then mkDbErr cs s!"cannot use encrypted column `{tbl.tableName}.{cn}` in {label}"
    return (out.push (cs, ci), seen.push cn)).1

@[noinline] def parseDbSetItems (tbl : DbTableInfo) (items : Array Syntax) (ctxLabel : String)
    (allowCompoundOp : Bool) (forbidPk : Bool := false) (forbidImmutable : Bool := false)
    (forbidEncAll : Bool := false) (colQualPfx : String := "") : CommandElabM (Array (Ident × DbColumnInfo × String × Syntax)) :=
  Lang.mapCmd items fun item => do
    let colId : Ident := ⟨item.getArg 0⟩; let colName := colId.getId.eraseMacroScopes.toString
    let setOp := if allowCompoundOp then ((item.getArg 1).reprint.getD "=").trimAscii.toString else "="
    let col ← findDbCol colId tbl colName (fun c t => s!"{ctxLabel} references unknown column `{c}` on table `{t}`")
    if forbidPk && col.isPrimaryKey then mkDbErr colId s!"{ctxLabel} cannot modify `primary_key` column `{colName}`"
    if forbidImmutable && col.isImmutable then mkDbErr colId s!"cannot update `immutable` column `{colQualPfx}{colName}` in {ctxLabel}"
    if forbidEncAll && col.encKey?.isSome then mkDbErr colId s!"{ctxLabel} cannot modify encrypted column `{colName}`"
    return (colId, col, setOp, item.getArg 2)

private def mkQedParen (info : SourceInfo) (inner : Syntax) : Syntax :=
  Syntax.node info ``qedParen #[Syntax.atom info "(", Syntax.node info `null #[inner], Syntax.atom info ")"]

private def maybeQedParen (stx : Syntax) : Syntax :=
  let k := stx.getKind
  if k == ``qedIdent || k == ``qedProj || k == ``qedLitNum || k == ``qedLitStr || k == ``qedDotIdent || k == ``qedParen then stx
  else mkQedParen (SourceInfo.fromRef stx) stx

private partial def substDbFnBody (substMap : Std.HashMap String Syntax) (aliasMap : Std.HashMap String String)
    (counter : Nat) (stx : Syntax) : Syntax × Nat :=
  let k := stx.getKind
  if k == ``qedAnyIn then
    let aliasId := stx.getArg 1
    if aliasId.isIdent then
      let aliasStr := aliasId.getId.eraseMacroScopes.toString
      let fresh := s!"{aliasStr}_f{counter}"
      let (body', c') := substDbFnBody (substMap.erase aliasStr) (aliasMap.insert aliasStr fresh) (counter + 1) (stx.getArg 5)
      ((stx.setArg 1 (mkIdentFrom aliasId (Name.mkSimple fresh))).setArg 5 body', c')
    else (stx, counter)
  else if k == ``qedIdent then
    let id := stx.getArg 0
    if id.isIdent then
      match id.getId.eraseMacroScopes.components with
      | root :: rest =>
          let rs := root.toString
          if let some fresh := aliasMap[rs]? then
            let nm := rest.foldl (fun n c => Name.mkStr n c.toString) (Name.mkSimple fresh)
            (stx.setArg 0 (mkIdentFrom id nm), counter)
          else if let some argStx := substMap[rs]? then
            let info := SourceInfo.fromRef id
            let out := rest.foldl (fun acc f => Syntax.node info ``qedProj #[acc, Syntax.atom info ".", mkIdentFrom id f]) argStx
            (out, counter)
          else (stx, counter)
      | [] => (stx, counter)
    else (stx, counter)
  else if k == ``qedProj then
    let (b', c') := substDbFnBody substMap aliasMap counter (stx.getArg 0)
    (stx.setArg 0 b', c')
  else match stx with
    | .node info kind args =>
        let (out, c') := args.foldl (init := (Array.mkEmpty args.size, counter)) fun (acc, c) ch =>
          let (ch', c1) := substDbFnBody substMap aliasMap c ch
          (acc.push ch', c1)
        (.node info kind out, c')
    | other => (other, counter)

@[noinline] partial def expandDbFnsInStx (fns : Array DbFnInfo) (allowedPrefixes : Array String)
    (stx : Syntax) (counter : Nat := 1) (fuel : Nat := 32) : CommandElabM (Syntax × Nat) := do
  if fns.isEmpty then return (stx, counter)
  if stx.getKind == ``qedCall then
    let callee := stx.getArg 0; let rawArgs := (stx.getArg 2).getSepArgs
    let matchedFn? : Option DbFnInfo := match extractDottedChain? callee with
      | some [fnName] => fns.find? (·.name == fnName)
      | some [pfx, fnName] => if allowedPrefixes.contains pfx then fns.find? (·.name == fnName) else none
      | _ => none
    if let some fnInfo := matchedFn? then
      if fuel == 0 then mkDbErr stx s!"recursive or deeply nested `database` `fn {fnInfo.name}` expansion limit exceeded"
      if rawArgs.size != fnInfo.params.size then
        mkDbErr stx s!"database `fn {fnInfo.name}` expects {fnInfo.params.size} argument(s), got {rawArgs.size}"
      let (substMap, c1) ← Lang.foldlCmd (Array.range rawArgs.size) (({} : Std.HashMap String Syntax), counter) fun (sm, c) i => do
        let arg := rawArgs[i]!
        unless arg.getKind == ``qedCallArgPos do
          mkDbErr arg s!"database `fn {fnInfo.name}` only accepts positional arguments"
        let (argExp, c') ← expandDbFnsInStx fns allowedPrefixes (arg.getArg 0) c (fuel - 1)
        return (sm.insert fnInfo.params[i]! (maybeQedParen argExp), c')
      let (instBody, c2) := substDbFnBody substMap {} c1 fnInfo.bodyStx
      let (expBody, c3) ← expandDbFnsInStx fns allowedPrefixes instBody c2 (fuel - 1)
      return (maybeQedParen expBody, c3)
  match stx with
  | .node info kind args =>
      let (out, c') ← Lang.foldlCmd args (Array.mkEmpty args.size, counter) fun (acc, c) ch => do
        let (ch', c1) ← expandDbFnsInStx fns allowedPrefixes ch c fuel
        return (acc.push ch', c1)
      return (.node info kind out, c')
  | other => return (other, counter)

private partial def isExactRowColRef (rName col : String) (s : Syntax) : Bool :=
  match extractDottedChain? s with
  | some [rv, cn] => rv == rName && cn == col
  | _ => match extractSomeCall? s with | some inner => isExactRowColRef rName col inner | none => false

private def isExactEqOnCol (rName col : String) (conj : Syntax) : Bool :=
  let u := unwrapParens1 conj
  if u.getKind != ``qedCmp then false
  else
    let links := (u.getArg 1).getArgs
    if links.size != 1 then false
    else
      let lk := links[0]!
      if ((lk.getArg 0).reprint.getD "").trimAscii.toString != "==" then false
      else
        let (lhs, rhs) := (u.getArg 0, lk.getArg 1)
        let isPureOuter (s : Syntax) : Bool := !stxMentionsVar rName s && !stxAny (·.getKind == ``qedAnyIn) s && !isNoneIdent? s
        (isExactRowColRef rName col lhs && isPureOuter rhs) || (isExactRowColRef rName col rhs && isPureOuter lhs)

private def whereInfosSatisfyByCols (whereInfos : Array (String × Syntax)) (byCols : Array String) : Bool :=
  !whereInfos.isEmpty &&
  byCols.all fun col => whereInfos.any fun (rName, wBody) => (splitAndStx wBody).any (isExactEqOnCol rName col)

private partial def rewriteSnapTables (snapId : Ident) (tblNames : Array String) (stx : Syntax) : Syntax :=
  if stx.getKind == ``qedAnyIn then
    let tgt := unwrapParens1 (stx.getArg 3)
    let newTgt := if tgt.getKind == ``qedIdent && tblNames.contains (tgt.getArg 0).getId.eraseMacroScopes.toString then
        let info := SourceInfo.fromRef tgt
        Syntax.node info ``qedProj #[Syntax.node info ``qedIdent #[snapId.raw], Syntax.atom info ".", tgt.getArg 0]
      else stx.getArg 3
    (stx.setArg 3 newTgt).setArg 5 (rewriteSnapTables snapId tblNames (stx.getArg 5))
  else match stx with | .node info k args => .node info k (args.map (rewriteSnapTables snapId tblNames)) | other => other

private def extractDirectScopedCol? (scopes : Array (String × DbTableInfo × String)) (s : Syntax) : Option (DbTableInfo × String) :=
  match extractDottedChain? (unwrapParens1 s) with
  | some [rv, col] => scopes.reverse.findSome? fun (v, tbl, _) => if v == rv && tbl.columns.any (·.name == col) then some (tbl, col) else none
  | some [col] => scopes.reverse.findSome? fun (v, tbl, _) => if v.isEmpty && tbl.columns.any (·.name == col) then some (tbl, col) else none
  | _ => none

private def extractDirectColInfo? (scopes : Array (String × DbTableInfo × String)) (s : Syntax) : Option (DbTableInfo × DbColumnInfo) :=
  (extractDirectScopedCol? scopes s).bind fun (tbl, cn) => (tbl.columns.find? (·.name == cn)).map (tbl, ·)

private structure HavingLowerCtx where
  varName    : String
  aggField   : String
  aggExprT   : Term
  aggCol?    : Option DbColumnInfo
  groupCols  : Array String
  tbl        : DbTableInfo
  multiMode  : Bool := false

private def parseLamParams? (stx : Syntax) : Option (Array String × Syntax) :=
  let u := unwrapParens1 stx
  if u.getKind == ``qedLam1 then
    let b := u.getArg 0
    if b.isIdent then some (#[b.getId.eraseMacroScopes.toString], u.getArg 2) else none
  else if u.getKind == ``qedLamN then
    let ps := (u.getArg 1).getSepArgs
    let names? := ps.foldlM (init := #[]) fun acc p =>
      let ids := collectLetBinderIds (p.getArg 0)
      if ids.size == 1 then some (acc.push ids[0]!.toString) else none
    names?.map (·, u.getArg 4)
  else none

private def unwrapTupleElems (stx : Syntax) : Array Syntax :=
  if stx.getKind == ``qedParen && (stx.getArg 1).getSepArgs.size > 1 then (stx.getArg 1).getSepArgs
  else #[stx]

private structure ParsedAggSpec where
  specTerm : Term
  decFnT   : Term
  refCols  : Array String
  label    : String
deriving Inhabited

@[noinline] private def parseOrderByRawItems (stx : Syntax) (label : String) : CommandElabM (Array (Syntax × String × Bool × Name)) := do
  let rawItems ←
    if (parseStrLitArg? stx).isSome then pure #[stx]
    else
      let u := unwrapParens1 stx
      unless u.getKind == ``qedArrLit do
        mkDbErr stx s!"{label} expects a column name string, array of strings, or row lambda (e.g. `\"id\"`, `\"-price\"`, `\"-deletedAt nulls_last\"`, or `r => ...`)"
      let elems := (u.getArg 1).getSepArgs
      if elems.isEmpty then mkDbErr stx s!"{label} must specify at least one column"
      pure elems
  Lang.mapCmd rawItems fun cs => do
    let some raw := parseStrLitArg? cs | mkDbErr cs s!"{label} entries must be string literals"
    let parts := (raw.trimAscii.toString.splitOn " ").filter (!·.isEmpty)
    let (head, nullsNm) ← match parts with
      | [h] => pure (h, `Qed.Server.Db.SqlNullsOrder.default)
      | [h, "nulls_first"] => pure (h, `Qed.Server.Db.SqlNullsOrder.first)
      | [h, "nulls_last"] => pure (h, `Qed.Server.Db.SqlNullsOrder.last)
      | _ => mkDbErr cs s!"invalid {label} specifier `{raw}` (expected `col`, `-col`, `col nulls_first`, or `-col nulls_last`)"
    let (colName, isDesc) := if head.startsWith "-" then (String.ofList (head.toList.drop 1), true) else (head, false)
    return (cs, colName, isDesc, nullsNm)

@[noinline] private def parseAggColArg (tbl : DbTableInfo) (colStx : Syntax) : CommandElabM DbColumnInfo := do
  let u := unwrapParens1 colStx; let errMsg := "aggregate column selector must be a column name string (e.g. `\"stock\"`) or `r => r.col`"
  let colName ← if let some s := parseStrLitArg? colStx then pure s
    else if u.getKind == ``qedLam1 then
      let b := u.getArg 0; let rName := if b.isIdent then b.getId.eraseMacroScopes.toString else ""
      match extractDottedChain? (u.getArg 2) with | some [rv, col] => if rv == rName then pure col else mkDbErr colStx errMsg | _ => mkDbErr colStx errMsg
    else mkDbErr colStx errMsg
  let colInfo ← findDbCol colStx tbl colName
  if colInfo.encKey?.isSome then mkDbErr colStx s!"cannot compute SQL aggregate on encrypted column `{tbl.tableName}.{colName}`"
  return colInfo

@[noinline] private def lowerRowSqlCol? (qctx : PureQuotCtx) (scopes : Array (String × DbTableInfo × String)) (u : Syntax) : CommandElabM (Option Term) := do
  let rev := scopes.reverse; let findUnqual? := rev.find? (·.1.isEmpty)
  let some (scope?, col, asLen) := matchRowColRef? (fun rv => rev.any (·.1 == rv)) (fun c => findUnqual?.any fun (_, t, _) => t.columns.any (·.name == c)) u | return none
  let scopeHit? : Option (String × DbTableInfo × String) := match scope? with | some rv => rev.find? (·.1 == rv) | none => findUnqual?
  let some (_, stbl, sqlQual) := scopeHit? | return none
  let colInfo ← match scope?, asLen with
    | some _, false => findDbCol u stbl col
    | _, _ => match stbl.columns.find? (·.name == col) with | some ci => pure ci | none => return none
  if colInfo.encKey?.isSome then
    mkDbErr u s!"cannot reference encrypted column `{stbl.tableName}.{col}` inside SQL `where` or row-dependent `set` expression (AES-256-GCM uses randomized nonces)"
  return some <| qctx.runPure do
    let base ← if scopes.size > 1 then mkAppC `Qed.Server.Db.SqlExpr.qualCol #[← mkSqlIdentTermPure sqlQual, ← mkSqlIdentTermPure col]
      else mkAppC `Qed.Server.Db.SqlExpr.col #[← mkSqlIdentTermPure col]
    if asLen then mkAppC `Qed.Server.Db.SqlExpr.strLen #[base] else pure base

@[noinline] private def lowerRowSqlMethod (qctx : PureQuotCtx) (scopes : Array (String × DbTableInfo × String))
    (mentionsScope : Syntax → Bool) (lowerVal sub : Syntax → CommandElabM Term) (u : Syntax) : CommandElabM Term := do
  let mkFn2 (op : Name) (a b : Term) : Term := qctx.runPure (mkAppC `Qed.Server.Db.SqlExpr.fn2 #[mkCIdent op, a, b])
  let parseLang (_ref : Syntax) (arg? : Option Syntax) : CommandElabM String := match arg? with
    | none => pure "english"
    | some a => do
        let some s := parseStrLitArg? a | mkDbErr a "full-text search language argument must be a string literal (e.g. `\"english\"` or `\"simple\"`)"
        unless isSafeSqlIdent s do mkDbErr a s!"invalid full-text search configuration `{s}`"
        pure s
  if let some (recv, meth, args) := matchMethodCall? u then
    if args.isEmpty then
      if meth == "toLower" then return qctx.runPure (mkAppC `Qed.Server.Db.SqlExpr.lower #[← sub recv])
      if meth == "toUpper" then return qctx.runPure (mkAppC `Qed.Server.Db.SqlExpr.upper #[← sub recv])
    let posArgs? : Option (Array Syntax) := args.foldlM (init := #[]) fun acc a =>
      if a.getKind == ``qedCallArgPos then some (acc.push (a.getArg 0)) else none
    if let some ps := posArgs? then
      -- Full-text search: `r.search(["title", "body"], q[, lang])` / `r.body.search(q[, lang])`
      if (meth == "search" || meth == "searchRank") && (ps.size == 1 || ps.size == 2 || ps.size == 3) then
        let ftsCtor := if meth == "search" then `Qed.Server.Db.SqlExpr.ftsMatch else `Qed.Server.Db.SqlExpr.ftsRank
        match extractDottedChain? (unwrapParens1 recv) with
        | some [rv] =>
            if let some (_, stbl, _) := scopes.reverse.find? (·.1 == rv) then
              if ps.size < 2 then mkDbErr u s!"`.{meth}(cols, query[, lang])` expects a column list and query string"
              let colPairs ← parseColNameList stbl ps[0]! s!"`.{meth}(...)`" true (forbidDup := true) (forbidEnc := true)
              let qSql ← sub ps[1]!
              let lang ← parseLang u ps[2]?
              return qctx.runPure do
                let cIds ← mkListTerm (← Lang.mapPQ colPairs fun (_, ci) => mkSqlIdentTermPure ci.name)
                mkAppC ftsCtor #[← mkSqlIdentTermPure lang, cIds, qSql]
        | _ => pure ()
        if let some (_, ci) := extractDirectColInfo? scopes recv then
          if ci.encKey?.isSome then mkDbErr u s!"cannot use `.{meth}` on encrypted column `{ci.name}`"
          if ps.size > 2 then mkDbErr u s!"`.{meth}(query[, lang])` expects 1 or 2 arguments"
          let qSql ← sub ps[0]!
          let lang ← parseLang u ps[1]?
          return qctx.runPure do
            mkAppC ftsCtor #[← mkSqlIdentTermPure lang, ← mkListTerm #[← mkSqlIdentTermPure ci.name], qSql]
      if ps.size == 1 then
        let arg := ps[0]!
        let recvCol? := extractDirectColInfo? scopes recv
        if meth == "contains" && !mentionsScope recv && mentionsScope arg then
          let (aSql, rVal) := (← sub arg, ← lowerVal recv)
          return qctx.runPure do mkAppC `Qed.Server.Db.SqlExpr.inList #[aSql, ← mkAppC `Qed.Server.Db.ToSqlList.toSqlList #[rVal]]
        if meth == "getText" then
          return mkFn2 `Qed.Server.Db.SqlFn2.jsonbGetText (← sub recv) (← sub arg)
        if meth == "hasKey" then
          return mkFn2 `Qed.Server.Db.SqlFn2.jsonbHasKey (← sub recv) (← sub arg)
        if meth == "contains" then
          if let some (_, ci) := recvCol? then
            if ci.isJson then return mkFn2 `Qed.Server.Db.SqlFn2.jsonbContains (← sub recv) (← sub arg)
            if ci.isArray then return mkFn2 `Qed.Server.Db.SqlFn2.arrElemIn (← sub arg) (← sub recv)
        if meth == "containsAll" then
          return mkFn2 `Qed.Server.Db.SqlFn2.arrContains (← sub recv) (← sub arg)
        if meth == "overlaps" then
          return mkFn2 `Qed.Server.Db.SqlFn2.arrOverlaps (← sub recv) (← sub arg)
        if meth == "similar" then
          return mkFn2 `Qed.Server.Db.SqlFn2.trgmSim (← sub recv) (← sub arg)
        if meth == "matches" then
          return mkFn2 `Qed.Server.Db.SqlFn2.regex (← sub recv) (← sub arg)
        if meth == "imatches" then
          return mkFn2 `Qed.Server.Db.SqlFn2.iregex (← sub recv) (← sub arg)
        if meth == "cosineDistance" || meth == "l2Distance" || meth == "innerProduct" then
          let some (stbl, ci) := recvCol?
            | mkDbErr u s!"`.{meth}(...)` must be called on a `Vector(N)` table column"
          if ci.vectorDim?.isNone then
            mkDbErr u s!"`.{meth}(...)` requires a `Vector(N)` column, but `{stbl.tableName}.{ci.name}` is not a vector"
          let opNm := if meth == "cosineDistance" then `Qed.Server.Db.SqlFn2.vecCosine
            else if meth == "l2Distance" then `Qed.Server.Db.SqlFn2.vecL2 else `Qed.Server.Db.SqlFn2.vecIp
          let rhsSql ← if !mentionsScope arg then
              pure <| qctx.runPure (mkTypedSqlParamTerm (mkIdentFrom arg stbl.rowTypeConst) (mkIdentFrom arg (Name.mkSimple ci.name)) (← lowerVal arg))
            else sub arg
          return mkFn2 opNm (← sub recv) rhsSql
        if meth == "endsWith" then
          let (r, a) := (← sub recv, ← lowerVal arg)
          return qctx.runPure do mkAppC `Qed.Server.Db.SqlExpr.like #[r, ← mkAppC `Qed.Server.Db.SqlExpr.param #[← mkAppC `Qed.Server.Db.endsWithLikeVal #[a]]]
        if let some (_, ctor) := sqlStrMethods.find? (·.1 == meth) then
          return qctx.runPure (mkAppC ctor #[← sub recv, ← sub arg])
  mkDbErr u s!"unsupported call `{stxSnippet u}` in SQL `where`/`set`/`having`/`orderBy` clause"

@[noinline] private def lowerRowSqlCmp (qctx : PureQuotCtx) (scopes : Array (String × DbTableInfo × String))
    (mentionsScope : Syntax → Bool) (lowerVal sub : Syntax → CommandElabM Term)
    (lowerSide : Syntax → Syntax → CommandElabM Term) (u : Syntax) : CommandElabM Term := do
  let (_, cs) ← Lang.foldlCmd (u.getArg 1).getArgs (u.getArg 0, #[]) fun (lhs, cs) lk => do
    let opStr := ((lk.getArg 0).reprint.getD "").trimAscii.toString; let rhs := lk.getArg 1
    let c ←
      if (isNoneIdent? rhs || isNoneIdent? lhs) && (opStr == "==" || opStr == "!=") then
        pure <| qctx.runPure (mkAppC (if opStr == "==" then `Qed.Server.Db.SqlExpr.isNull else `Qed.Server.Db.SqlExpr.isNotNull) #[← sub (if isNoneIdent? rhs then lhs else rhs)])
      else if opStr == "in" || opStr == "not in" then
        if !mentionsScope rhs then
          let (l, r) := (← sub lhs, ← lowerVal rhs)
          pure <| qctx.runPure do
            let base ← mkAppC `Qed.Server.Db.SqlExpr.inList #[l, ← mkAppC `Qed.Server.Db.ToSqlList.toSqlList #[r]]
            if opStr == "not in" then mkAppC `Qed.Server.Db.SqlExpr.not #[base] else pure base
        else if (extractDirectColInfo? scopes rhs).any (·.2.isArray) then
          let (l, r) := (← sub lhs, ← sub rhs)
          pure <| qctx.runPure do
            let base ← mkAppC `Qed.Server.Db.SqlExpr.fn2 #[mkCIdent `Qed.Server.Db.SqlFn2.arrElemIn, l, r]
            if opStr == "not in" then mkAppC `Qed.Server.Db.SqlExpr.not #[base] else pure base
        else mkDbErr lk s!"SQL `{opStr}` requires a collection value or array column on the right-hand side"
      else if opStr == "==" || opStr == "!=" then
        let isNe := opStr == "!="
        let lowerSomeCmp (inner other : Syntax) (swap : Bool) : CommandElabM Term := do
          if !mentionsScope other then
            return qctx.runPure (mkAppC `Qed.Server.Db.sqlEqSome #[← sub inner, ← lowerVal other, quote isNe])
          let (inSql, oSql) := (← sub inner, ← sub other); let (a, b) := if swap then (oSql, inSql) else (inSql, oSql)
          return qctx.runPure do
            if !isNe then mkSqlBinOpPure `Qed.Server.Db.SqlBinOp.eq a b
            else mkSqlBinOpPure `Qed.Server.Db.SqlBinOp.or (← mkAppC `Qed.Server.Db.SqlExpr.isNull #[oSql]) (← mkSqlBinOpPure `Qed.Server.Db.SqlBinOp.ne a b)
        let mkEqBin (a b : Syntax) : CommandElabM Term := do
          return qctx.runPure (mkSqlBinOpPure (if isNe then `Qed.Server.Db.SqlBinOp.ne else `Qed.Server.Db.SqlBinOp.eq) (← lowerSide a b) (← lowerSide b a))
        match extractSomeCall? lhs, extractSomeCall? rhs with
        | some lI, some rI => mkEqBin lI rI | some lI, none => lowerSomeCmp lI rhs false | none, some rI => lowerSomeCmp rI lhs true | none, none => mkEqBin lhs rhs
      else
        let some (op, _) := matchSqlCmpOp? opStr | mkDbErr lk s!"unsupported SQL comparison operator `{opStr}`"
        pure <| qctx.runPure (mkSqlBinOpPure op (← lowerSide lhs rhs) (← lowerSide rhs lhs))
    return (rhs, cs.push c)
  return qctx.runPure (mkSqlAndChainPure cs)

@[noinline] private partial def lowerRowSqlExprGo (qctx : PureQuotCtx) (lowerValWithLocals : Array String → Syntax → CommandElabM Term)
    (dbInfo : DatabaseInfo) (scopes : Array (String × DbTableInfo × String)) (stx : Syntax) (outerVar? : Option String := none)
    (havingCtx? : Option HavingLowerCtx := none) (extraColVars : Array (String × String) := #[]) : CommandElabM Term := do
  let lowerVal := lowerValWithLocals #[]; let u := unwrapParens1 stx; let k := u.getKind
  let mentionsScope (s : Syntax) : Bool :=
    scopes.any (fun (v, tbl, _) => if v.isEmpty then tbl.columns.any (fun c => stxMentionsVar c.name s) else stxMentionsVar v s) ||
    havingCtx?.any (fun hc => stxMentionsVar hc.varName s) ||
    extraColVars.any (fun (v, _) => stxMentionsVar v s) ||
    stxAny (·.getKind == ``qedAnyIn) s
  if k == ``qedAnyIn then
    if havingCtx?.isSome then mkDbErr u "cross-table `any ... in ...:` is not supported inside `.having(...)`"
    unless (u.getArg 1).isIdent do mkDbErr (u.getArg 1) "cross-table `any <alias> in <table>:` expects a plain table alias identifier"
    let aliasId : Ident := ⟨u.getArg 1⟩; let aliasStr := aliasId.getId.eraseMacroScopes.toString
    unless isSafeSqlIdent aliasStr do mkDbErr aliasId s!"invalid SQL alias `{aliasStr}` in `any {aliasStr} in ...`"
    if scopes.any (·.1 == aliasStr) || outerVar? == some aliasStr then mkDbErr aliasId s!"alias `{aliasStr}` in `any {aliasStr} in ...` shadows an outer row/table variable"
    let tgt := unwrapParens1 (u.getArg 3)
    unless tgt.getKind == ``qedIdent do mkDbErr tgt "cross-table `any <alias> in <table>:` expects a sibling table name from the same `database`"
    let subTbl ← findDbTable tgt dbInfo (tgt.getArg 0).getId.eraseMacroScopes.toString
    let bodySql ← lowerRowSqlExprGo qctx lowerValWithLocals dbInfo (scopes.push (aliasStr, subTbl, aliasStr)) (u.getArg 5) outerVar?
    return qctx.runPure (mkAppC `Qed.Server.Db.SqlExpr.existsSubquery #[← mkSqlIdentTerm tgt subTbl.tableName, ← mkSqlIdentTerm aliasId aliasStr, bodySql])
  if !mentionsScope u then
    if k == ``qedIdent then match (u.getArg 0).getId.eraseMacroScopes with
      | `true => return mkCIdent `Qed.Server.Db.SqlExpr.litTrue | `false => return mkCIdent `Qed.Server.Db.SqlExpr.litFalse | _ => pure ()
    let vT ← lowerVal u
    return qctx.runPure do mkAppC `Qed.Server.Db.SqlExpr.param #[← mkAppC `Qed.Server.Db.ToSql.toSql #[vT]]
  if k == ``qedIdent then
    let nm := (u.getArg 0).getId.eraseMacroScopes.toString
    if let some (_, sqlCol) := extraColVars.find? (·.1 == nm) then
      return qctx.runPure do mkAppC `Qed.Server.Db.SqlExpr.col #[← mkSqlIdentTermPure sqlCol]
  if let some hc := havingCtx? then
    let resolveHavingField (f : String) : CommandElabM Term :=
      if !hc.multiMode && f == hc.aggField then pure hc.aggExprT
      else if hc.groupCols.contains f then pure <| qctx.runPure do mkAppC `Qed.Server.Db.SqlExpr.col #[← mkSqlIdentTermPure f]
      else
        let allowed := String.intercalate ", " ((if hc.multiMode then hc.groupCols else hc.groupCols.push hc.aggField).toList.map fun s => s!"`{hc.varName}.{s}`")
        mkDbErr u s!"`.having(...)`/`.orderBy(...)` cannot reference `{hc.varName}.{f}`; only grouped columns and aggregates ({allowed}) are in scope"
    match extractDottedChain? u with
    | some [v, f] => if v == hc.varName then return ← resolveHavingField f
    | some [v, f, m] =>
        if v == hc.varName then
          if let some ctor := sqlUnaryMethod? m then return qctx.runPure (mkAppC ctor #[← resolveHavingField f])
    | _ => pure ()
    if hc.multiMode && k == ``qedCall then
      if let some (recv, meth, args) := matchMethodCall? u then
        if extractDottedChain? (unwrapParens1 recv) == some [hc.varName] then
          let posArgs? : Option (Array Syntax) := args.foldlM (init := #[]) fun acc a =>
            if a.getKind == ``qedCallArgPos then some (acc.push (a.getArg 0)) else none
          let some ps := posArgs? | mkDbErr u s!"aggregate `{hc.varName}.{meth}(...)` only accepts positional arguments"
          let mkAggCol (idx : Nat) : CommandElabM DbColumnInfo := do
            let some s := ps[idx]? | mkDbErr u s!"`{hc.varName}.{meth}(...)` requires a column argument"
            parseAggColArg hc.tbl s
          let lowerFlt (fltStx : Syntax) : CommandElabM Term := do
            let some (#[rName], body) := parseLamParams? fltStx
              | mkDbErr fltStx s!"`{hc.varName}.{meth}(...)` filter must be a row lambda `r => ...`"
            lowerRowSqlExprGo qctx lowerValWithLocals dbInfo #[(rName, hc.tbl, hc.tbl.tableName)] body
          match meth with
          | "count" =>
              if !ps.isEmpty then mkDbErr u s!"`{hc.varName}.count()` takes no arguments"
              return qctx.runPure (mkAppC `Qed.Server.Db.SqlExpr.aggExpr #[mkCIdent `Qed.Server.Db.SqlAggKind.count, mkCIdent `Option.none])
          | "countWhere" =>
              if ps.size != 1 then mkDbErr u s!"`{hc.varName}.countWhere(r => ...)` expects 1 filter lambda"
              let fltT ← lowerFlt ps[0]!
              return qctx.runPure (mkAppC `Qed.Server.Db.SqlExpr.aggFiltered #[mkCIdent `Qed.Server.Db.SqlAggKind.count, mkCIdent `Option.none, fltT])
          | "sum" | "avg" | "min" | "max" | "arrayAgg" =>
              if ps.size != 1 then mkDbErr u s!"`{hc.varName}.{meth}(\"col\")` expects 1 column argument"
              let ci ← mkAggCol 0
              let kindNm := match meth with | "sum" => `Qed.Server.Db.SqlAggKind.sum | "avg" => `Qed.Server.Db.SqlAggKind.avg | "min" => `Qed.Server.Db.SqlAggKind.min | "max" => `Qed.Server.Db.SqlAggKind.max | _ => `Qed.Server.Db.SqlAggKind.arrayAgg
              return qctx.runPure do mkAppC `Qed.Server.Db.SqlExpr.aggExpr #[mkCIdent kindNm, ← mkOptTerm (some (← mkSqlIdentTermPure ci.name))]
          | "sumWhere" =>
              if ps.size != 2 then mkDbErr u s!"`{hc.varName}.sumWhere(\"col\", r => ...)` expects a column and filter lambda"
              let ci ← mkAggCol 0
              let fltT ← lowerFlt ps[1]!
              return qctx.runPure do mkAppC `Qed.Server.Db.SqlExpr.aggFiltered #[mkCIdent `Qed.Server.Db.SqlAggKind.sum, ← mkOptTerm (some (← mkSqlIdentTermPure ci.name)), fltT]
          | "stringAgg" =>
              if ps.size != 2 then mkDbErr u s!"`{hc.varName}.stringAgg(\"col\", sep)` expects a column and separator"
              let ci ← mkAggCol 0; let sepT ← lowerVal ps[1]!
              return qctx.runPure do mkAppC `Qed.Server.Db.SqlExpr.aggString #[← mkSqlIdentTermPure ci.name, ← mkAppC `Qed.Server.Db.ToSql.toSql #[sepT]]
          | _ => pure ()
  if let some colT ← lowerRowSqlCol? qctx scopes u then return colT
  let sub (e : Syntax) := lowerRowSqlExprGo qctx lowerValWithLocals dbInfo scopes e outerVar? havingCtx? extraColVars
  let lowerSide (side other : Syntax) : CommandElabM Term :=
    let hintCol? : Option (DbTableInfo × String) :=
      (extractDirectScopedCol? scopes other).orElse fun _ =>
        havingCtx?.bind fun hc => match extractDottedChain? (unwrapParens1 other) with
          | some [v, f] =>
              if v != hc.varName then none
              else if hc.groupCols.contains f then some (hc.tbl, f)
              else if f == hc.aggField && hc.aggField != "count" then hc.aggCol?.bind fun ci => if !ci.isNullable then some (hc.tbl, ci.name) else none
              else none
          | _ => none
    match hintCol? with
    | some (stbl, col) =>
        if !mentionsScope side && !isIdentNamed side (fun n => n == `true || n == `false) then do
          return qctx.runPure (mkTypedSqlParamTerm (mkIdentFrom side stbl.rowTypeConst) (mkIdentFrom side (Name.mkSimple col)) (← lowerVal side))
        else sub side
    | none => sub side
  if k == ``qedProj then
    if (u.getArg 2).isIdent then
      let fStr := (u.getArg 2).getId.eraseMacroScopes.toString
      if fStr == "size" then
        if let some (_, ci) := extractDirectColInfo? scopes (u.getArg 0) then
          if ci.isArray then return qctx.runPure (mkAppC `Qed.Server.Db.SqlExpr.fn1 #[mkCIdent `Qed.Server.Db.SqlFn1.arrLen, ← sub (u.getArg 0)])
          if ci.isBytes then return qctx.runPure (mkAppC `Qed.Server.Db.SqlExpr.strLen #[← sub (u.getArg 0)])
      if let some ctor := sqlUnaryMethod? fStr then
        return qctx.runPure (mkAppC ctor #[← sub (u.getArg 0)])
    mkDbErr u s!"unsupported row projection `.{stxSnippet (u.getArg 2)}` inside SQL query expression"
  else if k == ``qedIdent then
    match (u.getArg 0).getId.eraseMacroScopes with
    | .str pfx s =>
        if pfx != .anonymous then
          let pfxStx := u.setArg 0 (mkIdentFrom (u.getArg 0) pfx)
          if s == "size" then
            if let some (_, ci) := extractDirectColInfo? scopes pfxStx then
              if ci.isArray then return qctx.runPure (mkAppC `Qed.Server.Db.SqlExpr.fn1 #[mkCIdent `Qed.Server.Db.SqlFn1.arrLen, ← sub pfxStx])
              if ci.isBytes then return qctx.runPure (mkAppC `Qed.Server.Db.SqlExpr.strLen #[← sub pfxStx])
          if let some ctor := sqlUnaryMethod? s then
            return qctx.runPure (mkAppC ctor #[← sub pfxStx])
        mkDbErr u s!"unsupported identifier `{stxSnippet u}` inside SQL query expression"
    | _ => mkDbErr u s!"unsupported identifier `{stxSnippet u}` inside SQL query expression"
  else if let some (_, op) := sqlBinOps.find? (·.1 == k) then return qctx.runPure (mkSqlBinOpPure op (← sub (u.getArg 0)) (← sub (u.getArg 2)))
  else if k == ``qedCoalesce then return qctx.runPure (mkAppC `Qed.Server.Db.SqlExpr.fn2 #[mkCIdent `Qed.Server.Db.SqlFn2.coalesce, ← sub (u.getArg 0), ← sub (u.getArg 2)])
  else if k == ``qedNeg then return qctx.runPure (mkAppC `Qed.Server.Db.SqlExpr.fn1 #[mkCIdent `Qed.Server.Db.SqlFn1.neg, ← sub (u.getArg 1)])
  else if k == ``qedNot then return qctx.runPure (mkAppC `Qed.Server.Db.SqlExpr.not #[← sub (u.getArg 1)])
  else if k == ``qedCmp then lowerRowSqlCmp qctx scopes mentionsScope lowerVal sub lowerSide u
  else if k == ``qedExprIf || k == ``qedTernary then
    let (cI, tI, elseStx?) := if k == ``qedTernary then (2, 0, extractOptElseExpr? (u.getArg 3))
      else (1, 3, desugarExprElifs? (u.getArg 4).getArgs (u.getArg 5))
    let some elseStx := elseStx? | mkDbErr u "conditional `if` inside SQL `where`/`set` clause requires an `else` branch"
    let (condStx, thenStx) := (u.getArg cI, u.getArg tI)
    if !mentionsScope condStx then
      let (cT, tSql, eSql) := (← lowerVal condStx, ← sub thenStx, ← sub elseStx)
      return qctx.runPure `(if ($cT : Bool) then $tSql else $eSql)
    else
      let (cSql, tSql, eSql) := (← sub condStx, ← sub thenStx, ← sub elseStx)
      return qctx.runPure do
        mkSqlBinOpPure `Qed.Server.Db.SqlBinOp.or (← mkSqlBinOpPure `Qed.Server.Db.SqlBinOp.and cSql tSql)
          (← mkSqlBinOpPure `Qed.Server.Db.SqlBinOp.and (← mkAppC `Qed.Server.Db.SqlExpr.not #[cSql]) eSql)
  else if k == ``qedExprIfLet then
    let scrutStx := u.getArg 4
    let some elseStx := desugarExprElifs? (u.getArg 7).getArgs (u.getArg 8) | mkDbErr u "conditional `if let` inside SQL `where` clause requires an `else:` branch"
    if mentionsScope scrutStx then mkDbErr scrutStx "`if let` scrutinee inside SQL `where` cannot depend on a row column; match an outer `Option` variable instead"
    let patT ← liftMacroM (lowerQedPat (u.getArg 2)); let scrutT ← lowerVal scrutStx
    let patLocals := (collectQedPatIds (u.getArg 2)).map (·.toString)
    let thenSql ← lowerRowSqlExprGo qctx (fun locs e => lowerValWithLocals (patLocals ++ locs) e) dbInfo scopes (u.getArg 6) outerVar? havingCtx?
    return qctx.runPure `(match $scrutT:term with | $patT:term => $thenSql | _ => $(← sub elseStx))
  else if k == ``qedCall then lowerRowSqlMethod qctx scopes mentionsScope lowerVal sub u
  else mkDbErr u s!"unsupported expression `{stxSnippet u}` in SQL `where`/`set`/`having` clause (use row columns, comparisons, `and`/`or`/`not`, `any m in tbl:`, `in`, arithmetic, `.length`, `.toLower()`, `.toUpper()`, `.startsWith`, `.contains`, `.like`, `.ilike`, `xs.contains(r.col)`, or bound variables)"

def lowerRowSqlExpr (lowerValWithLocals : Array String → Syntax → CommandElabM Term) (dbInfo : DatabaseInfo)
    (scopes : Array (String × DbTableInfo × String)) (stx : Syntax) : CommandElabM Term := do
  lowerRowSqlExprGo (← Lang.getPureQuotCtxCmd) lowerValWithLocals dbInfo scopes stx

private partial def rewriteRowFtsCalls (rowName : String) (stx : Syntax) : Syntax :=
  if stx.getKind == ``qedCall then
    match matchMethodCall? stx with
    | some (recv, meth, args) =>
        if (meth == "search" || meth == "searchRank") && extractDottedChain? (unwrapParens1 recv) == some [rowName] &&
           args.size >= 2 && args[0]!.getKind == ``qedCallArgPos && args[1]!.getKind == ``qedCallArgPos then
          let info := SourceInfo.fromRef stx
          let uCols := unwrapParens1 (args[0]!.getArg 0)
          let colStxs := if uCols.getKind == ``qedArrLit then (uCols.getArg 1).getSepArgs else #[uCols]
          let colNames := colStxs.filterMap parseStrLitArg?
          let fnNm := if meth == "search" then `Qed.Str.ftsMatch else `Qed.Str.ftsRank
          let qArg := rewriteRowFtsCalls rowName (args[1]!.getArg 0)
          let mkField (c : String) : Syntax :=
            Syntax.node info ``qedProj #[Syntax.node info ``qedIdent #[mkIdentFrom stx (Name.mkSimple rowName)], Syntax.atom info ".", mkIdentFrom stx (Name.mkSimple c)]
          let docStx : Syntax :=
            if h : 0 < colNames.size then
              let sp := Syntax.node info ``qedLitStr #[Syntax.mkStrLit " "]
              (colNames.extract 1 colNames.size).foldl (init := mkField colNames[0]) fun acc cn =>
                let withSp := Syntax.node info ``qedCat #[acc, Syntax.atom info "++", sp]
                Syntax.node info ``qedCat #[withSp, Syntax.atom info "++", mkField cn]
            else Syntax.node info ``qedLitStr #[Syntax.mkStrLit ""]
          let a0 := Syntax.node info ``qedCallArgPos #[docStx]
          let a1 := Syntax.node info ``qedCallArgPos #[qArg]
          Syntax.node info ``qedCall #[Syntax.node info ``qedIdent #[mkIdentFrom stx fnNm], Syntax.atom info "(",
            Syntax.node info `null #[a0, Syntax.atom info ",", a1], Syntax.atom info ")"]
        else match stx with | .node i k as => .node i k (as.map (rewriteRowFtsCalls rowName)) | o => o
    | none => match stx with | .node i k as => .node i k (as.map (rewriteRowFtsCalls rowName)) | o => o
  else match stx with | .node i k as => .node i k (as.map (rewriteRowFtsCalls rowName)) | o => o

@[noinline] private def parseWhereArgs (qctx : PureQuotCtx) (lowerValWithLocals : Array String → Syntax → CommandElabM Term)
    (dbInfo : DatabaseInfo) (dbAlias : String) (tbl : DbTableInfo) (rowTyId : Ident) (whereStxs : Array Syntax)
    (needCross : Bool := false) (insertRowVar? : Option Ident := none) (sqlAlias? : Option String := none) :
    CommandElabM (Term × Term × Array (String × Syntax) × Bool) := do
  let prefixes := #[dbAlias, dbInfo.shortName]
  let getSnapTy (ref : Syntax) : CommandElabM Ident := do
    let some snapConst := dbInfo.snapTypeConst? | mkDbErr ref s!"cross-table `any ... in ...` requires a multi-table `database` (`{dbInfo.shortName}` has no `Snap` type)"
    return mkIdent snapConst
  if whereStxs.isEmpty then
    let snapTyId? ← if needCross then some <$> getSnapTy rowTyId.raw else pure none
    return (qctx.runPure do
      match snapTyId? with | some sTy => `(fun (_ : $sTy) (_ : $rowTyId) => true) | none => `(fun (_ : $rowTyId) => true),
      mkCIdent `Qed.Server.Db.SqlExpr.litTrue, #[], needCross)
  let parsed ← Lang.mapCmd whereStxs fun wRaw => do
    let u := unwrapParens1 wRaw
    if u.getKind != ``qedLam1 then mkDbErr wRaw "database `.where(...)` expects a row lambda, e.g. `.where(r => r.id == noteId and r.ownerId == uid)`"
    let b := u.getArg 0; let rId : Ident := if b.isIdent then ⟨b⟩ else mkIdent `_row
    let rName := rId.getId.eraseMacroScopes.toString
    let (body, _) ← expandDbFnsInStx dbInfo.fns prefixes (u.getArg 2)
    return (wRaw, rId, rName, body)
  let isCross := needCross || parsed.any fun (_, _, _, body) => stxAny (·.getKind == ``qedAnyIn) body
  let snapTyId? ← if isCross then some <$> getSnapTy whereStxs[0]! else pure none
  let parts ← Lang.mapCmd parsed fun (_, rId, rName, body) => do
    let sqlW ← match insertRowVar? with
      | some rowVar =>
          let sqlRaw ← lowerRowSqlExprGo qctx (fun locs e => lowerValWithLocals (#[rName] ++ locs) e) dbInfo #[] body (some rName)
          pure <| qctx.runPure `(let $rId:ident : $rowTyId := $rowVar; $sqlRaw)
      | none => lowerRowSqlExprGo qctx lowerValWithLocals dbInfo #[(rName, tbl, sqlAlias?.getD tbl.tableName)] body
    let leanBody := rewriteRowFtsCalls rName body
    let predT ← match snapTyId? with
      | some sTy =>
          let snapId := mkIdent `_dbSnap
          let bVal ← lowerValWithLocals #[rName, "_dbSnap"] (rewriteSnapTables snapId (dbInfo.tables.map (·.tableName)) leanBody)
          pure <| qctx.runPure `(fun ($snapId:ident : $sTy) ($rId:ident : $rowTyId) => ($bVal : Bool))
      | none => pure <| qctx.runPure `(fun ($rId:ident : $rowTyId) => ($(← lowerValWithLocals #[rName] leanBody) : Bool))
    return (predT, sqlW, (rName, body))
  let infos := parts.map (·.2.2)
  if h : parts.size = 1 then
    let (p0, s0, _) := parts[0]'(by omega)
    return (p0, s0, infos, isCross)
  let sqlW := qctx.runPure (mkSqlAndChainPure (parts.map (·.2.1)))
  let predT := qctx.runPure do
    let rowId := mkIdent `_row
    match snapTyId? with
    | some sTy =>
        let snapId := mkIdent `_dbSnap
        let calls ← Lang.mapPQ parts fun (p, _, _) => `($p $snapId $rowId)
        let conj ← mkBoolConj calls
        `(fun ($snapId:ident : $sTy) ($rowId:ident : $rowTyId) => $conj)
    | none =>
        let calls ← Lang.mapPQ parts fun (p, _, _) => `($p $rowId)
        let conj ← mkBoolConj calls
        `(fun ($rowId:ident : $rowTyId) => $conj)
  return (predT, sqlW, infos, isCross)

private structure DbJoinMod where
  ref        : Syntax
  targetStx  : Syntax
  kind       : Name := `Qed.Server.Db.SqlJoinKind.inner
  rightPred? : Option Syntax := none
  fromTbl?   : Option Syntax := none
  onArg?     : Option Syntax := none
  asAlias?   : Option Syntax := none

private structure DbSetOpMod where
  ref       : Syntax
  opName    : Name
  targetStx : Syntax

private structure DbRecurseMod where
  ref       : Syntax
  onStx     : Syntax
  whereStx? : Option Syntax := none
  maxDepth  : Nat := 32

private structure DbChainMods where
  baseAlias? : Option Syntax := none
  wheres     : Array Syntax := #[]
  orderBy?   : Option Syntax := none
  limit?     : Option Syntax := none
  offset?    : Option Syntax := none
  columns?   : Option Syntax := none
  groupBy?   : Option Syntax := none
  distinct?  : Option Syntax := none
  having?    : Option Syntax := none
  forUpdate? : Option (Syntax × Name) := none
  withScore? : Option Syntax := none
  window?    : Option Syntax := none
  qualify?   : Option Syntax := none
  recurse?   : Option DbRecurseMod := none
  setOps     : Array DbSetOpMod := #[]
  joins      : Array DbJoinMod := #[]

partial def extractDbQueryChain? (calleeStx : Syntax) (rawArgs : Array Syntax) :
    Option (String × List String × Array (Syntax × String × Array Syntax)) :=
  let u := unwrapParens1 calleeStx
  match extractDottedChain? u with
  | some (aliasName :: rest) =>
      match rest with
      | [op] => some (aliasName, [], #[(calleeStx, op, rawArgs)])
      | [tbl, op] => some (aliasName, [tbl], #[(calleeStx, op, rawArgs)])
      | _ => none
  | _ =>
      if u.getKind == ``qedProj && (u.getArg 2).isIdent then
        let meth := (u.getArg 2).getId.eraseMacroScopes.toString
        let recv := unwrapParens1 (u.getArg 0)
        if recv.getKind == ``qedCall then
          (extractDbQueryChain? (recv.getArg 0) (recv.getArg 2).getSepArgs).map fun (al, tbls, steps) =>
            (al, tbls, steps.push (calleeStx, meth, rawArgs))
        else none
      else none

@[noinline] private def parseChainModifiers (opName : String) (prefixSteps : Array (Syntax × String × Array Syntax)) : CommandElabM DbChainMods :=
  Lang.foldlCmd prefixSteps ({} : DbChainMods) fun mods (ref, name, rawArgs) => do
    let onePos (lbl : String) : CommandElabM Syntax := do
      let (ps, ns) ← splitCallArgs lbl rawArgs (errRef := ref)
      if !ns.isEmpty || ps.size != 1 then mkDbErr ref s!"`{lbl}` expects a single positional argument"
      return ps[0]!
    let setOnce {α : Type} (cur : Option α) (lbl : String) (mk : CommandElabM α) : CommandElabM (Option α) := do
      if cur.isSome then mkDbErr ref s!"duplicate `{lbl}` in database query chain"
      some <$> mk
    match name with
    | "as"       => return { mods with baseAlias? := ← setOnce mods.baseAlias? ".as(...)" (onePos ".as(...)") }
    | "where"    => return { mods with wheres    := mods.wheres.push (← onePos ".where(...)") }
    | "orderBy"  => return { mods with orderBy?  := ← setOnce mods.orderBy?  ".orderBy(...)"  (onePos ".orderBy(...)") }
    | "limit"    => return { mods with limit?    := ← setOnce mods.limit?    ".limit(...)"    (onePos ".limit(...)") }
    | "offset"   => return { mods with offset?   := ← setOnce mods.offset?   ".offset(...)"   (onePos ".offset(...)") }
    | "columns"  => return { mods with columns?  := ← setOnce mods.columns?  ".columns(...)"  (onePos ".columns(...)") }
    | "groupBy"   => return { mods with groupBy?   := ← setOnce mods.groupBy?   ".groupBy(...)"   (onePos ".groupBy(...)") }
    | "having"    => return { mods with having?    := ← setOnce mods.having?    ".having(...)"    (onePos ".having(...)") }
    | "withScore" => return { mods with withScore? := ← setOnce mods.withScore? ".withScore(...)" (onePos ".withScore(...)") }
    | "window"    => return { mods with window?    := ← setOnce mods.window?    ".window(...)"    (onePos ".window(...)") }
    | "qualify"   => return { mods with qualify?   := ← setOnce mods.qualify?   ".qualify(...)"   (onePos ".qualify(...)") }
    | "distinct" =>
        let d? ← setOnce mods.distinct? ".distinct()" do
          let (ps, ns) ← splitCallArgs ".distinct()" rawArgs (errRef := ref)
          if !ps.isEmpty || !ns.isEmpty then mkDbErr ref "`.distinct()` takes no arguments"
          return ref
        return { mods with distinct? := d? }
    | "forUpdate" =>
        let fu? ← setOnce mods.forUpdate? ".forUpdate(...)" do
          let (ps, ns) ← splitCallArgs ".forUpdate(...)" rawArgs (some ["skipLocked", "nowait"]) (errRef := ref)
          if !ps.isEmpty then mkDbErr ref "`.forUpdate(...)` accepts only optional named arguments `skipLocked = true` or `nowait = true`"
          let parseBoolLit (k : String) (s? : Option Syntax) : CommandElabM Bool := match s? with
            | none => pure false
            | some s =>
                let u := unwrapParens1 s
                if u.getKind == ``qedIdent then
                  match (u.getArg 0).getId.eraseMacroScopes with
                  | `true => pure true | `false => pure false
                  | _ => mkDbErr s s!"`.forUpdate({k} = ...)` expects boolean literal `true` or `false`"
                else mkDbErr s s!"`.forUpdate({k} = ...)` expects boolean literal `true` or `false`"
          let skip ← parseBoolLit "skipLocked" (findNamedArg? ns "skipLocked")
          let nw ← parseBoolLit "nowait" (findNamedArg? ns "nowait")
          if skip && nw then mkDbErr ref "`.forUpdate(...)` cannot set both `skipLocked = true` and `nowait = true`"
          let modeNm := if skip then `Qed.Server.Db.SqlLockMode.skipLocked else if nw then `Qed.Server.Db.SqlLockMode.nowait else `Qed.Server.Db.SqlLockMode.update
          return (ref, modeNm)
        return { mods with forUpdate? := fu? }
    | "join" | "leftJoin" | "fullJoin" =>
        let lbl := s!".{name}(...)"
        let (ps, ns) ← splitCallArgs lbl rawArgs (some ["on", "from", "as"]) (errRef := ref)
        if ps.size < 1 || ps.size > 2 then
          mkDbErr ref s!"`{lbl}` expects `(tableOrSubquery[, p => ...][, as = \"alias\"][, from = \"prevAlias\"][, on = \"col\" | (a, b) => ...])`"
        let kindNm := match name with
          | "leftJoin" => `Qed.Server.Db.SqlJoinKind.left
          | "fullJoin" => `Qed.Server.Db.SqlJoinKind.full
          | _ => `Qed.Server.Db.SqlJoinKind.inner
        return { mods with joins := mods.joins.push {
          ref, targetStx := ps[0]!, kind := kindNm,
          rightPred? := ps[1]?, fromTbl? := findNamedArg? ns "from",
          onArg? := findNamedArg? ns "on", asAlias? := findNamedArg? ns "as" } }
    | "union" | "unionAll" | "intersect" | "except" =>
        let opNm := match name with
          | "unionAll" => `Qed.Server.Db.SqlSetOp.unionAll
          | "intersect" => `Qed.Server.Db.SqlSetOp.intersect
          | "except" => `Qed.Server.Db.SqlSetOp.except
          | _ => `Qed.Server.Db.SqlSetOp.union
        return { mods with setOps := mods.setOps.push { ref, opName := opNm, targetStx := ← onePos s!".{name}(...)" } }
    | "recurse" =>
        let rec? ← setOnce mods.recurse? ".recurse(...)" do
          let (ps, ns) ← splitCallArgs ".recurse(...)" rawArgs (some ["on", "where", "maxDepth"]) (errRef := ref)
          if !ps.isEmpty then mkDbErr ref "`.recurse(...)` expects named arguments `on = (cur, next) => ...`, optional `where = next => ...`, optional `maxDepth = N`"
          let some onStx := findNamedArg? ns "on"
            | mkDbErr ref "`.recurse(...)` requires `on = (cur, next) => ...`"
          let maxDepth ← match findNamedArg? ns "maxDepth" with
            | none => pure 32
            | some ds =>
                let ud := unwrapParens1 ds
                if ud.getKind == ``qedLitNum then
                  let n := (⟨ud.getArg 0⟩ : TSyntax `num).getNat
                  if n == 0 || n > 1000 then mkDbErr ds "`.recurse(maxDepth = ...)` must be between 1 and 1000"
                  pure n
                else mkDbErr ds "`.recurse(maxDepth = ...)` must be a positive integer literal"
          return { ref, onStx, whereStx? := findNamedArg? ns "where", maxDepth }
        return { mods with recurse? := rec? }
    | _ => mkDbErr ref s!"unknown query chain modifier `.{name}(...)` before `.{opName}(...)` (expected `.as`, `.where`, `.orderBy`, `.limit`, `.offset`, `.columns`, `.distinct`, `.forUpdate`, `.withScore`, `.join`, `.leftJoin`, `.fullJoin`, `.groupBy`, `.having`, `.window`, `.qualify`, `.recurse`, `.union`, `.unionAll`, `.intersect`, or `.except`)"

@[noinline] private def lowerOptNat (qctx : PureQuotCtx) (lowerVal : Syntax → CommandElabM Term) (s? : Option Syntax) : CommandElabM Term :=
  match s? with
  | none => pure (mkCIdent `Option.none)
  | some s => do let v ← lowerVal s; pure <| qctx.runPure do mkOptTerm (some (← `(($v : Nat))))

private structure DbCallCtx where
  qctx : PureQuotCtx
  lowerValWithLocals : Array String → Syntax → CommandElabM Term
  fnName : String
  dbAlias : String
  opName : String
  opQual : String
  dbInfo : DatabaseInfo
  stx : Syntax
  tbl : DbTableInfo
  cfgId : Ident
  rowTyId : Ident
  rowInvId : Ident
  readPolId : Ident
  txOptT : Term
  inTx : Bool
  ctxId : Term
  tblSqlId : Term
  allColsT : Term
  snapTyId? : Option Ident
  posArgs : Array Syntax
  namedArgs : Array (String × Syntax)
  mods : DbChainMods
  wrapField : Term → PureQuotM Term

private def DbCallCtx.q {α : Type} (c : DbCallCtx) (k : PureQuotM α) : α := c.qctx.runPure k
private def DbCallCtx.tid (c : DbCallCtx) (t : DbTableInfo) (s : Name) : Ident := mkIdentFrom c.stx (t.rowTypeConst ++ s)
private def DbCallCtx.lowerVal (c : DbCallCtx) (s : Syntax) : CommandElabM Term := c.lowerValWithLocals #[] s
private def DbCallCtx.findNamed (c : DbCallCtx) (k : String) : Option Syntax := findNamedArg? c.namedArgs k
private def DbCallCtx.qualName (c : DbCallCtx) : String := s!"{c.dbInfo.shortName}.{c.tbl.tableName}"
private def DbCallCtx.readPolKind (c : DbCallCtx) : String := s!"read policy `{c.qualName}.read`"
private def DbCallCtx.readPolHint (c : DbCallCtx) (t : DbTableInfo := c.tbl) (clause := "`.where(r => ...)`") : String :=
  mkPolHint s!"{c.dbInfo.shortName}.{t.tableName}" "read" t.readPolicyLabel s!"Ensure {clause} (together with `requires` / `if` guards) implies"
private def DbCallCtx.forTable (c : DbCallCtx) (tbl : DbTableInfo) (opName : String := c.opName) (mods : DbChainMods := {}) : DbCallCtx :=
  let (tblSqlId, allColsT) := c.q (mkTblSqlPartsPure tbl)
  { c with tbl, opName, opQual := s!"{c.fnName} → {c.dbInfo.shortName}.{tbl.tableName}.{opName}",
           rowTyId := mkIdentFrom c.stx tbl.rowTypeConst,
           rowInvId := mkIdentFrom c.stx (tbl.rowTypeConst ++ `RowInv),
           readPolId := mkIdentFrom c.stx (tbl.rowTypeConst ++ `ReadPolicy),
           tblSqlId, allColsT, mods }

private def DbCallCtx.parseWhere (c : DbCallCtx) (whereStxs : Array Syntax := c.mods.wheres) (needCross := false)
    (tbl : DbTableInfo := c.tbl) (rowTyId : Ident := c.rowTyId) : CommandElabM (Term × Term × Array (String × Syntax) × Bool) :=
  parseWhereArgs c.qctx c.lowerValWithLocals c.dbInfo c.dbAlias tbl rowTyId whereStxs needCross

@[noinline] private def mkRowProof (c : DbCallCtx) (isCross : Bool) (predT : Term) (unfolds : Array Ident)
    (kind hint : String) (mkRhs : Ident → PureQuotM Term) (rowVar : Ident := mkIdent `r) : CommandElabM Term := do
  if isCross && c.snapTyId?.isNone then mkDbErr c.stx s!"internal error: missing `Snap` type for database `{c.dbInfo.shortName}`"
  return c.q do
    let pf ← mkDbProveTac unfolds kind c.opQual hint; let rhs ← mkRhs rowVar; let snapVar := mkIdent `_dbSnap
    if isCross then `(($pf : ∀ ($snapVar:ident : $(c.snapTyId?.get!)) ($rowVar:ident : $(c.rowTyId)), $(c.rowInvId) $rowVar → $predT $snapVar $rowVar = true → $rhs))
    else `(($pf : ∀ ($rowVar:ident : $(c.rowTyId)), $(c.rowInvId) $rowVar → $predT $rowVar = true → $rhs))

@[noinline] private def mkPolProof (c : DbCallCtx) (isCross hasCrossPol : Bool) (predT : Term) (polId : Ident) (kind hint : String) : CommandElabM Term :=
  mkRowProof c isCross predT #[c.rowInvId, polId] kind hint fun r =>
    mkAppTermsPure polId (if isCross && hasCrossPol then #[mkIdent `_dbSnap, c.ctxId, r] else #[c.ctxId, r])

private def DbCallCtx.authTerm (c : DbCallCtx) : PureQuotM Term := `(($(c.ctxId)).auth)

@[noinline] private def lowerLimOff (c : DbCallCtx) (isOne : Bool) : CommandElabM (Term × Term) :=
  if isOne then pure (c.q (mkOptTerm (some (Syntax.mkNumLit "1"))), (mkCIdent `Option.none : Term))
  else do pure (← lowerOptNat c.qctx c.lowerVal c.mods.limit?, ← lowerOptNat c.qctx c.lowerVal c.mods.offset?)

@[noinline] private def mkProjColsDecFn (c : DbCallCtx) (projCols : Array (Syntax × DbColumnInfo))
    (extraDecs : Array (String × Term) := #[]) : PureQuotM Term := do
  let colDecs ← Lang.mapIdxPQ projCols fun (cs, ci) idx => do
    return (mkIdent (Name.mkSimple s!"_pc{idx}"), ci.name, ← mkAppC `Qed.Server.Db.fromSqlOfField #[← mkFieldProjLam c.rowTyId (mkIdentFrom cs (Name.mkSimple ci.name))])
  let xDecs ← Lang.mapIdxPQ extraDecs fun (lbl, dec) idx => pure (mkIdent (Name.mkSimple s!"_px{idx}"), lbl, dec)
  let allDecs := colDecs ++ xDecs
  let vId := mkIdent `_pvals
  let body ← mkDecodeRowBody vId allDecs (← buildTupleVal (allDecs.map fun (id, _, _) => (⟨id.raw⟩ : Term)))
  `(fun ($vId:ident : Qed.Server.Db.DbRow) => $body)

@[noinline] private def mkCheckedRowDecFn (c : DbCallCtx) (tbl : DbTableInfo) (errMsg : String) : PureQuotM Term := do
  let vId := mkIdent `_rvals; let rId := mkIdent `_rrow
  let decRow := c.tid tbl `decodeRow; let invB := c.tid tbl `rowInvBool
  `(fun ($vId:ident : Qed.Server.Db.DbRow) => do
    let $rId:ident ← ($decRow:term $vId:ident)
    if !($invB:term $rId:ident) then return ← Except.error $(Syntax.mkStrLit errMsg)
    return $rId)

@[noinline] private def mkRowRunCallPure (c : DbCallCtx) (isOne : Bool) (qT proofT runPredT errLit encWriteT : Term) : PureQuotM Term := do
  mkAppC (if isOne then `Qed.Server.Db.dbRunOneRow else `Qed.Server.Db.dbRunRows)
    #[c.cfgId, qT, c.tid c.tbl `decodeRow, c.rowInvId, c.tid c.tbl `rowInvBool, c.tid c.tbl `rowInvBool_sound,
      proofT, runPredT, errLit, c.txOptT, encWriteT, ← mkListTerm (← mkTblEncReadPure c.tbl), ← c.authTerm]

@[noinline] private def mkColOrReadPolProof (c : DbCallCtx) (isCross : Bool) (predT : Term)
    (matchingColPols : Array DbColReadPolicyInfo) (byHint : String := "") : CommandElabM Term := do
  if matchingColPols.isEmpty then
    mkPolProof c isCross c.tbl.hasCrossReadPolicy predT c.readPolId c.readPolKind (c.readPolHint ++ byHint)
  else
    let unfolds := #[c.rowInvId, c.readPolId] ++ matchingColPols.map (mkIdentFrom c.stx ·.policyConst)
    let extraLabels := String.intercalate " or " (matchingColPols.toList.map fun cp => cp.label)
    let colHint := s!"{c.readPolHint} (or column read policy `{extraLabels}`)."
    mkRowProof c isCross predT unfolds c.readPolKind colHint fun r => do
      let base ← mkAppTermsPure c.readPolId (if isCross && c.tbl.hasCrossReadPolicy then #[mkIdent `_dbSnap, c.ctxId, r] else #[c.ctxId, r])
      Lang.foldlPQ matchingColPols base fun acc cp => do
        let cpId := mkIdentFrom c.stx cp.policyConst
        let cpApp ← mkAppTermsPure cpId (if isCross && cp.hasCross then #[mkIdent `_dbSnap, c.ctxId, r] else #[c.ctxId, r])
        `($acc ∨ $cpApp)

@[noinline] private def rejectExtraMods (c : DbCallCtx) (allowOrder allowLimit allowCols allowJoin allowGroup : Bool)
    (allowDistinct allowHaving allowForUpdate allowScore : Bool := false)
    (allowWindow allowRecurse allowSetOp allowBaseAlias : Bool := false) : CommandElabM Unit := do
  if !allowOrder && c.mods.orderBy?.isSome then mkDbErr c.stx s!"`.orderBy(...)` is not supported on `{c.qualName}.{c.opName}`"
  if !allowLimit && (c.mods.limit?.isSome || c.mods.offset?.isSome) then mkDbErr c.stx s!"`.limit(...)`/`.offset(...)` is not supported on `{c.qualName}.{c.opName}`"
  if !allowCols && c.mods.columns?.isSome then mkDbErr c.stx s!"`.columns(...)` is only supported on `.select()`, `.findOne()`, `.window()`, `.recurse()`, set operations, and `.distinct().count()`"
  if !allowJoin && !c.mods.joins.isEmpty then mkDbErr c.stx s!"`.join(...)`/`.leftJoin(...)`/`.fullJoin(...)` is only supported on `.select()` and `.findOne()`"
  if !allowGroup && c.mods.groupBy?.isSome then mkDbErr c.stx s!"`.groupBy(...)` is only supported on `.count()`, `.sum(...)`, `.min(...)`, `.max(...)`, `.avg(...)`, `.arrayAgg(...)`, `.stringAgg(...)`, and `.aggregate(...)`"
  if !allowDistinct && c.mods.distinct?.isSome then mkDbErr c.mods.distinct?.get! s!"`.distinct()` is only supported on `.select()`, `.selectMeta()`, set operations, and `.columns(...).distinct().count()`"
  if !allowHaving && c.mods.having?.isSome then mkDbErr c.mods.having?.get! s!"`.having(...)` is only supported after `.groupBy(...)`"
  if !allowForUpdate && c.mods.forUpdate?.isSome then mkDbErr c.mods.forUpdate?.get!.1 s!"`.forUpdate(...)` is only supported on `.select()`, `.findOne()`, `.selectMeta()`, and `.findOneMeta()`"
  if !allowScore && c.mods.withScore?.isSome then mkDbErr c.mods.withScore?.get! s!"`.withScore(...)` is only supported on `.select()` and `.findOne()`"
  if !allowWindow && (c.mods.window?.isSome || c.mods.qualify?.isSome) then mkDbErr c.stx s!"`.window(...)`/`.qualify(...)` is only supported on `.select()` and `.findOne()`"
  if !allowRecurse && c.mods.recurse?.isSome then mkDbErr c.stx s!"`.recurse(...)` is only supported on `.select()` and `.findOne()`"
  if !allowSetOp && !c.mods.setOps.isEmpty then mkDbErr c.stx s!"`.union(...)`/`.unionAll(...)`/`.intersect(...)`/`.except(...)` is only supported on `.select()` and `.findOne()`"
  if !allowBaseAlias && c.mods.baseAlias?.isSome then mkDbErr c.mods.baseAlias?.get! "`.as(...)` is only supported on joined queries (`.join`, `.leftJoin`, `.fullJoin`)"

@[noinline] private def parseSelectOrderBy (c : DbCallCtx) : CommandElabM (Term × Term × Array String) := do
  let some stx := c.mods.orderBy? | return (mkCIdent `List.nil, mkCIdent `List.nil, #[])
  let u := unwrapParens1 stx
  if u.getKind == ``qedLam1 then
    let b := u.getArg 0; let rName := if b.isIdent then b.getId.eraseMacroScopes.toString else "_row"
    let body := u.getArg 2
    let items : Array Syntax :=
      if body.getKind == ``qedParen && (body.getArg 1).getSepArgs.size > 1 then (body.getArg 1).getSepArgs else #[body]
    let colNames := c.tbl.columns.map (·.name)
    let (specTs, refCols) ← Lang.foldlCmd items (#[], (#[] : Array String)) fun (acc, cols) item => do
      let ui := unwrapParens1 item
      let (isDesc, exprStx) := if ui.getKind == ``qedNeg then (true, ui.getArg 1) else (false, ui)
      let exprT ← lowerRowSqlExprGo c.qctx c.lowerValWithLocals c.dbInfo #[(rName, c.tbl, c.tbl.tableName)] exprStx
      let touched := stxCollectRowCols rName colNames exprStx
      let dirC := mkCIdent (if isDesc then `Qed.Server.Db.SqlOrderDir.desc else `Qed.Server.Db.SqlOrderDir.asc)
      let specT := c.q (mkAppC `Qed.Server.Db.SqlOrderSpec.mk #[exprT, dirC, mkCIdent `Qed.Server.Db.SqlNullsOrder.default])
      return (acc.push specT, touched.foldl pushUnique cols)
    return (mkCIdent `List.nil, c.q (mkListTerm specTs), refCols)
  let items ← parseOrderByRawItems stx "`.orderBy(...)`"
  let checked ← Lang.mapCmd items fun (cs, colName, isDesc, nullsNm) => do
    let colInfo ← findDbCol cs c.tbl colName (fun col t => s!"`orderBy` references unknown column `{col}` on table `{t}`")
    if colInfo.encKey?.isSome then mkDbErr cs s!"cannot `orderBy` encrypted column `{c.tbl.tableName}.{colName}` (AES-256-GCM uses randomized nonces)"
    return (colName, isDesc, nullsNm)
  let refCols := checked.map (·.1)
  if checked.all (·.2.2 == `Qed.Server.Db.SqlNullsOrder.default) then
    let ordT := c.q do
      mkListTerm (← Lang.mapPQ checked fun (colName, isDesc, _) => do
        mkPairTerm (← mkSqlIdentTermPure colName) (mkCIdent (if isDesc then `Qed.Server.Db.SqlOrderDir.desc else `Qed.Server.Db.SqlOrderDir.asc)))
    return (ordT, mkCIdent `List.nil, refCols)
  else
    let ordExprsT := c.q do
      mkListTerm (← Lang.mapPQ checked fun (colName, isDesc, nullsNm) => do
        let colE ← mkAppC `Qed.Server.Db.SqlExpr.col #[← mkSqlIdentTermPure colName]
        mkAppC `Qed.Server.Db.SqlOrderSpec.mk #[colE, mkCIdent (if isDesc then `Qed.Server.Db.SqlOrderDir.desc else `Qed.Server.Db.SqlOrderDir.asc), mkCIdent nullsNm])
    return (mkCIdent `List.nil, ordExprsT, refCols)

@[noinline] private def parseWithScore (c : DbCallCtx) : CommandElabM (Option Term × Array String) := do
  let some stx := c.mods.withScore? | return (none, #[])
  let u := unwrapParens1 stx
  unless u.getKind == ``qedLam1 do
    mkDbErr stx "`.withScore(...)` expects a row lambda, e.g. `.withScore(r => r.embedding.cosineDistance(q))`"
  let b := u.getArg 0; let rName := if b.isIdent then b.getId.eraseMacroScopes.toString else "_row"
  let body := u.getArg 2
  let exprT ← lowerRowSqlExprGo c.qctx c.lowerValWithLocals c.dbInfo #[(rName, c.tbl, c.tbl.tableName)] body
  let touched := stxCollectRowCols rName (c.tbl.columns.map (·.name)) body
  return (some exprT, touched)

@[noinline] private def rejectTerminalArgs (c : DbCallCtx) : CommandElabM Unit := do
  if !c.posArgs.isEmpty || !c.namedArgs.isEmpty then
    mkDbErr c.stx s!"`{c.qualName}.{c.opName}()` takes no arguments; chain `.where(r => ...)`, `.orderBy(...)`, `.limit(...)`, `.offset(...)`, `.distinct()`, `.forUpdate()`, or `.columns(...)` before `.{c.opName}()`"

@[noinline] private def lowerDbSelect (c : DbCallCtx) : CommandElabM (Term × Bool) := do
  rejectTerminalArgs c
  if c.opName == "count" then
    let isDist := c.mods.distinct?.isSome
    if isDist then
      rejectExtraMods c false false true false false (allowDistinct := true)
      let some colsStx := c.mods.columns?
        | mkDbErr c.mods.distinct?.get! "`.distinct().count()` requires `.columns(...)` to specify the distinct column(s), e.g. `.columns(\"authorId\").distinct().count()`"
      let projCols ← parseColNameList c.tbl colsStx "`.columns(...)`" true (forbidDup := true) (forbidEnc := true)
        (fmtErr := fun col t => s!"unknown column `{col}` on table `{t}`")
      let projNames := projCols.map (·.2.name)
      let candColPols := c.tbl.colReadPolicies.filter fun cp => cp.byCols.isEmpty && projNames.all (cp.cols.contains ·)
      let needCross := c.tbl.hasCrossReadPolicy || candColPols.any (·.hasCross)
      let (predT, sqlW, _, isCross) ← c.parseWhere (needCross := needCross)
      let pf ← mkColOrReadPolProof c isCross predT candColPols
      return (c.q do
        let distIds ← mkListTerm (← Lang.mapPQ projCols fun (_, ci) => mkSqlIdentTermPure ci.name)
        mkAppC `Qed.Server.Db.dbCount #[c.cfgId, ← mkAppC `Qed.Server.Db.SqlQuery.count #[c.tblSqlId, sqlW, distIds], pf, c.txOptT, ← c.authTerm], false)
    rejectExtraMods c false false false false false
    let (polId, hasCrossPol, polKind, polHint) :=
      if c.tbl.hasCountPolicy then
        (c.tid c.tbl `CountPolicy, c.tbl.hasCrossCountPolicy, s!"count policy `{c.qualName}.count`",
          mkPolHint c.qualName "count" c.tbl.countPolicyLabel "Ensure `.where(r => ...)` (together with `requires` / `if` guards) implies")
      else (c.readPolId, c.tbl.hasCrossReadPolicy, c.readPolKind, c.readPolHint)
    let (predT, sqlW, _, isCross) ← c.parseWhere (needCross := hasCrossPol)
    let pf ← mkPolProof c isCross hasCrossPol predT polId polKind polHint
    return (c.q do mkAppC `Qed.Server.Db.dbCount #[c.cfgId, ← mkAppC `Qed.Server.Db.SqlQuery.count #[c.tblSqlId, sqlW, mkCIdent `List.nil], pf, c.txOptT, ← c.authTerm], false)
  let isOne := c.opName == "findOne" || c.opName == "findOneMeta"
  let isMeta := c.opName == "selectMeta" || c.opName == "findOneMeta"
  rejectExtraMods c true (!isOne) (!isMeta) false false (allowDistinct := !isOne) (allowForUpdate := true) (allowScore := !isMeta)
  let isDist := c.mods.distinct?.isSome
  if let some (fuRef, _) := c.mods.forUpdate? then
    unless c.inTx do
      mkDbErr fuRef "`.forUpdate(...)` can only be used inside a `db.transaction:` block (row locks are released immediately outside a transaction)"
    if isDist then
      mkDbErr fuRef "`.forUpdate(...)` cannot be combined with `.distinct()` (PostgreSQL forbids `SELECT DISTINCT ... FOR UPDATE`)"
  let distT : Term := c.q (pure (quote isDist))
  let forUpdT : Term := c.q (mkOptTerm (c.mods.forUpdate?.map fun (_, m) => mkCIdent m))
  let (ordT, ordExprsT, ordCols) ← parseSelectOrderBy c
  let (scoreExpr?, scoreCols) ← parseWithScore c
  let scoreOptT : Term := c.q (mkOptTerm scoreExpr?)
  let (limT, offT) ← lowerLimOff c isOne
  let mkProjCall (sqlW pf colsT decT encT : Term) : Term := c.q do
    let qT ← mkAppC `Qed.Server.Db.SqlQuery.select #[c.tblSqlId, colsT, sqlW, ordT, limT, offT, distT, forUpdT, ordExprsT, scoreOptT]
    mkAppC (if isOne then `Qed.Server.Db.dbFindOneProj else `Qed.Server.Db.dbSelectProj) #[c.cfgId, qT, decT, pf, c.txOptT, encT, ← c.authTerm]
  if isMeta then
    unless c.tbl.hasMeta do
      mkDbErr c.stx s!"`{c.opName}` is only available on tables with both encrypted and non-encrypted columns (`{c.qualName}` can use `{if isOne then "findOne" else "select"}` directly)"
    if scoreExpr?.isSome then
      mkDbErr c.mods.withScore?.get! s!"`.withScore(...)` cannot be combined with `{c.opName}` (use `.columns(...).withScore(...).select()` instead)"
    for cn in ordCols do
      if (c.tbl.columns.find? (·.name == cn)).any (·.encKey?.isSome) then
        mkDbErr c.stx s!"cannot `orderBy` encrypted column `{c.qualName}.{cn}` in `{c.opName}`"
    let (polId, hasCrossPol, polKind, polHint) :=
      if c.tbl.hasReadMetaPolicy then
        (c.tid c.tbl `ReadMetaPolicy, c.tbl.hasCrossReadMetaPolicy, s!"read_meta policy `{c.qualName}.read_meta`",
          mkPolHint c.qualName "read_meta" c.tbl.readMetaPolicyLabel "Ensure `.where(r => ...)` (together with `requires` / `if` guards) implies")
      else (c.readPolId, c.tbl.hasCrossReadPolicy, c.readPolKind, c.readPolHint)
    let (predT, sqlW, _, isCross) ← c.parseWhere (needCross := hasCrossPol)
    let pf ← mkPolProof c isCross hasCrossPol predT polId polKind polHint
    return (mkProjCall sqlW pf (c.tid c.tbl `metaColumns) (c.tid c.tbl `decodeMetaRow) (mkCIdent `List.nil), false)
  if let some colsStx := c.mods.columns? then
    let projCols ← parseColNameList c.tbl colsStx "`.columns(...)`" true (forbidDup := true) (forbidEnc := isDist)
      (fmtErr := fun col t => s!"unknown column `{col}` on table `{t}`")
    let projNames := projCols.map (·.2.name)
    let allReadNames := (ordCols ++ scoreCols).foldl pushUnique projNames
    let candColPols := c.tbl.colReadPolicies.filter fun cp => allReadNames.all (cp.cols.contains ·)
    let needCross := c.tbl.hasCrossReadPolicy || candColPols.any (·.hasCross)
    let (predT, sqlW, whereInfos, isCross) ← c.parseWhere (needCross := needCross)
    let matchingColPols := candColPols.filter fun cp => cp.byCols.isEmpty || (isOne && whereInfosSatisfyByCols whereInfos cp.byCols)
    let byHint := if matchingColPols.isEmpty && candColPols.any (!·.byCols.isEmpty) then
        " Note: `policy read(...) by ...` requires `.findOne()` with an exact top-level `r.<col> == <val>` filter."
      else ""
    let pf ← mkColOrReadPolProof c isCross predT matchingColPols byHint
    let (colsT, decFnT, encT) := c.q do
      let projColIdTs ← Lang.mapPQ projCols fun (_, ci) => mkSqlIdentTermPure ci.name
      let projEncTs ← mkColsEncPairs c.tbl.tableName (projCols.map fun (_, ci) => (ci.name, ci.encKey?)) fun _ idx => Syntax.mkNumLit (toString idx)
      let colDecs ← Lang.mapIdxPQ projCols fun (cs, ci) idx => do
        return (mkIdent (Name.mkSimple s!"_pc{idx}"), ci.name, ← mkAppC `Qed.Server.Db.fromSqlOfField #[← mkFieldProjLam c.rowTyId (mkIdentFrom cs (Name.mkSimple ci.name))])
      let pvalsId := mkIdent `_pvals
      let allDecs ← if scoreExpr?.isSome then
          let scId := mkIdent `_score
          let scDec ← `(Qed.Server.Db.FromSql.fromSql (α := Float))
          pure (colDecs.push (scId, "_score", scDec))
        else pure colDecs
      let retTerm ← buildTupleVal (allDecs.map fun (id, _, _) => (⟨id.raw⟩ : Term))
      let body ← mkDecodeRowBody pvalsId allDecs retTerm
      return (← mkListTerm projColIdTs, ← `(fun ($pvalsId:ident : Qed.Server.Db.DbRow) => $body), ← mkListTerm projEncTs)
    return (mkProjCall sqlW pf colsT decFnT encT, false)
  if isDist && c.tbl.columns.any (·.encKey?.isSome) then
    mkDbErr c.mods.distinct?.get! s!"cannot use `.distinct()` on full rows of `{c.qualName}` because it has `encrypted(...)` columns; project non-encrypted columns with `.columns(...)` or `.selectMeta()` instead"
  let (predT, sqlW, _, isCross) ← c.parseWhere (needCross := c.tbl.hasCrossReadPolicy)
  let pf ← mkPolProof c isCross c.tbl.hasCrossReadPolicy predT c.readPolId c.readPolKind c.readPolHint
  if scoreExpr?.isSome then
    let nCols := c.tbl.columns.size
    let (decFnT, encT) := c.q do
      let vId := mkIdent `_svals; let rId := mkIdent `_srow; let scId := mkIdent `_score
      let decRow := c.tid c.tbl `decodeRow; let invB := c.tid c.tbl `rowInvBool
      let runPredT ← if isCross then `(fun (_ : $(c.rowTyId)) => true) else pure predT
      let body ← `(do
        let $rId:ident ← ($decRow:term (($vId:ident).extract 0 $(Syntax.mkNumLit (toString nCols))))
        if !($invB:term $rId:ident && $runPredT:term $rId:ident) then
          return ← Except.error "database row violated verified table invariant or query predicate"
        let $scId:ident ← match ($vId:ident)[$(Syntax.mkNumLit (toString nCols))]? with
          | some _sv => Qed.Server.Db.FromSql.fromSql (α := Float) _sv
          | none => Except.error "missing score column in database row"
        return ($rId:ident, $scId:ident))
      return (← `(fun ($vId:ident : Qed.Server.Db.DbRow) => $body), ← mkListTerm (← mkTblEncReadPure c.tbl))
    return (mkProjCall sqlW pf c.allColsT decFnT encT, false)
  return (c.q do
    let qT ← mkAppC `Qed.Server.Db.SqlQuery.select #[c.tblSqlId, c.allColsT, sqlW, ordT, limT, offT, distT, forUpdT, ordExprsT, scoreOptT]
    let runPredT ← if isCross then `(fun (_ : $(c.rowTyId)) => true) else pure predT
    let errLit := Syntax.mkStrLit (if isCross then "database row violated verified table invariant" else "database row violated verified table invariant or query predicate")
    mkRowRunCallPure c isOne qT pf runPredT errLit (mkCIdent `List.nil), false)

@[noinline] private def parseAggTerminalCol (c : DbCallCtx) : CommandElabM (Syntax × DbColumnInfo) := do
  if !c.namedArgs.isEmpty || c.posArgs.size != 1 then
    mkDbErr c.stx s!"`{c.qualName}.{c.opName}(...)` expects a single column selector (e.g. `.{c.opName}(\"price\")`); chain `.where(r => ...)` before `.{c.opName}(...)`"
  let colStx := c.posArgs[0]!
  let colInfo ← parseAggColArg c.tbl colStx
  if c.opName == "sum" && !(colInfo.isNat || colInfo.isInt) then
    mkDbErr colStx s!"`.sum(...)` requires a numeric (`Nat` or `Int`) column, but `{c.tbl.tableName}.{colInfo.name}` is not"
  return (colStx, colInfo)

@[noinline] private def lowerDbAgg (c : DbCallCtx) : CommandElabM (Term × Bool) := do
  rejectExtraMods c false false false false false
  let (colStx, colInfo) ← parseAggTerminalCol c
  let (predT, sqlW, _, isCross) ← c.parseWhere (needCross := c.tbl.hasCrossReadPolicy)
  let pf ← mkPolProof c isCross c.tbl.hasCrossReadPolicy predT c.readPolId c.readPolKind c.readPolHint
  return (c.q do
    let aggOp := mkCIdent <| match c.opName with | "sum" => `Qed.Server.Db.SqlAggOp.sum | "min" => `Qed.Server.Db.SqlAggOp.min | _ => `Qed.Server.Db.SqlAggOp.max
    let qT ← mkAppC `Qed.Server.Db.SqlQuery.aggregate #[aggOp, c.tblSqlId, ← mkSqlIdentTermPure colInfo.name, sqlW]
    if c.opName == "sum" then mkAppC (if colInfo.isNat then `Qed.Server.Db.dbSumNat else `Qed.Server.Db.dbSumInt) #[c.cfgId, qT, pf, c.txOptT, ← c.authTerm]
    else mkAppC `Qed.Server.Db.dbAggOpt #[c.cfgId, qT, ← mkFieldProjLam c.rowTyId (mkIdentFrom colStx (Name.mkSimple colInfo.name)), pf, c.txOptT, ← c.authTerm], false)

@[noinline] private def lowerDbGroupAgg (c : DbCallCtx) (groupStx : Syntax) : CommandElabM (Term × Bool) := do
  rejectExtraMods c true true false false true (allowHaving := true)
  let groupCols ← parseColNameList c.tbl groupStx "`.groupBy(...)`" true (forbidDup := true) (forbidEnc := true)
    (fmtErr := fun col t => s!"unknown column `{col}` on table `{t}`")
  let aggCol? ← if c.opName == "count" then rejectTerminalArgs c; pure none
    else some <$> parseAggTerminalCol c
  let groupNames := groupCols.map (·.2.name)
  let ordT ← match c.mods.orderBy? with
    | none => pure (mkCIdent `List.nil : Term)
    | some oStx => do
        let items ← parseOrderByRawItems oStx "`.orderBy(...)` after `.groupBy(...)`"
        let ordTs ← Lang.mapCmd items fun (cs, ordName, isDesc, _) => do
          let dirC := mkCIdent (if isDesc then `Qed.Server.Db.SqlOrderDir.desc else `Qed.Server.Db.SqlOrderDir.asc)
          if ordName == c.opName then
            return c.q (mkAppC `Qed.Server.Db.SqlGroupOrderBy.agg #[dirC])
          else if groupNames.contains ordName then
            return c.q do mkAppC `Qed.Server.Db.SqlGroupOrderBy.col #[← mkSqlIdentTermPure ordName, dirC]
          else
            mkDbErr cs s!"`.orderBy(\"{if isDesc then "-" else ""}{ordName}\")` after `.groupBy(...)` must reference a grouped column ({String.intercalate ", " (groupNames.toList.map fun s => s!"`{s}`")}) or `\"{c.opName}\"`"
        pure <| c.q (mkListTerm ordTs)
  let limT ← lowerOptNat c.qctx c.lowerVal c.mods.limit?
  let offT ← lowerOptNat c.qctx c.lowerVal c.mods.offset?
  let gOp := mkCIdent <| match c.opName with
    | "count" => `Qed.Server.Db.SqlGroupAggOp.count | "sum" => `Qed.Server.Db.SqlGroupAggOp.sum
    | "min" => `Qed.Server.Db.SqlGroupAggOp.min | _ => `Qed.Server.Db.SqlGroupAggOp.max
  let aggColIdOptT : Term := c.q do
    match aggCol? with
    | none => pure (mkCIdent `Option.none : Term)
    | some (_, ci) => mkOptTerm (some (← mkSqlIdentTermPure ci.name))
  let havingOptT ← match c.mods.having? with
    | none => pure (mkCIdent `Option.none : Term)
    | some hRaw => do
        let u := unwrapParens1 hRaw
        if u.getKind != ``qedLam1 then
          mkDbErr hRaw s!"`.having(...)` expects a group lambda, e.g. `.having(g => g.{c.opName} >= 2)`"
        let b := u.getArg 0; let gName := if b.isIdent then b.getId.eraseMacroScopes.toString else "_grp"
        let aggExprT : Term := c.q (mkAppC `Qed.Server.Db.SqlExpr.groupAgg #[gOp, aggColIdOptT])
        let hCtx : HavingLowerCtx := { varName := gName, aggField := c.opName, aggExprT, aggCol? := aggCol?.map Prod.snd, groupCols := groupNames, tbl := c.tbl }
        let hSql ← lowerRowSqlExprGo c.qctx c.lowerValWithLocals c.dbInfo #[] (u.getArg 2) none (some hCtx)
        pure <| c.q (mkOptTerm (some hSql))
  let allReadCols := groupNames ++ (aggCol?.map (fun (_, ci) => #[ci.name]) |>.getD #[])
  let candColPols := c.tbl.colReadPolicies.filter fun cp => cp.byCols.isEmpty && allReadCols.all (cp.cols.contains ·)
  let needCross := c.tbl.hasCrossReadPolicy || candColPols.any (·.hasCross)
  let (predT, sqlW, _, isCross) ← c.parseWhere (needCross := needCross)
  let pf ← mkColOrReadPolProof c isCross predT candColPols
  return (c.q do
    let gColIdTs ← Lang.mapPQ groupCols fun (_, ci) => mkSqlIdentTermPure ci.name
    let qT ← mkAppC `Qed.Server.Db.SqlQuery.groupAggregate #[gOp, c.tblSqlId, ← mkListTerm gColIdTs, aggColIdOptT, sqlW, ordT, limT, offT, havingOptT]
    let gDecs ← Lang.mapIdxPQ groupCols fun (cs, ci) idx => do
      return (mkIdent (Name.mkSimple s!"_gc{idx}"), ci.name, ← mkAppC `Qed.Server.Db.fromSqlOfField #[← mkFieldProjLam c.rowTyId (mkIdentFrom cs (Name.mkSimple ci.name))])
    let aggDecFn : Term ← match c.opName, aggCol? with
      | "count", _ => `(Qed.Server.Db.FromSql.fromSql (α := Nat))
      | "sum", some (_, ci) => pure (mkCIdent (if ci.isNat then `Qed.Server.Db.fromSqlGroupSumNat else `Qed.Server.Db.fromSqlGroupSumInt))
      | _, some (cs, ci) => mkAppC `Qed.Server.Db.fromSqlOfField #[← mkFieldProjLam c.rowTyId (mkIdentFrom cs (Name.mkSimple ci.name))]
      | _, none => `(Qed.Server.Db.FromSql.fromSql (α := Nat))
    let allDecs := gDecs.push (mkIdent `_gAgg, c.opName, aggDecFn)
    let pvalsId := mkIdent `_pvals
    let body ← mkDecodeRowBody pvalsId allDecs (← buildTupleVal (allDecs.map fun (id, _, _) => (⟨id.raw⟩ : Term)))
    let decFnT ← `(fun ($pvalsId:ident : Qed.Server.Db.DbRow) => $body)
    mkAppC `Qed.Server.Db.dbGroupAgg #[c.cfgId, qT, decFnT, pf, c.txOptT, ← c.authTerm], false)

private def mkSumDecFn (ci : DbColumnInfo) : Term :=
  if ci.isNat then mkCIdent `Qed.Server.Db.fromSqlGroupSumNat
  else if ci.isInt then mkCIdent `Qed.Server.Db.fromSqlGroupSumInt
  else mkCIdent `Qed.Server.Db.fromSqlGroupSumFloat

@[noinline] private def mkParsedAggSpec (c : DbCallCtx) (ref : Syntax) (pfx meth : String) (ps : Array Syntax) :
    CommandElabM ParsedAggSpec := do
  let colNames := c.tbl.columns.map (·.name)
  let mkSpec (kindNm : Name) (col? : Option DbColumnInfo) (sepT : Term) (flt? : Option Term) : Term := c.q do
    let colOptT ← match col? with | none => pure (mkCIdent `Option.none : Term) | some ci => mkOptTerm (some (← mkSqlIdentTermPure ci.name))
    mkAppC `Qed.Server.Db.SqlAggSpec.mk #[mkCIdent kindNm, colOptT, sepT, ← mkOptTerm flt?]
  let defSep : Term := c.q (mkAppC `Qed.Server.Db.SqlVal.text #[Syntax.mkStrLit ","])
  let parseFlt (fltStx : Syntax) : CommandElabM (Term × Array String) := do
    let some (#[rName], body) := parseLamParams? fltStx
      | mkDbErr fltStx s!"`{pfx}.{meth}(...)` filter expects a row lambda `r => ...`"
    let fltSql ← lowerRowSqlExprGo c.qctx c.lowerValWithLocals c.dbInfo #[(rName, c.tbl, c.tbl.tableName)] body
    return (fltSql, stxCollectRowCols rName colNames body)
  let fieldProj (colStx : Syntax) (ci : DbColumnInfo) : PureQuotM Term :=
    mkFieldProjLam c.rowTyId (mkIdentFrom colStx (Name.mkSimple ci.name))
  match meth with
  | "count" =>
      if !ps.isEmpty then mkDbErr ref s!"`{pfx}.count()` takes no arguments"
      return { specTerm := mkSpec `Qed.Server.Db.SqlAggKind.count none defSep none,
               decFnT := c.q `(Qed.Server.Db.FromSql.fromSql (α := Nat)), refCols := #[], label := "count" }
  | "countWhere" =>
      if ps.size != 1 then mkDbErr ref s!"`{pfx}.countWhere(r => ...)` expects 1 filter lambda"
      let (fltSql, fltCols) ← parseFlt ps[0]!
      return { specTerm := mkSpec `Qed.Server.Db.SqlAggKind.count none defSep (some fltSql),
               decFnT := c.q `(Qed.Server.Db.FromSql.fromSql (α := Nat)), refCols := fltCols, label := "countWhere" }
  | "sum" =>
      if ps.size != 1 then mkDbErr ref s!"`{pfx}.sum(\"col\")` expects 1 column argument"
      let ci ← parseAggColArg c.tbl ps[0]!
      unless ci.isNat || ci.isInt || ci.isFloat do mkDbErr ps[0]! s!"`.sum(...)` requires a numeric column, but `{c.tbl.tableName}.{ci.name}` is not"
      return { specTerm := mkSpec `Qed.Server.Db.SqlAggKind.sum (some ci) defSep none,
               decFnT := mkSumDecFn ci, refCols := #[ci.name], label := "sum" }
  | "sumWhere" =>
      if ps.size != 2 then mkDbErr ref s!"`{pfx}.sumWhere(\"col\", r => ...)` expects a column and filter lambda"
      let ci ← parseAggColArg c.tbl ps[0]!
      unless ci.isNat || ci.isInt || ci.isFloat do mkDbErr ps[0]! s!"`.sumWhere(...)` requires a numeric column, but `{c.tbl.tableName}.{ci.name}` is not"
      let (fltSql, fltCols) ← parseFlt ps[1]!
      return { specTerm := mkSpec `Qed.Server.Db.SqlAggKind.sum (some ci) defSep (some fltSql),
               decFnT := mkSumDecFn ci, refCols := fltCols.push ci.name, label := "sumWhere" }
  | "avg" =>
      if ps.size != 1 then mkDbErr ref s!"`{pfx}.avg(\"col\")` expects 1 column argument"
      let ci ← parseAggColArg c.tbl ps[0]!
      unless ci.isNat || ci.isInt || ci.isFloat do mkDbErr ps[0]! s!"`.avg(...)` requires a numeric column, but `{c.tbl.tableName}.{ci.name}` is not"
      return { specTerm := mkSpec `Qed.Server.Db.SqlAggKind.avg (some ci) defSep none,
               decFnT := mkCIdent `Qed.Server.Db.fromSqlOptFloat, refCols := #[ci.name], label := "avg" }
  | "min" | "max" =>
      if ps.size != 1 then mkDbErr ref s!"`{pfx}.{meth}(\"col\")` expects 1 column argument"
      let ci ← parseAggColArg c.tbl ps[0]!
      let kindNm := if meth == "min" then `Qed.Server.Db.SqlAggKind.min else `Qed.Server.Db.SqlAggKind.max
      let decFnT := c.q do mkAppC (if ci.isNullable then `Qed.Server.Db.fromSqlOfField else `Qed.Server.Db.fromSqlOptOfField) #[← fieldProj ps[0]! ci]
      return { specTerm := mkSpec kindNm (some ci) defSep none, decFnT, refCols := #[ci.name], label := meth }
  | "arrayAgg" =>
      if ps.size != 1 then mkDbErr ref s!"`{pfx}.arrayAgg(\"col\")` expects 1 column argument"
      let ci ← parseAggColArg c.tbl ps[0]!
      let decFnT := c.q do mkAppC `Qed.Server.Db.fromSqlArrOfField #[← fieldProj ps[0]! ci]
      return { specTerm := mkSpec `Qed.Server.Db.SqlAggKind.arrayAgg (some ci) defSep none, decFnT, refCols := #[ci.name], label := "arrayAgg" }
  | "stringAgg" =>
      if ps.size != 2 then mkDbErr ref s!"`{pfx}.stringAgg(\"col\", sep)` expects a column and separator string"
      let ci ← parseAggColArg c.tbl ps[0]!
      let sepValT ← c.lowerVal ps[1]!
      let sepSqlT := c.q (mkAppC `Qed.Server.Db.ToSql.toSql #[sepValT])
      return { specTerm := mkSpec `Qed.Server.Db.SqlAggKind.stringAgg (some ci) sepSqlT none,
               decFnT := mkCIdent `Qed.Server.Db.fromSqlOptStr, refCols := #[ci.name], label := "stringAgg" }
  | _ => mkDbErr ref s!"unknown aggregate `{pfx}.{meth}` (expected `count`, `countWhere`, `sum`, `sumWhere`, `avg`, `min`, `max`, `arrayAgg`, or `stringAgg`)"

@[noinline] private def parseAggSpecCall (c : DbCallCtx) (gVar : String) (stx : Syntax) : CommandElabM ParsedAggSpec := do
  let u := unwrapParens1 stx
  let some (recv, meth, args) := matchMethodCall? u
    | mkDbErr stx s!"`.aggregate({gVar} => ...)` entries must be aggregate calls like `{gVar}.count()`, `{gVar}.sum(\"col\")`, `{gVar}.avg(\"col\")`, `{gVar}.countWhere(r => ...)`"
  unless extractDottedChain? (unwrapParens1 recv) == some [gVar] do
    mkDbErr stx s!"expected aggregate method call on `{gVar}`"
  let (ps, ns) ← splitCallArgs s!"{gVar}.{meth}(...)" args (errRef := stx)
  unless ns.isEmpty do mkDbErr stx s!"`{gVar}.{meth}(...)` accepts only positional arguments"
  mkParsedAggSpec c stx gVar meth ps

@[noinline] private def parseMultiAggOrderBy (c : DbCallCtx) (groupNames : Array String) (ordStx? : Option Syntax) :
    CommandElabM (Term × Array String) := do
  let some oStx := ordStx? | return ((mkCIdent `List.nil : Term), #[])
  let colNames := c.tbl.columns.map (·.name)
  if let some (#[gName], body) := parseLamParams? oStx then
    let items := unwrapTupleElems body
    let hCtx : HavingLowerCtx := { varName := gName, aggField := "", aggExprT := mkCIdent `Qed.Server.Db.SqlExpr.litTrue, aggCol? := none, groupCols := groupNames, tbl := c.tbl, multiMode := true }
    let (specTs, refCols) ← Lang.foldlCmd items (#[], (#[] : Array String)) fun (acc, cols) item => do
      let ui := unwrapParens1 item
      let (isDesc, exprStx) := if ui.getKind == ``qedNeg then (true, ui.getArg 1) else (false, ui)
      let exprT ← lowerRowSqlExprGo c.qctx c.lowerValWithLocals c.dbInfo #[] exprStx none (some hCtx)
      let touched := stxCollectGroupCols gName colNames exprStx
      let dirC := mkCIdent (if isDesc then `Qed.Server.Db.SqlOrderDir.desc else `Qed.Server.Db.SqlOrderDir.asc)
      let specT := c.q (mkAppC `Qed.Server.Db.SqlOrderSpec.mk #[exprT, dirC, mkCIdent `Qed.Server.Db.SqlNullsOrder.default])
      return (acc.push specT, touched.foldl pushUnique cols)
    return (c.q (mkListTerm specTs), refCols)
  let items ← parseOrderByRawItems oStx "`.orderBy(...)` after `.groupBy(...)`"
  let (specTs, refCols) ← Lang.foldlCmd items (#[], (#[] : Array String)) fun (acc, cols) (cs, colName, isDesc, nullsNm) => do
    unless groupNames.contains colName do
      mkDbErr cs s!"`.orderBy(\"{if isDesc then "-" else ""}{colName}\")` must reference a grouped column ({String.intercalate ", " (groupNames.toList.map fun s => s!"`{s}`")}) or use a lambda `.orderBy(g => ...)`"
    let specT := c.q do
      let colE ← mkAppC `Qed.Server.Db.SqlExpr.col #[← mkSqlIdentTermPure colName]
      mkAppC `Qed.Server.Db.SqlOrderSpec.mk #[colE, mkCIdent (if isDesc then `Qed.Server.Db.SqlOrderDir.desc else `Qed.Server.Db.SqlOrderDir.asc), mkCIdent nullsNm]
    return (acc.push specT, pushUnique cols colName)
  return (c.q (mkListTerm specTs), refCols)

@[noinline] private def lowerMultiAggParts (c : DbCallCtx) (groupStx? : Option Syntax) (parsedAggs : Array ParsedAggSpec) :
    CommandElabM (Array (Syntax × DbColumnInfo) × Term × Term × Term × Term × Term × Term × Term × Term × Term) := do
  let groupCols ← match groupStx? with
    | none => pure #[]
    | some gStx =>
        parseColNameList c.tbl gStx "`.groupBy(...)`" true (forbidDup := true) (forbidEnc := true)
          (fmtErr := fun col t => s!"unknown column `{col}` on table `{t}`")
  let groupNames := groupCols.map (·.2.name)
  let colNames := c.tbl.columns.map (·.name)
  let (havingOptT, havingCols) : Term × Array String ← match c.mods.having? with
    | none => pure ((mkCIdent `Option.none : Term), #[])
    | some hRaw => do
        let some (#[gName], body) := parseLamParams? hRaw
          | mkDbErr hRaw "`.having(...)` expects a group lambda, e.g. `.having(g => g.count() >= 2)`"
        let hCtx : HavingLowerCtx := { varName := gName, aggField := "", aggExprT := mkCIdent `Qed.Server.Db.SqlExpr.litTrue, aggCol? := none, groupCols := groupNames, tbl := c.tbl, multiMode := true }
        let hSql ← lowerRowSqlExprGo c.qctx c.lowerValWithLocals c.dbInfo #[] body none (some hCtx)
        pure (c.q (mkOptTerm (some hSql)), stxCollectGroupCols gName colNames body)
  let (ordT, ordCols) ← parseMultiAggOrderBy c groupNames c.mods.orderBy?
  let limT ← lowerOptNat c.qctx c.lowerVal c.mods.limit?
  let offT ← lowerOptNat c.qctx c.lowerVal c.mods.offset?
  let allReadCols := (parsedAggs.foldl (init := (ordCols ++ havingCols).foldl pushUnique groupNames) fun acc a => a.refCols.foldl pushUnique acc)
  let candColPols := c.tbl.colReadPolicies.filter fun cp => cp.byCols.isEmpty && allReadCols.all (cp.cols.contains ·)
  let needCross := c.tbl.hasCrossReadPolicy || candColPols.any (·.hasCross)
  let (predT, sqlW, _, isCross) ← c.parseWhere (needCross := needCross)
  let pf ← mkColOrReadPolProof c isCross predT candColPols
  let (gColsT, aggsT, decFnT) := c.q do
    let gColIdTs ← Lang.mapPQ groupCols fun (_, ci) => mkSqlIdentTermPure ci.name
    let aggTs ← mkListTerm (parsedAggs.map (·.specTerm))
    let decFnT ← mkProjColsDecFn c groupCols (parsedAggs.map fun a => (a.label, a.decFnT))
    return (← mkListTerm gColIdTs, aggTs, decFnT)
  return (groupCols, gColsT, aggsT, sqlW, havingOptT, ordT, limT, offT, pf, decFnT)

@[noinline] private def parseAggTerminalSpecs (c : DbCallCtx) (ref : Syntax) (opName : String)
    (ps : Array Syntax) (ns : Array (String × Syntax)) (hasGrp : Bool) : CommandElabM (Array ParsedAggSpec) :=
  match opName with
  | "aggregate" => do
      unless hasGrp do mkDbErr ref "`.aggregate(g => ...)` requires `.groupBy(...)`"
      if !ns.isEmpty || ps.size != 1 then
        mkDbErr ref "`.aggregate(...)` expects a single lambda `g => (g.count(), g.sum(\"price\"), ...)`"
      let some (#[gName], body) := parseLamParams? ps[0]!
        | mkDbErr ps[0]! "`.aggregate(...)` expects a group lambda `g => (g.count(), ...)`"
      let elems := unwrapTupleElems body
      if elems.isEmpty then mkDbErr ps[0]! "`.aggregate(...)` must specify at least one aggregate"
      Lang.mapCmd elems (parseAggSpecCall c gName)
  | _ => do
      unless ns.isEmpty do mkDbErr ref s!"`.{opName}(...)` accepts only positional arguments"
      pure #[← mkParsedAggSpec c ref "" opName ps]

@[noinline] private def lowerDbMultiAgg (c : DbCallCtx) : CommandElabM (Term × Bool) := do
  let hasGrp := c.mods.groupBy?.isSome
  rejectExtraMods c hasGrp hasGrp false false hasGrp (allowHaving := hasGrp)
  let parsedAggs ← parseAggTerminalSpecs c c.stx c.opName c.posArgs c.namedArgs hasGrp
  let (_, gColsT, aggsT, sqlW, havingOptT, ordT, limT, offT, pf, decFnT) ← lowerMultiAggParts c c.mods.groupBy? parsedAggs
  return (c.q do
    let qT ← mkAppC `Qed.Server.Db.SqlQuery.multiAgg #[c.tblSqlId, gColsT, aggsT, sqlW, havingOptT, ordT, limT, offT]
    if !hasGrp && parsedAggs.size == 1 then
      let emptyVal : Term ← match c.opName with
        | "arrayAgg" => `(#[])
        | _ => pure (mkCIdent `Option.none : Term)
      mkAppC `Qed.Server.Db.dbMultiAggOne #[c.cfgId, qT, parsedAggs[0]!.decFnT, emptyVal, pf, c.txOptT, ← c.authTerm]
    else
      mkAppC `Qed.Server.Db.dbMultiAgg #[c.cfgId, qT, decFnT, pf, c.txOptT, ← c.authTerm], false)

@[noinline] private def parseWinOrderBy (c : DbCallCtx) (stx? : Option Syntax) : CommandElabM (Term × Array String) := do
  let some stx := stx? | return (mkCIdent `List.nil, #[])
  let c2 := { c with mods := { c.mods with orderBy? := some stx } }
  let (ordT, ordExprsT, cols) ← parseSelectOrderBy c2
  if ordT == mkCIdent `List.nil then return (ordExprsT, cols)
  -- Convert plain `orderBy` items into `SqlOrderSpec`s
  let items ← parseOrderByRawItems stx "`orderBy` in `.window(...)`"
  let specTs := c.q do
    mkListTerm (← Lang.mapPQ items fun (_, colName, isDesc, nullsNm) => do
      let colE ← mkAppC `Qed.Server.Db.SqlExpr.col #[← mkSqlIdentTermPure colName]
      mkAppC `Qed.Server.Db.SqlOrderSpec.mk #[colE, mkCIdent (if isDesc then `Qed.Server.Db.SqlOrderDir.desc else `Qed.Server.Db.SqlOrderDir.asc), mkCIdent nullsNm])
  return (specTs, cols)

@[noinline] private def lowerDbWindow (c : DbCallCtx) (isOne : Bool) : CommandElabM (Term × Bool) := do
  rejectTerminalArgs c
  rejectExtraMods c true (!isOne) true false false (allowWindow := true)
  let some winRaw := c.mods.window? | mkDbErr c.stx "`.qualify(...)` requires `.window(w => ...)`"
  let some (#[wVar], winBody) := parseLamParams? winRaw
    | mkDbErr winRaw "`.window(...)` expects a lambda `w => w.rowNumber(partitionBy = ..., orderBy = ...)` or tuple `w => (...)`"
  let winElems := unwrapTupleElems winBody
  if winElems.isEmpty then mkDbErr winRaw "`.window(...)` must define at least one window expression"
  let (winSpecTs, winDecs, winCols) ← Lang.foldlCmd winElems (#[], (#[] : Array (String × Term)), (#[] : Array String)) fun (sAcc, dAcc, cAcc) we => do
    let u := unwrapParens1 we
    let some (recv, meth, args) := matchMethodCall? u
      | mkDbErr we s!"`.window({wVar} => ...)` entries must be window calls like `{wVar}.rowNumber(...)`, `{wVar}.sum(\"col\", ...)`, `{wVar}.lag(\"col\", ...)`"
    unless extractDottedChain? (unwrapParens1 recv) == some [wVar] do mkDbErr we s!"expected window method call on `{wVar}`"
    let allowedKeys := if meth == "lag" || meth == "lead" then ["partitionBy", "orderBy", "offset"] else ["partitionBy", "orderBy"]
    let (ps, ns) ← splitCallArgs s!"{wVar}.{meth}(...)" args (some allowedKeys) (errRef := we)
    let partCols ← match findNamedArg? ns "partitionBy" with
      | none => pure #[]
      | some pStx => parseColNameList c.tbl pStx "`partitionBy` in `.window(...)`" true (forbidDup := true) (forbidEnc := true)
    let (wOrdT, wOrdCols) ← parseWinOrderBy c (findNamedArg? ns "orderBy")
    let offOpt? ← match findNamedArg? ns "offset" with
      | none => pure none
      | some oStx =>
          let uo := unwrapParens1 oStx
          if uo.getKind == ``qedLitNum then
            let n := (⟨uo.getArg 0⟩ : TSyntax `num).getNat
            if n == 0 then mkDbErr oStx "`offset` in `.lag`/`.lead` must be >= 1"
            pure (some n)
          else mkDbErr oStx "`offset` in `.lag`/`.lead` must be a positive integer literal"
    let needsCol := !["rowNumber", "rank", "denseRank", "count"].contains meth
    let (colInfo?, colStx?) ← if needsCol then do
        if ps.size != 1 then mkDbErr we s!"`{wVar}.{meth}(\"col\", ...)` expects 1 column argument"
        let ci ← parseAggColArg c.tbl ps[0]!
        if (meth == "sum" || meth == "avg") && !(ci.isNat || ci.isInt || ci.isFloat) then
          mkDbErr ps[0]! s!"`{wVar}.{meth}` requires a numeric column, but `{c.tbl.tableName}.{ci.name}` is not"
        pure (some ci, some ps[0]!)
      else do
        if !ps.isEmpty then mkDbErr we s!"`{wVar}.{meth}(...)` takes no positional arguments"
        pure (none, none)
    let kindNm ← match meth with
      | "rowNumber" => pure `Qed.Server.Db.SqlWinKind.rowNumber | "rank" => pure `Qed.Server.Db.SqlWinKind.rank
      | "denseRank" => pure `Qed.Server.Db.SqlWinKind.denseRank | "count" => pure `Qed.Server.Db.SqlWinKind.count
      | "sum" => pure `Qed.Server.Db.SqlWinKind.sum | "avg" => pure `Qed.Server.Db.SqlWinKind.avg
      | "min" => pure `Qed.Server.Db.SqlWinKind.min | "max" => pure `Qed.Server.Db.SqlWinKind.max
      | "lag" => pure `Qed.Server.Db.SqlWinKind.lag | "lead" => pure `Qed.Server.Db.SqlWinKind.lead
      | _ => mkDbErr we s!"unknown window function `{wVar}.{meth}` (expected `rowNumber`, `rank`, `denseRank`, `lag`, `lead`, `sum`, `count`, `avg`, `min`, or `max`)"
    let decFnT : Term := c.q do
      match meth, colInfo?, colStx? with
      | "rowNumber", _, _ | "rank", _, _ | "denseRank", _, _ | "count", _, _ => `(Qed.Server.Db.FromSql.fromSql (α := Nat))
      | "sum", some ci, _ => pure (mkSumDecFn ci)
      | "avg", _, _ => pure (mkCIdent `Qed.Server.Db.fromSqlOptFloat)
      | _, some ci, some cs =>
          let proj ← mkFieldProjLam c.rowTyId (mkIdentFrom cs (Name.mkSimple ci.name))
          mkAppC (if ci.isNullable then `Qed.Server.Db.fromSqlOfField else `Qed.Server.Db.fromSqlOptOfField) #[proj]
      | _, _, _ => `(Qed.Server.Db.FromSql.fromSql (α := Nat))
    let specT := c.q do
      let cOpt ← match colInfo? with | none => pure (mkCIdent `Option.none : Term) | some ci => mkOptTerm (some (← mkSqlIdentTermPure ci.name))
      let oOpt ← mkOptTerm (offOpt?.map fun n => Syntax.mkNumLit (toString n))
      let pIds ← mkListTerm (← Lang.mapPQ partCols fun (_, ci) => mkSqlIdentTermPure ci.name)
      mkAppC `Qed.Server.Db.SqlWinSpec.mk #[mkCIdent kindNm, cOpt, oOpt, pIds, wOrdT]
    let touched := (partCols.map (·.2.name)) ++ wOrdCols ++ (colInfo?.map (fun ci => #[ci.name]) |>.getD #[])
    return (sAcc.push specT, dAcc.push (meth, decFnT), touched.foldl pushUnique cAcc)
  let colNames := c.tbl.columns.map (·.name)
  let (qualOptT, qualCols) : Term × Array String ← match c.mods.qualify? with
    | none => pure ((mkCIdent `Option.none : Term), (#[] : Array String))
    | some qRaw => do
        let some (params, body) := parseLamParams? qRaw
          | mkDbErr qRaw "`.qualify(...)` expects a lambda `(r, w0, ...) => ...`"
        if params.size != 1 + winSpecTs.size then
          mkDbErr qRaw s!"`.qualify(...)` expects {1 + winSpecTs.size} parameter(s) (row + {winSpecTs.size} window value(s)), got {params.size}"
        let rName := params[0]!
        let extraVars := (Array.range winSpecTs.size).map fun i => (params[i + 1]!, s!"_w{i}")
        let qSql ← lowerRowSqlExprGo c.qctx c.lowerValWithLocals c.dbInfo #[(rName, c.tbl, c.tbl.tableName)] body none none extraVars
        pure (c.q (mkOptTerm (some qSql)), stxCollectRowCols rName colNames body)
  let (ordSpecT, ordCols) ← parseWinOrderBy c c.mods.orderBy?
  let (limT, offT) ← lowerLimOff c isOne
  if let some colsStx := c.mods.columns? then
    let projCols ← parseColNameList c.tbl colsStx "`.columns(...)`" true (forbidDup := true) (forbidEnc := false)
    let projNames := projCols.map (·.2.name)
    for qc in qualCols do
      unless projNames.contains qc do
        mkDbErr c.mods.qualify?.get! s!"`.qualify(...)` column `{qc}` must also be listed in `.columns(...)`"
    if c.mods.qualify?.isSome then
      for oc in ordCols do
        unless projNames.contains oc do
          mkDbErr c.mods.orderBy?.get! s!"`.orderBy(...)` column `{oc}` with `.qualify(...)` must also be listed in `.columns(...)`"
    let allRead := (winCols ++ qualCols ++ ordCols).foldl pushUnique projNames
    let candColPols := c.tbl.colReadPolicies.filter fun cp => cp.byCols.isEmpty && allRead.all (cp.cols.contains ·)
    let needCross := c.tbl.hasCrossReadPolicy || candColPols.any (·.hasCross)
    let (predT, sqlW, _, isCross) ← c.parseWhere (needCross := needCross)
    let pf ← mkColOrReadPolProof c isCross predT candColPols
    return (c.q do
      let cIds ← mkListTerm (← Lang.mapPQ projCols fun (_, ci) => mkSqlIdentTermPure ci.name)
      let encT ← mkListTerm (← mkColsEncPairs c.tbl.tableName (projCols.map fun (_, ci) => (ci.name, ci.encKey?)) fun _ idx => Syntax.mkNumLit (toString idx))
      let qT ← mkAppC `Qed.Server.Db.SqlQuery.windowSelect #[c.tblSqlId, cIds, ← mkListTerm winSpecTs, sqlW, qualOptT, ordSpecT, limT, offT]
      let decFnT ← mkProjColsDecFn c projCols winDecs
      mkAppC (if isOne then `Qed.Server.Db.dbWindowFindOne else `Qed.Server.Db.dbWindowSelect) #[c.cfgId, qT, decFnT, pf, c.txOptT, encT, ← c.authTerm], false)
  let (predT, sqlW, _, isCross) ← c.parseWhere (needCross := c.tbl.hasCrossReadPolicy)
  let pf ← mkPolProof c isCross c.tbl.hasCrossReadPolicy predT c.readPolId c.readPolKind c.readPolHint
  return (c.q do
    let qT ← mkAppC `Qed.Server.Db.SqlQuery.windowSelect #[c.tblSqlId, c.allColsT, ← mkListTerm winSpecTs, sqlW, qualOptT, ordSpecT, limT, offT]
    let nCols := c.tbl.columns.size
    let vId := mkIdent `_wvals; let rId := mkIdent `_wrow
    let decRow := c.tid c.tbl `decodeRow; let invB := c.tid c.tbl `rowInvBool
    let runPredT ← if isCross then `(fun (_ : $(c.rowTyId)) => true) else pure predT
    let wIds := (Array.range winDecs.size).map fun i => mkIdent (Name.mkSimple s!"_wv{i}")
    let wStmts ← Lang.mapIdxPQ winDecs fun (lbl, decFn) idx =>
      `(match ($vId:ident)[$(Syntax.mkNumLit (toString (nCols + idx)))]? with
        | some _sv => $decFn _sv
        | none => Except.error ("missing window column `" ++ $(Syntax.mkStrLit lbl) ++ "` in database row"))
    let tupVal ← buildTupleVal (#[(⟨rId.raw⟩ : Term)] ++ wIds.map fun id => (⟨id.raw⟩ : Term))
    let wBody ← `(do
      $[let $wIds:ident ← $wStmts:term]*
      return $tupVal)
    let body ← `(do
      let $rId:ident ← ($decRow:term (($vId:ident).extract 0 $(Syntax.mkNumLit (toString nCols))))
      if !($invB:term $rId:ident && $runPredT:term $rId:ident) then
        Except.error "database row violated verified table invariant or query predicate"
      else ($wBody:term))
    let decFnT ← `(fun ($vId:ident : Qed.Server.Db.DbRow) => $body)
    let encT ← mkListTerm (← mkTblEncReadPure c.tbl)
    mkAppC (if isOne then `Qed.Server.Db.dbWindowFindOne else `Qed.Server.Db.dbWindowSelect) #[c.cfgId, qT, decFnT, pf, c.txOptT, encT, ← c.authTerm], false)

@[noinline] private def lowerDbSetOp (c : DbCallCtx) (isOne : Bool) : CommandElabM (Term × Bool) := do
  rejectTerminalArgs c
  rejectExtraMods c true (!isOne) true false false (allowDistinct := true) (allowSetOp := true)
  let parseArm (armC : DbCallCtx) (ref : Syntax) (hasFirstCols : Bool) (firstArity : Nat) :
      CommandElabM (Term × Term × Array (Syntax × DbColumnInfo) × Bool) := do
    let isDist := armC.mods.distinct?.isSome
    if let some colsStx := armC.mods.columns? then
      unless hasFirstCols do
        mkDbErr ref "all arms of `.union`/`.intersect`/`.except` must consistently use `.columns(...)` or select full rows of the same table"
      let projCols ← parseColNameList armC.tbl colsStx "`.columns(...)`" true (forbidDup := true) (forbidEnc := true)
      if firstArity > 0 && projCols.size != firstArity then
        mkDbErr colsStx s!"set operation arm selects {projCols.size} column(s), expected {firstArity}"
      let projNames := projCols.map (·.2.name)
      let candColPols := armC.tbl.colReadPolicies.filter fun cp => cp.byCols.isEmpty && projNames.all (cp.cols.contains ·)
      let needCross := armC.tbl.hasCrossReadPolicy || candColPols.any (·.hasCross)
      let (predT, sqlW, _, isCross) ← armC.parseWhere (needCross := needCross)
      let pf ← mkColOrReadPolProof armC isCross predT candColPols
      let armT := armC.q do
        let cIds ← mkListTerm (← Lang.mapPQ projCols fun (_, ci) => mkSqlIdentTermPure ci.name)
        mkAppC `Qed.Server.Db.SqlSelectArm.mk #[armC.tblSqlId, cIds, sqlW, quote isDist]
      return (armT, pf, projCols, true)
    else
      if hasFirstCols then
        mkDbErr ref "all arms of `.union`/`.intersect`/`.except` must use `.columns(...)` when the first arm uses `.columns(...)`"
      if armC.tbl.tableName != c.tbl.tableName then
        mkDbErr ref s!"full-row set operation requires the same table (`{c.tbl.tableName}`), or project compatible columns with `.columns(...)` on every arm"
      if armC.tbl.columns.any (·.encKey?.isSome) then
        mkDbErr ref s!"cannot run set operation on full rows of `{armC.tbl.tableName}` with `encrypted(...)` columns; project non-encrypted columns with `.columns(...)`"
      let (predT, sqlW, _, isCross) ← armC.parseWhere (needCross := armC.tbl.hasCrossReadPolicy)
      let pf ← mkPolProof armC isCross armC.tbl.hasCrossReadPolicy predT armC.readPolId armC.readPolKind armC.readPolHint
      let armT := armC.q (mkAppC `Qed.Server.Db.SqlSelectArm.mk #[armC.tblSqlId, armC.allColsT, sqlW, quote isDist])
      return (armT, pf, #[], false)
  let firstHasCols := c.mods.columns?.isSome
  let (firstArmT, firstPf, firstProjCols, _) ← parseArm c c.stx firstHasCols 0
  let firstArity := if firstHasCols then firstProjCols.size else c.tbl.columns.size
  let restParsed ← Lang.mapCmd c.mods.setOps fun sm => do
    let u := unwrapParens1 sm.targetStx
    unless u.getKind == ``qedCall do
      mkDbErr sm.targetStx "set operation argument must be a database query (e.g. `db.users.where(r => ...).columns(...)`)"
    let some (al, tblPath, steps) := extractDbQueryChain? (u.getArg 0) (u.getArg 2).getSepArgs
      | mkDbErr sm.targetStx "set operation argument must be a database query on the same database"
    unless al == c.dbAlias do mkDbErr sm.targetStx s!"set operation arm must query the same database alias `{c.dbAlias}`"
    let [armTblName] := tblPath | mkDbErr sm.targetStx "set operation arm must target a table (`db.<table>...`)"
    let armTbl ← findDbTable sm.targetStx c.dbInfo armTblName
    let armSteps := match steps.back? with
      | some (_, "select", #[]) => steps.pop
      | _ => steps
    let armMods ← parseChainModifiers "select" armSteps
    let armC := c.forTable armTbl "select" armMods
    rejectExtraMods armC false false true false false (allowDistinct := true)
    let (armT, pf, _, _) ← parseArm armC sm.ref firstHasCols firstArity
    return (sm.opName, armT, pf)
  let allowedOrdCols := if firstHasCols then firstProjCols.map (·.2.name) else c.tbl.columns.map (·.name)
  let ordSpecT ← match c.mods.orderBy? with
    | none => pure (mkCIdent `List.nil : Term)
    | some oStx => do
        let items ← parseOrderByRawItems oStx "`.orderBy(...)` on set operation"
        let specTs ← Lang.mapCmd items fun (cs, colName, isDesc, nullsNm) => do
          unless allowedOrdCols.contains colName do
            mkDbErr cs s!"`.orderBy(\"{colName}\")` on set operation must reference one of the selected columns ({String.intercalate ", " allowedOrdCols.toList})"
          return c.q do
            let colE ← mkAppC `Qed.Server.Db.SqlExpr.col #[← mkSqlIdentTermPure colName]
            mkAppC `Qed.Server.Db.SqlOrderSpec.mk #[colE, mkCIdent (if isDesc then `Qed.Server.Db.SqlOrderDir.desc else `Qed.Server.Db.SqlOrderDir.asc), mkCIdent nullsNm]
        pure <| c.q (mkListTerm specTs)
  let (limT, offT) ← lowerLimOff c isOne
  return (c.q do
    let restTs ← mkListTerm (← Lang.mapPQ restParsed fun (opNm, armT, _) => mkPairTerm (mkCIdent opNm) armT)
    let qT ← mkAppC `Qed.Server.Db.SqlQuery.setOp #[firstArmT, restTs, ordSpecT, limT, offT]
    let allPfs := #[firstPf] ++ restParsed.map (·.2.2)
    let pfChain ← Lang.foldrPQ allPfs.pop allPfs.back! fun pf acc => mkAppC ``And.intro #[pf, acc]
    let decFnT ← if firstHasCols then mkProjColsDecFn c firstProjCols
      else mkCheckedRowDecFn c c.tbl "database row violated verified table invariant"
    mkAppC (if isOne then `Qed.Server.Db.dbSetOpFindOne else `Qed.Server.Db.dbSetOpSelect)
      #[c.cfgId, qT, decFnT, pfChain, c.txOptT, mkCIdent `List.nil, ← c.authTerm], false)

@[noinline] private def lowerDbRecurse (c : DbCallCtx) (isOne : Bool) : CommandElabM (Term × Bool) := do
  rejectTerminalArgs c
  rejectExtraMods c true (!isOne) true false false (allowRecurse := true)
  let some rm := c.mods.recurse? | mkDbErr c.stx "internal error: missing `.recurse(...)` modifier"
  let some (#[curVar, nextVar], onBody) := parseLamParams? rm.onStx
    | mkDbErr rm.onStx "`.recurse(on = ...)` expects a 2-argument lambda `(cur, next) => ...`"
  let colNames := c.tbl.columns.map (·.name)
  let joinOnSql ← lowerRowSqlExprGo c.qctx c.lowerValWithLocals c.dbInfo #[(curVar, c.tbl, "_cte"), (nextVar, c.tbl, "_next")] onBody
  let onCols := (stxCollectRowCols curVar colNames onBody ++ stxCollectRowCols nextVar colNames onBody).foldl pushUnique #[]
  let (ordSpecT, ordCols) ← parseWinOrderBy c c.mods.orderBy?
  let (limT, offT) ← lowerLimOff c isOne
  let recWheres := rm.whereStx?.elim #[] (#[·])
  if let some colsStx := c.mods.columns? then
    let projCols ← parseColNameList c.tbl colsStx "`.columns(...)`" true (forbidDup := true) (forbidEnc := true)
    let outNames := projCols.map (·.2.name)
    let cteNames := (onCols ++ ordCols).foldl pushUnique outNames
    let candColPols := c.tbl.colReadPolicies.filter fun cp => cp.byCols.isEmpty && cteNames.all (cp.cols.contains ·)
    let needCross := c.tbl.hasCrossReadPolicy || candColPols.any (·.hasCross)
    let (seedPredT, seedSqlW, _, seedCross) ← c.parseWhere c.mods.wheres (needCross := needCross)
    let (recPredT, recSqlW, _, recCross) ← c.parseWhere recWheres (needCross := needCross)
    let seedPf ← mkColOrReadPolProof c seedCross seedPredT candColPols
    let recPf ← mkColOrReadPolProof c recCross recPredT candColPols
    return (c.q do
      let cteIds ← mkListTerm (← Lang.mapPQ cteNames mkSqlIdentTermPure)
      let outIds ← mkListTerm (← Lang.mapPQ outNames mkSqlIdentTermPure)
      let qT ← mkAppC `Qed.Server.Db.SqlQuery.recurseSelect #[c.tblSqlId, cteIds, outIds, seedSqlW, joinOnSql, recSqlW, Syntax.mkNumLit (toString rm.maxDepth), ordSpecT, limT, offT]
      let pf ← mkAppC ``And.intro #[seedPf, recPf]
      let decFnT ← mkProjColsDecFn c projCols
      mkAppC (if isOne then `Qed.Server.Db.dbRecurseFindOne else `Qed.Server.Db.dbRecurseSelect)
        #[c.cfgId, qT, decFnT, pf, c.txOptT, mkCIdent `List.nil, ← c.authTerm], false)
  let (seedPredT, seedSqlW, _, seedCross) ← c.parseWhere c.mods.wheres (needCross := c.tbl.hasCrossReadPolicy)
  let (recPredT, recSqlW, _, recCross) ← c.parseWhere recWheres (needCross := c.tbl.hasCrossReadPolicy)
  let seedPf ← mkPolProof c seedCross c.tbl.hasCrossReadPolicy seedPredT c.readPolId c.readPolKind c.readPolHint
  let recPf ← mkPolProof c recCross c.tbl.hasCrossReadPolicy recPredT c.readPolId s!"recursive read policy `{c.qualName}.read`"
    (c.readPolHint c.tbl "`.recurse(where = next => ...)`")
  return (c.q do
    let qT ← mkAppC `Qed.Server.Db.SqlQuery.recurseSelect #[c.tblSqlId, c.allColsT, c.allColsT, seedSqlW, joinOnSql, recSqlW, Syntax.mkNumLit (toString rm.maxDepth), ordSpecT, limT, offT]
    let pf ← mkAppC ``And.intro #[seedPf, recPf]
    let decFnT ← mkCheckedRowDecFn c c.tbl "database row violated verified table invariant"
    let encT ← mkListTerm (← mkTblEncReadPure c.tbl)
    mkAppC (if isOne then `Qed.Server.Db.dbRecurseFindOne else `Qed.Server.Db.dbRecurseSelect)
      #[c.cfgId, qT, decFnT, pf, c.txOptT, encT, ← c.authTerm], false)

private structure ResolvedJoinStep where
  kind      : Name := `Qed.Server.Db.SqlJoinKind.inner
  aliasName : String
  leftIdx   : Nat
  rightTbl  : DbTableInfo
  outCols   : Array String
  fkCols?   : Option (DbColumnInfo × DbColumnInfo) := none
  onExpr?   : Option Term := none
  rPredT    : Term
  rSqlW     : Term
  cteDef?   : Option Term := none
  cteDecFn? : Option Term := none
  ctePf?    : Option Term := none
deriving Inhabited

private def tupleElemProj (pVar : Ident) (i total : Nat) : PureQuotM Term := do
  let rec go : Nat → Term → PureQuotM Term
    | 0, t => if i + 1 < total then `(($t).1) else pure t
    | n + 1, t => do go n (← `(($t).2))
  go i pVar

@[noinline] private def parseCteJoinTarget (c : DbCallCtx) (jm : DbJoinMod) (aliasName : String)
    (al : String) (tblPath : List String) (steps : Array (Syntax × String × Array Syntax)) :
    CommandElabM (DbTableInfo × Array String × Term × Term × Term) := do
  unless al == c.dbAlias do mkDbErr jm.targetStx s!"CTE subquery in `.join`/`.leftJoin` must query the same database alias `{c.dbAlias}`"
  let [cteTblName] := tblPath | mkDbErr jm.targetStx "CTE subquery must target a table (`db.<table>...`)"
  let cteTbl ← findDbTable jm.targetStx c.dbInfo cteTblName
  let some (lastRef, lastOp, lastArgs) := steps.back? | mkDbErr jm.targetStx "invalid CTE subquery"
  let isAggTerm := ["aggregate", "count", "sum", "avg", "min", "max", "arrayAgg", "stringAgg"].contains lastOp
  if isAggTerm then
    let cteMods ← parseChainModifiers lastOp steps.pop
    let (ps, ns) ← splitCallArgs s!"CTE .{lastOp}" lastArgs (errRef := lastRef)
    let cteC := { c.forTable cteTbl lastOp cteMods with posArgs := ps, namedArgs := ns }
    rejectExtraMods cteC true true false false true (allowHaving := true)
    unless cteMods.groupBy?.isSome do
      mkDbErr lastRef s!"grouped CTE subquery ending in `.{lastOp}(...)` requires `.groupBy(...)`"
    let parsedAggs ← parseAggTerminalSpecs cteC lastRef lastOp ps ns true
    let (groupCols, gColsT, aggsT, sqlW, havingOptT, ordT, limT, offT, pf, decFnT) ← lowerMultiAggParts cteC cteMods.groupBy? parsedAggs
    let gColInfos := groupCols.map Prod.snd
    let aggNames := (Array.range parsedAggs.size).map fun i => s!"_a{i}"
    let outColNames := (gColInfos.map (·.name)) ++ aggNames
    let pseudoTbl : DbTableInfo := { cteTbl with tableName := aliasName, columns := gColInfos }
    let cteDefT := c.q do
      mkAppC `Qed.Server.Db.SqlCteDef.mk #[← mkSqlIdentTermPure aliasName, cteC.tblSqlId, gColsT, aggsT, sqlW, havingOptT, ordT, limT, offT, quote false]
    return (pseudoTbl, outColNames, cteDefT, decFnT, pf)
  else
    let subSteps := if lastOp == "select" && lastArgs.isEmpty then steps.pop else steps
    let cteMods ← parseChainModifiers "select" subSteps
    let cteC := c.forTable cteTbl "select" cteMods
    rejectExtraMods cteC true true true false false (allowDistinct := true)
    let isDist := cteMods.distinct?.isSome
    let (ordSpecT, ordCols) ← parseWinOrderBy cteC cteMods.orderBy?
    let limT ← lowerOptNat c.qctx c.lowerVal cteMods.limit?
    let offT ← lowerOptNat c.qctx c.lowerVal cteMods.offset?
    let (selColInfos, selColsT, decFnT, allRead) ← match cteMods.columns? with
      | some colsStx => do
          let projCols ← parseColNameList cteTbl colsStx "`.columns(...)`" true (forbidDup := true) (forbidEnc := true)
          let pInfos := projCols.map Prod.snd
          let (cIds, decT) := cteC.q do
            return (← mkListTerm (← Lang.mapPQ projCols fun (_, ci) => mkSqlIdentTermPure ci.name), ← mkProjColsDecFn cteC projCols)
          pure (pInfos, cIds, decT, ordCols.foldl pushUnique (pInfos.map (·.name)))
      | none => do
          if cteTbl.columns.any (·.encKey?.isSome) then
            mkDbErr jm.targetStx s!"CTE subquery on `{cteTbl.tableName}` with `encrypted(...)` columns must project non-encrypted columns with `.columns(...)`"
          let decT := cteC.q (mkCheckedRowDecFn cteC cteTbl "CTE row violated verified table invariant")
          pure (cteTbl.columns, cteC.allColsT, decT, cteTbl.columns.map (·.name))
    let candColPols := cteTbl.colReadPolicies.filter fun cp => cp.byCols.isEmpty && allRead.all (cp.cols.contains ·)
    let needCross := cteTbl.hasCrossReadPolicy || candColPols.any (·.hasCross)
    let (predT, sqlW, _, isCross) ← cteC.parseWhere (needCross := needCross)
    let pf ← if cteMods.columns?.isSome then mkColOrReadPolProof cteC isCross predT candColPols
      else mkPolProof cteC isCross cteTbl.hasCrossReadPolicy predT cteC.readPolId cteC.readPolKind cteC.readPolHint
    let pseudoTbl : DbTableInfo := { cteTbl with tableName := aliasName, columns := selColInfos }
    let cteDefT := c.q do
      mkAppC `Qed.Server.Db.SqlCteDef.mk #[← mkSqlIdentTermPure aliasName, cteC.tblSqlId, selColsT, mkCIdent `List.nil, sqlW, mkCIdent `Option.none, ordSpecT, limT, offT, quote isDist]
    return (pseudoTbl, selColInfos.map (·.name), cteDefT, decFnT, pf)

@[noinline] private def lowerDbJoin (c : DbCallCtx) (isOne : Bool) : CommandElabM (Term × Bool) := do
  rejectTerminalArgs c
  rejectExtraMods c true (!isOne) false true false (allowBaseAlias := true)
  if c.tbl.hasCrossReadPolicy || c.mods.wheres.any (stxAny (·.getKind == ``qedAnyIn)) then
    mkDbErr c.stx "cross-table `any ... in ...:` predicates/policies are not supported inside `.join(...)`/`.leftJoin(...)`/`.fullJoin(...)`; query the table directly with `any ... in ...:` in `.where(...)`"
  let baseAlias ← match c.mods.baseAlias? with
    | none => pure c.tbl.tableName
    | some aStx => do
        let some s := parseStrLitArg? aStx | mkDbErr aStx "`.as(...)` expects a string alias (e.g. `.as(\"emp\")`)"
        unless isSafeSqlIdent s do mkDbErr aStx s!"invalid SQL alias `{s}` in `.as(...)`"
        pure s
  let (lPredT, lSqlW, _, _) ← c.parseWhere c.mods.wheres
  let (accEntries, resolvedSteps) ← Lang.foldlCmd c.mods.joins (#[(baseAlias, c.tbl)], (#[] : Array ResolvedJoinStep)) fun (accEntries, steps) jm => do
    let lbl := if jm.kind == `Qed.Server.Db.SqlJoinKind.left then ".leftJoin(...)"
      else if jm.kind == `Qed.Server.Db.SqlJoinKind.full then ".fullJoin(...)" else ".join(...)"
    let rStx := jm.targetStx; let uRt := unwrapParens1 rStx
    let explicitAlias? ← match jm.asAlias? with
      | none => pure none
      | some aStx => do
          let some s := parseStrLitArg? aStx | mkDbErr aStx s!"`as = ...` in `{lbl}` expects a string alias"
          unless isSafeSqlIdent s do mkDbErr aStx s!"invalid SQL alias `{s}` in `{lbl}`"
          if accEntries.any (·.1 == s) then mkDbErr aStx s!"duplicate join alias `{s}` in `{lbl}`"
          pure (some s)
    let fromIdx? ← match jm.fromTbl? with
      | none => pure none
      | some fStx =>
          let uf := unwrapParens1 fStx
          let fn ← if let some s := parseStrLitArg? fStx then pure s
            else if uf.getKind == ``qedIdent then pure (uf.getArg 0).getId.eraseMacroScopes.toString
            else mkDbErr fStx "`from` must be a preceding table name or alias (e.g. `from = \"orders\"`)"
          let idxs := (Array.range accEntries.size).filter fun i => accEntries[i]!.1 == fn || accEntries[i]!.2.tableName == fn
          if idxs.isEmpty then
            let avail := String.intercalate ", " (accEntries.toList.map fun (a, _) => s!"`{a}`")
            mkDbErr fStx s!"`from = \"{fn}\"` does not match any preceding joined table/alias ({avail})"
          if idxs.size > 1 then
            mkDbErr fStx s!"`from = \"{fn}\"` is ambiguous; assign distinct `as = \"...\"` aliases"
          pure (some idxs[0]!)
    let cteChain? : Option (String × List String × Array (Syntax × String × Array Syntax)) :=
      if uRt.getKind == ``qedCall then extractDbQueryChain? (uRt.getArg 0) (uRt.getArg 2).getSepArgs else none
    let stepIdx := accEntries.size
    let rSqlAl := s!"_j{stepIdx}"
    let lowerOnLam (rTbl : DbTableInfo) (onStx : Syntax) (lamParams : Array String) (onBody : Syntax) (ctxLbl : String) : CommandElabM Term := do
      let scopes ← if lamParams.size == 2 then do
          let lIdx := fromIdx?.getD 0
          pure #[(lamParams[0]!, accEntries[lIdx]!.2, s!"_j{lIdx}"), (lamParams[1]!, rTbl, rSqlAl)]
        else if lamParams.size == accEntries.size + 1 then do
          let prevScopes := (Array.range accEntries.size).map fun i => (lamParams[i]!, accEntries[i]!.2, s!"_j{i}")
          pure (prevScopes.push (lamParams[accEntries.size]!, rTbl, rSqlAl))
        else mkDbErr onStx s!"`on` lambda {ctxLbl} expects 2 (or {accEntries.size + 1}) parameters, got {lamParams.size}"
      lowerRowSqlExprGo c.qctx c.lowerValWithLocals c.dbInfo scopes onBody
    if let some (al, tblPath, subSteps) := cteChain? then
      if jm.rightPred?.isSome then
        mkDbErr jm.rightPred?.get! s!"put `.where(...)` inside the CTE subquery rather than as a second argument to `{lbl}`"
      let some aliasName := explicitAlias?
        | mkDbErr jm.ref s!"CTE subquery in `{lbl}` requires `as = \"<alias>\"`"
      let some onStx := jm.onArg?
        | mkDbErr jm.ref s!"CTE subquery in `{lbl}` requires `on = (a, b) => ...`"
      let (pseudoTbl, outCols, cteDefT, cteDecFnT, ctePfT) ← parseCteJoinTarget c jm aliasName al tblPath subSteps
      let some (lamParams, onBody) := parseLamParams? onStx
        | mkDbErr onStx s!"`on` for CTE `{aliasName}` must be a lambda `(a, b) => ...`"
      let onSql ← lowerOnLam pseudoTbl onStx lamParams onBody s!"for CTE `{aliasName}`"
      return (accEntries.push (aliasName, pseudoTbl), steps.push {
        kind := jm.kind, aliasName, leftIdx := fromIdx?.getD 0, rightTbl := pseudoTbl, outCols,
        fkCols? := none, onExpr? := some onSql, rPredT := c.q `(fun _ => true),
        rSqlW := mkCIdent `Qed.Server.Db.SqlExpr.litTrue, cteDef? := some cteDefT, cteDecFn? := some cteDecFnT, ctePf? := some ctePfT })
    -- Standard table join (FK or arbitrary `on = (a, b) => ...` or self-join with `as = "..."`)
    let rName ← if let some s := parseStrLitArg? rStx then pure s
      else if uRt.getKind == ``qedIdent then pure (uRt.getArg 0).getId.eraseMacroScopes.toString
      else mkDbErr rStx s!"`{lbl}` target must be a table name or CTE subquery (e.g. `{lbl.replace "..." "authors"}`)"
    let rightTbl ← findDbTable rStx c.dbInfo rName
    let aliasName := explicitAlias?.getD rightTbl.tableName
    let rightWheres := jm.rightPred?.elim #[] (#[·])
    if rightTbl.hasCrossReadPolicy || rightWheres.any (stxAny (·.getKind == ``qedAnyIn)) then
      mkDbErr jm.ref s!"cross-table `any ... in ...:` predicates/policies are not supported inside `{lbl}`; query the table directly with `any ... in ...:` in `.where(...)`"
    let rRowTyId := mkIdentFrom c.stx rightTbl.rowTypeConst
    let (rPredT, rSqlW, _, _) ← c.parseWhere rightWheres false rightTbl rRowTyId
    if let some onStx := jm.onArg? then
      if let some (lamParams, onBody) := parseLamParams? onStx then
        let onSql ← lowerOnLam rightTbl onStx lamParams onBody s!"in `{lbl}`"
        return (accEntries.push (aliasName, rightTbl), steps.push {
          kind := jm.kind, aliasName, leftIdx := fromIdx?.getD 0, rightTbl,
          outCols := rightTbl.columns.map (·.name), fkCols? := none, onExpr? := some onSql, rPredT, rSqlW })
    let onCol? ← match jm.onArg? with
      | none => pure none
      | some o => match parseStrLitArg? o with | some s => pure (some s) | none => mkDbErr o "`on` must be a string column name or `(a, b) => ...` lambda"
    let candIndices : Array Nat := match fromIdx? with | some i => #[i] | none => Array.range accEntries.size
    let mut cands : Array (Nat × DbColumnInfo × DbColumnInfo) := #[]
    for i in candIndices do
      let prevTbl := accEntries[i]!.2
      for col in prevTbl.columns do
        if let some (rt, rc) := col.refs? then
          if rt == rightTbl.tableName && onCol?.all (· == col.name) then
            if let some rci := rightTbl.columns.find? (·.name == rc) then
              cands := cands.push (i, col, rci)
      for col in rightTbl.columns do
        if let some (rt, rc) := col.refs? then
          if rt == prevTbl.tableName && onCol?.all (fun oc => oc == rc || oc == col.name) then
            if let some lci := prevTbl.columns.find? (·.name == rc) then
              cands := cands.push (i, lci, col)
    let (leftIdx, lColInfo, rColInfo) ←
      if h : cands.size == 1 then pure (cands[0]'(by simp at h; omega))
      else if cands.isEmpty then
        let prevNames := String.intercalate ", " (candIndices.toList.map fun i => s!"`{accEntries[i]!.1}`")
        mkDbErr jm.ref s!"cannot `{lbl}` `{rightTbl.tableName}` with {prevNames}: no `references` foreign key links these tables (pass `on = (a, b) => ...` for a custom join condition)"
      else
        let opts := String.intercalate ", " (cands.toList.map fun (i, lc, rc) => s!"`from = \"{accEntries[i]!.1}\", on = \"{lc.name}\"` ({accEntries[i]!.1}.{lc.name} = {rightTbl.tableName}.{rc.name})")
        mkDbErr jm.ref s!"ambiguous `{lbl}` target `{rightTbl.tableName}` (multiple foreign keys match: {opts}); disambiguate with `from = \"...\"` and/or `on = \"...\"`"
    return (accEntries.push (aliasName, rightTbl), steps.push {
      kind := jm.kind, aliasName, leftIdx, rightTbl, outCols := rightTbl.columns.map (·.name),
      fkCols? := some (lColInfo, rColInfo), onExpr? := none, rPredT, rSqlW })
  -- Joined orderBy supporting `"col"`, `"-col"`, `"alias.col"`, `"-alias.col nulls_last"`
  let (ordT, ordExprsT) : Term × Term ← match c.mods.orderBy? with
    | none => pure ((mkCIdent `List.nil : Term), (mkCIdent `List.nil : Term))
    | some oStx => do
        let items ← parseOrderByRawItems oStx "`.orderBy(...)` on joined query"
        let resolved ← Lang.mapCmd items fun (cs, colSpec, isDesc, nullsNm) => do
          let parts := colSpec.splitOn "."
          match parts with
          | [colName] =>
              let ci ← findDbCol cs c.tbl colName (fun col t => s!"`orderBy` references unknown column `{col}` on base table `{t}` (use `\"alias.col\"` for joined tables)")
              if ci.encKey?.isSome then mkDbErr cs s!"cannot `orderBy` encrypted column `{c.tbl.tableName}.{colName}`"
              return (0, colName, isDesc, nullsNm, false)
          | [al, colName] =>
              let idxs := (Array.range accEntries.size).filter fun i => accEntries[i]!.1 == al || accEntries[i]!.2.tableName == al
              if idxs.isEmpty then
                let avail := String.intercalate ", " (accEntries.toList.map fun (a, _) => s!"`{a}`")
                mkDbErr cs s!"`orderBy` unknown table/alias `{al}` (available: {avail})"
              if idxs.size > 1 then mkDbErr cs s!"`orderBy` alias `{al}` is ambiguous; use `as = \"...\"`"
              let idx := idxs[0]!
              let tbl := accEntries[idx]!.2
              let ci ← findDbCol cs tbl colName (fun col t => s!"`orderBy` references unknown column `{col}` on `{t}`")
              if ci.encKey?.isSome then mkDbErr cs s!"cannot `orderBy` encrypted column `{al}.{colName}`"
              return (idx, colName, isDesc, nullsNm, true)
          | _ => mkDbErr cs s!"invalid joined `orderBy` specifier `{colSpec}` (expected `col` or `alias.col`)"
        if resolved.all fun (_, _, _, nullsNm, isQual) => !isQual && nullsNm == `Qed.Server.Db.SqlNullsOrder.default then
          pure (c.q do mkListTerm (← Lang.mapPQ resolved fun (_, cn, isDesc, _, _) => do
            mkPairTerm (← mkSqlIdentTermPure cn) (mkCIdent (if isDesc then `Qed.Server.Db.SqlOrderDir.desc else `Qed.Server.Db.SqlOrderDir.asc))), (mkCIdent `List.nil : Term))
        else
          pure ((mkCIdent `List.nil : Term), c.q do mkListTerm (← Lang.mapPQ resolved fun (idx, cn, isDesc, nullsNm, _) => do
            let colE ← mkAppC `Qed.Server.Db.SqlExpr.qualCol #[← mkSqlIdentTermPure s!"_j{idx}", ← mkSqlIdentTermPure cn]
            mkAppC `Qed.Server.Db.SqlOrderSpec.mk #[colE, mkCIdent (if isDesc then `Qed.Server.Db.SqlOrderDir.desc else `Qed.Server.Db.SqlOrderDir.asc), mkCIdent nullsNm]))
  let (limT, offT) ← lowerLimOff c isOne
  let hasFullFrom (entryIdx : Nat) : Bool :=
    (Array.range resolvedSteps.size).any fun k => k >= entryIdx && resolvedSteps[k]!.kind == `Qed.Server.Db.SqlJoinKind.full
  let entryIsOpt (entryIdx : Nat) : Bool :=
    if entryIdx == 0 then hasFullFrom 0
    else
      let st := resolvedSteps[entryIdx - 1]!
      st.kind == `Qed.Server.Db.SqlJoinKind.left || st.kind == `Qed.Server.Db.SqlJoinKind.full || hasFullFrom entryIdx
  return (c.q do
    let total := 1 + resolvedSteps.size
    let cteTs := resolvedSteps.filterMap (·.cteDef?)
    let stepTs ← Lang.mapPQ resolvedSteps fun st => do
      let rTblSqlId ← mkSqlIdentTermPure (if st.cteDef?.isSome then st.aliasName else st.rightTbl.tableName)
      let rColsT ← mkListTerm (← Lang.mapPQ st.outCols mkSqlIdentTermPure)
      let (ljCol, rjCol) := match st.fkCols? with
        | some (lc, rc) => (lc.name, rc.name)
        | none => ("id", "id")
      mkAppC `Qed.Server.Db.SqlJoinStep.mk #[mkCIdent st.kind, Syntax.mkNumLit (toString st.leftIdx), rTblSqlId, rColsT,
        ← mkSqlIdentTermPure ljCol, ← mkSqlIdentTermPure rjCol, st.rSqlW, ← mkOptTerm st.onExpr?]
    let qT ← mkAppC `Qed.Server.Db.SqlQuery.joinSelect
      #[c.tblSqlId, c.allColsT, lSqlW, ← mkListTerm stepTs, ordT, limT, offT, ordExprsT, ← mkListTerm cteTs]
    -- Tuple type `Out` (uses `_` for CTE entries, inferred directly from `decodeT`)
    let elemTys ← do
      let baseTy : Term ← if entryIsOpt 0 then `(Option $(c.rowTyId)) else pure (c.rowTyId : Term)
      let restTys ← Lang.mapIdxPQ resolvedSteps fun st idx => do
        let rt : Term := if st.cteDef?.isSome then mkHole c.stx else mkIdentFrom c.stx st.rightTbl.rowTypeConst
        if entryIsOpt (idx + 1) then `(Option $rt) else pure rt
      pure (#[baseTy] ++ restTys)
    let outTy ← buildProdTypePure elemTys
    -- Flat DbRow decoder & encRead offsets
    let rVar := mkIdent `_jrow
    let b0Id := mkIdent `_jr0
    let b0End := Syntax.mkNumLit (toString c.tbl.columns.size)
    let b0Slice ← `(($rVar).extract 0 $b0End)
    let b0DecFn := c.tid c.tbl `decodeRow
    let b0DecCall ← if entryIsOpt 0 then mkAppC `Qed.Server.Db.decodeOptJoinSlice #[b0DecFn, b0Slice] else `($b0DecFn $b0Slice)
    let b0Stmt ← `(($b0DecCall).mapError fun _e => $(Syntax.mkStrLit s!"join `{c.tbl.tableName}`: ") ++ _e)
    let b0Encs ← mkTblEncReadPure c.tbl 0
    let (bindIds, decStmts, encTs, _) ← Lang.foldlPQ (resolvedSteps.zipIdx) (#[b0Id], #[b0Stmt], b0Encs, c.tbl.columns.size)
      fun (bIds, stmts, encs, off) (st, i) => do
        let idx := i + 1
        let isOpt := entryIsOpt idx
        let bId := mkIdent (Name.mkSimple s!"_jr{idx}")
        let nCols := st.outCols.size
        let offLit := Syntax.mkNumLit (toString off); let endLit := Syntax.mkNumLit (toString (off + nCols))
        let sliceT ← `(($rVar).extract $offLit $endLit)
        let decFn : Term := st.cteDecFn?.getD (c.tid st.rightTbl `decodeRow)
        let lbl := Syntax.mkStrLit s!"join `{st.aliasName}`: "
        let decCall ← if isOpt then mkAppC `Qed.Server.Db.decodeOptJoinSlice #[decFn, sliceT] else `($decFn $sliceT)
        let stmt ← `(($decCall).mapError fun _e => $lbl ++ _e)
        let tblEncs ← if st.cteDef?.isSome then pure #[] else mkTblEncReadPure st.rightTbl off
        return (bIds.push bId, stmts.push stmt, encs ++ tblEncs, off + nCols)
    let tupVal ← buildTupleValPure (bindIds.map fun id => (⟨id.raw⟩ : Term))
    let decodeT ← `(fun ($rVar:ident : Qed.Server.Db.DbRow) => do
      $[let $bindIds:ident ← $decStmts:term]*
      return $tupVal)
    let joinEncT ← mkListTerm encTs
    -- Runtime `check`, `RowPost`, and zero-tactic direct term `hCheckSound`
    let pVar := mkIdent `_jp
    let elem0 ← tupleElemProj pVar 0 total
    let (chk0, post0, snd0) ← if !entryIsOpt 0 then do
        let chk ← `($(c.tid c.tbl `rowInvBool) $elem0 && $lPredT $elem0)
        let post ← `($(c.rowInvId) $elem0 ∧ $lPredT $elem0 = true)
        let snd ← mkAppC `Qed.Server.Db.joinBaseCheck_sound #[lPredT, c.tid c.tbl `rowInvBool_sound, elem0]
        pure (chk, post, snd)
      else do
        let fkLam ← `(fun (_ : $(c.rowTyId)) => true)
        let chk ← mkAppC `Qed.Server.Db.leftJoinStepCheck #[c.tid c.tbl `rowInvBool, lPredT, fkLam, elem0]
        let post ← mkAppC `Qed.Server.Db.leftJoinStepPost #[c.rowInvId, lPredT, elem0]
        let snd ← mkAppC `Qed.Server.Db.leftJoinStepCheck_sound #[lPredT, c.tid c.tbl `rowInvBool_sound, fkLam, elem0]
        pure (chk, post, snd)
    let stepTriples : Array (Term × Term × Term) ← Lang.mapIdxPQ resolvedSteps fun st idx => do
      let elemI ← tupleElemProj pVar (idx + 1) total
      if st.cteDef?.isSome then
        return ((mkCIdent `Bool.true : Term), (mkCIdent `True : Term), (mkCIdent `Qed.Server.Db.joinTriv_sound : Term))
      let leftElem ← tupleElemProj pVar st.leftIdx total
      let leftIsOpt := entryIsOpt st.leftIdx
      let isOpt := entryIsOpt (idx + 1)
      let mkFkOk (rv : Term) : PureQuotM Term := match st.fkCols? with
        | none => pure (mkCIdent `Bool.true : Term)
        | some (lColInfo, rColInfo) =>
            let lF := mkIdentFrom c.stx (Name.mkSimple lColInfo.name)
            let rF := mkIdentFrom c.stx (Name.mkSimple rColInfo.name)
            let mkKeyEq (lv rv : Term) : PureQuotM Term := match lColInfo.isNullable, rColInfo.isNullable with
              | false, false => `(($lv).$lF == ($rv).$rF)
              | true,  false => `(($lv).$lF == Option.some (($rv).$rF))
              | false, true  => `(Option.some (($lv).$lF) == ($rv).$rF)
              | true,  true  => `((($lv).$lF).isSome && ($lv).$lF == ($rv).$rF)
            if !leftIsOpt then mkKeyEq leftElem rv
            else if st.kind == `Qed.Server.Db.SqlJoinKind.full then pure (mkCIdent `Bool.true : Term)
            else do
              let lv := mkIdent `_jl
              let eqT ← mkKeyEq lv rv
              `(match $leftElem:term with | Option.none => false | Option.some $lv => $eqT)
      let rInvId := c.tid st.rightTbl `RowInv
      let rInvB := c.tid st.rightTbl `rowInvBool
      let rInvSnd := c.tid st.rightTbl `rowInvBool_sound
      let rTyId := mkIdentFrom c.stx st.rightTbl.rowTypeConst
      if !isOpt then
        let fkT ← mkFkOk elemI
        let chkI ← `(($rInvB $elemI && $(st.rPredT) $elemI && $fkT))
        let postI ← `(($rInvId $elemI ∧ $(st.rPredT) $elemI = true))
        let sndI ← mkAppC `Qed.Server.Db.joinStepCheck_sound #[st.rPredT, rInvSnd, fkT, elemI]
        return (chkI, postI, sndI)
      else
        let rv := mkIdent `_jr
        let fkBody ← mkFkOk rv
        let fkLam ← `(fun ($rv:ident : $rTyId) => $fkBody)
        let chkI ← mkAppC `Qed.Server.Db.leftJoinStepCheck #[rInvB, st.rPredT, fkLam, elemI]
        let postI ← mkAppC `Qed.Server.Db.leftJoinStepPost #[rInvId, st.rPredT, elemI]
        let sndI ← mkAppC `Qed.Server.Db.leftJoinStepCheck_sound #[st.rPredT, rInvSnd, fkLam, elemI]
        return (chkI, postI, sndI)
    let allTriples := #[(chk0, post0, snd0)] ++ stepTriples
    let (chkAll, postAll, sndAll) ← do
      let last := allTriples.back!
      let initArr := allTriples.pop
      Lang.foldrPQ initArr last fun (cI, pI, sI) (cAcc, pAcc, sAcc) => do
        return (← `(($cI && $cAcc)), ← `(($pI ∧ $pAcc)), ← mkAppC `Qed.Server.Db.joinAnd_sound #[sI, sAcc])
    let checkFnT ← `(fun ($pVar:ident : $outTy) => $chkAll)
    let rowPostT ← `(fun ($pVar:ident : $outTy) => $postAll)
    let hSoundT ← `(fun ($pVar:ident : $outTy) => $sndAll)
    -- Right-nested `And` chain of ReadPolicy / CTE proofs
    let mkTblReadPf (tbl : DbTableInfo) (predT : Term) (kind hint : String) : PureQuotM Term := do
      let rv := mkIdent `r
      let rTy := mkIdentFrom c.stx tbl.rowTypeConst
      let invId := c.tid tbl `RowInv; let polId := c.tid tbl `ReadPolicy
      let tac ← mkDbProveTac #[invId, polId] kind c.opQual hint
      `(($tac : ∀ ($rv:ident : $rTy), $invId $rv → $predT $rv = true → $polId $(c.ctxId) $rv))
    let pf0 ← mkTblReadPf c.tbl lPredT c.readPolKind c.readPolHint
    let stepPfs ← Lang.mapPQ resolvedSteps fun st =>
      match st.ctePf? with
      | some cpf => pure cpf
      | none =>
          let clause := if st.kind == `Qed.Server.Db.SqlJoinKind.left then "`.leftJoin(..., p => ...)`"
            else if st.kind == `Qed.Server.Db.SqlJoinKind.full then "`.fullJoin(..., p => ...)`" else "`.join(..., p => ...)`"
          mkTblReadPf st.rightTbl st.rPredT s!"read policy `{c.dbInfo.shortName}.{st.rightTbl.tableName}.read` (joined table)" (c.readPolHint st.rightTbl clause)
    let allPfs := #[pf0] ++ stepPfs
    let pfChain ← Lang.foldrPQ allPfs.pop allPfs.back! fun pf acc => mkAppC ``And.intro #[pf, acc]
    mkAppC (if isOne then `Qed.Server.Db.dbJoinFindOne else `Qed.Server.Db.dbJoinSelect)
      #[c.cfgId, qT, decodeT, checkFnT, rowPostT, hSoundT, pfChain, c.txOptT, joinEncT, ← c.authTerm], false)

private def sameColSet (a b : Array String) : Bool :=
  a.size == b.size && a.all (b.contains ·) && b.all (a.contains ·)

@[noinline] private def parseConflictCols (c : DbCallCtx) (onArg? : Option Syntax) (reqTarget : Bool) : CommandElabM (Array DbColumnInfo) := do
  let pkCols : Array DbColumnInfo :=
    if !c.tbl.primaryKeyCols.isEmpty then
      c.tbl.primaryKeyCols.filterMap fun cn => c.tbl.columns.find? (·.name == cn)
    else c.tbl.columns.filter (·.isPrimaryKey)
  let pkNames := pkCols.map (·.name)
  match onArg? with
  | some oStx =>
      let parsed ← parseColNameList c.tbl oStx s!"`{c.opName}` conflict target `on`/`conflict`" true (forbidDup := true) (forbidEnc := true)
      let pNames := parsed.map (·.2.name)
      let matchesPk := !pkNames.isEmpty && sameColSet pNames pkNames
      let matchesUniq := c.tbl.uniqueKeySets.any (sameColSet pNames ·) ||
        (parsed.size == 1 && parsed[0]!.2.isUnique)
      unless matchesPk || matchesUniq do
        mkDbErr oStx s!"`{c.opName}` conflict target `({String.intercalate ", " pNames.toList})` on `{c.tbl.tableName}` must match `primary_key` or a `unique` constraint"
      return parsed.map Prod.snd
  | none =>
      if !reqTarget then return #[]
      if pkCols.isEmpty then
        mkDbErr c.stx s!"`{c.qualName}.upsert` requires a `primary_key` or explicit `on = \"<unique_col>\"` / `on = [...]`"
      for pkCol in pkCols do
        if pkCol.encKey?.isSome then mkDbErr c.stx s!"cannot `{c.opName}` on encrypted column `{c.tbl.tableName}.{pkCol.name}`"
      return pkCols

@[noinline] private def parseInsertGuardArgs (c : DbCallCtx) (rowVar : Ident) (guardStxs : Array Syntax) :
    CommandElabM (Option (Term × Term × Bool)) := do
  if guardStxs.isEmpty then return none
  let (predT, sqlW, _, isCross) ← parseWhereArgs c.qctx c.lowerValWithLocals c.dbInfo c.dbAlias c.tbl c.rowTyId
    guardStxs (needCross := c.tbl.hasCrossInsertPolicy) (insertRowVar? := some rowVar)
  return some (predT, sqlW, isCross)

@[noinline] private def mkWriteCallPure (c : DbCallCtx) (rowVar : Ident) (rowTerm : Term) (conflictCols : Array DbColumnInfo)
    (insertGuard? : Option (Term × Term × Bool)) (conflictW? : Option (Term × Term)) (hasConflictWhere : Bool) : PureQuotM Term := do
  let insPolId := c.tid c.tbl `InsertPolicy
  let insPolArg : Term ← if c.tbl.hasCrossInsertPolicy then `(fun (_c : Qed.Server.RequestCtx) (_r : $(c.rowTyId)) => ∀ (_dbSnap : $(c.snapTyId?.get!)), $insPolId _dbSnap _c _r) else pure (insPolId : Term)
  let pairTs ← mkListTerm (← Lang.mapPQ c.tbl.columns fun col => do
    mkPairTerm (← mkSqlIdentTermPure col.name) (← mkAppC `Qed.Server.Db.ToSql.toSql #[← `(($rowVar).$(mkIdentFrom c.stx (Name.mkSimple col.name)))]))
  let conflictColTs ← mkListTerm (← Lang.mapPQ conflictCols fun cc => mkSqlIdentTermPure cc.name)
  let invPf ← mkDbProveTac #[c.rowInvId] s!"table constraint `{c.qualName}.RowInv`" c.opQual "Guard input parameters with `requires` or `if` so every column `where` constraint and table `invariant` holds."
  let insPolHintBase := mkPolHint c.qualName "insert" c.tbl.insertPolicyLabel
    (if insertGuard?.isSome then "Ensure `.where(r => ...)` implies" else "Ensure inserted row satisfies")
  let insPolHint := if insertGuard?.isNone && c.tbl.hasCrossInsertPolicy then
      insPolHintBase ++ (if c.opName == "upsert" then " For cross-table insert policies, use `.where(r => ...).insertOrIgnore(...)` + `.updateOne(...)` inside `transaction`."
        else " For cross-table insert policies, chain `.where(r => any ... in ...:)` before `.insert(...)` to verify the policy atomically at insert time.")
    else insPolHintBase
  let insPolUnfolds := if insertGuard?.isSome then #[c.rowInvId, insPolId] else #[insPolId]
  let insPolTac ← mkDbProveTac insPolUnfolds s!"insert policy `{c.qualName}.insert`" c.opQual insPolHint
  let encWriteT ← mkTblEncWritePure c.tbl
  let callT ←
    if c.opName == "insert" || c.opName == "insertOrIgnore" then
      let isIgn := c.opName == "insertOrIgnore"
      let hasGuard := insertGuard?.isSome
      let snapVar := mkIdent `_dbSnap
      let insPolGoal ← match insertGuard? with
        | some (gPredT, _, isCrossG) =>
            let rhs ← mkAppTermsPure insPolId (if c.tbl.hasCrossInsertPolicy then #[snapVar, c.ctxId, rowVar] else #[c.ctxId, rowVar])
            if isCrossG then `(∀ ($snapVar:ident : $(c.snapTyId?.get!)), $(c.rowInvId) $rowVar → $gPredT $snapVar $rowVar = true → $rhs)
            else `($(c.rowInvId) $rowVar → $gPredT $rowVar = true → $rhs)
        | none =>
            if c.tbl.hasCrossInsertPolicy then `(∀ ($snapVar:ident : $(c.snapTyId?.get!)), $insPolId $snapVar $(c.ctxId) $rowVar)
            else mkAppTermsPure insPolId #[c.ctxId, rowVar]
      let insPolPf ← `(($insPolTac : $insPolGoal))
      let guardOptT ← mkOptTerm (insertGuard?.map fun (_, sqlW, _) => sqlW)
      let colTypeTs : Term ← match insertGuard? with
        | none => pure (mkCIdent `List.nil : Term)
        | some _ => mkColTypesPure c.tbl
      let firstColRetTs : Term ← if isIgn || hasGuard then
          mkListTerm (← match c.tbl.columns[0]? with | some c0 => pure #[← mkSqlIdentTermPure c0.name] | none => pure #[])
        else pure (mkCIdent `List.nil : Term)
      if !isIgn then
        let qT ← mkAppC `Qed.Server.Db.SqlQuery.insert #[c.tblSqlId, pairTs, firstColRetTs, guardOptT, colTypeTs]
        mkAppC `Qed.Server.Db.dbInsert #[c.cfgId, qT, rowVar, c.rowInvId, invPf, insPolPf, c.txOptT, encWriteT, quote hasGuard, ← c.authTerm]
      else
        let qT ← mkAppC `Qed.Server.Db.SqlQuery.insertOrIgnore #[c.tblSqlId, pairTs, conflictColTs, firstColRetTs, guardOptT, colTypeTs]
        mkAppC `Qed.Server.Db.dbInsertOrIgnore #[c.cfgId, qT, rowVar, c.rowInvId, invPf, insPolPf, c.txOptT, encWriteT, ← c.authTerm]
    else
      let some (conflictPredT, conflictSqlW) := conflictW? | unreachable!
      let conflictNames := conflictCols.map (·.name)
      let updColTs ← mkListTerm (← Lang.foldlPQ c.tbl.columns #[] fun acc col =>
        if !col.isPrimaryKey && !col.isImmutable && !conflictNames.contains col.name then return acc.push (← mkSqlIdentTermPure col.name) else pure acc)
      let (updPolId, transInvId) := (c.tid c.tbl `UpdatePolicy, c.tid c.tbl `TransInv)
      let updHint := mkPolHint c.qualName "update" c.tbl.updatePolicyLabel "Ensure `.where(r => ...)` implies"
      let updPolNewPf ← mkDbProveTac #[updPolId] s!"update policy `{c.qualName}.update`" c.opQual updHint
      let updPolOldPf ← mkDbProveTac #[c.rowInvId, updPolId] s!"upsert conflict update policy `{c.qualName}.update`" c.opQual updHint
      let transPf ← mkDbProveTac #[c.rowInvId, transInvId] s!"transition/monotonicity invariant `{c.qualName}.TransInv`" c.opQual "Ensure the upserted row satisfies all `old(...)` and `transition` invariants against any conflicting row."
      let qT ← mkAppC `Qed.Server.Db.SqlQuery.upsert #[c.tblSqlId, pairTs, conflictColTs, updColTs, ← mkOptTerm (if hasConflictWhere then some conflictSqlW else none), c.allColsT]
      mkAppC `Qed.Server.Db.dbUpsert #[c.cfgId, qT, rowVar, c.tid c.tbl `decodeRow, c.rowInvId, c.tid c.tbl `rowInvBool, c.tid c.tbl `rowInvBool_sound,
        transInvId, conflictPredT, insPolArg, updPolId, c.ctxId, invPf, insPolTac, updPolNewPf, updPolOldPf, transPf, c.txOptT, encWriteT, ← mkListTerm (← mkTblEncReadPure c.tbl)]
  `(let $rowVar:ident : $(c.rowTyId) := $rowTerm; $callT)

@[noinline] private def lowerDbInsertMany (c : DbCallCtx) : CommandElabM (Term × Bool) := do
  rejectExtraMods c false false false false false
  let isIgn := c.opName == "insertManyOrIgnore"
  let allowedNamed := if isIgn then #["on", "conflict"] else #[]
  for (k, v) in c.namedArgs do
    unless allowedNamed.contains k do
      mkDbErr v s!"unexpected named argument `{k}` on `{c.qualName}.{c.opName}(...)`"
  if c.posArgs.size != 1 then
    mkDbErr c.stx s!"`{c.qualName}.{c.opName}(rows)` expects a single array of `{c.qualName}` rows"
  if c.tbl.hasCrossInsertPolicy && c.snapTyId?.isNone then
    mkDbErr c.stx s!"internal error: missing `Snap` type for database `{c.dbInfo.shortName}`"
  let rowsTerm ← c.lowerVal c.posArgs[0]!
  let onArg? := if isIgn then (c.findNamed "conflict").orElse fun _ => c.findNamed "on" else none
  let conflictCols ← if isIgn then parseConflictCols c onArg? false else pure #[]
  let insertGuard? ← if c.mods.wheres.isEmpty then pure none
    else do
      let (predT, sqlW, _, isCross) ← parseWhereArgs c.qctx c.lowerValWithLocals c.dbInfo c.dbAlias c.tbl c.rowTyId
        c.mods.wheres (needCross := c.tbl.hasCrossInsertPolicy) (sqlAlias? := some "_v")
      pure (some (predT, sqlW, isCross))
  return (c.q do
    let rowsVar := mkIdent `_insRows; let rVar := mkIdent `_r; let snapVar := mkIdent `_dbSnap
    let insPolId := c.tid c.tbl `InsertPolicy
    let valTs ← mkListTerm (← Lang.mapPQ c.tbl.columns fun col => do
      mkAppC `Qed.Server.Db.ToSql.toSql #[← `(($rVar).$(mkIdentFrom c.stx (Name.mkSimple col.name)))])
    let encodeRowT ← `(fun ($rVar:ident : $(c.rowTyId)) => $valTs)
    let conflictColTs ← mkListTerm (← Lang.mapPQ conflictCols fun cc => mkSqlIdentTermPure cc.name)
    let invTac ← mkDbProveTac #[c.rowInvId] s!"table constraint `{c.qualName}.RowInv`" c.opQual
      "Guard the batch with `requires all r in rows: ...` or construct valid rows so every column `where` constraint and table `invariant` holds."
    let invPf ← `(($invTac : ∀ $rVar:ident ∈ $rowsVar, $(c.rowInvId) $rVar))
    let insPolHintBase := mkPolHint c.qualName "insert" c.tbl.insertPolicyLabel
      (if insertGuard?.isSome then "Ensure `.where(r => ...)` implies" else "Ensure every inserted row in `rows` satisfies")
    let insPolHint := if insertGuard?.isNone && c.tbl.hasCrossInsertPolicy then
        insPolHintBase ++ s!" For cross-table insert policies, chain `.where(r => any ... in ...:)` before `.{c.opName}(rows)` to verify the policy atomically at insert time."
      else insPolHintBase
    let insPolUnfolds := if insertGuard?.isSome then #[c.rowInvId, insPolId] else #[insPolId]
    let insPolTac ← mkDbProveTac insPolUnfolds s!"insert policy `{c.qualName}.insert`" c.opQual insPolHint
    let insPolGoal ← match insertGuard? with
      | some (gPredT, _, isCrossG) =>
          let rhs ← mkAppTermsPure insPolId (if c.tbl.hasCrossInsertPolicy then #[snapVar, c.ctxId, rVar] else #[c.ctxId, rVar])
          if isCrossG then `(∀ ($snapVar:ident : $(c.snapTyId?.get!)), ∀ $rVar:ident ∈ $rowsVar, $(c.rowInvId) $rVar → $gPredT $snapVar $rVar = true → $rhs)
          else `(∀ $rVar:ident ∈ $rowsVar, $(c.rowInvId) $rVar → $gPredT $rVar = true → $rhs)
      | none =>
          if c.tbl.hasCrossInsertPolicy then `(∀ ($snapVar:ident : $(c.snapTyId?.get!)), ∀ $rVar:ident ∈ $rowsVar, $insPolId $snapVar $(c.ctxId) $rVar)
          else `(∀ $rVar:ident ∈ $rowsVar, $insPolId $(c.ctxId) $rVar)
    let insPolPf ← `(($insPolTac : $insPolGoal))
    let guardOptT ← mkOptTerm (insertGuard?.map fun (_, sqlW, _) => sqlW)
    let colTypeTs : Term ← match insertGuard? with
      | none => pure (mkCIdent `List.nil : Term)
      | some _ => mkColTypesPure c.tbl
    let encWriteT ← mkTblEncWritePure c.tbl
    let encReadT ← mkListTerm (← mkTblEncReadPure c.tbl)
    let callT ← mkAppC `Qed.Server.Db.dbInsertMany
      #[c.cfgId, c.tblSqlId, c.allColsT, encodeRowT, conflictColTs, quote isIgn, guardOptT, colTypeTs,
        rowsVar, c.tid c.tbl `decodeRow, c.rowInvId, c.tid c.tbl `rowInvBool, c.tid c.tbl `rowInvBool_sound,
        invPf, insPolPf, c.txOptT, encWriteT, encReadT, ← c.authTerm]
    `(let $rowsVar:ident : Array $(c.rowTyId) := $rowsTerm; $callT), true)

@[noinline] private def lowerDbWrite (c : DbCallCtx) : CommandElabM (Term × Bool) := do
  rejectExtraMods c false false false false false
  if c.opName == "delete" then
    rejectTerminalArgs c
    let (predT, sqlW, _, isCross) ← c.parseWhere (needCross := c.tbl.hasCrossDeletePolicy)
    let delHint := mkPolHint c.qualName "delete" c.tbl.deletePolicyLabel "Ensure `.where(r => ...)` implies"
    let pf ← mkPolProof c isCross c.tbl.hasCrossDeletePolicy predT (c.tid c.tbl `DeletePolicy) s!"delete policy `{c.qualName}.delete`" delHint
    return (c.q do mkAppC `Qed.Server.Db.dbDelete #[c.cfgId, ← mkAppC `Qed.Server.Db.SqlQuery.delete #[c.tblSqlId, sqlW, mkCIdent `List.nil], pf, c.txOptT, ← c.authTerm], true)
  let hasCol (nm : String) := c.tbl.columns.any (·.name == nm)
  if !hasCol "where" then
    if let some wStx := c.findNamed "where" then
      mkDbErr wStx s!"inline `where = ...` was replaced by chained `.where(r => ...).{c.opName}(...)`"
  let allowsConflict := c.opName == "upsert" || c.opName == "insertOrIgnore"
  let onArg? := if allowsConflict then (c.findNamed "conflict").orElse fun _ => if !hasCol "on" then c.findNamed "on" else none else none
  let rowNamedArgs := c.namedArgs.filter fun (k, _) => !(allowsConflict && (k == "conflict" || (k == "on" && !hasCol "on")))
  let rowTerm ← if c.posArgs.size == 1 && rowNamedArgs.isEmpty then c.lowerVal c.posArgs[0]!
    else if c.posArgs.isEmpty && !rowNamedArgs.isEmpty then
      Lang.foldlCmd rowNamedArgs () fun _ (k, _) => discard <| findDbCol c.stx c.tbl k (fun col t => s!"unknown column `{col}` in `{c.dbInfo.shortName}.{t}.{c.opName}`")
      let findRowNamed := findNamedArg? rowNamedArgs
      let (fIds, fVals) := (← Lang.mapCmd c.tbl.columns fun col => do
        let fId := mkIdentFrom c.stx (Name.mkSimple col.name)
        match findRowNamed col.name with
        | some v => return (fId, c.q (c.wrapField (← c.lowerVal v)))
        | none => if col.isNullable then return (fId, mkCIdent `Option.none) else mkDbErr c.stx s!"`{c.qualName}.{c.opName}` is missing required column `{col.name}`").unzip
      pure <| c.q `({ $[$fIds:ident := $fVals:term],* : $(c.rowTyId) })
    else mkDbErr c.stx s!"`{c.qualName}.{c.opName}` expects named column arguments (`col = val, ...`) or a single `{c.qualName}` row value"
  if c.tbl.hasCrossInsertPolicy && c.snapTyId?.isNone then mkDbErr c.stx s!"internal error: missing `Snap` type for database `{c.dbInfo.shortName}`"
  let rowVar := mkIdent `_insRow
  let (conflictCols, insertGuard?, conflictW?) ← if c.opName == "insert" || c.opName == "insertOrIgnore" then do
      let cis ← if c.opName == "insertOrIgnore" then parseConflictCols c onArg? false else pure #[]
      pure (cis, ← parseInsertGuardArgs c rowVar c.mods.wheres, none)
    else
      if c.tbl.hasCrossUpdatePolicy || c.tbl.hasTwoStateUpdatePolicy || c.mods.wheres.any (stxAny (·.getKind == ``qedAnyIn)) then
        mkDbErr c.stx "cross-table `any ... in ...:` or two-state `old(...)` in `policy update` is not supported in `.upsert(...)`; use `.where(r => ...).insertOrIgnore(...)` + `.updateOne(...)` inside `transaction`"
      let cis ← parseConflictCols c onArg? true
      let (cp, cw, _, _) ← c.parseWhere c.mods.wheres
      pure (cis, none, some (cp, cw))
  return (c.q (mkWriteCallPure c rowVar rowTerm conflictCols insertGuard? conflictW? (!c.mods.wheres.isEmpty)), true)

private structure UpdateFieldAcc where
  colNames : Array String := #[]
  leanFIds : Array Ident := #[]
  leanFVals : Array Term := #[]
  sqlPairs : Array Term := #[]
  postChecks : Array Term := #[]
  underflows : Array (String × Ident × Term) := #[]

@[noinline] private def lowerDbUpdateField (c : DbCallCtx) (setRowVar postRowVar : Ident) (setRowName : String) (isCross : Bool)
    (acc : UpdateFieldAcc) (item : Ident × DbColumnInfo × String × Syntax) : CommandElabM UpdateFieldAcc := do
  let (colId, colInfo, setOp, valStx) := item; let colName := colInfo.name
  let fId := mkIdentFrom colId (Name.mkSimple colName); let colSqlId := c.q (mkSqlIdentTermPure colName)
  let valMentionsRow := stxMentionsVar setRowName valStx
  let lowerSetSql (wrappedVal : Term) : CommandElabM Term :=
    if !valMentionsRow && !isIdentNamed valStx (fun n => n == `true || n == `false) then pure <| c.q (mkTypedSqlParamTerm c.rowTyId fId wrappedVal)
    else lowerRowSqlExprGo c.qctx c.lowerValWithLocals c.dbInfo #[(setRowName, c.tbl, c.tbl.tableName)] valStx
  let (lv, sp, post?, uf?) ←
    if setOp == "+=" || setOp == "-=" || setOp == "*=" then
      if colInfo.encKey?.isSome then mkDbErr valStx s!"cannot update encrypted column `{c.qualName}.{colName}` using `{setOp}`"
      if !(colInfo.isNat || colInfo.isInt) || colInfo.isNullable then
        mkDbErr colId s!"atomic `{setOp}` requires a non-null integer (`Nat` or `Int`) column, but `{c.tbl.tableName}.{colName}` is not"
      let deltaT := c.q (c.wrapField (← c.lowerValWithLocals #[setRowName] valStx)); let deltaSqlT ← lowerSetSql deltaT
      let sqlBinOp := if setOp == "+=" then `Qed.Server.Db.SqlBinOp.add else if setOp == "-=" then `Qed.Server.Db.SqlBinOp.sub else `Qed.Server.Db.SqlBinOp.mul
      let (lv, sp) := c.q do
        let sqlE ← mkSqlBinOpPure sqlBinOp (← mkAppC `Qed.Server.Db.SqlExpr.col #[colSqlId]) deltaSqlT
        let leanE ← if setOp == "+=" then `(($setRowVar.$fId + $deltaT)) else if setOp == "-=" then `(($setRowVar.$fId - $deltaT)) else `(($setRowVar.$fId * $deltaT))
        return (leanE, ← mkPairTerm colSqlId sqlE)
      pure (lv, sp, none, if setOp == "-=" && colInfo.isNat then some (colName, fId, deltaT) else none)
    else if setOp != "=" then
      mkDbErr valStx s!"unsupported compound assignment `{setOp}` in database `set` (supported: `=`, `+=`, `-=`, `*=`)"
    else
      if colInfo.encKey?.isSome && valMentionsRow then
        mkDbErr valStx s!"cannot update encrypted column `{c.qualName}.{colName}` using a row-dependent SQL expression"
      let rhsVal := c.q (c.wrapField (← c.lowerValWithLocals #[setRowName] valStx)); let sqlValT ← lowerSetSql rhsVal
      let (sp, post?) := c.q do
        return (← mkPairTerm colSqlId sqlValT, ← if !valMentionsRow && !isCross then some <$> `(($postRowVar.$fId == $rhsVal)) else pure none)
      pure (rhsVal, sp, post?, none)
  return {
    colNames := acc.colNames.push colName, leanFIds := acc.leanFIds.push fId, leanFVals := acc.leanFVals.push lv,
    sqlPairs := acc.sqlPairs.push sp, postChecks := post?.elim acc.postChecks acc.postChecks.push, underflows := uf?.elim acc.underflows acc.underflows.push }

@[noinline] private def lowerDbUpdate (c : DbCallCtx) : CommandElabM (Term × Bool) := do
  rejectExtraMods c false false false false false
  if !c.namedArgs.isEmpty || c.posArgs.size != 1 then
    mkDbErr c.stx s!"`{c.qualName}.{c.opName}(...)` expects `\{ col = expr, ... }` or `r => \{ col = expr, ... }`; chain `.where(r => ...)` before `.{c.opName}(...)`"
  let setRaw := c.posArgs[0]!
  let (predT, sqlW, whereInfos, isCross) ← c.parseWhere (needCross := c.tbl.hasCrossUpdatePolicy)
  let uSet := unwrapParens1 setRaw
  let (setRowVar, recStx) : Ident × Syntax ←
    if uSet.getKind == ``qedLam1 then let b := uSet.getArg 0; pure (if b.isIdent then ⟨b⟩ else mkIdent `_row, unwrapParens1 (uSet.getArg 2))
    else if uSet.getKind == ``qedRecLit then pure (mkIdent `_row, uSet)
    else mkDbErr setRaw s!"`{c.qualName}.{c.opName}(...)` expects `r => \{ col = expr, ... }` or `\{ col = expr, ... }`"
  if recStx.getKind != ``qedRecLit then mkDbErr recStx s!"`{c.qualName}.{c.opName}(...)` body must be a record update `\{ col = expr, ... }`"
  let setFields := (recStx.getArg 2).getSepArgs
  if setFields.isEmpty then mkDbErr recStx s!"`{c.qualName}.{c.opName}(...)` must update at least one column"
  let parsedSet ← parseDbSetItems c.tbl setFields s!"`{c.fnName}`" true (forbidImmutable := true) (colQualPfx := s!"{c.qualName}.")
  let (setRowName, postRowVar) := (setRowVar.getId.eraseMacroScopes.toString, mkIdent `_postRow)
  let acc ← Lang.foldlCmd parsedSet {} (lowerDbUpdateField c setRowVar postRowVar setRowName isCross)
  let postChecks ← if isCross then pure acc.postChecks else
    let colNames := c.tbl.columns.map (·.name)
    Lang.foldlCmd whereInfos acc.postChecks fun pcs0 (wRowName, wBody) =>
      Lang.foldlCmd (splitAndStx wBody) pcs0 fun pcs conj => do
        let touched := stxCollectRowCols wRowName colNames conj
        if !touched.isEmpty && touched.all (!acc.colNames.contains ·) then
          return pcs.push (c.q `((fun ($(mkIdent (Name.mkSimple wRowName)):ident : $(c.rowTyId)) => ($(← c.lowerValWithLocals #[wRowName] conj) : Bool)) $postRowVar))
        else return pcs
  let (leanFIds, leanFVals, sqlPairs) := (acc.leanFIds, acc.leanFVals, acc.sqlPairs)
  let setFnT := c.q `(fun ($setRowVar:ident : $(c.rowTyId)) => { $setRowVar with $[$leanFIds:ident := $leanFVals:term],* })
  let (updPolId, transInvId) := (c.tid c.tbl `UpdatePolicy, c.tid c.tbl `TransInv)
  let polHint := mkPolHint c.qualName "update" c.tbl.updatePolicyLabel "Ensure `.where(r => ...)` implies"
  let polPf ← if c.tbl.hasTwoStateUpdatePolicy then
      mkRowProof c isCross predT #[c.rowInvId, updPolId] s!"update policy `{c.qualName}.update`" polHint fun r => do
        let sr ← mkAppTermsPure setFnT #[r]
        mkAppTermsPure updPolId (if isCross && c.tbl.hasCrossUpdatePolicy then #[mkIdent `_dbSnap, c.ctxId, r, sr] else #[c.ctxId, r, sr])
    else do
      let polOldPf ← mkPolProof c isCross c.tbl.hasCrossUpdatePolicy predT updPolId s!"update policy `{c.qualName}.update`" polHint
      let polNewPf ← mkRowProof c isCross predT #[c.rowInvId, updPolId] s!"post-update policy `{c.qualName}.update` (anti-hijack)" polHint fun r => do
        let sr ← mkAppTermsPure setFnT #[r]
        mkAppTermsPure updPolId (if isCross && c.tbl.hasCrossUpdatePolicy then #[mkIdent `_dbSnap, c.ctxId, sr] else #[c.ctxId, sr])
      pure <| c.q (mkAppC ``And.intro #[polOldPf, polNewPf])
  let invPf ← mkRowProof c isCross predT #[c.rowInvId] s!"table constraint `{c.qualName}.RowInv`" "Guard the update in `.where(r => ...)` (e.g. `r.stock >= qty`) or `requires` so all column `where` rules hold after update." fun r => do mkAppTermsPure c.rowInvId #[← mkAppTermsPure setFnT #[r]]
  let transPf ← mkRowProof c isCross predT #[c.rowInvId, transInvId] s!"transition/monotonicity invariant `{c.qualName}.TransInv`" "Ensure `.where(r => ...)` matches a valid predecessor state for all `old(...)` and `transition` invariants." fun r => do mkAppTermsPure transInvId #[r, ← mkAppTermsPure setFnT #[r]]
  let ufPfs ← Lang.mapCmd acc.underflows fun (cn, fId, deltaT) =>
    mkRowProof c isCross predT #[c.rowInvId] s!"Nat non-underflow for `{c.tbl.tableName}.{cn} -= ...`"
      s!"Guard the update in `.where(r => r.{cn} >= ...)` so SQL subtraction cannot go negative." (fun r => `($deltaT ≤ $r.$fId)) setRowVar
  return (c.q do
    let qT ← mkAppC `Qed.Server.Db.SqlQuery.update #[c.tblSqlId, ← mkListTerm sqlPairs, sqlW, c.allColsT]
    let hAll ← mkAppC ``And.intro #[polPf, ← mkAppC ``And.intro #[invPf, transPf]]
    let runPredT ← if isCross then `(fun (_ : $(c.rowTyId)) => true) else `(fun ($postRowVar:ident : $(c.rowTyId)) => $(← mkBoolConj postChecks))
    let isOne := c.opName == "updateOne"
    let errLit := Syntax.mkStrLit (if isCross then "updated database row violated verified table invariant" else if isOne then "updated database row violated verified table invariant or postcondition" else "database row violated verified table invariant or query predicate")
    let baseCall ← mkRowRunCallPure c isOne qT hAll runPredT errLit (← mkTblEncWritePure c.tbl)
    Lang.foldrPQ ufPfs baseCall fun pf acc => `(have _ := $pf; $acc), true)

@[noinline] def lowerDbCallChain (lowerValWithLocals : Array String → Syntax → CommandElabM Term)
    (fnName : String) (dbInfo : DatabaseInfo) (stx : Syntax) (dbAlias : String) (tblPath : List String)
    (steps : Array (Syntax × String × Array Syntax)) (txIdTerm? : Option Term := none)
    (wrapField : Term → PureQuotM Term := pure) (ctxTerm? : Option Term := none) : CommandElabM (Term × Bool) := do
  let qctx ← Lang.getPureQuotCtxCmd; let cfgId := mkIdentFrom stx dbInfo.configConst
  let txOptT : Term := qctx.runPure (mkOptTerm txIdTerm?)
  let some (termRef, opName, rawArgs) := steps.back? | mkDbErr stx "invalid database call"
  let prefixSteps := steps.pop
  match tblPath with
  | [] =>
      if opName == "ensureSchema" && prefixSteps.isEmpty then
        if !rawArgs.isEmpty then mkDbErr stx "`ensureSchema()` takes no arguments"
        return (mkIdentFrom stx dbInfo.ensureSchemaConst, true)
      else mkDbErr stx s!"invalid database call; expected `<db>.<table>...<op>(...)` or `<db>.ensureSchema()`"
  | [tblName] =>
      let tbl ← findDbTable stx dbInfo tblName; let (tblSqlId, allColsT) := qctx.runPure (mkTblSqlPartsPure tbl)
      if ["as", "where", "orderBy", "limit", "offset", "columns", "groupBy", "distinct", "having", "forUpdate", "withScore", "window", "qualify", "recurse", "union", "unionAll", "intersect", "except"].contains opName then
        mkDbErr termRef s!"incomplete database query ending in `.{opName}(...)`; add a terminal operation like `.select()`, `.findOne()`, `.count()`, `.sum(...)`, `.aggregate(...)`, `.updateOne(...)`, or `.delete()`"
      if opName == "join" || opName == "leftJoin" || opName == "fullJoin" then
        mkDbErr termRef s!"`.{opName}(...)` is a chain modifier; follow it with `.select()` or `.findOne()` (e.g. `.where(r => ...).{opName}(target, p => ...).select()`)"
      let mods ← parseChainModifiers opName prefixSteps
      let (posArgs, namedArgs) ← splitCallArgs "database" rawArgs
      let c : DbCallCtx := {
        qctx, lowerValWithLocals, fnName, dbAlias, dbInfo, stx, tbl, opName, opQual := s!"{fnName} → {dbInfo.shortName}.{tbl.tableName}.{opName}",
        cfgId, txOptT, inTx := txIdTerm?.isSome, ctxId := ctxTerm?.getD ⟨(mkIdent `ctx).raw⟩,
        rowTyId := mkIdentFrom stx tbl.rowTypeConst, rowInvId := mkIdentFrom stx (tbl.rowTypeConst ++ `RowInv),
        readPolId := mkIdentFrom stx (tbl.rowTypeConst ++ `ReadPolicy), tblSqlId, allColsT,
        snapTyId? := dbInfo.snapTypeConst?.map (mkIdentFrom stx), posArgs, namedArgs, mods, wrapField }
      match opName with
      | "select" | "findOne" =>
          let isOne := opName == "findOne"
          if !mods.setOps.isEmpty then lowerDbSetOp c isOne
          else if mods.recurse?.isSome then lowerDbRecurse c isOne
          else if mods.window?.isSome || mods.qualify?.isSome then lowerDbWindow c isOne
          else if !mods.joins.isEmpty then lowerDbJoin c isOne
          else lowerDbSelect c
      | "selectMeta" | "findOneMeta" => lowerDbSelect c
      | "count" =>
          if let some gStx := mods.groupBy? then lowerDbGroupAgg c gStx
          else lowerDbSelect c
      | "sum" | "min" | "max" =>
          if let some gStx := mods.groupBy? then lowerDbGroupAgg c gStx
          else lowerDbAgg c
      | "avg" | "arrayAgg" | "stringAgg" | "aggregate" => lowerDbMultiAgg c
      | "delete" | "insert" | "insertOrIgnore" | "upsert" => lowerDbWrite c
      | "insertMany" | "insertManyOrIgnore" => lowerDbInsertMany c
      | "update" | "updateOne" => lowerDbUpdate c
      | _ => mkDbErr stx s!"unknown database table method `{opName}` on `{c.qualName}` (expected `select`, `findOne`, `selectMeta`, `findOneMeta`, `count`, `sum`, `avg`, `min`, `max`, `arrayAgg`, `stringAgg`, `aggregate`, `insert`, `insertOrIgnore`, `insertMany`, `insertManyOrIgnore`, `upsert`, `update`, `updateOne`, or `delete`)"
  | _ => mkDbErr stx s!"invalid database call; expected `<db>.<table>...<op>(...)` or `<db>.ensureSchema()`"

end QueryHelpers
end Qed.Server.Db
