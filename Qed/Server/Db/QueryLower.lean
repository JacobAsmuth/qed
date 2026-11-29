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

@[noinline] private def mkColTypesPure (tbl : DbTableInfo) : PureQuotM Term :=
  mkListTerm (tbl.columns.map fun col => (mkCIdent <|
    if col.isNat || col.isInt then `Qed.Server.Db.SqlColType.int
    else if col.isBool then `Qed.Server.Db.SqlColType.bool
    else if col.isBytes then `Qed.Server.Db.SqlColType.bytes
    else `Qed.Server.Db.SqlColType.text : Term))

@[noinline] private def mkSqlAndChainPure (cs : Array Term) : PureQuotM Term :=
  if h : 0 < cs.size then Lang.foldlPQ (cs.extract 1 cs.size) cs[0] (mkSqlBinOpPure `Qed.Server.Db.SqlBinOp.and)
  else pure (mkCIdent `Qed.Server.Db.SqlExpr.litTrue)

end PureBuilders

private partial def stxCollectRowCols (rowVar : String) (colNames : Array String) (stx : Lean.Syntax) : Array String :=
  match extractDottedChain? stx with
  | some [rv, col] => if rv == rowVar && colNames.contains col then #[col] else #[]
  | _ => stx.getArgs.foldl (init := #[]) fun acc ch => (stxCollectRowCols rowVar colNames ch).foldl pushUnique acc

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

private structure HavingLowerCtx where
  varName    : String
  aggField   : String
  aggExprT   : Term
  aggCol?    : Option DbColumnInfo
  groupCols  : Array String
  tbl        : DbTableInfo

@[noinline] private def parseOrderByRawItems (stx : Syntax) (label : String) : CommandElabM (Array (Syntax × String × Bool)) := do
  let rawItems ←
    if (parseStrLitArg? stx).isSome then pure #[stx]
    else
      let u := unwrapParens1 stx
      unless u.getKind == ``qedArrLit do
        mkDbErr stx s!"{label} expects a column name string or non-empty array of column name strings (e.g. `\"id\"`, `\"-price\"`, or `[\"-price\", \"title\"]`)"
      let elems := (u.getArg 1).getSepArgs
      if elems.isEmpty then mkDbErr stx s!"{label} must specify at least one column"
      pure elems
  Lang.mapCmd rawItems fun cs => do
    let some raw := parseStrLitArg? cs | mkDbErr cs s!"{label} entries must be string literals"
    let (colName, isDesc) := if raw.startsWith "-" then (String.ofList (raw.toList.drop 1), true) else (raw, false)
    return (cs, colName, isDesc)

@[noinline] private def parseOrderByArg (qctx : PureQuotCtx) (tbl : DbTableInfo) (ordStx? : Option Syntax) : CommandElabM Term := do
  let some stx := ordStx? | return mkCIdent `List.nil
  let items ← parseOrderByRawItems stx "`.orderBy(...)`"
  let checked ← Lang.mapCmd items fun (cs, colName, isDesc) => do
    let colInfo ← findDbCol cs tbl colName (fun c t => s!"`orderBy` references unknown column `{c}` on table `{t}`")
    if colInfo.encKey?.isSome then mkDbErr cs s!"cannot `orderBy` encrypted column `{tbl.tableName}.{colName}` (AES-256-GCM uses randomized nonces)"
    return (colName, isDesc)
  return qctx.runPure do
    mkListTerm (← Lang.mapPQ checked fun (colName, isDesc) => do
      mkPairTerm (← mkSqlIdentTermPure colName) (mkCIdent (if isDesc then `Qed.Server.Db.SqlOrderDir.desc else `Qed.Server.Db.SqlOrderDir.asc)))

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

@[noinline] private def lowerRowSqlMethod (qctx : PureQuotCtx) (mentionsScope : Syntax → Bool)
    (lowerVal sub : Syntax → CommandElabM Term) (u : Syntax) : CommandElabM Term := do
  if let some (recv, meth, args) := matchMethodCall? u then
    if args.isEmpty then
      if meth == "toLower" then return qctx.runPure (mkAppC `Qed.Server.Db.SqlExpr.lower #[← sub recv])
      if meth == "toUpper" then return qctx.runPure (mkAppC `Qed.Server.Db.SqlExpr.upper #[← sub recv])
    if args.size == 1 && args[0]!.getKind == ``qedCallArgPos then
      let arg := args[0]!.getArg 0
      if meth == "contains" && !mentionsScope recv && mentionsScope arg then
        let (aSql, rVal) := (← sub arg, ← lowerVal recv)
        return qctx.runPure do mkAppC `Qed.Server.Db.SqlExpr.inList #[aSql, ← mkAppC `Qed.Server.Db.ToSqlList.toSqlList #[rVal]]
      if meth == "endsWith" then
        let (r, a) := (← sub recv, ← lowerVal arg)
        return qctx.runPure do mkAppC `Qed.Server.Db.SqlExpr.like #[r, ← mkAppC `Qed.Server.Db.SqlExpr.param #[← mkAppC `Qed.Server.Db.endsWithLikeVal #[a]]]
      if let some (_, ctor) := sqlStrMethods.find? (·.1 == meth) then
        return qctx.runPure (mkAppC ctor #[← sub recv, ← sub arg])
  mkDbErr u s!"unsupported call `{stxSnippet u}` in SQL `where`/`set`/`having` clause"

@[noinline] private def lowerRowSqlCmp (qctx : PureQuotCtx) (mentionsScope : Syntax → Bool)
    (lowerVal sub : Syntax → CommandElabM Term) (lowerSide : Syntax → Syntax → CommandElabM Term) (u : Syntax) : CommandElabM Term := do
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
        else mkDbErr lk s!"SQL `{opStr}` requires a collection value on the right-hand side"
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
    (havingCtx? : Option HavingLowerCtx := none) : CommandElabM Term := do
  let lowerVal := lowerValWithLocals #[]; let u := unwrapParens1 stx; let k := u.getKind
  let mentionsScope (s : Syntax) : Bool :=
    scopes.any (fun (v, tbl, _) => if v.isEmpty then tbl.columns.any (fun c => stxMentionsVar c.name s) else stxMentionsVar v s) ||
    havingCtx?.any (fun hc => stxMentionsVar hc.varName s) || stxAny (·.getKind == ``qedAnyIn) s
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
  if let some hc := havingCtx? then
    let resolveHavingField (f : String) : CommandElabM Term :=
      if f == hc.aggField then pure hc.aggExprT
      else if hc.groupCols.contains f then pure <| qctx.runPure do mkAppC `Qed.Server.Db.SqlExpr.col #[← mkSqlIdentTermPure f]
      else
        let allowed := String.intercalate ", " ((hc.groupCols.push hc.aggField).toList.map fun s => s!"`{hc.varName}.{s}`")
        mkDbErr u s!"`.having(...)` cannot reference `{hc.varName}.{f}`; only grouped columns and the aggregate ({allowed}) are in scope"
    match extractDottedChain? u with
    | some [v, f] => if v == hc.varName then return ← resolveHavingField f
    | some [v, f, m] =>
        if v == hc.varName then
          if let some ctor := sqlUnaryMethod? m then return qctx.runPure (mkAppC ctor #[← resolveHavingField f])
    | _ => pure ()
  if let some colT ← lowerRowSqlCol? qctx scopes u then return colT
  let sub (e : Syntax) := lowerRowSqlExprGo qctx lowerValWithLocals dbInfo scopes e outerVar? havingCtx?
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
      if let some ctor := sqlUnaryMethod? (u.getArg 2).getId.eraseMacroScopes.toString then
        return qctx.runPure (mkAppC ctor #[← sub (u.getArg 0)])
    mkDbErr u s!"unsupported row projection `.{stxSnippet (u.getArg 2)}` inside SQL query expression"
  else if k == ``qedIdent then
    match (u.getArg 0).getId.eraseMacroScopes with
    | .str pfx s =>
        if pfx != .anonymous then
          if let some ctor := sqlUnaryMethod? s then
            return qctx.runPure (mkAppC ctor #[← sub (u.setArg 0 (mkIdentFrom (u.getArg 0) pfx))])
        mkDbErr u s!"unsupported identifier `{stxSnippet u}` inside SQL query expression"
    | _ => mkDbErr u s!"unsupported identifier `{stxSnippet u}` inside SQL query expression"
  else if let some (_, op) := sqlBinOps.find? (·.1 == k) then return qctx.runPure (mkSqlBinOpPure op (← sub (u.getArg 0)) (← sub (u.getArg 2)))
  else if k == ``qedNot then return qctx.runPure (mkAppC `Qed.Server.Db.SqlExpr.not #[← sub (u.getArg 1)])
  else if k == ``qedCmp then lowerRowSqlCmp qctx mentionsScope lowerVal sub lowerSide u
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
  else if k == ``qedCall then lowerRowSqlMethod qctx mentionsScope lowerVal sub u
  else mkDbErr u s!"unsupported expression `{stxSnippet u}` in SQL `where`/`set`/`having` clause (use row columns, comparisons, `and`/`or`/`not`, `any m in tbl:`, `in`, arithmetic, `.length`, `.toLower()`, `.toUpper()`, `.startsWith`, `.contains`, `.like`, `.ilike`, `xs.contains(r.col)`, or bound variables)"

def lowerRowSqlExpr (lowerValWithLocals : Array String → Syntax → CommandElabM Term) (dbInfo : DatabaseInfo)
    (scopes : Array (String × DbTableInfo × String)) (stx : Syntax) : CommandElabM Term := do
  lowerRowSqlExprGo (← Lang.getPureQuotCtxCmd) lowerValWithLocals dbInfo scopes stx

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
    let predT ← match snapTyId? with
      | some sTy =>
          let snapId := mkIdent `_dbSnap
          let bVal ← lowerValWithLocals #[rName, "_dbSnap"] (rewriteSnapTables snapId (dbInfo.tables.map (·.tableName)) body)
          pure <| qctx.runPure `(fun ($snapId:ident : $sTy) ($rId:ident : $rowTyId) => ($bVal : Bool))
      | none => pure <| qctx.runPure `(fun ($rId:ident : $rowTyId) => ($(← lowerValWithLocals #[rName] body) : Bool))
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
  isLeft     : Bool := false
  rightPred? : Option Syntax := none
  fromTbl?   : Option Syntax := none
  onCol?     : Option Syntax := none

private structure DbChainMods where
  wheres     : Array Syntax := #[]
  orderBy?   : Option Syntax := none
  limit?     : Option Syntax := none
  offset?    : Option Syntax := none
  columns?   : Option Syntax := none
  groupBy?   : Option Syntax := none
  distinct?  : Option Syntax := none
  having?    : Option Syntax := none
  forUpdate? : Option (Syntax × Name) := none
  joins      : Array DbJoinMod := #[]

@[noinline] private def lowerOptNat (qctx : PureQuotCtx) (lowerVal : Syntax → CommandElabM Term) (s? : Option Syntax) : CommandElabM Term :=
  match s? with
  | none => pure (mkCIdent `Option.none)
  | some s => do let v ← lowerVal s; pure <| qctx.runPure do mkOptTerm (some (← `(($v : Nat))))

@[noinline] private def parseQueryWindow (qctx : PureQuotCtx) (tbl : DbTableInfo) (lowerVal : Syntax → CommandElabM Term)
    (mods : DbChainMods) (isOne : Bool := false) : CommandElabM (Term × Term × Term) := do
  let ordT ← parseOrderByArg qctx tbl mods.orderBy?
  if isOne then return (ordT, qctx.runPure (mkOptTerm (some (Syntax.mkNumLit "1"))), mkCIdent `Option.none)
  return (ordT, ← lowerOptNat qctx lowerVal mods.limit?, ← lowerOptNat qctx lowerVal mods.offset?)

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
    (allowDistinct allowHaving allowForUpdate : Bool := false) : CommandElabM Unit := do
  if !allowOrder && c.mods.orderBy?.isSome then mkDbErr c.stx s!"`.orderBy(...)` is not supported on `{c.qualName}.{c.opName}`"
  if !allowLimit && (c.mods.limit?.isSome || c.mods.offset?.isSome) then mkDbErr c.stx s!"`.limit(...)`/`.offset(...)` is not supported on `{c.qualName}.{c.opName}`"
  if !allowCols && c.mods.columns?.isSome then mkDbErr c.stx s!"`.columns(...)` is only supported on `.select()`, `.findOne()`, and `.distinct().count()`"
  if !allowJoin && !c.mods.joins.isEmpty then mkDbErr c.stx s!"`.join(...)`/`.leftJoin(...)` is only supported on `.select()` and `.findOne()`"
  if !allowGroup && c.mods.groupBy?.isSome then mkDbErr c.stx s!"`.groupBy(...)` is only supported on `.count()`, `.sum(...)`, `.min(...)`, and `.max(...)`"
  if !allowDistinct && c.mods.distinct?.isSome then mkDbErr c.mods.distinct?.get! s!"`.distinct()` is only supported on `.select()`, `.selectMeta()`, and `.columns(...).distinct().count()`"
  if !allowHaving && c.mods.having?.isSome then mkDbErr c.mods.having?.get! s!"`.having(...)` is only supported after `.groupBy(...)`"
  if !allowForUpdate && c.mods.forUpdate?.isSome then mkDbErr c.mods.forUpdate?.get!.1 s!"`.forUpdate(...)` is only supported on `.select()`, `.findOne()`, `.selectMeta()`, and `.findOneMeta()`"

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
  rejectExtraMods c true (!isOne) (!isMeta) false false (allowDistinct := !isOne) (allowForUpdate := true)
  let isDist := c.mods.distinct?.isSome
  if let some (fuRef, _) := c.mods.forUpdate? then
    unless c.inTx do
      mkDbErr fuRef "`.forUpdate(...)` can only be used inside a `db.transaction:` block (row locks are released immediately outside a transaction)"
    if isDist then
      mkDbErr fuRef "`.forUpdate(...)` cannot be combined with `.distinct()` (PostgreSQL forbids `SELECT DISTINCT ... FOR UPDATE`)"
  let distT : Term := c.q (pure (quote isDist))
  let forUpdT : Term := c.q (mkOptTerm (c.mods.forUpdate?.map fun (_, m) => mkCIdent m))
  let (ordT, limT, offT) ← parseQueryWindow c.qctx c.tbl c.lowerVal c.mods isOne
  let mkProjCall (sqlW pf colsT decT encT : Term) : Term := c.q do
    let qT ← mkAppC `Qed.Server.Db.SqlQuery.select #[c.tblSqlId, colsT, sqlW, ordT, limT, offT, distT, forUpdT]
    mkAppC (if isOne then `Qed.Server.Db.dbFindOneProj else `Qed.Server.Db.dbSelectProj) #[c.cfgId, qT, decT, pf, c.txOptT, encT, ← c.authTerm]
  if isMeta then
    unless c.tbl.hasMeta do
      mkDbErr c.stx s!"`{c.opName}` is only available on tables with both encrypted and non-encrypted columns (`{c.qualName}` can use `{if isOne then "findOne" else "select"}` directly)"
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
    let candColPols := c.tbl.colReadPolicies.filter fun cp => projNames.all (cp.cols.contains ·)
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
      let body ← mkDecodeRowBody pvalsId colDecs (← buildTupleVal (colDecs.map fun (id, _, _) => (⟨id.raw⟩ : Term)))
      return (← mkListTerm projColIdTs, ← `(fun ($pvalsId:ident : Qed.Server.Db.DbRow) => $body), ← mkListTerm projEncTs)
    return (mkProjCall sqlW pf colsT decFnT encT, false)
  if isDist && c.tbl.columns.any (·.encKey?.isSome) then
    mkDbErr c.mods.distinct?.get! s!"cannot use `.distinct()` on full rows of `{c.qualName}` because it has `encrypted(...)` columns; project non-encrypted columns with `.columns(...)` or `.selectMeta()` instead"
  let (predT, sqlW, _, isCross) ← c.parseWhere (needCross := c.tbl.hasCrossReadPolicy)
  let pf ← mkPolProof c isCross c.tbl.hasCrossReadPolicy predT c.readPolId c.readPolKind c.readPolHint
  return (c.q do
    let qT ← mkAppC `Qed.Server.Db.SqlQuery.select #[c.tblSqlId, c.allColsT, sqlW, ordT, limT, offT, distT, forUpdT]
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
        let ordTs ← Lang.mapCmd items fun (cs, ordName, isDesc) => do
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

private structure ResolvedJoinStep where
  isLeft    : Bool
  leftIdx   : Nat
  rightTbl  : DbTableInfo
  lColInfo  : DbColumnInfo
  rColInfo  : DbColumnInfo
  rPredT    : Term
  rSqlW     : Term
deriving Inhabited

private def tupleElemProj (pVar : Ident) (i total : Nat) : PureQuotM Term := do
  let rec go : Nat → Term → PureQuotM Term
    | 0, t => if i + 1 < total then `(($t).1) else pure t
    | n + 1, t => do go n (← `(($t).2))
  go i pVar

@[noinline] private def lowerDbJoin (c : DbCallCtx) (isOne : Bool) : CommandElabM (Term × Bool) := do
  rejectTerminalArgs c
  rejectExtraMods c true (!isOne) false true false
  if c.tbl.hasCrossReadPolicy || c.mods.wheres.any (stxAny (·.getKind == ``qedAnyIn)) then
    mkDbErr c.stx "cross-table `any ... in ...:` predicates/policies are not supported inside `.join(...)`/`.leftJoin(...)`; query the table directly with `any ... in ...:` in `.where(...)`"
  let (lPredT, lSqlW, _, _) ← c.parseWhere c.mods.wheres
  let (_, resolvedSteps) ← Lang.foldlCmd c.mods.joins (#[c.tbl], (#[] : Array ResolvedJoinStep)) fun (accTbls, steps) jm => do
    let lbl := if jm.isLeft then ".leftJoin(...)" else ".join(...)"
    let rStx := jm.targetStx; let uRt := unwrapParens1 rStx
    let rName ← if let some s := parseStrLitArg? rStx then pure s
      else if uRt.getKind == ``qedIdent then pure (uRt.getArg 0).getId.eraseMacroScopes.toString
      else mkDbErr rStx s!"`{lbl}` target table must be a table name (e.g. `{lbl.replace "..." "authors"}`)"
    let rightTbl ← findDbTable rStx c.dbInfo rName
    let rightWheres := jm.rightPred?.elim #[] (#[·])
    if rightTbl.hasCrossReadPolicy || rightWheres.any (stxAny (·.getKind == ``qedAnyIn)) then
      mkDbErr jm.ref s!"cross-table `any ... in ...:` predicates/policies are not supported inside `{lbl}`; query the table directly with `any ... in ...:` in `.where(...)`"
    let fromName? ← match jm.fromTbl? with
      | none => pure none
      | some fStx =>
          let uf := unwrapParens1 fStx
          if let some s := parseStrLitArg? fStx then pure (some s)
          else if uf.getKind == ``qedIdent then pure (some (uf.getArg 0).getId.eraseMacroScopes.toString)
          else mkDbErr fStx "`from` must be a preceding table name (e.g. `from = \"orders\"`)"
    let onCol? ← match jm.onCol? with
      | none => pure none
      | some o => match parseStrLitArg? o with | some s => pure (some s) | none => mkDbErr o "`on` must be a string column name"
    let candIndices : Array Nat ← match fromName? with
      | some fn =>
          let idxs := (Array.range accTbls.size).filter fun i => accTbls[i]!.tableName == fn
          if idxs.isEmpty then
            let avail := String.intercalate ", " (accTbls.toList.map fun t => s!"`{t.tableName}`")
            mkDbErr jm.fromTbl?.get! s!"`from = \"{fn}\"` does not match any preceding joined table ({avail})"
          pure idxs
      | none => pure (Array.range accTbls.size)
    let mut cands : Array (Nat × DbColumnInfo × DbColumnInfo) := #[]
    for i in candIndices do
      let prevTbl := accTbls[i]!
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
        let prevNames := String.intercalate ", " (candIndices.toList.map fun i => s!"`{accTbls[i]!.tableName}`")
        mkDbErr jm.ref s!"cannot `{lbl}` `{rightTbl.tableName}` with {prevNames}: no `references` foreign key links these tables"
      else
        let opts := String.intercalate ", " (cands.toList.map fun (i, lc, rc) => s!"`from = \"{accTbls[i]!.tableName}\", on = \"{lc.name}\"` ({accTbls[i]!.tableName}.{lc.name} = {rightTbl.tableName}.{rc.name})")
        mkDbErr jm.ref s!"ambiguous `{lbl}` target `{rightTbl.tableName}` (multiple foreign keys match: {opts}); disambiguate with `from = \"...\"` and/or `on = \"...\"`"
    let rRowTyId := mkIdentFrom c.stx rightTbl.rowTypeConst
    let (rPredT, rSqlW, _, _) ← c.parseWhere rightWheres false rightTbl rRowTyId
    return (accTbls.push rightTbl, steps.push { isLeft := jm.isLeft, leftIdx, rightTbl, lColInfo, rColInfo, rPredT, rSqlW })
  let (ordT, limT, offT) ← parseQueryWindow c.qctx c.tbl c.lowerVal c.mods isOne
  return (c.q do
    let total := 1 + resolvedSteps.size
    let stepTs ← Lang.mapPQ resolvedSteps fun st => do
      let (rTblSqlId, rAllColsT) ← mkTblSqlPartsPure st.rightTbl
      let kindC := mkCIdent (if st.isLeft then `Qed.Server.Db.SqlJoinKind.left else `Qed.Server.Db.SqlJoinKind.inner)
      mkAppC `Qed.Server.Db.SqlJoinStep.mk #[kindC, Syntax.mkNumLit (toString st.leftIdx), rTblSqlId, rAllColsT,
        ← mkSqlIdentTermPure st.lColInfo.name, ← mkSqlIdentTermPure st.rColInfo.name, st.rSqlW]
    let qT ← mkAppC `Qed.Server.Db.SqlQuery.joinSelect #[c.tblSqlId, c.allColsT, lSqlW, ← mkListTerm stepTs, ordT, limT, offT]
    -- Tuple type `Out`
    let elemTys ← do
      let baseTy : Term := c.rowTyId
      let restTys ← Lang.mapPQ resolvedSteps fun st => do
        let rt : Term := mkIdentFrom c.stx st.rightTbl.rowTypeConst
        if st.isLeft then `(Option $rt) else pure rt
      pure (#[baseTy] ++ restTys)
    let outTy ← buildProdTypePure elemTys
    -- Flat DbRow decoder & encRead offsets
    let allEntries : Array (Nat × DbTableInfo × Bool) :=
      #[(0, c.tbl, false)] ++ resolvedSteps.mapIdx fun i st => (i + 1, st.rightTbl, st.isLeft)
    let rVar := mkIdent `_jrow
    let (bindIds, decStmts, encTs, _) ← Lang.foldlPQ allEntries (#[], #[], #[], 0) fun (bIds, stmts, encs, off) (idx, tbl, isLeft) => do
      let bId := mkIdent (Name.mkSimple s!"_jr{idx}")
      let offLit := Syntax.mkNumLit (toString off); let endLit := Syntax.mkNumLit (toString (off + tbl.columns.size))
      let decFn := c.tid tbl `decodeRow
      let lbl := Syntax.mkStrLit (if isLeft then s!"leftJoin `{tbl.tableName}`: " else s!"join `{tbl.tableName}`: ")
      let sliceT ← `(($rVar).extract $offLit $endLit)
      let decCall ← if isLeft then mkAppC `Qed.Server.Db.decodeOptJoinSlice #[decFn, sliceT] else `($decFn $sliceT)
      let stmt ← `(($decCall).mapError fun _e => $lbl ++ _e)
      let tblEncs ← mkTblEncReadPure tbl off
      return (bIds.push bId, stmts.push stmt, encs ++ tblEncs, off + tbl.columns.size)
    let tupVal ← buildTupleValPure (bindIds.map fun id => (⟨id.raw⟩ : Term))
    let decodeT ← `(fun ($rVar:ident : Qed.Server.Db.DbRow) => do
      $[let $bindIds:ident ← $decStmts:term]*
      return $tupVal)
    let joinEncT ← mkListTerm encTs
    -- Runtime `check`, `RowPost`, and zero-tactic direct term `hCheckSound`
    let pVar := mkIdent `_jp
    let elem0 ← tupleElemProj pVar 0 total
    let chk0 ← `($(c.tid c.tbl `rowInvBool) $elem0 && $lPredT $elem0)
    let post0 ← `($(c.rowInvId) $elem0 ∧ $lPredT $elem0 = true)
    let snd0 ← mkAppC `Qed.Server.Db.joinBaseCheck_sound #[lPredT, c.tid c.tbl `rowInvBool_sound, elem0]
    let stepTriples ← Lang.mapIdxPQ resolvedSteps fun st idx => do
      let elemI ← tupleElemProj pVar (idx + 1) total
      let leftElem ← tupleElemProj pVar st.leftIdx total
      let leftIsOpt := if st.leftIdx == 0 then false else resolvedSteps[st.leftIdx - 1]!.isLeft
      let lF := mkIdentFrom c.stx (Name.mkSimple st.lColInfo.name)
      let rF := mkIdentFrom c.stx (Name.mkSimple st.rColInfo.name)
      let mkKeyEq (lv rv : Term) : PureQuotM Term := match st.lColInfo.isNullable, st.rColInfo.isNullable with
        | false, false => `(($lv).$lF == ($rv).$rF)
        | true,  false => `(($lv).$lF == Option.some (($rv).$rF))
        | false, true  => `(Option.some (($lv).$lF) == ($rv).$rF)
        | true,  true  => `((($lv).$lF).isSome && ($lv).$lF == ($rv).$rF)
      let mkFkOk (rv : Term) : PureQuotM Term :=
        if !leftIsOpt then mkKeyEq leftElem rv
        else do
          let lv := mkIdent `_jl
          let eqT ← mkKeyEq lv rv
          `(match $leftElem:term with | Option.none => false | Option.some $lv => $eqT)
      let rInvId := c.tid st.rightTbl `RowInv
      let rInvB := c.tid st.rightTbl `rowInvBool
      let rInvSnd := c.tid st.rightTbl `rowInvBool_sound
      let rTyId := mkIdentFrom c.stx st.rightTbl.rowTypeConst
      if !st.isLeft then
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
    -- Right-nested `And` chain of ReadPolicy proofs for every table
    let mkTblReadPf (tbl : DbTableInfo) (predT : Term) (kind hint : String) : PureQuotM Term := do
      let rv := mkIdent `r
      let rTy := mkIdentFrom c.stx tbl.rowTypeConst
      let invId := c.tid tbl `RowInv; let polId := c.tid tbl `ReadPolicy
      let tac ← mkDbProveTac #[invId, polId] kind c.opQual hint
      `(($tac : ∀ ($rv:ident : $rTy), $invId $rv → $predT $rv = true → $polId $(c.ctxId) $rv))
    let pf0 ← mkTblReadPf c.tbl lPredT c.readPolKind c.readPolHint
    let stepPfs ← Lang.mapPQ resolvedSteps fun st =>
      let clause := if st.isLeft then "`.leftJoin(..., p => ...)`" else "`.join(..., p => ...)`"
      mkTblReadPf st.rightTbl st.rPredT s!"read policy `{c.dbInfo.shortName}.{st.rightTbl.tableName}.read` (joined table)" (c.readPolHint st.rightTbl clause)
    let allPfs := #[pf0] ++ stepPfs
    let pfChain ← Lang.foldrPQ allPfs.pop allPfs.back! fun pf acc => mkAppC ``And.intro #[pf, acc]
    mkAppC (if isOne then `Qed.Server.Db.dbJoinFindOne else `Qed.Server.Db.dbJoinSelect)
      #[c.cfgId, qT, decodeT, checkFnT, rowPostT, hSoundT, pfChain, c.txOptT, joinEncT, ← c.authTerm], false)

@[noinline] private def parseConflictCols (c : DbCallCtx) (onArg? : Option Syntax) (reqTarget : Bool) : CommandElabM (Array DbColumnInfo) := do
  match onArg? with
  | some oStx =>
      let parsed ← parseColNameList c.tbl oStx s!"`{c.opName}` conflict target `on`/`conflict`" true (forbidEnc := true)
      if parsed.size == 1 && !(parsed[0]!.2.isPrimaryKey || parsed[0]!.2.isUnique) then
        mkDbErr parsed[0]!.1 s!"`{c.opName}` conflict column `{c.tbl.tableName}.{parsed[0]!.2.name}` must be `primary_key` or `unique`"
      return parsed.map Prod.snd
  | none =>
      if !reqTarget then return #[]
      let some pkCol := c.tbl.columns.find? (·.isPrimaryKey) | mkDbErr c.stx s!"`{c.qualName}.upsert` requires a `primary_key` column or explicit `on = \"<unique_col>\"`"
      if pkCol.encKey?.isSome then mkDbErr c.stx s!"cannot `{c.opName}` on encrypted column `{c.tbl.tableName}.{pkCol.name}`"
      return #[pkCol]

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
    | "where"    => return { mods with wheres    := mods.wheres.push (← onePos ".where(...)") }
    | "orderBy"  => return { mods with orderBy?  := ← setOnce mods.orderBy?  ".orderBy(...)"  (onePos ".orderBy(...)") }
    | "limit"    => return { mods with limit?    := ← setOnce mods.limit?    ".limit(...)"    (onePos ".limit(...)") }
    | "offset"   => return { mods with offset?   := ← setOnce mods.offset?   ".offset(...)"   (onePos ".offset(...)") }
    | "columns"  => return { mods with columns?  := ← setOnce mods.columns?  ".columns(...)"  (onePos ".columns(...)") }
    | "groupBy"  => return { mods with groupBy?  := ← setOnce mods.groupBy?  ".groupBy(...)"  (onePos ".groupBy(...)") }
    | "having"   => return { mods with having?   := ← setOnce mods.having?   ".having(...)"   (onePos ".having(...)") }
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
    | "join" | "leftJoin" =>
        let lbl := if name == "leftJoin" then ".leftJoin(...)" else ".join(...)"
        let (ps, ns) ← splitCallArgs lbl rawArgs (some ["on", "from"]) (errRef := ref)
        if ps.size < 1 || ps.size > 2 then mkDbErr ref s!"`{lbl}` expects `(table[, p => ...][, from = \"prevTable\"][, on = \"col\"])`"
        return { mods with joins := mods.joins.push {
          ref, targetStx := ps[0]!, isLeft := name == "leftJoin",
          rightPred? := ps[1]?, fromTbl? := findNamedArg? ns "from", onCol? := findNamedArg? ns "on" } }
    | _ => mkDbErr ref s!"unknown query chain modifier `.{name}(...)` before `.{opName}(...)` (expected `.where`, `.orderBy`, `.limit`, `.offset`, `.columns`, `.distinct`, `.forUpdate`, `.join`, `.leftJoin`, `.groupBy`, or `.having`)"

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
      if ["where", "orderBy", "limit", "offset", "columns", "groupBy", "distinct", "having", "forUpdate"].contains opName then
        mkDbErr termRef s!"incomplete database query ending in `.{opName}(...)`; add a terminal operation like `.select()`, `.findOne()`, `.count()`, `.sum(...)`, `.updateOne(...)`, or `.delete()`"
      if opName == "join" || opName == "leftJoin" then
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
          if !mods.joins.isEmpty then lowerDbJoin c (opName == "findOne")
          else lowerDbSelect c
      | "selectMeta" | "findOneMeta" => lowerDbSelect c
      | "count" =>
          if let some gStx := mods.groupBy? then lowerDbGroupAgg c gStx
          else lowerDbSelect c
      | "sum" | "min" | "max" =>
          if let some gStx := mods.groupBy? then lowerDbGroupAgg c gStx
          else lowerDbAgg c
      | "delete" | "insert" | "insertOrIgnore" | "upsert" => lowerDbWrite c
      | "insertMany" | "insertManyOrIgnore" => lowerDbInsertMany c
      | "update" | "updateOne" => lowerDbUpdate c
      | _ => mkDbErr stx s!"unknown database table method `{opName}` on `{c.qualName}` (expected `select`, `findOne`, `selectMeta`, `findOneMeta`, `count`, `sum`, `min`, `max`, `insert`, `insertOrIgnore`, `insertMany`, `insertManyOrIgnore`, `upsert`, `update`, `updateOne`, or `delete`)"
  | _ => mkDbErr stx s!"invalid database call; expected `<db>.<table>...<op>(...)` or `<db>.ensureSchema()`"

end QueryHelpers
end Qed.Server.Db
