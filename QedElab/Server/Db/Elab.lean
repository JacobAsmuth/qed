module
public import QedElab.Lang
public import QedElab.Verify.Core
public import QedElab.Schema.Registry
public import QedElab.Server.Registry
public import Qed.Server.Core
public import QedElab.Server.Syntax
public import Qed.Server.Db.Core
public import Qed.Server.Db.Runtime
public import QedElab.Server.Db.QueryLower

public section

namespace Qed.Server.Db

/-! ## `qedDbProve` Tactic -/

open Lean Meta Elab Tactic in
@[noinline] def elabQedDbProve : Tactic := fun stx => do
  let unfoldNames ← liftMetaM <| Qed.Verify.Core.mapMeta (stx.getArg 2).getSepArgs fun id => resolveGlobalConstNoOverload id
  let simpNames := Qed.Verify.Core.dbBaseSimpNames.push ``eq_self; let simprocs := #[``Qed.Verify.Core.qedReduceStringLength]
  let okOpaque ← Qed.Verify.Core.tryRestoreM false id do
    let g0 ← getMainGoal
    let g1 ← g0.withContext do
      let fvs ← Qed.Verify.Core.collectLCtxDecls fun ld =>
        let nm := ld.userName.eraseMacroScopes
        pure (if ld.isLet && (nm == `_insRow || nm == `_insRows) then some ld.fvarId else none)
      if fvs.isEmpty then pure g0 else g0.replaceTargetDefEq (← Meta.zetaDeltaFVars (← instantiateMVars (← g0.getType)) fvs)
    replaceMainGoal [g1]
    Qed.Verify.Core.solveWithUnfolds unfoldNames simpNames simprocs (simpCfg := { zetaDelta := false }) (harvestFacts := true) (scanLCtxValues := false) (clearErrorsOnFail := true)
  if okOpaque then return
  if !(← Qed.Verify.Core.solveWithUnfolds unfoldNames simpNames simprocs (harvestFacts := true)) then
    Qed.Diag.throwUnsolvedGoals
      m!"Database {(⟨stx.getArg 4⟩ : TSyntax `str).getString} failed in `{(⟨stx.getArg 5⟩ : TSyntax `str).getString}`:"
      m!"\n\nHint: {(⟨stx.getArg 6⟩ : TSyntax `str).getString}"
      (ref? := some stx) (stripPrefixes := ["_row", "_old", "_new", "r"]) (bulletPrefix := "  • must prove: ")
      (goals? := some [(← getUnsolvedGoals).headD (← getMainGoal)])

/-! ## `database` Block Surface Syntax -/

section DbParsers
open Lean Parser Qed.Lang

private def dbExpr : Parser := categoryParser `qedExpr 0
private def dbEp1 (k n : Name) (p : Parser) : Parser := node k (atomic (identEq n) >> p)

private def dbLocalEp : Parser := node `Qed.Server.Db.epLocal (atomic (symbol "local") >> optional (checkLineEq >> strLit))
private def dbEndpointSpec : Parser :=
  dbEp1 `Qed.Server.Db.epUrl `url qedEnvRef <|> dbEp1 `Qed.Server.Db.epPostgres `postgres qedEnvRef <|> dbLocalEp
private def dbMigrationSpec : Parser :=
  dbEp1 `Qed.Server.Db.epMigration `migrationUrl (dbLocalEp <|> qedEnvRef)

private def dbColMod : Parser :=
  node `Qed.Server.Db.modSimple (atomic (identEq `primaryKey <|> identEq `immutable <|> identEq `unique)) <|>
  node `Qed.Server.Db.modRefs (atomic (identEq `references) >> ident >> "(" >> ident >> ")" >>
    optional (checkLineEq >> identEq `onDelete >> (identEq `cascade <|> identEq `setNull <|> identEq `restrict)))

private def dbPolicyOp : Parser := node `Qed.Server.Db.policyOp
  (identEq `read <|> identEq `write <|> identEq `insert <|> identEq `update <|> identEq `delete <|> identEq `count <|> identEq `readMeta)
private def dbTransEdge : Parser := node `Qed.Server.Db.transEdge (sepBy1 (categoryParser `qedExpr 55) "->")
private def dbEncColTy : Parser := node `Qed.Server.Db.encColTy
  (atomic (identEq `encrypted >> checkNoWsBefore "" >> "(") >> withPosition (categoryParser `qedType 0) >> "," >> identEq `key >> "=" >> qedEnvRef >>
    optional ("," >> identEq `prevKeys >> "=" >> "[" >> sepBy qedEnvRef "," >> "]") >> ")" >> optional "?")
private def dbAssignItem : Parser := node `Qed.Server.Db.assignItem (ident >> "=" >> dbExpr)
private def dbFnParam : Parser := typedParam `Qed.Server.Db.dbFnParam
private def dbColStopKw : Parser := identEq `primaryKey <|> identEq `immutable <|> identEq `unique <|> identEq `references <|> symbol "where"
private def dbColTy : Parser := node `Qed.Server.Db.colTyApp (categoryParser `qedType 91 >> many (checkLineEq >> notFollowedBy dbColStopKw "column modifier" >> categoryParser `qedType 91))
private def dbPolicyExItem : Parser :=
  posNode `Qed.Server.Db.polExKv (atomic ((identEq `user <|> identEq `role <|> identEq `session <|> identEq `principal <|> identEq `ctx <|> identEq `row <|> identEq `old) >> "=") >> dbExpr) <|>
  posNode `Qed.Server.Db.polExDb (atomic (identEq `db >> ident >> "=") >> dbExpr)
private def dbIndexMethod : Parser := node `Qed.Server.Db.idxMethod (ident >> optional (checkNoWsBefore "" >> "(" >> ident >> ")"))

def dbTableClauseP : Parser := opaqueP (
  kwNode `Qed.Server.Db.tblPolicy `policy (
    node `Qed.Server.Db.tblColReadBody (atomic (identEq `read >> checkNoWsBefore "" >> "(") >> sepBy1 ident "," >> ")" >> optional (symbol "by" >> sepBy1 ident ",") >> kw "requires" >> sepBy1 dbExpr ",") <|>
    node `Qed.Server.Db.tblOpPolBody   (sepBy1 dbPolicyOp "," >> kw "requires" >> sepBy1 dbExpr ",")) <|>
  posNode `Qed.Server.Db.tblInv (atomic (identEq `invariant >> ident >> ":") >> (
    node `Qed.Server.Db.tblTransBody (atomic (identEq `transition) >> categoryParser `qedExpr 90 >> ":" >> sepBy1 dbTransEdge ",") <|>
    node `Qed.Server.Db.tblInvBody   (sepBy1 dbExpr ","))) <|>
  posNode `Qed.Server.Db.tblPrimaryKey (atomic (identEq `primaryKey >> "(") >> sepBy1 ident "," >> ")") <|>
  posNode `Qed.Server.Db.tblUnique (atomic (identEq `unique >> "(") >> sepBy1 dbExpr "," >> ")" >> optional (checkLineEq >> symbol "where" >> sepBy1 dbExpr ",")) <|>
  posNode `Qed.Server.Db.tblIndex (atomic (identEq `index >> "(") >> sepBy1 dbExpr "," >> ")" >>
    optional (checkLineEq >> notFollowedBy (symbol "where") "where" >> dbIndexMethod) >> optional (checkLineEq >> symbol "where" >> sepBy1 dbExpr ",")) <|>
  posNode `Qed.Server.Db.tblExample (atomic (symbol "example" <|> identEq `rejects) >> (
    node `Qed.Server.Db.tblTransEx (atomic (identEq `transition >> ident >> ":") >> categoryParser `qedExpr 55 >> "->" >> (sepBy1 (atomic dbAssignItem) "," <|> dbExpr)) <|>
    node `Qed.Server.Db.tblPolEx   (atomic (dbPolicyOp >> ident >> ":") >> qedInlineOrIndent "policy example clauses" dbPolicyExItem) <|>
    node `Qed.Server.Db.tblRowEx   (atomic ident >> optional (symbol "from" >> ident) >> ":" >> qedInlineOrIndent "table example fields" dbAssignItem))) <|>
  posNode `Qed.Server.Db.tblCol (notFollowedBy (identEq `policy <|> identEq `index <|> atomic (identEq `primaryKey >> "(") <|> atomic (identEq `unique >> "(") <|> identEq `invariant <|> symbol "example" <|> identEq `rejects) "column" >>
    ident >> ":" >> (dbEncColTy <|> dbColTy) >> many (checkLineEq >> dbColMod) >> optional (checkLineEq >> symbol "where" >> sepBy1 dbExpr ",")))

private def dbManagedSubClause : Parser :=
  posNode `Qed.Server.Db.managedPreviewEphemeral (atomic (identEq `preview >> identEq `ephemeral)) <|>
  posNode `Qed.Server.Db.managedEnvOverride (atomic (deployEnvName >> notFollowedBy (identEq `ephemeral) "ephemeral") >> dbEndpointSpec)

def dbClauseP : Parser := opaqueP (
  posNode `Qed.Server.Db.dbManaged (atomic (identEq `managed >> identEq `postgres) >> optional (indentedBlock "indented `managed postgres:` clauses" dbManagedSubClause)) <|>
  posNode `Qed.Server.Db.dbEpClause (optional (atomic deployEnvName) >> (dbMigrationSpec <|> dbEndpointSpec)) <|>
  kwNode `Qed.Server.Db.dbBackfill `backfill (ident >> identEq `set >> "{" >> sepBy1 dbAssignItem "," >> "}" >> optional (checkLineEq >> symbol "where" >> dbExpr)) <|>
  posNode `Qed.Server.Db.dbInv namedInvBody <|>
  posNode `Qed.Server.Db.dbFn (atomic (identEq `fn >> ident >> checkNoWsBefore "" >> "(") >> sepBy dbFnParam "," >> ")" >>
    optional ("->" >> identEq `Bool) >> ":" >> (checkLineEq "same-line `database` `fn` body" <|> checkColGt "indented `database` `fn` body") >> optional (symbol "return") >> dbExpr) <|>
  kwNode `Qed.Server.Db.dbTable `table (ident >> indentedBlock "indented `table` columns/policies" (categoryParser `dbTableClause 0)))

def databaseCmd : Parser := topBlockCmd `Qed.Server.Db.databaseCmd (identEq `database >> ident) "indented `database` clauses" (categoryParser `dbClause 0)
end DbParsers

/-! ## `database` Command Elaborator -/

open Qed.Lang

private structure ParsedCol where
  (ident : Lean.Ident) (colName : String) (tyTerm : Lean.Term) (sqlColType : SqlColType)
  (isNullable isNat isBytes isPrimaryKey isImmutable isUnique : Bool)
  (refs? : Option (Lean.Ident × Lean.Ident)) (onDelete : OnDeleteAction := .noAction)
  (enumVariants? : Option (Array String) := none) (encKey? : Option DbEncKeyInfo := none) (whereExprs : Array Lean.Syntax)

private structure ParsedColReadPolicy where
  (cols : Array Lean.Ident) (byCols : Array Lean.Ident := #[]) (exprs : Array Lean.Syntax)
private structure ParsedDbFn where
  (ident : Lean.Ident) (name : String) (params : Array (Lean.Ident × String × Lean.Term × SqlColType)) (bodyStx : Lean.Syntax)
private structure ParsedIndex where
  (ref : Lean.Syntax) (exprStxs : Array Lean.Syntax) (isUnique : Bool := false)
  (method? : Option (Lean.Ident × Option Lean.Ident) := none) (whereExprs : Array Lean.Syntax := #[])

private structure ParsedTable where
  (ident : Lean.Ident) (tableName : String) (cols : Array ParsedCol := #[]) (encSecrets : Array String := #[])
  (readPols insertPols updatePols deletePols countPols readMetaPols : Array Lean.Syntax := #[])
  (colReadPols : Array ParsedColReadPolicy := #[]) (singleInvs transInvs : Array Lean.Syntax := #[])
  (rawNamedInvs metaInvs : Array (Lean.Ident × Array Lean.Syntax) := #[])
  (examples otherExs : Array Lean.Syntax := #[]) (transChains : Array (Lean.Syntax × Array (Array Lean.Syntax)) := #[])
  (tablePrimaryKey : Array Lean.Ident := #[]) (indexes : Array ParsedIndex := #[])

private structure ElabPolRes where
  (cmd : Lean.TSyntax `command) (label : String := "") (isCross hasOld : Bool := false) (expEs : Array Lean.Syntax := #[]) (rlsEs : Array Lean.Syntax := #[])

private structure RlsRenderCtx where
  (tblName : String) (colNames : Array String) (forRls : Bool) (triggerMode inOld : Bool := false)
  (tables : Array ParsedTable := #[]) (subAliases : Array (String × Array String) := #[])
  (fnParams : Array (String × String) := #[]) (definerFns : Array (String × String × Nat) := #[]) (dbShort : String := "")

private structure TableRlsGraphNode where
  (tableName : String) (ident : Lean.Ident) (rlsReadSql : String)
  (readRefs insertRefs updateRefs deleteRefs : Array String) (triggerRefs : Array String := #[])

private structure ParsedDbState where
  (primaryEp? : Option (Lean.Term × Qed.Cloud.DbEnvSpec) := none)
  (envSlots : Qed.Cloud.EnvMap (Option (Lean.Term × Qed.Cloud.DbEnvSpec)) := Qed.Cloud.EnvMap.ofDefault none)
  (primaryMigEp? : Option Lean.Term := none)
  (migEnvSlots : Qed.Cloud.EnvMap (Option Lean.Term) := Qed.Cloud.EnvMap.ofDefault none)
  (isManaged hasExplicitEnv hasExplicitMigEnv : Bool := false) (secrets : Array String := #[])
  (tables : Array ParsedTable := #[]) (fns : Array ParsedDbFn := #[])
  (backfillClauses : Array Lean.Syntax := #[]) (invs : Array (Lean.Ident × Array Lean.Syntax) := #[])

section DbElabImpl
open Lean Elab Command

private def optSep1 (opt : Syntax) : Array Syntax := if opt.getNumArgs == 2 then (opt.getArg 1).getSepArgs else #[]
private def mkStrListPure (xs : Array String) : PureQuotM Term := mkListTerm (xs.map (Syntax.mkStrLit · : String → Term))
private def mkSqlIdListPure (xs : Array String) : PureQuotM Term := do mkListTerm (← Lang.mapPQ xs mkSqlIdentTermPure)

@[noinline] private def parseEndpointSpec (qctx : PureQuotCtx) (defaultLocalName : String) (stx : Syntax)
    (pinEnv? : Option Qed.Cloud.DeployEnv := none) : CommandElabM (Term × Array String × Qed.Cloud.DbEnvSpec) := do
  let scope : Qed.Cloud.SecretScope := pinEnv?.elim .envScoped .pinned
  let mkEp (ctor : Name) (args : Array Term) := qctx.runPure (mkAppC ctor args)
  match stx.getKind with
  | `Qed.Server.Db.epUrl | `Qed.Server.Db.epPostgres =>
      let isPg := stx.getKind == `Qed.Server.Db.epPostgres
      let er ← parseQedEnvRef "database" (stx.getArg 1); let ref : Qed.Cloud.SecretRef := { envVar := er.envKey, scope }
      return (mkEp (if isPg then `Qed.Server.Db.DbEndpoint.postgresEnv else `Qed.Server.Db.DbEndpoint.urlEnv) #[quote er.envKey],
        if er.isSecret then #[er.envKey] else #[], if isPg then .byoPostgres ref else .byoUrl ref)
  | `Qed.Server.Db.epLocal =>
      let optName := stx.getArg 1
      let nm := if optName.getNumArgs == 1 then (⟨optName.getArg 0⟩ : TSyntax `str).getString else defaultLocalName
      return (mkEp `Qed.Server.Db.DbEndpoint.localPostgres #[Syntax.mkStrLit nm], #[], .localPostgres nm)
  | _ => mkDbErr stx "unexpected database endpoint specification"

@[noinline] private def parseMigrationEndpointSpec (qctx : PureQuotCtx) (defaultLocalName : String) (stx : Syntax) : CommandElabM Term := do
  let inner := if stx.getKind == `Qed.Server.Db.epMigration then stx.getArg 1 else stx
  if inner.getKind == `Qed.Server.Db.epLocal then
    let optName := inner.getArg 1
    let nm := if optName.getNumArgs == 1 then (⟨optName.getArg 0⟩ : TSyntax `str).getString else defaultLocalName
    return qctx.runPure (mkAppC `Qed.Server.Db.DbEndpoint.localPostgres #[Syntax.mkStrLit nm])
  let er ← parseQedEnvRef "database" inner
  return qctx.runPure (mkAppC `Qed.Server.Db.DbEndpoint.urlEnv #[quote er.envKey])

@[noinline] private def unwrapFieldTypeNameAux : Nat → Expr → MetaM Name
  | 0, e => pure (e.constName?.getD .anonymous)
  | fuel + 1, e => do
      let e' ← Meta.whnf e
      if e'.isAppOfArity ``Qed.Field 2 || e'.isAppOfArity ``Option 1 || e'.isAppOfArity ``Array 1 then unwrapFieldTypeNameAux fuel e'.getAppArgs[0]!
      else pure (e'.constName?.getD .anonymous)

private def inferScalarSqlType (base : Name) (vectorDim? : Option Nat) : SqlColType × Bool × Bool :=
  match base, vectorDim? with
  | `Qed.Vector, some d => (.vector d, false, false)
  | `Nat, _ | `Duration, _ | `Qed.Duration, _ => (.int, true, false) | `Int, _ => (.int, false, false) | `Bool, _ => (.bool, false, false)
  | `Float, _ => (.float, false, false) | `Bytes, _ | `ByteArray, _ => (.bytes, false, true)
  | `Timestamp, _ | `Qed.Timestamp, _ => (.timestamptz, false, false)
  | `Uuid, _ | `Qed.Uuid, _ => (.uuid, false, false) | `Json, _ | `Qed.Json, _ => (.jsonb, false, false)
  | _, _ => (.text, false, false)

@[noinline] private def inferSqlColType (pty : LoweredQedType) : CommandElabM (SqlColType × Bool × Bool × Bool) := do
  let mut base := pty.baseName
  if !#[`Nat, `Int, `Bool, `Float, `Bytes, `ByteArray, `String, `Date, `Duration, `Qed.Duration, `Timestamp, `Qed.Timestamp, `Uuid, `Qed.Uuid, `Json, `Qed.Json, `Qed.Vector].contains base then
    if let some r ← liftTermElabM (try pure (some (← unwrapFieldTypeNameAux 64 (← Term.elabType (pty.innerOpt?.getD pty.term)))) catch _ => pure none) then base := r
  if pty.mods.any (· == .array) then
    return (.array (inferScalarSqlType base pty.vectorDim?).1, pty.isOption, false, false)
  let (sqlTy, isN, isB) := inferScalarSqlType base pty.vectorDim?
  pure (sqlTy, pty.isOption, isN, isB)

private def exprHasAnyIn (stx : Syntax) : Bool := stxAny isAnyInNode stx

@[noinline] private def validateCrossTableAnyInAux (tables : Array ParsedTable) : Nat → Syntax → CommandElabM Unit
  | 0, stx => mkDbErr stx "cross-table predicate nesting depth limit exceeded"
  | fuel + 1, stx => do
      if isAnyInNode stx then
        unless (stx.getArg 1).isIdent do mkDbErr (stx.getArg 1) "cross-table `any <alias> in <table>:` expects a plain table alias identifier"
        let aliasId : Ident := ⟨stx.getArg 1⟩; let aliasStr := stxIdStr aliasId
        unless isSafeSqlIdent aliasStr do mkDbErr aliasId s!"invalid SQL alias `{aliasStr}` in `any {aliasStr} in ...`"
        let tgt := unwrapParens1 (stx.getArg 3)
        unless tgt.getKind == ``qedIdent do mkDbErr tgt "cross-table `any <alias> in <table>:` expects a sibling table name from the same `database`"
        let tblName := stxIdStr (tgt.getArg 0)
        let some subTbl := tables.find? (·.tableName == tblName) | mkDbErr tgt s!"unknown table `{tblName}` in cross-table `any {aliasStr} in {tblName}:`"
        let body := stx.getArg 5
        Lang.foldlCmd subTbl.cols () fun _ col => do
          if col.encKey?.isSome && stxAny (fun s => match extractDottedChain? s with | some [a, c] => a == aliasStr && c == col.colName | _ => false) body then
            mkDbErr body s!"cannot reference encrypted column `{tblName}.{col.colName}` inside cross-table `any {aliasStr} in {tblName}:` predicate"
        validateCrossTableAnyInAux tables fuel body
      else Lang.foldlCmd stx.getArgs () fun _ ch => validateCrossTableAnyInAux tables fuel ch

private def validateCrossTableAnyIn (tables : Array ParsedTable) (stx : Syntax) : CommandElabM Unit :=
  validateCrossTableAnyInAux tables 512 stx

@[noinline] private def lowerDbExprCore (qctx : PureQuotCtx) (colNames : Array String) (rowVar : Ident)
    (oldVar? ctxVar? : Option Ident) (onOld? : Option (Bool → Syntax → CommandElabM Term))
    (asProp : Bool) (stx : Syntax) (tables : Array ParsedTable := #[]) (snapVar? : Option Ident := none)
    (initLocals : Array String := #[]) (allowRow : Bool := true) : CommandElabM Term := do
  let hooks : LowerHooks (ReaderT (Array String) CommandElabM) := { LowerHooks.mkDefault (fun ref msg => liftM (mkDbErr ref msg)) with
    lowerIdent := fun ref id mode => do
      let locals ← read; let comps := id.getId.eraseMacroScopes.components
      let t : Term ← match comps with
        | [] => mkDbErr ref "empty identifier in database predicate"
        | root :: rest =>
            let rs := root.toString
            if rest.isEmpty && (rs == "true" || rs == "false" || rs == "none") then
              pure (mkCIdent (if rs == "none" then `Option.none else if mode == .propInv then (if rs == "true" then ``True else ``False) else (if rs == "true" then ``Bool.true else ``Bool.false)))
            else if locals.contains rs then pure (qctx.runPure (foldProjTermsPure ref ⟨mkIdentFrom ref root⟩ rest))
            else if rs == "row" then
              if !allowRow then mkDbErr ref "`row` is not in scope inside `database` `fn` (pass needed row fields as parameters)"
              pure (qctx.runPure (foldProjTermsPure ref ⟨rowVar.raw⟩ rest))
            else if rs == "old" && !rest.isEmpty && oldVar?.isSome then pure (qctx.runPure (foldProjTermsPure ref ⟨oldVar?.get!.raw⟩ rest))
            else if rs == "ctx" then
              let some cv := ctxVar? | mkDbErr ref "`ctx` is only in scope inside `policy ... requires ...` and `database` `fn`"
              pure (qctx.runPure (foldProjTermsPure ref ⟨cv.raw⟩ rest))
            else if allowRow && colNames.contains rs then pure (qctx.runPure do foldProjTermsPure ref (← `($rowVar.$(mkIdentFrom ref root))) rest)
            else if rest.isEmpty && snapVar?.isSome && tables.any (·.tableName == rs) then pure (qctx.runPure `($(snapVar?.get!).$(mkIdentFrom ref root)))
            else pure ⟨id.raw⟩
      return if mode == .propInv && comps != [`true] && comps != [`false] then qctx.runPure `(qedAsProp($t)) else t
    lowerProj := fun _ base field mode => pure (qctx.runPure do let t ← mkProjTermPure base field; if mode == .propInv then `(qedAsProp($t)) else pure t)
    lowerIndex := fun ref _ _ _ => mkDbErr ref "indexing is not supported in database predicates"
    lowerCall := fun ref callee rawArgs mode go => do
      if callee.getKind == ``qedIdent then
        let nm := (callee.getArg 0).getId.eraseMacroScopes
        if nm == `old || nm == `some then
          if rawArgs.size != 1 || rawArgs[0]!.getKind != ``qedCallArgPos then mkDbErr ref s!"`{nm}(...)` expects a single argument"
          let arg := rawArgs[0]!.getArg 0
          if nm == `old then
            let some fn := onOld? | mkDbErr ref "`old(...)` is only allowed inside two-state table `invariant` and `policy update` clauses"
            return some (← liftM <| fn (mode == .propInv) arg)
          else return some (qctx.runPure (mkAppC `Option.some #[← go .val arg]))
      return none
    withLocals := fun names k => withReader (· ++ names) k }
  (lowerQedExpr hooks (if asProp then .propInv else .val) stx).run initLocals

@[noinline] private def lowerDbExpr (qctx : PureQuotCtx) (colNames : Array String) (rowVar : Ident)
    (oldVar? ctxVar? : Option Ident) (asProp : Bool) (stx : Syntax)
    (tables : Array ParsedTable := #[]) (snapVar? : Option Ident := none)
    (initLocals : Array String := #[]) (allowRow : Bool := true) : CommandElabM Term :=
  let onOld? := oldVar?.map fun ov isP arg =>
    lowerDbExprCore qctx colNames ov none ctxVar? none isP arg tables snapVar? initLocals allowRow
  lowerDbExprCore qctx colNames rowVar oldVar? ctxVar? onOld? asProp stx tables snapVar? initLocals allowRow

private def quoteSqlLit (s : String) : String := "'" ++ s.replace "'" "''" ++ "'"
private def extractStrLitNoNul? (s : Syntax) : Option String :=
  let u := unwrapParens1 s
  if u.getKind == ``qedLitStr then let raw := (⟨u.getArg 0⟩ : TSyntax `str).getString; if raw.any (· == '\x00') then none else some raw else none
private def renderPrincipalCallLit? (s : Syntax) : Option String :=
  let u := unwrapParens1 s
  if u.getKind == ``qedCall && (u.getArg 0).getKind == ``qedDotIdent then
    let tag := stxIdStr ((u.getArg 0).getArg 1); let args := (u.getArg 2).getSepArgs
    if (tag == "user" || tag == "system") && args.size == 1 && args[0]!.getKind == ``qedCallArgPos then
      (extractStrLitNoNul? (args[0]!.getArg 0)).map fun raw => quoteSqlLit s!"{tag}:{raw}"
    else none
  else none
private def renderSqlLit? (s : Syntax) : Option String :=
  let u := unwrapParens1 s; let uk := u.getKind
  if uk == ``qedLitNum then some (toString (⟨u.getArg 0⟩ : TSyntax `num).getNat)
  else if uk == ``qedLitDur then (parseDurationLitMs? u).toOption.map (fun (_, _, ms) => toString ms)
  else if uk == ``qedLitStr || uk == ``qedDotIdent then
    let raw := if uk == ``qedLitStr then (⟨u.getArg 0⟩ : TSyntax `str).getString else stxIdStr (u.getArg 1)
    if raw.any (· == '\x00') then none else some (quoteSqlLit raw)
  else renderPrincipalCallLit? u

private def claimsJsonbSql : String := "COALESCE(NULLIF(current_setting('qed.claims', true), ''), '{}')::jsonb"
private def userIdSql : String := "NULLIF(current_setting('qed.user_id', true), '')"
private def renderClaimExpr? (k : String) : Option String :=
  if k.any (· == '\x00') then none
  else if k == "verified" then some s!"COALESCE(({claimsJsonbSql} ->> 'verified'), ({claimsJsonbSql} ->> 'email_verified'))"
  else some s!"({claimsJsonbSql} ->> {quoteSqlLit k})"
private def isClaimSql (s : String) : Bool := Qed.Str.containsBytes s "current_setting('qed.claims', true)"
private def isUserIdSql (s : String) : Bool := s == userIdSql
private def isPrincipalSql (s : String) : Bool := s == "current_setting('qed.principal', true)"
private def mergeUnique (a b : Array String) : Array String := b.foldl pushUnique a
private def isAnonDot (s : Syntax) : Bool :=
  let u := unwrapParens1 s; u.getKind == ``qedDotIdent && (u.getArg 1).getId.eraseMacroScopes == `anonymous

private def rlsBinOp? (stx : Syntax) : Option (String × String × String) :=
  match stx.getKind with
  | ``qedAddOp => match (stx.getArg 1).getAtomVal with | "+" => some ("(", " + ", ")") | "-" => some ("(", " - ", ")") | _ => none
  | ``qedMulOp => if (stx.getArg 1).getAtomVal == "*" then some ("(", " * ", ")") else none
  | ``qedAnd => some ("(", " AND ", ")") | ``qedOr => some ("(", " OR ", ")") | ``qedCoalesce => some ("COALESCE(", ", ", ")")
  | _ => none
private def rlsStrMethods : Array (String × String × String × String) := #[
  ("startsWith", "STARTS_WITH(", ", ", ")"), ("contains", "(STRPOS(", ", ", ") > 0)"), ("ilike", "(", " ILIKE ", " ESCAPE '!')")]
private def rlsUnaryProj? : Name → Option String
  | `length => some "LENGTH" | `toLower => some "LOWER" | `toUpper => some "UPPER" | _ => none

private def rlsCtxChains : Array (List String × Bool × String) := #[
  (["true"], false, "TRUE"), (["false"], false, "FALSE"),
  (["ctx", "userId"], true, userIdSql),
  (["ctx", "principal"], true, "current_setting('qed.principal', true)"),
  (["ctx", "emailVerified"], true, s!"(({claimsJsonbSql} ->> 'email_verified') IS NOT DISTINCT FROM 'true')"),
  (["ctx", "isAuthenticated"], true, s!"({userIdSql} IS NOT NULL)")]

@[noinline] private def renderSqlPredCoreGo : Nat → RlsRenderCtx → Syntax → Option (String × Array String)
  | 0, _, _ => none
  | fuel + 1, rc, stx =>
      let recR := renderSqlPredCoreGo fuel rc; let k := stx.getKind
      if k == ``qedLitNum || k == ``qedLitDur || k == ``qedLitStr || k == ``qedDotIdent then (renderSqlLit? stx).map (·, #[])
      else if rc.forRls && isAnyInNode stx then do
        guard (stx.getArg 1).isIdent; let aliasStr := stxIdStr (stx.getArg 1); guard (isSafeSqlIdent aliasStr)
        let tgt := unwrapParens1 (stx.getArg 3); guard (tgt.getKind == ``qedIdent)
        let subTblName := stxIdStr (tgt.getArg 0); let subTbl ← rc.tables.find? (·.tableName == subTblName)
        let subCols := subTbl.cols.foldl (init := #[]) fun acc c => if c.encKey?.isNone then acc.push c.colName else acc
        let (bodySql, bodyRefs) ← renderSqlPredCoreGo fuel { rc with subAliases := rc.subAliases.push (aliasStr, subCols) } (stx.getArg 5)
        some (s!"EXISTS (SELECT 1 FROM \"public\".\"{subTblName}\" AS \"{aliasStr}\" WHERE {bodySql})", pushUnique bodyRefs subTblName)
      else if k == ``qedCall then
        let callArgs := (stx.getArg 2).getSepArgs
        if rc.triggerMode && extractDottedChain? (stx.getArg 0) == some ["old"] && callArgs.size == 1 && callArgs[0]!.getKind == ``qedCallArgPos then
          renderSqlPredCoreGo fuel { rc with inOld := true } (callArgs[0]!.getArg 0)
        else if let some inner := extractSomeCall? stx then recR inner
        else if let some lit := if rc.forRls then renderPrincipalCallLit? stx else none then some (lit, #[])
        else if let some defSql := (if rc.forRls && !rc.definerFns.isEmpty then
            let fnNm? := match extractDottedChain? (stx.getArg 0) with
              | some [nm] => some nm
              | some [pfx, nm] => if pfx == rc.dbShort || pfx == "db" then some nm else none
              | _ => none
            fnNm?.bind fun fnNm =>
              (rc.definerFns.find? fun (n, _, ar) => n == fnNm && callArgs.size == ar).bind fun (_, sqlN, _) => do
                let (argSqls, argRefs) ← callArgs.foldlM (init := ((#[] : Array String), (#[] : Array String))) fun (as, rs) a => do
                  guard (a.getKind == ``qedCallArgPos)
                  let aInner := a.getArg 0
                  if isNoneIdent? aInner then pure (as.push "NULL", rs)
                  else let (s, r) ← recR aInner; pure (as.push s, mergeUnique rs r)
                some (s!"\"public\".{quotePgIdent sqlN}({", ".intercalate argSqls.toList})", argRefs)
          else none) then some defSql
        else match matchMethodCall? stx with
          | none => none
          | some (recv, meth, args) =>
              if rc.forRls && extractDottedChain? recv == some ["ctx"] then
                if meth == "claim" && args.size == 1 && args[0]!.getKind == ``qedCallArgPos then
                  (extractStrLitNoNul? (args[0]!.getArg 0)).bind fun key => (renderClaimExpr? key).map (·, #[])
                else if meth == "hasClaim" && args.size == 2 && args[0]!.getKind == ``qedCallArgPos && args[1]!.getKind == ``qedCallArgPos then
                  (extractStrLitNoNul? (args[0]!.getArg 0)).bind fun key => (extractStrLitNoNul? (args[1]!.getArg 0)).bind fun val =>
                    (renderClaimExpr? key).map fun ce => (s!"({ce} IS NOT DISTINCT FROM {quoteSqlLit val})", #[])
                else none
              else if args.isEmpty && (meth == "toLower" || meth == "toUpper") then
                (recR recv).map fun (s, r) => ((if meth == "toLower" then "LOWER(" else "UPPER(") ++ s ++ ")", r)
              else if args.size == 1 && args[0]!.getKind == ``qedCallArgPos then
                let arg0 := args[0]!.getArg 0
                if let some (_, pre, mid, suf) := rlsStrMethods.find? (·.1 == meth) then
                  (recR recv).bind fun (s1, r1) => (recR arg0).map fun (s2, r2) => (pre ++ s1 ++ mid ++ s2 ++ suf, mergeUnique r1 r2)
                else if meth == "endsWith" then
                  (recR recv).bind fun (s1, r1) => (extractStrLitNoNul? arg0).map fun raw => (s!"({s1} LIKE {quoteSqlLit ("%" ++ escapeLikePattern raw)} ESCAPE '!')", r1)
                else none
              else none
      else if let some #[e] := unwrapParenElems? stx then
        (recR e).map fun (s, r) => ("(" ++ s ++ ")", r)
      else if k == ``qedIdent || k == ``qedProj then
        let qualCol (c : String) (forceOld : Bool := false) :=
          if rc.triggerMode then (if forceOld || rc.inOld then "OLD.\"" else "NEW.\"") ++ c ++ "\""
          else if rc.forRls then "\"" ++ rc.tblName ++ "\".\"" ++ c ++ "\"" else "\"" ++ c ++ "\""
        let revAl := rc.subAliases.reverse
        match matchRowColRef? (fun rv => rv == "row" || (rc.triggerMode && rv == "old") || revAl.any (·.1 == rv)) (rc.colNames.contains ·) stx with
        | some (al?, col, isLen) =>
            let base? : Option String := match al? with
              | none => some (qualCol col)
              | some al => if let some (_, alCols) := revAl.find? (·.1 == al) then if alCols.contains col then some ("\"" ++ al ++ "\".\"" ++ col ++ "\"") else none
                  else if (al == "row" || (rc.triggerMode && al == "old")) && rc.colNames.contains col then some (qualCol col (al == "old")) else none
            base?.map fun base => (if isLen then "LENGTH(" ++ base ++ ")" else base, #[])
        | none =>
            if let some (_, needRls, sql) := (extractDottedChain? stx).bind (fun ch => rlsCtxChains.find? (·.1 == ch)) then
              if !needRls || rc.forRls then some (sql, #[]) else none
            else if k == ``qedIdent then
              rc.fnParams.findSome? fun (pn, pSql) => if pn == stxIdStr (stx.getArg 0) then some (pSql, #[]) else none
            else if k == ``qedProj && (stx.getArg 2).isIdent then
              let pNm := (stx.getArg 2).getId.eraseMacroScopes
              if pNm == `val then recR (stx.getArg 0)
              else (rlsUnaryProj? pNm).bind fun fn => (recR (stx.getArg 0)).map fun (s, r) => (fn ++ "(" ++ s ++ ")", r)
            else none
      else if let some (pre, mid, suf) := rlsBinOp? stx then do
        let (s1, r1) ← recR (stx.getArg 0); let (s2, r2) ← recR (stx.getArg 2); return (pre ++ s1 ++ mid ++ s2 ++ suf, mergeUnique r1 r2)
      else if k == ``qedNeg || k == ``qedNot then (recR (stx.getArg 1)).map fun (s, r) => ((if k == ``qedNeg then "(-" else "(NOT ") ++ s ++ ")", r)
      else if k == ``qedCmp then do
        let links := (stx.getArg 1).getArgs; guard (!links.isEmpty)
        let (_, parts, refs) ← links.foldlM (init := (stx.getArg 0, (#[] : Array String), (#[] : Array String))) fun (lhs, parts, refs) lk => do
          let opStr := cmpOpKind (lk.getArg 0); let rhs := lk.getArg 1
          let (part, pRefs) ← do
            if (opStr == "==" || opStr == "!=") && (isNoneIdent? rhs || isNoneIdent? lhs) then
              let (eSql, eRefs) ← recR (if isNoneIdent? rhs then lhs else rhs)
              pure (if opStr == "!=" then s!"({eSql} IS NOT NULL)" else s!"({eSql} IS NULL)", eRefs)
            else if opStr == "in" || opStr == "not in" then
              let (l, lRefs) ← recR lhs; let (isPrin, isClaim) := (rc.forRls && isPrincipalSql l, rc.forRls && isClaimSql l)
              let uArr := unwrapParens1 rhs; guard (uArr.getKind == ``qedArrLit)
              let items ← (uArr.getArg 1).getSepArgs.foldlM (init := #[]) fun acc s =>
                (if isPrin && isAnonDot s then some "''" else if isClaim then renderSqlLit? ((extractSomeCall? s).getD s) else renderSqlLit? s).map acc.push
              let sql := if items.isEmpty then (if opStr == "in" then (if rc.forRls then "FALSE" else "0") else (if rc.forRls then "TRUE" else "1"))
                else if isClaim && opStr == "not in" then s!"({l} IS NULL OR {l} NOT IN ({String.intercalate ", " items.toList}))"
                else s!"({l} {if opStr == "in" then "IN" else "NOT IN"} ({String.intercalate ", " items.toList}))"
              pure (sql, lRefs)
            else
              let (_, op) ← matchSqlCmpOp? opStr
              let (l, lRefs, r, rRefs) ← do
                if rc.forRls && isAnonDot lhs then let (r0, rR) ← recR rhs; guard (isPrincipalSql r0); pure ("''", #[], r0, rR)
                else let (l0, lR) ← recR lhs; if rc.forRls && isPrincipalSql l0 && isAnonDot rhs then pure (l0, lR, "''", #[]) else let (r0, rR) ← recR rhs; pure (l0, lR, r0, rR)
              let sql := if rc.forRls && (isClaimSql l || isClaimSql r) && (opStr == "==" || opStr == "!=") then
                  if opStr == "==" then s!"({l} IS NOT DISTINCT FROM {r})" else s!"({l} IS DISTINCT FROM {r})"
                else if rc.forRls && (isUserIdSql l || isUserIdSql r) && opStr == "!=" then s!"({l} IS DISTINCT FROM {r})"
                else if rc.forRls then s!"({l} {op} {r})" else s!"{l} {op} {r}"
              pure (sql, mergeUnique lRefs rRefs)
          pure (rhs, parts.push part, mergeUnique refs pRefs)
        return (String.intercalate " AND " parts.toList, refs)
      else none

private def renderSqlPredCore? (rc : RlsRenderCtx) (stx : Syntax) : Option (String × Array String) :=
  renderSqlPredCoreGo 512 rc stx

@[noinline] private def renderSqlPreds (tblName : String) (colNames : Array String) (forRls : Bool)
    (tables : Array ParsedTable) (es : Array Syntax) : Array String :=
  let rc : RlsRenderCtx := { tblName, colNames, forRls, tables }
  es.filterMap fun e => (renderSqlPredCore? rc e).map Prod.fst

@[noinline] private def extractPlainByteBounds (colName : String) (isBytes : Bool) (acc : Nat × Option Nat) (stx : Syntax) : Nat × Option Nat :=
  let u := unwrapParens1 stx
  if u.getKind != ``qedCmp then acc else
  let metric? (s : Syntax) : Option (Nat × Nat) := match extractDottedChain? (unwrapParens1 s) with
    | some [c, m] | some ["row", c, m] =>
        if c != colName then none else if m == "utf8ByteSize" || (isBytes && (m == "size" || m == "length")) then some (1, 1)
        else if !isBytes && m == "length" then some (1, 4) else none
    | _ => none
  let litNat? (s : Syntax) : Option Nat := let v := unwrapParens1 s; if v.getKind == ``qedLitNum then some (⟨v.getArg 0⟩ : TSyntax `num).getNat else none
  let updMax (cur : Nat × Option Nat) (v : Nat) := (cur.1, some (cur.2.elim v (min · v)))
  let applyCmp (cur : Nat × Option Nat) (opStr : String) (m : Nat × Nat) (n : Nat) := match opStr with
    | "<=" => updMax cur (n * m.2) | "<" => updMax cur (if n > 0 then (n - 1) * m.2 else 0)
    | ">=" => (max cur.1 (n * m.1), cur.2) | ">" => (max cur.1 ((n + 1) * m.1), cur.2)
    | "==" => updMax (max cur.1 (n * m.1), cur.2) (n * m.2) | _ => cur
  let flipOp : String → String | "<=" => ">=" | "<" => ">" | ">=" => "<=" | ">" => "<" | s => s
  ((u.getArg 1).getArgs.foldl (init := (u.getArg 0, acc)) fun (lhs, cur) lk =>
    let opStr := cmpOpKind (lk.getArg 0); let rhs := lk.getArg 1
    let cur' := match metric? lhs, litNat? rhs, litNat? lhs, metric? rhs with
      | some m, some n, _, _ => applyCmp cur opStr m n | _, _, some n, some m => applyCmp cur (flipOp opStr) m n | _, _, _, _ => cur
    (rhs, cur')).2

@[noinline] private def renderEncryptedCheckSql (colName : String) (isBytes : Bool) (whereExprs : Array Syntax) : String :=
  let (minB, maxB?) := (whereExprs.flatMap splitAndStx).foldl (extractPlainByteBounds colName isBytes) (0, none)
  let minC := aeadBase64Len minB
  match maxB? with
  | some maxB => s!"{minC} <= LENGTH(\"{colName}\") AND LENGTH(\"{colName}\") <= {aeadBase64Len maxB}"
  | none => s!"{minC} <= LENGTH(\"{colName}\")"

@[noinline] private def parseColMods (tName colName : String) (isNullable isEnc : Bool) (mods : Array Syntax) :
    CommandElabM (Bool × Bool × Bool × Option (Ident × Ident) × OnDeleteAction) :=
  Lang.foldlCmd mods (false, false, false, none, OnDeleteAction.noAction) fun (isPk, isImm, isUniq, refs?, onDelete) m => do
    match m.getKind with
    | `Qed.Server.Db.modSimple => match (m.getArg 0).getId.eraseMacroScopes with
        | `primaryKey => if isEnc then mkDbErr m s!"encrypted column `{tName}.{colName}` cannot be `primaryKey`" else return (true, isImm, isUniq, refs?, onDelete)
        | `immutable => return (isPk, true, isUniq, refs?, onDelete)
        | `unique => if isEnc then mkDbErr m s!"encrypted column `{tName}.{colName}` cannot be `unique` (AES-256-GCM uses randomized nonces)" else return (isPk, isImm, true, refs?, onDelete)
        | _ => return (isPk, isImm, isUniq, refs?, onDelete)
    | `Qed.Server.Db.modRefs =>
        if isEnc then mkDbErr m s!"encrypted column `{tName}.{colName}` cannot use `references`"
        let odOpt := m.getArg 5
        let od ← if odOpt.getNumArgs == 2 then match (odOpt.getArg 1).getId.eraseMacroScopes with
            | `cascade => pure .cascade | `restrict => pure .restrict
            | `setNull => if !isNullable then mkDbErr (odOpt.getArg 1) s!"`onDelete setNull` on `{tName}.{colName}` requires a nullable column (`T?`)" else pure .setNull
            | other => mkDbErr (odOpt.getArg 1) s!"unknown `onDelete` action `{other}` (expected `cascade`, `setNull`, or `restrict`)"
          else pure onDelete
        return (isPk, isImm, isUniq, some (⟨m.getArg 1⟩, ⟨m.getArg 3⟩), od)
    | _ => return (isPk, isImm, isUniq, refs?, onDelete)

private def dbColModNames : List String := ["primaryKey", "immutable", "unique", "references", "where"]

@[noinline] private def probeLoweredTypeOk (stx : Syntax) (ctxLabel : String) : CommandElabM Bool := do
  let pty? ← try some <$> (liftMacroM <| lowerSrvType stx false ctxLabel) catch _ => pure none
  let some pty := pty? | return false
  Qed.Diag.probeTermElabOk do
    let _ ← Term.elabType pty.term
    Term.synthesizeSyntheticMVarsNoPostponing
    return true

@[noinline] private def parseTableColClause (qctx : PureQuotCtx) (tName : String) (existingCols : Array ParsedCol) (sc : Syntax) :
    CommandElabM (ParsedCol × Option String) := do
  let colId : Ident := ⟨sc.getArg 0⟩; let colName := stxIdStr colId
  if !isSafeSqlIdent colName then mkDbErr colId s!"invalid SQL column name `{colName}`"
  if existingCols.any (·.colName == colName) then mkDbErr colId s!"duplicate column `{colName}` in `table {tName}`"
  let tyStx := sc.getArg 2
  let (tyTerm, sqlColType, isNullable, isNat, isBytes, encKey?, enumVariants?, encSec?) ←
    if tyStx.getKind == `Qed.Server.Db.encColTy then
      let inner ← withRef (tyStx.getArg 2) <| liftMacroM <| lowerSrvType (tyStx.getArg 2) false s!"encrypted column `{colName}`"
      let isB := inner.baseName == `Bytes || inner.baseName == `ByteArray
      unless inner.baseName == `String || isB do mkDbErr (tyStx.getArg 2) s!"`encrypted(...)` column `{colName}` only supports `String` or `Bytes` inner types"
      let outerOpt := (tyStx.getArg 9).getNumArgs == 1; let isNull := inner.isOption || outerOpt
      let tyT := if outerOpt && !inner.isOption then qctx.runPure (mkAppC ``Option #[inner.term]) else inner.term
      let er ← parseQedEnvRef "database" (tyStx.getArg 6); let prevOpt := tyStx.getArg 7
      let prevKeys ← if prevOpt.getNumArgs == 6 then
          (·.toList.map fun pr => (pr.envKey, pr.default?)) <$> Lang.mapCmd (prevOpt.getArg 4).getSepArgs (parseQedEnvRef "database")
        else pure []
      pure (tyT, SqlColType.text, isNull, false, isB, some { keyEnv := er.envKey, fallback? := er.default?, isBytes := isB, prevKeys }, none,
        if er.isSecret then some er.envKey else none)
    else
      let rawTyStx ←
        if tyStx.getKind == `Qed.Server.Db.colTyApp then
          let head := tyStx.getArg 0; let extraArgs := (tyStx.getArg 1).getArgs
          let foldPrefix (n : Nat) := (extraArgs.extract 0 n).foldl (init := head) fun acc a => Syntax.node acc.getHeadInfo ``qedTypeApp #[acc, a]
          let fullStx := foldPrefix extraArgs.size
          if !extraArgs.isEmpty then
            let fullOk ← probeLoweredTypeOk fullStx s!"column `{colName}`"
            if !fullOk then
              for k in [0:extraArgs.size] do
                if ← probeLoweredTypeOk (foldPrefix k) s!"column `{colName}`" then
                  let badTok := extraArgs[k]!
                  let tokStr := if badTok.getKind == ``qedTypeAtom then (badTok.getArg 0).getId.eraseMacroScopes.toString
                    else (badTok.reprint.getD "").trimAscii.toString
                  let hint := if tokStr.toLower == "pk" then " (did you mean `primaryKey`?)" else Qed.Diag.didYouMean tokStr dbColModNames
                  mkDbErr badTok s!"unknown column modifier `{tokStr}` on `{tName}.{colName}`{hint} (valid modifiers: `primaryKey`, `immutable`, `unique`, `references <table>(<col>)`, `where <cond>`)"
          pure fullStx
        else pure tyStx
      let pty ← withRef tyStx <| liftMacroM <| lowerSrvType rawTyStx false s!"column `{colName}`"
      let (sqlTy, isNull, isN, isB) ← inferSqlColType pty
      pure (pty.term, sqlTy, isNull, isN, isB, none, (Qed.lookupUnitEnum? (← getEnv) (← getCurrNamespace) (← getOpenDecls) pty.baseName).map (·.variants), none)
  let (isPrimaryKey, isImmutable, isUnique, refs?, onDelete) ← parseColMods tName colName isNullable encKey?.isSome (sc.getArg 3).getArgs
  return ({ ident := colId, colName, tyTerm, sqlColType, isNullable, isNat, isBytes, isPrimaryKey, isImmutable, isUnique, refs?, onDelete, enumVariants?, encKey?, whereExprs := optSep1 (sc.getArg 4) }, encSec?)

@[noinline] private def applyTableSubClause (qctx : PureQuotCtx) (t : ParsedTable) (sc : Syntax) : CommandElabM ParsedTable := do
  match sc.getKind with
  | `Qed.Server.Db.tblCol =>
      let (col, encSec?) ← parseTableColClause qctx t.tableName t.cols sc
      return { t with cols := t.cols.push col, encSecrets := encSec?.elim t.encSecrets (pushUnique t.encSecrets ·) }
  | `Qed.Server.Db.tblPolicy =>
      let body := sc.getArg 1
      if body.getKind == `Qed.Server.Db.tblColReadBody then
        return { t with colReadPols := t.colReadPols.push { cols := (body.getArg 2).getSepArgs.map (⟨·⟩), byCols := (optSep1 (body.getArg 4)).map (⟨·⟩), exprs := (body.getArg 6).getSepArgs } }
      let es := (body.getArg 2).getSepArgs
      return (body.getArg 0).getSepArgs.foldl (init := t) fun acc opNode => match (opNode.getArg 0).getId.eraseMacroScopes with
        | `read => { acc with readPols := acc.readPols ++ es } | `insert => { acc with insertPols := acc.insertPols ++ es }
        | `update => { acc with updatePols := acc.updatePols ++ es } | `delete => { acc with deletePols := acc.deletePols ++ es }
        | `count => { acc with countPols := acc.countPols ++ es } | `readMeta => { acc with readMetaPols := acc.readMetaPols ++ es }
        | `write => { acc with insertPols := acc.insertPols ++ es, updatePols := acc.updatePols ++ es, deletePols := acc.deletePols ++ es } | _ => acc
  | `Qed.Server.Db.tblInv =>
      let body := sc.getArg 3
      if body.getKind == `Qed.Server.Db.tblTransBody then
        let chains := (body.getArg 3).getSepArgs.map fun ch => (ch.getArg 0).getSepArgs
        if chains.any (·.size < 2) then mkDbErr sc "`transition` invariant expects at least one `a -> b` transition arrow"
        return { t with transChains := t.transChains.push (body.getArg 1, chains) }
      return { t with rawNamedInvs := t.rawNamedInvs.push (⟨sc.getArg 1⟩, (body.getArg 0).getSepArgs) }
  | `Qed.Server.Db.tblPrimaryKey =>
      if !t.tablePrimaryKey.isEmpty then mkDbErr sc s!"duplicate `primaryKey (...)` in `table {t.tableName}`"
      return { t with tablePrimaryKey := (sc.getArg 2).getSepArgs.map (⟨·⟩) }
  | `Qed.Server.Db.tblUnique | `Qed.Server.Db.tblIndex =>
      let isUnique := sc.getKind == `Qed.Server.Db.tblUnique
      let meth? : Option (Ident × Option Ident) := if isUnique then none else
        let mOpt := sc.getArg 4
        if mOpt.getNumArgs == 1 then
          let mn := mOpt.getArg 0; let argOpt := mn.getArg 1
          some (⟨mn.getArg 0⟩, if argOpt.getNumArgs == 3 then some ⟨argOpt.getArg 1⟩ else none)
        else none
      return { t with indexes := t.indexes.push { ref := sc, exprStxs := (sc.getArg 2).getSepArgs, isUnique, method? := meth?, whereExprs := optSep1 (sc.getArg (if isUnique then 4 else 5)) } }
  | `Qed.Server.Db.tblExample =>
      let isRowPos := !(sc.getArg 0).isIdent && (sc.getArg 1).getKind == `Qed.Server.Db.tblRowEx
      return if isRowPos then { t with examples := t.examples.push sc } else { t with otherExs := t.otherExs.push sc }
  | _ => mkDbErr sc s!"unexpected clause in `table {t.tableName}`"

@[noinline] private def parseTableClause (qctx : PureQuotCtx) (dbName : Name) (existing : Array ParsedTable) (c : Syntax) : CommandElabM ParsedTable := do
  let tIdent : Ident := ⟨c.getArg 1⟩; let tName := stxIdStr tIdent
  if !isSafeSqlIdent tName then mkDbErr tIdent s!"invalid SQL table name `{tName}`"
  if existing.any (·.tableName == tName) then mkDbErr tIdent s!"duplicate `table {tName}` in `database {dbName}`"
  let t0 ← Lang.foldlCmd (c.getArg 3).getArgs { ident := tIdent, tableName := tName } (applyTableSubClause qctx)
  if t0.cols.isEmpty then mkDbErr tIdent s!"`table {tName}` must declare at least one column"
  let inlinePks := t0.cols.filter (·.isPrimaryKey)
  let t0 ← if !t0.tablePrimaryKey.isEmpty then do
      if !inlinePks.isEmpty then mkDbErr t0.tablePrimaryKey[0]! s!"`table {tName}` cannot combine column-level `primaryKey` with table-level `primaryKey (...)`"
      let pkNames ← Lang.foldlCmd t0.tablePrimaryKey (#[] : Array String) fun seen pkId => do
        let cn := stxIdStr pkId
        let some col := t0.cols.find? (·.colName == cn) | mkDbErr pkId s!"`primaryKey` on `table {tName}` references unknown column `{cn}`"
        if seen.contains cn then mkDbErr pkId s!"duplicate column `{cn}` in `primaryKey (...)` on `table {tName}`"
        if col.isNullable then mkDbErr pkId s!"nullable column `{tName}.{cn}` cannot be part of `primaryKey (...)`"
        if col.encKey?.isSome then mkDbErr pkId s!"encrypted column `{tName}.{cn}` cannot be part of `primaryKey (...)`"
        return seen.push cn
      pure { t0 with cols := t0.cols.map fun col => if pkNames.contains col.colName then { col with isPrimaryKey := true } else col }
    else do
      if let some pk1 := inlinePks[1]? then
        mkDbErr pk1.ident s!"`table {tName}` declares multiple column-level `primaryKey` modifiers; use table-level `primaryKey ({String.intercalate ", " (inlinePks.toList.map (·.colName))})` instead"
      pure t0
  let rowNames := (t0.cols.map (·.colName)).push "row"; let metaNames : Array String := #["metaColNames", "policies"]
  return t0.rawNamedInvs.foldl (init := t0) fun acc (invId, exprs) =>
    if exprs.all fun e => !Qed.Server.exprCallsOld e && !Qed.Server.exprMentionsAnyIdent rowNames e && Qed.Server.exprMentionsAnyIdent metaNames e then
      { acc with metaInvs := acc.metaInvs.push (invId, exprs) }
    else exprs.foldl (init := acc) fun a e => if Qed.Server.exprCallsOld e then { a with transInvs := a.transInvs.push e } else { a with singleInvs := a.singleInvs.push e }

private def optSqlStr (ps : Array String) : Term := quote (if ps.isEmpty then none else some (String.intercalate " AND " ps.toList))

@[noinline] private def mkSqlColTypeTermPure : SqlColType → PureQuotM Term
  | .text => pure (mkCIdent `Qed.Server.Db.SqlColType.text) | .int => pure (mkCIdent `Qed.Server.Db.SqlColType.int)
  | .bool => pure (mkCIdent `Qed.Server.Db.SqlColType.bool) | .bytes => pure (mkCIdent `Qed.Server.Db.SqlColType.bytes)
  | .float => pure (mkCIdent `Qed.Server.Db.SqlColType.float) | .timestamptz => pure (mkCIdent `Qed.Server.Db.SqlColType.timestamptz)
  | .uuid => pure (mkCIdent `Qed.Server.Db.SqlColType.uuid) | .jsonb => pure (mkCIdent `Qed.Server.Db.SqlColType.jsonb)
  | .array e => do mkAppC `Qed.Server.Db.SqlColType.array #[← mkSqlColTypeTermPure e]
  | .vector n => mkAppC `Qed.Server.Db.SqlColType.vector #[Syntax.mkNumLit (toString n)]

@[noinline] private def mkColSchemaTermPure (tableName : String) (colNames : Array String) (col : ParsedCol) : PureQuotM Term := do
  let refT ← match col.refs? with
    | some (rt, rc) => mkOptTermPure (some (← mkPairTerm (← mkSqlIdentTermPure (stxIdStr rt)) (← mkSqlIdentTermPure (stxIdStr rc))))
    | none => pure (mkCIdent `Option.none)
  let onDelT := mkCIdent <| match col.onDelete with
    | .noAction => `Qed.Server.Db.OnDeleteAction.noAction | .cascade => `Qed.Server.Db.OnDeleteAction.cascade
    | .setNull => `Qed.Server.Db.OnDeleteAction.setNull | .restrict => `Qed.Server.Db.OnDeleteAction.restrict
  let enumChk := match col.enumVariants? with
    | some vs => if vs.isEmpty then #[] else #["\"" ++ col.colName ++ "\" IN (" ++ String.intercalate ", " (vs.toList.map quoteSqlLit) ++ ")"] | none => #[]
  let chkParts := if col.encKey?.isSome then #[renderEncryptedCheckSql col.colName col.isBytes col.whereExprs]
    else (if col.isNat && !col.isNullable then #["\"" ++ col.colName ++ "\" >= 0"] else #[]) ++ enumChk ++ renderSqlPreds tableName colNames false #[] col.whereExprs
  mkAppC `Qed.Server.Db.ColumnSchema.mk #[← mkSqlIdentTermPure col.colName, ← mkSqlColTypeTermPure col.sqlColType,
    quote col.isNullable, quote col.isPrimaryKey, quote col.isUnique, quote col.isImmutable, refT, onDelT, optSqlStr chkParts]

@[noinline] private def renderRlsOpSql (rc : RlsRenderCtx) (opLabel : String) (es : Array Syntax) : CommandElabM (String × Array String) := do
  if es.isEmpty then return ("FALSE", #[])
  let (ps, refs) ← Lang.foldlCmd es (#[], #[]) fun (ps, refs) e => do
    match renderSqlPredCore? rc e with
    | some (s, r) => return (ps.push s, mergeUnique refs r)
    | none =>
        mkDbErr e <| s!"cannot compile `policy {opLabel}` on `{rc.tblName}` to PostgreSQL RLS SQL: unsupported expression `{e.prettyPrint}`\n\n" ++
          "PostgreSQL RLS fails closed (no silent `TRUE` fallback). Use SQL-renderable comparisons, `and`/`or`/`not`, `in`/`not in`, arithmetic (`+`, `-`, `*`), `.length`, `.toLower()`/`.toUpper()`, `.startsWith(...)`/`.contains(...)`/`.ilike(...)`, `ctx.userId`, `ctx.principal`, `ctx.claim(...)`, `ctx.hasClaim(...)`, `ctx.isAuthenticated`, `ctx.emailVerified`, or `any ... in ...:` / `database` `fn` helpers."
  return (String.intercalate " AND " ps.toList, refs)

private def exprMentionsCol (colName : String) (stx : Syntax) : Bool :=
  stxAny (fun s => match extractDottedChain? s with | some ("row" :: c :: _) | some (c :: _) => c == colName | _ => false) stx

@[noinline] private def parseIndexMethod (tName : String) (isUnique : Bool) (exprCount : Nat)
    (meth? : Option (Ident × Option Ident)) : CommandElabM IndexMethod := do
  let some (mId, arg?) := meth? | return .btree
  let mName := stxIdStr mId
  if isUnique && mName != "btree" then mkDbErr mId s!"`{mName}` index on `table {tName}` cannot be `unique`"
  match mName with
  | "btree" | "gin" | "trgm" =>
      if let some aId := arg? then mkDbErr aId s!"`{mName}` index does not accept a parameter `{aId.getId}`"
      return if mName == "btree" then .btree else if mName == "gin" then .gin else .trgm
  | "search" => match arg? with
      | none => return .search "english"
      | some aId => let l := stxIdStr aId; if !isSafeSqlIdent l then mkDbErr aId s!"invalid full-text search configuration `{l}`" else return .search l
  | "hnsw" | "ivfflat" =>
      if exprCount != 1 then mkDbErr mId s!"`{mName}` index on `table {tName}` must index a single vector column"
      let op ← match arg? with
        | none => pure "vector_cosine_ops"
        | some aId => match stxIdStr aId with
            | "cosine" => pure "vector_cosine_ops" | "l2" => pure "vector_l2_ops" | "ip" => pure "vector_ip_ops"
            | other => mkDbErr aId s!"unknown `{mName}` distance metric `{other}` (expected `cosine`, `l2`, or `ip`)"
      return if mName == "hnsw" then .hnsw op else .ivfflat op
  | other => mkDbErr mId s!"unknown index method `{other}` on `table {tName}` (expected `btree`, `gin`, `trgm`, `search`, `hnsw`, or `ivfflat`)"

@[noinline] private def resolveTableIndex (t : ParsedTable) (idx : ParsedIndex) : CommandElabM (IndexSchema × Option (Array String)) := do
  let colNames := t.cols.map (·.colName); let encCols := (t.cols.filter (·.encKey?.isSome)).map (·.colName)
  let rc : RlsRenderCtx := { tblName := t.tableName, colNames, forRls := false }
  let label := if idx.isUnique then "unique" else "index"
  let method ← parseIndexMethod t.tableName idx.isUnique idx.exprStxs.size idx.method?
  let checkNoEnc (e : Syntax) : CommandElabM Unit := do
    if exprHasAnyIn e then mkDbErr e s!"`{label}` on `table {t.tableName}` cannot contain cross-table `any ... in ...:` subqueries"
    if Qed.Server.exprCallsOld e then mkDbErr e s!"`{label}` on `table {t.tableName}` cannot reference `old(...)`"
    for ec in encCols do if exprMentionsCol ec e then mkDbErr e s!"cannot index encrypted column `{t.tableName}.{ec}` (AES-256-GCM uses randomized nonces)"
  let (exprSqls, pureCols?, _) ← Lang.foldlCmd idx.exprStxs ((#[] : Array String), some (#[] : Array String), (#[] : Array String)) fun (es, pc?, seen) e => do
    checkNoEnc e; let u := unwrapParens1 e
    let bareCol? := match extractDottedChain? u with | some [cn] => if colNames.contains cn then some cn else none | _ => none
    if u.getKind == ``qedIdent && bareCol?.isNone then mkDbErr e s!"{label} on `table {t.tableName}` references unknown column `{stxIdStr (u.getArg 0)}`"
    let some (sql, _) := renderSqlPredCore? rc e | mkDbErr e s!"unsupported expression `{e.prettyPrint}` in `{label}` on `table {t.tableName}`"
    let (pc'?, seen') ← match bareCol?, pc? with
      | some cn, some pcs =>
          if seen.contains cn then mkDbErr e s!"duplicate column `{cn}` in `{label}` on `table {t.tableName}`"
          if let some c := t.cols.find? (·.colName == cn) then
            if (method matches .search _ || method matches .trgm) && c.sqlColType != .text then
              mkDbErr e s!"`{if method matches .trgm then "trgm" else "search"}` index column `{t.tableName}.{cn}` must be a text (`String`) column"
            if (method matches .hnsw _ || method matches .ivfflat _) && !(c.sqlColType matches .vector _) then
              mkDbErr e s!"`{if method matches .hnsw _ then "hnsw" else "ivfflat"}` index column `{t.tableName}.{cn}` must be a `Vector(N)` column"
          pure (some (pcs.push cn), seen.push cn)
      | _, _ => pure (none, seen)
    return (es.push sql, pc'?, seen')
  let whereSqls ← Lang.mapCmd idx.whereExprs fun we => do
    checkNoEnc we
    let some (sql, _) := renderSqlPredCore? rc we | mkDbErr we s!"unsupported `where` predicate `{we.prettyPrint}` in `{label}` on `table {t.tableName}`"
    return sql
  let whereSql? := if whereSqls.isEmpty then none else some (String.intercalate " AND " whereSqls.toList)
  let pureIdents : List SqlIdent := match pureCols? with
    | some pcs => pcs.toList.filterMap fun cn => if h : isSafeSqlIdent cn then some ⟨cn, h⟩ else none | none => []
  return ({ exprs := exprSqls.toList, isUnique := idx.isUnique, method, whereSql?, pureCols := pureIdents }, if idx.isUnique && whereSql?.isNone then pureCols? else none)

@[noinline] private def mkIndexSchemaTermPure (idx : IndexSchema) : PureQuotM Term := do
  let methT : Term ← match idx.method with
    | .btree => pure (mkCIdent `Qed.Server.Db.IndexMethod.btree) | .gin => pure (mkCIdent `Qed.Server.Db.IndexMethod.gin) | .trgm => pure (mkCIdent `Qed.Server.Db.IndexMethod.trgm)
    | .search l => mkAppC `Qed.Server.Db.IndexMethod.search #[Syntax.mkStrLit l] | .hnsw op => mkAppC `Qed.Server.Db.IndexMethod.hnsw #[Syntax.mkStrLit op] | .ivfflat op => mkAppC `Qed.Server.Db.IndexMethod.ivfflat #[Syntax.mkStrLit op]
  mkAppC `Qed.Server.Db.IndexSchema.mk #[← mkStrListPure idx.exprs.toArray, quote idx.isUnique, methT, quote idx.whereSql?, ← mkSqlIdListPure (idx.pureCols.toArray.map (·.raw))]

private def combineOrSql (a b : String) : String :=
  if a == "TRUE" || b == "TRUE" then "TRUE" else if a == "FALSE" then b else if b == "FALSE" || a == b then a else s!"({a}) OR ({b})"

@[noinline] private def mkColTyListPure (xs : Array (String × SqlColType)) : PureQuotM Term := do
  mkListTerm (← Lang.mapPQ xs fun (cn, ty) => do mkPairTerm (← mkSqlIdentTermPure cn) (← mkSqlColTypeTermPure ty))

@[noinline] private def mkRlsNarrowTermPure (kindTag : UInt8) (byCols : Array (String × SqlColType))
    (sqlName : String) (cols : Array (String × SqlColType)) (whereSql : String) : PureQuotM Term := do
  let kindT : Term ← if kindTag == 0 then pure (mkCIdent `Qed.Server.Db.RlsNarrowKind.readMeta)
    else if kindTag == 2 then pure (mkCIdent `Qed.Server.Db.RlsNarrowKind.count)
    else mkAppC `Qed.Server.Db.RlsNarrowKind.colRead #[← mkColTyListPure byCols]
  mkAppC `Qed.Server.Db.RlsNarrowSchema.mk #[kindT, ← mkSqlIdentTermPure sqlName, ← mkColTyListPure cols, Syntax.mkStrLit whereSql]

@[noinline] private def mkTableSchemaCmd (qctx : PureQuotCtx) (dbShort : String) (twoRole : Bool) (t : ParsedTable) (tables : Array ParsedTable)
    (rowTypeName : Name) (colNames : Array String) (resolvedIdxs : Array IndexSchema)
    (definerFns : Array (String × String × Nat))
    (readPolsRls insertPolsRls updatePolsRls deletePolsRls countPolsRls readMetaPolsRls : Array Syntax)
    (colReadInfos : Array DbColReadPolicyInfo) (colReadPolsRls : Array (Array Syntax)) (updTwoState : Bool) :
    CommandElabM (TSyntax `command × Term × TableRlsGraphNode) := do
  let rc : RlsRenderCtx := { tblName := t.tableName, colNames, forRls := true, tables, definerFns, dbShort }
  let (rlsIns, insRefs) ← renderRlsOpSql rc "insert" insertPolsRls
  let (rlsUpd, updRefs, rlsUpdTrg?, trigRefs) ←
    if updTwoState && !updatePolsRls.isEmpty then do
      let (trgPred, tRefs) ← renderRlsOpSql { rc with triggerMode := true } "update" updatePolsRls; pure ("TRUE", #[], some trgPred, tRefs)
    else do let (uSql, uRefs) ← renderRlsOpSql rc "update" updatePolsRls; pure (uSql, uRefs, none, #[])
  let (rlsDel, delRefs) ← renderRlsOpSql rc "delete" deletePolsRls
  let addBr (acc : Array String × Array String) (s : String) (r : Array String) :=
    if s != "FALSE" then (pushUnique acc.1 s, mergeUnique acc.2 r) else acc
  let (readBranches, readRefs) ← do
    let acc0 ← if readPolsRls.isEmpty then pure (#[], #[]) else do let (s, r) ← renderRlsOpSql rc "read" readPolsRls; pure (addBr (#[], #[]) s r)
    let acc1 := if !updatePolsRls.isEmpty && !updTwoState then addBr acc0 rlsUpd updRefs else acc0
    pure (if !deletePolsRls.isEmpty then addBr acc1 rlsDel delRefs else acc1)
  let (rlsRead, finalReadRefs) :=
    if readBranches.isEmpty then ("FALSE", #[])
    else if readBranches.contains "TRUE" then ("TRUE", #[])
    else if readBranches.size == 1 then (readBranches[0]!, readRefs)
    else (String.intercalate " OR " (readBranches.toList.map fun b => "(" ++ b ++ ")"), readRefs)
  let requireTwoRoleNarrow (lbl sql : String) : CommandElabM Unit := do
    if !twoRole && sql != "FALSE" && sql != rlsRead then
      mkDbErr t.ident <| s!"narrow `policy {lbl}` on `table {t.tableName}` requires two-role `migrationUrl` (e.g. `migrationUrl secret(\"MIGRATION_DATABASE_URL\")` or `migrationUrl local`).\n\n" ++
        "Narrow `policy count`, `policy read(...)`, and `policy readMeta` are enforced via locked-down views and `SECURITY DEFINER` helpers instead of widening base-table `FOR SELECT` RLS."
  let colTys (ns : Array String) : Array (String × SqlColType) :=
    ns.filterMap fun cn => (t.cols.find? (·.colName == cn)).map fun c => (c.colName, c.sqlColType)
  let plainCols := (t.cols.filter (·.encKey?.isNone)).map fun c => (c.colName, c.sqlColType)
  let plainNames := plainCols.map Prod.fst
  let colSqls ← Lang.mapCmd (colReadInfos.zip colReadPolsRls) fun (ci, es) => do
    let (s, _) ← renderRlsOpSql rc "read(...)" es; requireTwoRoleNarrow "read(...)" s; return (ci, s)
  let metaSql? ← if readMetaPolsRls.isEmpty then pure none else do
    let (s, _) ← renderRlsOpSql rc "readMeta" readMetaPolsRls; requireTwoRoleNarrow "readMeta" s; pure (some s)
  let cntSql? ← if countPolsRls.isEmpty then pure none else do
    let (s, _) ← renderRlsOpSql rc "count" countPolsRls; requireTwoRoleNarrow "count" s; pure (some s)
  let mergeSuper (targetCols : Array String) (baseSql : String) : String :=
    let s1 := colSqls.foldl (init := combineOrSql rlsRead baseSql) fun acc (ci, cs) =>
      if ci.byCols.isEmpty && targetCols.all (ci.cols.contains ·) then combineOrSql acc cs else acc
    match metaSql? with | some ms => if targetCols.all (plainNames.contains ·) then combineOrSql s1 ms else s1 | none => s1
  let mut narrowSpecs : Array (UInt8 × Array (String × SqlColType) × String × Array (String × SqlColType) × String) := #[]
  for ((ci, cs), idx) in colSqls.zipIdx do
    let nm := fitPgIdent ((if ci.byCols.isEmpty then "qed_v_col_" else "qed_by_") ++ t.tableName ++ "_" ++ toString idx)
    narrowSpecs := narrowSpecs.push (1, colTys ci.byCols, nm, colTys ci.cols, mergeSuper ci.cols cs)
  if let some ms := metaSql? then
    narrowSpecs := narrowSpecs.push (0, #[], fitPgIdent ("qed_v_meta_" ++ t.tableName), plainCols, mergeSuper plainNames ms)
  if let some ks := cntSql? then
    narrowSpecs := narrowSpecs.push (2, #[], fitPgIdent ("qed_cnt_" ++ t.tableName), plainCols, combineOrSql rlsRead ks)
  let (cmd, schemaId) := qctx.runPure do
    let schemaId := mkIdentFrom t.ident (rowTypeName ++ `schema)
    let narrowTs ← Lang.mapPQ narrowSpecs fun (kt, bc, nm, cs, ws) => mkRlsNarrowTermPure kt bc nm cs ws
    let schemaVal ← mkAppC `Qed.Server.Db.TableSchema.mk #[← mkSqlIdentTermPure t.tableName,
      ← mkListTerm (← Lang.mapPQ t.cols (mkColSchemaTermPure t.tableName colNames)),
      ← mkSqlIdListPure (t.tablePrimaryKey.map stxIdStr), ← mkListTerm (← Lang.mapPQ resolvedIdxs mkIndexSchemaTermPure),
      ← mkListTerm ((renderSqlPreds t.tableName colNames false #[] t.singleInvs).map quote),
      quote (some rlsRead), quote (some rlsIns), quote (some rlsUpd), quote (some rlsDel), quote rlsUpdTrg?, ← mkListTerm narrowTs]
    return (← `(command| def $schemaId : Qed.Server.Db.TableSchema := $schemaVal), schemaId)
  return (cmd, schemaId, {
    tableName := t.tableName, ident := t.ident, rlsReadSql := rlsRead,
    readRefs := finalReadRefs, insertRefs := insRefs, updateRefs := updRefs, deleteRefs := delRefs, triggerRefs := trigRefs })

private def formatRlsCycleErr (dbName : Name) (cycleDesc : String) (twoRole : Bool := false) : String :=
  s!"PostgreSQL RLS infinite recursion (42P17) in `database {dbName}`:\n  cycle: {cycleDesc}\n\n" ++
  "PostgreSQL evaluates `EXISTS (SELECT 1 FROM ...)` inside RLS policies under the target table's `FOR SELECT` policy (`FORCE ROW LEVEL SECURITY`).\n" ++
  "How to fix:\n" ++
  "  1. Extract a Layer-0 leaf table whose `policy read` has no cross-table `any ... in ...:` references (for example `table operators` with `policy read requires some(row.userId) == ctx.userId`).\n" ++
  "  2. Authorize via verified claims (`ctx.claim(...)`) or typed principals (`ctx.principal`) where appropriate.\n" ++
  if twoRole then
    "  3. Wrap the cross-table `any ... in ...:` check inside a `database` `fn` helper so it compiles to a locked-down `SECURITY DEFINER` function."
  else
    "  3. Or configure two-role `migrationUrl` on this `database` and wrap the cross-table check in a `database` `fn` (`SECURITY DEFINER`)."

@[noinline] private def dfsReadGraph (byName : Std.HashMap String TableRlsGraphNode)
    (target? : Option String) (cur : String) (path : Array String) (visited : Std.HashSet String) :
    Nat → Option (Array String) × Std.HashSet String
  | 0 => (none, visited)
  | fuel + 1 =>
      let hit? : Option (Array String) := match target? with
        | some tgt => if cur == tgt then some (path.push cur) else none
        | none => (path.findIdx? (· == cur)).map fun idx => (path.extract idx path.size).push cur
      if hit?.isSome then (hit?, visited)
      else if visited.contains cur || (target?.isSome && path.contains cur) then (none, visited)
      else
        let vis0 := if target?.isSome then visited.insert cur else visited; let path' := path.push cur
        let (res?, vis1) := ((byName[cur]?.map (·.readRefs)).getD #[]).foldl (init := (none, vis0)) fun (acc?, vis) nxt =>
          if acc?.isSome then (acc?, vis) else dfsReadGraph byName target? nxt path' vis fuel
        (res?, if res?.isSome then vis1 else vis1.insert cur)

@[noinline] private def validatePostgresRlsGraph (dbName : Name) (nodes : Array TableRlsGraphNode) (twoRole : Bool := false) : CommandElabM Unit := do
  let byName := nodes.foldl (init := ({} : Std.HashMap String TableRlsGraphNode)) fun m n => m.insert n.tableName n
  let fuel := nodes.size + 4
  let formatReadPath (xs : Array String) : String :=
    String.intercalate " -> " <| xs.zipIdx.toList.map fun (t, i) => if i + 1 < xs.size then s!"{t} (read)" else t
  let _ ← Lang.foldlCmd nodes ({} : Std.HashSet String) fun vis n => do
    let (cyc?, vis') := dfsReadGraph byName none n.tableName #[] vis fuel
    if let some cyc := cyc? then mkDbErr ((cyc[0]?.bind (byName[·]?)).map (·.ident) |>.getD n.ident) (formatRlsCycleErr dbName (formatReadPath cyc) twoRole)
    return vis'
  Lang.foldlCmd nodes () fun _ n => do
    for (opName, refs) in #[("insert", n.insertRefs), ("update", n.updateRefs), ("delete", n.deleteRefs)] do
      for u in refs do
        if u == n.tableName then mkDbErr n.ident (formatRlsCycleErr dbName s!"{n.tableName} ({opName}) -> {n.tableName}" twoRole)
        else if let (some tail, _) := dfsReadGraph byName (some n.tableName) u #[] {} fuel then
          mkDbErr n.ident (formatRlsCycleErr dbName s!"{n.tableName} ({opName}) -> {formatReadPath tail}" twoRole)
    for (opName, refs) in #[("read", n.readRefs), ("insert", n.insertRefs), ("update", n.updateRefs), ("update trigger", n.triggerRefs), ("delete", n.deleteRefs)] do
      for u in refs do
        if let some target := byName[u]? then if target.rlsReadSql == "FALSE" then
          mkDbErr n.ident <| s!"PostgreSQL RLS policy on `table {n.tableName}` ({opName}) queries `{u}`, which has no `policy read` (default-deny `USING (FALSE)`).\n" ++
            s!"Under `FORCE ROW LEVEL SECURITY`, `EXISTS (SELECT 1 FROM \"{u}\" ...)` will always evaluate to `FALSE` on PostgreSQL.\n" ++
            s!"Add `policy read requires ...` on `table {u}` (for example `some(row.userId) == ctx.userId` for a leaf table)."

@[noinline] private def checkColInstances (fTys : Array Term) (initRepr : Bool) : TermElabM (Bool × Bool × Bool × Bool × Bool × Bool) := do
  let mut (hBEq, hLBEq, hD, hI, hR, hLP) := (true, true, true, true, initRepr, true)
  let hasInst (cls : Name) (ty : Expr) : TermElabM Bool := do pure ((← Meta.trySynthInstance (← Meta.mkAppM cls #[ty])) matches .some _)
  for fTy in fTys do
    if !hBEq && !hLBEq && !hD && !hI && !hR && !hLP then break
    let ty ← Term.elabType fTy.raw
    if hBEq then
      match ← Meta.trySynthInstance (← Meta.mkAppM ``BEq #[ty]) with
      | .some bi =>
          if hLBEq then
            hLBEq ← pure ((← Meta.trySynthInstance (← Meta.mkAppOptM ``LawfulBEq #[some ty, some bi])) matches .some _)
      | _ => hBEq := false; hLBEq := false
    if hD then hD ← hasInst ``DecidableEq ty
    if hI then hI ← hasInst ``Inhabited ty
    if hR then hR ← hasInst ``Repr ty
    if hLP then hLP ← hasInst ``Qed.LawfulProto ty
  return (hBEq, hLBEq, hD, hI, hR, hLP)

@[noinline] private def elabRowStructAndCodecs (tyId : Ident) (cols : Array ParsedCol) : CommandElabM Unit := do
  let (fIds, fTys) := (cols.map (·.ident), cols.map (·.tyTerm))
  let (allBEq, allLawfulBEq, allDecEq, allInhab, allRepr, allLawfulProto) ← liftTermElabM (checkColInstances fTys (!cols.any (·.isBytes)))
  let derives := (if !allLawfulBEq && allDecEq then #[mkIdent `DecidableEq] else #[]) ++
    (if allInhab then #[mkIdent `Inhabited] else #[]) ++ (if allRepr then #[mkIdent `Repr] else #[])
  let specs : Array Qed.StructFieldSpec := cols.map fun c => { ident := c.ident, wireKey := c.colName, valTy := c.tyTerm }
  let tblLbl := s!"table `{tyId.getId}`"
  Lang.elabPureCmd (what := tblLbl) (ref? := some tyId.raw) do
    if derives.isEmpty then `(command| structure $tyId where $[$fIds:ident : $fTys:term]*)
    else `(command| structure $tyId where $[$fIds:ident : $fTys:term]* deriving $[$derives:ident],*)
  Lang.elabPureCmds (what := tblLbl) (ref? := some tyId.raw) do
    let beqCmds ← if allLawfulBEq then Qed.mkStructBeqCmdsPure tyId.getId #[] #[] ⟨tyId.raw⟩ fIds true
      else if allBEq then Qed.mkStructBeqCmdsPure tyId.getId #[] #[] ⟨tyId.raw⟩ fIds false
      else pure #[]
    return beqCmds ++
      (← Qed.mkStructJsonCmdsPure tyId specs { emitNamedDefs := false }) ++
      (← Qed.mkStructProtoCmdsPure tyId specs { emitBytesCodec := false, emitLawful := allLawfulProto })

@[noinline] private def mkDecodeRowCmdPure (decFnId tyId : Ident) (cols : Array ParsedCol) : PureQuotM (TSyntax `command) := do
  let valsVar := mkIdent `_vals; let fIds := cols.map (·.ident); let fVals := fIds
  let colDecs ← Lang.mapPQ cols fun c => return (c.ident, c.colName, ← `(Qed.Server.Db.FromSql.fromSql (α := $(c.tyTerm))))
  let body ← mkDecodeRowBody valsVar colDecs (← `({ $[$fIds:ident := $fVals:ident],* }))
  `(command| def $decFnId ($valsVar:ident : Qed.Server.Db.DbRow) : Except String $tyId := $body)

@[noinline] private def mkTableCoreCmdsPure (rowTypeId : Ident) (mkSub : Name → Ident) (cols : Array ParsedCol)
    (rowInvBody rowInvBoolBody transInvBody : Term) : PureQuotM (Array (TSyntax `command)) := do
  let (rowVar, oldVar) := (mkIdent `_row, mkIdent `_old)
  let (rowInvId, rowInvBoolId, rowInvSoundId) := (mkSub `RowInv, mkSub `rowInvBool, mkSub `rowInvBool_sound)
  let encPairs ← Lang.mapPQ cols fun col => do mkPairTerm (← mkSqlIdentTermPure col.colName) (← mkAppC `Qed.Server.Db.ToSql.toSql #[← `(($rowVar:ident).$(col.ident):ident)])
  return #[
    ← `(command| @[simp] abbrev $rowInvId ($rowVar:ident : $rowTypeId) : Prop := $rowInvBody),
    ← `(command| def $rowInvBoolId ($rowVar:ident : $rowTypeId) : Bool := $rowInvBoolBody),
    ← `(command| theorem $rowInvSoundId ($rowVar:ident : $rowTypeId) (h : $rowInvBoolId $rowVar = true) : $rowInvId $rowVar := by
        unfold $rowInvBoolId at h; unfold $rowInvId
        simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.not_eq_false', beq_iff_eq, bne_iff_ne,
          decide_eq_true_eq, decide_eq_false_iff_not, Qed.Lang.QedVal.val_id, Qed.Lang.qedInList, Qed.Lang.qedInListProp,
          Qed.Lang.QedMem.mem_list, Qed.Lang.QedMemProp.memProp_list, Qed.Lang.QedMem.mem_array, Qed.Lang.QedMemProp.memProp_array,
          Qed.Lang.QedMem.mem_string, Qed.Lang.QedMemProp.memProp_string, List.contains_iff_mem, Array.contains_iff_mem] at h ⊢
        first
        | exact trivial
        | exact h
        | (simp_all only [Bool.false_eq_true, Bool.true_eq_false, not_false_eq_true, ne_eq, not_le, not_lt, true_and, and_true, and_self, or_false, false_or]; try omega)
        | (try simp_all; try omega)),
    ← `(command| @[simp] abbrev $(mkSub `TransInv) ($oldVar:ident $rowVar:ident : $rowTypeId) : Prop := $transInvBody),
    ← mkDecodeRowCmdPure (mkSub `decodeRow) rowTypeId cols,
    ← `(command| def $(mkSub `encodeRow) ($rowVar:ident : $rowTypeId) : List (Qed.Server.Db.SqlIdent × Qed.Server.Db.SqlVal) := $(← mkListTerm encPairs))]

private def tablePolicyNames (t : ParsedTable) : Array String :=
  let (hasI, hasU, hasD) := (!t.insertPols.isEmpty, !t.updatePols.isEmpty, !t.deletePols.isEmpty)
  #[(!t.readPols.isEmpty, "read"), (hasI, "insert"), (hasU, "update"), (hasD, "delete"),
    (!t.countPols.isEmpty, "count"), (!t.readMetaPols.isEmpty, "readMeta"),
    (!t.colReadPols.isEmpty, "read_cols"), (hasI && hasU && hasD, "write")].foldl
      (init := #[]) fun acc (b, s) => if b then acc.push s else acc

@[noinline] private def elabTablePolicy (qctx : PureQuotCtx) (dbShort : String) (fns rlsExpandFns : Array DbFnInfo) (twoRole : Bool)
    (t : ParsedTable) (tables : Array ParsedTable) (colNames : Array String) (rowTypeId : Ident)
    (mkSub : Name → Ident) (snapTyId? : Option Ident) (suf : Name) (es : Array Syntax) (allowOld : Bool := false) : CommandElabM ElabPolRes := do
  let label := if es.isEmpty then "" else String.intercalate " and " (es.toList.map fun pe => (pe.reprint.getD "policy").trimAscii.toString)
  let expEs ← Lang.mapCmd es fun e => Prod.fst <$> expandDbFnsInStx fns #[dbShort] e
  let rlsEs ← if twoRole then Lang.mapCmd es fun e => Prod.fst <$> expandDbFnsInStx rlsExpandFns #[dbShort] e else pure expEs
  let (rowVar, oldVar, ctxVar, snapVar) := (mkIdent `_row, mkIdent `_old, mkIdent `_ctx, mkIdent `_dbSnap)
  let (isCross, hasOld) := (expEs.any exprHasAnyIn, allowOld && expEs.any Qed.Server.exprCallsOld)
  Lang.foldlCmd expEs () fun _ e => if exprHasAnyIn e then validateCrossTableAnyIn tables e else pure ()
  let lowered ← Lang.mapCmd expEs (lowerDbExpr qctx colNames rowVar (if hasOld then some oldVar else none) (some ctxVar) true · tables (if isCross then snapTyId?.map (fun _ => snapVar) else none))
  if isCross && snapTyId?.isNone then mkDbErr t.ident "internal error: missing database `Snap` type for cross-table policy"
  let cmd := qctx.runPureAt t.ident.raw do
    let conj : Term ← if es.isEmpty then pure (mkCIdent ``False : Term) else Qed.mkConjBody lowered (ascribeProp := false)
    let pIds := (if isCross then #[snapVar] else #[]) ++ #[ctxVar] ++ (if hasOld then #[oldVar] else #[]) ++ #[rowVar]
    let pTys : Array Term := (if isCross then #[snapTyId?.get!] else #[]) ++ #[mkCIdent ``Qed.Server.RequestCtx] ++ (if hasOld then #[rowTypeId] else #[]) ++ #[rowTypeId]
    `(command| @[simp] abbrev $(mkSub suf) $[($pIds:ident : $pTys:term)]* : Prop := $conj)
  return { cmd, label, isCross, hasOld, expEs, rlsEs }

@[noinline] private def elabTableBody (qctx : PureQuotCtx) (dbName fullDbName : Name) (dbShort : String)
    (fns : Array DbFnInfo) (twoRole : Bool) (definerFns : Array (String × String × Nat))
    (tables : Array ParsedTable) (snapTyId? : Option Ident) (t : ParsedTable) :
    CommandElabM (DbTableInfo × Term × TableRlsGraphNode) := do
  let rowTypeName := dbName ++ t.ident.getId; let rowTypeId := mkIdentFrom t.ident rowTypeName
  let colNames := t.cols.map (·.colName); let (rowVar, oldVar) := (mkIdent `_row, mkIdent `_old)
  let mkSub (s : Name) := mkIdentFrom t.ident (rowTypeName ++ s)
  let allRowExprs := t.cols.flatMap (·.whereExprs) ++ t.singleInvs
  Lang.foldlCmd (allRowExprs ++ t.transInvs) () fun _ e =>
    if exprHasAnyIn e then mkDbErr e "cross-table `any ... in ...:` is only supported in `policy` clauses and query `where` predicates, not single-row `where` / `invariant` rules" else pure ()
  let transProps0 ← Lang.mapCmd t.transInvs (lowerDbExpr qctx colNames rowVar (some oldVar) none true)
  let transProps ← Lang.foldlCmd t.transChains transProps0 fun acc (tgtStx, chains) => do
    let (oldTgt, newTgt) := (← lowerDbExpr qctx colNames oldVar none none false tgtStx, ← lowerDbExpr qctx colNames rowVar none none false tgtStx)
    let edgePairs ← Lang.foldlCmd chains #[] fun eps ch =>
      Lang.foldlCmd (Array.range (ch.size - 1)) eps fun ps i => do
        return ps.push (← lowerDbExpr qctx colNames rowVar none none false ch[i]!, ← lowerDbExpr qctx colNames rowVar none none false ch[i + 1]!)
    return acc.push <| qctx.runPure do Lang.foldlPQ edgePairs (← `($newTgt = $oldTgt)) fun d (ci, ci1) => `($d ∨ ($oldTgt = $ci ∧ $newTgt = $ci1))
  let rowPropTs ← Lang.mapCmd allRowExprs (lowerDbExpr qctx colNames rowVar none none true)
  let rowBoolTs ← Lang.mapCmd allRowExprs (lowerDbExpr qctx colNames rowVar none none false)
  let tblLbl := s!"table `{t.tableName}`"
  Lang.elabPureCmds (what := tblLbl) (ref? := some t.ident.raw) do
    mkTableCoreCmdsPure rowTypeId mkSub t.cols (← Qed.mkConjBody rowPropTs (ascribeProp := false)) (← mkBoolConj rowBoolTs) (← Qed.mkConjBody transProps (ascribeProp := false))
  let metaCols := t.cols.filter (·.encKey?.isNone); let hasMeta := t.cols.any (·.encKey?.isSome) && !metaCols.isEmpty
  Lang.elabPureCmds (what := tblLbl) (ref? := some t.ident.raw) do return #[
    ← `(command| def $(mkSub `metaColNames) : List String := $(← mkStrListPure (metaCols.map (·.colName)))),
    ← `(command| def $(mkSub `policies) : List String := $(← mkStrListPure (tablePolicyNames t)))]
  if hasMeta then
    let metaTyId := mkSub `Meta; elabRowStructAndCodecs metaTyId metaCols
    Lang.elabPureCmds (what := tblLbl) (ref? := some t.ident.raw) do return #[
      ← `(command| def $(mkSub `metaColumns) : List Qed.Server.Db.SqlIdent := $(← mkSqlIdListPure (metaCols.map (·.colName)))),
      ← mkDecodeRowCmdPure (mkSub `decodeMetaRow) metaTyId metaCols]
  if !t.readMetaPols.isEmpty && !hasMeta then mkDbErr t.ident s!"`policy readMeta` on `table {t.tableName}` requires both encrypted and non-encrypted columns"
  let tblFull := fullDbName ++ t.ident.getId
  Lang.foldlCmd t.metaInvs () fun _ (invId, exprs) =>
    Elab.withEnableInfoTree false <| Qed.Verify.Core.elabStaticMetaInv s!"{dbName}.{t.tableName}" (tblFull ++ invId.getId.eraseMacroScopes)
      #[("metaColNames", mkSub `metaColNames), ("policies", mkSub `policies)] #[tblFull ++ `metaColNames, tblFull ++ `policies] invId exprs
  let rlsExpandFns := if twoRole then fns.filter (·.sqlName?.isNone) else fns
  let elabPol (suf : Name) (es : Array Syntax) (allowOld : Bool := false) : CommandElabM ElabPolRes := do
    let r ← elabTablePolicy qctx dbShort fns rlsExpandFns twoRole t tables colNames rowTypeId mkSub snapTyId? suf es allowOld
    Elab.withEnableInfoTree false (Qed.Diag.elabCmdWithContext t.ident.raw s!"policy `{suf}` on {tblLbl}" r.cmd); return r
  let (readPol, insPol, updPol, delPol) := (← elabPol `ReadPolicy t.readPols, ← elabPol `InsertPolicy t.insertPols, ← elabPol `UpdatePolicy t.updatePols true, ← elabPol `DeletePolicy t.deletePols)
  let elabOptPol (suf : Name) (es : Array Syntax) : CommandElabM (Bool × Bool × String × Array Syntax) :=
    if es.isEmpty then pure (false, false, "", #[]) else do let r ← elabPol suf es; pure (true, r.isCross, r.label, r.rlsEs)
  let (hasCountPolicy, hasCrossCountPolicy, countPolicyLabel, countPolsRls) ← elabOptPol `CountPolicy t.countPols
  let (hasReadMetaPolicy, hasCrossReadMetaPolicy, readMetaPolicyLabel, readMetaPolsRls) ← elabOptPol `ReadMetaPolicy t.readMetaPols
  let checkPolCols (label : String) (forbidEnc : Bool) (ids : Array Ident) : CommandElabM (Array String) :=
    Lang.foldlCmd ids (#[] : Array String) fun seen cid => do
      let cn := stxIdStr cid
      let some col := t.cols.find? (·.colName == cn) | mkDbErr cid s!"unknown column `{cn}` in `{label}` on `table {t.tableName}`"
      if forbidEnc && col.encKey?.isSome then mkDbErr cid s!"cannot use encrypted column `{t.tableName}.{cn}` in `{label}`"
      if seen.contains cn then mkDbErr cid s!"duplicate column `{cn}` in `{label}` on `table {t.tableName}`"
      return seen.push cn
  let (colReadInfos, colReadPolsRls) ← Lang.foldlCmd t.colReadPols.zipIdx ((#[] : Array DbColReadPolicyInfo), (#[] : Array (Array Syntax))) fun (acc, rlsAcc) (crp, idx) => do
    let cols ← checkPolCols "policy read(...)" false crp.cols; let byCols ← checkPolCols "policy read(...) by ..." true crp.byCols
    let suf := Name.mkSimple s!"ColReadPolicy_{idx}"; let r ← elabPol suf crp.exprs
    Lang.elabPureCmds (what := tblLbl) (ref? := some t.ident.raw) do return #[
      ← `(command| def $(mkSub (Name.mkSimple s!"ColReadPolicy_{idx}_cols")) : List String := $(← mkStrListPure cols)),
      ← `(command| def $(mkSub (Name.mkSimple s!"ColReadPolicy_{idx}_byCols")) : List String := $(← mkStrListPure byCols))]
    return (acc.push { policyConst := tblFull ++ suf, cols, byCols, hasCross := r.isCross, label := r.label }, rlsAcc.push r.rlsEs)
  let (resolvedIdxs, compositeUniques) ← Lang.foldlCmd t.indexes (#[], #[]) fun (idxs, uqs) idx => do
    let (sch, uq?) ← resolveTableIndex t idx; return (idxs.push sch, uq?.elim uqs uqs.push)
  let (schemaCmd, schemaTerm, gNode) ← mkTableSchemaCmd qctx dbShort twoRole t tables rowTypeName colNames resolvedIdxs definerFns
    readPol.rlsEs insPol.rlsEs updPol.rlsEs delPol.rlsEs countPolsRls readMetaPolsRls colReadInfos colReadPolsRls updPol.hasOld
  Elab.withEnableInfoTree false (Qed.Diag.elabCmdWithContext t.ident.raw tblLbl schemaCmd)
  let colInfos : Array DbColumnInfo := t.cols.map fun c =>
    { name := c.colName, isPrimaryKey := c.isPrimaryKey, isImmutable := c.isImmutable, isUnique := c.isUnique,
      isNullable := c.isNullable, isNat := c.isNat, isInt := c.sqlColType == .int && !c.isNat,
      isBool := c.sqlColType == .bool, isBytes := c.sqlColType == .bytes, isFloat := c.sqlColType == .float,
      isTimestamp := c.sqlColType == .timestamptz, isUuid := c.sqlColType == .uuid, isJson := c.sqlColType == .jsonb,
      isArray := c.sqlColType matches .array _, arrayElemType := match c.sqlColType with | .array e => e.render | _ => "",
      vectorDim? := match c.sqlColType with | .vector d => some d | _ => none,
      refs? := c.refs?.map fun (rt, rc) => (stxIdStr rt, stxIdStr rc), encKey? := c.encKey? }
  let primaryKeyCols := if !t.tablePrimaryKey.isEmpty then t.tablePrimaryKey.map stxIdStr else (t.cols.filter (·.isPrimaryKey)).map (·.colName)
  return ({
    tableName := t.tableName, rowTypeConst := tblFull, columns := colInfos, primaryKeyCols,
    uniqueKeySets := (t.cols.filter (·.isUnique)).map (fun c => #[c.colName]) ++ compositeUniques, hasMeta,
    hasReadPolicy := !t.readPols.isEmpty, hasInsertPolicy := !t.insertPols.isEmpty, hasUpdatePolicy := !t.updatePols.isEmpty, hasDeletePolicy := !t.deletePols.isEmpty,
    hasCrossReadPolicy := readPol.isCross, hasCrossInsertPolicy := insPol.isCross, hasCrossUpdatePolicy := updPol.isCross, hasCrossDeletePolicy := delPol.isCross,
    hasTransInv := !t.transInvs.isEmpty || !t.transChains.isEmpty, hasTwoStateUpdatePolicy := updPol.hasOld,
    hasCountPolicy, hasCrossCountPolicy, hasReadMetaPolicy, hasCrossReadMetaPolicy,
    readPolicyLabel := readPol.label, insertPolicyLabel := insPol.label, updatePolicyLabel := updPol.label, deletePolicyLabel := delPol.label,
    countPolicyLabel, readMetaPolicyLabel, colReadPolicies := colReadInfos }, schemaTerm, gNode)

@[noinline] private def elabBackfillClause (qctx : PureQuotCtx) (dbName : Name) (tableInfos : Array DbTableInfo) (bc : Syntax) : CommandElabM Term := do
  let tblId : Ident := ⟨bc.getArg 1⟩; let tblName := stxIdStr tblId
  let some tInfo := tableInfos.find? (·.tableName == tblName) | mkDbErr tblId s!"`backfill` references unknown table `{tblName}` in `database {dbName}`"
  let rowTyId := mkIdentFrom tblId tInfo.rowTypeConst
  let parsedSet ← parseDbSetItems tInfo (bc.getArg 4).getSepArgs s!"`backfill {tblName}`" false (forbidPk := true) (forbidEncAll := true)
  let setPairs ← Lang.mapCmd parsedSet fun (colId, col, _, valStx) => do
    let valT ← liftMacroM (lowerSimpleQedExpr .val valStx); let colSql ← mkSqlIdentTerm colId col.name
    return qctx.runPure do mkPairTerm colSql (← mkTypedSqlParamTerm rowTyId (mkIdentFrom colId (Name.mkSimple col.name)) valT)
  let whereT ← if (bc.getArg 6).getNumArgs == 2 then
      let wRaw := unwrapParens1 ((bc.getArg 6).getArg 1)
      let (rVar, bodyStx) := if wRaw.getKind == ``qedLam1 then let b := wRaw.getArg 0; (if b.isIdent then stxIdStr b else "_row", wRaw.getArg 2) else ("", wRaw)
      lowerRowSqlExpr (fun _ e => liftMacroM (lowerSimpleQedExpr .val e))
        { dbName, shortName := dbName.toString, configConst := .anonymous, ensureSchemaConst := .anonymous, secrets := #[], tables := tableInfos } #[(rVar, tInfo, tblName)] bodyStx
    else pure (mkCIdent `Qed.Server.Db.SqlExpr.litTrue)
  let tblSql ← mkSqlIdentTerm tblId tblName
  return qctx.runPure do mkAppC `Qed.Server.Db.SqlQuery.update #[tblSql, ← mkListTerm setPairs, whereT, mkCIdent `List.nil]

@[noinline] private def lowerDbExExpr (dbName : Name) (curTable : ParsedTable) (allEx : Std.HashMap String (Array Name)) (stx : Syntax) : CommandElabM Term := do
  let curEx := allEx.getD curTable.tableName #[]
  let hooks : LowerHooks MacroM := { LowerHooks.mkDefault (fun ref msg => Macro.throwErrorAt ref msg) with
    lowerIdent := fun ref id m => do
      let n := id.getId.eraseMacroScopes
      let resolved : Ident := match n with
        | .str .anonymous s => if curEx.contains n then mkIdentFrom ref (dbName ++ curTable.ident.getId ++ n) else if allEx.contains s then mkIdentFrom ref (dbName ++ n) else id
        | .str (.str .anonymous tbl) ex => if (allEx.getD tbl #[]).contains (Name.mkSimple ex) then mkIdentFrom ref (dbName ++ Name.mkSimple tbl ++ Name.mkSimple ex) else id
        | _ => id
      finishTermMode m ⟨resolved.raw⟩ }
  liftMacroM (lowerQedExpr hooks .val stx)

@[noinline] private def parseTableAssigns (dbName : Name) (t : ParsedTable) (allEx : Std.HashMap String (Array Name))
    (clauseKind : String) (exName : Ident) (assigns : Array Syntax) (checkDup : Bool := true) :
    CommandElabM (Array Ident × Array Term × Std.HashSet String) :=
  Lang.foldlCmd assigns (#[], #[], {}) fun (fIds, fVals, seen) item => do
    let fid : Ident := ⟨item.getArg 0⟩; let fn := stxIdStr fid
    unless t.cols.any (·.colName == fn) do mkDbErr fid s!"table `{t.tableName}` {clauseKind} `{exName.getId}`: unknown column `{fn}` (expected: {String.intercalate ", " (t.cols.toList.map (·.colName))})"
    if checkDup && seen.contains fn then mkDbErr fid s!"table `{t.tableName}` {clauseKind} `{exName.getId}`: duplicate column `{fn}`"
    return (fIds.push (mkIdentFrom fid (Name.mkSimple fn)), fVals.push (← lowerDbExExpr dbName t allEx (item.getArg 2)), seen.insert fn)

@[noinline] private def mkStructWithPure (baseT tyId : Term) (fIds : Array Ident) (fVals : Array Term) : PureQuotM Term :=
  `({ ($baseT : $tyId) with $[$fIds:ident := $fVals:term],* })

@[noinline] private def elabTableCheckThm (qctx : PureQuotCtx) (ref : Syntax) (thmId : Ident) (goal : Term) (simpIds : Array Ident) (errMsg : String) : CommandElabM Unit :=
  Elab.withEnableInfoTree false <| Qed.Diag.elabCmdWithContext ref s!"table check `{thmId.getId}`" <| qctx.runPureAt ref `(command| theorem $thmId : $goal := by
    (try simp only [$[$simpIds:ident],*, Qed.Lang.QedVal.val_id,
      Qed.Server.RequestCtx.userId, Qed.Server.RequestCtx.claim, Qed.Server.RequestCtx.claims,
      Qed.Server.RequestCtx.principal, Qed.Server.RequestCtx.authMethod,
      Qed.Server.RequestCtx.forPrincipal, Qed.Server.RequestCtx.forUser,
      Qed.Server.AuthToken.ofRaw_principal, Qed.Server.AuthToken.ofRaw_claims, Qed.Server.AuthToken.ofRaw_authMethod,
      Qed.Server.AuthToken.ofUser_principal, Qed.Server.AuthToken.ofUser_claims, Qed.Server.AuthToken.ofUser_authMethod,
      Qed.Server.AuthToken.ofPrincipal_principal, Qed.Server.AuthToken.ofPrincipal_claims, Qed.Server.AuthToken.ofPrincipal_authMethod,
      Qed.Server.AuthToken.anonymous_principal, Qed.Server.AuthToken.anonymous_claims, Qed.Server.AuthToken.anonymous_authMethod]);
    all_goals (first | exact True.intro | qedCloseGround | decide | omega | fail $(Syntax.mkStrLit errMsg)))

@[noinline] private def elabOneTableEx (qctx : PureQuotCtx) (dbName : Name) (tables : Array ParsedTable) (t : ParsedTable) (tInfo : DbTableInfo)
    (allEx : Std.HashMap String (Array Name)) (snapTyId? : Option Ident) (hasInhab : Bool) (stx : Syntax) : CommandElabM Unit := do
  let rowTypeName := dbName ++ t.ident.getId; let rowTyId := mkIdentFrom t.ident rowTypeName
  let mkSub (ref : Syntax) (s : Name) := mkIdentFrom ref (rowTypeName ++ s)
  let mkMaybeNot (pos : Bool) (p : Term) : PureQuotM Term := if pos then pure p else mkAppC ``Not #[p]
  let (isRejects, body) := ((stx.getArg 0).isIdent, stx.getArg 1); let isAllows := !isRejects
  match body.getKind with
  | `Qed.Server.Db.tblRowEx =>
      let id : Ident := ⟨body.getArg 0⟩; let nm := id.getId.eraseMacroScopes
      let clauseKind := if isRejects then "rejects" else "example"
      let (fIds, fVals, seen) ← parseTableAssigns dbName t allEx clauseKind id (Lang.extractInlineOrIndent (body.getArg 3))
      let baseOpt := body.getArg 1
      let baseTerm? : Option Term := if baseOpt.getNumArgs == 2 then
          let baseId : Ident := ⟨baseOpt.getArg 1⟩; let bn := baseId.getId.eraseMacroScopes
          some (if (allEx.getD t.tableName #[]).contains bn then mkIdentFrom baseId (rowTypeName ++ bn) else ⟨baseId.raw⟩)
        else if hasInhab && seen.size < t.cols.size then some (mkCIdent ``default) else none
      let rowTerm ← match baseTerm? with
        | some bt => pure <| qctx.runPure (mkStructWithPure bt rowTyId fIds fVals)
        | none =>
            if let some miss := t.cols.find? (!seen.contains ·.colName) then mkDbErr id s!"table `{t.tableName}` {clauseKind} `{id.getId}`: missing column `{miss.colName}`"
            pure <| qctx.runPure `(({ $[$fIds:ident := $fVals:term],* } : $rowTyId))
      let rowInvId := mkSub t.ident `RowInv
      if isRejects then
        elabTableCheckThm qctx id (mkSub id (Name.mkSimple s!"rejects_{nm}")) (qctx.runPure do mkAppC ``Not #[← mkAppTermsPure rowInvId #[rowTerm]]) #[rowInvId]
          s!"Database `rejects {nm}` on table `{t.tableName}` could not be proved invalid (row may satisfy all invariants)"
      else
        let defId := mkSub id nm; elabCommand (qctx.runPure `(command| def $defId : $rowTyId := $rowTerm))
        elabTableCheckThm qctx id (mkSub id (Name.mkSimple s!"{nm}_valid")) (qctx.runPure (mkAppTermsPure rowInvId #[defId])) #[rowInvId, defId]
          s!"Database `example {nm}` on table `{t.tableName}` does not satisfy row invariants"
  | `Qed.Server.Db.tblTransEx =>
      let trId : Ident := ⟨body.getArg 1⟩; let nm := trId.getId.eraseMacroScopes
      let transInvId := mkSub t.ident `TransInv
      let oldTerm ← lowerDbExExpr dbName t allEx (body.getArg 3); let rhsNode := body.getArg 5
      let newTerm ← if rhsNode.getNumArgs > 0 && (rhsNode.getArg 0).getKind == `Qed.Server.Db.assignItem then
          let (fIds, fVals, _) ← parseTableAssigns dbName t allEx "transition" trId rhsNode.getSepArgs false
          pure (qctx.runPure (mkStructWithPure oldTerm rowTyId fIds fVals))
        else lowerDbExExpr dbName t allEx rhsNode
      let goal := qctx.runPure do mkMaybeNot isAllows (← mkAppTermsPure transInvId #[oldTerm, newTerm])
      elabTableCheckThm qctx trId (mkSub trId (Name.mkSimple s!"{if isAllows then "trans_" else "trans_rejects_"}{nm}")) goal #[transInvId]
        s!"Database `{if isAllows then "example" else "rejects"} transition {nm}` on table `{t.tableName}` failed transition invariant check"
  | `Qed.Server.Db.tblPolEx =>
      let opName := ((body.getArg 0).getArg 0).getId.eraseMacroScopes; let pId : Ident := ⟨body.getArg 1⟩
      let (kvs, user?, snaps) ← Lang.foldlCmd (Lang.extractInlineOrIndent (body.getArg 3)) (({} : Std.HashMap Name Term), (none : Option Syntax), ({} : Std.HashMap String Term)) fun (kvs, user?, snaps) item => do
        match item.getKind with
        | `Qed.Server.Db.polExKv =>
            let k := (item.getArg 0).getId.eraseMacroScopes; let rhs := item.getArg 2
            if k == `user then return (kvs, some rhs, snaps) else return (kvs.insert k (← lowerDbExExpr dbName t allEx rhs), user?, snaps)
        | `Qed.Server.Db.polExDb =>
            let stblId : Ident := ⟨item.getArg 1⟩; let stbl := stxIdStr stblId
            let some targetTbl := tables.find? (·.tableName == stbl) | mkDbErr stblId s!"policy example `{pId.getId}`: unknown table `{stbl}` in `db`"
            let targetRowTyId := mkIdentFrom stblId (dbName ++ targetTbl.ident.getId)
            let rawRows := item.getArg 3
            let rowsT ← if rawRows.getKind == ``qedArrLit then
                let elems ← Lang.mapCmd (rawRows.getArg 1).getSepArgs (lowerDbExExpr dbName t allEx)
                pure <| qctx.runPure do mkListTerm (← Lang.mapPQ elems (mkAscribePure · targetRowTyId))
              else do
                let vT ← lowerDbExExpr dbName t allEx rawRows
                pure <| qctx.runPure do mkAscribePure vT (← mkAppC ``List #[targetRowTyId])
            return (kvs, user?, snaps.insert stbl rowsT)
        | _ => return (kvs, user?, snaps)
      let some rowTerm := kvs[`row]? | mkDbErr stx s!"`table {t.tableName}` policy example `{pId.getId}` requires `row = ...`"
      let userVal? ← match user? with
        | none => pure none | some uStx => if isNoneIdent? uStx then pure none else some <$> lowerDbExExpr dbName t allEx uStx
      let mkSpec (suf : Name) (isC : Bool) (isTwo : Bool := false) := (mkSub pId suf, isC, isTwo)
      let polSpecs : Array (Ident × Bool × Bool) := match opName with
        | `read => #[mkSpec `ReadPolicy tInfo.hasCrossReadPolicy] | `insert => #[mkSpec `InsertPolicy tInfo.hasCrossInsertPolicy]
        | `update => #[mkSpec `UpdatePolicy tInfo.hasCrossUpdatePolicy tInfo.hasTwoStateUpdatePolicy] | `delete => #[mkSpec `DeletePolicy tInfo.hasCrossDeletePolicy]
        | `count => #[if tInfo.hasCountPolicy then mkSpec `CountPolicy tInfo.hasCrossCountPolicy else mkSpec `ReadPolicy tInfo.hasCrossReadPolicy]
        | `readMeta => #[if tInfo.hasReadMetaPolicy then mkSpec `ReadMetaPolicy tInfo.hasCrossReadMetaPolicy else mkSpec `ReadPolicy tInfo.hasCrossReadPolicy]
        | `write => #[mkSpec `InsertPolicy tInfo.hasCrossInsertPolicy, mkSpec `UpdatePolicy tInfo.hasCrossUpdatePolicy tInfo.hasTwoStateUpdatePolicy, mkSpec `DeletePolicy tInfo.hasCrossDeletePolicy]
        | _ => #[]
      if polSpecs.any (·.2.1) && snapTyId?.isNone then mkDbErr stx "internal error: missing Snap for cross-table policy example"
      if kvs[`principal]?.isSome && (userVal?.isSome || kvs[`role]?.isSome || kvs[`session]?.isSome) then
        mkDbErr stx s!"`table {t.tableName}` policy example `{pId.getId}` cannot combine `principal = ...` with `user`/`role`/`session`"
      let fullGoal := qctx.runPure do
        let ctxTerm ← match kvs[`ctx]?, kvs[`principal]? with
          | some ct, _ => pure ct | none, some pT => `(Qed.Server.RequestCtx.forPrincipal ($pT : Qed.Server.Principal))
          | none, none =>
              let pT : Term ← match userVal? with | some u => `(Qed.Server.Principal.user $u) | none => pure (mkCIdent ``Qed.Server.Principal.anonymous)
              let cT : Term ← match kvs[`role]? with | none => pure (mkCIdent `List.nil) | some r => mkListTerm #[← mkPairTerm (Syntax.mkStrLit "role") r]
              let aT : Term ← match kvs[`session]? with
                | some s => `(if $s then Qed.Server.AuthMethod.session else Qed.Server.AuthMethod.bearer)
                | none => pure (mkCIdent (if userVal?.isSome then `Qed.Server.AuthMethod.bearer else `Qed.Server.AuthMethod.none))
              `({ auth := Qed.Server.AuthToken.ofRaw $pT $cT $aT : Qed.Server.RequestCtx })
        let snapTerm? ← match snapTyId? with
          | none => pure none
          | some sTyId => let sFIds := tables.map (·.ident); let sFVals : Array Term := tables.map fun tbl => snaps[tbl.tableName]?.getD (mkCIdent `List.nil : Term); some <$> `({ $[$sFIds:ident := $sFVals:term],* : $sTyId })
        let oldTerm := kvs[`old]?.getD rowTerm
        Qed.mkConjBody (← Lang.mapPQ polSpecs fun (polId, isC, isTwo) => do
          let pfx : Array Term := if isC then #[snapTerm?.get!, ctxTerm] else #[ctxTerm]
          let app ← if isTwo then mkAppTermsPure polId (pfx ++ #[oldTerm, rowTerm])
            else if kvs[`old]?.isSome && opName == `update then `($(← mkAppTermsPure polId (pfx.push oldTerm)) ∧ $(← mkAppTermsPure polId (pfx.push rowTerm)))
            else mkAppTermsPure polId (pfx.push rowTerm)
          mkMaybeNot isAllows app) (ascribeProp := false)
      let pNm := pId.getId.eraseMacroScopes
      elabTableCheckThm qctx pId (mkSub pId (Name.mkSimple s!"policy_{opName}_{if isAllows then "allows" else "denies"}_{pNm}")) fullGoal (polSpecs.map (·.1))
        s!"Database `{if isAllows then "example" else "rejects"} {opName} {pNm}` on table `{t.tableName}` failed policy check"
  | _ => pure ()

@[noinline] private def elabAllTableExamples (qctx : PureQuotCtx) (dbName : Name) (tables : Array ParsedTable)
    (tableInfos : Array DbTableInfo) (snapTyId? : Option Ident) : CommandElabM Unit := do
  let allEx ← Lang.foldlCmd tables ({} : Std.HashMap String (Array Name)) fun acc t => do
    let names ← Lang.foldlCmd t.examples #[] fun ns exStx => do
      let exId : Ident := ⟨(exStx.getArg 1).getArg 0⟩; let n := exId.getId.eraseMacroScopes
      if ns.contains n then mkDbErr exId s!"duplicate `example {n}` in `table {t.tableName}`"
      return ns.push n
    return acc.insert t.tableName names
  let hasInhabs ← Lang.mapCmd tables fun t => liftTermElabM do
    return (← Meta.trySynthInstance (← Meta.mkAppM ``Inhabited #[← Term.elabType (mkIdentFrom t.ident (dbName ++ t.ident.getId)).raw])) matches .some _
  let zipped := (tables.zip tableInfos).zip hasInhabs
  for pass in #[true, false] do
    Lang.foldlCmd zipped () fun _ ((t, tInfo), hasInhab) =>
      Lang.foldlCmd (if pass then t.examples else t.otherExs) () fun _ s => do
        elabOneTableEx qctx dbName tables t tInfo allEx snapTyId? hasInhab s
        liftTermElabM Meta.resetCache

@[noinline] private def mkRlsFnSchemaTermPure (fn : RlsFnSchema) : PureQuotM Term := do
  let pTs ← Lang.mapPQ fn.paramTypes.toArray mkSqlColTypeTermPure
  mkAppC `Qed.Server.Db.RlsFnSchema.mk #[Syntax.mkStrLit fn.name, Syntax.mkStrLit fn.sqlName, ← mkListTerm pTs, Syntax.mkStrLit fn.bodySql]

@[noinline] private def mkDbTailCmdsPure (dbIdent : Ident) (dbName fullDbName : Name) (dbShort : String)
    (tables : Array ParsedTable) (resolved : Qed.Cloud.EnvMap (Term × Qed.Cloud.DbEnvSpec))
    (devEp? : Option Term) (hasExplicitEnv isManaged : Bool) (secrets : Array String)
    (migEp? : Option Term) (migEnvMap? : Option (Qed.Cloud.EnvMap Term)) (rlsFns : Array RlsFnSchema)
    (tableSchemaTerms backfillTerms : Array Term) : PureQuotM (Array (TSyntax `command)) := do
  let mkDb (s : Name) := mkIdentFrom dbIdent (dbName ++ s); let (configId, ensureId, mId) := (mkDb `config, mkDb `ensureSchema, mkIdent `m)
  let envEndpointsTerm ← mkOptTermPure <| ← if hasExplicitEnv then
      some <$> mkAppC `Qed.Cloud.EnvMap.mk #[resolved.dev.1, resolved.preview.1, resolved.staging.1, resolved.prod.1] else pure none
  let migEnvEndpointsTerm ← mkOptTermPure <| ← match migEnvMap? with
    | some mm => some <$> mkAppC `Qed.Cloud.EnvMap.mk #[mm.dev, mm.preview, mm.staging, mm.prod]
    | none => pure none
  let rlsFnTerms ← Lang.mapPQ rlsFns mkRlsFnSchemaTermPure
  let exts : Array String := tables.foldl (init := #[]) fun acc t =>
    let acc1 := if t.cols.any (·.sqlColType matches .vector _) then pushUnique acc "vector" else acc
    t.indexes.foldl (init := acc1) fun a idx => match idx.method? with
      | some (mId, _) => match stxIdStr mId with | "hnsw" | "ivfflat" => pushUnique a "vector" | "trgm" => pushUnique a "pg_trgm" | _ => a
      | none => a
  let cfgVal ← mkAppC `Qed.Server.Db.DbConfig.mk #[Syntax.mkStrLit dbShort, resolved.prod.1, ← mkOptTermPure devEp?, envEndpointsTerm,
    quote isManaged, ← mkListTerm tableSchemaTerms, ← mkListTerm backfillTerms, quote false, ← mkStrListPure exts,
    ← mkOptTermPure migEp?, migEnvEndpointsTerm, ← mkListTerm rlsFnTerms]
  let tblMetaTerms ← Lang.mapPQ tables fun t => do
    let sub (leaf : Name) := mkIdentFrom t.ident (dbName ++ t.ident.getId ++ leaf)
    let (hasR, hasI, hasU, hasD) := (!t.readPols.isEmpty, !t.insertPols.isEmpty, !t.updatePols.isEmpty, !t.deletePols.isEmpty)
    mkAppC `Qed.Server.Db.TableMetaInfo.mk #[Syntax.mkStrLit t.tableName, sub `metaColNames, sub `policies, quote hasR, quote hasI, quote hasU, quote hasD, quote (hasI && hasU && hasD)]
  return #[
    ← `(command| abbrev $(mkDb `Tx) : Type := Qed.Server.Db.DbTx $(Syntax.mkStrLit fullDbName.toString)),
    ← Lang.mkStrArrDefPure (mkDb `secrets) secrets,
    ← `(command| def $(mkDb `tables) : Array Qed.Server.Db.TableMetaInfo := #[$[$tblMetaTerms:term],*]),
    ← `(command| def $configId : Qed.Server.Db.DbConfig := $cfgVal),
    ← `(command| def $(mkDb `ddl) : String := Qed.Server.Db.renderDatabaseExtensionsDdl ($configId).extensions ++ Qed.Server.Db.renderDatabaseDdl ($configId).tables),
    ← `(command| def $(mkDb `rlsDdl) : String := Qed.Server.Db.renderDatabaseRlsDdl ($configId).tables ($configId).rlsFns (!($configId).usesTwoRoleRls)),
    ← `(command| @[noinline, nospecialize] def $ensureId {$mId:ident : Type → Type} [Monad $mId] [Qed.Server.MonadServer $mId] : $mId (Except Qed.Server.ApiError Unit) := Qed.Server.MonadServer.dbExecDdl $configId),
    ← `(command| instance $(mkDb `instSafeIOEnsureSchema):ident {_σ : Type} : Qed.Server.SafeIO (@$ensureId (Qed.Server.ThreadProg _σ) _ _) where noAtomic := Qed.Server.NoAtomic.io (.dbExecDdl $configId) _ .pure)]

@[noinline] private def setDbEnvSlot (qctx : PureQuotCtx) (dbName : Name) (dbShort : String) (ref : Syntax) (envStr : String) (epStx : Syntax) (inManaged : Bool) (s : ParsedDbState) : CommandElabM ParsedDbState := do
  let some env := Qed.Cloud.DeployEnv.parse? envStr | mkDbErr ref s!"unexpected environment `{envStr}` in `database {dbName}`"
  if inManaged && env == .prod then mkDbErr ref s!"cannot override `prod` inside `managed postgres:` in `database {dbName}`"
  if (s.envSlots.get env).isSome then mkDbErr ref s!"duplicate `{envStr}` endpoint in `database {dbName}`"
  let (epT, secs, spec) ← parseEndpointSpec qctx dbShort epStx (some env)
  return { s with envSlots := s.envSlots.set env (some (epT, spec)), secrets := if env == .dev then s.secrets else secs.foldl pushUnique s.secrets }

@[noinline] private def applyOneDbClause (qctx : PureQuotCtx) (dbIdent : Ident) (dbName : Name) (dbShort : String)
    (st : ParsedDbState) (c : Syntax) : CommandElabM ParsedDbState := do
  match c.getKind with
  | `Qed.Server.Db.dbManaged =>
      if st.isManaged || st.primaryEp?.isSome || Qed.Cloud.DeployEnv.all.any (st.envSlots.get · |>.isSome) then
        mkDbErr c s!"cannot combine `managed postgres` with other endpoint clauses in `database {dbName}` (nest overrides under `managed postgres:`)"
      let subArgs := if (c.getArg 2).getNumArgs == 2 then ((c.getArg 2).getArg 1).getArgs else #[]
      let (s, previewEphemeral) ← Lang.foldlCmd subArgs ({ st with isManaged := true, hasExplicitEnv := true }, false) fun (s, prevEph) sc => do
        match sc.getKind with
        | `Qed.Server.Db.managedPreviewEphemeral =>
            if prevEph || s.envSlots.preview.isSome then mkDbErr sc s!"duplicate `preview` override in `managed postgres:` of `database {dbName}`"
            return (s, true)
        | `Qed.Server.Db.managedEnvOverride =>
            let envStr := stxIdStr (sc.getArg 0)
            if envStr == "preview" && prevEph then mkDbErr sc s!"duplicate `preview` override in `managed postgres:` of `database {dbName}`"
            return (← setDbEnvSlot qctx dbName dbShort sc envStr (sc.getArg 1) true s, prevEph)
        | _ => mkDbErr sc "unexpected clause in `managed postgres:`"
      let targets := Qed.Cloud.managedPostgresTargets dbShort previewEphemeral (s.envSlots.dev.map Prod.snd)
      let s ← Lang.foldlCmd Qed.Cloud.DeployEnv.all.toArray s fun s e => do
        if (s.envSlots.get e).isSome then return s
        let sp := targets.get e
        let epT ← match sp with
          | .managedPostgres nm env => pure <| qctx.runPure (mkAppC `Qed.Server.Db.DbEndpoint.managedPostgres #[quote nm, mkCIdent (`Qed.Cloud.DeployEnv ++ Name.mkSimple env.toString)])
          | .localPostgres nm => pure <| qctx.runPure (mkAppC `Qed.Server.Db.DbEndpoint.localPostgres #[quote nm])
          | _ => mkDbErr dbIdent s!"internal error lowering managed database target in `database {dbName}`"
        return { s with envSlots := s.envSlots.set e (some (epT, sp)) }
      return { s with secrets := targets.prod.secrets.foldl (fun acc sr => pushUnique acc sr.envVar) s.secrets }
  | `Qed.Server.Db.dbEpClause =>
      let (optEnv, spec) := (c.getArg 0, c.getArg 1)
      let envStr? := if optEnv.getNumArgs == 1 then some (stxIdStr (optEnv.getArg 0)) else none
      if spec.getKind == `Qed.Server.Db.epMigration then
        match envStr? with
        | none =>
            if st.isManaged then mkDbErr c s!"cannot combine `migrationUrl` with `managed postgres` in `database {dbName}`"
            if st.primaryMigEp?.isSome || st.migEnvSlots.prod.isSome then mkDbErr c s!"duplicate `migrationUrl` in `database {dbName}`"
            return { st with primaryMigEp? := some (← parseMigrationEndpointSpec qctx dbShort spec) }
        | some envStr =>
            if st.isManaged then mkDbErr c s!"cannot combine `{envStr} migrationUrl` with `managed postgres` in `database {dbName}`"
            let some env := Qed.Cloud.DeployEnv.parse? envStr | mkDbErr c s!"unexpected environment `{envStr}` in `database {dbName}`"
            if env == .prod && st.primaryMigEp?.isSome then mkDbErr c s!"cannot combine a default `migrationUrl` with `prod migrationUrl` in `database {dbName}`"
            if (st.migEnvSlots.get env).isSome then mkDbErr c s!"duplicate `{envStr} migrationUrl` in `database {dbName}`"
            return { st with migEnvSlots := st.migEnvSlots.set env (some (← parseMigrationEndpointSpec qctx dbShort spec)), hasExplicitMigEnv := true }
      else match envStr? with
        | none =>
            if st.isManaged || st.primaryEp?.isSome || st.envSlots.prod.isSome then mkDbErr c s!"duplicate endpoint specification in `database {dbName}`"
            let (epT, secs, sp) ← parseEndpointSpec qctx dbShort spec none
            return { st with primaryEp? := some (epT, sp), secrets := secs.foldl pushUnique st.secrets }
        | some envStr =>
            if st.isManaged then mkDbErr c s!"cannot combine `managed postgres` with top-level `{envStr}` endpoint in `database {dbName}` (nest overrides under `managed postgres:`)"
            if envStr == "prod" && st.primaryEp?.isSome then mkDbErr c s!"cannot combine a default endpoint with `prod` in `database {dbName}`"
            setDbEnvSlot qctx dbName dbShort c envStr spec false { st with hasExplicitEnv := st.hasExplicitEnv || envStr != "dev" }
  | `Qed.Server.Db.dbFn =>
      let fnId : Ident := ⟨c.getArg 1⟩; let fnName := stxIdStr fnId
      if st.fns.any (·.name == fnName) then mkDbErr fnId s!"duplicate `fn {fnName}` in `database {dbName}`"
      if ["config", "ensureSchema", "ddl", "rlsDdl", "secrets", "tables", "Snap", "Tx"].contains fnName || fnName.endsWith "_rlsBool" then
        mkDbErr fnId s!"reserved name `{fnName}` cannot be used for `database` `fn`"
      let params ← Lang.foldlCmd (c.getArg 3).getSepArgs (#[] : Array (Ident × String × Term × SqlColType)) fun acc ps => do
        let pId : Ident := ⟨ps.getArg 0⟩; let pName := stxIdStr pId
        if acc.any (·.2.1 == pName) then mkDbErr pId s!"duplicate parameter `{pName}` in `database` `fn {fnName}`"
        if pName == "ctx" || pName == "row" || pName == "old" then mkDbErr pId s!"parameter `{pName}` in `database` `fn {fnName}` shadows reserved database identifier"
        let pty ← liftMacroM <| lowerSrvType (ps.getArg 2) false s!"parameter `{pName}` of `database` `fn {fnName}`"
        let (sqlTy, _, _, _) ← inferSqlColType pty
        return acc.push (pId, pName, pty.term, sqlTy)
      return { st with fns := st.fns.push { ident := fnId, name := fnName, params, bodyStx := c.getArg 8 } }
  | `Qed.Server.Db.dbTable =>
      let tbl ← parseTableClause qctx dbName st.tables c
      return { st with tables := st.tables.push tbl, secrets := tbl.encSecrets.foldl pushUnique st.secrets }
  | `Qed.Server.Db.dbBackfill => return { st with backfillClauses := st.backfillClauses.push c }
  | `Qed.Server.Db.dbInv =>
      let invId : Ident := ⟨c.getArg 1⟩; let leaf := invId.getId.eraseMacroScopes
      if st.invs.any (·.1.getId.eraseMacroScopes == leaf) then mkDbErr invId s!"duplicate invariant `{leaf}` in `database {dbName}`"
      return { st with invs := st.invs.push (invId, (c.getArg 3).getSepArgs) }
  | _ => mkDbErr c s!"unexpected clause in `database {dbName}`"

@[noinline] def elabDatabaseCmd : CommandElab := fun stx => Qed.Lang.withQedPublicScope false stx do
  let qctx ← Lang.getPureQuotCtxCmd
  let dbIdent : Ident := ⟨stx.getArg 2⟩; let dbName := dbIdent.getId; let dbShort := dbName.toString; let fullDbName := (← getCurrNamespace) ++ dbName
  let st ← Lang.foldlCmd (stx.getArg 4).getArgs {} (applyOneDbClause qctx dbIdent dbName dbShort)
  let some _ := st.envSlots.prod.orElse (fun _ => st.primaryEp?)
    | mkDbErr dbIdent s!"`database {dbName}` must specify an endpoint (e.g. `managed postgres`, `postgres ...`, `url secret(\"DATABASE_URL\")`, or `local`)"
  let resolved ← st.envSlots.mapM fun e slot? => match slot?.orElse (fun _ => st.primaryEp?) with
    | some p => pure p | none => mkDbErr dbIdent s!"`database {dbName}` is missing a `{e}` endpoint (specify `{e} ...`, a default endpoint, or use `managed postgres`)"
  if st.tables.isEmpty then mkDbErr dbIdent s!"`database {dbName}` must declare at least one `table`"
  Lang.foldlCmd st.tables () fun _ t => Lang.foldlCmd t.cols () fun _ col => do
    if let some (rtId, rcId) := col.refs? then
      let (rt, rc) := (stxIdStr rtId, stxIdStr rcId)
      let some targetTbl := st.tables.find? (·.tableName == rt) | mkDbErr rtId s!"table `{t.tableName}` column `{col.colName}` references unknown table `{rt}` in `database {dbName}`"
      unless targetTbl.cols.any (·.colName == rc) do mkDbErr rcId s!"table `{t.tableName}` column `{col.colName}` references unknown column `{rt}.{rc}`"
  Lang.foldlCmd st.fns () fun _ f =>
    if st.tables.any (·.tableName == f.name) then mkDbErr f.ident s!"`database` `fn {f.name}` conflicts with `table {f.name}` in `database {dbName}`" else pure ()
  let twoRole := st.primaryMigEp?.isSome || Qed.Cloud.DeployEnv.all.any (st.migEnvSlots.get · |>.isSome)
  if twoRole && st.isManaged then mkDbErr dbIdent s!"cannot combine `migrationUrl` with `managed postgres` in `database {dbName}`"
  let (migEp?, migEnvMap?) : Option Term × Option (Qed.Cloud.EnvMap Term) ←
    if !twoRole then pure (none, none)
    else if !st.hasExplicitMigEnv then pure (st.primaryMigEp?, none)
    else do
      let resolvedMig ← st.migEnvSlots.mapM fun e slot? => match slot?.orElse (fun _ => st.primaryMigEp?) with
        | some t => pure t
        | none =>
            if e == .dev && (match resolved.dev.2 with | .localPostgres _ => true | _ => false) then pure resolved.dev.1
            else mkDbErr dbIdent s!"`database {dbName}` is missing a `{e} migrationUrl` (specify `{e} migrationUrl ...` or a default `migrationUrl ...`)"
      pure (some resolvedMig.prod, some resolvedMig)
  let rawFnInfos : Array DbFnInfo := st.fns.map fun f => { name := f.name, params := f.params.map (·.2.1), bodyStx := f.bodyStx }
  let (resolvedFnInfos, rlsFns, definerFns) ← Lang.foldlCmd st.fns ((#[] : Array DbFnInfo), (#[] : Array RlsFnSchema), (#[] : Array (String × String × Nat))) fun (fis, rFns, dFns) f => do
    let (expBody, _) ← expandDbFnsInStx rawFnInfos #[dbShort] f.bodyStx
    let isCross := exprHasAnyIn expBody
    if isCross then validateCrossTableAnyIn st.tables expBody
    if twoRole && isCross then
      unless isSafeSqlIdent f.name do mkDbErr f.ident s!"invalid SQL identifier `{f.name}` for `SECURITY DEFINER` `database` `fn`"
      let sqlName := fitPgIdent ("qed_fn_" ++ f.name)
      let fnParams := f.params.zipIdx.map fun ((_, pn, _, _), i) => (pn, s!"${i + 1}")
      let rc : RlsRenderCtx := { tblName := "", colNames := #[], forRls := true, tables := st.tables, fnParams, dbShort }
      let some (bodySql, _) := renderSqlPredCore? rc expBody
        | mkDbErr f.bodyStx s!"cannot compile `database` `fn {f.name}` to PostgreSQL `SECURITY DEFINER` SQL: unsupported expression `{expBody.prettyPrint}`"
      let fi : DbFnInfo := { name := f.name, params := f.params.map (·.2.1), bodyStx := expBody, isCross, sqlName? := some sqlName }
      let rFn : RlsFnSchema := { name := f.name, sqlName, paramTypes := f.params.toList.map (·.2.2.2), bodySql }
      return (fis.push fi, rFns.push rFn, dFns.push (f.name, sqlName, f.params.size))
    else
      return (fis.push { name := f.name, params := f.params.map (·.2.1), bodyStx := expBody, isCross }, rFns, dFns)
  let dbLbl := s!"database `{dbName}`"
  Lang.elabPureCmd (Lang.mkMarkerThmPure (mkIdentFrom dbIdent (dbName ++ `_qed_database_marker))) (what := dbLbl) (ref? := some dbIdent.raw)
  Lang.foldlCmd st.tables () fun _ t => elabRowStructAndCodecs (mkIdentFrom t.ident (dbName ++ t.ident.getId)) t.cols
  let anyPolicyCross := resolvedFnInfos.any (·.isCross) || st.tables.any fun t =>
    (t.readPols ++ t.insertPols ++ t.updatePols ++ t.deletePols ++ t.countPols ++ t.readMetaPols ++ t.colReadPols.flatMap (·.exprs)).any exprHasAnyIn
  let (snapTyId?, snapConst?) ← if st.tables.size >= 2 || anyPolicyCross then do
      let snapId := mkIdentFrom dbIdent (dbName ++ `Snap); let sFIds := st.tables.map (·.ident)
      Lang.elabPureCmd (what := dbLbl) (ref? := some dbIdent.raw) do
        let sFTys ← Lang.mapPQ st.tables fun t => mkAppC ``List #[mkIdentFrom t.ident (dbName ++ t.ident.getId)]
        `(command| structure $snapId where $[$sFIds:ident : $sFTys:term]*)
      pure (some snapId, some (fullDbName ++ `Snap))
    else pure (none, none)
  Lang.foldlCmd (st.fns.zip resolvedFnInfos) () fun _ (f, fi) => do
    let (ctxVar, snapVar, dummyRow) := (mkIdent `_ctx, mkIdent `_dbSnap, mkIdent `_row)
    let lowered ← lowerDbExpr qctx #[] dummyRow none (some ctxVar) true fi.bodyStx st.tables (if fi.isCross then snapTyId?.map (fun _ => snapVar) else none) (initLocals := fi.params) (allowRow := false)
    let fnDeclId := mkIdentFrom f.ident (dbName ++ f.ident.getId)
    let pIds := (if fi.isCross then #[snapVar] else #[]) ++ #[ctxVar] ++ f.params.map (·.1)
    let pTys : Array Term := (if fi.isCross then #[snapTyId?.get!] else #[]) ++ #[mkCIdent ``Qed.Server.RequestCtx] ++ f.params.map (·.2.2.1)
    let fnLbl := s!"`database` `fn {f.name}`"
    Lang.elabPureCmd (what := fnLbl) (ref? := some f.ident.raw) `(command| @[simp] abbrev $fnDeclId $[($pIds:ident : $pTys:term)]* : Prop := $lowered)
    if fi.sqlName?.isSome then
      let loweredBool ← lowerDbExpr qctx #[] dummyRow none (some ctxVar) false fi.bodyStx st.tables (snapTyId?.map (fun _ => snapVar)) (initLocals := fi.params) (allowRow := false)
      let fnBoolId := mkIdentFrom f.ident (dbName ++ Name.mkSimple s!"{f.name}_rlsBool")
      Lang.elabPureCmd (what := fnLbl) (ref? := some f.ident.raw) `(command| def $fnBoolId $[($pIds:ident : $pTys:term)]* : Bool := $loweredBool)
  let (tableInfos, tableSchemaTerms, rlsGraphNodes) ← Lang.foldlCmd st.tables (#[], #[], #[]) fun (infos, schTs, gNodes) t => do
    let (info, schT, gNode) ← elabTableBody qctx dbName fullDbName dbShort resolvedFnInfos twoRole definerFns st.tables snapTyId? t
    liftTermElabM Meta.resetCache
    return (infos.push info, schTs.push schT, gNodes.push gNode)
  validatePostgresRlsGraph dbName rlsGraphNodes twoRole
  elabAllTableExamples qctx dbName st.tables tableInfos snapTyId?
  let backfillTerms ← Lang.mapCmd st.backfillClauses (elabBackfillClause qctx dbName tableInfos)
  Lang.elabPureCmds (mkDbTailCmdsPure dbIdent dbName fullDbName dbShort st.tables resolved (st.envSlots.dev.map Prod.fst) st.hasExplicitEnv st.isManaged st.secrets migEp? migEnvMap? rlsFns tableSchemaTerms backfillTerms) (what := dbLbl) (ref? := some dbIdent.raw)
  let mkDb (s : Name) := mkIdentFrom dbIdent (dbName ++ s)
  let dbUnfolds : Array Name := #[fullDbName ++ `secrets, fullDbName ++ `tables] ++
    st.tables.flatMap fun t => #[fullDbName ++ t.ident.getId ++ `metaColNames, fullDbName ++ t.ident.getId ++ `policies]
  Lang.foldlCmd st.invs () fun _ (invId, exprs) =>
    Elab.withEnableInfoTree false <| Qed.Verify.Core.elabStaticMetaInv dbShort (fullDbName ++ invId.getId.eraseMacroScopes) #[("secrets", mkDb `secrets), ("tables", mkDb `tables)] dbUnfolds invId exprs
  modifyEnv fun env => databaseRegistry.addEntry env {
    dbName := fullDbName, shortName := dbShort, configConst := fullDbName ++ `config, ensureSchemaConst := fullDbName ++ `ensureSchema,
    snapTypeConst? := snapConst?, secrets := st.secrets, hasDevFallback := st.envSlots.dev.isSome, isManaged := st.isManaged, usesTwoRoleRls := twoRole,
    envSpecs := { dev := resolved.dev.2, preview := resolved.preview.2, staging := resolved.staging.2, prod := resolved.prod.2 },
    tables := tableInfos, fns := resolvedFnInfos }

end DbElabImpl

initialize do
  Qed.Diag.addBuiltinCat `dbClause
  Qed.Diag.addBuiltinCat `dbTableClause
  Qed.Diag.addBuiltinLead `dbTableClause ``dbTableClauseP dbTableClauseP
  Qed.Diag.addBuiltinLead `dbClause ``dbClauseP dbClauseP
  Qed.Diag.addBuiltinLead `command ``databaseCmd databaseCmd
  Lean.Elab.Command.commandElabAttribute.addBuiltin ``databaseCmd ``elabDatabaseCmd elabDatabaseCmd
  Lean.Elab.Tactic.tacticElabAttribute.addBuiltin ``qedDbProveTac ``elabQedDbProve elabQedDbProve

end Qed.Server.Db

end
