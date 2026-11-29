import Lean
import Qed.Lang
import Qed.Verify.Core
import Qed.Schema.Registry
import Qed.Server.Registry
import Qed.Server.Core
import Qed.Server.Syntax
import Qed.Server.Db.Core
import Qed.Server.Db.Runtime
import Qed.Server.Db.QueryLower

namespace Qed.Server.Db

/-! ## `qedDbProve` Tactic (Decoupled from `QueryLower.lean`) -/

open Lean Meta Elab Tactic in
@[noinline, tactic qedDbProveTac] def elabQedDbProve : Tactic := fun stx => do
  let unfoldNames ← liftMetaM <| Qed.Verify.Core.mapMeta (stx.getArg 2).getSepArgs fun id => resolveGlobalConstNoOverload id
  let simpNames := Qed.Verify.Core.dbBaseSimpNames.push ``eq_self; let simprocs := #[``Qed.Server.qedReduceStrLen]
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

declare_syntax_cat dbClause
declare_syntax_cat dbTableClause

section DbParsers
open Lean Parser Qed.Lang

private def dbEnvName : Parser := identEq `dev <|> identEq `preview <|> identEq `staging <|> identEq `prod
private def dbExpr : Parser := categoryParser `qedExpr 0
private def dbIndented (msg : String) (p : Parser) : Parser := ":" >> checkColGt msg >> many1Indent p
private def dbEp1 (k n : Name) (p : Parser) : Parser := node k (atomic (identEq n) >> p)
private def dbNode (k : Name) (p : Parser) : Parser := node k (withPosition p)

private def dbEndpointSpec : Parser :=
  dbEp1 `Qed.Server.Db.epUrl `url qedEnvRef <|>
  dbEp1 `Qed.Server.Db.epPostgres `postgres qedEnvRef <|>
  node `Qed.Server.Db.epLocal (atomic (symbol "local") >> optional (checkLineEq >> strLit))

private def dbColMod : Parser :=
  node `Qed.Server.Db.modSimple (atomic (identEq `primary_key <|> identEq `immutable <|> identEq `unique)) <|>
  node `Qed.Server.Db.modRefs (atomic (identEq `references) >> ident >> "(" >> ident >> ")" >>
    optional (checkLineEq >> identEq `on_delete >> (identEq `cascade <|> identEq `set_null <|> identEq `restrict)))

private def dbPolicyOp : Parser := node `Qed.Server.Db.policyOp
  (identEq `read <|> identEq `write <|> identEq `insert <|> identEq `update <|> identEq `delete <|> identEq `count <|> identEq `read_meta)
private def dbTransEdge : Parser := node `Qed.Server.Db.transEdge (sepBy1 (categoryParser `qedExpr 55) "->")
private def dbEncColTy : Parser := node `Qed.Server.Db.encColTy
  (atomic (identEq `encrypted >> checkNoWsBefore "" >> "(") >> categoryParser `qedType 91 >> "," >> identEq `key >> "=" >> qedEnvRef >>
    optional ("," >> identEq `prevKeys >> "=" >> "[" >> sepBy qedEnvRef "," >> "]") >> ")" >> optional "?")
private def dbAssignItem : Parser := node `Qed.Server.Db.assignItem (ident >> "=" >> dbExpr)
private def dbFnParam : Parser := node `Qed.Server.Db.dbFnParam (ident >> ":" >> categoryParser `qedType 91)
private def dbPolicyExItem : Parser :=
  node `Qed.Server.Db.polExKv (withPosition (atomic ((identEq `user <|> identEq `role <|> identEq `session <|> identEq `principal <|> identEq `ctx <|> identEq `row <|> identEq `old) >> "=") >> dbExpr)) <|>
  node `Qed.Server.Db.polExSnap (withPosition (atomic (identEq `snap >> ident >> "=") >> dbExpr))

private def dbIndexMethod : Parser :=
  node `Qed.Server.Db.idxMethod (ident >> optional (checkNoWsBefore "" >> "(" >> ident >> ")"))

@[dbTableClause_parser] def dbTableClauseP : Parser := opaqueP (
  dbNode `Qed.Server.Db.tblColReadPolicy (atomic (identEq `policy >> identEq `read >> checkNoWsBefore "" >> "(") >>
    sepBy1 ident "," >> ")" >> optional (symbol "by" >> sepBy1 ident ",") >> kw "requires" >> sepBy1 dbExpr ",") <|>
  dbNode `Qed.Server.Db.tblPolicy (atomic (identEq `policy) >> sepBy1 dbPolicyOp "," >> kw "requires" >> sepBy1 dbExpr ",") <|>
  dbNode `Qed.Server.Db.tblTransInv (atomic (identEq `invariant >> ident >> ":" >> identEq `transition) >> categoryParser `qedExpr 90 >> ":" >> sepBy1 dbTransEdge ",") <|>
  dbNode `Qed.Server.Db.tblInv (atomic (identEq `invariant >> ident >> ":") >> notFollowedBy (identEq `transition) "transition" >> sepBy1 dbExpr ",") <|>
  dbNode `Qed.Server.Db.tblPrimaryKey (atomic (identEq `primary_key >> "(") >> sepBy1 ident "," >> ")") <|>
  dbNode `Qed.Server.Db.tblUnique (atomic (identEq `unique >> "(") >> sepBy1 dbExpr "," >> ")" >>
    optional (checkLineEq >> symbol "where" >> sepBy1 dbExpr ",")) <|>
  dbNode `Qed.Server.Db.tblIndex (atomic (identEq `index >> "(") >> sepBy1 dbExpr "," >> ")" >>
    optional (checkLineEq >> notFollowedBy (symbol "where") "where" >> dbIndexMethod) >>
    optional (checkLineEq >> symbol "where" >> sepBy1 dbExpr ",")) <|>
  dbNode `Qed.Server.Db.tblTransEx (atomic ((symbol "example" <|> identEq `rejects) >> identEq `transition >> ident >> ":") >>
    categoryParser `qedExpr 55 >> "->" >> (sepBy1 (atomic dbAssignItem) "," <|> dbExpr)) <|>
  dbNode `Qed.Server.Db.tblPolEx (atomic ((symbol "example" <|> identEq `rejects) >> dbPolicyOp >> ident >> ":") >>
    checkColGt "expected indented policy example clauses" >> many1Indent dbPolicyExItem) <|>
  dbNode `Qed.Server.Db.tblRowEx (atomic ((symbol "example" <|> identEq `rejects) >> ident) >> optional (symbol "from" >> ident) >> ":" >> sepBy1 dbAssignItem ",") <|>
  dbNode `Qed.Server.Db.tblCol (notFollowedBy (identEq `policy <|> identEq `index <|> atomic (identEq `primary_key >> "(") <|> atomic (identEq `unique >> "(") <|> identEq `invariant <|> symbol "example" <|> identEq `rejects) "column" >>
    ident >> ":" >> (dbEncColTy <|> categoryParser `qedType 91) >> many (checkLineEq >> dbColMod) >> optional (checkLineEq >> symbol "where" >> sepBy1 dbExpr ",")))

private def dbManagedSubClause : Parser :=
  dbNode `Qed.Server.Db.managedPreviewEphemeral (atomic (identEq `preview >> identEq `ephemeral)) <|>
  dbNode `Qed.Server.Db.managedEnvOverride (atomic (dbEnvName >> notFollowedBy (identEq `ephemeral) "ephemeral") >> dbEndpointSpec)

@[dbClause_parser] def dbClauseP : Parser := opaqueP (
  dbNode `Qed.Server.Db.dbManaged (atomic (identEq `managed >> identEq `postgres) >> optional (dbIndented "expected indented `managed postgres:` clauses" dbManagedSubClause)) <|>
  dbNode `Qed.Server.Db.dbEnvEp (atomic dbEnvName >> dbEndpointSpec) <|>
  dbNode `Qed.Server.Db.dbPrimaryEp dbEndpointSpec <|>
  dbNode `Qed.Server.Db.dbBackfill (atomic (identEq `backfill) >> ident >> identEq `set >> "{" >> sepBy1 dbAssignItem "," >> "}" >> optional (checkLineEq >> symbol "where" >> dbExpr)) <|>
  dbNode `Qed.Server.Db.dbInv (atomic (identEq `invariant >> ident >> ":") >> sepBy1 dbExpr ",") <|>
  dbNode `Qed.Server.Db.dbFn (atomic (identEq `fn >> ident >> checkNoWsBefore "" >> "(") >> sepBy dbFnParam "," >> ")" >>
    optional (" -> " >> identEq `Bool) >> ":" >> (checkLineEq <|> checkColGt "expected indented `database` `fn` body") >>
    optional (symbol "return") >> dbExpr) <|>
  dbNode `Qed.Server.Db.dbTable (atomic (identEq `table) >> ident >> dbIndented "expected indented `table` columns/policies" (categoryParser `dbTableClause 0)))

@[command_parser] def databaseCmd : Parser := opaqueP (
  node `Qed.Server.Db.databaseCmd (optional Command.docComment >> withPosition (atomic (identEq `database >> ident >> ":") >> checkColGt "expected indented `database` clauses" >> many1Indent (categoryParser `dbClause 0))))

end DbParsers

/-! ## `database` Command Elaborator -/

open Qed.Lang

private structure ParsedCol where
  ident : Lean.Ident
  colName : String
  tyTerm : Lean.Term
  sqlColType : SqlColType
  isNullable : Bool
  isNat : Bool
  isBytes : Bool
  isPrimaryKey : Bool
  isImmutable : Bool
  isUnique : Bool
  refs? : Option (Lean.Ident × Lean.Ident)
  onDelete : OnDeleteAction := .noAction
  enumVariants? : Option (Array String) := none
  encKey? : Option DbEncKeyInfo := none
  whereExprs : Array Lean.Syntax
deriving Inhabited

private structure ParsedColReadPolicy where
  cols   : Array Lean.Ident
  byCols : Array Lean.Ident := #[]
  exprs  : Array Lean.Syntax
deriving Inhabited

private structure ParsedDbFn where
  ident   : Lean.Ident
  name    : String
  params  : Array (Lean.Ident × String × Lean.Term)
  bodyStx : Lean.Syntax

private structure ParsedIndex where
  ref        : Lean.Syntax
  exprStxs   : Array Lean.Syntax
  isUnique   : Bool := false
  method?    : Option (Lean.Ident × Option Lean.Ident) := none
  whereExprs : Array Lean.Syntax := #[]
deriving Inhabited

private structure ParsedTable where
  ident : Lean.Ident
  tableName : String
  cols : Array ParsedCol := #[]
  encSecrets : Array String := #[]
  readPols : Array Lean.Syntax := #[]
  insertPols : Array Lean.Syntax := #[]
  updatePols : Array Lean.Syntax := #[]
  deletePols : Array Lean.Syntax := #[]
  countPols : Array Lean.Syntax := #[]
  readMetaPols : Array Lean.Syntax := #[]
  colReadPols : Array ParsedColReadPolicy := #[]
  singleInvs : Array Lean.Syntax := #[]
  transInvs : Array Lean.Syntax := #[]
  rawNamedInvs : Array (Lean.Ident × Array Lean.Syntax) := #[]
  metaInvs : Array (Lean.Ident × Array Lean.Syntax) := #[]
  examples : Array Lean.Syntax := #[]
  otherExs : Array Lean.Syntax := #[]
  transChains : Array (Lean.Syntax × Array (Array Lean.Syntax)) := #[]
  tablePrimaryKey : Array Lean.Ident := #[]
  indexes : Array ParsedIndex := #[]

section DbElabImpl
open Lean Elab Command

@[noinline] private def parseEndpointSpec (qctx : PureQuotCtx) (defaultLocalName : String) (stx : Syntax)
    (pinEnv? : Option Qed.Cloud.DeployEnv := none) : CommandElabM (Term × Array String × Qed.Cloud.DbEnvSpec) := do
  let scope : Qed.Cloud.SecretScope := pinEnv?.elim .envScoped .pinned
  let mkEp (ctor : Name) (args : Array Term) := qctx.runPure (mkAppC ctor args)
  match stx.getKind with
  | `Qed.Server.Db.epUrl | `Qed.Server.Db.epPostgres =>
      let isPg := stx.getKind == `Qed.Server.Db.epPostgres
      let er ← parseQedEnvRef "database" (stx.getArg 1)
      let secs := if er.isSecret then #[er.envKey] else #[]
      let ref : Qed.Cloud.SecretRef := { envVar := er.envKey, scope }
      return (mkEp (if isPg then `Qed.Server.Db.DbEndpoint.postgresEnv else `Qed.Server.Db.DbEndpoint.urlEnv) #[quote er.envKey], secs,
        if isPg then .byoPostgres ref else .byoUrl ref)
  | `Qed.Server.Db.epLocal =>
      let optName := stx.getArg 1
      let nm := if optName.getNumArgs == 1 then (⟨optName.getArg 0⟩ : TSyntax `str).getString else defaultLocalName
      return (mkEp `Qed.Server.Db.DbEndpoint.localPostgres #[Syntax.mkStrLit nm], #[], .localPostgres nm)
  | _ => mkDbErr stx "unexpected database endpoint specification"

private partial def unwrapFieldTypeName (e : Expr) : MetaM Name := do
  let e' ← Meta.whnf e
  if e'.isAppOfArity ``Qed.Field 2 then unwrapFieldTypeName e'.getAppArgs[0]! else pure (e'.constName?.getD .anonymous)

private def inferScalarSqlType (base : Name) (vectorDim? : Option Nat) : SqlColType × Bool × Bool :=
  match base, vectorDim? with
  | `Qed.Vector, some d => (.vector d, false, false)
  | `Nat, _ => (.int, true, false)
  | `Int, _ => (.int, false, false)
  | `Bool, _ => (.bool, false, false)
  | `Float, _ => (.float, false, false)
  | `Bytes, _ | `ByteArray, _ => (.bytes, false, true)
  | `Timestamp, _ | `Qed.Timestamp, _ => (.timestamptz, false, false)
  | `Uuid, _ | `Qed.Uuid, _ => (.uuid, false, false)
  | `Json, _ | `Qed.Json, _ => (.jsonb, false, false)
  | _, _ => (.text, false, false)

private def inferSqlColType (pty : LoweredQedType) : CommandElabM (SqlColType × Bool × Bool × Bool) := do
  let isArr := pty.mods.any (· == .array)
  if isArr then
    let (elemTy, _, _) := inferScalarSqlType pty.baseName pty.vectorDim?
    return (.array elemTy, pty.isOption, false, false)
  let mut base := pty.baseName
  if !#[`Nat, `Int, `Bool, `Float, `Bytes, `ByteArray, `String, `Date, `Timestamp, `Qed.Timestamp, `Uuid, `Qed.Uuid, `Json, `Qed.Json, `Qed.Vector].contains base then
    if let some r ← liftTermElabM (try pure (some (← unwrapFieldTypeName (← Term.elabType (pty.innerOpt?.getD pty.term)))) catch _ => pure none) then base := r
  let (sqlTy, isN, isB) := inferScalarSqlType base pty.vectorDim?
  pure (sqlTy, pty.isOption, isN, isB)

private def exprHasAnyIn (stx : Syntax) : Bool := stxAny (·.getKind == ``qedAnyIn) stx

private partial def validateCrossTableAnyIn (tables : Array ParsedTable) (stx : Syntax) : CommandElabM Unit := do
  if stx.getKind == ``qedAnyIn then
    unless (stx.getArg 1).isIdent do mkDbErr (stx.getArg 1) "cross-table `any <alias> in <table>:` expects a plain table alias identifier"
    let aliasId : Ident := ⟨stx.getArg 1⟩; let aliasStr := aliasId.getId.eraseMacroScopes.toString
    unless isSafeSqlIdent aliasStr do mkDbErr aliasId s!"invalid SQL alias `{aliasStr}` in `any {aliasStr} in ...`"
    let tgt := unwrapParens1 (stx.getArg 3)
    unless tgt.getKind == ``qedIdent do mkDbErr tgt "cross-table `any <alias> in <table>:` expects a sibling table name from the same `database`"
    let tblName := (tgt.getArg 0).getId.eraseMacroScopes.toString
    let some subTbl := tables.find? (·.tableName == tblName) | mkDbErr tgt s!"unknown table `{tblName}` in cross-table `any {aliasStr} in {tblName}:`"
    let body := stx.getArg 5
    Lang.foldlCmd subTbl.cols () fun _ col => do
      if col.encKey?.isSome then
        if stxAny (fun s => match extractDottedChain? s with | some [a, c] => a == aliasStr && c == col.colName | _ => false) body then
          mkDbErr body s!"cannot reference encrypted column `{tblName}.{col.colName}` inside cross-table `any {aliasStr} in {tblName}:` predicate"
    validateCrossTableAnyIn tables body
  else Lang.foldlCmd stx.getArgs () fun _ ch => validateCrossTableAnyIn tables ch

@[noinline] private partial def lowerDbExpr (qctx : PureQuotCtx) (colNames : Array String) (rowVar : Ident)
    (oldVar? ctxVar? : Option Ident) (asProp : Bool) (stx : Syntax)
    (tables : Array ParsedTable := #[]) (snapVar? : Option Ident := none)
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
            else if locals.contains rs then pure (qctx.runPure (foldProjTerms ref ⟨mkIdentFrom ref root⟩ rest))
            else if rs == "row" then
              if !allowRow then mkDbErr ref "`row` is not in scope inside `database` `fn` (pass needed row fields as parameters)"
              pure (qctx.runPure (foldProjTerms ref ⟨rowVar.raw⟩ rest))
            else if rs == "old" && !rest.isEmpty && oldVar?.isSome then
              pure (qctx.runPure (foldProjTerms ref ⟨oldVar?.get!.raw⟩ rest))
            else if rs == "ctx" then
              let some cv := ctxVar? | mkDbErr ref "`ctx` is only in scope inside `policy ... requires ...` and `database` `fn`"
              pure (qctx.runPure (foldProjTerms ref ⟨cv.raw⟩ rest))
            else if allowRow && colNames.contains rs then pure (qctx.runPure do foldProjTerms ref (← `($rowVar.$(mkIdentFrom ref root))) rest)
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
            let some ov := oldVar? | mkDbErr ref "`old(...)` is only allowed inside two-state table `invariant` and `policy update` clauses"
            return some (← liftM <| lowerDbExpr qctx colNames ov none ctxVar? (mode == .propInv) arg tables snapVar? initLocals allowRow)
          else return some (qctx.runPure (mkAppC `Option.some #[← go .val arg]))
      return none
    withLocals := fun names k => withReader (· ++ names) k }
  (lowerQedExpr hooks (if asProp then .propInv else .val) stx).run initLocals

private def quoteSqlLit (s : String) : String := "'" ++ s.replace "'" "''" ++ "'"

private def extractStrLitNoNul? (s : Syntax) : Option String :=
  let u := unwrapParens1 s
  if u.getKind == ``qedLitStr then
    let raw := (⟨u.getArg 0⟩ : TSyntax `str).getString
    if raw.any (· == '\x00') then none else some raw
  else none

private def renderPrincipalCallLit? (s : Syntax) : Option String :=
  let u := unwrapParens1 s
  if u.getKind == ``qedCall && (u.getArg 0).getKind == ``qedDotIdent then
    let tag := ((u.getArg 0).getArg 1).getId.eraseMacroScopes.toString
    let args := (u.getArg 2).getSepArgs
    if ["user", "system"].contains tag && args.size == 1 && args[0]!.getKind == ``qedCallArgPos then
      (extractStrLitNoNul? (args[0]!.getArg 0)).map fun raw => quoteSqlLit s!"{tag}:{raw}"
    else none
  else none

private def renderSqlLit? (s : Syntax) : Option String :=
  let u := unwrapParens1 s; let uk := u.getKind
  if uk == ``qedLitNum then some (toString (⟨u.getArg 0⟩ : TSyntax `num).getNat)
  else if uk == ``qedLitStr || uk == ``qedDotIdent then
    let raw := if uk == ``qedLitStr then (⟨u.getArg 0⟩ : TSyntax `str).getString else (u.getArg 1).getId.eraseMacroScopes.toString
    if raw.any (· == '\x00') then none else some (quoteSqlLit raw)
  else renderPrincipalCallLit? u

private def claimsJsonbSql : String := "COALESCE(NULLIF(current_setting('qed.claims', true), ''), '{}')::jsonb"

private def renderClaimExpr? (k : String) : Option String :=
  if k.any (· == '\x00') then none
  else if k == "verified" then some s!"COALESCE(({claimsJsonbSql} ->> 'verified'), ({claimsJsonbSql} ->> 'email_verified'))"
  else some s!"({claimsJsonbSql} ->> {quoteSqlLit k})"

private def isClaimSql (s : String) : Bool := Qed.Str.containsBytes s "current_setting('qed.claims', true)"
private def isUserIdSql (s : String) : Bool := s == "current_setting('qed.user_id', true)"
private def isPrincipalSql (s : String) : Bool := s == "current_setting('qed.principal', true)"

private def mergeUnique (a b : Array String) : Array String := b.foldl pushUnique a

private def mapOptArr {α β : Type} (xs : Array α) (f : α → Option β) : Option (Array β) :=
  let rec go : Nat → Array β → Option (Array β)
    | 0, acc => some acc
    | r + 1, acc => let i := xs.size - (r + 1); if h : i < xs.size then match f xs[i] with | some v => go r (acc.push v) | none => none else some acc
  go xs.size (Array.mkEmpty xs.size)

private structure RlsRenderCtx where
  tblName     : String
  colNames    : Array String
  forRls      : Bool
  triggerMode : Bool := false
  inOld       : Bool := false
  tables      : Array ParsedTable := #[]
  subAliases  : Array (String × Array String) := #[]

private def isAnonDot (s : Syntax) : Bool :=
  let u := unwrapParens1 s; u.getKind == ``qedDotIdent && (u.getArg 1).getId.eraseMacroScopes == `anonymous

private partial def renderSqlPredCore? (rc : RlsRenderCtx) (stx : Syntax) : Option (String × Array String) :=
  let recR := renderSqlPredCore? rc
  let k := stx.getKind
  if k == ``qedLitNum || k == ``qedLitStr || k == ``qedDotIdent then
    (renderSqlLit? stx).map (·, #[])
  else if rc.forRls && k == ``qedAnyIn then do
    guard (stx.getArg 1).isIdent
    let aliasStr := (stx.getArg 1).getId.eraseMacroScopes.toString; guard (isSafeSqlIdent aliasStr)
    let tgt := unwrapParens1 (stx.getArg 3); guard (tgt.getKind == ``qedIdent)
    let subTblName := (tgt.getArg 0).getId.eraseMacroScopes.toString
    let subTbl ← rc.tables.find? (·.tableName == subTblName)
    let subCols := subTbl.cols.foldl (init := #[]) fun acc c => if c.encKey?.isNone then acc.push c.colName else acc
    let (bodySql, bodyRefs) ← renderSqlPredCore? { rc with subAliases := rc.subAliases.push (aliasStr, subCols) } (stx.getArg 5)
    some (s!"EXISTS (SELECT 1 FROM \"{subTblName}\" AS \"{aliasStr}\" WHERE {bodySql})", pushUnique bodyRefs subTblName)
  else if k == ``qedCall then
    let callArgs := (stx.getArg 2).getSepArgs
    if rc.triggerMode && extractDottedChain? (stx.getArg 0) == some ["old"] && callArgs.size == 1 && callArgs[0]!.getKind == ``qedCallArgPos then
      renderSqlPredCore? { rc with inOld := true } (callArgs[0]!.getArg 0)
    else if let some inner := extractSomeCall? stx then
      recR inner
    else if let some lit := if rc.forRls then renderPrincipalCallLit? stx else none then
      some (lit, #[])
    else match matchMethodCall? stx with
      | some (recv, meth, args) =>
          if rc.forRls && extractDottedChain? recv == some ["ctx"] then
            if meth == "claim" && args.size == 1 && args[0]!.getKind == ``qedCallArgPos then
              (extractStrLitNoNul? (args[0]!.getArg 0)).bind fun key => (renderClaimExpr? key).map (·, #[])
            else if meth == "hasClaim" && args.size == 2 && args[0]!.getKind == ``qedCallArgPos && args[1]!.getKind == ``qedCallArgPos then
              (extractStrLitNoNul? (args[0]!.getArg 0)).bind fun key =>
                (extractStrLitNoNul? (args[1]!.getArg 0)).bind fun val =>
                  (renderClaimExpr? key).map fun ce => (s!"({ce} IS NOT DISTINCT FROM {quoteSqlLit val})", #[])
            else none
          else if args.isEmpty && (meth == "toLower" || meth == "toUpper") then
            (recR recv).map fun (s, r) => ((if meth == "toLower" then "LOWER(" else "UPPER(") ++ s ++ ")", r)
          else if args.size == 1 && args[0]!.getKind == ``qedCallArgPos then
            let arg0 := args[0]!.getArg 0
            if meth == "startsWith" then
              (recR recv).bind fun (s1, r1) => (recR arg0).map fun (s2, r2) => (s!"STARTS_WITH({s1}, {s2})", mergeUnique r1 r2)
            else if meth == "contains" then
              (recR recv).bind fun (s1, r1) => (recR arg0).map fun (s2, r2) => (s!"(STRPOS({s1}, {s2}) > 0)", mergeUnique r1 r2)
            else if meth == "ilike" then
              (recR recv).bind fun (s1, r1) => (recR arg0).map fun (s2, r2) => (s!"({s1} ILIKE {s2} ESCAPE '!')", mergeUnique r1 r2)
            else if meth == "endsWith" then
              (recR recv).bind fun (s1, r1) => (extractStrLitNoNul? arg0).map fun raw => (s!"({s1} LIKE {quoteSqlLit ("%" ++ escapeLikePattern raw)} ESCAPE '!')", r1)
            else none
          else none
      | none => none
  else if k == ``qedParen then
    let args := (stx.getArg 1).getSepArgs
    if args.size == 1 then (recR args[0]!).map fun (s, r) => ("(" ++ s ++ ")", r) else none
  else if k == ``qedIdent || k == ``qedProj then
    let qualCol (c : String) (forceOld : Bool := false) :=
      if rc.triggerMode then (if forceOld || rc.inOld then "OLD.\"" else "NEW.\"") ++ c ++ "\""
      else if rc.forRls then "\"" ++ rc.tblName ++ "\".\"" ++ c ++ "\""
      else "\"" ++ c ++ "\""
    let revAl := rc.subAliases.reverse
    match matchRowColRef? (fun rv => rv == "row" || (rc.triggerMode && rv == "old") || revAl.any (·.1 == rv)) (rc.colNames.contains ·) stx with
    | some (some al, col, isLen) =>
        if let some (_, alCols) := revAl.find? (·.1 == al) then
          if alCols.contains col then
            let base := "\"" ++ al ++ "\".\"" ++ col ++ "\""
            some (if isLen then "LENGTH(" ++ base ++ ")" else base, #[])
          else none
        else if (al == "row" || (rc.triggerMode && al == "old")) && rc.colNames.contains col then
          let base := qualCol col (al == "old")
          some (if isLen then "LENGTH(" ++ base ++ ")" else base, #[])
        else none
    | some (none, col, isLen) =>
        let base := qualCol col
        some (if isLen then "LENGTH(" ++ base ++ ")" else base, #[])
    | none =>
        match extractDottedChain? stx with
        | some ["true"] => some ("TRUE", #[])
        | some ["false"] => some ("FALSE", #[])
        | some ["ctx", "userId"] => if rc.forRls then some ("current_setting('qed.user_id', true)", #[]) else none
        | some ["ctx", "principal"] => if rc.forRls then some ("current_setting('qed.principal', true)", #[]) else none
        | some ["ctx", "emailVerified"] =>
            if rc.forRls then some (s!"(({claimsJsonbSql} ->> 'email_verified') IS NOT DISTINCT FROM 'true')", #[]) else none
        | some ["ctx", "isAuthenticated"] =>
            if rc.forRls then some ("(current_setting('qed.user_id', true) IS NOT NULL AND current_setting('qed.user_id', true) <> '')", #[]) else none
        | _ =>
            if k == ``qedProj && (stx.getArg 2).isIdent then
              match (stx.getArg 2).getId.eraseMacroScopes with
              | `length => (recR (stx.getArg 0)).map fun (s, r) => ("LENGTH(" ++ s ++ ")", r)
              | `toLower => (recR (stx.getArg 0)).map fun (s, r) => ("LOWER(" ++ s ++ ")", r)
              | `toUpper => (recR (stx.getArg 0)).map fun (s, r) => ("UPPER(" ++ s ++ ")", r)
              | _ => none
            else none
  else if k == ``qedAdd || k == ``qedSub || k == ``qedMul then do
    let (s1, r1) ← recR (stx.getArg 0)
    let (s2, r2) ← recR (stx.getArg 2)
    let op := if k == ``qedAdd then " + " else if k == ``qedSub then " - " else " * "
    return ("(" ++ s1 ++ op ++ s2 ++ ")", mergeUnique r1 r2)
  else if k == ``qedNeg then
    (recR (stx.getArg 1)).map fun (s, r) => ("(-" ++ s ++ ")", r)
  else if k == ``qedAnd || k == ``qedOr then do
    let (s1, r1) ← recR (stx.getArg 0)
    let (s2, r2) ← recR (stx.getArg 2)
    return ("(" ++ s1 ++ (if k == ``qedAnd then " AND " else " OR ") ++ s2 ++ ")", mergeUnique r1 r2)
  else if k == ``qedCoalesce then do
    let (s1, r1) ← recR (stx.getArg 0)
    let (s2, r2) ← recR (stx.getArg 2)
    return ("COALESCE(" ++ s1 ++ ", " ++ s2 ++ ")", mergeUnique r1 r2)
  else if k == ``qedNot then
    (recR (stx.getArg 1)).map fun (s, r) => ("(NOT " ++ s ++ ")", r)
  else if k == ``qedCmp then do
    let links := (stx.getArg 1).getArgs; if links.isEmpty then none
    let rec goLinks : Nat → Syntax → Array String → Array String → Option (Array String × Array String)
      | 0, _, parts, refs => some (parts, refs)
      | r + 1, lhs, parts, refs =>
          let i := links.size - (r + 1)
          if h : i < links.size then do
            let lk := links[i]; let opStr := cmpOpKind (lk.getArg 0); let rhs := lk.getArg 1
            let (part, pRefs) ←
              if (opStr == "==" || opStr == "!=") && (isNoneIdent? rhs || isNoneIdent? lhs) then do
                let target := if isNoneIdent? rhs then lhs else rhs
                let (eSql, eRefs) ← recR target
                let sql :=
                  if rc.forRls && isUserIdSql eSql then
                    if opStr == "!=" then s!"({eSql} IS NOT NULL AND {eSql} <> '')" else s!"({eSql} IS NULL OR {eSql} = '')"
                  else if opStr == "!=" then s!"({eSql} IS NOT NULL)" else s!"({eSql} IS NULL)"
                pure (sql, eRefs)
              else if opStr == "in" || opStr == "not in" then do
                let (l, lRefs) ← recR lhs
                let isPrin := rc.forRls && isPrincipalSql l
                let isClaim := rc.forRls && isClaimSql l
                let uArr := unwrapParens1 rhs; guard (uArr.getKind == ``qedArrLit)
                let items ← mapOptArr (uArr.getArg 1).getSepArgs fun s =>
                  if isPrin && isAnonDot s then some "''"
                  else if isClaim then renderSqlLit? ((extractSomeCall? s).getD s)
                  else renderSqlLit? s
                let sql :=
                  if items.isEmpty then (if opStr == "in" then (if rc.forRls then "FALSE" else "0") else (if rc.forRls then "TRUE" else "1"))
                  else if isClaim && opStr == "not in" then s!"({l} IS NULL OR {l} NOT IN ({String.intercalate ", " items.toList}))"
                  else s!"({l} {if opStr == "in" then "IN" else "NOT IN"} ({String.intercalate ", " items.toList}))"
                pure (sql, lRefs)
              else do
                let (_, op) ← matchSqlCmpOp? opStr
                let (l, lRefs, r, rRefs) ←
                  if rc.forRls && isAnonDot lhs then do
                    let (r0, rR) ← recR rhs
                    guard (isPrincipalSql r0)
                    pure ("''", #[], r0, rR)
                  else do
                    let (l0, lR) ← recR lhs
                    if rc.forRls && isPrincipalSql l0 && isAnonDot rhs then
                      pure (l0, lR, "''", #[])
                    else do
                      let (r0, rR) ← recR rhs
                      pure (l0, lR, r0, rR)
                let sql :=
                  if rc.forRls && (isClaimSql l || isClaimSql r) && (opStr == "==" || opStr == "!=") then
                    if opStr == "==" then s!"({l} IS NOT DISTINCT FROM {r})" else s!"({l} IS DISTINCT FROM {r})"
                  else if rc.forRls then s!"({l} {op} {r})" else s!"{l} {op} {r}"
                pure (sql, mergeUnique lRefs rRefs)
            goLinks r rhs (parts.push part) (mergeUnique refs pRefs)
          else some (parts, refs)
    (goLinks links.size (stx.getArg 0) #[] #[]).map fun (parts, refs) => (String.intercalate " AND " parts.toList, refs)
  else none

@[noinline] private def renderSqlPreds (tblName : String) (colNames : Array String) (forRls : Bool)
    (tables : Array ParsedTable) (es : Array Syntax) : Array String :=
  let rc : RlsRenderCtx := { tblName, colNames, forRls, tables }
  es.foldl (init := #[]) fun acc e => match renderSqlPredCore? rc e with | some (s, _) => acc.push s | none => acc

private def extractPlainByteBounds (colName : String) (isBytes : Bool) (acc : Nat × Option Nat) (stx : Syntax) : Nat × Option Nat :=
  let u := unwrapParens1 stx
  if u.getKind != ``qedCmp then acc else
  let metric? (s : Syntax) : Option (Nat × Nat) := match extractDottedChain? (unwrapParens1 s) with
    | some [c, m] | some ["row", c, m] =>
        if c != colName then none else if m == "utf8ByteSize" || (isBytes && m == "size") then some (1, 1)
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

private def renderEncryptedCheckSql (colName : String) (isBytes : Bool) (whereExprs : Array Syntax) : String :=
  let (minB, maxB?) := (whereExprs.flatMap splitAndStx).foldl (extractPlainByteBounds colName isBytes) (0, none)
  let minC := aeadBase64Len minB
  match maxB? with | some maxB => s!"{minC} <= LENGTH(\"{colName}\") AND LENGTH(\"{colName}\") <= {aeadBase64Len maxB}" | none => s!"{minC} <= LENGTH(\"{colName}\")"

@[noinline] private def parseColMods (tName colName : String) (isNullable isEnc : Bool) (mods : Array Syntax) :
    CommandElabM (Bool × Bool × Bool × Option (Ident × Ident) × OnDeleteAction) :=
  Lang.foldlCmd mods (false, false, false, none, OnDeleteAction.noAction) fun (isPk, isImm, isUniq, refs?, onDelete) m => do
    match m.getKind with
    | `Qed.Server.Db.modSimple =>
        match (m.getArg 0).getId.eraseMacroScopes with
        | `primary_key =>
            if isEnc then mkDbErr m s!"encrypted column `{tName}.{colName}` cannot be `primary_key`"
            return (true, isImm, isUniq, refs?, onDelete)
        | `immutable => return (isPk, true, isUniq, refs?, onDelete)
        | `unique =>
            if isEnc then mkDbErr m s!"encrypted column `{tName}.{colName}` cannot be `unique` (AES-256-GCM uses randomized nonces)"
            return (isPk, isImm, true, refs?, onDelete)
        | _ => return (isPk, isImm, isUniq, refs?, onDelete)
    | `Qed.Server.Db.modRefs =>
        if isEnc then mkDbErr m s!"encrypted column `{tName}.{colName}` cannot use `references`"
        let odOpt := m.getArg 5
        let od ← if odOpt.getNumArgs == 2 then
            match (odOpt.getArg 1).getId.eraseMacroScopes with
            | `cascade => pure .cascade | `restrict => pure .restrict
            | `set_null =>
                unless isNullable do mkDbErr (odOpt.getArg 1) s!"`on_delete set_null` on `{tName}.{colName}` requires a nullable column (`T?`)"
                pure .setNull
            | other => mkDbErr (odOpt.getArg 1) s!"unknown `on_delete` action `{other}` (expected `cascade`, `set_null`, or `restrict`)"
          else pure onDelete
        return (isPk, isImm, isUniq, some (⟨m.getArg 1⟩, ⟨m.getArg 3⟩), od)
    | _ => return (isPk, isImm, isUniq, refs?, onDelete)

@[noinline] private def parseTableColClause (qctx : PureQuotCtx) (tName : String) (existingCols : Array ParsedCol) (sc : Syntax) :
    CommandElabM (ParsedCol × Option String) := do
  let colId : Ident := ⟨sc.getArg 0⟩; let colName := colId.getId.eraseMacroScopes.toString
  if !isSafeSqlIdent colName then mkDbErr colId s!"invalid SQL column name `{colName}`"
  if existingCols.any (·.colName == colName) then mkDbErr colId s!"duplicate column `{colName}` in `table {tName}`"
  let tyStx := sc.getArg 2
  let (tyTerm, sqlColType, isNullable, isNat, isBytes, encKey?, enumVariants?, encSec?) ←
    if tyStx.getKind == `Qed.Server.Db.encColTy then
      let inner ← liftMacroM <| lowerSrvType (tyStx.getArg 2) false s!"encrypted column `{colName}`"
      let isB := inner.baseName == `Bytes || inner.baseName == `ByteArray
      unless inner.baseName == `String || isB do mkDbErr (tyStx.getArg 2) s!"`encrypted(...)` column `{colName}` only supports `String` or `Bytes` inner types"
      let outerOpt := (tyStx.getArg 9).getNumArgs == 1; let isNull := inner.isOption || outerOpt
      let tyT := if outerOpt && !inner.isOption then qctx.runPure (mkAppC ``Option #[inner.term]) else inner.term
      let er ← parseQedEnvRef "database" (tyStx.getArg 6); let prevOpt := tyStx.getArg 7
      let prevKeys ← if prevOpt.getNumArgs == 6 then
          (·.toList.map fun pr => (pr.envKey, pr.default?)) <$> Lang.mapCmd (prevOpt.getArg 4).getSepArgs (parseQedEnvRef "database")
        else pure []
      pure (tyT, SqlColType.text, isNull, false, isB, some { keyEnv := er.envKey, fallback? := er.default?, isBytes := isB, prevKeys }, none,
        if er.isSecret && er.default?.isNone then some er.envKey else none)
    else
      let pty ← liftMacroM <| lowerSrvType tyStx false s!"column `{colName}`"
      let (sqlTy, isNull, isN, isB) ← inferSqlColType pty
      pure (pty.term, sqlTy, isNull, isN, isB, none, (Qed.lookupUnitEnum? (← getEnv) (← getCurrNamespace) (← getOpenDecls) pty.baseName).map (·.variants), none)
  let (isPrimaryKey, isImmutable, isUnique, refs?, onDelete) ← parseColMods tName colName isNullable encKey?.isSome (sc.getArg 3).getArgs
  let wOpt := sc.getArg 4
  return ({ ident := colId, colName, tyTerm, sqlColType, isNullable, isNat, isBytes, isPrimaryKey, isImmutable, isUnique, refs?, onDelete, enumVariants?, encKey?,
            whereExprs := if wOpt.getNumArgs == 2 then (wOpt.getArg 1).getSepArgs else #[] }, encSec?)

@[noinline] private def applyTableSubClause (qctx : PureQuotCtx) (t : ParsedTable) (sc : Syntax) : CommandElabM ParsedTable := do
  match sc.getKind with
  | `Qed.Server.Db.tblCol =>
      let (col, encSec?) ← parseTableColClause qctx t.tableName t.cols sc
      return { t with cols := t.cols.push col, encSecrets := encSec?.elim t.encSecrets (pushUnique t.encSecrets ·) }
  | `Qed.Server.Db.tblColReadPolicy =>
      let cols := (sc.getArg 3).getSepArgs.map fun s => (⟨s⟩ : Ident)
      let byOpt := sc.getArg 5
      let byCols := if byOpt.getNumArgs == 2 then (byOpt.getArg 1).getSepArgs.map fun s => (⟨s⟩ : Ident) else #[]
      let exprs := (sc.getArg 7).getSepArgs
      return { t with colReadPols := t.colReadPols.push { cols, byCols, exprs } }
  | `Qed.Server.Db.tblPolicy =>
      let es := (sc.getArg 3).getSepArgs
      return (sc.getArg 1).getSepArgs.foldl (init := t) fun acc opNode => match (opNode.getArg 0).getId.eraseMacroScopes with
        | `read => { acc with readPols := acc.readPols ++ es } | `insert => { acc with insertPols := acc.insertPols ++ es }
        | `update => { acc with updatePols := acc.updatePols ++ es } | `delete => { acc with deletePols := acc.deletePols ++ es }
        | `count => { acc with countPols := acc.countPols ++ es } | `read_meta => { acc with readMetaPols := acc.readMetaPols ++ es }
        | `write => { acc with insertPols := acc.insertPols ++ es, updatePols := acc.updatePols ++ es, deletePols := acc.deletePols ++ es } | _ => acc
  | `Qed.Server.Db.tblTransInv =>
      let chains := (sc.getArg 6).getSepArgs.map fun ch => (ch.getArg 0).getSepArgs
      if chains.any (·.size < 2) then mkDbErr sc "`transition` invariant expects at least one `a -> b` transition arrow"
      return { t with transChains := t.transChains.push (sc.getArg 4, chains) }
  | `Qed.Server.Db.tblInv =>
      return { t with rawNamedInvs := t.rawNamedInvs.push (⟨sc.getArg 1⟩, (sc.getArg 3).getSepArgs) }
  | `Qed.Server.Db.tblPrimaryKey =>
      if !t.tablePrimaryKey.isEmpty then mkDbErr sc s!"duplicate `primary_key (...)` in `table {t.tableName}`"
      return { t with tablePrimaryKey := (sc.getArg 2).getSepArgs.map fun s => (⟨s⟩ : Ident) }
  | `Qed.Server.Db.tblUnique =>
      let wOpt := sc.getArg 4
      let ws := if wOpt.getNumArgs == 2 then (wOpt.getArg 1).getSepArgs else #[]
      return { t with indexes := t.indexes.push { ref := sc, exprStxs := (sc.getArg 2).getSepArgs, isUnique := true, whereExprs := ws } }
  | `Qed.Server.Db.tblIndex =>
      let mOpt := sc.getArg 4
      let meth? : Option (Ident × Option Ident) :=
        if mOpt.getNumArgs == 1 then
          let mn := mOpt.getArg 0
          let mId : Ident := ⟨mn.getArg 0⟩
          let argOpt := mn.getArg 1
          let argId? : Option Ident := if argOpt.getNumArgs == 3 then some ⟨argOpt.getArg 1⟩ else none
          some (mId, argId?)
        else none
      let wOpt := sc.getArg 5
      let ws := if wOpt.getNumArgs == 2 then (wOpt.getArg 1).getSepArgs else #[]
      return { t with indexes := t.indexes.push { ref := sc, exprStxs := (sc.getArg 2).getSepArgs, isUnique := false, method? := meth?, whereExprs := ws } }
  | `Qed.Server.Db.tblRowEx => return if (sc.getArg 0).isIdent then { t with otherExs := t.otherExs.push sc } else { t with examples := t.examples.push sc }
  | `Qed.Server.Db.tblTransEx | `Qed.Server.Db.tblPolEx => return { t with otherExs := t.otherExs.push sc }
  | _ => mkDbErr sc s!"unexpected clause in `table {t.tableName}`"

@[noinline] private def parseTableClause (qctx : PureQuotCtx) (dbName : Name) (existing : Array ParsedTable) (c : Syntax) : CommandElabM ParsedTable := do
  let tIdent : Ident := ⟨c.getArg 1⟩; let tName := tIdent.getId.eraseMacroScopes.toString
  if !isSafeSqlIdent tName then mkDbErr tIdent s!"invalid SQL table name `{tName}`"
  if existing.any (·.tableName == tName) then mkDbErr tIdent s!"duplicate `table {tName}` in `database {dbName}`"
  let t0 ← Lang.foldlCmd (c.getArg 3).getArgs { ident := tIdent, tableName := tName } (applyTableSubClause qctx)
  if t0.cols.isEmpty then mkDbErr tIdent s!"`table {tName}` must declare at least one column"
  let inlinePks := t0.cols.filter (·.isPrimaryKey)
  let t0 ← if !t0.tablePrimaryKey.isEmpty then do
      if !inlinePks.isEmpty then
        mkDbErr t0.tablePrimaryKey[0]! s!"`table {tName}` cannot combine column-level `primary_key` with table-level `primary_key (...)`"
      let pkNames ← Lang.foldlCmd t0.tablePrimaryKey (#[] : Array String) fun seen pkId => do
        let cn := pkId.getId.eraseMacroScopes.toString
        let some col := t0.cols.find? (·.colName == cn)
          | mkDbErr pkId s!"`primary_key` on `table {tName}` references unknown column `{cn}`"
        if seen.contains cn then mkDbErr pkId s!"duplicate column `{cn}` in `primary_key (...)` on `table {tName}`"
        if col.isNullable then mkDbErr pkId s!"nullable column `{tName}.{cn}` cannot be part of `primary_key (...)`"
        if col.encKey?.isSome then mkDbErr pkId s!"encrypted column `{tName}.{cn}` cannot be part of `primary_key (...)`"
        return seen.push cn
      pure { t0 with cols := t0.cols.map fun col => if pkNames.contains col.colName then { col with isPrimaryKey := true } else col }
    else do
      if inlinePks.size > 1 then
        mkDbErr inlinePks[1]!.ident s!"`table {tName}` declares multiple column-level `primary_key` modifiers; use table-level `primary_key ({String.intercalate ", " (inlinePks.toList.map (·.colName))})` instead"
      pure t0
  let rowNames := (t0.cols.map (·.colName)).push "row"
  let metaNames : Array String := #["metaColNames", "policies"]
  let t := t0.rawNamedInvs.foldl (init := t0) fun acc (invId, exprs) =>
    if exprs.all fun e => !Qed.Server.exprCallsOld e && !Qed.Server.exprMentionsAnyIdent rowNames e && Qed.Server.exprMentionsAnyIdent metaNames e then
      { acc with metaInvs := acc.metaInvs.push (invId, exprs) }
    else
      exprs.foldl (init := acc) fun a e =>
        if Qed.Server.exprCallsOld e then { a with transInvs := a.transInvs.push e } else { a with singleInvs := a.singleInvs.push e }
  return t

private def optSqlStr (ps : Array String) : Term := quote (if ps.isEmpty then none else some (String.intercalate " AND " ps.toList))

private def mkSqlColTypeTermPure : SqlColType → PureQuotM Term
  | .text => pure (mkCIdent `Qed.Server.Db.SqlColType.text)
  | .int => pure (mkCIdent `Qed.Server.Db.SqlColType.int)
  | .bool => pure (mkCIdent `Qed.Server.Db.SqlColType.bool)
  | .bytes => pure (mkCIdent `Qed.Server.Db.SqlColType.bytes)
  | .float => pure (mkCIdent `Qed.Server.Db.SqlColType.float)
  | .timestamptz => pure (mkCIdent `Qed.Server.Db.SqlColType.timestamptz)
  | .uuid => pure (mkCIdent `Qed.Server.Db.SqlColType.uuid)
  | .jsonb => pure (mkCIdent `Qed.Server.Db.SqlColType.jsonb)
  | .array e => do mkAppC `Qed.Server.Db.SqlColType.array #[← mkSqlColTypeTermPure e]
  | .vector n => mkAppC `Qed.Server.Db.SqlColType.vector #[Syntax.mkNumLit (toString n)]

@[noinline] private def mkColSchemaTermPure (tableName : String) (colNames : Array String) (col : ParsedCol) : PureQuotM Term := do
  let cTyT ← mkSqlColTypeTermPure col.sqlColType
  let refT ← match col.refs? with
    | some (rt, rc) => mkOptTerm (some (← mkPairTerm (← mkSqlIdentTermPure rt.getId.eraseMacroScopes.toString) (← mkSqlIdentTermPure rc.getId.eraseMacroScopes.toString)))
    | none => pure (mkCIdent `Option.none)
  let onDelT := mkCIdent <| match col.onDelete with
    | .noAction => `Qed.Server.Db.OnDeleteAction.noAction | .cascade => `Qed.Server.Db.OnDeleteAction.cascade
    | .setNull => `Qed.Server.Db.OnDeleteAction.setNull | .restrict => `Qed.Server.Db.OnDeleteAction.restrict
  let enumChk := match col.enumVariants? with
    | some vs => if vs.isEmpty then #[] else #["\"" ++ col.colName ++ "\" IN (" ++ String.intercalate ", " (vs.toList.map quoteSqlLit) ++ ")"] | none => #[]
  let chkParts := if col.encKey?.isSome then #[renderEncryptedCheckSql col.colName col.isBytes col.whereExprs]
    else (if col.isNat && !col.isNullable then #["\"" ++ col.colName ++ "\" >= 0"] else #[]) ++ enumChk ++ renderSqlPreds tableName colNames false #[] col.whereExprs
  mkAppC `Qed.Server.Db.ColumnSchema.mk #[← mkSqlIdentTermPure col.colName, cTyT, quote col.isNullable, quote col.isPrimaryKey,
    quote col.isUnique, quote col.isImmutable, refT, onDelT, optSqlStr chkParts]

private structure TableRlsGraphNode where
  tableName   : String
  ident       : Ident
  rlsReadSql  : String
  readRefs    : Array String
  insertRefs  : Array String
  updateRefs  : Array String
  deleteRefs  : Array String
  triggerRefs : Array String := #[]

private def renderRlsOpSql (rc : RlsRenderCtx) (opLabel : String) (es : Array Syntax) : CommandElabM (String × Array String) := do
  if es.isEmpty then return ("FALSE", #[])
  let mut ps : Array String := #[]
  let mut refs : Array String := #[]
  for e in es do
    match renderSqlPredCore? rc e with
    | some (s, r) => ps := ps.push s; refs := mergeUnique refs r
    | none =>
        mkDbErr e <|
          s!"cannot compile `policy {opLabel}` on `{rc.tblName}` to PostgreSQL RLS SQL: unsupported expression `{e.prettyPrint}`\n\n" ++
          "PostgreSQL RLS fails closed (no silent `TRUE` fallback). Use SQL-renderable comparisons, `and`/`or`/`not`, `in`/`not in`, arithmetic (`+`, `-`, `*`), `.length`, `.toLower()`/`.toUpper()`, `.startsWith(...)`/`.contains(...)`/`.ilike(...)`, `ctx.userId`, `ctx.principal`, `ctx.claim(...)`, `ctx.hasClaim(...)`, `ctx.isAuthenticated`, `ctx.emailVerified`, or `any ... in ...:` / `database` `fn` helpers."
  return (String.intercalate " AND " ps.toList, refs)

private def exprMentionsCol (colName : String) (stx : Syntax) : Bool :=
  stxAny (fun s =>
    match extractDottedChain? s with
    | some ("row" :: c :: _) => c == colName
    | some (c :: _) => c == colName
    | _ => false) stx

private def parseIndexMethod (tName : String) (isUnique : Bool) (exprCount : Nat)
    (meth? : Option (Ident × Option Ident)) : CommandElabM IndexMethod := do
  let some (mId, arg?) := meth? | return .btree
  let mName := mId.getId.eraseMacroScopes.toString
  let parseVecOp (kind : String) : CommandElabM String := do
    if isUnique then mkDbErr mId s!"`{kind}` index on `table {tName}` cannot be `unique`"
    if exprCount != 1 then mkDbErr mId s!"`{kind}` index on `table {tName}` must index a single vector column"
    match arg? with
    | none => pure "vector_cosine_ops"
    | some aId => match aId.getId.eraseMacroScopes.toString with
        | "cosine" => pure "vector_cosine_ops"
        | "l2" => pure "vector_l2_ops"
        | "ip" => pure "vector_ip_ops"
        | other => mkDbErr aId s!"unknown `{kind}` distance metric `{other}` (expected `cosine`, `l2`, or `ip`)"
  match mName with
  | "btree" =>
      if let some aId := arg? then mkDbErr aId s!"`btree` index does not accept a parameter `{aId.getId}`"
      return .btree
  | "gin" =>
      if isUnique then mkDbErr mId s!"`gin` index on `table {tName}` cannot be `unique`"
      if let some aId := arg? then mkDbErr aId s!"`gin` index does not accept a parameter `{aId.getId}`"
      return .gin
  | "trgm" =>
      if isUnique then mkDbErr mId s!"`trgm` index on `table {tName}` cannot be `unique`"
      if let some aId := arg? then mkDbErr aId s!"`trgm` index does not accept a parameter `{aId.getId}`"
      return .trgm
  | "search" =>
      if isUnique then mkDbErr mId s!"`search` index on `table {tName}` cannot be `unique`"
      let lang ← match arg? with
        | none => pure "english"
        | some aId =>
            let l := aId.getId.eraseMacroScopes.toString
            unless isSafeSqlIdent l do mkDbErr aId s!"invalid full-text search configuration `{l}`"
            pure l
      return .search lang
  | "hnsw" => return .hnsw (← parseVecOp "hnsw")
  | "ivfflat" => return .ivfflat (← parseVecOp "ivfflat")
  | other => mkDbErr mId s!"unknown index method `{other}` on `table {tName}` (expected `btree`, `gin`, `trgm`, `search`, `hnsw`, or `ivfflat`)"

@[noinline] private def resolveTableIndex (t : ParsedTable) (idx : ParsedIndex) :
    CommandElabM (IndexSchema × Option (Array String)) := do
  let colNames := t.cols.map (·.colName)
  let encCols := (t.cols.filter (·.encKey?.isSome)).map (·.colName)
  let rc : RlsRenderCtx := { tblName := t.tableName, colNames, forRls := false }
  let label := if idx.isUnique then "unique" else "index"
  let method ← parseIndexMethod t.tableName idx.isUnique idx.exprStxs.size idx.method?
  let checkNoEnc (e : Syntax) : CommandElabM Unit := do
    if exprHasAnyIn e then mkDbErr e s!"`{label}` on `table {t.tableName}` cannot contain cross-table `any ... in ...:` subqueries"
    if Qed.Server.exprCallsOld e then mkDbErr e s!"`{label}` on `table {t.tableName}` cannot reference `old(...)`"
    for ec in encCols do
      if exprMentionsCol ec e then
        mkDbErr e s!"cannot index encrypted column `{t.tableName}.{ec}` (AES-256-GCM uses randomized nonces)"
  let (exprSqls, pureCols?, _) ← Lang.foldlCmd idx.exprStxs ((#[] : Array String), some (#[] : Array String), (#[] : Array String)) fun (es, pc?, seen) e => do
    checkNoEnc e
    let u := unwrapParens1 e
    let bareCol? := match extractDottedChain? u with
      | some [cn] => if colNames.contains cn then some cn else none
      | _ => none
    if u.getKind == ``qedIdent && bareCol?.isNone then
      let nm := (u.getArg 0).getId.eraseMacroScopes.toString
      mkDbErr e s!"{label} on `table {t.tableName}` references unknown column `{nm}`"
    let some (sql, _) := renderSqlPredCore? rc e
      | mkDbErr e s!"unsupported expression `{e.prettyPrint}` in `{label}` on `table {t.tableName}`"
    let (pc'?, seen') ← match bareCol?, pc? with
      | some cn, some pcs =>
          if seen.contains cn then mkDbErr e s!"duplicate column `{cn}` in `{label}` on `table {t.tableName}`"
          if method matches .search _ || method matches .trgm then
            if let some c := t.cols.find? (·.colName == cn) then
              unless c.sqlColType == .text do
                let mLbl := if method matches .trgm then "trgm" else "search"
                mkDbErr e s!"`{mLbl}` index column `{t.tableName}.{cn}` must be a text (`String`) column"
          if method matches .hnsw _ || method matches .ivfflat _ then
            if let some c := t.cols.find? (·.colName == cn) then
              unless c.sqlColType matches .vector _ do
                let mLbl := if method matches .hnsw _ then "hnsw" else "ivfflat"
                mkDbErr e s!"`{mLbl}` index column `{t.tableName}.{cn}` must be a `Vector(N)` column"
          pure (some (pcs.push cn), seen.push cn)
      | _, _ => pure (none, seen)
    return (es.push sql, pc'?, seen')
  let whereSqls ← Lang.mapCmd idx.whereExprs fun we => do
    checkNoEnc we
    let some (sql, _) := renderSqlPredCore? rc we
      | mkDbErr we s!"unsupported `where` predicate `{we.prettyPrint}` in `{label}` on `table {t.tableName}`"
    return sql
  let whereSql? := if whereSqls.isEmpty then none else some (String.intercalate " AND " whereSqls.toList)
  let pureIdents : List SqlIdent := match pureCols? with
    | some pcs => pcs.toList.filterMap fun cn => if h : isSafeSqlIdent cn then some ⟨cn, h⟩ else none
    | none => []
  let uniqSet? := if idx.isUnique && whereSql?.isNone then pureCols? else none
  return ({ exprs := exprSqls.toList, isUnique := idx.isUnique, method, whereSql?, pureCols := pureIdents }, uniqSet?)

@[noinline] private def mkIndexMethodTermPure : IndexMethod → PureQuotM Term
  | .btree => pure (mkCIdent `Qed.Server.Db.IndexMethod.btree)
  | .gin => pure (mkCIdent `Qed.Server.Db.IndexMethod.gin)
  | .trgm => pure (mkCIdent `Qed.Server.Db.IndexMethod.trgm)
  | .search lang => mkAppC `Qed.Server.Db.IndexMethod.search #[Syntax.mkStrLit lang]
  | .hnsw op => mkAppC `Qed.Server.Db.IndexMethod.hnsw #[Syntax.mkStrLit op]
  | .ivfflat op => mkAppC `Qed.Server.Db.IndexMethod.ivfflat #[Syntax.mkStrLit op]

@[noinline] private def mkIndexSchemaTermPure (idx : IndexSchema) : PureQuotM Term := do
  let exprTs ← mkListTerm (idx.exprs.toArray.map fun s => (Syntax.mkStrLit s : Term))
  let mT ← mkIndexMethodTermPure idx.method
  let pcTs ← mkListTerm (← Lang.mapPQ idx.pureCols.toArray fun c => mkSqlIdentTermPure c.raw)
  mkAppC `Qed.Server.Db.IndexSchema.mk #[exprTs, quote idx.isUnique, mT, quote idx.whereSql?, pcTs]

@[noinline] private def mkTableSchemaCmd (qctx : PureQuotCtx) (t : ParsedTable) (tables : Array ParsedTable)
    (rowTypeName : Name) (colNames : Array String) (resolvedIdxs : Array IndexSchema)
    (readPolsRls insertPolsRls updatePolsRls deletePolsRls countPolsRls readMetaPolsRls : Array Syntax)
    (colReadPolsRls : Array (Array Syntax)) (updTwoState : Bool) :
    CommandElabM (TSyntax `command × Term × TableRlsGraphNode) := do
  let rc : RlsRenderCtx := { tblName := t.tableName, colNames, forRls := true, tables }
  let (rlsIns, insRefs) ← renderRlsOpSql rc "insert" insertPolsRls
  let (rlsUpd, updRefs, rlsUpdTrg?, trigRefs) ←
    if updTwoState && !updatePolsRls.isEmpty then do
      let (trgPred, tRefs) ← renderRlsOpSql { rc with triggerMode := true } "update" updatePolsRls
      pure ("TRUE", #[], some trgPred, tRefs)
    else do
      let (uSql, uRefs) ← renderRlsOpSql rc "update" updatePolsRls
      pure (uSql, uRefs, none, #[])
  let (rlsDel, delRefs) ← renderRlsOpSql rc "delete" deletePolsRls
  let mut readBranches : Array String := #[]
  let mut readRefs : Array String := #[]
  let readSources : Array (String × Array Syntax) :=
    #[("read", readPolsRls), ("count", countPolsRls), ("read_meta", readMetaPolsRls)] ++
    colReadPolsRls.map fun es => ("read(...)", es)
  for (lbl, es) in readSources do
    if !es.isEmpty then
      let (s, r) ← renderRlsOpSql rc lbl es
      if s != "FALSE" then
        readBranches := pushUnique readBranches s
        readRefs := mergeUnique readRefs r
  if !updatePolsRls.isEmpty && !updTwoState && rlsUpd != "FALSE" then
    readBranches := pushUnique readBranches rlsUpd
    readRefs := mergeUnique readRefs updRefs
  if !deletePolsRls.isEmpty && rlsDel != "FALSE" then
    readBranches := pushUnique readBranches rlsDel
    readRefs := mergeUnique readRefs delRefs
  let (rlsRead, finalReadRefs) :=
    if readBranches.isEmpty then ("FALSE", #[])
    else if readBranches.contains "TRUE" then ("TRUE", #[])
    else if readBranches.size == 1 then (readBranches[0]!, readRefs)
    else (String.intercalate " OR " (readBranches.toList.map fun b => "(" ++ b ++ ")"), readRefs)
  let (cmd, schemaId) := qctx.runPure do
    let colSchemaTerms ← Lang.mapPQ t.cols (mkColSchemaTermPure t.tableName colNames)
    let pkTerms ← Lang.mapPQ t.tablePrimaryKey fun pk => mkSqlIdentTermPure pk.getId.eraseMacroScopes.toString
    let idxTerms ← Lang.mapPQ resolvedIdxs mkIndexSchemaTermPure
    let schemaId := mkIdentFrom t.ident (rowTypeName ++ `schema)
    let schemaVal ← mkAppC `Qed.Server.Db.TableSchema.mk #[← mkSqlIdentTermPure t.tableName, ← mkListTerm colSchemaTerms,
      ← mkListTerm pkTerms, ← mkListTerm idxTerms,
      ← mkListTerm ((renderSqlPreds t.tableName colNames false #[] t.singleInvs).map quote),
      quote (some rlsRead), quote (some rlsIns), quote (some rlsUpd), quote (some rlsDel), quote rlsUpdTrg?]
    return (← `(command| def $schemaId : Qed.Server.Db.TableSchema := $schemaVal), schemaId)
  let gNode : TableRlsGraphNode := {
    tableName := t.tableName, ident := t.ident, rlsReadSql := rlsRead,
    readRefs := finalReadRefs, insertRefs := insRefs, updateRefs := updRefs, deleteRefs := delRefs, triggerRefs := trigRefs }
  return (cmd, schemaId, gNode)

private def formatRlsCycleErr (dbName : Name) (cycleDesc : String) : String :=
  s!"PostgreSQL RLS infinite recursion (42P17) in `database {dbName}`:\n" ++
  s!"  cycle: {cycleDesc}\n\n" ++
  "PostgreSQL evaluates `EXISTS (SELECT 1 FROM ...)` inside RLS policies under the target table's `FOR SELECT` policy (`FORCE ROW LEVEL SECURITY`).\n" ++
  "How to fix:\n" ++
  "  1. Extract a Layer-0 leaf table whose `policy read` has no cross-table `any ... in ...:` references (for example `table operators` with `policy read requires some(row.userId) == ctx.userId`).\n" ++
  "  2. Authorize via verified claims (`ctx.claim(...)`) or typed principals (`ctx.principal`) where appropriate."

private def findReadCycleAux (byName : Std.HashMap String TableRlsGraphNode) (cur : String)
    (path : Array String) (visited : Std.HashSet String) : Nat → Option (Array String) × Std.HashSet String
  | 0 => (none, visited)
  | fuel + 1 =>
      if let some idx := path.findIdx? (· == cur) then
        (some ((path.extract idx path.size).push cur), visited)
      else if visited.contains cur then (none, visited)
      else
        let path' := path.push cur
        let nexts := (byName[cur]?.map (·.readRefs)).getD #[]
        let rec goNexts (i : Nat) (vis : Std.HashSet String) : Nat → Option (Array String) × Std.HashSet String
          | 0 => (none, vis)
          | r + 1 =>
              if h : i < nexts.size then
                let (cyc?, vis1) := findReadCycleAux byName nexts[i] path' vis fuel
                if cyc?.isSome then (cyc?, vis1) else goNexts (i + 1) vis1 r
              else (none, vis)
        let (cyc?, vis') := goNexts 0 visited nexts.size
        (cyc?, vis'.insert cur)

private def findReadPathAux (byName : Std.HashMap String TableRlsGraphNode) (cur target : String)
    (visited : Std.HashSet String) : Nat → Option (Array String) × Std.HashSet String
  | 0 => (none, visited)
  | fuel + 1 =>
      if cur == target then (some #[cur], visited)
      else if visited.contains cur then (none, visited)
      else
        let vis0 := visited.insert cur
        let nexts := (byName[cur]?.map (·.readRefs)).getD #[]
        let rec goNexts (i : Nat) (vis : Std.HashSet String) : Nat → Option (Array String) × Std.HashSet String
          | 0 => (none, vis)
          | r + 1 =>
              if h : i < nexts.size then
                let (p?, vis1) := findReadPathAux byName nexts[i] target vis fuel
                match p? with
                | some tail => (some (#[cur] ++ tail), vis1)
                | none => goNexts (i + 1) vis1 r
              else (none, vis)
        goNexts 0 vis0 nexts.size

@[noinline] private def validatePostgresRlsGraph (dbName : Name) (nodes : Array TableRlsGraphNode) : CommandElabM Unit := do
  let byName := nodes.foldl (init := ({} : Std.HashMap String TableRlsGraphNode)) fun m n => m.insert n.tableName n
  let fuel := nodes.size + 4
  let formatReadPath (xs : Array String) : String :=
    String.intercalate " -> " <| xs.zipIdx.toList.map fun (t, i) => if i + 1 < xs.size then s!"{t} (read)" else t
  let _ ← Lang.foldlCmd nodes ({} : Std.HashSet String) fun vis n => do
    let (cyc?, vis') := findReadCycleAux byName n.tableName #[] vis fuel
    if let some cyc := cyc? then
      let errRef := (cyc[0]?.bind (byName[·]?)).map (·.ident) |>.getD n.ident
      mkDbErr errRef (formatRlsCycleErr dbName (formatReadPath cyc))
    return vis'
  Lang.foldlCmd nodes () fun _ n => do
    for (opName, refs) in #[("insert", n.insertRefs), ("update", n.updateRefs), ("delete", n.deleteRefs)] do
      for u in refs do
        if u == n.tableName then
          mkDbErr n.ident (formatRlsCycleErr dbName s!"{n.tableName} ({opName}) -> {n.tableName}")
        else if let (some tail, _) := findReadPathAux byName u n.tableName {} fuel then
          mkDbErr n.ident (formatRlsCycleErr dbName s!"{n.tableName} ({opName}) -> {formatReadPath tail}")
  Lang.foldlCmd nodes () fun _ n => do
    for (opName, refs) in #[("read", n.readRefs), ("insert", n.insertRefs), ("update", n.updateRefs), ("update trigger", n.triggerRefs), ("delete", n.deleteRefs)] do
      for u in refs do
        if let some target := byName[u]? then
          if target.rlsReadSql == "FALSE" then
            mkDbErr n.ident <|
              s!"PostgreSQL RLS policy on `table {n.tableName}` ({opName}) queries `{u}`, which has no `policy read` (default-deny `USING (FALSE)`).\n" ++
              s!"Under `FORCE ROW LEVEL SECURITY`, `EXISTS (SELECT 1 FROM \"{u}\" ...)` will always evaluate to `FALSE` on PostgreSQL.\n" ++
              s!"Add `policy read requires ...` on `table {u}` (for example `some(row.userId) == ctx.userId` for a leaf table)."

@[noinline] private def checkColInstances (fTys : Array Term) (initRepr : Bool) : TermElabM (Bool × Bool × Bool × Bool) :=
  let rec go : Nat → Bool → Bool → Bool → Bool → TermElabM (Bool × Bool × Bool × Bool)
    | 0, hD, hI, hR, hLP => pure (hD, hI, hR, hLP)
    | r + 1, hD, hI, hR, hLP => do
        if !hD && !hI && !hR && !hLP then return (false, false, false, false)
        let i := fTys.size - (r + 1)
        if h : i < fTys.size then
          let ty ← Term.elabType fTys[i].raw
          let hD' ← if hD then pure ((← Meta.trySynthInstance (← Meta.mkAppM ``DecidableEq #[ty])) matches .some _) else pure false
          let hI' ← if hI then pure ((← Meta.trySynthInstance (← Meta.mkAppM ``Inhabited #[ty])) matches .some _) else pure false
          let hR' ← if hR then pure ((← Meta.trySynthInstance (← Meta.mkAppM ``Repr #[ty])) matches .some _) else pure false
          let hLP' ← if hLP then pure ((← Meta.trySynthInstance (← Meta.mkAppM ``Qed.LawfulProto #[ty])) matches .some _) else pure false
          go r hD' hI' hR' hLP'
        else pure (hD, hI, hR, hLP)
  go fTys.size true true initRepr true

@[noinline] private def elabRowStructAndCodecs (tyId : Ident) (cols : Array ParsedCol) : CommandElabM Unit := do
  let (fIds, fTys) := (cols.map (·.ident), cols.map (·.tyTerm))
  let (allDecEq, allInhab, allRepr, allLawfulProto) ← liftTermElabM (checkColInstances fTys (!cols.any (·.isBytes)))
  let eqDerive := if allDecEq then #[mkIdent `DecidableEq] else #[mkIdent `BEq]
  let derives := eqDerive ++ (if allInhab then #[mkIdent `Inhabited] else #[]) ++ (if allRepr then #[mkIdent `Repr] else #[])
  let specs : Array Qed.StructFieldSpec := cols.map fun c => { ident := c.ident, wireKey := c.colName, valTy := c.tyTerm }
  Lang.elabPureCmds do
    let sCmd ← `(command| structure $tyId where $[$fIds:ident : $fTys:term]* deriving $[$derives:ident],*)
    return #[sCmd] ++ (← Qed.mkStructJsonCmdsPure tyId specs { emitNamedDefs := false }) ++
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
  let encPairs ← Lang.mapPQ cols fun col => do
    mkPairTerm (← mkSqlIdentTermPure col.colName) (← mkAppC `Qed.Server.Db.ToSql.toSql #[← `(($rowVar:ident).$(col.ident):ident)])
  return #[
    ← Lang.noUnusedVarsPure (← `(command| @[simp] abbrev $rowInvId ($rowVar:ident : $rowTypeId) : Prop := $rowInvBody)),
    ← Lang.noUnusedVarsPure (← `(command| def $rowInvBoolId ($rowVar:ident : $rowTypeId) : Bool := $rowInvBoolBody)),
    ← Lang.noUnusedVarsPure (← `(command| theorem $rowInvSoundId ($rowVar:ident : $rowTypeId) (h : $rowInvBoolId $rowVar = true) : $rowInvId $rowVar := by
        unfold $rowInvBoolId at h; simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq, bne_iff_ne, decide_eq_true_eq, Qed.Lang.QedVal.val_id] at h
        try exact trivial
        try exact h
        try simp_all)),
    ← Lang.noUnusedVarsPure (← `(command| @[simp] abbrev $(mkSub `TransInv) ($oldVar:ident $rowVar:ident : $rowTypeId) : Prop := $transInvBody)),
    ← mkDecodeRowCmdPure (mkSub `decodeRow) rowTypeId cols,
    ← `(command| def $(mkSub `encodeRow) ($rowVar:ident : $rowTypeId) : List (Qed.Server.Db.SqlIdent × Qed.Server.Db.SqlVal) := $(← mkListTerm encPairs))]

@[noinline] private def mkTableMetaCmdsPure (mkSub : Name → Ident) (metaTyId : Ident) (metaCols : Array ParsedCol) : PureQuotM (Array (TSyntax `command)) := do
  let mColIdTs ← Lang.mapPQ metaCols fun c => mkSqlIdentTermPure c.colName
  return #[
    ← `(command| def $(mkSub `metaColumns) : List Qed.Server.Db.SqlIdent := $(← mkListTerm mColIdTs)),
    ← mkDecodeRowCmdPure (mkSub `decodeMetaRow) metaTyId metaCols]

private def tablePolicyNames (t : ParsedTable) : Array String :=
  let (hasR, hasI, hasU, hasD) := (!t.readPols.isEmpty, !t.insertPols.isEmpty, !t.updatePols.isEmpty, !t.deletePols.isEmpty)
  let ps := (if hasR then #["read"] else #[]) ++ (if hasI then #["insert"] else #[]) ++
    (if hasU then #["update"] else #[]) ++ (if hasD then #["delete"] else #[]) ++
    (if !t.countPols.isEmpty then #["count"] else #[]) ++
    (if !t.readMetaPols.isEmpty then #["read_meta"] else #[]) ++
    (if !t.colReadPols.isEmpty then #["read_cols"] else #[])
  if hasI && hasU && hasD then ps.push "write" else ps

@[noinline] private def elabTablePolicy (qctx : PureQuotCtx) (dbShort : String) (fns : Array DbFnInfo)
    (t : ParsedTable) (tables : Array ParsedTable) (colNames : Array String) (rowTypeId : Ident)
    (mkSub : Name → Ident) (snapTyId? : Option Ident) (suf : Name) (es : Array Syntax)
    (allowOld : Bool := false) : CommandElabM (TSyntax `command × String × Bool × Bool × Array Syntax) := do
  let rawLabel :=
    if es.isEmpty then ""
    else String.intercalate " and " (es.toList.map fun pe => (pe.reprint.getD "policy").trimAscii.toString)
  let expEs ← Lang.mapCmd es fun e => Prod.fst <$> expandDbFnsInStx fns #[dbShort] e
  let (rowVar, oldVar, ctxVar, snapVar) := (mkIdent `_row, mkIdent `_old, mkIdent `_ctx, mkIdent `_dbSnap)
  let isCross := expEs.any exprHasAnyIn
  let hasOld := allowOld && expEs.any Qed.Server.exprCallsOld
  Lang.foldlCmd expEs () fun _ e => if exprHasAnyIn e then validateCrossTableAnyIn tables e else pure ()
  let lowered ← Lang.mapCmd expEs (lowerDbExpr qctx colNames rowVar (if hasOld then some oldVar else none) (some ctxVar) true · tables (if isCross then snapTyId?.map (fun _ => snapVar) else none))
  if isCross && snapTyId?.isNone then mkDbErr t.ident "internal error: missing database `Snap` type for cross-table policy"
  let cmd := qctx.runPure do
    let conj : Term ← if es.isEmpty then pure (mkCIdent ``False : Term) else Qed.mkConjBody lowered (ascribeProp := false)
    Lang.noUnusedVarsPure <| ← match isCross, hasOld with
      | true, true =>
          `(command| @[simp] abbrev $(mkSub suf) ($snapVar:ident : $(snapTyId?.get!)) ($ctxVar:ident : Qed.Server.RequestCtx) ($oldVar:ident $rowVar:ident : $rowTypeId) : Prop := $conj)
      | true, false =>
          `(command| @[simp] abbrev $(mkSub suf) ($snapVar:ident : $(snapTyId?.get!)) ($ctxVar:ident : Qed.Server.RequestCtx) ($rowVar:ident : $rowTypeId) : Prop := $conj)
      | false, true =>
          `(command| @[simp] abbrev $(mkSub suf) ($ctxVar:ident : Qed.Server.RequestCtx) ($oldVar:ident $rowVar:ident : $rowTypeId) : Prop := $conj)
      | false, false =>
          `(command| @[simp] abbrev $(mkSub suf) ($ctxVar:ident : Qed.Server.RequestCtx) ($rowVar:ident : $rowTypeId) : Prop := $conj)
  return (cmd, rawLabel, isCross, hasOld, expEs)

@[noinline] private def elabTableBody (qctx : PureQuotCtx) (dbName fullDbName : Name) (dbShort : String)
    (fns : Array DbFnInfo) (tables : Array ParsedTable) (snapTyId? : Option Ident) (t : ParsedTable) :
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
  Lang.elabPureCmds do
    mkTableCoreCmdsPure rowTypeId mkSub t.cols (← Qed.mkConjBody rowPropTs (ascribeProp := false)) (← mkBoolConj rowBoolTs) (← Qed.mkConjBody transProps (ascribeProp := false))
  let metaCols := t.cols.filter (·.encKey?.isNone); let hasMeta := t.cols.any (·.encKey?.isSome) && !metaCols.isEmpty
  let mColStrLits : Array Term := metaCols.map fun c => Syntax.mkStrLit c.colName
  let polStrLits : Array Term := (tablePolicyNames t).map fun s => Syntax.mkStrLit s
  Lang.elabPureCmds do return #[
    ← `(command| def $(mkSub `metaColNames) : List String := $(← mkListTerm mColStrLits)),
    ← `(command| def $(mkSub `policies) : List String := $(← mkListTerm polStrLits))]
  if hasMeta then
    let metaTyId := mkSub `Meta; elabRowStructAndCodecs metaTyId metaCols
    Lang.elabPureCmds (mkTableMetaCmdsPure mkSub metaTyId metaCols)
  if !t.readMetaPols.isEmpty && !hasMeta then
    mkDbErr t.ident s!"`policy read_meta` on `table {t.tableName}` requires both encrypted and non-encrypted columns"
  let tblFull := fullDbName ++ t.ident.getId
  let tblAliases : Array (String × Term) := #[("metaColNames", mkSub `metaColNames), ("policies", mkSub `policies)]
  let tblUnfolds : Array Name := #[tblFull ++ `metaColNames, tblFull ++ `policies]
  Lang.foldlCmd t.metaInvs () fun _ (invId, exprs) =>
    Qed.Verify.Core.elabStaticMetaInv s!"{dbName}.{t.tableName}" (tblFull ++ invId.getId.eraseMacroScopes) tblAliases tblUnfolds invId exprs
  let polRes ← Lang.mapCmd #[(`ReadPolicy, t.readPols, false), (`InsertPolicy, t.insertPols, false), (`UpdatePolicy, t.updatePols, true), (`DeletePolicy, t.deletePols, false)] fun (s, es, allowOld) =>
    elabTablePolicy qctx dbShort fns t tables colNames rowTypeId mkSub snapTyId? s es allowOld
  Lang.foldlCmd polRes () fun _ (cmd, _, _, _, _) => elabCommand cmd
  let elabOptPol (suf : Name) (es : Array Syntax) : CommandElabM (Bool × Bool × String × Array Syntax) :=
    if es.isEmpty then pure (false, false, "", #[]) else do
      let (cmd, lbl, isC, _, expEs) ← elabTablePolicy qctx dbShort fns t tables colNames rowTypeId mkSub snapTyId? suf es
      elabCommand cmd; pure (true, isC, lbl, expEs)
  let (hasCountPolicy, hasCrossCountPolicy, countPolicyLabel, countPolsExp) ← elabOptPol `CountPolicy t.countPols
  let (hasReadMetaPolicy, hasCrossReadMetaPolicy, readMetaPolicyLabel, readMetaPolsExp) ← elabOptPol `ReadMetaPolicy t.readMetaPols
  let checkPolCols (label : String) (forbidEnc : Bool) (ids : Array Ident) : CommandElabM (Array String) :=
    Lang.foldlCmd ids (#[] : Array String) fun seen cid => do
      let cn := cid.getId.eraseMacroScopes.toString
      let some col := t.cols.find? (·.colName == cn) | mkDbErr cid s!"unknown column `{cn}` in `{label}` on `table {t.tableName}`"
      if forbidEnc && col.encKey?.isSome then mkDbErr cid s!"cannot use encrypted column `{t.tableName}.{cn}` in `{label}`"
      if seen.contains cn then mkDbErr cid s!"duplicate column `{cn}` in `{label}` on `table {t.tableName}`"
      return seen.push cn
  let (colReadInfos, colReadPolsExp) ← Lang.foldlCmd (Array.range t.colReadPols.size) ((#[] : Array DbColReadPolicyInfo), (#[] : Array (Array Syntax))) fun (acc, expAcc) idx => do
    let crp := t.colReadPols[idx]!
    let cols ← checkPolCols "policy read(...)" false crp.cols
    let byCols ← checkPolCols "policy read(...) by ..." true crp.byCols
    let suf := Name.mkSimple s!"ColReadPolicy_{idx}"
    let (cmd, lbl, isC, _, expEs) ← elabTablePolicy qctx dbShort fns t tables colNames rowTypeId mkSub snapTyId? suf crp.exprs
    elabCommand cmd
    Lang.elabPureCmds do return #[
      ← `(command| def $(mkSub (Name.mkSimple s!"ColReadPolicy_{idx}_cols")) : List String := $(← mkListTerm (cols.map fun s => (Syntax.mkStrLit s : Term)))),
      ← `(command| def $(mkSub (Name.mkSimple s!"ColReadPolicy_{idx}_byCols")) : List String := $(← mkListTerm (byCols.map fun s => (Syntax.mkStrLit s : Term))))]
    return (acc.push { policyConst := tblFull ++ suf, cols, byCols, hasCross := isC, label := lbl }, expAcc.push expEs)
  let updTwoState := polRes[2]!.2.2.2.1
  let (resolvedIdxs, compositeUniques) ← Lang.foldlCmd t.indexes (#[], #[]) fun (idxs, uqs) idx => do
    let (sch, uq?) ← resolveTableIndex t idx
    return (idxs.push sch, uq?.elim uqs uqs.push)
  let (schemaCmd, schemaTerm, gNode) ← mkTableSchemaCmd qctx t tables rowTypeName colNames resolvedIdxs
    polRes[0]!.2.2.2.2 polRes[1]!.2.2.2.2 polRes[2]!.2.2.2.2 polRes[3]!.2.2.2.2
    countPolsExp readMetaPolsExp colReadPolsExp updTwoState
  elabCommand schemaCmd
  let colInfos : Array DbColumnInfo := t.cols.map fun c =>
    let arrElem := match c.sqlColType with | .array e => e.render | _ => ""
    let vecDim? := match c.sqlColType with | .vector d => some d | _ => none
    { name := c.colName, isPrimaryKey := c.isPrimaryKey, isImmutable := c.isImmutable, isUnique := c.isUnique,
      isNullable := c.isNullable, isNat := c.isNat, isInt := c.sqlColType == .int && !c.isNat,
      isBool := c.sqlColType == .bool, isBytes := c.sqlColType == .bytes,
      isFloat := c.sqlColType == .float, isTimestamp := c.sqlColType == .timestamptz,
      isUuid := c.sqlColType == .uuid, isJson := c.sqlColType == .jsonb,
      isArray := c.sqlColType matches .array _, arrayElemType := arrElem, vectorDim? := vecDim?,
      refs? := c.refs?.map fun (rt, rc) => (rt.getId.eraseMacroScopes.toString, rc.getId.eraseMacroScopes.toString), encKey? := c.encKey? }
  let primaryKeyCols : Array String :=
    if !t.tablePrimaryKey.isEmpty then t.tablePrimaryKey.map (·.getId.eraseMacroScopes.toString)
    else (t.cols.filter (·.isPrimaryKey)).map (·.colName)
  let singleUniques : Array (Array String) := (t.cols.filter (·.isUnique)).map fun c => #[c.colName]
  return ({
    tableName := t.tableName, rowTypeConst := fullDbName ++ t.ident.getId, columns := colInfos,
    primaryKeyCols, uniqueKeySets := singleUniques ++ compositeUniques, hasMeta,
    hasReadPolicy := !t.readPols.isEmpty, hasInsertPolicy := !t.insertPols.isEmpty, hasUpdatePolicy := !t.updatePols.isEmpty, hasDeletePolicy := !t.deletePols.isEmpty,
    hasCrossReadPolicy := polRes[0]!.2.2.1, hasCrossInsertPolicy := polRes[1]!.2.2.1, hasCrossUpdatePolicy := polRes[2]!.2.2.1, hasCrossDeletePolicy := polRes[3]!.2.2.1,
    hasTransInv := !t.transInvs.isEmpty || !t.transChains.isEmpty,
    hasTwoStateUpdatePolicy := updTwoState, hasCountPolicy, hasCrossCountPolicy, hasReadMetaPolicy, hasCrossReadMetaPolicy,
    readPolicyLabel := polRes[0]!.2.1, insertPolicyLabel := polRes[1]!.2.1, updatePolicyLabel := polRes[2]!.2.1, deletePolicyLabel := polRes[3]!.2.1,
    countPolicyLabel, readMetaPolicyLabel, colReadPolicies := colReadInfos }, schemaTerm, gNode)

@[noinline] private def elabBackfillClause (qctx : PureQuotCtx) (dbName : Name) (tableInfos : Array DbTableInfo) (bc : Syntax) : CommandElabM Term := do
  let tblId : Ident := ⟨bc.getArg 1⟩; let tblName := tblId.getId.eraseMacroScopes.toString
  let some tInfo := tableInfos.find? (·.tableName == tblName) | mkDbErr tblId s!"`backfill` references unknown table `{tblName}` in `database {dbName}`"
  let rowTyId := mkIdentFrom tblId tInfo.rowTypeConst
  let parsedSet ← parseDbSetItems tInfo (bc.getArg 4).getSepArgs s!"`backfill {tblName}`" false (forbidPk := true) (forbidEncAll := true)
  let setPairs ← Lang.mapCmd parsedSet fun (colId, col, _, valStx) => do
    let valT ← liftMacroM (lowerSimpleQedExpr .val valStx); let colSql ← mkSqlIdentTerm colId col.name
    return qctx.runPure do mkPairTerm colSql (← mkTypedSqlParamTerm rowTyId (mkIdentFrom colId (Name.mkSimple col.name)) valT)
  let whereT ← if (bc.getArg 6).getNumArgs == 2 then
      let wRaw := unwrapParens1 ((bc.getArg 6).getArg 1)
      let (rVar, bodyStx) := if wRaw.getKind == ``qedLam1 then let b := wRaw.getArg 0; (if b.isIdent then b.getId.eraseMacroScopes.toString else "_row", wRaw.getArg 2) else ("", wRaw)
      lowerRowSqlExpr (fun _ e => liftMacroM (lowerSimpleQedExpr .val e)) { dbName, shortName := dbName.toString, configConst := .anonymous, ensureSchemaConst := .anonymous, secrets := #[], tables := tableInfos } #[(rVar, tInfo, tblName)] bodyStx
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
    let fid : Ident := ⟨item.getArg 0⟩; let fn := fid.getId.eraseMacroScopes.toString
    unless t.cols.any (·.colName == fn) do
      mkDbErr fid s!"table `{t.tableName}` {clauseKind} `{exName.getId}`: unknown column `{fn}` (expected: {String.intercalate ", " (t.cols.toList.map (·.colName))})"
    if checkDup && seen.contains fn then mkDbErr fid s!"table `{t.tableName}` {clauseKind} `{exName.getId}`: duplicate column `{fn}`"
    return (fIds.push (mkIdentFrom fid (Name.mkSimple fn)), fVals.push (← lowerDbExExpr dbName t allEx (item.getArg 2)), seen.insert fn)

@[noinline] private def mkStructWithPure (baseT tyId : Term) (fIds : Array Ident) (fVals : Array Term) : PureQuotM Term :=
  `({ ($baseT : $tyId) with $[$fIds:ident := $fVals:term],* })

@[noinline] private def elabTableCheckThm (qctx : PureQuotCtx) (ref : Syntax) (thmId : Ident) (goal : Term) (simpIds : Array Ident) (errMsg : String) : CommandElabM Unit :=
  withRef ref <| elabCommand <| qctx.runPure `(command| theorem $thmId : $goal := by
    (try simp only [$[$simpIds:ident],*, Qed.Lang.QedVal.val_id]); all_goals (first | trivial | qedCloseGround | rfl | decide | omega | fail $(Syntax.mkStrLit errMsg)))

@[noinline] private def elabOneTableEx (qctx : PureQuotCtx) (dbName : Name) (tables : Array ParsedTable) (t : ParsedTable) (tInfo : DbTableInfo)
    (allEx : Std.HashMap String (Array Name)) (snapTyId? : Option Ident) (hasInhab : Bool) (stx : Syntax) : CommandElabM Unit := do
  let rowTypeName := dbName ++ t.ident.getId; let rowTyId := mkIdentFrom t.ident rowTypeName
  let mkSub (ref : Syntax) (s : Name) := mkIdentFrom ref (rowTypeName ++ s)
  let mkMaybeNot (pos : Bool) (p : Term) : PureQuotM Term := if pos then pure p else mkAppC ``Not #[p]
  match stx.getKind with
  | `Qed.Server.Db.tblRowEx =>
      let isRejects := (stx.getArg 0).isIdent; let id : Ident := ⟨stx.getArg 1⟩; let nm := id.getId.eraseMacroScopes
      let clauseKind := if isRejects then "rejects" else "example"
      let (fIds, fVals, seen) ← parseTableAssigns dbName t allEx clauseKind id (stx.getArg 4).getSepArgs
      let baseOpt := stx.getArg 2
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
      let isAllows := !(stx.getArg 0).isIdent; let trId : Ident := ⟨stx.getArg 2⟩; let nm := trId.getId.eraseMacroScopes
      let transInvId := mkSub t.ident `TransInv
      let oldTerm ← lowerDbExExpr dbName t allEx (stx.getArg 4); let rhsNode := stx.getArg 6
      let newTerm ← if rhsNode.getNumArgs > 0 && (rhsNode.getArg 0).getKind == `Qed.Server.Db.assignItem then
          let (fIds, fVals, _) ← parseTableAssigns dbName t allEx "transition" trId rhsNode.getSepArgs false
          pure (qctx.runPure (mkStructWithPure oldTerm rowTyId fIds fVals))
        else lowerDbExExpr dbName t allEx rhsNode
      let goal := qctx.runPure do mkMaybeNot isAllows (← mkAppTermsPure transInvId #[oldTerm, newTerm])
      elabTableCheckThm qctx trId (mkSub trId (Name.mkSimple s!"{if isAllows then "trans_" else "trans_rejects_"}{nm}")) goal #[transInvId]
        s!"Database `{if isAllows then "example" else "rejects"} transition {nm}` on table `{t.tableName}` failed transition invariant check"
  | `Qed.Server.Db.tblPolEx =>
      let isAllows := !(stx.getArg 0).isIdent
      let opName := ((stx.getArg 1).getArg 0).getId.eraseMacroScopes; let pId : Ident := ⟨stx.getArg 2⟩
      let (kvs, user?, snaps) ← Lang.foldlCmd (stx.getArg 4).getArgs (({} : Std.HashMap Name Term), (none : Option Syntax), ({} : Std.HashMap String Term)) fun (kvs, user?, snaps) item => do
        match item.getKind with
        | `Qed.Server.Db.polExKv =>
            let k := (item.getArg 0).getId.eraseMacroScopes; let rhs := item.getArg 2
            if k == `user then return (kvs, some rhs, snaps) else return (kvs.insert k (← lowerDbExExpr dbName t allEx rhs), user?, snaps)
        | `Qed.Server.Db.polExSnap =>
            let stblId : Ident := ⟨item.getArg 1⟩; let stbl := stblId.getId.eraseMacroScopes.toString
            unless tables.any (·.tableName == stbl) do mkDbErr stblId s!"policy example `{pId.getId}`: unknown table `{stbl}` in `snap`"
            return (kvs, user?, snaps.insert stbl (← lowerDbExExpr dbName t allEx (item.getArg 3)))
        | _ => return (kvs, user?, snaps)
      let some rowTerm := kvs[`row]? | mkDbErr stx s!"`table {t.tableName}` policy example `{pId.getId}` requires `row = ...`"
      let userVal? ← match user? with
        | none => pure none | some uStx => if isNoneIdent? uStx then pure none else some <$> lowerDbExExpr dbName t allEx uStx
      let polSpecs : Array (Ident × Bool × Bool) := match opName with
        | `read => #[(mkSub pId `ReadPolicy, tInfo.hasCrossReadPolicy, false)]
        | `insert => #[(mkSub pId `InsertPolicy, tInfo.hasCrossInsertPolicy, false)]
        | `update => #[(mkSub pId `UpdatePolicy, tInfo.hasCrossUpdatePolicy, tInfo.hasTwoStateUpdatePolicy)]
        | `delete => #[(mkSub pId `DeletePolicy, tInfo.hasCrossDeletePolicy, false)]
        | `count => if tInfo.hasCountPolicy then #[(mkSub pId `CountPolicy, tInfo.hasCrossCountPolicy, false)] else #[(mkSub pId `ReadPolicy, tInfo.hasCrossReadPolicy, false)]
        | `read_meta => if tInfo.hasReadMetaPolicy then #[(mkSub pId `ReadMetaPolicy, tInfo.hasCrossReadMetaPolicy, false)] else #[(mkSub pId `ReadPolicy, tInfo.hasCrossReadPolicy, false)]
        | `write => #[(mkSub pId `InsertPolicy, tInfo.hasCrossInsertPolicy, false), (mkSub pId `UpdatePolicy, tInfo.hasCrossUpdatePolicy, tInfo.hasTwoStateUpdatePolicy), (mkSub pId `DeletePolicy, tInfo.hasCrossDeletePolicy, false)]
        | _ => #[]
      if polSpecs.any (·.2.1) && snapTyId?.isNone then mkDbErr stx "internal error: missing Snap for cross-table policy example"
      if kvs[`principal]?.isSome && (userVal?.isSome || kvs[`role]?.isSome || kvs[`session]?.isSome) then
        mkDbErr stx s!"`table {t.tableName}` policy example `{pId.getId}` cannot combine `principal = ...` with `user`/`role`/`session`"
      let fullGoal := qctx.runPure do
        let ctxTerm ← match kvs[`ctx]? with
          | some ct => pure ct
          | none =>
              match kvs[`principal]? with
              | some pT => `(Qed.Server.RequestCtx.forPrincipal ($pT : Qed.Server.Principal))
              | none =>
                  let pT : Term ← match userVal? with
                    | some u => `(Qed.Server.Principal.user $u)
                    | none => pure (mkCIdent ``Qed.Server.Principal.anonymous)
                  let cT : Term ← match kvs[`role]? with | none => pure (mkCIdent `List.nil) | some r => mkListTerm #[← mkPairTerm (Syntax.mkStrLit "role") r]
                  let aT : Term ← match kvs[`session]? with
                    | some s => `(if $s then Qed.Server.AuthMethod.session else Qed.Server.AuthMethod.bearer)
                    | none => pure (mkCIdent (if userVal?.isSome then `Qed.Server.AuthMethod.bearer else `Qed.Server.AuthMethod.none))
                  `({ auth := Qed.Server.AuthToken.ofRaw $pT $cT $aT : Qed.Server.RequestCtx })
        let snapTerm? ← match snapTyId? with
          | none => pure none
          | some sTyId =>
              let sFIds := tables.map (·.ident); let sFVals : Array Term := tables.map fun tbl => snaps[tbl.tableName]?.getD (mkCIdent `List.nil : Term)
              some <$> `({ $[$sFIds:ident := $sFVals:term],* : $sTyId })
        let oldTerm := kvs[`old]?.getD rowTerm
        Qed.mkConjBody (← Lang.mapPQ polSpecs fun (polId, isC, isTwo) => do
          let app ← if isTwo then
              mkAppTermsPure polId (if isC then #[snapTerm?.get!, ctxTerm, oldTerm, rowTerm] else #[ctxTerm, oldTerm, rowTerm])
            else if kvs[`old]?.isSome && opName == `update then
              let aOld ← mkAppTermsPure polId (if isC then #[snapTerm?.get!, ctxTerm, oldTerm] else #[ctxTerm, oldTerm])
              let aNew ← mkAppTermsPure polId (if isC then #[snapTerm?.get!, ctxTerm, rowTerm] else #[ctxTerm, rowTerm])
              `($aOld ∧ $aNew)
            else mkAppTermsPure polId (if isC then #[snapTerm?.get!, ctxTerm, rowTerm] else #[ctxTerm, rowTerm])
          mkMaybeNot isAllows app) (ascribeProp := false)
      let verb := if isAllows then "allows" else "denies"
      let kwLabel := if isAllows then "example" else "rejects"
      elabTableCheckThm qctx pId (mkSub pId (Name.mkSimple s!"policy_{opName}_{verb}_{pId.getId.eraseMacroScopes}")) fullGoal (polSpecs.map (·.1))
        s!"Database `{kwLabel} {opName} {pId.getId.eraseMacroScopes}` on table `{t.tableName}` failed policy check"
  | _ => pure ()

@[noinline] private def elabAllTableExamples (qctx : PureQuotCtx) (dbName : Name) (tables : Array ParsedTable)
    (tableInfos : Array DbTableInfo) (snapTyId? : Option Ident) : CommandElabM Unit := do
  let allEx ← Lang.foldlCmd tables ({} : Std.HashMap String (Array Name)) fun acc t => do
    let names ← Lang.foldlCmd t.examples #[] fun ns exStx => do
      let exId : Ident := ⟨exStx.getArg 1⟩; let n := exId.getId.eraseMacroScopes
      if ns.contains n then mkDbErr exId s!"duplicate `example {n}` in `table {t.tableName}`"
      return ns.push n
    return acc.insert t.tableName names
  let hasInhabs ← Lang.mapCmd tables fun t => liftTermElabM do
    return (← Meta.trySynthInstance (← Meta.mkAppM ``Inhabited #[← Term.elabType (mkIdentFrom t.ident (dbName ++ t.ident.getId)).raw])) matches .some _
  let zipped := (tables.zip tableInfos).zip hasInhabs
  Lang.foldlCmd zipped () fun _ ((t, tInfo), hasInhab) =>
    Lang.foldlCmd t.examples () fun _ s => elabOneTableEx qctx dbName tables t tInfo allEx snapTyId? hasInhab s
  Lang.foldlCmd zipped () fun _ ((t, tInfo), hasInhab) =>
    Lang.foldlCmd t.otherExs () fun _ s => elabOneTableEx qctx dbName tables t tInfo allEx snapTyId? hasInhab s

@[noinline] private def validateDbTables (dbName : Name) (tables : Array ParsedTable) : CommandElabM Unit :=
  Lang.foldlCmd tables () fun _ t => do
    Lang.foldlCmd t.cols () fun _ col => do
      if let some (rtId, rcId) := col.refs? then
        let (rt, rc) := (rtId.getId.eraseMacroScopes.toString, rcId.getId.eraseMacroScopes.toString)
        let some targetTbl := tables.find? (·.tableName == rt) | mkDbErr rtId s!"table `{t.tableName}` column `{col.colName}` references unknown table `{rt}` in `database {dbName}`"
        unless targetTbl.cols.any (·.colName == rc) do mkDbErr rcId s!"table `{t.tableName}` column `{col.colName}` references unknown column `{rt}.{rc}`"

@[noinline] private def mkDbTailCmdsPure (dbIdent : Ident) (dbName fullDbName : Name) (dbShort : String)
    (tables : Array ParsedTable) (resolved : Qed.Cloud.EnvMap (Term × Qed.Cloud.DbEnvSpec))
    (devEp? : Option Term) (hasExplicitEnv isManaged : Bool) (secrets : Array String)
    (tableSchemaTerms backfillTerms : Array Term) : PureQuotM (Array (TSyntax `command)) := do
  let mkDb (s : Name) := mkIdentFrom dbIdent (dbName ++ s)
  let (configId, ensureId, mId) := (mkDb `config, mkDb `ensureSchema, mkIdent `m)
  let envEndpointsTerm ← mkOptTerm <| ← if hasExplicitEnv then
      some <$> mkAppC `Qed.Cloud.EnvMap.mk #[resolved.dev.1, resolved.preview.1, resolved.staging.1, resolved.prod.1]
    else pure none
  let exts : Array String := tables.foldl (init := #[]) fun acc t =>
    let acc1 := if t.cols.any (·.sqlColType matches .vector _) then pushUnique acc "vector" else acc
    t.indexes.foldl (init := acc1) fun a idx =>
      match idx.method? with
      | some (mId, _) =>
          match mId.getId.eraseMacroScopes.toString with
          | "hnsw" | "ivfflat" => pushUnique a "vector"
          | "trgm" => pushUnique a "pg_trgm"
          | _ => a
      | none => a
  let cfgVal ← mkAppC `Qed.Server.Db.DbConfig.mk #[Syntax.mkStrLit dbShort, resolved.prod.1, ← mkOptTerm devEp?, envEndpointsTerm,
    quote isManaged, ← mkListTerm tableSchemaTerms, ← mkListTerm backfillTerms, quote false,
    ← mkListTerm (exts.map fun s => (Syntax.mkStrLit s : Term))]
  let tblMetaTerms ← Lang.mapPQ tables fun t => do
    let sub (leaf : Name) := mkIdentFrom t.ident (dbName ++ t.ident.getId ++ leaf)
    let (hasR, hasI, hasU, hasD) := (!t.readPols.isEmpty, !t.insertPols.isEmpty, !t.updatePols.isEmpty, !t.deletePols.isEmpty)
    mkAppC `Qed.Server.Db.TableMetaInfo.mk #[Syntax.mkStrLit t.tableName, sub `metaColNames, sub `policies,
      quote hasR, quote hasI, quote hasU, quote hasD, quote (hasI && hasU && hasD)]
  return #[
    ← `(command| abbrev $(mkDb `Tx) : Type := Qed.Server.Db.DbTx $(Syntax.mkStrLit fullDbName.toString)),
    ← Lang.mkStrArrDefPure (mkDb `secrets) secrets,
    ← `(command| def $(mkDb `tables) : Array Qed.Server.Db.TableMetaInfo := #[$[$tblMetaTerms:term],*]),
    ← `(command| def $configId : Qed.Server.Db.DbConfig := $cfgVal),
    ← `(command| def $(mkDb `ddl) : String := Qed.Server.Db.renderDatabaseExtensionsDdl ($configId).extensions ++ Qed.Server.Db.renderDatabaseDdl ($configId).tables),
    ← `(command| def $(mkDb `rlsDdl) : String := Qed.Server.Db.renderDatabaseRlsDdl ($configId).tables),
    ← `(command| @[noinline, nospecialize] def $ensureId {$mId:ident : Type → Type} [Monad $mId] [Qed.Server.MonadServer $mId] : $mId (Except Qed.Server.ApiError Unit) := Qed.Server.MonadServer.dbExecDdl $configId),
    ← `(command| instance $(mkDb `instSafeIOEnsureSchema):ident {_σ : Type} : Qed.Server.SafeIO (@$ensureId (Qed.Server.ThreadProg _σ) _ _) where noAtomic := Qed.Server.NoAtomic.io (.dbExecDdl $configId) _ .pure)]

private structure ParsedDbState where
  primaryEp? : Option (Term × Qed.Cloud.DbEnvSpec) := none
  envSlots : Qed.Cloud.EnvMap (Option (Term × Qed.Cloud.DbEnvSpec)) := Qed.Cloud.EnvMap.ofDefault none
  isManaged : Bool := false
  hasExplicitEnv : Bool := false
  secrets : Array String := #[]
  tables : Array ParsedTable := #[]
  fns : Array ParsedDbFn := #[]
  backfillClauses : Array Syntax := #[]
  invs : Array (Ident × Array Syntax) := #[]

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
            let envStr := (sc.getArg 0).getId.eraseMacroScopes.toString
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
  | `Qed.Server.Db.dbPrimaryEp =>
      if st.isManaged || st.primaryEp?.isSome || st.envSlots.prod.isSome then mkDbErr c s!"duplicate endpoint specification in `database {dbName}`"
      let (epT, secs, spec) ← parseEndpointSpec qctx dbShort (c.getArg 0) none
      return { st with primaryEp? := some (epT, spec), secrets := secs.foldl pushUnique st.secrets }
  | `Qed.Server.Db.dbEnvEp =>
      let envStr := (c.getArg 0).getId.eraseMacroScopes.toString
      if st.isManaged then mkDbErr c s!"cannot combine `managed postgres` with top-level `{envStr}` endpoint in `database {dbName}` (nest overrides under `managed postgres:`)"
      if envStr == "prod" && st.primaryEp?.isSome then mkDbErr c s!"cannot combine a default endpoint with `prod` in `database {dbName}`"
      setDbEnvSlot qctx dbName dbShort c envStr (c.getArg 1) false { st with hasExplicitEnv := st.hasExplicitEnv || envStr != "dev" }
  | `Qed.Server.Db.dbFn =>
      let fnId : Ident := ⟨c.getArg 1⟩; let fnName := fnId.getId.eraseMacroScopes.toString
      if st.fns.any (·.name == fnName) then mkDbErr fnId s!"duplicate `fn {fnName}` in `database {dbName}`"
      if ["config", "ensureSchema", "ddl", "rlsDdl", "secrets", "tables", "Snap", "Tx"].contains fnName then
        mkDbErr fnId s!"reserved name `{fnName}` cannot be used for `database` `fn`"
      let params ← Lang.foldlCmd (c.getArg 3).getSepArgs (#[] : Array (Ident × String × Term)) fun acc ps => do
        let pId : Ident := ⟨ps.getArg 0⟩; let pName := pId.getId.eraseMacroScopes.toString
        if acc.any (·.2.1 == pName) then mkDbErr pId s!"duplicate parameter `{pName}` in `database` `fn {fnName}`"
        if pName == "ctx" || pName == "row" || pName == "old" then mkDbErr pId s!"parameter `{pName}` in `database` `fn {fnName}` shadows reserved database identifier"
        let pty ← liftMacroM <| lowerSrvType (ps.getArg 2) false s!"parameter `{pName}` of `database` `fn {fnName}`"
        return acc.push (pId, pName, pty.term)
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

@[noinline, command_elab databaseCmd] def elabDatabaseCmd : CommandElab := fun stx => do
  let qctx ← Lang.getPureQuotCtxCmd
  let dbIdent : Ident := ⟨stx.getArg 2⟩; let dbName := dbIdent.getId; let dbShort := dbName.toString; let fullDbName := (← getCurrNamespace) ++ dbName
  let st ← Lang.foldlCmd (stx.getArg 4).getArgs {} (applyOneDbClause qctx dbIdent dbName dbShort)
  let some _ := st.envSlots.prod.orElse (fun _ => st.primaryEp?)
    | mkDbErr dbIdent s!"`database {dbName}` must specify an endpoint (e.g. `managed postgres`, `postgres ...`, `url secret(\"DATABASE_URL\")`, or `local`)"
  let resolved ← st.envSlots.mapM fun e slot? => match slot?.orElse (fun _ => st.primaryEp?) with
    | some p => pure p | none => mkDbErr dbIdent s!"`database {dbName}` is missing a `{e}` endpoint (specify `{e} ...`, a default endpoint, or use `managed postgres`)"
  if st.tables.isEmpty then mkDbErr dbIdent s!"`database {dbName}` must declare at least one `table`"
  validateDbTables dbName st.tables
  Lang.foldlCmd st.fns () fun _ f =>
    if st.tables.any (·.tableName == f.name) then mkDbErr f.ident s!"`database` `fn {f.name}` conflicts with `table {f.name}` in `database {dbName}`" else pure ()
  let rawFnInfos : Array DbFnInfo := st.fns.map fun f => { name := f.name, params := f.params.map (·.2.1), bodyStx := f.bodyStx }
  let resolvedFnInfos ← Lang.mapCmd st.fns fun f => do
    let (expBody, _) ← expandDbFnsInStx rawFnInfos #[dbShort] f.bodyStx
    if exprHasAnyIn expBody then validateCrossTableAnyIn st.tables expBody
    return { name := f.name, params := f.params.map (·.2.1), bodyStx := expBody, isCross := exprHasAnyIn expBody : DbFnInfo }
  Lang.elabPureCmd (Lang.mkMarkerThmPure (mkIdentFrom dbIdent (dbName ++ `_qed_database_marker)))
  Lang.foldlCmd st.tables () fun _ t => elabRowStructAndCodecs (mkIdentFrom t.ident (dbName ++ t.ident.getId)) t.cols
  let anyPolicyCross := resolvedFnInfos.any (·.isCross) || st.tables.any fun t =>
    (t.readPols ++ t.insertPols ++ t.updatePols ++ t.deletePols ++ t.countPols ++ t.readMetaPols ++ t.colReadPols.flatMap (·.exprs)).any exprHasAnyIn
  let (snapTyId?, snapConst?) ← if st.tables.size >= 2 || anyPolicyCross then do
      let snapId := mkIdentFrom dbIdent (dbName ++ `Snap); let sFIds := st.tables.map (·.ident)
      Lang.elabPureCmd do
        let sFTys ← Lang.mapPQ st.tables fun t => mkAppC ``List #[mkIdentFrom t.ident (dbName ++ t.ident.getId)]
        `(command| structure $snapId where $[$sFIds:ident : $sFTys:term]*)
      pure (some snapId, some (fullDbName ++ `Snap))
    else pure (none, none)
  Lang.foldlCmd (st.fns.zip resolvedFnInfos) () fun _ (f, fi) => do
    let (ctxVar, snapVar, dummyRow) := (mkIdent `_ctx, mkIdent `_dbSnap, mkIdent `_row)
    let lowered ← lowerDbExpr qctx #[] dummyRow none (some ctxVar) true fi.bodyStx st.tables (if fi.isCross then snapTyId?.map (fun _ => snapVar) else none) (initLocals := fi.params) (allowRow := false)
    let fnDeclId := mkIdentFrom f.ident (dbName ++ f.ident.getId)
    let pIds := f.params.map (·.1); let pTys := f.params.map (·.2.2)
    let fnCmd := qctx.runPure do
      Lang.noUnusedVarsPure <| ← if fi.isCross then
        `(command| @[simp] abbrev $fnDeclId ($snapVar:ident : $(snapTyId?.get!)) ($ctxVar:ident : Qed.Server.RequestCtx) $[($pIds:ident : $pTys:term)]* : Prop := $lowered)
      else
        `(command| @[simp] abbrev $fnDeclId ($ctxVar:ident : Qed.Server.RequestCtx) $[($pIds:ident : $pTys:term)]* : Prop := $lowered)
    elabCommand fnCmd
  let (tableInfos, tableSchemaTerms, rlsGraphNodes) ←
    Lang.foldlCmd st.tables (#[], #[], #[]) fun (infos, schTs, gNodes) t => do
      let (info, schT, gNode) ← elabTableBody qctx dbName fullDbName dbShort resolvedFnInfos st.tables snapTyId? t
      return (infos.push info, schTs.push schT, gNodes.push gNode)
  validatePostgresRlsGraph dbName rlsGraphNodes
  elabAllTableExamples qctx dbName st.tables tableInfos snapTyId?
  let backfillTerms ← Lang.mapCmd st.backfillClauses (elabBackfillClause qctx dbName tableInfos)
  Lang.elabPureCmds (mkDbTailCmdsPure dbIdent dbName fullDbName dbShort st.tables resolved (st.envSlots.dev.map Prod.fst) st.hasExplicitEnv st.isManaged st.secrets tableSchemaTerms backfillTerms)
  let mkDb (s : Name) := mkIdentFrom dbIdent (dbName ++ s)
  let dbAliases : Array (String × Term) := #[("secrets", mkDb `secrets), ("tables", mkDb `tables)]
  let tblMetaUnfolds := st.tables.flatMap fun t => #[fullDbName ++ t.ident.getId ++ `metaColNames, fullDbName ++ t.ident.getId ++ `policies]
  let dbUnfolds : Array Name := #[fullDbName ++ `secrets, fullDbName ++ `tables] ++ tblMetaUnfolds
  Lang.foldlCmd st.invs () fun _ (invId, exprs) =>
    Qed.Verify.Core.elabStaticMetaInv dbShort (fullDbName ++ invId.getId.eraseMacroScopes) dbAliases dbUnfolds invId exprs
  modifyEnv fun env => databaseRegistry.addEntry env {
    dbName := fullDbName, shortName := dbShort, configConst := fullDbName ++ `config, ensureSchemaConst := fullDbName ++ `ensureSchema,
    snapTypeConst? := snapConst?, secrets := st.secrets, hasDevFallback := st.envSlots.dev.isSome, isManaged := st.isManaged,
    envSpecs := { dev := resolved.dev.2, preview := resolved.preview.2, staging := resolved.staging.2, prod := resolved.prod.2 },
    tables := tableInfos, fns := resolvedFnInfos }

end DbElabImpl
end Qed.Server.Db
