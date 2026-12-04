import Qed.Schema.Codec
import Qed.Schema.Registry
import Qed.Verify.Core

namespace Qed

section SchemaParsers
open Lean Parser Qed.Lang
private abbrev pType : Parser := withPosition (categoryParser `qedType 0)
private abbrev pExpr : Parser := categoryParser `qedExpr 0
private def schemaCtxOpt : Parser := optional (checkLineEq >> "(" >> commaSep1 schemaCtxParamP >> ")")
private def schemaFieldHidden : Parser := node `Qed.schemaFieldHidden (atomic ((identEq `hidden <|> identEq `json) >> checkNoWsBefore "" >> "(") >> pType >> ")")
private def schemaFieldCall   : Parser := node `Qed.schemaFieldCall (atomic (ident >> checkNoWsBefore "" >> "(") >> sepBy (categoryParser `qedCallArg 0) "," >> ")")
private def schemaFieldSpec   : Parser := schemaFieldHidden <|> schemaFieldCall <|> pType
private def schemaFieldP        : Parser := node `Qed.schemaField (withPosition (
  ident >> ":" >> schemaFieldSpec >> optional (checkLineEq >> "=" >> pExpr) >> optional (checkColGt >> symbol "where" >> sepBy1 pExpr ",")))
private def schemaExampleFieldP : Parser := node `Qed.schemaExampleField (ident >> "=" >> pExpr)
private def schemaExampleP      : Parser := node `Qed.schemaExample (withPosition (atomic (symbol "example" >> ident) >> optional (symbol "from" >> ident) >> ":" >> qedInlineOrIndent "expected `schema` example fields" schemaExampleFieldP))
private def schemaRejectsP      : Parser := node `Qed.schemaRejects (withPosition (atomic (identEq `rejects >> ident) >> optional (symbol "from" >> ident) >> ":" >> qedInlineOrIndent "expected `schema` rejects fields" schemaExampleFieldP))
private def schemaInvP          : Parser := node `Qed.schemaInv (withPosition (atomic (identEq `invariant >> ident >> ":") >> sepBy1 pExpr ","))
def schemaItemP                 : Parser := schemaExampleP <|> schemaRejectsP <|> schemaInvP <|> schemaFieldP
@[command_parser] def schemaCmd : Parser := opaqueP (node `Qed.schemaCmd (
  optional Command.docComment >> withPosition (
    atomic (optional (symbol "private") >> identEq `schema) >> ident >> schemaCtxOpt >> ":" >>
    checkColGt "expected indented `schema` fields" >> many1Indent schemaItemP)))
private def enumParamP   : Parser := node `Qed.enumParam (ident >> ":" >> pType)
def enumVariantP : Parser := node `Qed.enumVariant (withPosition (
  ident >> optional (checkNoWsBefore "" >> "(" >> commaSep1 enumParamP >> ")") >> optional (checkLineEq >> "=" >> strLit)))
@[command_parser] def enumCmd : Parser := opaqueP (node `Qed.enumCmd (
  optional Command.docComment >> withPosition (
    atomic (optional (symbol "private") >> identEq `enum) >> ident >> ":" >> checkColGt "expected indented `enum` variants" >> many1Indent enumVariantP)))
@[command_parser] def constCmd : Parser := opaqueP (node `Qed.constCmd (
  optional Command.docComment >> atomic (optional (symbol "private") >> identEq `const >> ident) >> optional (":" >> pType) >> "=" >> pExpr))
private def fieldExampleP : Parser := node `Qed.fieldExample (withPosition (atomic (symbol "example" >> ident >> ":") >> pExpr))
private def fieldRejectsP : Parser := node `Qed.fieldRejects (withPosition (atomic (identEq `rejects >> ident >> ":") >> pExpr))
@[command_parser] def fieldCmd : Parser := opaqueP (node `Qed.fieldCmd (
  optional Command.docComment >> withPosition (
    atomic (optional (symbol "private") >> identEq `field) >> ident >> schemaCtxOpt >>
    ":" >> pType >> checkColGt >> symbol "where" >> ident >> "=>" >> sepBy1 pExpr "," >>
    many (checkColGt >> (fieldExampleP <|> fieldRejectsP)))))
end SchemaParsers

section SchemaElab
open Lean Elab Command Term Meta Qed.Lang

@[noinline] private def lowerSchemaFieldSpec (stx : Syntax) : MacroM Term := match stx.getKind with
  | `Qed.schemaFieldHidden => do
      if (stx.getArg 0).getId.eraseMacroScopes == `json then
        Macro.throwErrorAt stx "`json(T)` is not a schema codec; write the type `T` directly (for example `Book[]`), or use `hidden(T)` to omit a form field such as `String` or `Nat` from `<Schema.Form>`"
      let t := (← lowerQedType (stx.getArg 2) false).1; runPQMacro `(hidden $t)
  | `Qed.schemaFieldCall   => do let args ← (stx.getArg 2).getSepArgs.mapM fun a => lowerSimpleQedExpr .val (a.getArg 0); runPQMacro (mkAppTermsPure ⟨stx.getArg 0⟩ args)
  | _                      => do return (← lowerQedType stx false).1

private def primSchemaTypes : Array (Name × Name) :=
  #[(``String, ``Qed.Codec.text), (``Nat, ``Qed.Codec.nat), (``Int, ``Qed.Codec.int), (``Bool, ``Qed.Codec.checkbox), (``Qed.Date, ``Qed.Codec.date)]

@[noinline] private def resolveCodecBase? (qctx : PureQuotCtx) (fieldName : Name) (rawSpec : Term) (fuel : Nat := 16) : TermElabM (Option (Term × Option Term)) := do
  match fuel with
  | 0 => return none
  | fuel + 1 =>
  if let `($fn:ident $arg:term) := rawSpec then
    if fn.getId.eraseMacroScopes == `hidden then
      let some (base, ty?) ← resolveCodecBase? qctx fieldName arg fuel
        | throwErrorAt rawSpec m!"schema field `{fieldName}` uses `hidden(...)` on `{arg}`, which has no default `Codec` or JSON (`ToJson`/`FromJson`) instances."
      return some (qctx.runPure `(Qed.Codec.hidden $base), ty?)
  let scopedSpec := qctx.runPure `(open Qed.Codec in $rawSpec)
  let e ← elabTermAndSynthesize scopedSpec none; let ety ← whnf (← instantiateMVars (← inferType e))
  if ety.isAppOfArity ``Qed.Codec 1 then return some (scopedSpec, none)
  if ety.isSort then
    let eWhnf ← whnf (← instantiateMVars e)
    if let some (_, codecNm) := primSchemaTypes.find? (eWhnf.isConstOf ·.1) then return some (mkCIdent codecNm, some rawSpec)
    if (← trySynthInstance (← mkAppM ``Qed.DefaultCodec #[e])) matches .some _ then return some (qctx.runPure `((Qed.DefaultCodec.codec : Qed.Codec $rawSpec)), some rawSpec)
    return none
  throwErrorAt rawSpec m!"schema field `{fieldName}` must be a type (`String`, `Nat`, `Int`, `Bool`, `Date`, ...) or a `Codec` (e.g. `select([...])`, `textarea`, `hidden(String)`), but this has type{indentExpr ety}"

private structure ResolvedField where mk ::
  (input valTy predTerm : Term) (isRefined hasCodec isJson isLawful isProto isLawfulP isBEq isLawfulBEq : Bool)
  (tyName : Name) (hasInhab hasRepr : Bool)
deriving Inhabited

private structure SchemaInvInfo where mk :: (invId invCId : Ident) (invAppInFs : Term) (invLabel : String)
private structure SchemaCtx where mk ::
  (t : Ident) (cbns : Array Ident) (cbts : Array Term) (tApp : Term)
  (fs : Array Ident) (inputs valTys preds : Array Term) (refined : Array Bool) (whereLabels : Array String)
  (invInfo? : Option SchemaInvInfo := none) (isPrivate : Bool := false)
private structure ParsedDataHeader where mk ::
  (cbns : Array Ident) (cbts : Array Term) (fStxs exampleStxs rejectStxs invStxs : Array Syntax)
  (fs : Array Ident) (whereRawExprs : Array (Array Syntax)) (whereLabels : Array String) (whereClauses : Array (Array Term))
private structure ParsedEnumVariant where mk :: (ident : Ident) (params : Array (Ident × Term)) (wireName : String) deriving Inhabited

@[noinline] private def SchemaCtx.appToPure (sc : SchemaCtx) (head : Term) : PureQuotM Term := mkAppTermsPure head (sc.cbns.map (⟨·.raw⟩))
@[noinline, nospecialize] private def liftMacroCmd {α : Type} (m : MacroM α) : CommandElabM α := liftMacroM m
@[noinline] private def elabCmdsVis (isPrivate : Bool) (cmds : Array (TSyntax `command)) : CommandElabM Unit :=
  Lang.foldlCmd cmds () fun _ c => elabCmdWithVis isPrivate c
@[noinline] private def elabCmdsVisNoInfo (isPrivate : Bool) (cmds : Array (TSyntax `command)) : CommandElabM Unit :=
  Elab.withEnableInfoTree false (elabCmdsVis isPrivate cmds)
@[noinline, nospecialize] private def withCtxDecls {α : Type} (cbns : Array Ident) (cbts : Array Term) (k : TermElabM α) (i : Nat := 0) : TermElabM α := do
  if i < cbns.size then withLocalDeclD cbns[i]!.getId (← elabType cbts[i]!) fun _ => withCtxDecls cbns cbts k (i + 1) else k
termination_by cbns.size - i

@[noinline] private def probeInst (cls : Name) (ty : Expr) : MetaM Bool := do
  if let some goal ← try some <$> mkAppM cls #[ty] catch _ => pure none then return (← trySynthInstance goal) matches .some _ else return false

@[noinline] private def probeTypeTraits (ty : Expr) : MetaM (Bool × Bool × Bool × Bool × Bool × Bool × Bool × Bool) := do
  let tryS (c : Name) (args : Array (Option Expr)) := do return (← trySynthInstance (← mkAppOptM c args)) matches .some _
  let (hasBEq, isLawfulBEq) ← match ← trySynthInstance (← mkAppM ``BEq #[ty]) with | .some bi => pure (true, ← tryS ``LawfulBEq #[some ty, some bi]) | _ => pure (false, false)
  let isJson ← if ← probeInst ``Qed.ToJson ty then probeInst ``Qed.FromJsonField ty else pure false
  let isLawful ← if isJson then do
      if ← probeInst ``Qed.LawfulJson ty then
        match ← trySynthInstance (← mkAppM ``Qed.ToJson #[ty]), ← trySynthInstance (← mkAppM ``Qed.FromJsonField #[ty]) with
        | .some tj, .some fj => tryS ``Qed.LawfulFromJsonField #[some ty, some tj, some fj] | _, _ => pure false
      else pure false
    else pure false
  let isProto ← if ← probeInst ``Qed.ToProtoField ty then probeInst ``Qed.FromProtoField ty else pure false
  return (isJson, isLawful, isProto, ← if isProto then probeInst ``Qed.LawfulProtoField ty else pure false, hasBEq, isLawfulBEq, ← probeInst ``Inhabited ty, ← probeInst ``Repr ty)

@[noinline] private def checkDecPredErrors (kindName : String) (f : Ident) (inp : Term) (savedLog : MessageLog) (preCount : Nat) : TermElabM Unit := do
  if ← ((← Core.getMessageLog).toList.drop preCount).anyM fun msg => return ((← msg.data.toString).splitOn "DecidablePred").length > 1 then
    Core.setMessageLog savedLog
    throwErrorAt inp m!"{kindName} field `{f.getId}` has a refinement that isn't decidable, so validity can't be computed (no `DecidablePred` for it).\n\nThe usual cause is a predicate written with `def`. Write it inline with `where …` or as an `abbrev`, so Lean sees it reduces to a decidable check:\n    abbrev MyPredicate (x : …) : Prop := …\nIf it genuinely can't be decided, give it a `DecidablePred` instance."

@[noinline] private def checkRefinementDecidable (kindName : String) (ref : Ident) (α : Expr) (predTerm : Term) : TermElabM Expr := do
  let savedLog ← Core.getMessageLog; let predE ← elabTermEnsuringType predTerm (some (← mkArrow α (mkSort Level.zero)))
  unless (← trySynthInstance (← mkAppM ``DecidablePred #[predE])) matches .some _ do
    checkDecPredErrors kindName ref predTerm savedLog savedLog.toList.length
    throwErrorAt predTerm m!"{if kindName == "field" then s!"field `{ref.getId}`" else s!"{kindName} field `{ref.getId}`"} has a refinement that isn't decidable (no `DecidablePred` for it).\n\nWrite it inline with `where ...` or as an `abbrev`, or provide a `DecidablePred` instance."
  return predE

@[noinline] private def mkResolvedField (input valTy predTerm : Term) (isRefined hasCodec : Bool) (α fieldTy : Expr) (checkBaseInhab : Bool := false) : TermElabM ResolvedField := do
  let (isJson, isLawful, isProto, isLawfulP, isBEq, isLawfulBEq, hasInhab0, hasRepr) ← probeTypeTraits fieldTy
  let hasInhab ← if checkBaseInhab && isRefined then probeInst ``Inhabited α else pure hasInhab0
  return .mk input valTy predTerm isRefined hasCodec isJson isLawful isProto isLawfulP isBEq isLawfulBEq ((← whnf α).constName?.getD .anonymous) hasInhab hasRepr

@[noinline] private def elabSchemaFieldsAux (qctx : PureQuotCtx) (cbns : Array Ident) (cbts : Array Term)
    (fs : Array Ident) (rawSpecs : Array Term) (whereClauses : Array (Array Term)) : TermElabM (Array ResolvedField) :=
  withCtxDecls cbns cbts do
    mapArrM ((fs.zip rawSpecs).zip whereClauses) fun ((f, rawSpec), preds) => do
      match ← resolveCodecBase? qctx f.getId rawSpec with
      | some (base, directTy?) =>
          let inp := if preds.isEmpty then base else qctx.runPure do `(Qed.Codec.refine $base (fun $f:ident => $(← mkConjBody preds)))
          let savedLog ← Core.getMessageLog; let c ← elabTermAndSynthesize inp none; checkDecPredErrors "schema" f inp savedLog savedLog.toList.length
          match (← instantiateMVars (← inferType c)).getAppFnArgs with
          | (``Qed.Codec, #[α]) =>
              let isRefined := !(← isDefEq (mkApp2 (mkConst ``Qed.Codec.valid) α c) (Expr.lam `x α (mkConst ``True) .default))
              let valTy ← match directTy? with | some dt => pure dt | none => try PrettyPrinter.delab α catch _ => pure (qctx.runPure `(Qed.Codec.Val $inp))
              mkResolvedField inp valTy (qctx.runPure `(($inp).valid)) isRefined true α α
          | _ => throwErrorAt rawSpec m!"failed to resolve schema field `{f.getId}` to a `Codec`"
      | none =>
          let (α, isRefined) := (← elabType rawSpec, !preds.isEmpty)
          let predTerm := qctx.runPure do if isRefined then `(fun $f:ident : $rawSpec => $(← mkConjBody preds)) else `(fun (_ : $rawSpec) => True)
          let fieldTy ← if isRefined then mkAppM ``Qed.Field #[← checkRefinementDecidable "schema" f α predTerm] else pure α
          mkResolvedField rawSpec rawSpec predTerm isRefined false α fieldTy (checkBaseInhab := true)

@[noinline] private def mkStructBeqCmdsPure (tId : Name) (cbns : Array Ident) (cbts : Array Term) (tApp : Term) (fs : Array Ident) (allLawfulBEq : Bool) : PureQuotM (Array (TSyntax `command)) := do
  let (beqFnId, bcId) := (mkIdent (tId ++ `beq), mkIdent (tId ++ `_beqCodec))
  let appTo (head : Term) : PureQuotM Term := mkAppTermsPure head (cbns.map (⟨·.raw⟩))
  let (beqApp, bcApp) := (← appTo ⟨beqFnId.raw⟩, ← appTo ⟨bcId.raw⟩)
  let beqExpr ← if fs.isEmpty then `(true) else Lang.foldlPQ (fs.extract 1 fs.size) (← `(a.$(fs[0]!):ident == b.$(fs[0]!):ident)) fun acc fi => `($acc && (a.$fi:ident == b.$fi:ident))
  let defCmd ← `(command| def $beqFnId $[($cbns:ident : $cbts:term)]* (a b : $tApp) : Bool := $beqExpr)
  if !allLawfulBEq then return #[defCmd, ← `(command| instance $(mkIdent (tId ++ `instBEq)):ident $[($cbns:ident : $cbts:term)]* : BEq $tApp := ⟨$beqApp⟩)]
  return #[defCmd,
    ← `(command| private def $bcId $[($cbns:ident : $cbts:term)]* : Qed.StructBeqCodec $tApp where
          beq := $beqApp; eq_of_beq {a b} h := by cases a; cases b; dsimp only [$beqFnId:ident] at h; simp only [Bool.and_eq_true, beq_iff_eq] at h; simp_all only
          beq_rfl {a} := by cases a; dsimp only [$beqFnId:ident]; simp only [beq_self_eq_true, Bool.and_self]),
    ← `(command| instance $(mkIdent (tId ++ `instBEq)):ident $[($cbns:ident : $cbts:term)]* : BEq $tApp := ($bcApp).instBEq),
    ← `(command| instance $(mkIdent (tId ++ `instLawfulBEq)):ident $[($cbns:ident : $cbts:term)]* : LawfulBEq $tApp := ($bcApp).instLawfulBEq),
    ← `(command| instance (priority := low) $(mkIdent (tId ++ `instDecidableEq)):ident $[($cbns:ident : $cbts:term)]* : DecidableEq $tApp := ($bcApp).instDecidableEq)]

@[noinline] private def mkAutoDeriveCmdsPure (sc : SchemaCtx) (resolved : Array ResolvedField) (defaultMasks : Array Bool) (allDefsSatInv : Bool := false) : PureQuotM (Array (TSyntax `command)) := do
  let mut out : Array (TSyntax `command) ← if sc.cbns.isEmpty && resolved.all (·.hasRepr) then pure #[← `(command| deriving instance Repr for $(sc.t))] else pure #[]
  if sc.cbns.isEmpty then
    if sc.invInfo?.isNone && (resolved.zip defaultMasks).all fun (rf, hasDef) => hasDef || (!rf.isRefined && rf.hasInhab) then
      let inits ← Lang.foldlPQ ((sc.fs.zip resolved).zip defaultMasks) (#[] : Array (TSyntax ``Lean.Parser.Term.structInstField)) fun acc ((f, rf), hasDef) =>
        if hasDef then pure acc else do return acc.push (← `(Lean.Parser.Term.structInstField| $f:ident := (default : $(rf.valTy))))
      out := out.push (← `(command| instance (priority := low) $(mkIdent (sc.t.getId ++ `instInhabited)):ident : Inhabited $(sc.t) := ⟨{ $[$inits:structInstField],* }⟩))
    else if sc.invInfo?.isSome && allDefsSatInv then
      out := out.push (← `(command| instance (priority := low) $(mkIdent (sc.t.getId ++ `instInhabited)):ident : Inhabited $(sc.t) := ⟨{}⟩))
  return out

@[noinline] private def mkSchemaFormCmdsPure (sc : SchemaCtx) (draftId : Ident) : PureQuotM (Array (TSyntax `command)) := do
  let (tId, cbns, cbts, tApp, fs, pairs) := (sc.t.getId, sc.cbns, sc.cbts, sc.tApp, sc.fs, sc.fs.zip sc.inputs)
  let draftFields ← Lang.mapPQ fs fun f => return ({ ident := f, wireKey := f.getId.toString, valTy := ← `(String) } : StructFieldSpec)
  let runCalls ← Lang.mapPQ (pairs.zip sc.refined) fun ((f, inp), r) => if r then `(($inp).run (d.$f:ident)) else `(($inp).parse (d.$f:ident))
  let (parseId, canId, viewId) := (mkIdent (tId ++ `parse), mkIdent (tId ++ `canSubmit), mkIdent (tId ++ `formView))
  let (parseApp, canApp, viewApp) := (← sc.appToPure ⟨parseId.raw⟩, ← sc.appToPure ⟨canId.raw⟩, ← sc.appToPure ⟨viewId.raw⟩)
  let (rhs, n) := (← mkConjBody (← Lang.mapPQ runCalls fun rc => `(($rc).isSome)) (ascribeProp := false), runCalls.size)
  let pf ← Lang.foldrPQ (runCalls.extract 0 (n - 1)) (← `(term| Qed.optionBind_pure_isSome_iff $(runCalls[n - 1]!) _)) fun rc acc => `(term| Qed.optionBind_isSome_iff $rc _ (fun _ => $acc))
  let canSubmitPf ← if n ≤ 2 then pure pf else do `(term| Iff.trans $pf $(← Lang.foldlPQ (Array.range (n - 2)) (← `(term| Iff.rfl)) fun acc _ => `(term| and_assoc.symm.trans $acc)))
  let rowGroups ← Lang.mapPQ (pairs.zip runCalls) fun ((f, inp), rc) =>
    `(term| ($inp).renderFieldRow (d.$f:ident) ($rc).isNone $(Syntax.mkStrLit (toString f.getId)) $(Syntax.mkStrLit ("Please enter a valid " ++ toString f.getId)) (fun v => onEdit { d with $f:ident := v }))
  let (viewBody, validBodyPf) := (← Lang.foldrPQ rowGroups (← `(term| [Codec.submitBtn ($parseApp d) submit])) fun g acc => `(term| $g ++ $acc),
    ← Lang.foldrPQ sc.inputs (← `(term| Codec.submitBtn_validIn inForm ($parseApp d) submit)) fun _ acc => `(term| Codec.renderFieldRowCons_validIn inForm _ _ _ _ _ _ _ $acc))
  let (parseBody, canSubmitCmd) ← match sc.invInfo? with
    | none => pure (← `(do $[let $fs:ident ← $runCalls:term]* return { $[$fs:ident],* }),
        ← `(command| theorem $(mkIdent (tId ++ `canSubmit_iff)) $[($cbns:ident : $cbts:term)]* (d : $draftId) : $canApp d = true ↔ $rhs := by unfold $canId $parseId; exact $canSubmitPf))
    | some info => pure (← `(do $[let $fs:ident ← $runCalls:term]* if _hInv : $(info.invAppInFs) then return { $[$fs:ident],*, _inv := _hInv } else none),
        ← `(command| theorem $(mkIdent (tId ++ `canSubmit_iff)) $[($cbns:ident : $cbts:term)]* (d : $draftId) : $canApp d = true ↔ ∃ _x : $tApp, $parseApp d = some _x := Option.isSome_iff_exists))
  return #[← `(command| structure $draftId where $[$fs:ident : String := ""]* deriving Inhabited, Repr),
           ← `(command| def $(mkIdent (tId ++ `Draft ++ `empty)) : $draftId := {})] ++
           (← mkStructBeqCmdsPure draftId.getId #[] #[] ⟨draftId.raw⟩ fs true) ++
           (← mkStructJsonCmdsPure draftId draftFields { fixedDepthBound := some 1 }) ++ #[
    ← `(command| def $parseId $[($cbns:ident : $cbts:term)]* (d : $draftId) : Option $tApp := $parseBody),
    ← `(command| def $canId $[($cbns:ident : $cbts:term)]* (d : $draftId) : Bool := ($parseApp d).isSome), canSubmitCmd,
    ← `(command| def $viewId {msg : Type} $[($cbns:ident : $cbts:term)]* (d : $draftId) (onEdit : $draftId → msg) (submit : $tApp → msg) : Html msg := el "div" [cls "qed-form"] $viewBody),
    ← `(command| @[simp] theorem $(mkIdent (tId ++ `formView_validIn)) {msg : Type} $[($cbns:ident : $cbts:term)]* (inForm : Bool) (d : $draftId) (onEdit : $draftId → msg) (submit : $tApp → msg) :
          Html.validIn ⟨.normal, false, false, inForm⟩ ($viewApp d onEdit submit) = true := Codec.formDiv_validIn inForm _ $validBodyPf)]

private def collectStxLits {α : Type} [BEq α] (extract : Syntax → Option α) (stx : Syntax) (acc : Array α) (fuel : Nat := 2048) : Array α :=
  match fuel with
  | 0 => acc
  | fuel + 1 => stx.getArgs.foldl (fun a ch => collectStxLits extract ch a fuel) (match extract stx with | some v => pushUnique acc v | none => acc)

@[noinline] private def tryCheckPropWithTactic (goalTerm : Term) (tacStx : TSyntax `tactic) : CommandElabM Bool :=
  Elab.withEnableInfoTree false <| Qed.Diag.probeTermElabOk do discard <| elabTermEnsuringType (← `(by $tacStx:tactic)) (← elabType goalTerm); synthesizeSyntheticMVarsNoPostponing; return true

@[noinline] private def resolveSchemaDeclName (isPrivate : Bool) (declBase : Name) : CommandElabM Name := do
  let full := (← getCurrNamespace) ++ declBase
  if isPrivate then return mkPrivateName (← getEnv) full else return full

@[noinline] private def proveExprWithTactic (goalTy : Expr) (tacStx : TSyntax `tactic) : CommandElabM (Option Expr) := do
  let saved ← get
  try
    let pf? ← Elab.withEnableInfoTree false <| liftTermElabM do
      let pf ← elabTermEnsuringType (← `(by $tacStx:tactic)) (some goalTy)
      synthesizeSyntheticMVarsNoPostponing
      let pf ← instantiateMVars pf
      if pf.hasMVar || pf.hasSorry then return none else return some pf
    if (← get).messages.hasErrors || pf?.isNone then set saved; return none
    return pf?
  catch _ => set saved; return none

@[noinline] private def proveGoalTermWithTactic (goalTerm : Term) (tacStx : TSyntax `tactic) : CommandElabM (Option (Expr × Expr)) := do
  let saved ← get
  try
    let res? ← Elab.withEnableInfoTree false <| liftTermElabM do
      let ty ← elabType goalTerm
      let pf ← elabTermEnsuringType (← `(by $tacStx:tactic)) (some ty)
      synthesizeSyntheticMVarsNoPostponing
      let (ty, pf) := (← instantiateMVars ty, ← instantiateMVars pf)
      if ty.hasMVar || pf.hasMVar || pf.hasSorry then return none else return some (ty, pf)
    if (← get).messages.hasErrors || res?.isNone then set saved; return none
    return res?
  catch _ => set saved; return none

@[noinline] private def addSchemaThm (isPrivate : Bool) (declBase : Name) (ref : Syntax) (ty pf : Expr) : CommandElabM Unit := do
  let name ← resolveSchemaDeclName isPrivate declBase
  Elab.withEnableInfoTree false <| liftTermElabM do
    addDecl (.thmDecl { name, levelParams := [], type := ty, value := pf })
    addDeclarationRangesFromSyntax name ref

@[noinline] private def addSchemaDef (isPrivate : Bool) (declBase : Name) (ref : Syntax) (ty val : Expr) : CommandElabM Unit := do
  let name ← resolveSchemaDeclName isPrivate declBase
  Elab.withEnableInfoTree false <| liftTermElabM do
    addAndCompile (.defnDecl { name, levelParams := [], type := ty, value := val, hints := .regular 0, safety := .safe })
    enableRealizationsForConst name; addDeclarationRangesFromSyntax name ref

@[noinline] private def mkSchemaRefinementTacsPure : PureQuotM (TSyntax `tactic × TSyntax `tactic) := do
  let simpTac ← `(tactic| simp only [Qed.Codec.valid, Qed.Codec.refine, Qed.Codec.hidden, Qed.Codec.text, Qed.Codec.textarea,
      Qed.Codec.nat, Qed.Codec.int, Qed.Codec.checkbox, Qed.Codec.date, Qed.Codec.select, Qed.Codec.radios, Qed.Lang.QedVal.val_id])
  return (simpTac, ← `(tactic| ((try $simpTac:tactic) <;> first | qedCloseGround | rfl | decide | omega | trivial | (simp_all; try qedCloseGround; try rfl; try decide; try omega))))

@[noinline] private def mkRejectsNegTacPure (simpTac : TSyntax `tactic) : PureQuotM (TSyntax `tactic) :=
  `(tactic| ((try $simpTac:tactic) <;> first | qedCloseGround | decide | omega | (intro _h; simp_all; try omega; try qedCloseGround; try decide)))

@[noinline] private def mkWitnessCandsPure (rf : ResolvedField) (rawWheres : Array Syntax) : PureQuotM (Array Term) := do
  let nats := (rawWheres.foldl (fun acc w => collectStxLits (fun s => if s.getKind == ``qedLitNum then some (⟨s.getArg 0⟩ : TSyntax `num).getNat else none) w acc) #[]).toList
  match rf.tyName with
  | ``Bool => return #[← `((Bool.true : Bool)), ← `((Bool.false : Bool))]
  | ``Nat  => Lang.mapPQ ((nats.flatMap fun n => [n, n + 1, n - 1]) ++ [0, 1, 2, 3, 5, 10, 18, 21, 50, 100]).eraseDups.toArray fun k => `(($(quote k) : Nat))
  | ``Int  => Lang.mapPQ ((nats.flatMap fun n => let z : Int := Int.ofNat n; [z, z + 1, z - 1, -z, -z - 1, -z + 1]) ++ [(0 : Int), 1, -1, 2, 10, 100]).eraseDups.toArray fun k =>
      if k >= 0 then `(($(quote k.toNat) : Int)) else `((-($(quote (-k).toNat) : Int)))
  | ``String =>
      let strs := (rawWheres.foldl (fun acc w => collectStxLits (fun s => if s.getKind == ``qedLitStr then some (⟨s.getArg 0⟩ : TSyntax `str).getString else none) w acc) #[]).toList
      let lens := nats.flatMap fun n => (if n > 0 && n ≤ 64 then [String.ofList (List.replicate n 'a')] else []) ++ (if n + 1 ≤ 64 then [String.ofList (List.replicate (n + 1) 'a')] else [])
      Lang.mapPQ (strs ++ ["", "a", "alice", "a@b.com", "https://example.com", "12345678", "aaaaaaaaaa"] ++ lens).eraseDups.toArray fun s => `(($(quote s) : String))
  | ``Qed.Date => return #[← `(({ year := 2026, month := 1, day := 1 } : Qed.Date))]
  | _          => if rf.hasInhab then return #[← `((default : $(rf.valTy)))] else return #[]

@[noinline] private def synthesizeFieldWitnessExpr? (pfTac : TSyntax `tactic) (rf : ResolvedField) (paramTy : Expr) (rawWheres : Array Syntax) : CommandElabM (Option Expr) := do
  if !rf.isRefined then
    if !rf.hasInhab then return none
    return some (← Elab.withEnableInfoTree false <| liftTermElabM do
      let e ← elabTermEnsuringType (← `((default : $(rf.valTy)))) (some paramTy)
      synthesizeSyntheticMVarsNoPostponing; instantiateMVars e)
  let args := paramTy.getAppArgs
  let (valTyE, predE) := (args[0]!, args[1]!)
  Lang.foldlCmd (← Lang.runPQ (mkWitnessCandsPure rf rawWheres)) none fun acc? cand => do
    if acc?.isSome then return acc?
    let saved ← get
    try
      let vE ← Elab.withEnableInfoTree false <| liftTermElabM do
        let e ← elabTermEnsuringType cand (some valTyE); synthesizeSyntheticMVarsNoPostponing; instantiateMVars e
      if (← get).messages.hasErrors then set saved; return none
      match ← proveExprWithTactic (mkApp predE vE) pfTac with
      | some pfE => return some (mkApp4 (Lean.mkConst ``Qed.Field.mk) valTyE predE vE pfE)
      | none => set saved; return none
    catch _ => set saved; return none

@[noinline] private def emitSatisfiableCmdsRaw (isPrivate : Bool) (t : Ident) (cbns : Array Ident) (cbts : Array Term) (tApp : Term) (ref : Syntax) (witness : Term) : CommandElabM Unit := do
  elabCmdsVisNoInfo isPrivate (← Lang.runPQ do
    let mut cs := #[← `(command| theorem $(mkIdentFrom ref (t.getId ++ `satisfiable)) $[($cbns:ident : $cbts:term)]* : ∃ _x : $tApp, True := ⟨$witness, trivial⟩)]
    if cbns.isEmpty then cs := cs.push (← `(command| instance $(mkIdentFrom ref (t.getId ++ `instNonempty)):ident : Nonempty $t := ⟨$witness⟩))
    return cs)

@[noinline] private def checkFieldUnsat (ref : Syntax) (valTy predTerm : Term) (simpTac : TSyntax `tactic) (errMsg : MessageData) : CommandElabM Unit := do
  let (goalT, tac) ← Lang.runPQ do return (← `(∀ _qed_x : $valTy, ¬ $predTerm _qed_x), ← `(tactic| (intro _qed_x; (try $simpTac:tactic) <;> first | omega | decide | (cases _qed_x <;> decide))))
  if ← tryCheckPropWithTactic goalT tac then throwErrorAt ref errMsg

@[noinline] private def checkSchemaInvUnsat (sc : SchemaCtx) (info : SchemaInvInfo) (simpTac : TSyntax `tactic) : CommandElabM Unit := do
  let (fs, valTys) := (sc.fs, sc.valTys)
  let (goalT, tac) ← Lang.runPQ do
    let mut checks ← Lang.foldlPQ (Array.range fs.size) (#[] : Array Term) fun acc i =>
      if sc.refined[i]! then do return acc.push (← `($(sc.preds[i]!) $(fs[i]!))) else pure acc
    checks := checks.push (← mkAppTermsPure ⟨info.invId.raw⟩ (fs.map (⟨·.raw⟩)))
    let binders ← Lang.mapPQ (fs.zip valTys) fun (f, ty) => `(bracketedBinder| ($f:ident : $ty))
    let body ← `(¬ ($(← mkConjBody checks (ascribeProp := false))))
    let invId := info.invId
    return (← `(∀ $[$binders:bracketedBinder]*, $body),
      ← `(tactic| (intro $[$fs:ident]*; (try simp only [$invId:ident]); (try $simpTac:tactic) <;> first | omega | decide | (intro _h; simp_all; try omega; try decide))))
  if ← tryCheckPropWithTactic goalT tac then
    throwErrorAt sc.t m!"Schema `{sc.t.getId}` is unsatisfiable: contradictory `where` / `invariant` constraints (`{info.invLabel}`): no values can ever satisfy it.\n\nHint: Fix or remove the conflicting `where` or `invariant` conditions on `{sc.t.getId}`."

@[noinline] private def mkCheckedFieldVal (isRefined checkNow : Bool) (predTerm valTerm : Term) (valStx : Syntax) (pfTac : TSyntax `tactic) (errMsg : String → MessageData) : CommandElabM Term := do
  if !isRefined then return valTerm
  if checkNow then unless ← tryCheckPropWithTactic (← Lang.runPQ `($predTerm $valTerm)) pfTac do throwErrorAt valStx (errMsg (stxSnippet valStx))
  Lang.runPQ `(Qed.Field.mk (p := $predTerm) $valTerm (by $pfTac:tactic))

@[noinline] private def emitRejectsThm (isPrivate : Bool) (t rejName : Ident) (cbns : Array Ident) (cbts : Array Term)
    (negGoal : Term) (negTac : TSyntax `tactic) (ref : Syntax) (failMsg : MessageData) : CommandElabM Unit := do
  let thmLeaf := t.getId ++ (Name.mkSimple s!"rejects_{rejName.getId}")
  if cbns.isEmpty then
    let some (ty, pf) ← proveGoalTermWithTactic negGoal negTac | throwErrorAt ref failMsg
    addSchemaThm isPrivate thmLeaf rejName ty pf
  else
    let thmId := mkIdentFrom rejName thmLeaf
    Elab.withEnableInfoTree false <| elabCmdWithVis isPrivate (← Lang.runPQ `(command| theorem $thmId $[($cbns:ident : $cbts:term)]* : $negGoal := by $negTac:tactic))

@[noinline] private def addUniqClause (blockDesc label : String) (item : Syntax) (seen : Std.HashSet Name) (arr : Array Syntax) : CommandElabM (Std.HashSet Name × Array Syntax) := do
  let nm : Ident := ⟨item.getArg 1⟩
  if seen.contains nm.getId then throwErrorAt nm s!"duplicate {label} `{nm.getId}` in `{blockDesc}`"
  return (seen.insert nm.getId, arr.push item)

@[noinline] private def parseSchemaFieldAssigns (sc : SchemaCtx) (priorExamples : Std.HashMap Name (Array (Syntax × Term)))
    (clauseKind : String) (stx : Syntax) : CommandElabM (Ident × Array (Syntax × Term)) := do
  let (tId, fs, nameId) := (sc.t.getId, sc.fs, (⟨stx.getArg 1⟩ : Ident)); let (nm, validNames) := (nameId.getId, fs.toList.map (·.getId.toString))
  let baseVals? ← if (stx.getArg 2).getNumArgs == 2 then
      let baseId : Ident := ⟨(stx.getArg 2).getArg 1⟩; let bn := baseId.getId.eraseMacroScopes
      let some bv := priorExamples[bn]? | throwErrorAt baseId s!"Schema `{tId}` {clauseKind} `{nm}`: unknown base example `{bn}` (declare `example {bn}: ...` before referencing it)"
      pure (some bv)
    else pure none
  let provided ← Lang.foldlCmd (extractInlineOrIndent (stx.getArg 4)) ({} : Std.HashMap String Syntax) fun acc entry => do
    let fid : Ident := ⟨entry.getArg 0⟩; let fName := fid.getId.toString
    unless validNames.contains fName do throwErrorAt fid s!"Schema `{tId}` {clauseKind} `{nm}`: unknown field `{fName}`{Qed.Diag.didYouMean fName validNames} (expected: {String.intercalate ", " validNames})"
    if acc.contains fName then throwErrorAt fid s!"Schema `{tId}` {clauseKind} `{nm}`: duplicate field `{fName}`"
    return acc.insert fName (entry.getArg 2)
  let vals ← Lang.mapCmd fs.zipIdx fun (f, i) => do
    if let some valStx := provided[f.getId.toString]? then return (valStx, ← liftMacroCmd (lowerSimpleQedExpr .val valStx))
    else if let some bv := baseVals? then return bv[i]!
    else throwErrorAt stx s!"Schema `{tId}` {clauseKind} `{nm}`: missing required field `{f.getId.toString}`"
  return (nameId, vals)

@[noinline] private def emitNamedSample (isPrivate : Bool) (t sampleName : Ident) (cbns : Array Ident) (cbts : Array Term) (tApp rhs : Term) (ref : Syntax) (emitSat : Bool) : CommandElabM Unit := do
  let sampleId := mkIdentFrom sampleName (t.getId ++ sampleName.getId)
  Elab.withEnableInfoTree false <| elabCmdWithVis isPrivate (← Lang.runPQ `(command| def $sampleId $[($cbns:ident : $cbts:term)]* : $tApp := $rhs))
  if emitSat then emitSatisfiableCmdsRaw isPrivate t cbns cbts tApp ref (← Lang.runPQ (mkAppTermsPure ⟨sampleId.raw⟩ (cbns.map (⟨·.raw⟩))))

@[noinline] private def mkInvTacPure (pfTac : TSyntax `tactic) (info : SchemaInvInfo) : PureQuotM (TSyntax `tactic) :=
  `(tactic| first | $pfTac:tactic | qedProveField $(info.invCId))

@[noinline] private def nextCtorParamTy (curApp : Expr) : CommandElabM Expr :=
  Elab.withEnableInfoTree false <| liftTermElabM do return (← whnf (← inferType curApp)).bindingDomain!

@[noinline] private def checkSchemaSatAndExamples (sc : SchemaCtx) (resolved : Array ResolvedField)
    (finalDefs : Array (Option Term)) (whereRawExprs : Array (Array Syntax)) (exampleStxs rejectStxs : Array Syntax) : CommandElabM Unit := do
  let (simpTac, pfTac) ← Lang.runPQ mkSchemaRefinementTacsPure; let (tId, cbns, cbts, fs) := (sc.t.getId, sc.cbns, sc.cbts, sc.fs)
  let tFull ← resolveSchemaDeclName sc.isPrivate tId; let ctorExpr := Lean.mkConst (tFull ++ `mk)
  let priorExamples ← if !exampleStxs.isEmpty then
    Lang.foldlCmd exampleStxs.zipIdx ({} : Std.HashMap Name (Array (Syntax × Term))) fun prior (exStx, idx) => do
      let (exName, rawVals) ← parseSchemaFieldAssigns sc prior "example" exStx; let exId := exName.getId
      if cbns.isEmpty then
        let mut curApp := ctorExpr
        for ((f, (valStx, valTerm)), i) in (fs.zip rawVals).zipIdx do
          let paramTy ← nextCtorParamTy curApp
          if !sc.refined[i]! then
            let fE ← liftTermElabM do let e ← elabTermEnsuringType valTerm (some paramTy); synthesizeSyntheticMVarsNoPostponing; instantiateMVars e
            curApp := mkApp curApp fE
          else
            let args := paramTy.getAppArgs; let (valTyE, predE) := (args[0]!, args[1]!)
            let vE ← liftTermElabM do let e ← elabTermEnsuringType valTerm (some valTyE); synthesizeSyntheticMVarsNoPostponing; instantiateMVars e
            let some pfE ← proveExprWithTactic (mkApp predE vE) pfTac | do
              let s := stxSnippet valStx
              throwErrorAt valStx m!"Schema `{tId}` example `{exId}` failed `where` constraint on field `{f.getId}`:\n  • value `{if s.isEmpty then "<value>" else s}` does not satisfy `{sc.whereLabels[i]!}`\n\nHint: Update `{f.getId}` in example `{exId}` so it satisfies `{sc.whereLabels[i]!}`, or weaken the `where` rule."
            curApp := mkApp curApp (mkApp4 (Lean.mkConst ``Qed.Field.mk) valTyE predE vE pfE)
        if let some info := sc.invInfo? then
          let invGoalTy ← nextCtorParamTy curApp
          let some invPf ← proveExprWithTactic invGoalTy (← Lang.runPQ (mkInvTacPure pfTac info)) |
            throwErrorAt exStx m!"Schema `{tId}` example `{exId}` failed `invariant`:\n  • values do not satisfy `{info.invLabel}`\n\nHint: Update example `{exId}` so it satisfies `{info.invLabel}`, or weaken the `invariant`."
          curApp := mkApp curApp invPf
        addSchemaDef sc.isPrivate (tId ++ exId) exName (Lean.mkConst tFull) curApp
        if idx == 0 then emitSatisfiableCmdsRaw sc.isPrivate sc.t cbns cbts sc.tApp exStx (mkIdentFrom exName (tId ++ exId))
      else
        let fieldTerms ← Lang.mapCmd (fs.zip rawVals).zipIdx fun ((_, (valStx, valTerm)), i) =>
          mkCheckedFieldVal sc.refined[i]! false sc.preds[i]! valTerm valStx pfTac fun _ => m!""
        let rhs ← Lang.runPQ do match sc.invInfo? with | none => `({ $[$fs:ident := $fieldTerms:term],* }) | some info => `({ $[$fs:ident := $fieldTerms:term],*, _inv := by $(← mkInvTacPure pfTac info):tactic })
        emitNamedSample sc.isPrivate sc.t exName cbns cbts sc.tApp rhs exStx (idx == 0)
      return prior.insert exId.eraseMacroScopes rawVals
  else do
    if cbns.isEmpty then
      Lang.foldlCmd resolved.zipIdx () fun _ (rf, i) => if rf.isRefined then
        checkFieldUnsat fs[i]! rf.valTy rf.predTerm simpTac m!"Schema `{tId}` is unsatisfiable: field `{fs[i]!.getId}` has contradictory `where` constraints (`{sc.whereLabels[i]!}`) -- no value can ever satisfy it.\n\nHint: Fix or remove the conflicting `where` conditions on `{fs[i]!.getId}`."
      else pure ()
      if let some info := sc.invInfo? then checkSchemaInvUnsat sc info simpTac
      let built? ← Lang.foldlCmd resolved.zipIdx (some ctorExpr) fun acc? (rf, i) => do
        let some curApp := acc? | return none
        let paramTy ← nextCtorParamTy curApp
        let fE? ← match finalDefs[i]! with
          | some d => some <$> (Elab.withEnableInfoTree false <| liftTermElabM do
              let e ← elabTermEnsuringType d (some paramTy); synthesizeSyntheticMVarsNoPostponing; instantiateMVars e)
          | none => synthesizeFieldWitnessExpr? pfTac rf paramTy whereRawExprs[i]!
        return fE?.map (mkApp curApp)
      if let some curApp0 := built? then
        let witId := mkIdentFrom sc.t (tId ++ `_witness)
        let finalApp? ← match sc.invInfo? with
          | none => pure (some curApp0)
          | some info => do
              let invGoalTy ← nextCtorParamTy curApp0
              pure ((← proveExprWithTactic invGoalTy (← Lang.runPQ (mkInvTacPure pfTac info))).map (mkApp curApp0))
        if let some finalApp := finalApp? then
          addSchemaDef true (tId ++ `_witness) sc.t (Lean.mkConst tFull) finalApp
          emitSatisfiableCmdsRaw sc.isPrivate sc.t cbns cbts sc.tApp sc.t witId
    pure {}
  Lang.foldlCmd rejectStxs () fun _ rejStx => do
    let (rejName, rawVals) ← parseSchemaFieldAssigns sc priorExamples "rejects" rejStx; let rejId := rejName.getId
    let (negGoal, negTac, hasChecks) ← Lang.runPQ do
      let mut checks ← Lang.foldlPQ (Array.range fs.size) (#[] : Array Term) fun acc i => if sc.refined[i]! then do return acc.push (← `($(sc.preds[i]!) $(rawVals[i]!.2))) else pure acc
      if let some info := sc.invInfo? then checks := checks.push (← mkAppTermsPure ⟨info.invId.raw⟩ (cbns.map (⟨·.raw⟩) ++ rawVals.map (·.2)))
      if checks.isEmpty then return (← `(False), ← `(tactic| trivial), false)
      return (← `(¬ ($(← mkConjBody checks (ascribeProp := false)))), ← mkRejectsNegTacPure simpTac, true)
    unless hasChecks do throwErrorAt rejStx s!"Schema `{tId}` `rejects {rejId}` requires at least one `where` or `invariant` constraint"
    emitRejectsThm sc.isPrivate sc.t rejName cbns cbts negGoal negTac rejStx
      m!"Schema `{tId}` `rejects {rejId}` failed: the provided values unexpectedly satisfy all `where` and `invariant` constraints.\n\nHint: Strengthen the `where`/`invariant` rules or fix the negative test case `{rejId}`."

@[noinline] private def parseSchemaHeader (t : Ident) (ctxStx itemsStx : Syntax) : CommandElabM ParsedDataHeader := do
  let (cbns, cbts) ← parseCtxBinders ctxStx; let (tId, desc) := (t.getId, s!"schema {t.getId}")
  let (fStxs, exampleStxs, rejectStxs, invStxs, _, _, _) ← Lang.foldlCmd itemsStx.getArgs (#[], #[], #[], #[], {}, {}, {}) fun (fs, es, rs, is, sE, sR, sI) item => match item.getKind with
    | `Qed.schemaExample => do let (sE', es') ← addUniqClause desc "example" item sE es; return (fs, es', rs, is, sE', sR, sI)
    | `Qed.schemaRejects => do let (sR', rs') ← addUniqClause desc "rejects" item sR rs; return (fs, es, rs', is, sE, sR', sI)
    | `Qed.schemaInv     => do let (sI', is') ← addUniqClause desc "invariant" item sI is; return (fs, es, rs, is', sE, sR, sI')
    | _                  => return (fs.push item, es, rs, is, sE, sR, sI)
  if fStxs.isEmpty then throwErrorAt t s!"`schema {tId}` must declare at least one field"
  let whereRawExprs := fStxs.map fun f => if (f.getArg 4).getNumArgs == 2 then ((f.getArg 4).getArg 1).getSepArgs else #[]
  let whereClauses ← Lang.mapCmd whereRawExprs fun ws => Lang.mapCmd ws fun w => liftMacroCmd (lowerSimpleQedExpr .propInv w)
  return { cbns, cbts, fStxs, exampleStxs, rejectStxs, invStxs, fs := fStxs.map (⟨·[0]⟩), whereRawExprs, whereLabels := whereRawExprs.map (fmtWhereLabel · "constraint"), whereClauses }

@[noinline] private def elabSchemaInvDef? (t : Ident) (hdr : ParsedDataHeader) (resolved : Array ResolvedField) (isPrivate : Bool := false) : CommandElabM (Option SchemaInvInfo) := do
  if hdr.invStxs.isEmpty then return none
  let rawPreds := hdr.invStxs.foldl (init := #[]) fun acc ist => acc ++ (ist.getArg 3).getSepArgs
  let lowered ← Lang.mapCmd rawPreds fun w => liftMacroCmd (lowerSimpleQedExpr .propInv w); let invId := mkIdentFrom t (t.getId ++ `Inv)
  let (env, invBase) := (← getEnv, (← getCurrNamespace) ++ t.getId ++ `Inv)
  let invCId := mkCIdent (if isPrivate then mkPrivateName env invBase else invBase)
  let (cmd, invAppInFs) ← Lang.runPQ do
    let (cbns, cbts, fs, valTys) := (hdr.cbns, hdr.cbts, hdr.fs, resolved.map (·.valTy))
    let fieldArgs ← Lang.mapPQ (fs.zip resolved) fun (f, rf) => if rf.isRefined then `(($f:ident).val) else `($f:ident)
    return (← `(command| set_option linter.unusedVariables false in @[simp] abbrev $invId $[($cbns:ident : $cbts:term)]* $[($fs:ident : $valTys:term)]* : Prop := $(← mkConjBody lowered (ascribeProp := false))),
            ← mkAppTermsPure ⟨invId.raw⟩ (cbns.map (⟨·.raw⟩) ++ fieldArgs))
  elabCmdWithVis isPrivate cmd; return some { invId, invCId, invAppInFs, invLabel := fmtWhereLabel rawPreds "invariant" }

@[noinline, command_elab schemaCmd] def elabSchemaCmd : CommandElab := fun stx => do
  let (doc?, isPrivate, t, ctxStx, itemsStx) := (extractOptDoc (stx.getArg 0), (stx.getArg 1).getNumArgs == 1, (⟨stx.getArg 3⟩ : Ident), stx.getArg 4, stx.getArg 6)
  let (tId, hdr, qctx) := (t.getId, ← parseSchemaHeader t ctxStx itemsStx, ← getPureQuotCtxCmd)
  let rawSpecs ← Lang.mapCmd hdr.fStxs fun f => liftMacroCmd (lowerSchemaFieldSpec (f.getArg 2))
  let resolved ← liftTermElabM (elabSchemaFieldsAux qctx hdr.cbns hdr.cbts hdr.fs rawSpecs hdr.whereClauses)
  let invInfo? ← elabSchemaInvDef? t hdr resolved isPrivate
  let sc : SchemaCtx := { t, cbns := hdr.cbns, cbts := hdr.cbts, tApp := qctx.runPure (mkAppTermsPure ⟨t.raw⟩ (hdr.cbns.map (⟨·.raw⟩))), fs := hdr.fs, inputs := resolved.map (·.input), valTys := resolved.map (·.valTy), preds := resolved.map (·.predTerm), refined := resolved.map (·.isRefined), whereLabels := hdr.whereLabels, invInfo?, isPrivate }
  let rawDefStxs := hdr.fStxs.map fun f => if (f.getArg 3).getNumArgs == 2 then some ((f.getArg 3).getArg 1) else none
  let (_, pfTac) := qctx.runPure mkSchemaRefinementTacsPure
  let (defTerms, finalDefs) ← Lang.foldlCmd (Array.range hdr.fs.size) (#[], #[]) fun (dts, fds) i => do
    let (f, rf) := (hdr.fs[i]!, resolved[i]!)
    match rawDefStxs[i]! with
    | none => return (dts.push none, fds.push none)
    | some dStx =>
        let defT ← liftMacroCmd (lowerSimpleQedExpr .val dStx)
        let checked ← mkCheckedFieldVal rf.isRefined hdr.cbns.isEmpty rf.predTerm defT dStx pfTac fun s => m!"Schema `{tId}` default for field `{f.getId}` failed `where` constraint:\n  • value `{if s.isEmpty then "<default>" else s}` does not satisfy `{hdr.whereLabels[i]!}`"
        return (dts.push (some defT), fds.push (some checked))
  let allDefsSatInv ← match sc.invInfo? with
    | none => pure false
    | some info =>
        let allDefs := defTerms.filterMap id
        if allDefs.size == hdr.fs.size && hdr.cbns.isEmpty then
          let invDefTac := qctx.runPure (mkInvTacPure pfTac info)
          unless ← tryCheckPropWithTactic (qctx.runPure (mkAppTermsPure ⟨info.invId.raw⟩ allDefs)) invDefTac do
            throwErrorAt t m!"Schema `{tId}` default values failed `invariant`:\n  • defaults do not satisfy `{info.invLabel}`\n\nHint: Update the default field values so they satisfy `{info.invLabel}`, or weaken the `invariant`."
          pure true
        else pure false
  let hasForm := resolved.all (·.hasCodec)
  let (structCmd, synthCmds) := qctx.runPure do
    let (binders, fieldSpecs) ← Lang.foldlPQ (Array.range hdr.fs.size) ((#[] : Array (TSyntax ``Lean.Parser.Command.structExplicitBinder)), (#[] : Array StructFieldSpec)) fun (bs, sps) i => do
      let (f, rf) := (hdr.fs[i]!, resolved[i]!); let fieldTy ← if rf.isRefined then `(Qed.Field $(rf.predTerm)) else pure rf.valTy
      let b ← match finalDefs[i]! with | none => `(Lean.Parser.Command.structExplicitBinder| ($f:ident : $fieldTy)) | some d => `(Lean.Parser.Command.structExplicitBinder| ($f:ident : $fieldTy := $d))
      return (bs.push b, sps.push (if rf.hasCodec then { ident := f, wireKey := f.getId.toString, valTy := rf.valTy, codecTerm? := if rf.isRefined then some rf.input else none } else { ident := f, wireKey := f.getId.toString, valTy := fieldTy }))
    let binders ← match sc.invInfo? with
      | none => pure binders
      | some info => pure (binders.push (← `(Lean.Parser.Command.structExplicitBinder| (_inv : $(info.invAppInFs) := by qedProveField $(info.invCId)))))
    let (cbns, cbts, ctxBinders, invCheck?) := (hdr.cbns, hdr.cbts, sc.cbns.zip sc.cbts, sc.invInfo?.map fun info => (info.invAppInFs, s!"{tId}: failed invariant ({info.invLabel})"))
    let sCmd ← `(command| $[$doc?:docComment]? structure $t $[($cbns:ident : $cbts:term)]* where $[$binders:structExplicitBinder]*)
    let mut cmds := (← if hasForm then mkSchemaFormCmdsPure sc (mkIdent (tId ++ `Draft)) else pure #[]) ++ (← mkAutoDeriveCmdsPure sc resolved (rawDefStxs.map Option.isSome) allDefsSatInv)
    if resolved.all (·.isBEq) then cmds := cmds ++ (← mkStructBeqCmdsPure sc.t.getId sc.cbns sc.cbts sc.tApp sc.fs (resolved.all (·.isLawfulBEq)))
    if resolved.all (·.isJson) then cmds := cmds ++ (← mkStructJsonCmdsPure sc.t fieldSpecs { ctxBinders, emitStringCodec := true, emitLawful := resolved.all (·.isLawful), invCheck? })
    if resolved.all (·.isProto) then cmds := cmds ++ (← mkStructProtoCmdsPure sc.t fieldSpecs { ctxBinders, emitBytesCodec := true, emitLawful := resolved.all (·.isLawfulP), invCheck? })
    return (sCmd, cmds)
  elabCmdWithVis isPrivate structCmd
  elabCmdsVisNoInfo isPrivate synthCmds
  if sc.refined.any id || !hdr.exampleStxs.isEmpty || !hdr.rejectStxs.isEmpty || sc.invInfo?.isSome then
    checkSchemaSatAndExamples sc resolved finalDefs hdr.whereRawExprs hdr.exampleStxs hdr.rejectStxs
  if hasForm then let fullSchema := (← getCurrNamespace) ++ tId; modifyEnv fun env => schemaFormRegistry.addEntry env { fullName := fullSchema ++ `Form, formViewName := fullSchema ++ `formView, ctxBinders := hdr.cbns.map (·.getId.eraseMacroScopes) }

@[noinline] private def mkPayloadEnumProtoCmdsPure (t : Ident) (variants : Array ParsedEnumVariant) (emitLawful : Bool) : PureQuotM (Array (TSyntax `command)) := do
  let (tId, toId, fromId, fsId, tagId) := (t.getId, mkIdent (t.getId ++ `toProtoFields), mkIdent (t.getId ++ `fromProtoFields), mkIdent `fs, mkIdent `_tag)
  let (toAlts, fromAlts0, tagPosCases, rtCases) ← Lang.foldlPQ variants.zipIdx (#[], #[], #[], #[]) fun (ts, fs, tps, rts) (v, vi) => do
    let (vName, pIds, viLit) := (v.ident.getId, v.params.map (·.1), Syntax.mkNumLit (toString vi))
    let (ctorId, pTerms) := (mkIdent (tId ++ vName), pIds.map (⟨·.raw⟩ : Ident → Term))
    let allReads : Array Term := #[← `(($viLit : Nat))] ++ pTerms
    let (protoBody, tagsPosPf) ← mkProtoFieldTailsAndTagsPure allReads emitLawful
    let decs ← Lang.mapIdxPQ v.params fun (_, pTy) pi => `(Qed.FromProtoField.decodeProtoField (α := $pTy) $(Syntax.mkNumLit (toString (pi + 2))) $fsId)
    let ctorApp ← mkAppTermsPure ctorId pTerms
    let ta ← `(Lean.Parser.Term.matchAltExpr| | $ctorId $pTerms* => $protoBody)
    let fa ← `(Lean.Parser.Term.matchAltExpr| | $viLit => $(← if pIds.isEmpty then `(Except.ok $ctorApp) else `(do $[let $pIds:ident ← $decs:term]* return $ctorApp)))
    if !emitLawful then return (ts.push ta, fs.push fa, tps, rts)
    let allSpecs : Array StructFieldSpec := #[{ ident := tagId, wireKey := "t", valTy := ← `(Nat) }] ++ v.params.map fun (pId, pTy) => { ident := pId, wireKey := pId.getId.toString, valTy := pTy }
    let roundtripPf ← mkProtoFieldRoundtripPure allSpecs allReads (← `(term| rfl)) none
    return (ts.push ta, fs.push fa, tps.push (← `(Lean.Parser.Tactic.inductionAlt| | $(mkIdent vName):ident $[$pIds:ident]* => exact $tagsPosPf)),
      rts.push (← `(Lean.Parser.Tactic.inductionAlt| | $(mkIdent vName):ident $[$pIds:ident]* => unfold $fromId $toId; exact $roundtripPf)))
  let fromAlts := fromAlts0.push (← `(Lean.Parser.Term.matchAltExpr| | n => Except.error ($(Syntax.mkStrLit s!"protobuf: invalid {tId} tag ") ++ toString n)))
  let cmds := #[← `(command| def $toId : $t → List (Nat × Qed.Proto.WireVal) $[$toAlts:matchAlt]*),
    ← `(command| def $fromId ($fsId:ident : List (Nat × Qed.Proto.WireVal)) : Except String $t := (Qed.FromProtoField.decodeProtoField (α := Nat) 1 $fsId).bind fun $tagId:ident => match $tagId:ident with $[$fromAlts:matchAlt]*)] ++
    (← mkProtoWrapCmdsPure t toId fromId #[] #[] ⟨t.raw⟩ ⟨toId.raw⟩ ⟨fromId.raw⟩ true)
  if !emitLawful then return cmds
  let (tagsId, rtId) := (mkIdent (tId ++ `_proto_tags_pos), mkIdent (tId ++ `_fromProto_toProto))
  return cmds ++ #[← `(command| private theorem $tagsId (x : $t) : ∀ kw ∈ $toId x, 0 < kw.1 := by cases x with $[$tagPosCases:inductionAlt]*),
    ← `(command| private theorem $rtId (x : $t) : $fromId ($toId x) = Except.ok x := by cases x with $[$rtCases:inductionAlt]*),
    ← `(command| instance $(mkIdent (tId ++ `instLawfulProto)):ident : Qed.LawfulProto $t := .ofFields $toId $fromId $tagsId $rtId)]

@[noinline, command_elab enumCmd] def elabEnumCmd : CommandElab := fun stx => do
  let (doc?, isPrivate, t, rawVariants) := (extractOptDoc (stx.getArg 0), (stx.getArg 1).getNumArgs == 1, (⟨stx.getArg 3⟩ : Ident), (stx.getArg 5).getArgs)
  let (tId, qctx) := (t.getId, ← getPureQuotCtxCmd)
  if rawVariants.isEmpty then throwErrorAt t s!"`enum {tId}` must declare at least one variant"
  let (variants, _, _) ← Lang.foldlCmd rawVariants (#[], ({} : Std.HashSet Name), ({} : Std.HashSet String)) fun (vs, seenV, seenW) vStx => do
    let vId : Ident := ⟨vStx.getArg 0⟩; let vNm := vId.getId.eraseMacroScopes
    if seenV.contains vNm then throwErrorAt vId s!"duplicate variant `{vNm}` in `enum {tId}`"
    let rawPs := if (vStx.getArg 1).getNumArgs == 3 then ((vStx.getArg 1).getArg 1).getSepArgs else #[]
    let (params, _) ← Lang.foldlCmd rawPs (#[], ({} : Std.HashSet Name)) fun (ps, seenP) pStx => do
      let pId : Ident := ⟨pStx.getArg 0⟩; let pNm := pId.getId.eraseMacroScopes
      if seenP.contains pNm then throwErrorAt pId s!"duplicate field `{pNm}` in variant `{vNm}` of `enum {tId}`"
      return (ps.push (pId, (← liftPureErr (lowerQedTypeInfoPure qctx (pStx.getArg 2) false)).term), seenP.insert pNm)
    let optWire := vStx.getArg 2; let wireName := if optWire.getNumArgs == 2 then (⟨optWire.getArg 1⟩ : TSyntax `str).getString else vNm.toString
    if seenW.contains wireName then throwErrorAt (if optWire.getNumArgs == 2 then optWire.getArg 1 else vId.raw) s!"duplicate wire name `{wireName}` in `enum {tId}`"
    return (vs.push { ident := vId, params, wireName }, seenV.insert vNm, seenW.insert wireName)
  let isUnit := variants.all (·.params.isEmpty)
  elabCmdWithVis isPrivate (qctx.runPure do
    let ctors ← Lang.mapPQ variants fun v => let (pIds, pTys) := (v.params.map fun (p, _) => mkIdentFrom p p.getId, v.params.map (·.2)); `(Lean.Parser.Command.ctor| | $(v.ident):ident $[($pIds:ident : $pTys:term)]*)
    `(command| $[$doc?:docComment]? inductive $t where $[$ctors:ctor]*))
  let (allJson, allLawfulJ, allProto, allLawfulP, allDecEq, allRepr, firstInhab) ← liftTermElabM <|
    variants.zipIdx.foldlM (init := (true, true, true, true, true, true, true)) fun acc (v, vi) =>
      v.params.foldlM (init := acc) fun (aJ, aLJ, aP, aLP, aDE, aR, fI) (_, pTy) => do
        let ty ← elabType pTy; let (isJ, isLJ, isP, isLP, _, _, hI, hR) ← probeTypeTraits ty
        let aDE' ← if aDE then probeInst ``DecidableEq ty else pure false
        return (aJ && isJ, aLJ && isLJ, aP && isP, aLP && isLP, aDE', aR && hR, if vi == 0 then fI && hI else fI)
  elabCmdsVisNoInfo isPrivate (qctx.runPure do
    let mut cmds : Array (TSyntax `command) ← if allRepr then pure #[← `(command| deriving instance Repr for $t)] else pure #[]
    if allDecEq then cmds := cmds ++ #[← `(command| deriving instance DecidableEq for $t),
      ← `(command| instance $(mkIdent (tId ++ `instBEq)):ident : BEq $t := ⟨fun a b => decide (a = b)⟩),
      ← `(command| instance $(mkIdent (tId ++ `instLawfulBEq)):ident : LawfulBEq $t where eq_of_beq h := of_decide_eq_true h; rfl := decide_eq_true rfl)]
    if firstInhab then
      let v0 := variants[0]!
      let defVal ← mkAppTermsPure (mkIdent (tId ++ v0.ident.getId)) (← Lang.mapPQ v0.params fun (_, pTy) => `((default : $pTy)))
      cmds := cmds.push (← `(command| instance (priority := low) $(mkIdent (tId ++ `instInhabited)):ident : Inhabited $t := ⟨$defVal⟩))
    if isUnit then return cmds ++ (← mkUnitEnumCodecCmdsPure t (variants.map fun v => (v.ident.getId, v.wireName)))
    if allJson then
      let allPNames := variants.flatMap fun v => v.params.map (·.1.getId.toString)
      cmds := cmds ++ (← mkTaggedUnionJsonCmdsPure t (variants.map fun v => { ctorName := v.ident.getId, wireTag := v.wireName, fields := v.params.map fun (pId, pTy) => (pId, pId.getId.toString, pTy) })
        { tagKey := if allPNames.contains "t" then "_qed_tag" else "t", emitStringCodec := true, emitNonNull := true, emitLawful := allLawfulJ })
    if allProto then cmds := cmds ++ (← mkPayloadEnumProtoCmdsPure t variants allLawfulP)
    return cmds)
  if isUnit then let baseNm := (← getCurrNamespace) ++ tId; modifyEnv fun env => unitEnumRegistry.addEntry env { fullName := if isPrivate then mkPrivateName env baseNm else baseNm, variants := variants.map (·.wireName) }

@[noinline, command_elab constCmd] def elabConstCmd : CommandElab := fun stx => do
  let (doc?, isPrivate, cId, tyOpt) := (extractOptDoc (stx.getArg 0), (stx.getArg 1).getNumArgs == 1, (⟨stx.getArg 3⟩ : Ident), stx.getArg 4)
  let (rhsT, qctx) := (← liftMacroCmd (lowerSimpleQedExpr .val (stx.getArg 6)), ← getPureQuotCtxCmd)
  let tyT? ← if tyOpt.getNumArgs == 2 then pure (some (← liftPureErr (lowerQedTypeInfoPure qctx (tyOpt.getArg 1) false)).term) else pure none
  elabCmdWithVis isPrivate (qctx.runPure do match tyT? with | some tyT => `(command| $[$doc?:docComment]? def $cId : $tyT := $rhsT) | none => `(command| $[$doc?:docComment]? def $cId := $rhsT))

@[noinline, command_elab fieldCmd] def elabFieldCmd : CommandElab := fun stx => do
  let (doc?, isPrivate, t) := (extractOptDoc (stx.getArg 0), (stx.getArg 1).getNumArgs == 1, (⟨stx.getArg 3⟩ : Ident))
  let (tId, (cbns, cbts), qctx) := (t.getId, ← parseCtxBinders (stx.getArg 4), ← getPureQuotCtxCmd)
  let rawTy := (← liftPureErr (lowerQedTypeInfoPure qctx (stx.getArg 6) false)).term
  let (vId, rawWheres) := ((⟨stx.getArg 8⟩ : Ident), (stx.getArg 10).getSepArgs); let whereLabel := fmtWhereLabel rawWheres "constraint"
  let wherePreds ← Lang.mapCmd rawWheres fun w => liftMacroCmd (lowerSimpleQedExpr .propInv w)
  let (predBody, predTerm) := qctx.runPure do let b ← mkConjBody wherePreds; return (b, ← `(fun $vId:ident : $rawTy => $b))
  let (tyName, hasInhab) ← liftTermElabM <| withCtxDecls cbns cbts do
    let α ← elabType rawTy; discard <| checkRefinementDecidable "field" t α predTerm; return (((← whnf α).constName?.getD .anonymous), ← probeInst ``Inhabited α)
  let (env, validBase) := (← getEnv, (← getCurrNamespace) ++ tId ++ `Valid); let validFull := if isPrivate then mkPrivateName env validBase else validBase
  let (tApp, headCmds, helperCmds) := qctx.runPure do
    let (validId, validCId, parseErrLit) := (mkIdentFrom t (tId ++ `Valid), mkCIdent validFull, Syntax.mkStrLit s!"invalid {tId}: failed constraint `{whereLabel}`")
    let (tApp, validApp) := (← mkAppTermsPure ⟨t.raw⟩ (cbns.map (⟨·.raw⟩)), ← mkAppTermsPure ⟨validId.raw⟩ (cbns.map (⟨·.raw⟩)))
    return (tApp,
      #[← `(command| abbrev $validId $[($cbns:ident : $cbts:term)]* ($vId:ident : $rawTy) : Prop := $predBody),
        ← `(command| $[$doc?:docComment]? abbrev $t $[($cbns:ident : $cbts:term)]* : Type := Qed.Field ($validApp))],
      #[← `(command| @[inline] abbrev $(mkIdentFrom t (tId ++ `make)) $[($cbns:ident : $cbts:term)]* ($vId:ident : $rawTy) (ok : $validApp $vId := by qedProveField $validCId) : $tApp := Qed.Field.mk $vId ok),
        ← `(command| @[inline] def $(mkIdentFrom t (tId ++ `parse?)) $[($cbns:ident : $cbts:term)]* ($vId:ident : $rawTy) : Option ($tApp) := Qed.Field.parse? ($validApp) $vId),
        ← `(command| @[inline] def $(mkIdentFrom t (tId ++ `parse)) $[($cbns:ident : $cbts:term)]* ($vId:ident : $rawTy) : Except String ($tApp) := Qed.Field.parse ($validApp) $parseErrLit $vId)])
  elabCmdsVis isPrivate headCmds
  elabCmdsVisNoInfo isPrivate helperCmds
  let (exampleStxs, rejectStxs, _, _) ← Lang.foldlCmd (stx.getArg 11).getArgs (#[], #[], {}, {}) fun (es, rs, sE, sR) item =>
    if item.getKind == `Qed.fieldExample then do let (sE', es') ← addUniqClause s!"field {tId}" "example" item sE es; return (es', rs, sE', sR)
    else do let (sR', rs') ← addUniqClause s!"field {tId}" "rejects" item sR rs; return (es, rs', sE, sR')
  let (simpTac, pfTac) := qctx.runPure mkSchemaRefinementTacsPure
  let tFull ← resolveSchemaDeclName isPrivate tId
  if !exampleStxs.isEmpty then
    Lang.foldlCmd exampleStxs.zipIdx () fun _ (exStx, idx) => do
      let (exName, valStx) : Ident × Syntax := (⟨exStx.getArg 1⟩, exStx.getArg 3)
      let valTerm ← liftMacroCmd (lowerSimpleQedExpr .val valStx)
      if cbns.isEmpty then
        let (valTyE, predE, vE) ← liftTermElabM do
          let valTyE ← elabType rawTy
          let vE ← elabTermEnsuringType valTerm (some valTyE); synthesizeSyntheticMVarsNoPostponing
          return (← instantiateMVars valTyE, Lean.mkConst validFull, ← instantiateMVars vE)
        let some pfE ← proveExprWithTactic (mkApp predE vE) pfTac | do
          let s := stxSnippet valStx
          throwErrorAt valStx m!"Field `{tId}` example `{exName.getId}` failed `where` constraint:\n  • value `{if s.isEmpty then "<value>" else s}` does not satisfy `{whereLabel}`\n\nHint: Update example `{exName.getId}` so it satisfies `{whereLabel}`, or weaken the `where` rule."
        addSchemaDef isPrivate (tId ++ exName.getId) exName (Lean.mkConst tFull) (mkApp4 (Lean.mkConst ``Qed.Field.mk) valTyE predE vE pfE)
        if idx == 0 then emitSatisfiableCmdsRaw isPrivate t cbns cbts tApp exStx (mkIdentFrom exName (tId ++ exName.getId))
      else
        let checked ← mkCheckedFieldVal true false predTerm valTerm valStx pfTac fun _ => m!""
        emitNamedSample isPrivate t exName cbns cbts tApp checked exStx (idx == 0)
  else if cbns.isEmpty then
    checkFieldUnsat t rawTy predTerm simpTac m!"Field `{tId}` is unsatisfiable: contradictory `where` constraints (`{whereLabel}`) -- no value can ever satisfy it.\n\nHint: Fix or remove the conflicting `where` conditions on `{tId}`."
    let fieldTyE ← Elab.withEnableInfoTree false <| liftTermElabM do return mkApp2 (Lean.mkConst ``Qed.Field) (← instantiateMVars (← elabType rawTy)) (Lean.mkConst validFull)
    if let some witE ← synthesizeFieldWitnessExpr? pfTac (.mk rawTy rawTy predTerm true false false false false false false false tyName hasInhab false) fieldTyE rawWheres then
      let witId := mkIdentFrom t (tId ++ `_witness)
      addSchemaDef true (tId ++ `_witness) t (Lean.mkConst tFull) witE
      emitSatisfiableCmdsRaw isPrivate t cbns cbts tApp t witId
  Lang.foldlCmd rejectStxs () fun _ rejStx => do
    let (rejName, valStx) : Ident × Syntax := (⟨rejStx.getArg 1⟩, rejStx.getArg 3)
    let valTerm ← liftMacroCmd (lowerSimpleQedExpr .val valStx)
    let (negGoal, negTac) := qctx.runPure do return (← `(¬ ($predTerm $valTerm)), ← mkRejectsNegTacPure simpTac)
    emitRejectsThm isPrivate t rejName cbns cbts negGoal negTac rejStx
      m!"Field `{tId}` `rejects {rejName.getId}` failed: value `{stxSnippet valStx}` unexpectedly satisfies `{whereLabel}`.\n\nHint: Strengthen the `where` rule or fix the negative test case `{rejName.getId}`."

end SchemaElab
end Qed
