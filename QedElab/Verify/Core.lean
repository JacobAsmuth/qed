module
public import QedElab.Lang
public import QedElab.Diag
public import Qed.Verify.Lemmas
public import Lean.Meta.Tactic.Simp.Main
public import Lean.Meta.Tactic.Simp.SimpAll
public import Lean.Meta.Tactic.Simp.Simproc
public import Lean.Meta.Tactic.Simp.BuiltinSimprocs.Core
public import Lean.Meta.StringLitProof
public import Lean.Meta.Tactic.Refl
public import Lean.Elab.Tactic.Simproc
public import Lean.Meta.Tactic.Cbv.Main
public import Lean.Meta.Tactic.Cbv.CbvSimproc
public import Lean.Elab.Tactic.CbvSimproc
public import Lean.Meta.Sym.LitValues
public import Lean.Meta.Tactic.Split
public import Lean.Meta.Tactic.Cases
public import Lean.Meta.Tactic.Contradiction
public import Lean.Meta.Tactic.Constructor
public import Lean.Meta.Tactic.Injection
public import Lean.Meta.Tactic.Grind.Main
public import Lean.Elab.Tactic.Omega
public import Lean.Elab.Tactic.Grind.Basic
public import Lean.Elab.Tactic.Decide
public import Lean.Elab.Tactic.RCases
public import Lean.Linter.Basic
public import Lean.Linter.Util

public section

namespace Qed.Verify.Core

open Lean Meta Elab Tactic

def boolSimpNames : Array Name := #[``Bool.and_eq_true, ``Bool.or_eq_true, ``Bool.not_eq_true', ``beq_iff_eq, ``bne_iff_ne, ``decide_eq_true_eq]
def boolConstSimpNames : Array Name := #[``Bool.true_and, ``Bool.and_true, ``Bool.false_and, ``Bool.and_false,
  ``Bool.true_or, ``Bool.or_true, ``Bool.false_or, ``Bool.or_false, ``Bool.not_false, ``Bool.not_true, ``ite_true, ``ite_false, ``dite_true, ``dite_false]
def dictSimpNames : Array Name := #[`Qed.Dict.emptyCollection_eq_empty, `Qed.Dict.getElem_eq_get,
  `Qed.Lang.QedMem.mem_dict, `Qed.Lang.QedMemProp.memProp_dict, `Qed.Dict.get_empty, `Qed.Dict.contains_empty,
  `Qed.Dict.size_empty, `Qed.Dict.isEmpty_empty, `Qed.Dict.get_set, `Qed.Dict.get_set_self, `Qed.Dict.contains_set,
  `Qed.Dict.contains_set_self, `Qed.Dict.get_remove, `Qed.Dict.get_remove_self, `Qed.Dict.contains_remove,
  `Qed.Dict.contains_remove_self, `Qed.Dict.size_set, `Qed.Dict.isEmpty_iff_size]
def optCodecSimpNames : Array Name := #[`Qed.Codec.valid, `Qed.Codec.refine, `Qed.Codec.hidden, `Qed.Codec.text,
  `Qed.Codec.textarea, `Qed.Codec.nat, `Qed.Codec.int, `Qed.Codec.checkbox, `Qed.Codec.date]
def valUnwrapBaseNames : Array Name := #[`Qed.QedVal.val_field, `Qed.QedVal.val_ensured, ``Qed.Lang.QedVal.val_id]
def appPassThroughWrappers : Array Name := #[`Qed.Internal.App.withQueries, `Qed.Internal.App.withSubscriptions,
  `Qed.Internal.App.withStylesheets, `Qed.App.withHead, `Qed.App.withSsrStatus]
def appWrapperBases : Array Name := #[`Qed.Internal.mkApp, `Qed.Internal.mkRoutedApp, `Qed.Internal.App.withDehydrate] ++ appPassThroughWrappers
def appProjSimpNames (env : Environment) (suffixes : Array String) : Array Name :=
  appWrapperBases.foldl (init := #[]) fun out base =>
    suffixes.foldl (init := out) fun acc suf => let nm := base.appendAfter s!"_{suf}"; if env.contains nm then acc.push nm else acc
def dbBaseSimpNames : Array Name := boolSimpNames ++ valUnwrapBaseNames ++ optCodecSimpNames ++ #[``Option.isSome_iff_ne_none, ``Option.getD_some,
  `Qed.Server.Db.some_getD_eq_self_iff, ``List.any_eq_true, ``Array.contains_iff_mem,
  ``Qed.Lang.QedMem.mem_array, ``Qed.Lang.QedMem.mem_list, ``Qed.Lang.QedMemProp.memProp_array, ``Qed.Lang.QedMemProp.memProp_list,
  ``Qed.Lang.QedSeqLit.ofList_array, ``Qed.Lang.QedSeqLit.ofList_list, ``Array.mem_toArray, ``List.mem_cons, ``List.not_mem_nil,
  `Qed.Str.toLower_length, `Qed.Str.toUpper_length, `Qed.Str.truncate_length, `Qed.Str.take_length, `Qed.Str.drop_length,
  `Qed.Server.RequestCtx.principal_withAuth, `Qed.Server.RequestCtx.principal_forPrincipal, `Qed.Server.RequestCtx.principal_forUser,
  `Qed.Server.RequestCtx.userId_forUser, `Qed.Server.RequestCtx.userId_forPrincipal_system, `Qed.Server.RequestCtx.userId_forPrincipal_anonymous,
  `Qed.Server.RequestCtx.isAuthenticated,
  ``true_and, ``and_true, ``false_or, ``or_false, ``true_or, ``or_true, ``id_eq, ``ne_eq]

def codecAndFieldSimpNames : Array Name :=
  boolSimpNames ++ boolConstSimpNames ++ valUnwrapBaseNames ++ #[
    `Qed.Codec.run_refine_text, `Qed.Codec.run_refine_textarea,
    `Qed.Field.ext_iff, `Qed.Field.parse_val, `Qed.Field.parse?_val,
    `Qed.Field.toUTF8, `Qed.Field.length, `Qed.Field.utf8ByteSize, `Qed.Field.size,
    `Qed.Base64.encode_length, `Qed.Base64.encodeUrl_length,
    `Qed.Base64.encodedLength, `Qed.Base64.encodedUrlLength, `Qed.Base64.decode_encode,
    `Qed.Proto.decode_encode, `Qed.Proto.decodeHex_encodeHex, `Qed.Proto.encode_field, `Qed.Proto.encode_ensured,
    `Qed.toUTF8_size, `Qed.fromUTF8?_toUTF8,
    `Qed.Str.toLower_length, `Qed.Str.toUpper_length, `Qed.Str.truncate_length, `Qed.Str.take_length, `Qed.Str.drop_length,
    ``Qed.Lang.qedUnwrapOpt_some, ``Qed.Lang.qedUnwrapOpt_none,
    ``Qed.Lang.qedUnwrapOpt_ok, ``Qed.Lang.qedUnwrapOpt_error,
    ``Qed.Lang.qedUnwrapExc_ok, ``Qed.Lang.qedUnwrapExc_error,
    ``Qed.Lang.qedUnwrapExc_some, ``Qed.Lang.qedUnwrapExc_none,
    ``Qed.Lang.qedCatch_except, ``Qed.Lang.qedCatch_option,
    ``Bind.bind, ``Except.bind, ``Option.bind, ``Pure.pure, ``Except.pure,
    ``dite_eq_left, ``Option.some.injEq, ``Except.ok.injEq, ``Except.error.injEq, ``reduceCtorEq,
    ``id_eq, ``ne_eq, ``and_self, ``true_and, ``and_true, ``false_or, ``or_false, ``true_or, ``or_true]

@[noinline] def foldlMeta {α β : Type} (xs : Array α) (init : β) (f : β → α → MetaM β) : MetaM β :=
  let rec go : Nat → β → MetaM β | 0, acc => pure acc | r + 1, acc => do let i := xs.size - (r + 1); if h : i < xs.size then go r (← f acc xs[i]) else pure acc
  go xs.size init
@[noinline] def mapMeta {α β : Type} (xs : Array α) (f : α → MetaM β) : MetaM (Array β) :=
  foldlMeta xs (Array.mkEmpty xs.size) fun acc x => return acc.push (← f x)

def mkBoolEq (lhs rhs : Expr) : Expr := mkApp3 (mkConst ``Eq [Level.one]) (mkConst ``Bool) lhs rhs
def mkBoolEqTrue (lhs : Expr) : Expr := mkBoolEq lhs (mkConst ``Bool.true)
def rflBoolTrue : Expr := mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true)
def rflBoolFalse : Expr := mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.false)

@[noinline] def closeAllGoals (f : MVarId → MetaM Bool) : List MVarId → MetaM Bool
  | [] => pure true | g :: r => do if ← f g then closeAllGoals f r else pure false
@[noinline] def filterUnsolvedM (f : MVarId → MetaM Bool) : List MVarId → MetaM (List MVarId)
  | [] => pure [] | g :: r => do if ← f g then filterUnsolvedM f r else return g :: (← filterUnsolvedM f r)

private def addSimpNamesWithEqns (st : SimpTheorems) (names : Array Name) (dsimpOnly : Bool := false) (withEqns : Bool := false) : MetaM SimpTheorems := do
  let env ← getEnv
  foldlMeta names st fun st n => do
    let some ci := env.find? n | return st
    let isThm ← match ci with
      | .thmInfo _ => pure true
      | .axiomInfo _ => isProp ci.type
      | _ => pure false
    if isThm then if dsimpOnly then pure st else st.addConst n
    else
      let st ← st.addDeclToUnfold n
      if withEqns && !dsimpOnly then
        if !(← Simp.ignoreEquations n) then
          if let some eqns ← getEqnsFor? n then return ← foldlMeta eqns st fun s eq => s.addConst eq
      return st

/-- Collect every local-module constant referenced by `st`, paired with its type, so cached
    `SimpTheorems` are never reused across async branches with different local decls. -/
private def collectLocalSimpDeps (env : Environment) (st : SimpTheorems) : Array (Name × Expr) :=
  let map₂ := env.constants.map₂
  let addName (acc : Std.HashMap Name Expr) (c : Name) : Std.HashMap Name Expr :=
    if acc.contains c then acc else match map₂.find? c with | some ci => acc.insert c ci.type | none => acc
  let collectTree (acc : Std.HashMap Name Expr) (tree : SimpTheoremTree) : Std.HashMap Name Expr :=
    tree.foldValues (init := acc) fun acc thm => thm.proof.getUsedConstants.foldl addName acc
  let seen := st.toUnfold.fold (init := collectTree (collectTree {} st.pre) st.post) addName
  seen.fold (init := #[]) fun acc k ty => acc.push (k, ty)

initialize simpThmsCache : IO.Ref (Std.HashMap (String × Name × Bool × Bool × Bool) (SimpTheorems × Array (Name × Expr))) ← IO.mkRef {}
initialize simprocsCache : IO.Ref (Std.HashMap (Array Name × Bool) Simp.SimprocsArray) ← IO.mkRef {}

def getCachedSimprocs (names : Array Name) (post : Bool := true) : MetaM Simp.SimprocsArray := do
  if names.isEmpty then return #[]
  let key := (names, post)
  if let some sp := (← simprocsCache.get).get? key then return sp
  let env ← getEnv
  let (sp, any) ← foldlMeta names (({} : Simp.Simprocs), false) fun (sp, any) n => do
    if env.contains n then return (← sp.add n post, true)
    else if ← Simp.isBuiltinSimproc n then return (← sp.add n post, true)
    else pure (sp, any)
  let arr := if any then #[sp] else #[]
  if any then simprocsCache.modify (·.insert key arr)
  return arr

def getCachedSimpThms (key : String) (names : Array Name) (dsimpOnly : Bool := false) (withEqns : Bool := true) : MetaM SimpTheorems := do
  let env ← getEnv
  let cacheKey := (key, env.header.mainModule, dsimpOnly, withEqns, env.contains `Qed.Codec.valid)
  if let some (st, needed) := (← simpThmsCache.get).get? cacheKey then
    if needed.all fun (k, ty) => match env.find? k with | some ci => ci.type == ty | none => false then return st
  let st ← addSimpNamesWithEqns {} names dsimpOnly withEqns
  let deps := collectLocalSimpDeps (← getEnv) st
  simpThmsCache.modify (·.insert cacheKey (st, deps)); return st

/-- Register declarations for delta-unfolding (`SimpEntry.toUnfold`) in Lean's default `simp` set
    without invoking `getEqnsFor?` equation generation (which can time out on large `match`/`if` defs). -/
@[noinline] def addSimpToUnfold (fullNames : Array Name) (isPrivate : Bool := false) : Command.CommandElabM Unit := do
  if fullNames.isEmpty then return
  if let some ext ← Command.liftCoreM (Meta.getSimpExtension? `simp) then
    Qed.Lang.withQedExporting isPrivate do
      for nm in fullNames do
        if (← getEnv).contains nm then
          ext.add (.toUnfold nm) .global

/-- Resolve a component `update`/`app` ident and include its generated helpers (`stepOwn`, `_reconcileHoisted`, `_act_*`) when present. -/
def resolveCompUpdateUnfolds (idStx : Syntax) : CoreM (Array Name) := do
  let some cn ← try some <$> resolveGlobalConstNoOverload idStx catch _ => pure none | return #[]
  let env ← getEnv; let pfx := cn.getPrefix; let base := #[cn]
  if pfx.isAnonymous then return base
  let auxSubs := #[Qed.compStepOwnSub, Qed.compReconcileSub]
  let extras := (if cn.getString! == "app" then #[`update] ++ auxSubs else auxSubs).map (pfx ++ ·)
  let actExtras : Array Name := match env.find? (pfx ++ `Msg) with
    | some (.inductInfo iv) => iv.ctors.foldl (init := #[]) fun acc c => match c with
        | .str _ s => let aux := pfx ++ Qed.compActionSub (Name.mkSimple s); if env.contains aux then acc.push aux else acc
        | _ => acc
    | _ => #[]
  return (extras ++ actExtras).foldl (init := base) fun acc aux => if env.contains aux && !acc.contains aux then acc.push aux else acc

@[noinline, nospecialize] def withFreshHeartbeatsT {α : Type} (k : TacticM α) : TacticM α := Core.withCurrHeartbeats k
@[noinline] def isPropSafe (ty : Expr) : MetaM Bool := try isProp ty catch _ => pure false

@[noinline] private def getUserLCtxDecls (includeLet : Bool) : MetaM (Array LocalDecl) := do
  return (← getLCtx).foldl (init := #[]) fun acc d => if !d.isImplementationDetail && (includeLet || !d.isLet) then acc.push d else acc

@[noinline, nospecialize] def collectLCtxDecls {α : Type} (f : LocalDecl → MetaM (Option α)) (includeLet : Bool := true) : MetaM (Array α) := do
  foldlMeta (← getUserLCtxDecls includeLet) #[] fun acc d => do match ← f d with | some x => pure (acc.push x) | none => pure acc

@[noinline, nospecialize] def findLCtxDecl? {α : Type} (f : LocalDecl → MetaM (Option α)) (includeLet : Bool := true) : MetaM (Option α) := do
  let rec go : List LocalDecl → MetaM (Option α) | [] => pure none | d :: ds => do match ← f d with | some x => pure (some x) | none => go ds
  go (← getUserLCtxDecls includeLet).toList

/-- Synthesize `rfl` projection simp lemmas `(_reconcileHoisted ... sOld res)[.1].<f> = res[.1].<f>`
    for non-`_sub_*` state fields when `goalConsts` references no `_sub_*` projection. -/
@[noinline] def mkReconcileProjLemmas (reconName : Name) (goalConsts : Std.HashSet Name) : MetaM (Option (Array (Name × Expr))) := do
  let env ← getEnv
  let some ci := env.find? reconName | return none
  forallTelescope ci.type fun args retTy => do
    if args.size < 2 then return none
    let isPair := retTy.isAppOfArity ``Prod 2
    let stateTy := if isPair then retTy.appFn!.appArg! else retTy
    let some stateName := stateTy.getAppFn.constName? | return none
    if goalConsts.any fun c => c.getPrefix == stateName && c.getString!.startsWith "_sub_" then return none
    let fields := Lean.getStructureFields env stateName
    if fields.isEmpty then return none
    let reconApp := mkAppN (mkConst reconName) args; let resArg := args.back!
    let lhsBase ← if isPair then mkAppM ``Prod.fst #[reconApp] else pure reconApp
    let rhsBase ← if isPair then mkAppM ``Prod.fst #[resArg] else pure resArg
    let out ← foldlMeta fields #[] fun out f => do
      if f.toString.startsWith "_sub_" then return out
      let projName := stateName ++ f
      if !env.contains projName then return out
      let some lhs ← try some <$> mkAppM projName #[lhsBase] catch _ => pure none | return out
      let some rhs ← try some <$> mkAppM projName #[rhsBase] catch _ => pure none | return out
      if ← isDefEq lhs rhs then
        let eqTy ← mkEq lhs rhs
        return out.push (reconName ++ f, ← mkLambdaFVars args (mkApp2 (mkConst ``id [Level.zero]) eqTy (← mkEqRefl rhs)))
      return out
    return if out.isEmpty then none else some out

@[noinline] def addReconcileProjLemmas (st : SimpTheorems) (reconName : Name) (goalConsts : Std.HashSet Name) : MetaM (Option SimpTheorems) := do
  let some lems ← mkReconcileProjLemmas reconName goalConsts | return none
  some <$> foldlMeta lems st fun st' (nm, pf) => st'.add (.other nm) #[] pf

def elabQedWithFreshHeartbeats : Tactic := fun stx => match stx with
  | `(tactic| qedWithFreshHeartbeats $tac:tacticSeq) => withFreshHeartbeatsT (evalTactic tac)
  | _ => throwUnsupportedSyntax

private def mkSimpCtx (cfg : Simp.Config) (thms : Array SimpTheorems) : MetaM Simp.Context := do
  Simp.mkContext { cfg with failIfUnchanged := false } thms (← getSimpCongrTheorems)
def mkCachedSimpCtx (key : String) (names : Array Name) (cfg : Simp.Config := { zetaDelta := false })
    (simprocNames : Array Name := #[]) (dsimpOnly : Bool := false) (withEqns : Bool := true) : MetaM (Simp.Context × Simp.SimprocsArray) := do
  return (← mkSimpCtx cfg #[← getCachedSimpThms key names dsimpOnly withEqns], ← getCachedSimprocs simprocNames)
def mkDynamicSimpCtx (extraNames : Array Name) (baseKey? : Option (String × Array Name) := none)
    (cfg : Simp.Config := { zetaDelta := false }) (dsimpOnly : Bool := false) (withEqns : Bool := true) : MetaM Simp.Context := do
  let baseSt ← match baseKey? with | some (k, ns) => getCachedSimpThms k ns dsimpOnly withEqns | none => pure {}
  mkSimpCtx cfg #[← addSimpNamesWithEqns baseSt extraNames dsimpOnly withEqns]
def mkEmptyDsimpCtx (cfg : Simp.Config := {}) : MetaM Simp.Context := mkSimpCtx cfg #[]
def mkSimpCtxWithBase (extraNames : Array Name := #[]) (cfg : Simp.Config := {}) (cacheKey? : Option String := none)
    (withEqns : Bool := false) : MetaM Simp.Context := do
  let base ← getSimpTheorems
  let thms ← if extraNames.isEmpty then pure #[base] else match cacheKey? with
    | some k => pure #[base, ← getCachedSimpThms k extraNames false withEqns]
    | none   => pure #[← addSimpNamesWithEqns base extraNames false withEqns]
  mkSimpCtx cfg thms

class TryRestore (m : Type → Type) where
  run {α : Type} : α → (α → Bool) → m α → m α

@[noinline] def tryRestoreMeta {α : Type} (fail : α) (ok : α → Bool) (k : MetaM α) : MetaM α := do
  let st ← saveState
  try
    let r ← k
    unless ok r do restoreState st
    return r
  catch _ => restoreState st; return fail

@[noinline] def tryRestoreTactic {α : Type} (fail : α) (ok : α → Bool) (k : TacticM α) : TacticM α := do
  let st ← saveState
  try
    let r ← k
    unless ok r do restoreState st
    return r
  catch _ => restoreState st; return fail

instance : TryRestore MetaM := ⟨tryRestoreMeta⟩
instance : TryRestore TacticM := ⟨tryRestoreTactic⟩

@[inline] def tryRestoreM {m : Type → Type} [TryRestore m] {α : Type} (fail : α) (ok : α → Bool) (k : m α) : m α :=
  TryRestore.run fail ok k

def tryGoalM (g : MVarId) (k : MVarId → MetaM MVarId) : MetaM MVarId := tryRestoreM g (fun _ => true) (k g)
def tryGoalOptM (g : MVarId) (k : MVarId → MetaM (Option MVarId)) : MetaM (Option MVarId) := tryRestoreM (some g) (fun _ => true) (k g)

def simpGoalOnly (g : MVarId) (ctx : Simp.Context) (simprocs : Simp.SimprocsArray := #[])
    (fvarIds : Array FVarId := #[]) (simplifyTarget : Bool := true) (dsimpOnly : Bool := false) : MetaM (Option MVarId) :=
  tryGoalOptM g fun g => do
    if dsimpOnly then return (← dsimpGoal g ctx simprocs simplifyTarget fvarIds).1
    return (← simpGoal g ctx simprocs none simplifyTarget fvarIds).1.map Prod.snd

def simpGoalAllHyps (g : MVarId) (ctx : Simp.Context) (simprocs : Simp.SimprocsArray := #[]) (dsimpOnly : Bool := false) : MetaM (Option MVarId) := do
  simpGoalOnly g ctx simprocs (← g.withContext <| collectLCtxDecls fun d => pure (some d.fvarId)) true dsimpOnly

def trySimpAll (g : MVarId) (ctx : Simp.Context) (sp : Simp.SimprocsArray := #[]) : MetaM (Option MVarId) := tryGoalOptM g fun g => return (← simpAll g ctx sp).1
def trySplitTarget (g : MVarId) : MetaM (Option (List MVarId)) := tryRestoreM none Option.isSome (g.withContext (Meta.splitTarget? g))
def trySplitLocalDecl (g : MVarId) (fv : FVarId) : MetaM (Option (List MVarId)) := tryRestoreM none Option.isSome (g.withContext (Meta.splitLocalDecl? g fv))
def tryApplyConst (g : MVarId) (c : Name) : MetaM (Option (List MVarId)) := tryRestoreM none (fun _ => true) (some <$> g.applyConst c)

def tryReflGoal (g : MVarId) : MetaM Bool := tryRestoreM false id <| g.withContext do
  let tgt ← instantiateMVars (← g.getType)
  if let some (_, lhs, rhs) := tgt.eq? then
    if ← isDefEq lhs rhs then
      let pf ← mkEqRefl lhs
      g.assign (if ← withTransparency .reducible (isDefEq lhs rhs) then pf else mkApp2 (mkConst ``id [Level.zero]) tgt pf)
      return true
    return false
  g.refl; return true

@[noinline] def closeGoalsByRfl : TacticM Unit := do setGoals (← filterUnsolvedM tryReflGoal (← getGoals))

@[noinline] private def splitGoalsWith (splitter : MVarId → MetaM (Option (List MVarId))) (post : MVarId → MetaM (Option MVarId)) : Nat → List MVarId → MetaM (List MVarId)
  | 0, gs => pure gs | _, [] => pure []
  | fuel + 1, g :: rest => do
      match ← splitter g with
      | none => return g :: (← splitGoalsWith splitter post fuel rest)
      | some sub => splitGoalsWith splitter post fuel ((← sub.filterMapM post) ++ rest)

@[noinline] def splitTargetsRec (fuel : Nat) (gs : List MVarId) (dCtx? : Option Simp.Context := none) : MetaM (List MVarId) :=
  splitGoalsWith trySplitTarget (match dCtx? with | some dCtx => (simpGoalOnly · dCtx (dsimpOnly := true)) | none => (pure <| some ·)) fuel gs

private def trySplitAny (g : MVarId) : MetaM (Option (List MVarId)) := do
  if let some sub ← trySplitTarget g then return some sub
  g.withContext <| findLCtxDecl? (includeLet := false) fun d => trySplitLocalDecl g d.fvarId

def tryTac (mk : TacticM (TSyntax `tactic)) (requireClosed : Bool := false) : TacticM Bool :=
  tryRestoreM false id do withoutRecover <| evalTactic (← mk); if requireClosed then return (← getGoals).isEmpty else return true

@[noinline] def forEachGoal (f : MVarId → TacticM Unit) : TacticM Unit := do
  let rec go (rem : List MVarId) : List MVarId → TacticM (List MVarId)
    | [] => pure rem | g :: rest => do setGoals [g]; f g; go (rem ++ (← getGoals)) rest
  setGoals (← go [] (← getGoals))

def extractForEachColl? (tgt : Expr) : Option Expr :=
  match tgt.consumeMData with
  | .forallE _ _ (.forallE _ memTy _ _) _ =>
      let m := memTy.consumeMData; if m.isAppOfArity ``Membership.mem 5 then some m.getAppArgs[3]!.consumeMData else none
  | _ => none

def collectGoalConsts (g : MVarId) (includeLCtx : Bool := false) : MetaM (Std.HashSet Name) := g.withContext do
  let s := (← instantiateMVars (← g.getType)).getUsedConstants.foldl (·.insert ·) {}
  if !includeLCtx then return s
  return (← collectLCtxDecls fun d => some <$> instantiateMVars d.type).foldl (init := s) fun acc ty => ty.getUsedConstants.foldl (·.insert ·) acc

@[noinline] def buildFastReconThms? (g0 : MVarId) (reconNames : Array Name) : MetaM (Option SimpTheorems) := do
  if reconNames.isEmpty then return none
  let goalConsts ← collectGoalConsts g0 true
  foldlMeta reconNames (some ({} : SimpTheorems)) fun acc? rn => match acc? with | none => pure none | some st => addReconcileProjLemmas st rn goalConsts

@[noinline] def buildFastReconCtx? (updNames reconNames : Array Name) (baseKey? : Option (String × Array Name) := none) : TacticM (Option Simp.Context) := do
  let g0 :: _ ← getGoals | return none
  let some projSt ← buildFastReconThms? g0 reconNames | return none
  let baseCtx ← mkDynamicSimpCtx (updNames.filter (·.getString! != "_reconcileHoisted")) baseKey? (withEqns := false)
  some <$> Simp.mkContext baseCtx.config (baseCtx.simpTheorems.push projSt) baseCtx.congrTheorems

def assertFacts (g0 : MVarId) (pfx : String) (facts : Array Expr) : MetaM (MVarId × Array FVarId) := do
  let (g, fvs, _) ← foldlMeta facts (g0, Array.mkEmpty facts.size, 0) fun (g, fvs, idx) p => do
    let (fv, g') ← (← g.assert (Name.mkSimple s!"{pfx}{idx}") (← g.withContext (inferType p)) p).intro1P
    return (g', fvs.push fv, idx + 1)
  return (g, fvs)

def namesToSimpLemmas (ns : Array Name) : TacticM (Array (TSyntax `Lean.Parser.Tactic.simpLemma)) :=
  Qed.Lang.runPQTactic (Qed.Lang.mapPQ ns fun n => `(Lean.Parser.Tactic.simpLemma| $(mkIdent n):term))
def termsToSimpLemmas (ts : Array Term) : TacticM (Array (TSyntax `Lean.Parser.Tactic.simpLemma)) :=
  Qed.Lang.runPQTactic (Qed.Lang.mapPQ ts fun t => `(Lean.Parser.Tactic.simpLemma| $t:term))

private def nonRefinedHeads : Std.HashSet Name :=
  #[``Nat, ``Int, ``String, ``Bool, ``Unit, ``ByteArray, ``Char, ``UInt8, ``UInt16, ``UInt32, ``UInt64, ``USize,
    ``Array, ``List, ``Option, ``Except, ``Prod, ``Eq, ``And, ``Or, ``Not, ``LT.lt, ``LE.le, ``True, ``False,
    `Qed.Server.RequestCtx, `Qed.Server.ApiError, `Qed.Server.WsEmit].foldl (·.insert ·) {}

structure FactScanConfig where
  scanLCtx : Bool := true
  scanLCtxValues : Bool := false
  includeMacroPropHyps : Bool := false
  includeFin : Bool := true
  includeDictRemove : Bool := false
  includeCollectionRules : Bool := false
  rounds : Nat := 1
  skipDecl : LocalDecl → Expr → Bool := fun _ _ => false

private def tryEmitApp (env : Environment) (c : Name) (args : Array Expr) (addFact : Expr → MetaM Unit) : MetaM Unit := do
  if env.contains c then if let some p ← try some <$> mkAppM c args catch _ => pure none then addFact p

private def tryEmitFieldOrFin (env : Environment) (includeFin : Bool) (sub ty : Expr) (addFact : Expr → MetaM Unit) : MetaM Bool := do
  if ty.isAppOfArity `Qed.Field 2 || ty.isAppOfArity `Qed.Ensured 2 then tryEmitApp env `Qed.Field.ok #[sub] addFact; return true
  if includeFin && ty.isAppOfArity ``Fin 1 then tryEmitApp env ``Fin.isLt #[sub] addFact; return true
  if let .const c _ := ty.getAppFn then
    let invProj := c ++ `_inv
    if env.contains invProj && isStructure env c then tryEmitApp env invProj #[sub] addFact; return true
  return false

private def strLenFactRules : Array (Name × Nat × Name) := #[
  (`Qed.Str.truncate, 3, `Qed.Str.truncate_length), (`Qed.Str.take, 2, `Qed.Str.take_length), (`Qed.Str.drop, 2, `Qed.Str.drop_length),
  (`Qed.Str.trim, 1, `Qed.Str.trim_length_le), (`Qed.Str.trimLeft, 1, `Qed.Str.trimLeft_length_le), (`Qed.Str.trimRight, 1, `Qed.Str.trimRight_length_le),
  (`Qed.Str.toLower, 1, `Qed.Str.toLower_length), (`Qed.Str.toUpper, 1, `Qed.Str.toUpper_length)]

private def skipInferFnHeads : Std.HashSet Name :=
  #[``Eq, ``Ne, ``And, ``Or, ``Not, ``Iff, ``Exists, ``LT.lt, ``LE.le, ``GT.gt, ``GE.ge, ``BEq.beq, ``bne,
    ``Bool.and, ``Bool.or, ``Bool.not, ``Decidable.decide, ``Membership.mem, ``String.length, ``Array.size, ``List.length,
    ``Nat.succ, ``Nat.add, ``Nat.sub, ``Nat.mul, ``Int.ofNat, ``Int.negSucc, ``Option.some, ``Option.none,
    ``Except.ok, ``Except.error, ``Prod.mk, ``List.cons, ``List.nil, ``Array.mk, ``Array.toList, ``List.toArray,
    ``Fin.val, `Qed.Field.val, ``Qed.Lang.QedVal.val, ``Qed.Lang.QedAndProp, ``Qed.Lang.QedMem.mem, ``Qed.Lang.QedMemProp.memProp].foldl (·.insert ·) {}

private def inspectSubtermForFacts (env : Environment) (cfg : FactScanConfig) (forallHyps : Array Expr) (sub : Expr) (addFact : Expr → MetaM Unit) : MetaM Unit := do
  if sub.hasLooseBVars then return
  match sub with | .sort _ | .lit _ | .mvar _ | .bvar _ | .forallE .. | .lam .. => return | _ => pure ()
  if cfg.includeCollectionRules && sub.isAppOfArity ``Array.sumBy 3 then
    let sArgs := sub.getAppArgs
    if sArgs[1]!.isAppOfArity ``Array.set 5 then let a := sArgs[1]!.getAppArgs; tryEmitApp env ``Array.sumBy_set #[a[1]!, sArgs[2]!, a[2]!, a[3]!, a[4]!] addFact
  if (cfg.includeDictRemove || cfg.includeCollectionRules) && sub.isAppOfArity `Qed.Dict.remove 5 then
    let a := sub.getAppArgs; tryEmitApp env `Qed.Dict.size_remove_le #[a[3]!, a[4]!] addFact
  if cfg.includeCollectionRules && sub.isAppOfArity ``GetElem.getElem 8 then
    foldlMeta forallHyps () fun _ fh => tryEmitApp env ``Array.forall_elem #[sub.getAppArgs[7]!, fh] addFact
  if let .const c _ := sub.getAppFn then
    let a := sub.getAppArgs
    if let some (_, _, lem) := strLenFactRules.find? fun (fn, ar, _) => fn == c && ar == a.size then tryEmitApp env lem a addFact
    if skipInferFnHeads.contains c || nonRefinedHeads.contains c then return
  let some t ← try some <$> inferType sub catch _ => pure none | return
  let tC := t.consumeMData
  if ← tryEmitFieldOrFin env cfg.includeFin sub tC addFact then return
  match tC.getAppFn with | .sort _ | .forallE .. => return | .const c _ => if nonRefinedHeads.contains c then return | _ => pure ()
  if let some ty ← try some <$> whnf tC catch _ => pure none then discard <| tryEmitFieldOrFin env cfg.includeFin sub ty addFact

private structure FactScanState where
  facts    : Array Expr := #[]
  factSet  : Std.HashSet Expr := {}
  seen     : Std.HashSet Expr := {}
  nextScan : Array Expr := #[]

@[noinline] def collectFacts (cfg : FactScanConfig := {}) (extraExprs : Array Expr := #[]) : MetaM (Array Expr) := do
  let env ← getEnv; let stRef ← IO.mkRef ({} : FactScanState)
  let addFact (p : Expr) : MetaM Unit := do
    if (← stRef.get).factSet.contains p then return
    let pTy? ← if cfg.rounds > 1 then some <$> instantiateMVars (← inferType p) else pure none
    stRef.modify fun s => { s with factSet := s.factSet.insert p, facts := s.facts.push p, nextScan := match pTy? with | some t => s.nextScan.push t | none => s.nextScan }
  let (scan0, forallHyps) ← if !cfg.scanLCtx then pure (#[], #[]) else do
    let entries ← collectLCtxDecls fun decl => do
      let dty ← instantiateMVars decl.type
      if cfg.includeMacroPropHyps && !decl.isLet && decl.userName.hasMacroScopes then if ← isPropSafe dty then addFact decl.toExpr
      let es := if cfg.skipDecl decl dty then #[] else if cfg.scanLCtxValues then match decl.value? with | some val => #[decl.toExpr, val] | none => #[decl.toExpr] else #[dty]
      return some (es, if cfg.includeCollectionRules && dty.isForall then some decl.toExpr else none)
    pure (entries.foldl (init := (#[], #[])) fun (esAcc, fhAcc) (es, fh?) => (esAcc ++ es, match fh? with | some fh => fhAcc.push fh | none => fhAcc))
  let initScan ← foldlMeta extraExprs scan0 fun acc e => return acc.push (← instantiateMVars e)
  let rec runRounds : Nat → Array Expr → MetaM Unit
    | 0, _ => pure ()
    | r + 1, scanExprs => do
        if scanExprs.isEmpty then return
        stRef.modify fun s => { s with nextScan := #[] }
        foldlMeta scanExprs () fun _ e => e.forEach fun sub => do
          if !sub.hasLooseBVars then if !(← stRef.get).seen.contains sub then
            stRef.modify fun s => { s with seen := s.seen.insert sub }; inspectSubtermForFacts env cfg forallHyps sub addFact
        runRounds r (← stRef.get).nextScan
  runRounds cfg.rounds initScan
  return (← stRef.get).facts

def collectAndAssertFacts (g0 : MVarId) (pfx : String) (cfg : FactScanConfig := {}) : MetaM (MVarId × Array FVarId) := do
  assertFacts g0 pfx (← g0.withContext do collectFacts cfg #[← instantiateMVars (← g0.getType)])

def tryCloseTrivial (g : MVarId) (skipTarget : Expr → Bool := fun _ => false) (reducibleOnly : Bool := false) : MetaM Bool := do
  let tgtC := (← g.withContext do instantiateMVars (← g.getType)).consumeMData
  if tgtC.isConstOf ``True then g.assign (mkConst ``True.intro); return true
  if skipTarget tgtC then return false
  if reducibleOnly then
    return ← g.withContext <| withTransparency .reducible do
      if let some (_, lhs, rhs) := tgtC.eq? then if ← isDefEq lhs rhs then g.assign (← mkEqRefl lhs); return true
      g.assumptionCore
  if tgtC.isAppOfArity ``Eq 3 then if ← tryReflGoal g then return true
  if (tgtC.isAppOfArity ``LE.le 4 || tgtC.isAppOfArity ``GE.ge 4) && tgtC.getAppArgs[2]! == tgtC.getAppArgs[3]! then
    if ← tryRestoreM false id (return (← g.applyConst ``Nat.le_refl).isEmpty) then return true
  if ← withTransparency .reducible g.assumptionCore then return true
  if tgtC.isAppOfArity ``Or 2 then
    if ← tryRestoreM false id (do match ← g.applyConst ``Or.inl with | [gL] => gL.refl; return true | _ => return false) then return true
    if ← tryRestoreM false id (do match ← g.applyConst ``Or.inr with | [gR] => withTransparency .reducible gR.assumptionCore | _ => return false) then return true
  return false

/-! ## O(n) Propositional String Simprocs (`simp`/`seval` and `cbv`) & Safe Ground Routing

Lean 4's UTF-8 `ByteArray`-backed `String` makes kernel reduction of `String.toList` / `String.length`
super-quadratic (`ByteArray.utf8Decode?.go` uses `WellFounded.Nat.fix`, `bytes[i]`, and `Array.push`),
and makes `String.toByteArray` / `++` / `==` quadratic (`List.toByteArray` via `List.concat`).
Rewriting string literals propositionally via `String.ofList` lemmas matches `str_lit_to_constructor`
in `O(n)` time and `~0 MB` extra RAM without ever unfolding `List.utf8Encode` or `utf8Decode?`. -/

private def mkUnaryStrProof (fnConst thmName : Name) (resE csE : Expr) (argPf? : Option Expr) : MetaM (Expr × Expr) := do
  let base := mkApp (mkConst thmName) csE
  match argPf? with
  | none => return (resE, base)
  | some ap => return (resE, ← mkEqTrans (← mkCongrArg (mkConst fnConst) ap) base)

def mkBinCongr (fn2 aE bE : Expr) (aPf? bPf? : Option Expr) (base : Expr) : MetaM Expr := do
  match aPf?, bPf? with
  | none, none => return base
  | some pa, none => mkEqTrans (← mkCongrFun (← mkCongrArg fn2 pa) bE) base
  | none, some pb => mkEqTrans (← mkCongrArg (mkApp fn2 aE) pb) base
  | some pa, some pb => mkEqTrans (← mkCongr (← mkCongrArg fn2 pa) pb) base

private def mkStrBeqProof (isBne : Bool) (fn2 : Expr) (a b : String) (aE bE : Expr) (aPf? bPf? : Option Expr) : MetaM (Expr × Expr) := do
  let eq := a == b
  let resE := toExpr (if isBne then !eq else eq)
  let base ← if eq then
      pure (mkApp (mkConst (if isBne then ``Qed.Str.str_bne_self else ``Qed.Str.str_beq_self)) aE)
    else
      let hne ← mkStringLitNeProof a b
      pure (mkApp3 (mkConst (if isBne then ``Qed.Str.str_bne_true_of_ne else ``Qed.Str.str_beq_false_of_ne)) aE bE hne)
  return (resE, ← mkBinCongr fn2 aE bE aPf? bPf? base)

private def mkStrAppendResPf (fn2 : Expr) (a b : String) (aE bE : Expr) (aPf? bPf? : Option Expr) : MetaM (Expr × Expr) := do
  let base := mkApp2 (mkConst ``Qed.Str.str_append_ofList) (toExpr a.toList) (toExpr b.toList)
  return (toExpr (a ++ b), ← mkBinCongr fn2 aE bE aPf? bPf? base)

private def mkStrPushResPf (fn2 : Expr) (s : String) (c : Char) (sE cE : Expr) (sPf? cPf? : Option Expr) : MetaM (Expr × Expr) := do
  let base := mkApp2 (mkConst ``Qed.Str.str_push_ofList_char) (toExpr s.toList) (toExpr c)
  return (toExpr (s.push c), ← mkBinCongr fn2 sE cE sPf? cPf? base)

def mkByteArrayMkExpr (bs : ByteArray) : Expr :=
  mkApp (mkConst ``ByteArray.mk) (mkApp2 (mkConst ``Array.mk [Level.zero]) (mkConst ``UInt8) (toExpr bs.data.toList))

private def getLitListAux {α : Type} (getElem? : Expr → Option α) (acc : List α) : Expr → Option (List α)
  | .mdata _ inner => getLitListAux getElem? acc inner
  | .app (.const ``List.nil _) _ => some acc.reverse
  | .app (.app (.app (.const ``List.cons _) _) hd) tl =>
      match getElem? hd with | some x => getLitListAux getElem? (x :: acc) tl | none => none
  | _ => none

private def getNatLitAny? (e : Expr) : Option Nat :=
  match Sym.getNatValue? e with
  | some n => some n
  | none =>
      match e.consumeMData with
      | .lit (.natVal n) => some n
      | .app (.app (.app (.const ``OfNat.ofNat _) _) (.lit (.natVal n))) _ => some n
      | _ => none

private def getUInt8Lit? (e : Expr) : Option UInt8 :=
  match Sym.getUInt8Value? e with
  | some v => some v
  | none =>
      match e.consumeMData with
      | .app (.const c _) bv =>
          if c == ``UInt8.ofBitVec || c == `UInt8.mk then
            match Sym.getBitVecValue? bv with
            | some v => if v.n == 8 then some (UInt8.ofNat v.val.toNat) else none
            | none =>
                match bv.consumeMData with
                | .app (.app (.const ``BitVec.ofNat _) _) nE => (getNatLitAny? nE).map UInt8.ofNat
                | .app (.app (.app (.const ``OfNat.ofNat _) _) (.lit (.natVal n))) _ => some (UInt8.ofNat n)
                | _ => none
          else if c == ``UInt8.ofNat then (getNatLitAny? bv).map UInt8.ofNat
          else none
      | _ => none

def getByteArrayLit? (e : Expr) (allowStrUtf8 : Bool := false) : Option ByteArray :=
  let e := e.consumeMData
  if allowStrUtf8 && (e.isAppOfArity ``String.toUTF8 1 || e.isAppOfArity ``String.toByteArray 1) then
    (Sym.getStringValue? e.appArg!).map String.toUTF8
  else if e.isAppOfArity ``ByteArray.mk 1 then
    let arr := e.appArg!.consumeMData
    if arr.isAppOfArity ``Array.mk 2 || (allowStrUtf8 && arr.isAppOfArity ``List.toArray 2) then
      (getLitListAux getUInt8Lit? [] arr.appArg!).map fun bs => ByteArray.mk bs.toArray
    else none
  else none

private def simpEvalWith (isVal : Expr → Bool) (arg : Expr) : Simp.SimpM (Expr × Option Expr) := do
  if isVal arg then return (arg, none)
  let r ← Simp.simp arg
  return (r.expr, r.proof?)

def cbvEvalWith (isVal : Expr → Bool) (arg : Expr) : Sym.Simp.SimpM (Expr × Option Expr) := do
  if isVal arg then return (arg, none)
  match ← Sym.Simp.simp arg with
  | .rfl .. => return (arg, none)
  | .step e' pf .. => return (e', some pf)

@[inline] private def withBumpRecDepth {m : Type → Type} [Monad m] [MonadWithOptions m] {α : Type} (k : m α) : m α :=
  withOptions (fun o => if maxRecDepth.get o < 32768 then maxRecDepth.set o 32768 else o) k

@[noinline] private def runSimpUnaryStr (fnConst thmName : Name) (mkRes : String → Expr → Expr) : Simp.Simproc := fun e => do
  unless e.isAppOfArity fnConst 1 do return .continue
  let (argE, argPf?) ← simpEvalWith (getStringValue? · |>.isSome) e.appArg!
  let some s := getStringValue? argE | return .continue
  withBumpRecDepth do
    let csE := toExpr s.toList
    let (resE, pf) ← mkUnaryStrProof fnConst thmName (mkRes s csE) csE argPf?
    return .done { expr := resE, proof? := some pf }

@[noinline] private def runCbvUnaryStr (fnConst thmName : Name) (mkRes : String → Expr → Sym.SymM Expr) : Sym.Simp.Simproc := fun e => do
  unless e.isAppOfArity fnConst 1 do return .rfl
  let (argE, argPf?) ← cbvEvalWith (Sym.getStringValue? · |>.isSome) e.appArg!
  let some s := Sym.getStringValue? argE | return .rfl
  withBumpRecDepth do
    let csE ← Sym.share <| toExpr s.toList
    let resE ← mkRes s csE
    let (_, pf) ← mkUnaryStrProof fnConst thmName resE csE argPf?
    return .step resE pf

@[noinline] private def runSimpBinStr (fnConst : Name) (arity : Nat)
    (mkPf : Expr → String → String → Expr → Expr → Option Expr → Option Expr → MetaM (Expr × Expr)) : Simp.Simproc := fun e => do
  unless e.isAppOfArity fnConst arity do return .continue
  let (aE, aPf?) ← simpEvalWith (getStringValue? · |>.isSome) e.appFn!.appArg!
  let some a := getStringValue? aE | return .continue
  let (bE, bPf?) ← simpEvalWith (getStringValue? · |>.isSome) e.appArg!
  let some b := getStringValue? bE | return .continue
  withBumpRecDepth do
    let (resE, pf) ← mkPf e.appFn!.appFn! a b aE bE aPf? bPf?
    return .done { expr := resE, proof? := some pf }

@[noinline] private def runCbvBinStr (fnConst : Name) (arity : Nat)
    (mkPf : Expr → String → String → Expr → Expr → Option Expr → Option Expr → MetaM (Expr × Expr)) : Sym.Simp.Simproc := fun e => do
  unless e.isAppOfArity fnConst arity do return .rfl
  let (aE, aPf?) ← cbvEvalWith (Sym.getStringValue? · |>.isSome) e.appFn!.appArg!
  let some a := Sym.getStringValue? aE | return .rfl
  let (bE, bPf?) ← cbvEvalWith (Sym.getStringValue? · |>.isSome) e.appArg!
  let some b := Sym.getStringValue? bE | return .rfl
  withBumpRecDepth do
    let (resE, pf) ← mkPf e.appFn!.appFn! a b aE bE aPf? bPf?
    return .step (← Sym.share resE) pf

builtin_simproc ↓ [simp, seval] qedReduceStringToList (String.toList _) :=
  runSimpUnaryStr ``String.toList ``String.toList_ofList fun _ csE => csE
builtin_simproc ↓ [simp, seval] qedReduceStringLength (String.length _) :=
  runSimpUnaryStr ``String.length ``String.length_ofList fun s _ => mkNatLit s.length
builtin_simproc ↓ [simp, seval] qedReduceStrToChars (Qed.Str.toChars _) :=
  runSimpUnaryStr ``Qed.Str.toChars ``Qed.Str.toChars_ofList fun _ csE => csE
builtin_simproc ↓ [simp, seval] qedReduceStrCharLen (Qed.Str.charLen _) :=
  runSimpUnaryStr ``Qed.Str.charLen ``Qed.Str.charLen_ofList fun s _ => mkNatLit s.length
builtin_simproc ↓ [simp, seval] qedReduceStringToByteArray (String.toByteArray _) :=
  runSimpUnaryStr ``String.toByteArray ``Qed.Str.str_toByteArray_ofList_mk fun s _ => mkByteArrayMkExpr s.toByteArray
builtin_simproc ↓ [simp, seval] qedReduceStringUtf8ByteSize (String.utf8ByteSize _) :=
  runSimpUnaryStr ``String.utf8ByteSize ``Qed.Str.str_utf8ByteSize_ofList fun s _ => mkNatLit s.utf8ByteSize
builtin_simproc ↓ [simp, seval] qedReduceStringToLower (String.toLower _) :=
  runSimpUnaryStr ``String.toLower ``Qed.Str.str_toLower_ofList fun s _ => toExpr s.toLower
builtin_simproc ↓ [simp, seval] qedReduceStringToUpper (String.toUpper _) :=
  runSimpUnaryStr ``String.toUpper ``Qed.Str.str_toUpper_ofList fun s _ => toExpr s.toUpper
builtin_simproc ↓ [simp, seval] qedReduceStringFromUTF8 (String.fromUTF8? _) := fun e => do
  unless e.isAppOfArity ``String.fromUTF8? 1 do return .continue
  let (argE, argPf?) ← simpEvalWith (getByteArrayLit? · |>.isSome) e.appArg!
  let some bs := getByteArrayLit? argE | return .continue
  let some s := String.fromUTF8? bs | return .continue
  withBumpRecDepth do
    let resE := mkApp2 (mkConst ``Option.some [Level.zero]) (mkConst ``String) (toExpr s)
    let (_, pf) ← mkUnaryStrProof ``String.fromUTF8? ``Qed.Str.str_fromUTF8?_ofList_bytes resE (toExpr s.toList) argPf?
    return .done { expr := resE, proof? := some pf }
builtin_simproc ↓ [simp, seval] qedReduceStringAppend ((_ : String) ++ _) :=
  runSimpBinStr ``HAppend.hAppend 6 mkStrAppendResPf
builtin_simproc ↓ [simp, seval] qedReduceStringBEq ((_ : String) == _) :=
  runSimpBinStr ``BEq.beq 4 (mkStrBeqProof false)
builtin_simproc ↓ [simp, seval] qedReduceStringBNe ((_ : String) != _) :=
  runSimpBinStr ``bne 4 (mkStrBeqProof true)
builtin_simproc ↓ [simp, seval] qedReduceStringPush (String.push _ _) := fun e => do
  unless e.isAppOfArity ``String.push 2 do return .continue
  let (sE, sPf?) ← simpEvalWith (getStringValue? · |>.isSome) e.appFn!.appArg!
  let some s := getStringValue? sE | return .continue
  let (cE, cPf?) ← simpEvalWith (Sym.getCharValue? · |>.isSome) e.appArg!
  let some c := Sym.getCharValue? cE | return .continue
  withBumpRecDepth do
    let (resE, pf) ← mkStrPushResPf e.appFn!.appFn! s c sE cE sPf? cPf?
    return .done { expr := resE, proof? := some pf }

builtin_cbv_simproc ↓ qedCbvStringToList (String.toList _) :=
  runCbvUnaryStr ``String.toList ``String.toList_ofList fun _ csE => pure csE
builtin_cbv_simproc ↓ qedCbvStringLength (String.length _) :=
  runCbvUnaryStr ``String.length ``String.length_ofList fun s _ => Sym.share (mkNatLit s.length)
builtin_cbv_simproc ↓ qedCbvStrToChars (Qed.Str.toChars _) :=
  runCbvUnaryStr ``Qed.Str.toChars ``Qed.Str.toChars_ofList fun _ csE => pure csE
builtin_cbv_simproc ↓ qedCbvStrCharLen (Qed.Str.charLen _) :=
  runCbvUnaryStr ``Qed.Str.charLen ``Qed.Str.charLen_ofList fun s _ => Sym.share (mkNatLit s.length)
builtin_cbv_simproc ↓ qedCbvStringToByteArray (String.toByteArray _) :=
  runCbvUnaryStr ``String.toByteArray ``Qed.Str.str_toByteArray_ofList_mk fun s _ => Sym.share (mkByteArrayMkExpr s.toByteArray)
builtin_cbv_simproc ↓ qedCbvStringUtf8ByteSize (String.utf8ByteSize _) :=
  runCbvUnaryStr ``String.utf8ByteSize ``Qed.Str.str_utf8ByteSize_ofList fun s _ => Sym.share (mkNatLit s.utf8ByteSize)
builtin_cbv_simproc ↓ qedCbvStringToLower (String.toLower _) :=
  runCbvUnaryStr ``String.toLower ``Qed.Str.str_toLower_ofList fun s _ => Sym.share (toExpr s.toLower)
builtin_cbv_simproc ↓ qedCbvStringToUpper (String.toUpper _) :=
  runCbvUnaryStr ``String.toUpper ``Qed.Str.str_toUpper_ofList fun s _ => Sym.share (toExpr s.toUpper)
builtin_cbv_simproc ↓ qedCbvStringFromUTF8 (String.fromUTF8? _) := fun e => do
  unless e.isAppOfArity ``String.fromUTF8? 1 do return .rfl
  let (argE, argPf?) ← cbvEvalWith (getByteArrayLit? · |>.isSome) e.appArg!
  let some bs := getByteArrayLit? argE | return .rfl
  let some s := String.fromUTF8? bs | return .rfl
  withBumpRecDepth do
    let csE ← Sym.share (toExpr s.toList)
    let resE ← Sym.share (mkApp2 (mkConst ``Option.some [Level.zero]) (mkConst ``String) (toExpr s))
    let (_, pf) ← mkUnaryStrProof ``String.fromUTF8? ``Qed.Str.str_fromUTF8?_ofList_bytes resE csE argPf?
    return .step resE pf
builtin_cbv_simproc ↓ qedCbvStringOfList (String.ofList _) := fun e => do
  unless e.isAppOfArity ``String.ofList 1 do return .rfl
  let (argE, argPf?) ← cbvEvalWith (getLitListAux Sym.getCharValue? [] · |>.isSome) e.appArg!
  let some cs := getLitListAux Sym.getCharValue? [] argE | return .rfl
  withBumpRecDepth do
    let resE ← Sym.share (toExpr (String.ofList cs))
    let base ← Meta.mkEqRefl resE
    let pf ← match argPf? with
      | none => pure base
      | some ap => mkEqTrans (← mkCongrArg (mkConst ``String.ofList) ap) base
    return .step resE pf
builtin_cbv_simproc ↓ qedCbvStrOfListFast (Qed.Str.ofListFast _) := fun e => do
  unless e.isAppOfArity ``Qed.Str.ofListFast 1 do return .rfl
  let (argE, argPf?) ← cbvEvalWith (getLitListAux Sym.getCharValue? [] · |>.isSome) e.appArg!
  let some cs := getLitListAux Sym.getCharValue? [] argE | return .rfl
  withBumpRecDepth do
    let resE ← Sym.share (toExpr (String.ofList cs))
    let base := mkApp (mkConst ``Qed.Str.ofListFast_eq) argE
    let pf ← match argPf? with
      | none => pure base
      | some ap => mkEqTrans (← mkCongrArg (mkConst ``Qed.Str.ofListFast) ap) base
    return .step resE pf
builtin_cbv_simproc ↓ qedCbvStrOfAsciiBytes (Qed.Str.ofAsciiBytes _ _) := fun e => do
  unless e.isAppOfArity ``Qed.Str.ofAsciiBytes 2 do return .rfl
  let origArgE := e.appFn!.appArg!
  let (argE, argPf?) ← cbvEvalWith (getLitListAux getUInt8Lit? [] · |>.isSome) origArgE
  let some bs := getLitListAux getUInt8Lit? [] argE | return .rfl
  unless bs.all (·.toNat ≤ 127) do return .rfl
  let some s := String.fromUTF8? (ByteArray.mk bs.toArray) | return .rfl
  withBumpRecDepth do
    let resE ← Sym.share (toExpr s)
    let hE := e.appArg!
    let pf := match argPf? with
      | none => mkApp2 (mkConst ``Qed.Str.ofAsciiBytes_eq_ofList) argE hE
      | some ap => mkApp4 (mkConst ``Qed.cbv_ofAsciiBytes_ofList_cast) origArgE argE hE ap
    return .step resE pf
builtin_cbv_simproc ↓ qedCbvStrFromUtf8 (Qed.Str.fromUtf8? _) := fun e => do
  unless e.isAppOfArity ``Qed.Str.fromUtf8? 1 do return .rfl
  let (argE, argPf?) ← cbvEvalWith (getByteArrayLit? · |>.isSome) e.appArg!
  let some bs := getByteArrayLit? argE | return .rfl
  let some s := String.fromUTF8? bs | return .rfl
  withBumpRecDepth do
    let csE ← Sym.share (toExpr s.toList)
    let resE ← Sym.share (mkApp2 (mkConst ``Option.some [Level.zero]) (mkConst ``String) (toExpr s))
    let (_, pf) ← mkUnaryStrProof ``Qed.Str.fromUtf8? ``Qed.cbv_str_fromUtf8?_ofList resE csE argPf?
    return .step resE pf
@[noinline] private def runCbvNatToStr (fnConst thmName : Name) : Sym.Simp.Simproc := fun e => do
  unless e.isAppOfArity fnConst 1 do return .rfl
  let (nE, nPf?) ← cbvEvalWith (Sym.getNatValue? · |>.isSome) e.appArg!
  let some n := Sym.getNatValue? nE | return .rfl
  withBumpRecDepth do
    let resE ← Sym.share (toExpr (Nat.repr n))
    let base := mkApp (mkConst thmName) nE
    let pf ← match nPf? with
      | none => pure base
      | some np => mkEqTrans (← mkCongrArg (mkConst fnConst) np) base
    return .step resE pf
builtin_cbv_simproc ↓ qedCbvNatRepr (Nat.repr _) := runCbvNatToStr ``Nat.repr ``Qed.cbv_nat_repr_ofList
builtin_cbv_simproc ↓ qedCbvStrNatToString (Qed.Str.natToString _) := runCbvNatToStr ``Qed.Str.natToString ``Qed.cbv_natToString_ofList
builtin_cbv_simproc ↓ qedCbvStringAppend (@HAppend.hAppend String String String _ _ _) :=
  runCbvBinStr ``HAppend.hAppend 6 mkStrAppendResPf
builtin_cbv_simproc ↓ qedCbvStringBEq (@BEq.beq String _ _ _) :=
  runCbvBinStr ``BEq.beq 4 (mkStrBeqProof false)
builtin_cbv_simproc ↓ qedCbvStringBNe (@bne String _ _ _) :=
  runCbvBinStr ``bne 4 (mkStrBeqProof true)
builtin_cbv_simproc ↓ qedCbvStringPush (String.push _ _) := fun e => do
  unless e.isAppOfArity ``String.push 2 do return .rfl
  let (sE, sPf?) ← cbvEvalWith (Sym.getStringValue? · |>.isSome) e.appFn!.appArg!
  let some s := Sym.getStringValue? sE | return .rfl
  let (cE, cPf?) ← cbvEvalWith (Sym.getCharValue? · |>.isSome) e.appArg!
  let some c := Sym.getCharValue? cE | return .rfl
  withBumpRecDepth do
    let (resE, pf) ← mkStrPushResPf e.appFn!.appFn! s c sE cE sPf? cPf?
    return .step (← Sym.share resE) pf
builtin_cbv_simproc ↓ qedCbvStringIntercalate (String.intercalate _ _) := fun e => do
  unless e.isAppOfArity ``String.intercalate 2 do return .rfl
  let (sepE, sepPf?) ← cbvEvalWith (Sym.getStringValue? · |>.isSome) e.appFn!.appArg!
  let some sep := Sym.getStringValue? sepE | return .rfl
  let (ssE, ssPf?) ← cbvEvalWith (getLitListAux Sym.getStringValue? [] · |>.isSome) e.appArg!
  let some ss := getLitListAux Sym.getStringValue? [] ssE | return .rfl
  withBumpRecDepth do
    let res := sep.intercalate ss
    let resE ← Sym.share (toExpr res)
    let sepCsE ← Sym.share (toExpr sep.toList)
    let ssCsE ← Sym.share (toExpr (ss.map String.toList))
    let resCsE ← Sym.share (toExpr res.toList)
    let base := mkApp4 (mkConst ``Qed.cbv_str_intercalate_ofList) sepCsE ssCsE resCsE rflBoolTrue
    return .step resE (← mkBinCongr (mkConst ``String.intercalate) sepE ssE sepPf? ssPf? base)

@[noinline] private def runCbvBinNatBool (fnConst : Name) (op : Nat → Nat → Bool) : Sym.Simp.Simproc := fun e => do
  unless e.isAppOfArity fnConst 2 do return .rfl
  let (aE, aPf?) ← cbvEvalWith (Sym.getNatValue? · |>.isSome) e.appFn!.appArg!
  let some a := Sym.getNatValue? aE | return .rfl
  let (bE, bPf?) ← cbvEvalWith (Sym.getNatValue? · |>.isSome) e.appArg!
  let some b := Sym.getNatValue? bE | return .rfl
  let resE ← Sym.share (toExpr (op a b))
  return .step resE (← mkBinCongr (mkConst fnConst) aE bE aPf? bPf? (← Meta.mkEqRefl resE))

builtin_cbv_simproc ↓ qedCbvNatBle (Nat.ble _ _) := runCbvBinNatBool ``Nat.ble Nat.ble
builtin_cbv_simproc ↓ qedCbvNatBeq (Nat.beq _ _) := runCbvBinNatBool ``Nat.beq Nat.beq

@[noinline] private def runCbvBinStrOrd (fnConst : Name) (op : String → String → Bool) (thTrue thFalse : Name) : Sym.Simp.Simproc := fun e => do
  unless e.isAppOfArity fnConst 4 do return .rfl
  let a0 := e.appFn!.appArg!; let b0 := e.appArg!
  let (aE, aPf?) ← cbvEvalWith (Sym.getStringValue? · |>.isSome) a0
  let some a := Sym.getStringValue? aE | return .rfl
  let (bE, bPf?) ← cbvEvalWith (Sym.getStringValue? · |>.isSome) b0
  let some b := Sym.getStringValue? bE | return .rfl
  let isT := op a b
  let resE ← Sym.share (mkConst (if isT then ``True else ``False))
  let base := mkApp3 (mkConst (if isT then thTrue else thFalse)) aE bE (if isT == (fnConst == ``LT.lt) then rflBoolTrue else rflBoolFalse)
  return .step resE (← mkBinCongr e.appFn!.appFn! aE bE aPf? bPf? base)

builtin_cbv_simproc ↓ qedCbvStringLt (@LT.lt String _ _ _) :=
  runCbvBinStrOrd ``LT.lt (fun a b => decide (a < b)) ``Qed.cbv_string_lt_eq_true ``Qed.cbv_string_lt_eq_false
builtin_cbv_simproc ↓ qedCbvStringLe (@LE.le String _ _ _) :=
  runCbvBinStrOrd ``LE.le (fun a b => decide (a ≤ b)) ``Qed.cbv_string_le_eq_true ``Qed.cbv_string_le_eq_false

private def isSlowKernelStrPrim (c : Name) : Bool :=
  c == ``String.toList || c == ``String.Internal.toArray || c == ``ByteArray.utf8Decode? ||
  c == ``String.length || c == ``String.toLower || c == ``String.toUpper || c == ``String.map ||
  c == ``String.Pos.Raw.extract || c == ``String.fromUTF8? || c == ``ByteArray.validateUTF8 ||
  c == ``String.intercalate

private def isSlowKernelArrPrim (c : Name) : Bool :=
  c == ``Array.foldl || c == ``Array.foldlM || c == ``Array.map || c == ``Array.filter ||
  c == ``Array.any || c == ``Array.all || c == ``Array.contains || c == ``Array.reverse ||
  c == ``Array.range || c == ``Array.eraseIdx || c == ``Array.instBEq || c == ``Array.isEqv

private def isSlowKernelByteArrPrim (c : Name) : Bool :=
  c == ``ByteArray.extract || c == ``ByteArray.copySlice ||
  c == ``ByteArray.beq || c == ``ByteArray.instBEq

private def isByteKernelStrPrim (c : Name) : Bool :=
  c == ``String.toByteArray || c == ``String.decEq || c == ``String.Internal.append ||
  c == ``Qed.Str.toChars || c == ``Qed.Str.charLen

private def opaqueStdlibHints : Array (Name × String) := #[
  (``String.contains,  "Use `Qed.Str.contains` (or `Qed.Str.toChars`) instead."),
  (``String.all,       "Use `(Qed.Str.toChars s).all ...` instead."),
  (``String.any,       "Use `(Qed.Str.toChars s).any ...` instead."),
  (``String.trimAscii, "Use `Qed.Str.trim` instead."),
  (``String.replace,   "Use `Qed.Str.replace` instead."),
  (``String.splitOn,   "Use `Qed.Str.split` or `Qed.Str.splitChar` instead."),
  (``String.toNat?,    "Use `Qed.Str.parseNat?` instead."),
  (``String.toInt?,    "Use `Qed.Str.parseInt?` instead."),
  (``String.foldl,     "Use `(Qed.Str.toChars s).foldl ...` instead."),
  (``List.mergeSort,   "Use `Qed.qedSortKey` / `Qed.qedSortCmp` instead."),
  (``Array.mergeSort,  "Use `Qed.qedSortKey` / `Qed.qedSortCmp` instead."),
  (``Std.HashMap,      "Use `Qed.Dict` instead."),
  (``Std.HashSet,      "Use `Qed.Dict` or a `List` instead.")
]

private def listConsLen : Expr → Nat
  | .app (.app (.app (.const ``List.cons _) _) _) tl => 1 + listConsLen tl
  | _ => 0

private def isSkipBfsRoot (c : Name) : Bool :=
  match c.getRoot with
  | `Init | `Lean | `Lake | `System | `IO | `Decidable | `BEq | `Ord | `Ordering
  | `Nat | `Int | `UInt8 | `UInt16 | `UInt32 | `UInt64 | `USize | `Float | `BitVec | `Fin | `Char | `Bool
  | `Option | `Except | `Prod | `PProd | `Sum | `List | `Subtype | `Functor | `Applicative | `Monad | `Pure | `Bind
  | `HAppend | `HAdd | `HSub | `HMul | `HDiv | `HMod | `ToString | `OfNat | `Inhabited | `Repr
  | `Eq | `And | `Or | `Not | `LT | `LE | `GE | `GT => true
  | _ => false

private def isSkipLitRoot (c : Name) : Bool :=
  isSkipBfsRoot c || match c.getRoot with | `Std | `String | `Array | `ByteArray => true | _ => false

private def maxStrLitBytesWith (sub : Name → Nat) : Expr → Nat → Nat
  | .lit (.strVal s), acc => max acc s.utf8ByteSize
  | .const c _, acc => max acc (sub c)
  | e@(.app (.app f0 lhs) rhs), acc =>
      if e.isAppOfArity ``HAppend.hAppend 6 || e.isAppOfArity ``String.append 2 then
        max acc (maxStrLitBytesWith sub lhs 0 + maxStrLitBytesWith sub rhs 0)
      else maxStrLitBytesWith sub rhs (maxStrLitBytesWith sub lhs (maxStrLitBytesWith sub f0 acc))
  | .app f a, acc => maxStrLitBytesWith sub a (maxStrLitBytesWith sub f acc)
  | .lam _ t b _, acc | .forallE _ t b _, acc => maxStrLitBytesWith sub b (maxStrLitBytesWith sub t acc)
  | .letE _ t v b _, acc => maxStrLitBytesWith sub b (maxStrLitBytesWith sub v (maxStrLitBytesWith sub t acc))
  | .mdata _ b, acc | .proj _ _ b, acc => maxStrLitBytesWith sub b acc
  | _, acc => acc

private def expandDefLit (env : Environment) (go : Expr → Nat) (c : Name) : Nat :=
  if isSkipLitRoot c then 0
  else match env.find? c with
    | some (.defnInfo d) =>
        if d.value.isLambda || d.value.approxDepth ≥ 24 ||
           d.type.isConstOf `Qed.Server.Db.DbConfig || d.type.isConstOf `Qed.Server.Db.TableSchema then 0
        else go d.value
    | _ => 0

private def maxStrLitBytesGo (env : Environment) : Nat → Expr → Nat
  | 0, e => maxStrLitBytesWith (fun _ => 0) e 0
  | h + 1, e => maxStrLitBytesWith (expandDefLit env (maxStrLitBytesGo env h)) e 0

private def maxStrLitBytes (env : Environment) (e : Expr) : Nat := maxStrLitBytesGo env 2 e

private def maxArrLitSizeWith (sub : Name → Nat) : Expr → Nat → Nat
  | .const c _, acc => max acc (sub c)
  | .app (.app (.app (.const ``List.cons _) _) hd) tl, acc =>
      maxArrLitSizeWith sub hd (max acc (1 + listConsLen tl))
  | e@(.app f a), acc =>
      let acc1 :=
        if e.isAppOfArity ``Array.range 1 || e.isAppOfArity ``List.range 1 then
          match Sym.getNatValue? a with | some n => max acc n | none => acc
        else if e.isAppOfArity ``Array.replicate 3 || e.isAppOfArity ``List.replicate 3 then
          match Sym.getNatValue? f.appArg! with | some n => max acc n | none => acc
        else acc
      maxArrLitSizeWith sub a (maxArrLitSizeWith sub f acc1)
  | .lam _ t b _, acc | .forallE _ t b _, acc => maxArrLitSizeWith sub b (maxArrLitSizeWith sub t acc)
  | .letE _ t v b _, acc => maxArrLitSizeWith sub b (maxArrLitSizeWith sub v (maxArrLitSizeWith sub t acc))
  | .mdata _ b, acc | .proj _ _ b, acc => maxArrLitSizeWith sub b acc
  | _, acc => acc

private def maxArrLitSizeGo (env : Environment) : Nat → Expr → Nat
  | 0, e => maxArrLitSizeWith (fun _ => 0) e 0
  | h + 1, e => maxArrLitSizeWith (expandDefLit env (maxArrLitSizeGo env h)) e 0

private def maxArrLitSize (env : Environment) (e : Expr) : Nat := maxArrLitSizeGo env 2 e

/-- Collect constant names reachable in computational positions of `e`, skipping erased proof
    arguments (e.g. `of_decide_eq_true` / `Eq.refl` inside `Qed.Field.mk`). -/
private def collectCompConsts (e : Expr) : Array Name :=
  let rec go (e : Expr) (acc : Array Name) : Array Name :=
    match e with
    | .const c _ => acc.push c
    | .app f a =>
        let fn := e.getAppFn
        if fn.isConstOf ``of_decide_eq_true || fn.isConstOf ``Eq.refl ||
           fn.isConstOf ``Eq.ndrec || fn.isConstOf ``Eq.rec || fn.isConstOf ``Eq.mp || fn.isConstOf ``Eq.mpr then acc
        else if (fn.isConstOf ``Subtype.mk || fn.isConstOf `Qed.Field.mk) && e.getAppNumArgs == 4 then
          match f with | .app _ val => go val acc | _ => acc
        else go a (go f acc)
    | .lam _ _ b _ => go b acc
    | .letE _ _ v b _ => go b (go v acc)
    | .mdata _ b | .proj _ _ b => go b acc
    | _ => acc
  go e #[]

/-- Bounded true queue-BFS over `env` returning the first `(rootConst, targetPrim)` pair reachable from `e`
    satisfying `isTarget`, skipping non-offending toolchain roots for expansion. -/
@[noinline] private def findReachableConstPair (env : Environment) (e : Expr) (isTarget : Name → Bool)
    (skipExpand : Name → Bool := fun _ => false) : Option (Name × Name) :=
  let rec bfs (fuel : Nat) (visited : Std.HashSet Name) (front back : List (Name × Name)) : Option (Name × Name) :=
    match fuel with
    | 0 => none
    | fuel' + 1 =>
        match front with
        | [] =>
            match back with
            | [] => none
            | _ => bfs fuel' visited back.reverse []
        | (cur, root) :: rest =>
            if visited.contains cur then bfs fuel' visited rest back
            else if isTarget cur then some (root, cur)
            else
              let visited' := visited.insert cur
              if isSkipBfsRoot cur || skipExpand cur then bfs fuel' visited' rest back
              else match env.find? cur with
                | some (.defnInfo d) =>
                    let back' := (collectCompConsts d.value).foldl (init := back) fun acc c =>
                      if visited'.contains c then acc else (c, root) :: acc
                    bfs fuel' visited' rest back'
                | _ => bfs fuel' visited' rest back
  let seeds := (collectCompConsts e).foldl (init := ([] : List (Name × Name))) fun acc c => (c, c) :: acc
  bfs 1024 {} seeds.reverse []

private def isBlowupPrim (includeByteOps : Bool) (strBytes arrSize minLongBytes minArrSize minSlowStrBytes minLenBytes : Nat) (c : Name) : Bool :=
  (if c == ``String.length then strBytes ≥ max minSlowStrBytes minLenBytes else strBytes ≥ minSlowStrBytes && isSlowKernelStrPrim c) ||
  (c == ``String.intercalate && arrSize ≥ 16) ||
  (includeByteOps && strBytes ≥ minLongBytes && isByteKernelStrPrim c) ||
  (arrSize ≥ minArrSize && isSlowKernelArrPrim c) || ((strBytes ≥ minArrSize || arrSize ≥ minArrSize) && isSlowKernelByteArrPrim c)

/-- Check if evaluating `e` in the kernel would hit a super-quadratic / `O(n²)` `String`, `Array`,
    or `ByteArray` primitive. Returns the offending `(rootConst, targetPrim)` when found. -/
@[noinline] def findKernelBlowupCause (env : Environment) (e : Expr)
    (includeByteOps : Bool := false) (minLongBytes : Nat := 256) (minArrSize : Nat := 32)
    (minSlowStrBytes : Nat := 0) (minLenBytes : Nat := 0) : Option (Name × Name) :=
  findReachableConstPair env e
    (isBlowupPrim includeByteOps (maxStrLitBytes env e) (maxArrLitSize env e) minLongBytes minArrSize minSlowStrBytes minLenBytes)

@[noinline] private def formatOpaqueStdlibHint? (env : Environment) (e : Expr) : Option MessageData :=
  match findReachableConstPair env e (fun c => opaqueStdlibHints.any (·.1 == c)) with
  | none => none
  | some (root, prim) =>
      match opaqueStdlibHints.find? (·.1 == prim) with
      | none => none
      | some (_, hint) =>
          let via := if root == prim then m!"" else m!" (via `{.ofConstName root}`)"
          some m!"`{.ofConstName prim}`{via} uses an opaque Lean 4 primitive (`WellFounded.opaqueFix` / `System.Platform.getNumBits`) and cannot reduce in compile-time proofs or examples. {hint}"

/-- Cap `cbv` heartbeats so heavy pure bitwise loops (e.g. SHA-256/HMAC) never burn GBs building
    proof terms before falling back to C++ kernel reduction. -/
@[noinline] private def isHeavyBitwiseLoop (c : Name) : Bool :=
  c == `Qed.Crypto.sha256Bytes || c == `Qed.Crypto.hmacSha256Bytes ||
  Qed.Diag.nameHasDotLeaf c "sha256Pure" || Qed.Diag.nameHasDotLeaf c "hmacSha256Pure"

/-- Build a structural congruence proof between two definitionally equal expressions that differ only
    under unfolded `@[reducible]` subterms (e.g. `instQedVal` vs `QedVal.mk`, `Unit` vs `PUnit`).
    Prevents the kernel from unfolding an `@[reducible]` matcher head (`match_N`) and re-evaluating
    large ground arguments (like 400-char strings) inside `Eq.trans` checks of `cbv` proofs. -/
private partial def mkCongrDefEq? (a b : Expr) : MetaM (Option Expr) := do
  if a == b then return none
  if a.isApp && b.isApp then
    let af := a.getAppFn; let bf := b.getAppFn
    let aArgs := a.getAppArgs; let bArgs := b.getAppArgs
    if af == bf && aArgs.size == bArgs.size then
      let mut pf? : Option Expr := none
      let mut curA := af
      for i in [:aArgs.size] do
        let ai := aArgs[i]!; let bi := bArgs[i]!
        if ai == bi then
          if let some pf := pf? then
            pf? := some (← mkCongrFun pf ai)
        else
          let subPf ← match ← mkCongrDefEq? ai bi with
            | some sp => pure sp
            | none => mkExpectedTypeHint (← mkEqRefl ai) (← mkEq ai bi)
          let step? ← match pf? with
            | none => try some <$> mkCongrArg curA subPf catch _ => pure none
            | some pf => try some <$> mkCongr pf subPf catch _ => pure none
          match step? with
          | some p => pf? := some p
          | none => return some (← mkExpectedTypeHint (← mkEqRefl a) (← mkEq a b))
        curA := mkApp curA ai
      return pf?
  return some (← mkExpectedTypeHint (← mkEqRefl a) (← mkEq a b))

private def isAbbrevOrMatcher (env : Environment) (c : Name) : Bool :=
  isMatcherCore env c || match env.find? c with | some (.defnInfo d) => d.hints.isAbbrev | _ => false

private def tryBridgeEqStep (env : Environment) (target h2 : Expr) : MetaM Expr := do
  let some c := h2.getAppFn.constName? | return h2
  unless Qed.Diag.nameHasSegmentPrefix c "eq_" do return h2
  let some (_, _, rhs) := (← inferType h2).eq? | return h2
  unless rhs != target do return h2
  let some head := rhs.getAppFn.constName? | return h2
  unless isAbbrevOrMatcher env head do return h2
  try
    let some bridge ← mkCongrDefEq? rhs target | return h2
    mkEqTrans h2 bridge
  catch _ => return h2

/-- Patch `Eq.trans _ (f.eq_k ...)` steps in a `cbv` proof where `Sym.unfoldReducible` changed
    reducible subterms inside a matcher/`abbrev` RHS, avoiding full kernel re-reduction. -/
private def bridgeCbvMatcherEq (env : Environment) : Nat → Expr → MetaM Expr
  | 0, e => return e
  | d + 1, e => do
      if e.isAppOfArity ``of_decide_eq_true 3 || e.isAppOfArity ``Lean.Sym.decide_prop_eq_true 3 then
        let a := e.getAppArgs
        return mkApp3 e.getAppFn a[0]! a[1]! (← bridgeCbvMatcherEq env d a[2]!)
      if e.isAppOfArity ``congrArg 6 then
        let a := e.getAppArgs
        return mkAppN e.getAppFn (a.set! 5 (← bridgeCbvMatcherEq env d a[5]!))
      if e.isAppOfArity ``congrFun' 6 then
        let a := e.getAppArgs
        return mkAppN e.getAppFn (a.set! 4 (← bridgeCbvMatcherEq env d a[4]!))
      if e.isAppOfArity ``Eq.trans 6 then
        let a := e.getAppArgs
        let h1 ← bridgeCbvMatcherEq env d a[4]!
        let h2 ← tryBridgeEqStep env a[3]! (← bridgeCbvMatcherEq env d a[5]!)
        return mkAppN e.getAppFn ((a.set! 4 h1).set! 5 h2)
      return e

/-- Try to discharge a ground goal using `cbv` (which applies Qed's `O(n)` propositional string simprocs).
    Returns `some true` if proved, `some false` if refuted (so callers avoid falling back to slow kernel `rfl`),
    or `none` if `cbv` could not decide the goal. -/
@[noinline] def tryCloseGroundCbv (g : MVarId) (allowHeavy : Bool := false) : MetaM (Option Bool) := withBumpRecDepth do
  let saved ← saveState
  tryCatchRuntimeEx (do
    let tgt ← g.withContext do instantiateMVars (← g.getType)
    if !allowHeavy && (findReachableConstPair (← getEnv) tgt isHeavyBitwiseLoop).isSome then
      return none
    let hb ← IO.getNumHeartbeats
    let cbvBudget : Nat := 100000 * 1000
    withTheReader Core.Context (fun ctx =>
      let lim := if ctx.maxHeartbeats == 0 then cbvBudget else min ctx.maxHeartbeats cbvBudget
      { ctx with toCold := { ctx.toCold with initHeartbeats := hb, maxHeartbeats := lim } }) do
      let fallbackCbvGoal : MetaM (Option Bool) := do
        match ← Lean.Meta.Tactic.Cbv.cbvGoal g with
        | none => return some true
        | some g' =>
            let t' ← g'.withContext do instantiateMVars (← g'.getType)
            restoreState saved
            return if t'.isConstOf ``False then some false else none
      match ← g.withContext (trySynthInstance (mkApp (mkConst ``Decidable) tgt)) with
      | .some decInst =>
          let decApp := mkApp2 (mkConst ``Decidable.decide) tgt decInst
          match ← g.withContext (Lean.Meta.Tactic.Cbv.cbvEntry decApp) with
          | .rfl .. =>
              if decApp.isConstOf ``Bool.true then
                g.assign (mkApp3 (mkConst ``of_decide_eq_true) tgt decInst rflBoolTrue); return some true
          | .step e' pf .. =>
              if e'.isConstOf ``Bool.true then
                let pf' ← g.withContext (bridgeCbvMatcherEq (← getEnv) 64 pf)
                g.assign (mkApp3 (mkConst ``of_decide_eq_true) tgt decInst pf'); return some true
              if e'.isConstOf ``Bool.false then
                restoreState saved; return some false
          restoreState saved
          fallbackCbvGoal
      | _ => fallbackCbvGoal)
    (fun _ => do restoreState saved; return none)

def tryDirectDecide (g : MVarId) : MetaM Bool := do
  let tgt ← g.withContext do instantiateMVars (← g.getType)
  if tgt.hasFVar || tgt.hasMVar then return false
  if (findKernelBlowupCause (← getEnv) tgt (includeByteOps := true) (minSlowStrBytes := 32) (minLenBytes := 64)).isSome then
    match ← tryCloseGroundCbv g with
    | some ok => return ok
    | none => pure ()
  tryRestoreM false id <| g.withContext do
    let decInst ← synthInstance (mkApp (mkConst ``Decidable) tgt)
    if ← isDefEq (mkApp2 (mkConst ``Decidable.decide) tgt decInst) (mkConst ``Bool.true) then
      g.assign (mkApp3 (mkConst ``of_decide_eq_true) tgt decInst rflBoolTrue); return true
    return false

def tryDirectOmega (g : MVarId) : MetaM Bool := tryRestoreM false id do
  let some g' ← g.falseOrByContra | return true
  g'.withContext do Omega.omega ((← getPropHyps).toList.map mkFVar) g' {}; return true

private def classifyIneq? (tgt : Expr) : Option (Bool × Expr × Expr × Expr) :=
  let a := tgt.getAppArgs
  match tgt.getAppFn.constName? with
  | some ``LE.le  => if a.size == 4 then some (true,  a[0]!, a[2]!, a[3]!) else none
  | some ``GE.ge  => if a.size == 4 then some (true,  a[0]!, a[3]!, a[2]!) else none
  | some ``LT.lt  => if a.size == 4 then some (false, a[0]!, a[2]!, a[3]!) else none
  | some ``GT.gt  => if a.size == 4 then some (false, a[0]!, a[3]!, a[2]!) else none
  | some ``Nat.le => if a.size == 2 then some (true,  mkConst ``Nat, a[0]!, a[1]!) else none
  | some ``Nat.lt => if a.size == 2 then some (false, mkConst ``Nat, a[0]!, a[1]!) else none
  | some ``Int.le => if a.size == 2 then some (true,  mkConst ``Int, a[0]!, a[1]!) else none
  | some ``Int.lt => if a.size == 2 then some (false, mkConst ``Int, a[0]!, a[1]!) else none
  | _ => none

private def unwrapLetOnce (lctx : LocalContext) (e : Expr) : Expr :=
  match e.consumeMData with
  | .fvar fv => match lctx.find? fv with | some d => (d.value?.getD e).consumeMData | none => e.consumeMData
  | e => e

private def scanNonlinearOps (e : Expr) (flags : UInt8) : UInt8 :=
  e.foldConsts flags fun c f => match c with
    | ``HMul.hMul | ``Mul.mul | ``Nat.mul | ``Int.mul => f ||| 1
    | ``HDiv.hDiv | ``Div.div | ``Nat.div             => f ||| 2
    | ``HMod.hMod | ``Mod.mod | ``Nat.mod             => f ||| 4
    | _ => f

@[noinline] private def trySolveDivModBound (g : MVarId) (tgt lhs rhs : Expr) (isDiv : Bool) : MetaM Bool := do
  let pair? := if isDiv then
      if lhs.isAppOfArity ``HDiv.hDiv 6 then some (lhs.getAppArgs[4]!, lhs.getAppArgs[5]!)
      else if lhs.isAppOfArity ``Nat.div 2 then some (lhs.getAppArgs[0]!, lhs.getAppArgs[1]!) else none
    else
      if lhs.isAppOfArity ``HMod.hMod 6 then some (lhs.getAppArgs[4]!, lhs.getAppArgs[5]!)
      else if lhs.isAppOfArity ``Nat.mod 2 then some (lhs.getAppArgs[0]!, lhs.getAppArgs[1]!) else none
  let some (n, k) := pair? | return false
  tryRestoreM false id do
    let pf ← if isDiv then
        let m ← mkFreshExprSyntheticOpaqueMVar (mkApp2 (mkConst ``Nat.le) n rhs)
        unless ← tryDirectOmega m.mvarId! do return false
        mkAppM ``Nat.le_trans #[mkApp2 (mkConst ``Nat.div_le_self) n k, ← instantiateMVars m]
      else
        let m1 ← mkFreshExprSyntheticOpaqueMVar (mkApp2 (mkConst ``Nat.lt) (mkNatLit 0) k)
        unless ← tryDirectOmega m1.mvarId! do return false
        let m2 ← mkFreshExprSyntheticOpaqueMVar (mkApp2 (mkConst ``Nat.le) k rhs)
        unless ← tryDirectOmega m2.mvarId! do return false
        mkAppM ``Nat.lt_of_lt_of_le #[mkApp3 (mkConst ``Nat.mod_lt) n k (← instantiateMVars m1), ← instantiateMVars m2]
    if ← isDefEq (← inferType pf) tgt then g.assign pf; return true else return false

/-- Guarded MetaM nonlinear inequality closer: exits in 0ms unless the goal target is a Nat/Int
    inequality involving `*`, `/`, or `%`, and never creates unconstrained metavariables. -/
@[noinline] def tryCloseNonlinear (g : MVarId) : MetaM Bool := g.withContext do
  let tgt := (← instantiateMVars (← g.getType)).consumeMData
  let some (isLe, ty0, lhs0, rhs0) := classifyIneq? tgt | return false
  let lctx ← getLCtx
  let scanLet (e : Expr) (f : UInt8) : UInt8 := let u := unwrapLetOnce lctx e; if u != e then scanNonlinearOps u f else f
  let f0 := scanNonlinearOps tgt 0
  let flags := if f0 == 0 && tgt.hasFVar then scanLet rhs0 (scanLet lhs0 0) else f0
  if flags == 0 then return false
  let ty ← if ty0.isConstOf ``Nat || ty0.isConstOf ``Int then pure ty0 else whnf ty0
  let tryArms (arms : Array Name) : MetaM Bool :=
    foldlMeta arms false fun ok c => if ok then pure true else tryRestoreM false id (do closeAllGoals tryDirectOmega (← g.applyConst c))
  if ty.isConstOf ``Nat then
    if isLe then
      if (flags &&& 1) != 0 then if ← tryArms #[``Nat.mul_le_mul, ``Nat.mul_le_mul_left, ``Nat.mul_le_mul_right] then return true
      if (flags &&& 2) != 0 then
        if ← tryArms #[``Nat.div_le_div_right] then return true
        return ← trySolveDivModBound g tgt (unwrapLetOnce lctx lhs0) rhs0 true
    else
      if (flags &&& 1) != 0 then if ← tryArms #[``Nat.mul_lt_mul_of_pos_left, ``Nat.mul_lt_mul_of_pos_right] then return true
      if (flags &&& 4) != 0 then return ← trySolveDivModBound g tgt (unwrapLetOnce lctx lhs0) rhs0 false
  else if ty.isConstOf ``Int && isLe && (flags &&& 1) != 0 then
    return ← tryArms #[``Int.mul_nonneg, ``Int.mul_le_mul_of_nonneg_left, ``Int.mul_le_mul_of_nonneg_right, ``Int.mul_le_mul]
  return false

def elabQedNonlinearClose : Tactic := fun _ => do
  if ← tryCloseNonlinear (← getMainGoal) then replaceMainGoal [] else throwError "qedNonlinearClose failed"

@[noinline] private partial def buildGroundKernelProof (check : Bool) (e : Expr) : MetaM (Option Expr) := do
  let isKDefEq (a b : Expr) : MetaM Bool := do return match Kernel.isDefEq (← getEnv) (← getLCtx) a b with | .ok true => true | _ => false
  let e := e.consumeMData
  -- Prefer a single closed `of_decide_eq_true (Eq.refl true)` over peeling `letE` bindings into
  -- local `fvar`s + `Eq.refl lhs`: Lean's C++ kernel reduces closed `Decidable.decide` in an empty
  -- `lctx` with full `whnf_core` sharing (avoiding 3-4x RAM / 5x time blowups on large `evalProg`s).
  match ← trySynthInstance (mkApp (mkConst ``Decidable) e) with
  | .some decInst =>
      if !check then return some (mkApp3 (mkConst ``of_decide_eq_true) e decInst rflBoolTrue)
      if ← isKDefEq (mkApp2 (mkConst ``Decidable.decide) e decInst) (mkConst ``Bool.true) then
        return some (mkApp3 (mkConst ``of_decide_eq_true) e decInst rflBoolTrue)
      return none
  | _ =>
      match e with
      | .letE n ty v b nondep =>
          withLetDecl n ty v (nondep := nondep) fun fv => do
            let some pf ← buildGroundKernelProof check (b.instantiate1 fv) | return none
            return some (Expr.letE n ty v (pf.abstract #[fv]) nondep)
      | _ =>
          if e.isConstOf ``True then return some (mkConst ``True.intro)
          if e.isAppOfArity ``And 2 then
            let a := e.getAppArgs[0]!; let b := e.getAppArgs[1]!
            let some pa ← buildGroundKernelProof check a | return none
            let some pb ← buildGroundKernelProof check b | return none
            return some (mkApp4 (mkConst ``And.intro) a b pa pb)
          if let some (ty, lhs, rhs) := e.eq? then
            if !check then return some (mkApp2 (mkConst ``Eq.refl [← getLevel ty]) ty rhs)
            if ← isKDefEq lhs rhs then return some (mkApp2 (mkConst ``Eq.refl [← getLevel ty]) ty rhs)
          return none

private def arrToListRewriteNames : Array Name := #[
  ``cbv_array_range, ``cbv_array_map, ``cbv_array_filter, ``cbv_array_filter_start_stop,
  ``cbv_array_foldl, ``cbv_array_foldl_start_stop, ``cbv_array_any, ``cbv_array_any_start_stop,
  ``cbv_array_all, ``cbv_array_all_start_stop, ``cbv_array_contains, ``cbv_array_reverse,
  ``cbv_array_eraseIdx, ``cbv_array_extract, ``cbv_byteArray_extract,
  ``cbv_byteArray_beq, ``cbv_array_beq, ``cbv_nat_repr, ``cbv_toString_nat, ``str_length_eq_charLen,
  ``cbv_string_startsWith, ``cbv_string_all_bool,
  `Qed.Json.parseFast_eq, `Qed.Json.renderFast_eq,
  `Qed.Proto.encodeFieldsFast_eq, `Qed.Proto.decodeFieldsFast_eq,
  `Qed.Proto.encodeHexFast_eq, `Qed.Proto.decodeHexFast_eq,
  `Qed.Base64.encodeFast_eq, `Qed.Base64.decodeFast_eq,
  `Qed.Base64.encodeUrlFast_eq, `Qed.Base64.decodeUrlFast_eq]

private def isFastCodecConst (c : Name) : Bool :=
  c == `Qed.Json.parseFast || c == `Qed.parseFast || c == `Qed.Json.renderFast ||
  c == `Qed.Proto.encodeFieldsFast || c == `Qed.Proto.decodeFieldsFast ||
  c == `Qed.Proto.encodeHexFast || c == `Qed.Proto.decodeHexFast ||
  c == `Qed.Base64.encodeFast || c == `Qed.Base64.decodeFast ||
  c == `Qed.Base64.encodeUrlFast || c == `Qed.Base64.decodeUrlFast

private def isKernelNormTarget (c : Name) : Bool :=
  c == ``ByteArray.instBEq || c == ``ByteArray.beq || c == ``Array.instBEq ||
  isFastCodecConst c || isSlowKernelArrPrim c || c == ``ByteArray.extract ||
  c == ``String.length || c == ``Nat.repr || c == ``String.startsWith || c == ``String.all

private def isDeepKernelNormTarget (c : Name) : Bool :=
  c == ``ByteArray.instBEq || c == ``ByteArray.beq || isFastCodecConst c

private def isModuleOpaqueEvalConst (c : Name) : Bool :=
  c == `Qed.Fs.mktempDir || c == `Qed.Server.Effect.fsMktempDir ||
  c == `Qed.Server.MonadServer.fsMktempDir ||
  c == `Qed.Server.Db.SqlQuery.joinSelect || c == `Qed.Server.Db.SqlQuery.windowSelect ||
  c == `Qed.instRouteParamNat || c == `Qed.instRouteParamInt ||
  c == ``String.startsWith || c == ``String.all ||
  c == ``Nat.repr || c == ``instToStringNat || c == ``Int.repr || c == ``instToStringInt ||
  c == ``instToStringUInt32 || c == ``instToStringUInt64

private def isEvalRuntimeStepConst (c : Name) : Bool :=
  c == `Qed.Server.Eval.evalProg || c == `Qed.Server.Eval.stepEffect ||
  c == `Qed.Server.Eval.evalDbQuery || c == `Qed.Server.Eval.DbVal.toText?

private def isPrivateCtorOpaqueConst (c : Name) : Bool :=
  c == `Qed.Server.AuthToken.anonymous || c == `Qed.Server.AuthToken.ofRaw ||
  c == `Qed.Server.AuthToken.ofUser || c == `Qed.Server.AuthToken.ofPrincipal ||
  c == `Qed.Server.RequestCtx.forUser || c == `Qed.Server.RequestCtx.forPrincipal ||
  c == `Qed.Server.RequestCtx.withAuth || c == `Qed.Server.RequestCtx.empty ||
  c == `Qed.Server.Db.PgHandle.connect || c == `Qed.Secret.ofString

private def privateCtorSimpNames : Array Name := #[
  `Qed.Server.RequestCtx.withAuth, `Qed.Server.RequestCtx.forUser, `Qed.Server.RequestCtx.forPrincipal,
  `Qed.Server.RequestCtx.principal, `Qed.Server.RequestCtx.userId, `Qed.Server.RequestCtx.claims,
  `Qed.Server.RequestCtx.authMethod, `Qed.Server.RequestCtx.claim, `Qed.Server.RequestCtx.hasClaim,
  `Qed.Server.RequestCtx.isAuthenticated, `Qed.Server.RequestCtx.isSession, `Qed.Server.RequestCtx.emailVerified,
  `Qed.Server.RequestCtx.header, `Qed.Server.RequestCtx.cookie, `Qed.Server.RequestCtx.queryParams,
  `Qed.Server.RequestCtx.queryParam, `Qed.Server.RequestCtx.parseJson,
  `Qed.Server.AuthToken.anonymous_principal, `Qed.Server.AuthToken.anonymous_claims, `Qed.Server.AuthToken.anonymous_authMethod,
  `Qed.Server.AuthToken.ofRaw_principal, `Qed.Server.AuthToken.ofRaw_claims, `Qed.Server.AuthToken.ofRaw_authMethod,
  `Qed.Server.AuthToken.ofUser_principal, `Qed.Server.AuthToken.ofUser_claims, `Qed.Server.AuthToken.ofUser_authMethod,
  `Qed.Server.AuthToken.ofPrincipal_principal, `Qed.Server.AuthToken.ofPrincipal_claims, `Qed.Server.AuthToken.ofPrincipal_authMethod,
  `Qed.Secret.expose_ofString, `Qed.Secret.toUTF8_ofString, `Qed.Secret.isEmpty_ofString,
  `Qed.Server.ToSecretStr.toSecretStr_ofString, `Qed.Server.verifyRouteAuth_bind,
  `Qed.Server.verifyRouteAuth_bind_auth,
  `Qed.Crypto.hmacSha256_secret, `Qed.Crypto.hmacSha256Hex_secret,
  `Qed.Crypto.sha256_secret, `Qed.Crypto.sha256Hex_secret,
  `Qed.Crypto.constEq_secret_left, `Qed.Crypto.constEq_secret_right,
  `Qed.Server.Db.PgHandle.connect_url, ``cbv_nat_repr, ``cbv_toString_nat,
  ``Option.map_some, ``Option.map_none, ``Option.bind_some, ``Option.bind_none,
  ``Option.getD_some, ``Option.getD_none, ``Option.isSome_some, ``Option.isSome_none,
  ``Bool.and_true, ``Bool.true_and, ``Bool.and_false, ``Bool.false_and,
  ``ite_true, ``ite_false, ``beq_self_eq_true]

/-- Reduce `Qed.Server.matchOptEq x onNone onSome` inside `tryElimPrivateCtors` so dependent
    `onSome : (a : α) → x = some a → β` does not block `simp` from rewriting `x` (`ctx.userId`). -/
@[noinline] private def simpMatchOptEq : Simp.Simproc := fun e => do
  unless e.isAppOfArity `Qed.Server.matchOptEq 5 do return .continue
  let args := e.getAppArgs
  let (α, β, x, onNone, onSome) := (args[0]!, args[1]!, args[2]!, args[3]!, args[4]!)
  let r ← Simp.simp x
  if r.expr.isAppOfArity ``Option.none 1 then
    let pf := match r.proof? with
      | some h => mkAppN (mkConst `Qed.Server.matchOptEq_of_eq_none) #[α, β, x, h, onNone, onSome]
      | none => mkAppN (mkConst `Qed.Server.matchOptEq_none) #[α, β, onNone, onSome]
    return .visit { expr := onNone, proof? := some pf }
  else if r.expr.isAppOfArity ``Option.some 2 then
    let val := r.expr.appArg!
    let (h, pf) ← match r.proof? with
      | some h => pure (h, mkAppN (mkConst `Qed.Server.matchOptEq_of_eq_some) #[α, β, x, val, h, onNone, onSome])
      | none => pure (← Meta.mkEqRefl r.expr, mkAppN (mkConst `Qed.Server.matchOptEq_some) #[α, β, val, onNone, onSome])
    return .visit { expr := mkApp2 onSome val h, proof? := some pf }
  return .continue

private def privCtorSimprocs : Simp.Simprocs :=
  ({} : Simp.Simprocs).addCore #[.const `Qed.Server.matchOptEq 5, .star, .star, .star, .star, .star]
    `Qed.Verify.simpMatchOptEq (post := false) (.inl simpMatchOptEq)

private def mentionsPrivOrNatRepr (d : DefinitionVal) : Bool :=
  let has (e : Expr) := e.getUsedConstants.any fun u =>
    u == `Qed.Server.RequestCtx || u == `Qed.Server.AuthToken || u == `Qed.Secret ||
    u == ``Nat.repr || u == ``instToStringNat
  has d.type || has d.value

def hasDirectConst (e : Expr) (p : Name → Bool) : Bool :=
  (e.find? fun sub => match sub with | .const c _ => p c | _ => false).isSome

private def collectUnfoldsDFS (depth limit : Nat) (e : Expr) (step : Name → Option Expr) : Array Name :=
  let rec go : Nat → Array Name → Std.HashSet Name → Array Name → Std.HashSet Name × Array Name
    | 0, _, seen, out => (seen, out)
    | depth' + 1, cs, seen, out =>
        if out.size >= limit then (seen, out)
        else cs.foldl (init := (seen, out)) fun (seen, acc) c =>
          if acc.size >= limit || seen.contains c then (seen, acc)
          else
            let seen' := seen.insert c
            match step c with
            | some val => go depth' (collectCompConsts val) seen' (acc.push c)
            | none => (seen', acc)
  (go depth (collectCompConsts e) {} #[]).2

private def collectPrivUnfolds (env : Environment) (e : Expr) : Array Name :=
  collectUnfoldsDFS 4 32 e fun c =>
    let isEval := c.getPrefix == `Qed.Server.Eval
    let (isAuth, isExec) := match c with
      | .str _ s => (s == "fromCtx" || s == "fromLookup", s.endsWith "_exec" || s.endsWith "_handler")
      | _ => (false, false)
    if !isAuth && !isEval && (env.getModuleIdxFor? c).isSome then none
    else match env.find? c with
      | some (.defnInfo d) =>
          if isEval then if d.type.getForallBody.isConstOf `Qed.Server.RequestCtx then some d.value else none
          else if isAuth || isExec || mentionsPrivOrNatRepr d then some d.value else none
      | _ => none

/-- Substitute `_ctx` and `Qed.Secret` `let`-bindings so private `AuthToken`/`Secret` projections
    can be eliminated by `simp` without duplicating `_env`, `_st`, `_ev`, or `result` `let`-bindings. -/
private partial def zetaCtxOnly : Expr → Expr
  | .letE n t v b nd =>
      let v' := zetaCtxOnly v
      if n.eraseMacroScopes == `_ctx || t.isConstOf `Qed.Secret then zetaCtxOnly (b.instantiate1 v')
      else .letE n (zetaCtxOnly t) v' (zetaCtxOnly b) nd
  | .app f a => .app (zetaCtxOnly f) (zetaCtxOnly a)
  | .lam n t b bi => .lam n (zetaCtxOnly t) (zetaCtxOnly b) bi
  | .forallE n t b bi => .forallE n (zetaCtxOnly t) (zetaCtxOnly b) bi
  | .mdata d b => .mdata d (zetaCtxOnly b)
  | .proj s i b => .proj s i (zetaCtxOnly b)
  | e => e

private def isLocalPureWrapper (env : Environment) (c : Name) : Option ConstantInfo :=
  if env.getModuleIdxFor? c |>.isSome then none
  else match env.find? c with
    | some ci@(.defnInfo d) =>
        if d.value.approxDepth ≥ 64 then none
        else if (d.type.getUsedConstants.any fun u => u == `Qed.Server.ThreadProg || u == `Qed.Server.Eval.evalProg) then none
        else if (d.value.getUsedConstants.any fun u => u == `Qed.Server.ThreadProg || u == `Qed.Server.Eval.evalProg) then none
        else some ci
    | _ => none

/-- Collect up to 6 small pure local-module definitions along the path from `e` to a
    `ByteArray.beq` or `*Fast` codec so `tryNormKernelGround` can rewrite them before kernel check. -/
private def collectLocalNormUnfolds (env : Environment) (e : Expr) : Array Name :=
  collectUnfoldsDFS 3 8 e fun c =>
    match isLocalPureWrapper env c with
    | some (.defnInfo d) => if (findReachableConstPair env d.value isDeepKernelNormTarget).isSome then some d.value else none
    | _ => none

initialize normKernelSimpCache : IO.Ref (Std.HashMap (Name × Bool × Bool × Bool) SimpTheorems) ← IO.mkRef {}

@[noinline] private def getNormKernelSimpThms : MetaM SimpTheorems := do
  let env ← getEnv
  let key := (env.header.mainModule, env.contains `Qed.Json.renderFast, env.contains `Qed.Proto.encodeHexFast, env.contains `Qed.Base64.encodeFast)
  if let some st := (← normKernelSimpCache.get).get? key then return st
  let st ← withDefault <| addSimpNamesWithEqns {} arrToListRewriteNames (dsimpOnly := false) (withEqns := false)
  normKernelSimpCache.modify (·.insert key st)
  return st

/-- Rewrite private-constructor projections (`AuthToken.*`, `Secret.*_ofString`, `PgHandle.connect_url`)
    and `_rpc_*_exec` wrappers before C++ kernel `Eq.refl` so `module` files avoid `cbv` bloat. -/
@[noinline] private def tryElimPrivateCtors (g : MVarId) : MetaM (Option MVarId) := do
  let env ← getEnv
  let tgt0 ← g.withContext do instantiateMVars (← g.getType)
  let tgtZ := zetaCtxOnly tgt0
  let g1 ← if tgtZ != tgt0 then g.replaceTargetDefEq tgtZ else pure g
  let stBase ← getCachedSimpThms "privCtorGround" privateCtorSimpNames (withEqns := true)
  let unfolds := collectPrivUnfolds env tgtZ
  let st ← foldlMeta unfolds stBase fun s c => try s.addDeclToUnfold c catch _ => pure s
  let ctx ← Simp.mkContext (config := { decide := false, zeta := false, zetaDelta := false, beta := true, iota := true, proj := true })
    (simpTheorems := #[st]) (congrTheorems := ← getSimpCongrTheorems)
  match ← simpGoalOnly g1 ctx #[privCtorSimprocs] with
  | none => return none
  | some g2 =>
      let tgt2 ← g2.withContext do instantiateMVars (← g2.getType)
      let tgt2Z := zetaCtxOnly tgt2
      if tgt2Z == tgt2 then return some g2
      let g3 ← g2.replaceTargetDefEq tgt2Z
      simpGoalOnly g3 ctx #[privCtorSimprocs]

/-- Rewrite slow kernel `Array`/`ByteArray`/`String.length`/`Nat.repr`/`*Fast` codecs to
    structural `O(n)` equivalents before deciding whether `cbv` is still needed. -/
@[noinline] private def tryNormKernelGround (g : MVarId) (unfolds : Array Name := #[]) : MetaM (Option MVarId) := do
  let stBase ← getNormKernelSimpThms
  let st ← foldlMeta unfolds stBase fun s c => try s.addDeclToUnfold c catch _ => pure s
  let ctx ← Simp.mkContext (config := { decide := false, zeta := false, zetaDelta := false, beta := true })
    (simpTheorems := #[st]) (congrTheorems := ← getSimpCongrTheorems)
  simpGoalOnly g ctx

private def isStyleContrastGoal (e : Expr) : Bool :=
  (collectCompConsts e).any fun c =>
    c == `Qed.Style.coversAll || c == `Qed.Style.checkContrast || c == `Qed.Style.coversStyle ||
    c == `Qed.Style.missingTokens || c == `Qed.Style.contrastOk || c == `Qed.Style.darkComplete ||
    c == `Qed.findStylesContrastViolations || c == `Qed.checkStylesContrast

/-- Rewrite `App.styles` projections through non-exposed `mkAppCore`/`withStylesheets` wrappers
    so `Style.coversAll`/`Style.checkContrast` goals close via fast kernel `Eq.refl` instead of `cbv`. -/
@[noinline] private def tryElimAppStyles (g : MVarId) : MetaM (Option MVarId) := do
  let env ← getEnv; let tgt ← g.withContext do instantiateMVars (← g.getType)
  let addApps (cs acc : Array Name) := cs.foldl (init := acc) fun out c =>
    if out.contains c then out else match env.find? c with
      | some (.defnInfo d) => if d.type.getAppFn.isConstOf `Qed.App then out.push c else out | _ => out
  let app0 := addApps (collectCompConsts tgt) #[]
  let appUnfolds := app0.foldl (init := app0) fun out c =>
    match env.find? c with | some (.defnInfo d) => addApps (collectCompConsts d.value) out | _ => out
  let coreBases := #[`Qed.Internal.mkAppCore, `Qed.Internal.mkRoutedAppCore, `Qed.Internal.App.withDehydrateCore,
    `Qed.Internal.App.withFullDehydrate, `Qed.Internal.App.guardRehydrate, `Qed.Internal.App.guardRehydrateCore,
    `Qed.Internal.App.setInitAndUpdate, `Qed.Internal.App.setInitUpdateHydrate, `Qed.Internal.App.liftModel]
  let extra := coreBases.filterMap fun b => let nm := b.appendAfter "_styles"; if env.contains nm then some nm else none
  let st ← addSimpNamesWithEqns {} (appProjSimpNames env #["styles"] ++ extra ++ appUnfolds) (dsimpOnly := false) (withEqns := false)
  let ctx ← Simp.mkContext (config := { decide := false, zeta := false, zetaDelta := false, beta := true, iota := true, proj := true })
    (simpTheorems := #[st]) (congrTheorems := ← getSimpCongrTheorems)
  simpGoalOnly g ctx

/-- Close a ground goal quickly without blowing elaborator `maxRecDepth`.
    Returns `some true` if proved, `some false` if refuted via `cbv`, or `none` if undecided. -/
def tryCloseGroundKernelCore (g : MVarId) (check : Bool := true) : MetaM (Option Bool) := do
  if ← tryCloseTrivial g (reducibleOnly := true) then return some true
  let tgt0 ← g.withContext do instantiateMVars (← g.getType)
  if !tgt0.hasFVar && !tgt0.hasMVar && !tgt0.hasLevelMVar then
    let env ← getEnv; let isModule := env.header.isModule
    let mut gCur := g; let mut tgt := tgt0; let mut saved? : Option Meta.SavedState := none
    let runPre (step : MVarId → MetaM (Option MVarId)) (gC : MVarId) (sv? : Option Meta.SavedState) :
        MetaM (Option (MVarId × Expr × Option Meta.SavedState)) := do
      let sv' ← match sv? with | some _ => pure sv? | none => some <$> saveState
      match ← step gC with
      | none => return none
      | some g' => return some (g', ← g'.withContext do instantiateMVars (← g'.getType), sv')
    if isModule && (findReachableConstPair env tgt isPrivateCtorOpaqueConst).isSome then
      let some (g', t', sv') ← runPre tryElimPrivateCtors gCur saved? | return some true
      gCur := g'; tgt := t'; saved? := sv'
    if isModule && hasDirectConst tgt (· == `Qed.App.styles) then
      let some (g', t', sv') ← runPre tryElimAppStyles gCur saved? | return some true
      gCur := g'; tgt := t'; saved? := sv'
    let directNorm := (collectCompConsts tgt).any isKernelNormTarget
    let localUnfolds := if directNorm then #[] else collectLocalNormUnfolds env tgt
    if directNorm || !localUnfolds.isEmpty then
      let some (g', t', sv') ← runPre (tryNormKernelGround · localUnfolds) gCur saved? | return some true
      gCur := g'; tgt := t'; saved? := sv'
    let isHeavy := (findReachableConstPair env tgt isHeavyBitwiseLoop).isSome
    let mut triedCbv := false
    if !isHeavy && (findKernelBlowupCause env tgt (includeByteOps := !isStyleContrastGoal tgt) (minSlowStrBytes := 32) (minLenBytes := 64)).isSome then
      triedCbv := true
      match ← tryCloseGroundCbv gCur (allowHeavy := true) with
      | some true => return some true
      | some false =>
          if let some saved := saved? then restoreState saved
          return some false
      | none => pure ()
    let stillPriv := isModule && (hasDirectConst tgt isPrivateCtorOpaqueConst ||
      (findReachableConstPair env tgt isPrivateCtorOpaqueConst).isSome)
    let hasModOpaque := isModule && !stillPriv &&
      (findReachableConstPair env tgt isModuleOpaqueEvalConst isEvalRuntimeStepConst).isSome
    if let some pf ← withLCtx {} {} (buildGroundKernelProof (check || stillPriv || hasModOpaque) tgt) then gCur.assign pf; return some true
    if !triedCbv && !isHeavy then
      match ← tryCloseGroundCbv gCur (allowHeavy := true) with
      | some true => return some true
      | some false =>
          if let some saved := saved? then restoreState saved
          return some false
      | none => pure ()
    if let some saved := saved? then restoreState saved
  return none

def tryCloseGroundKernel (g : MVarId) (check : Bool := true) : MetaM Bool := do
  return (← tryCloseGroundKernelCore g check) == some true

private def throwGroundFailWithHint (fallback : String) (g : MVarId) : TacticM Unit := do
  let tgt ← g.withContext do instantiateMVars (← g.getType)
  if let some hint := formatOpaqueStdlibHint? (← getEnv) tgt then
    throwError hint
  throwError fallback

def elabQedCloseGround : Tactic := fun _ => do
  let g ← getMainGoal
  match ← tryCloseGroundKernelCore g (check := true) with
  | some true  => replaceMainGoal []
  | some false => throwError "ground proposition evaluated to `false`"
  | none       => throwGroundFailWithHint "qedCloseGround failed" g
def elabQedCloseGroundKernel : Tactic := fun _ => do
  let g ← getMainGoal
  match ← tryCloseGroundKernelCore g (check := false) with
  | some true  => replaceMainGoal []
  | some false => throwError "ground proposition evaluated to `false`"
  | none       => throwGroundFailWithHint "qedCloseGroundKernel failed" g
private def serverExampleFalseMsg : String := "Tactic `decide` proved that the proposition evaluated to `false`"
def elabQedCloseServerExample : Tactic := fun _ => do
  let g ← getMainGoal
  match ← tryCloseGroundKernelCore g (check := false) with
  | some true  => replaceMainGoal []
  | some false => throwError serverExampleFalseMsg
  | none       =>
      try evalTactic (← `(tactic| decide +kernel))
      catch ex =>
        let tgt ← g.withContext do instantiateMVars (← g.getType)
        if let some hint := formatOpaqueStdlibHint? (← getEnv) tgt then throwError hint
        throw ex
def elabQedDiagnoseServerExample : Tactic := fun _ => do
  let g ← getMainGoal
  let tgt ← g.withContext do instantiateMVars (← g.getType)
  if !tgt.hasFVar && !tgt.hasMVar && !tgt.hasLevelMVar then
    let env ← getEnv
    if (env.header.isModule && ((findReachableConstPair env tgt isPrivateCtorOpaqueConst).isSome ||
        (findReachableConstPair env tgt isModuleOpaqueEvalConst isEvalRuntimeStepConst).isSome)) ||
       (findKernelBlowupCause env tgt (includeByteOps := true) (minSlowStrBytes := 32) (minLenBytes := 64)).isSome then
      match ← tryCloseGroundCbv g (allowHeavy := true) with
      | some true  => replaceMainGoal []; return
      | some false => throwError serverExampleFalseMsg
      | none       => pure ()
  try evalTactic (← `(tactic| decide +kernel))
  catch ex =>
    if let some hint := formatOpaqueStdlibHint? (← getEnv) tgt then throwError hint
    throw ex

def tryCloseBasic (g : MVarId) (skipTarget : Expr → Bool := fun _ => false) (reducibleOnly : Bool := false) : MetaM Bool := do
  if ← tryCloseTrivial g skipTarget reducibleOnly then return true
  if ← tryDirectDecide g then return true
  tryDirectOmega g

def splitAndHypsGoal (g0 : MVarId) (existsOnly : Bool := false) (maxIters : Nat := 32) : MetaM (MVarId × Bool) := do
  let isMatchTy (t : Expr) := t.isAppOfArity ``Exists 2 || (!existsOnly && (t.isAppOfArity ``And 2 || t.isAppOfArity ``Qed.Lang.QedAndProp 2))
  let rec go (g : MVarId) (didSplit : Bool) : Nat → MetaM (MVarId × Bool)
    | 0 => pure (g, didSplit)
    | r + 1 => do
        let nextG? ← g.withContext <| findLCtxDecl? (includeLet := false) fun decl => do
          let tC := decl.type.consumeMData
          if isMatchTy tC || match tC.getAppFn with | .const c _ => !nonRefinedHeads.contains c | _ => true then
            tryRestoreM none Option.isSome do if isMatchTy (← whnf tC) then return ((← g.cases decl.fvarId)[0]?).map (·.mvarId) else return none
          else return none
        match nextG? with | some g' => go g' true r | none => pure (g, didSplit)
  go g0 false maxIters

def splitGoalAnds (g0 : MVarId) (maxIters : Nat := 64) : MetaM (List MVarId) := do
  let rec loop : Nat → List MVarId → MetaM (List MVarId)
    | 0, gs => return gs | _, [] => return []
    | fuel + 1, g :: rest => do
        let t := (← g.withContext (instantiateMVars (← g.getType))).consumeMData
        if t.isAppOfArity ``And 2 || t.isAppOfArity ``Qed.Lang.QedAndProp 2 then
          if let some [g1, g2] ← tryApplyConst g ``And.intro then return ← loop fuel (g1 :: g2 :: rest)
        return g :: (← loop fuel rest)
  loop maxIters [g0]

@[noinline] private def tryGrindGoal (g : MVarId) : TacticM Bool := do
  let saved ← getGoals; setGoals [g]
  let ok ← tryTac (requireClosed := true) (Qed.Lang.runPQTactic `(tactic| grind))
  setGoals saved; return ok

structure CloseFallbackConfig where
  skipTarget : Expr → Bool := fun _ => false
  trySimpStarOmega : Bool := false
  simpAllCfg : Simp.Config := { zetaDelta := false }
  deepExtraSimpAll : Array Name := #[]

@[noinline] def closeWithFallback (g : MVarId) (cfg : CloseFallbackConfig := {}) : TacticM Bool := do
  if cfg.trySimpStarOmega then
    if ← tryRestoreM false id do
      let stWithHyps ← g.withContext do
        let hyps ← collectLCtxDecls (includeLet := false) fun d => do if ← isPropSafe d.type then pure (some (d.fvarId, d.toExpr)) else pure none
        foldlMeta hyps (← getSimpTheorems) fun st (fv, e) => try st.add (.fvar fv) #[] e catch _ => pure st
      match ← simpGoalOnly g (← mkSimpCtx cfg.simpAllCfg #[stWithHyps]) with | none => return true | some g' => tryDirectOmega g'
    then return true
  if ← tryRestoreM false id do
    match ← trySimpAll g (← mkSimpCtxWithBase #[] cfg.simpAllCfg) with
    | none => return true | some g' => tryCloseBasic g' cfg.skipTarget
  then return true
  if ← tryCloseNonlinear g then return true
  if ← tryRestoreM false id do
    let deepCtx ← mkSimpCtxWithBase cfg.deepExtraSimpAll (withEqns := true); let sp := #[← Simp.getSimprocs]
    let some g1 ← trySimpAll g deepCtx sp | return true
    let gs ← splitGoalsWith trySplitAny (trySimpAll · deepCtx sp) 16 [g1]
    closeAllGoals (fun sg => do if ← tryDirectOmega sg then pure true else if ← tryDirectDecide sg then pure true else tryReflGoal sg) gs
  then return true
  tryGrindGoal g

@[noinline] def solveWithUnfolds (unfoldNames extraSimpNames : Array Name) (simprocNames : Array Name := #[])
    (simpCfg : Simp.Config := { zetaDelta := true }) (harvestFacts : Bool := false)
    (scanLCtxValues : Bool := true) (clearErrorsOnFail : Bool := false) : TacticM Bool := do
  let sp ← getCachedSimprocs simprocNames
  let unfoldCtx? ← if unfoldNames.isEmpty then pure none else some <$> mkDynamicSimpCtx unfoldNames none simpCfg true
  let allCtx ← mkDynamicSimpCtx (unfoldNames ++ extraSimpNames) none simpCfg
  let extraCtx ← mkDynamicSimpCtx extraSimpNames none simpCfg
  let simplify (g0 : MVarId) (withFacts : Bool) : MetaM (Option MVarId) := do
    let (_, g1) ← g0.intros
    let g2 ← match unfoldCtx? with
      | none => pure g1
      | some uCtx =>
          let some g' ← simpGoalAllHyps g1 uCtx #[] true | return none
          pure g'
    let g2 ← if !withFacts then pure g2 else do pure (← collectAndAssertFacts g2 "_dbFact" { scanLCtx := true, scanLCtxValues, includeFin := true }).1
    let some g3 ← simpGoalAllHyps g2 allCtx sp | return none
    trySimpAll (← splitAndHypsGoal g3).1 extraCtx sp
  let runPass (close : Bool) : TacticM Unit := forEachGoal fun g => do
    let some g' ← simplify g (close && harvestFacts) | setGoals []
    if !close then setGoals [g']
    else if ← tryCloseBasic g' then setGoals []
    else if ← tryGrindGoal g' then setGoals []
    else setGoals [g']
  if ← tryRestoreM false id (do runPass true; return (← getGoals).isEmpty) then return true
  if !clearErrorsOnFail then try runPass false catch _ => pure ()
  return false

private def boundaryLemmaGroups : Array (Name × Array Name) := #[
  (``Array.size, #[``Array.size_push, ``Array.size_modify, ``Array.size_set, ``Array.size_pop, ``Array.size_map, ``Array.size_append, ``Array.size_eraseIdx, ``Array.size_reverse, ``Array.size_extract, ``Array.size_swap, ``Array.size_mergeSort,
    ``Qed.qedSortKey_array_size, ``Qed.qedSortDescKey_array_size, ``Qed.qedSortCmp_array_size, ``Qed.qedSortDescCmp_array_size]),
  (``Array.sumBy, #[``Array.sumBy_empty, ``Array.sumBy_push, ``Array.sumBy_append, ``Array.sumBy_map, ``Array.sumBy_reverse, ``Array.sumBy_mergeSort, ``Qed.sumBy_qedSortKey]),
  (``Array.sumByInt, #[``Array.sumByInt_empty, ``Array.sumByInt_push, ``Array.sumByInt_append, ``Array.sumByInt_map, ``Array.sumByInt_reverse, ``Array.sumByInt_mergeSort, ``Qed.sumByInt_qedSortKey]),
  (``Array.countWhere, #[``Array.countWhere_empty, ``Array.countWhere_push, ``Array.countWhere_append, ``Array.countWhere_reverse, ``Array.countWhere_mergeSort, ``Qed.countWhere_qedSortKey]),
  (``Array.uniqueBy, #[``Array.uniqueBy_empty, ``Array.uniqueBy_push_iff]),
  (``Array.isSortedBy, #[``Array.isSortedBy_empty, ``Array.isSortedBy_singleton, ``Array.isSortedBy_push_iff]),
  (``Qed.qedIsSortedKey, #[``Qed.qedIsSortedKey_sortKey, ``Qed.qedIsSortedKey_array_empty, ``Qed.qedIsSortedKey_array_singleton, ``Qed.qedIsSortedKey_array_push_iff, ``Qed.qedIsSortedKey_list_nil, ``Qed.qedIsSortedKey_list_singleton]),
  (``Qed.qedIsSortedDescKey, #[``Qed.qedIsSortedDescKey_sortDescKey]),
  (``List.length, #[``List.length_cons, ``List.length_append, ``List.length_map,
    ``Qed.qedSortKey_list_length, ``Qed.qedSortDescKey_list_length, ``Qed.qedSortCmp_list_length, ``Qed.qedSortDescCmp_list_length]),
  (``Qed.Lang.QedSeqLit.ofList, #[``Qed.Lang.QedSeqLit.ofList_array, ``Qed.Lang.QedSeqLit.ofList_list]),
  (``Qed.Lang.QedMem.mem, #[``Qed.Lang.QedMem.mem_array, ``Qed.Lang.QedMem.mem_list, ``Qed.Lang.QedMem.mem_string, ``Array.contains_iff_mem, ``List.contains_iff_mem]),
  (``Qed.Lang.QedMemProp.memProp, #[``Qed.Lang.QedMemProp.memProp_array, ``Qed.Lang.QedMemProp.memProp_list, ``Qed.Lang.QedMemProp.memProp_string]),
  (``Qed.Lang.QedAndProp, #[``Qed.Lang.not_qedAndProp]), (``Qed.Lang.QedOrProp, #[``Qed.Lang.not_qedOrProp])]

def relevantBoundaryLemmas (cs : Std.HashSet Name) : Array Name :=
  boundaryLemmaGroups.foldl (init := #[``Qed.Lang.QedVal.val_id]) fun acc (k, ns) => if cs.contains k then acc ++ ns else acc
def collectTriggered (env : Environment) (cs : Std.HashSet Name) (init : Array Name) (groups : Array (Array Name × Array Name)) : Array Name :=
  groups.foldl (init := init) fun acc (triggers, lemmas) => if triggers.any cs.contains then acc ++ lemmas.filter env.contains else acc
def relevantAppLemmas (env : Environment) (cs : Std.HashSet Name) : Array Name :=
  collectTriggered env cs #[``InvTarget.proj_id, ``InvTarget.proj_fst] #[
    (appWrapperBases ++ #[`Qed.App.init, `Qed.App.update], appProjSimpNames env #["init", "update"] ++
      #[`Qed.Query.boot, `Qed.Query.wrap, `Qed.Resource.query, `Qed.Resource.rpcQuery, `Qed.Subscription.boot, `Qed.Subscription.wrap, `Qed.Subscription.boot_state_eq]),
    (#[`Qed.Cached.activate, `Qed.Cached.all, `Qed.Cached.markRefetch, `Qed.Cached.invalidateAll],
     #[`Qed.Cached.activate, `Qed.Cached.all_empty, `Qed.Cached.all_markRefetch, `Qed.Cached.all_invalidateAll])]

@[noinline] def runUnfoldPresent (extra : Array Term) (skip : Array Name := #[]) : TacticM Unit := do
  let g :: _ ← getGoals | return
  let cs ← collectGoalConsts g true
  let fixedL := (← namesToSimpLemmas (relevantAppLemmas (← getEnv) cs ++ relevantBoundaryLemmas cs)) ++ (← termsToSimpLemmas extra)
  Qed.qedUnfoldHelperLoop 12 (fun env n => if skip.contains n || !Qed.qedIsHelper env n then return false else return (← getProjectionFnInfo? n).isNone)
    fixedL (includeLCtx := true) (useSimpAll := true)

@[noinline] private def tryCloseAutoAtom (g : MVarId) : MetaM Bool := do
  if ← tryCloseTrivial g (reducibleOnly := true) then return true
  if ← tryRestoreM false id (g.contradictionCore {}) then return true
  if ← tryCloseBasic g then return true
  if ← tryCloseNonlinear g then return true
  tryRestoreM false id g.assumptionCore

@[noinline] private def runAutoClose : TacticM Unit := do
  let g ← getMainGoal
  if ← tryCloseAutoAtom g then replaceMainGoal []; return
  let ok ← tryRestoreM false id do
    let gs ← splitGoalAnds g
    let rec go : List MVarId → TacticM Bool
      | [] => pure true
      | sg :: rest => do
          if ← tryCloseAutoAtom sg then go rest
          else if ← tryGrindGoal sg then go rest
          else pure false
    go gs
  if ok then replaceMainGoal [] else throwError "qedAutoClose failed"

def elabQedUnfoldPresent : Tactic := fun stx => match stx with
  | `(tactic| qedUnfoldPresent [ $extra,* ]) => runUnfoldPresent extra.getElems
  | _ => throwUnsupportedSyntax
def elabQedFastClose : Tactic := fun _ => do
  if ← tryCloseTrivial (← getMainGoal) (reducibleOnly := true) then replaceMainGoal [] else throwError "qedFastClose: not trivially closed"
def elabQedAutoClose : Tactic := fun _ => runAutoClose

structure ParsedBlindTarget where
  paramId : Ident
  fields  : Array Ident

def parseBlindTarget (stx : Syntax) (includeGot : Bool := true) : Command.CommandElabM ParsedBlindTarget := do
  let rawId : Ident := ⟨stx.getArg 0⟩; let optBraces := stx.getArg 1
  if optBraces.getNumArgs == 3 then return { paramId := rawId, fields := (optBraces.getArg 1).getSepArgs.map (⟨·⟩) }
  match rawId.getId.eraseMacroScopes with
  | .str .anonymous _ => return { paramId := rawId, fields := #[] }
  | .str (.str .anonymous p) f => return { paramId := mkIdentFrom rawId (Name.mkSimple p), fields := #[mkIdentFrom rawId (Name.mkSimple f)] }
  | _ => throwErrorAt rawId s!"`blindTo` expects `<param>`, `<param>.<field>`, or `<param>.\{f1, f2}`{if includeGot then s!", got `{rawId.getId}`" else ""}"

def fmtBlindTarget (t : ParsedBlindTarget) : String :=
  if t.fields.isEmpty then t.paramId.getId.toString
  else if t.fields.size == 1 then s!"{t.paramId.getId}.{t.fields[0]!.getId}"
  else s!"{t.paramId.getId}.\{" ++ String.intercalate ", " (t.fields.toList.map (·.getId.toString)) ++ "}"

@[noinline] def buildBlindToArgs (targets : Array ParsedBlindTarget) (validParamNames : Array Name)
    (binderIds : Array Ident) (binderTys : Array Term) (fnErrCtx? : Option String := none) :
    Command.CommandElabM (Array (Ident × Option Term) × Array Term × Array Term) := do
  let paramBlinds ← Qed.Lang.foldlCmd targets (#[] : Array (Name × Bool × Array Ident)) fun paramBlinds t => do
    let pn := t.paramId.getId.eraseMacroScopes
    unless validParamNames.contains pn do
      match fnErrCtx? with
      | some fnStr => throwErrorAt t.paramId s!"unknown parameter `{pn}` in `blindTo` of `{fnStr}`"
      | none => throwErrorAt t.paramId s!"unknown parameter `{pn}` in `blindTo`{Qed.Diag.didYouMean pn.toString (validParamNames.toList.map toString)}"
    if let some pos := paramBlinds.findIdx? (·.1 == pn) then
      let (_, whole, flds) := paramBlinds[pos]!
      let whole' := whole || t.fields.isEmpty
      let flds' := if whole' then #[] else t.fields.foldl (fun acc f => if acc.any (·.getId.eraseMacroScopes == f.getId.eraseMacroScopes) then acc else acc.push f) flds
      return paramBlinds.set! pos (pn, whole', flds')
    else return paramBlinds.push (pn, t.fields.isEmpty, t.fields)
  Qed.Lang.runPQ <| Qed.Lang.foldlPQ (binderIds.zip binderTys) (#[], #[], #[]) fun (freshVars, lhsArgs, rhsArgs) (bId, bTy) => do
    let bn := bId.getId.eraseMacroScopes; let rhsArgs := rhsArgs.push ⟨bId.raw⟩
    match paramBlinds.find? (·.1 == bn) with
    | none => return (freshVars, lhsArgs.push ⟨bId.raw⟩, rhsArgs)
    | some (_, true, _) => let fv := mkIdent (Name.mkSimple s!"_qed_blind_{bn}"); return (freshVars.push (fv, some bTy), lhsArgs.push ⟨fv.raw⟩, rhsArgs)
    | some (_, false, flds) =>
        let (freshVars, updIds, updVals) := flds.foldl (init := (freshVars, #[], #[])) fun (fvA, uI, uV) f =>
          let fv := mkIdent (Name.mkSimple s!"_qed_blind_{bn}_{f.getId.eraseMacroScopes}"); (fvA.push (fv, none), uI.push f, uV.push ⟨fv.raw⟩)
        return (freshVars, lhsArgs.push (← `({ $bId with $[$updIds:ident := $updVals:term],* })), rhsArgs)

@[noinline] def mkBlindToEqProp (freshVars : Array (Ident × Option Term)) (lhsCall rhsCall : Term) : Command.CommandElabM Term :=
  Qed.Lang.runPQ do
    Qed.Lang.foldrPQ freshVars (← `($lhsCall = $rhsCall)) fun (fv, ty?) acc => match ty? with
      | some ty => `(∀ ($fv:ident : $ty), $acc) | none => `(∀ $fv:ident, $acc)

private def staticInvNormNames : Array Name := #[
  `Qed.Lang.QedVal.val_id, `Qed.Lang.QedSeqLit.ofList_array, `Qed.Lang.QedSeqLit.ofList_list,
  `Qed.Lang.QedMemProp.memProp_array, `Qed.Lang.QedMemProp.memProp_list, ``Array.mem_def,
  ``Bool.and_eq_true, ``Bool.or_eq_true, ``Bool.not_eq_true', ``Bool.not_eq_false',
  ``decide_eq_true_eq, ``decide_eq_false_iff_not, ``beq_iff_eq, ``bne_iff_ne]

@[noinline] def lowerStaticInvExpr (aliases : Array (String × Term)) (stx : Syntax) : Elab.Command.CommandElabM Term := do
  let hooks : Qed.Lang.LowerHooks (ReaderT (Array String) Elab.Command.CommandElabM) :=
    { Qed.Lang.LowerHooks.mkDefault (fun ref msg => throwErrorAt ref msg) with
      withLocals := fun names => withReader (· ++ names)
      lowerType := fun t => Elab.liftMacroM (return (← Qed.Lang.lowerQedType t false).1)
      lowerPat := fun p => Elab.liftMacroM (Qed.Lang.lowerQedPat p)
      lowerIdent := fun ref id mode => do
        let locals ← read
        match id.getId.eraseMacroScopes.components with
        | [] => pure ⟨id.raw⟩
        | root :: rest =>
            let rs := root.toString
            if locals.contains rs then pure ⟨id.raw⟩
            else if let some (_, tgt) := aliases.find? (·.1 == rs) then Qed.Lang.runPureQuot (Qed.Lang.foldProjTermsPure ref tgt rest)
            else if !rest.isEmpty then pure ⟨id.raw⟩
            else match rs with
              | "true" => if mode == .propInv then `(True) else `(true)
              | "false" => if mode == .propInv then `(False) else `(false)
              | "none" => `(Option.none)
              | _ => pure ⟨id.raw⟩ }
  (Qed.Lang.lowerQedExpr hooks .propInv stx).run #[]

@[noinline] def qedIsUserDefOrParse (env : Environment) (n : Name) : MetaM Bool := do
  if Qed.Diag.isToolchainRoot (Qed.Diag.modRootOf env n n) (includeQed := true) then return false
  let some (.defnInfo d) := env.find? n | return false
  if d.type.isConstOf `Qed.Style then return false
  if (← getProjectionFnInfo? n).isSome then return false
  let userN := privateToUserName n
  if !Qed.qedLooksGenerated userN then return true
  match userN with
  | .str _ "parse" | .str _ "parse?" => return true
  | _ => return false

@[noinline] private def collectUserUnfolds (g : MVarId) (extraUnfolds : Array Name) (allowUserUnfold : Bool) : MetaM (Array Name) := do
  if !allowUserUnfold then return extraUnfolds
  let env ← getEnv
  let cs ← collectGoalConsts g true
  cs.foldM (init := extraUnfolds) fun acc n => do
    if acc.contains n then return acc
    if ← qedIsUserDefOrParse env n then return acc.push n else return acc

@[noinline] private def dsimpUnfolds (g : MVarId) (names : Array Name) : MetaM (Option MVarId) := do
  let dCtx ← mkDynamicSimpCtx (names ++ #[``Qed.Lang.QedVal.val, ``id]) (some ("propCodecDsimp", optCodecSimpNames)) { zetaDelta := false } (dsimpOnly := true)
  simpGoalAllHyps g dCtx #[] true

@[noinline] private def closeLeafWithCtx (simpCtx : Simp.Context) (g : MVarId) : MetaM Bool :=
  tryRestoreMeta false id do
    if ← tryCloseAutoAtom g then return true
    closeAllGoals (fun sg => do
      if ← tryCloseAutoAtom sg then return true
      match ← trySimpAll sg simpCtx with
      | none => return true
      | some sg' => tryCloseAutoAtom sg') (← splitGoalAnds g)

@[noinline] private def simpRoundWithUnfolds (g : MVarId) (uNames : Array Name) : MetaM (Option (MVarId × Simp.Context)) := do
  let some gD ← dsimpUnfolds g uNames | return none
  let ctx ← mkDynamicSimpCtx uNames (some ("codecField", codecAndFieldSimpNames)) { zetaDelta := false }
  let some gSimp ← simpGoalAllHyps gD ctx | return none
  let some gSimp ← dsimpUnfolds gSimp uNames | return none
  let (gSimp, _) ← splitAndHypsGoal gSimp
  return some (gSimp, ctx)

/-- Shared pure-`MetaM` proof engine for `Field.make`, auto-`Field` returns, `fn` codec round-trips,
    and top-level `invariant`s. Unfolds user helpers + `*.parse`/`*.parse?`, harvests `Field.ok` facts,
    rewrites with `codecAndFieldSimpNames`, and splits `if`/`dite`/`match` branches. -/
@[noinline] def closePropGoalCore (g0 : MVarId) (extraUnfolds : Array Name := #[]) (allowUserUnfold : Bool := true) : MetaM (List MVarId) := do
  let (_, g1) ← g0.intros
  if ← tryCloseAutoAtom g1 then return []
  let factCfg : FactScanConfig := { scanLCtx := true, scanLCtxValues := true, includeFin := true, rounds := 2 }
  let (gInit, _) ← collectAndAssertFacts g1 "_qedFact" factCfg
  let some gInit ← dsimpUnfolds gInit extraUnfolds | return []
  let (gInit, _) ← splitAndHypsGoal gInit
  if ← tryCloseAutoAtom gInit then return []
  let mut cur := gInit
  let mut allUnfolds := extraUnfolds
  let mut curCtx? : Option Simp.Context := none
  for _ in [:4] do
    let uNames ← collectUserUnfolds cur allUnfolds allowUserUnfold
    let some (gSimp, ctx) ← simpRoundWithUnfolds cur uNames | return []
    curCtx? := some ctx
    if ← tryCloseAutoAtom gSimp then return []
    let prevTgt ← cur.withContext do instantiateMVars (← cur.getType)
    let nextTgt ← gSimp.withContext do instantiateMVars (← gSimp.getType)
    let grew := uNames.size > allUnfolds.size
    allUnfolds := uNames; cur := gSimp
    if !grew && prevTgt == nextTgt then break
  let cs ← collectGoalConsts cur true
  if cs.contains `Qed.Field.parse || cs.contains `Qed.Field.parse? then
    allUnfolds := allUnfolds ++ (#[`Qed.Field.parse, `Qed.Field.parse?]).filter cs.contains
    let some (gP, ctx) ← simpRoundWithUnfolds cur allUnfolds | return []
    curCtx? := some ctx
    if ← tryCloseAutoAtom gP then return []
    cur := gP
  let curCtx ← match curCtx? with
    | some c => pure c
    | none => mkDynamicSimpCtx allUnfolds (some ("codecField", codecAndFieldSimpNames)) { zetaDelta := false }
  if ← closeLeafWithCtx curCtx cur then return []
  let splitGs ← splitGoalsWith trySplitTarget (fun sg => do
    let (sg1, _) ← splitAndHypsGoal sg
    simpGoalAllHyps sg1 curCtx) 16 [cur]
  filterUnsolvedM (fun sg => do
    if ← closeLeafWithCtx curCtx sg then return true
    tryRestoreMeta false id do
      let uNames ← collectUserUnfolds sg allUnfolds allowUserUnfold
      let (sgF, _) ← collectAndAssertFacts sg "_qedFact" factCfg
      match ← simpRoundWithUnfolds sgF uNames with
      | none => return true
      | some (sg2, branchCtx) => closeLeafWithCtx branchCtx sg2) splitGs

@[noinline] def closePropGoalTactic (g0 : MVarId) (extraUnfolds : Array Name := #[]) (allowUserUnfold : Bool := true) : TacticM (List MVarId) := do
  let rem ← closePropGoalCore g0 extraUnfolds allowUserUnfold
  if rem.isEmpty then return []
  rem.filterM fun sg => return !(← tryGrindGoal sg)

@[noinline] private def closePropGoalTerm (g0 : MVarId) (extraUnfolds : Array Name := #[]) (allowUserUnfold : Bool := true) : TermElabM Bool := do
  let saved ← saveState
  let rem ← closePropGoalCore g0 extraUnfolds allowUserUnfold
  if rem.isEmpty then return true
  for sg in rem do
    let ok ← try
      let left ← Tactic.run sg do
        let g :: _ ← getGoals | return
        if ← tryGrindGoal g then replaceMainGoal []
      pure left.isEmpty
    catch _ => pure false
    unless ok do restoreState saved; return false
  return true

@[noinline] def elabQedProveField : Tactic := fun stx => do
  let extra ← if (stx.getArg 1).getNumArgs == 1 then
      let validId : Ident := ⟨(stx.getArg 1).getArg 0⟩
      try pure #[← resolveGlobalConstNoOverload validId] catch _ => pure #[]
    else pure #[]
  let g :: rest ← getGoals | return
  let saved ← saveState
  let rem ← closePropGoalTactic g extra (allowUserUnfold := true)
  if rem.isEmpty then setGoals rest else restoreState saved

@[noinline] def elabQedAutoField : Term.TermElab := fun stx expectedType? => do
  let valStx : Term := ⟨stx.getArg 1⟩
  let some expTy0 := expectedType? | return ← Term.elabTerm valStx none
  let expTy ← instantiateMVars expTy0
  Term.tryPostponeIfMVar expTy
  let expTy ← instantiateMVars expTy
  if expTy.getAppFn.isMVar then return ← Term.elabTermEnsuringType valStx (some expTy)
  let expWhnf ← whnf expTy
  unless expWhnf.isAppOfArity `Qed.Field 2 do return ← Term.elabTermEnsuringType valStx (some expTy)
  let saved ← saveState; let preMsgs := Qed.Diag.msgLogSize (← Core.getMessageLog)
  let direct? ← try
    let e ← Term.withoutErrToSorry <| Term.elabTermEnsuringType valStx (some expTy)
    Term.synthesizeSyntheticMVarsNoPostponing
    let e ← instantiateMVars e
    pure (if Qed.Diag.msgLogSize (← Core.getMessageLog) == preMsgs && !e.hasMVar then some e else none)
  catch _ => pure none
  if let some direct := direct? then return direct
  restoreState saved
  let (innerTy, predFn) := (expWhnf.getAppArgs[0]!, expWhnf.getAppArgs[1]!)
  let valExpr ← Term.elabTermEnsuringType valStx (some innerTy)
  Term.synthesizeSyntheticMVarsNoPostponing
  let valExpr ← instantiateMVars valExpr
  let goalProp := (mkApp predFn valExpr).headBeta
  let predHead := match predFn.getAppFn.constName? with | some c => #[c] | none => #[]
  let mvar ← Meta.mkFreshExprMVar goalProp
  let savedPf ← saveState; let savedLog ← Core.getMessageLog; Core.resetMessageLog
  let ok ← try closePropGoalTerm mvar.mvarId! predHead true catch _ => pure false
  let hasErr := (← Core.getMessageLog).hasErrors
  Core.setMessageLog savedLog
  if ok && !hasErr then
    let prf ← instantiateMVars mvar
    if !prf.hasMVar then
      return ← mkAppOptM `Qed.Field.mk #[some innerTy, some predFn, some valExpr, some prf]
  restoreState savedPf
  let dispProp ← match predFn.getAppFn.constName? with
    | some (.str _ "Valid") => pure ((← unfoldDefinition? goalProp).getD goalProp)
    | _ => pure goalProp
  let fieldNm := match expTy.getAppFn.constName? with | some c => c.toString | none => "Field"
  throwErrorAt stx m!"Field constraint `{← Qed.Diag.ppQedExpr dispProp}` failed for `{← Qed.Diag.ppQedExpr valExpr}`.\n\n\
    Hint: Guard this value with `if ...:`, refine the input with a `field`, or supply an explicit proof via `{fieldNm}.make(val, qedRaw%(by ...))`."

private def isSimplePathTerm (stx : Syntax) (fuel : Nat := 32) : Bool :=
  match fuel with
  | 0 => false
  | fuel + 1 =>
      if stx.isIdent then true
      else match stx.getKind with
        | ``Lean.Parser.Term.proj => stx.getNumArgs ≥ 1 && isSimplePathTerm (stx.getArg 0) fuel
        | ``Lean.Parser.Term.paren => stx.getNumArgs ≥ 2 && isSimplePathTerm (stx.getArg 1) fuel
        | _ => false

@[noinline] def elabQedRecUpd : Term.TermElab := fun stx expectedType? => do
  let `(qedRecUpd($baseStx with [$[$fIds:ident],*][$[$fVals:term],*])) := stx | throwUnsupportedSyntax
  let fallback : Term.TermElabM Expr := do
    let updStx ← `({ $baseStx with $[$fIds:ident := $fVals:term],* })
    Term.elabTerm updStx expectedType?
  let structTy? : Option Expr ← do
    if let some expTy0 := expectedType? then
      let expTy ← instantiateMVars expTy0
      if !expTy.getAppFn.isMVar then pure (some expTy) else pure none
    else pure none
  let structTy? ← match structTy? with
    | some ty => pure (some ty)
    | none =>
        let saved ← saveState
        let ty? ← try
          let baseE ← Term.withoutErrToSorry <| Term.elabTerm baseStx none
          let ty ← instantiateMVars (← Meta.inferType baseE)
          pure (if ty.hasMVar then none else some ty)
        catch _ => pure none
        restoreState saved
        pure ty?
  let some structTy := structTy? | return ← fallback
  let env ← getEnv
  let structWhnf ← whnf structTy
  let .const structNm _ := structWhnf.getAppFn | return ← fallback
  unless isStructure env structNm && env.contains (structNm ++ `_inv) do return ← fallback
  let allFields := getStructureFields env structNm
  let updMap : Std.HashMap Name Term := (fIds.zip fVals).foldl (init := {}) fun m (fid, fv) => m.insert fid.getId.eraseMacroScopes fv
  unless fIds.all fun fid => allFields.contains fid.getId.eraseMacroScopes do return ← fallback
  let buildRec (baseRef : Term) : Term.TermElabM Term := do
    let inits ← allFields.foldlM (init := (#[] : Array (TSyntax ``Lean.Parser.Term.structInstField))) fun acc fnm => do
      if fnm == `_inv then
        match updMap[fnm]? with
        | some fv => return acc.push (← `(Lean.Parser.Term.structInstField| $(mkIdent fnm):ident := $fv))
        | none => return acc
      else
        let fid := mkIdent fnm
        let rhs ← match updMap[fnm]? with
          | some fv => pure fv
          | none => `(($baseRef).$fid:ident)
        return acc.push (← `(Lean.Parser.Term.structInstField| $fid:ident := $rhs))
    `({ $[$inits:structInstField],* })
  let termStx ← if isSimplePathTerm baseStx.raw then buildRec baseStx else MonadQuotation.withFreshMacroScope do
    let baseId := mkIdent `_qedBase
    let recStx ← buildRec baseId
    `(let $baseId:ident := $baseStx; $recStx)
  Term.elabTermEnsuringType termStx (some structTy)

@[noinline] private def elabQedArrOrDictAt (stx : Syntax) (arrStx idxStx : Term) (valStx? : Option Term) (expectedType? : Option Expr) : Term.TermElabM Expr := do
  let arrExpr ← Term.elabTerm arrStx none; Term.synthesizeSyntheticMVarsNoPostponing
  let arrExpr ← instantiateMVars arrExpr; let arrTy ← whnf (← inferType arrExpr)
  let finish (res : Expr) : Term.TermElabM Expr := match expectedType? with | some exp => Term.ensureHasType exp res | none => pure res
  if arrTy.isAppOfArity `Qed.Dict 2 then
    let keyExpr ← Term.elabTermEnsuringType idxStx (some arrTy.getAppArgs[0]!)
    match valStx? with
    | none => return ← finish (← mkAppM `Qed.Dict.get #[arrExpr, keyExpr])
    | some v =>
        let valExpr ← Term.elabTermEnsuringType (← `(qedAutoField($v))) (some arrTy.getAppArgs[1]!)
        return ← finish (← mkAppM `Qed.Dict.set #[arrExpr, keyExpr, valExpr])
  unless arrTy.isAppOfArity ``Array 1 do
    throwErrorAt arrStx m!"expected an array (`T[]`) or dictionary (`\{K: V}`) for {if valStx?.isSome then "indexed assignment" else "indexing"}, got `{← ppExpr arrTy}`"
  let elemTy := arrTy.getAppArgs[0]!
  let idxExpr ← Term.elabTermEnsuringType idxStx (some (mkConst ``Nat))
  let valExpr? ← valStx?.mapM fun v => do Term.elabTermEnsuringType (← `(qedAutoField($v))) (some elemTy)
  Term.synthesizeSyntheticMVarsNoPostponing
  let (arrExpr, idxExpr, valExpr?) := (← instantiateMVars arrExpr, ← instantiateMVars idxExpr, ← valExpr?.mapM instantiateMVars)
  let goalProp ← mkAppM ``LT.lt #[idxExpr, ← mkAppM ``Array.size #[arrExpr]]
  let mvar ← Meta.mkFreshExprMVar goalProp
  let savedPf ← saveState; let savedLog ← Core.getMessageLog; Core.resetMessageLog
  let fastOk ← try
    let left ← Tactic.run mvar.mvarId! do
      evalTactic (← `(tactic| first | get_elem_tactic | (simp (config := { zetaDelta := true }) only [Array.size_set, Array.size_push, Array.size_mk, List.length_cons, List.length_nil] <;> omega)))
    pure (left.isEmpty && !(← Core.getMessageLog).hasErrors)
  catch _ => pure false
  let ok ← if fastOk then pure true else do
    restoreState savedPf; Core.resetMessageLog
    let ok2 ← try closePropGoalTerm mvar.mvarId! #[``Array.size_set, ``Array.size_push] true catch _ => pure false
    pure (ok2 && !(← Core.getMessageLog).hasErrors)
  Core.setMessageLog savedLog
  let prf ← if ok then
      let p ← instantiateMVars mvar
      if !p.hasMVar then pure p else do restoreState savedPf; throwErrorAt stx m!"Array index `{← Qed.Diag.ppQedExpr idxExpr}` could be out of bounds for `{← Qed.Diag.ppQedExpr arrExpr}`"
    else
      restoreState savedPf
      let (pArr, pIdx) := (← Qed.Diag.ppQedExpr arrExpr, ← Qed.Diag.ppQedExpr idxExpr)
      throwErrorAt stx m!"Array index `{pIdx}` could be out of bounds for `{pArr}`:\n  • must satisfy:  {pIdx} < {pArr}.size\n\nHint: Guard this access with `if {pIdx} < {pArr}.size:`."
  match valExpr? with
  | none => finish (← mkAppOptM ``Array.getInternal #[some elemTy, some arrExpr, some idxExpr, some prf])
  | some v => finish (← mkAppOptM ``Array.set #[some elemTy, some arrExpr, some idxExpr, some v, some prf])

@[noinline] def elabQedGetAt : Term.TermElab := fun stx => elabQedArrOrDictAt stx ⟨stx.getArg 1⟩ ⟨stx.getArg 3⟩ none
@[noinline] def elabQedSetAt : Term.TermElab := fun stx => elabQedArrOrDictAt stx ⟨stx.getArg 1⟩ ⟨stx.getArg 3⟩ (some ⟨stx.getArg 5⟩)

@[noinline] def elabQedLength : Term.TermElab := fun stx expectedType? => withRef stx do
  if (stx.getArg 2).getNumArgs == 2 then
    let fullId : Ident := ⟨(stx.getArg 2).getArg 1⟩; let lctx ← getLCtx
    let isLocal := match fullId.getId.eraseMacroScopes.components.head? with | some r => (lctx.findFromUserName? r).isSome | none => false
    if !isLocal then if !(← resolveGlobalName fullId.getId).isEmpty then return ← Term.elabTerm fullId expectedType?
  let objStx : Term := ⟨stx.getArg 1⟩; let e ← Term.elabTerm objStx none
  let mut ty ← whnf (← instantiateMVars (← inferType e))
  if ty.isMVar then
    if objStx.raw.getKind != ``Qed.Lang.qedSeqLitStx then Term.tryPostpone
    Term.synthesizeSyntheticMVarsUsingDefault; ty ← whnf (← instantiateMVars (← inferType e))
  let finish (r : Expr) := match expectedType? with | some exp => Term.ensureHasType exp r | none => pure r
  let dispatch (v vty : Expr) : Term.TermElabM (Option Expr) := do
    if vty.isAppOfArity ``Array 1 then some <$> mkAppM ``Array.size #[v]
    else if vty.isConstOf ``ByteArray then some <$> mkAppM ``ByteArray.size #[v]
    else if vty.isAppOfArity `Qed.Dict 2 then some <$> mkAppM `Qed.Dict.size #[v]
    else if vty.isAppOfArity `Qed.Vector 1 then some <$> mkAppM ``Array.size #[← mkAppM `Qed.Vector.data #[v]]
    else if vty.isConstOf ``String then some <$> mkAppM ``String.length #[v]
    else if vty.isAppOfArity ``List 1 then some <$> mkAppM ``List.length #[v] else pure none
  if let some r ← dispatch e ty then return ← finish r
  if ty.isAppOfArity `Qed.Field 2 then
    if let some r ← dispatch (← mkAppM `Qed.Field.val #[e]) (← whnf ty.getAppArgs[0]!) then return ← finish r
  Term.elabTerm (← `(($objStx).length)) expectedType?

@[noinline] private def closeStaticInvSubgoal (unfolds : Array Name) (allowUserUnfold : Bool) (g : MVarId) : TermElabM Bool := do
  if ← tryCloseGroundKernel g (check := true) then return true
  if ← tryCloseBasic g then return true
  let (_, g1) ← g.intros
  if ← tryCloseGroundKernel g1 (check := true) then return true
  if ← tryCloseBasic g1 then return true
  let saved ← saveState
  let ctx ← mkDynamicSimpCtx (staticInvNormNames ++ unfolds) none { zetaDelta := false } (withEqns := false)
  let fastOk ← match ← simpGoalOnly g1 ctx with
    | none => pure true
    | some g2 =>
        closeAllGoals (fun sg => do
          if ← tryCloseGroundKernel sg (check := true) then return true
          tryCloseBasic sg) (← splitGoalAnds g2)
  if fastOk then return true
  restoreState saved
  if !allowUserUnfold then return false
  closePropGoalTerm g1 unfolds true

/-- Elaborate and verify a compile-time `invariant <name>: <qedExpr>,+` over static metadata or top-level propositions. -/
@[noinline] def elabStaticMetaInv (scopeLabel : String) (fullDeclName : Name) (aliases : Array (String × Term))
    (unfolds : Array Name) (invId : Ident) (exprs : Array Syntax) (pf? : Option Term := none)
    (doc? : Option (TSyntax ``Lean.Parser.Command.docComment) := none) (isPrivate : Bool := false)
    (allowUserUnfold : Bool := false) : Elab.Command.CommandElabM Unit := do
  let lowered ← Qed.Lang.mapCmd exprs (lowerStaticInvExpr aliases)
  let combined ← Elab.liftMacroM <| Qed.mkConjBody lowered (ascribeProp := false)
  let invLeaf := invId.getId.eraseMacroScopes
  let dispName := if scopeLabel.isEmpty then invLeaf.toString else s!"{scopeLabel}.{invLeaf}"
  if let some pfT := pf? then
    let cmd ← Qed.Lang.runPQ `(command| $[$doc?:docComment]? theorem $(mkIdentFrom invId (`_root_ ++ fullDeclName)):ident : $combined := $pfT)
    Qed.Lang.elabCmdWithVis isPrivate cmd
    return
  let res ← Elab.Command.liftTermElabM do
    let propExpr ← instantiateMVars (← Term.elabTermEnsuringType combined (some (mkSort Level.zero)))
    Term.synthesizeSyntheticMVarsNoPostponing
    let propExpr0 ← instantiateMVars propExpr
    let propExpr ← if allowUserUnfold then do
      let (dCtx, _) ← mkCachedSimpCtx "invPropValDsimp" #[``Qed.Lang.QedVal.val, ``id] { zetaDelta := false } #[] true
      pure (← Meta.dsimp propExpr0 dCtx).1
    else pure propExpr0
    let savedMsgs ← Core.getMessageLog; Core.resetMessageLog
    let mvar ← Meta.mkFreshExprSyntheticOpaqueMVar propExpr
    let ok ← try
      let mut allOk := true
      for sg in (← splitGoalAnds mvar.mvarId!) do
        if allOk then
          unless ← closeStaticInvSubgoal unfolds allowUserUnfold sg do allOk := false
      if !allOk then pure false
      else if (← Core.getMessageLog).hasErrors then pure false
      else pure !(← instantiateMVars mvar).hasMVar
    catch _ => pure false
    Core.setMessageLog savedMsgs
    if ok then return Except.ok (propExpr, ← instantiateMVars mvar)
    else
      let pp ← Qed.Diag.ppQedExpr propExpr
      return Except.error pp
  match res with
  | .ok (propExpr, proofVal) =>
      Elab.Command.liftTermElabM do
        let env ← getEnv
        let declName := if isPrivate then mkPrivateName env fullDeclName else fullDeclName
        Qed.Lang.withQedExporting isPrivate do
          addDecl (.thmDecl { name := declName, levelParams := [], type := propExpr, value := proofVal })
        addDeclarationRangesFromSyntax declName invId
        addDocString' declName Syntax.missing doc?
  | .error pp =>
      throwErrorAt invId s!"Invariant `{dispName}` failed:\n  • must satisfy:  {pp}"

/-! ## Compile-Time Linter Against `String.toList` / `String.length` Kernel Reduction Footguns -/

register_option linter.qedKernelStringToList : Bool := {
  defValue := true
  descr := "warn when `rfl`/`decide` kernel reduction or a `dsimproc` reaches `String.toList` / `String.length`, which triggers `ByteArray.utf8Decode?.go` in the Lean kernel"
}

private def isAuxProofName : Name → Bool
  | .str _ s => s.startsWith "_proof_"
  | _ => false

private def stripProofWrappers (env : Environment) : Nat → Expr → Expr
  | 0, e => e
  | fuel + 1, .mdata _ b => stripProofWrappers env fuel b
  | fuel + 1, .letE _ _ _ b _ => stripProofWrappers env fuel b
  | fuel + 1, e =>
      if e.isAppOfArity ``id 2 then stripProofWrappers env fuel e.appArg!
      else match e.getAppFn with
        | .const c _ =>
            if isAuxProofName c then
              match env.find? c with
              | some (.thmInfo ti) => stripProofWrappers env fuel ti.value
              | _ => e
            else e
        | _ => e

private def isKernelReductionProof (env : Environment) : Nat → Expr → Bool
  | 0, _ => false
  | fuel + 1, e =>
      match stripProofWrappers env 32 e with
      | .lam _ _ b _ => isKernelReductionProof env fuel b
      | e' =>
          if e'.isAppOf ``Eq.refl || e'.isAppOf ``rfl then true
          else if e'.isAppOfArity ``of_decide_eq_true 3 || e'.isAppOfArity ``of_decide_eq_false 3 then
            isKernelReductionProof env fuel e'.getAppArgs[2]!
          else false

private def isDsimprocKind (k : Name) : Bool :=
  match k with
  | .str _ s => s == "dsimproc" || s == "dsimproc_decl" || s == "builtin_dsimproc" || s == "builtin_dsimproc_decl"
  | _ => false

private def stxHasDsimproc : Nat → Syntax → Bool
  | 0, _ => false
  | fuel + 1, stx => isDsimprocKind stx.getKind || stx.getArgs.any (stxHasDsimproc fuel)

private def stxMentionsSlowStrIdent (stx : Syntax) : Bool :=
  match stx with
  | .ident _ _ val _ =>
      let s := val.eraseMacroScopes.toString
      s == "String.toList" || s == "String.Internal.toArray" || s == "ByteArray.utf8Decode?" ||
      s == "String.length" || s == "String.toLower" || s == "String.toUpper" ||
      s == "String.Pos.Raw.extract" || s == "String.fromUTF8?" || s == "ByteArray.validateUTF8" ||
      s == "String.intercalate" || s == "String.ofList" || s == "ByteArray.beq" ||
      s == "Array.isEqv" || s == "Nat.repr"
  | .node _ _ args => args.any stxMentionsSlowStrIdent
  | _ => false

private def isShortLitList : Nat → Expr → Bool
  | _, .app (.const ``List.nil _) _ => true
  | fuel + 1, .app (.app (.app (.const ``List.cons _) _) hd) tl => !hd.hasLooseBVars && !hd.hasFVar && isShortLitList fuel tl
  | _, _ => false

private def isPropReturnType : Expr → Bool
  | .forallE _ _ b _ | .mdata _ b => isPropReturnType b
  | .sort .zero => true | _ => false

private def pureSpecHostileMsgs : Array (UInt8 × String) := #[
  (1, "uses `String.ofList`, which builds `O(n²)` `List.concat` terms in kernel reduction. Use `Qed.Str.ofListFast` or `Qed.Str.ofAsciiBytes` instead"),
  (2, "uses `ByteArray` equality (`ByteArray.beq` / `BEq.beq`), which triggers `O(n²)` `Array.isEqvAux` `Nat.brecOn` in kernel reduction. Use `Qed.bytesEqSpec` instead"),
  (4, "uses `Array` equality (`Array.isEqv` / `BEq.beq`), which triggers `O(n²)` `Array.isEqvAux` `Nat.brecOn` in kernel reduction. Use `Qed.arrayEqSpec` instead"),
  (8, "uses `Nat.repr`, which is non-exposed under Lean 4.36 `module` and blocks kernel reduction. Use `Qed.Str.natToString` instead")]

/-- Scan computational positions of `e` for Round 4 kernel-hostile primitives
    (bit 0: `String.ofList`, bit 1: `ByteArray` BEq, bit 2: `Array` BEq/`isEqv`, bit 3: `Nat.repr`). -/
private def scanPureSpecHostile (e : Expr) : UInt8 :=
  let rec go (e : Expr) (mask : UInt8) : UInt8 :=
    if mask == 0xF then mask else match e with
      | .const c _ =>
          if c == ``String.ofList then mask ||| 1
          else if c == ``ByteArray.beq || c == ``ByteArray.instBEq then mask ||| 2
          else if c == ``Array.instBEq || c == ``Array.isEqv || c == ``Array.isEqvAux then mask ||| 4
          else if c == ``Nat.repr then mask ||| 8 else mask
      | .app f a =>
          let fn := e.getAppFn
          if fn.isConstOf ``of_decide_eq_true || fn.isConstOf ``Eq.refl || fn.isConstOf ``Eq.ndrec ||
             fn.isConstOf ``Eq.rec || fn.isConstOf ``Eq.mp || fn.isConstOf ``Eq.mpr then mask
          else if (fn.isConstOf ``Subtype.mk || fn.isConstOf `Qed.Field.mk) && e.getAppNumArgs == 4 then
            match f with | .app _ val => go val mask | _ => mask
          else if f.isConstOf ``String.ofList then go a (if isShortLitList 15 a then mask else mask ||| 1)
          else if fn.isConstOf ``BEq.beq && e.getAppNumArgs == 4 then
            let tyArg := e.getAppArgs[0]!.consumeMData
            go a (go f (if tyArg.isConstOf ``ByteArray then mask ||| 2 else if tyArg.isAppOf ``Array then mask ||| 4 else mask))
          else go a (go f mask)
      | .lam _ _ b _ => go b mask
      | .letE _ _ v b _ => go b (go v mask)
      | .mdata _ b | .proj _ _ b => go b mask | _ => mask
  go e 0

@[noinline] private def checkPureSpecDef (env : Environment) (ref : Syntax) (declName : Name) (d : DefinitionVal) :
    Elab.Command.CommandElabM Unit := do
  match env.header.mainModule.getRoot with | `QedElab | `Js | `Cli | `Bench => return | _ => pure ()
  if isMarkedMeta env declName || isAuxRecursor env declName then return
  let userNm := privateToUserName declName
  let isGenBeq := match userNm with | .str _ "beq" => true | .str _ s => s.startsWith "instBEq" | _ => false
  if userNm.isInternal || isGenBeq || isPropReturnType d.type then return
  if d.type.getUsedConstants.any (fun c => c == ``IO || c == ``EIO || c == ``EST || c == ``BaseIO ||
      c == ``CoreM || c == ``MetaM || c == ``TermElabM || c == ``Command.CommandElabM ||
      c == ``TacticM || c == ``MacroM || c == `Qed.Server.ThreadProg) then return
  if env.header.isModule then
    if let some ci := (env.setExporting true).find? declName then if !ci.hasValue then return
  let mask0 := scanPureSpecHostile d.value
  let mask := if (mask0 &&& 4) != 0 && !(d.type.isForall || maxArrLitSize env d.value >= 16) then mask0 &&& (~~~4) else mask0
  if mask == 0 then return
  for (bit, msg) in pureSpecHostileMsgs do
    if (mask &&& bit) != 0 then
      Lean.Linter.logLintIf linter.qedKernelStringToList ref m!"pure spec '{userNm}' {msg} (suppress with `set_option linter.qedKernelStringToList false`)."

private def infoTreeHasGuardMsgs : Nat → Elab.InfoTree → Bool
  | 0, _ => false
  | fuel + 1, .context _ child => infoTreeHasGuardMsgs fuel child
  | fuel + 1, .node info children =>
      (match info with | .ofCommandInfo ci => ci.stx.getKind == ``Lean.guardMsgsCmd | _ => false) ||
      children.any (infoTreeHasGuardMsgs fuel)
  | _, .hole _ => false

@[noinline] private def checkKernelStringToListPair (env : Environment) (ref : Syntax) : Nat → Expr → Expr → Elab.Command.CommandElabM Unit
  | 0, _, _ => pure ()
  | fuel + 1, ty, pf => do
      if ty.consumeMData.isForall then return
      let pf' := stripProofWrappers env 32 pf
      if pf'.isAppOfArity ``And.intro 4 then
        let a := pf'.getAppArgs
        checkKernelStringToListPair env ref fuel a[0]! a[2]!; checkKernelStringToListPair env ref fuel a[1]! a[3]!; return
      if !isKernelReductionProof env 32 pf' then return
      match findKernelBlowupCause env ty (includeByteOps := false) with
      | none =>
          if (scanPureSpecHostile ty &&& 1) != 0 then
            Lean.Linter.logLintIf linter.qedKernelStringToList ref
              m!"kernel reduction (`rfl`/`decide`) evaluates `String.ofList`, which builds `O(n²)` `List.concat` terms in the Lean kernel. Use `Qed.Str.ofListFast` / `Qed.Str.ofAsciiBytes`, or prove with `by cbv` or `by qedCloseGround`."
      | some (cause, prim) =>
      if isSlowKernelArrPrim prim || isSlowKernelByteArrPrim prim then
        let via := if cause == prim then m!"`{.ofConstName prim}`" else m!"`{.ofConstName prim}` through `{.ofConstName cause}`"
        let repl :=
          if prim == ``ByteArray.beq || prim == ``ByteArray.instBEq then "Use `Qed.bytesEqSpec`, or prove with `by cbv` or `by qedCloseGround`."
          else if prim == ``Array.instBEq || prim == ``Array.isEqv then "Use `Qed.arrayEqSpec`, or prove with `by cbv` or `by qedCloseGround`."
          else "Prove with `by cbv` or `by qedCloseGround`, or operate on `.toList`."
        Lean.Linter.logLintIf linter.qedKernelStringToList ref
          m!"kernel reduction (`rfl`/`decide`) evaluates {via} on a large collection (`>= 32` items), which runs `O(n²)` `Nat.brecOn`/`List.getElem`/`List.concat` in the Lean kernel (+300 MB to +3.6 GB at 400-1000 elements). {repl}"
      else
        if (prim == ``String.fromUTF8? || prim == ``ByteArray.validateUTF8 || prim == ``String.intercalate) &&
            max (maxStrLitBytes env ty) (maxArrLitSize env ty) < 32 then return
        let blowup := "which runs `ByteArray.utf8Decode?.go` / `WellFounded.Nat.fix` / quadratic UTF-8 reduction in the Lean kernel and blows up super-quadratically on long strings (~136 MB at 200 chars, ~1-4 GB at 400 chars)"
        if isSlowKernelStrPrim cause then
          if maxStrLitBytes env ty < 16 && prim != ``String.intercalate then return
          Lean.Linter.logLintIf linter.qedKernelStringToList ref
            m!"kernel reduction (`rfl`/`decide`) evaluates `{.ofConstName cause}` on a string literal, {blowup}. Use `Qed.Str.toChars` / `Qed.Str.charLen` / `s.toByteArray`, or prove with `by cbv`, `by simp`, or `by qedCloseGround`."
        else
          Lean.Linter.logLintIf linter.qedKernelStringToList ref
            m!"kernel reduction (`rfl`/`decide`) reaches `{.ofConstName prim}` (`String.toList`/`String.length`/UTF-8) through `{.ofConstName cause}`, {blowup}. Replace it in `{.ofConstName cause}` with `Qed.Str.*` (or `s.toByteArray`), or prove with `by cbv`, `by simp`, or `by qedCloseGround`."

@[noinline] private def findExampleProofPair? (proofRange valRange : Option Syntax.Range) (t : Elab.InfoTree) :
    Elab.Command.CommandElabM (Option (Environment × Expr × Expr)) := do
  let rec go : Nat → Option Elab.ContextInfo → Elab.InfoTree → Elab.Command.CommandElabM (Option (Environment × Expr × Expr))
    | 0, _, _ => pure none
    | fuel + 1, ctx?, .context ci child => go fuel (ci.mergeIntoOuter? ctx?) child
    | fuel + 1, ctx?, .node info children => do
        match info, ctx? with
        | .ofTermInfo ti, some ci =>
            if !ti.isBinder && (ti.stx.getRange? == proofRange || ti.stx.getRange? == valRange) then
              if let some expTy := ti.expectedType? then
                return some (← ci.runMetaM ti.lctx do return (ci.env, ← instantiateMVars expTy, ← instantiateMVars ti.expr))
        | .ofTacticInfo ti, some ci =>
            if ti.stx.getRange? == proofRange || ti.stx.getRange? == valRange then
              if let some g := ti.goalsBefore.head? then
                return some (← ci.runMetaM {} do return (ci.env, ← g.withContext do instantiateMVars (← g.getType), ← instantiateMVars (.mvar g)))
        | _, _ => pure ()
        let rec goChildren : List Elab.InfoTree → Elab.Command.CommandElabM (Option (Environment × Expr × Expr))
          | [] => pure none
          | ch :: rest => do match ← go fuel ctx? ch with | some p => pure (some p) | none => goChildren rest
        goChildren children.toList
    | _, _, .hole _ => pure none
  go 256 none t

private def isExampleDeclStx (stx : Syntax) : Bool :=
  stx.getKind == ``Lean.Parser.Command.declaration && stx.getNumArgs >= 2 && (stx.getArg 1).getKind == ``Lean.Parser.Command.example

@[noinline] def qedKernelStringToListLinter : Elab.Command.Linter where
  run := Lean.withSetOptionIn fun stx => do
    unless Lean.Linter.getLinterValue linter.qedKernelStringToList (← Lean.Linter.getLinterOptions) do return
    if (← get).messages.hasErrors || stx.getKind == ``Lean.guardMsgsCmd then return
    let trees ← Elab.getInfoTrees
    if trees.any (infoTreeHasGuardMsgs 128) then return
    if stxHasDsimproc 64 stx && stxMentionsSlowStrIdent stx then
      Lean.Linter.logLintIf linter.qedKernelStringToList stx
        m!"`dsimproc` relies on definitional kernel reduction (`rfl`), which triggers `ByteArray.utf8Decode?.go` on `String.toList`/`String.length` (~136 MB at 200 chars, ~1.6 GB at 400 chars). Use a propositional `simproc ↓` with `String.toList_ofList` / `String.length_ofList` instead."
      return
    unless stx.getKind == ``Lean.Parser.Command.declaration do return
    let env ← getEnv
    let (checkedDecls, _) ← trees.foldlM (init := (false, ({} : Std.HashSet Name))) fun acc0 t =>
      (Lean.Linter.getDeclsByBody t).foldlM (init := acc0) fun (checked, seen) declName => do
        if seen.contains declName then return (checked, seen)
        let seen' := seen.insert declName
        match env.find? declName with
        | some (.thmInfo info) => checkKernelStringToListPair env stx 64 info.type info.value; return (true, seen')
        | some (.defnInfo d) => checkPureSpecDef env stx declName d; return (true, seen')
        | _ => return (checked, seen')
    if !checkedDecls && isExampleDeclStx stx then
      let valStx := (stx.getArg 1).getArg 2
      let proofStx := if valStx.getKind == ``Lean.Parser.Command.declValSimple && valStx.getNumArgs >= 2 then valStx.getArg 1 else valStx
      let rec goTrees : List Elab.InfoTree → Elab.Command.CommandElabM Unit
        | [] => pure ()
        | t :: rest => do match ← findExampleProofPair? proofStx.getRange? valStx.getRange? t with
            | some (exEnv, ty, pf) => if !ty.hasFVar && !ty.hasMVar then checkKernelStringToListPair exEnv stx 64 ty pf
            | none => goTrees rest
      goTrees trees.toList

/-! ## Compile-Time Proof-DAG Size Linter (`linter.qedProofSize`) -/

register_option linter.qedProofSize : Bool := { defValue := true, descr := "warn when any elaborated theorem's proof term exceeds `linter.qedProofSize.threshold` Expr objects" }
register_option linter.qedProofSize.threshold : Nat := { defValue := 25000, descr := "maximum Expr object count (`Expr.numObjs`) before `linter.qedProofSize` warns" }

private abbrev ProofSizeLinterState := Nat × PersistentHashMap Name ConstantInfo

@[noinline] private def diagnoseBigProof (env : Environment) (ty val : Expr) : String :=
  let fmtPair (p : Name × Name) :=
    let (r, t) := (privateToUserName p.1, privateToUserName p.2)
    if r == t then s!"{t}" else s!"{t} via {r}"
  let valConsts := val.getUsedConstants
  let scanStr (cs : Array Name) (init : Nat × Option Name) :=
    cs.foldl (init := init) fun (best, src?) c =>
      let n := expandDefLit env (maxStrLitBytesGo env 1) c
      if n > best then (n, some c) else (best, src?)
  let (bestStr, bestStrSrc?) := scanStr valConsts (scanStr (collectCompConsts ty) (maxStrLitBytesWith (fun _ => 0) ty 0, none))
  let arrSz := maxArrLitSize env ty
  let pred := isBlowupPrim (!isStyleContrastGoal ty) bestStr arrSz 256 32 32 64
  let blowup? := (findReachableConstPair env ty pred).orElse fun _ => (valConsts.find? pred).map fun c => (c, c)
  let hasGrind := valConsts.any fun c => c.getRoot == `Lean && c.toString.startsWith "Lean.Grind."
  let hasRewrite := valConsts.contains ``Eq.trans && (valConsts.contains ``congrArg || valConsts.contains ``congrFun || valConsts.contains ``congr)
  let hasDecide := valConsts.contains ``of_decide_eq_true
  let shape :=
    if hasGrind then "grind"
    else if hasRewrite then (if hasDecide then "decide+cbv/simp" else "cbv/simp")
    else if hasDecide then "decide"
    else ""
  let blowPart? := blowup?.map fun bp =>
    let lim :=
      if bestStr ≥ 32 then s!" (maxStr={bestStr}B{bestStrSrc?.elim "" fun s => s!" via {privateToUserName s}"})"
      else if arrSz ≥ 16 then s!" (maxArr={arrSz})"
      else ""
    s!"blowup={fmtPair bp}{lim}"
  let privPart? := if env.header.isModule then (findReachableConstPair env ty isPrivateCtorOpaqueConst).map fun p => s!"privateCtor={fmtPair p}" else none
  let modPart? := if env.header.isModule then (findReachableConstPair env ty isModuleOpaqueEvalConst isEvalRuntimeStepConst).map fun p => s!"moduleOpaque={fmtPair p}" else none
  String.intercalate ", " <| [
    if shape.isEmpty then none else some shape,
    blowPart?,
    if valConsts.any isHeavyBitwiseLoop then some "heavyBitwise" else none,
    privPart?,
    modPart?
  ].filterMap id

@[noinline] private def runQedProofSizeLinter (stx : Syntax) (prev : ProofSizeLinterState) :
    Elab.Command.CommandElabM ProofSizeLinterState := do
  let env ← getEnv; let curGen := env.constGen
  if curGen == prev.1 then return prev
  let curMap := env.checked.get.constants.map₂; let nextSt : ProofSizeLinterState := (curGen, curMap)
  if (← read).suppressElabErrors then return nextSt
  if (← get).messages.hasErrors then return nextSt
  if stx.getKind == ``Lean.Parser.Command.eoi || stx.getKind == ``Lean.guardMsgsCmd then return nextSt
  let prevMap := prev.2
  Lean.withSetOptionIn (fun innerStx => do
    unless Lean.Linter.getLinterValue linter.qedProofSize (← Lean.Linter.getLinterOptions) do return
    let thresh := linter.qedProofSize.threshold.get (← getOptions)
    let mut big : Array (Name × Nat × Expr × Expr) := #[]
    for (nm, ci) in curMap do
      if !prevMap.contains nm then
        if let .thmInfo ti := ci then
          if (← ti.value.numObjs) > thresh then
            let shared := ShareCommon.shareCommon ti.value
            let n ← shared.numObjs
            if n > thresh then big := big.push (privateToUserName nm, n, ti.type, shared)
    for (name, n, ty, val) in big.qsort (fun a b => if a.2.1 != b.2.1 then a.2.1 > b.2.1 else a.1.toString < b.1.toString) do
      let diag := diagnoseBigProof env ty val
      let diagPart := if diag.isEmpty then "" else s!" [{diag}]"
      Lean.Linter.logLint linter.qedProofSize innerStx
        m!"proof term '{name}' has {n} Expr objects (threshold {thresh}){diagPart}; consider compositional lemmas or kernel-fast Qed.Str.* specs (suppress with `set_option linter.qedProofSize false`).") stx
  return nextSt

initialize do
  Elab.Command.addLinter qedKernelStringToListLinter
  discard <| Elab.Command.registerStatefulLinter (σ := ProofSizeLinterState) (τ := Unit) (0, {})
    (post := fun stx prev _ _ _ => runQedProofSizeLinter stx prev)
  Tactic.tacticElabAttribute.addBuiltin ``qedWithFreshHeartbeatsTac ``elabQedWithFreshHeartbeats elabQedWithFreshHeartbeats
  Tactic.tacticElabAttribute.addBuiltin ``qedNonlinearCloseTac ``elabQedNonlinearClose elabQedNonlinearClose
  Tactic.tacticElabAttribute.addBuiltin ``qedCloseGroundTac ``elabQedCloseGround elabQedCloseGround
  Tactic.tacticElabAttribute.addBuiltin ``qedCloseGroundKernelTac ``elabQedCloseGroundKernel elabQedCloseGroundKernel
  Tactic.tacticElabAttribute.addBuiltin ``qedCloseServerExampleTac ``elabQedCloseServerExample elabQedCloseServerExample
  Tactic.tacticElabAttribute.addBuiltin ``qedDiagnoseServerExampleTac ``elabQedDiagnoseServerExample elabQedDiagnoseServerExample
  Tactic.tacticElabAttribute.addBuiltin ``qedUnfoldPresentTac ``elabQedUnfoldPresent elabQedUnfoldPresent
  Tactic.tacticElabAttribute.addBuiltin ``qedFastCloseTac ``elabQedFastClose elabQedFastClose
  Tactic.tacticElabAttribute.addBuiltin ``qedAutoCloseTac ``elabQedAutoClose elabQedAutoClose
  Tactic.tacticElabAttribute.addBuiltin ``qedProveFieldTac ``elabQedProveField elabQedProveField
  Term.termElabAttribute.addBuiltin ``Qed.Lang.qedAutoFieldStx ``elabQedAutoField elabQedAutoField
  Term.termElabAttribute.addBuiltin ``Qed.Lang.qedRecUpdStx ``elabQedRecUpd elabQedRecUpd
  Term.termElabAttribute.addBuiltin ``Qed.Lang.qedGetAtStx ``elabQedGetAt elabQedGetAt
  Term.termElabAttribute.addBuiltin ``Qed.Lang.qedSetAtStx ``elabQedSetAt elabQedSetAt
  Term.termElabAttribute.addBuiltin ``Qed.Lang.qedLengthStx ``elabQedLength elabQedLength

end Qed.Verify.Core

end
