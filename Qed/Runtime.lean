import Qed.Runtime.Cmd
import Qed.Runtime.App
import Qed.Ssr
import Qed.Style.Syntax
import Lean

namespace Qed.Internal
open Lean Elab Term Meta

private def isFrameworkRoot (env : Environment) (n : Name) : Bool := Qed.Diag.isToolchainRoot (Qed.Diag.modRootOf env n n) (includeQed := true)
private def isStyleConstructorFn (env : Environment) (fn : Name) : Bool :=
  fn == ``Qed.Style.mk ||
  match env.find? fn with | some (.defnInfo d) => d.type.getForallBody.isConstOf ``Qed.Style && !d.type.isConstOf ``Qed.Style | _ => false

@[noinline] private partial def collectInlineStylesFromExpr (env : Environment) (e : Expr) (acc : Array Expr) : MetaM (Array Expr) := do
  match e with
  | .app f a =>
      if let .const fnName _ := e.getAppFn then
        if !e.hasLooseBVars && !e.hasFVar && !e.hasMVar && isStyleConstructorFn env fnName then
          if (← try pure ((← whnf (← inferType e)).isConstOf ``Qed.Style) catch _ => pure false) then
            return if acc.contains e then acc else acc.push e
      collectInlineStylesFromExpr env a (← collectInlineStylesFromExpr env f acc)
  | .lam _ _ b _ | .mdata _ b | .proj _ _ b => collectInlineStylesFromExpr env b acc
  | .letE _ _ v b _ => collectInlineStylesFromExpr env b (← collectInlineStylesFromExpr env v acc)
  | _ => return acc

@[noinline] private partial def walkAppDefs (value : Expr) (onMount : Name → MetaM Unit) (onDef : Name → DefinitionVal → MetaM Bool) : MetaM Unit := do
  let env ← getEnv
  let rec go (seen : NameSet) : List Name → MetaM Unit
    | [] => pure ()
    | n :: rest => do
        if seen.contains n then return ← go seen rest
        let seen' := seen.insert n
        let isMount := match n with | .str _ s => s == "_qed_mount" || s == "_qed_mountWithOpt" | _ => false
        let reg := n.getPrefix ++ `regs
        if isMount && env.contains reg then
          onMount reg; let compView := n.getPrefix ++ `view
          go seen' (if env.contains compView then compView :: rest else rest)
        else if let some (.defnInfo d) := env.find? n then
          let ok ← onDef n d
          go seen' (if ok && !isFrameworkRoot env n then d.value.getUsedConstants.toList ++ rest else rest)
        else go seen' rest
  go {} value.getUsedConstants.toList

@[noinline] private def discoverRegistrations (value : Expr) : TermElabM Expr := do
  let regsRef ← IO.mkRef (#[] : Array Expr)
  walkAppDefs value (fun reg => regsRef.modify (·.push (Lean.mkConst reg))) fun _ d =>
    pure (!d.type.isConstOf ``Qed.Style)
  let nilE := Lean.mkApp (Lean.mkConst ``List.nil [Level.zero]) (Lean.mkConst ``LocalDef)
  mkAppM ``LocalDef.dedupe #[← (← regsRef.get).foldlM (init := nilE) fun acc reg => mkAppM ``List.append #[acc, reg]]

@[noinline] private def discoverStyles (value : Expr) : TermElabM Expr := do
  let env ← getEnv
  let (styleMetaMap, tokMetaMap) := (Qed.StyleDsl.styleMetaRegistry.getState env, Qed.StyleDsl.tokenMetaRegistry.getState env)
  let stRef ← IO.mkRef ((#[] : Array Expr), (#[] : Array Expr), ({} : NameSet), ← collectInlineStylesFromExpr env value #[])
  let addDepStyles (init : List Name) : MetaM Unit := do
    let rec go (fuel : Nat) : List Name → MetaM Unit
      | [] => pure ()
      | depNm :: rest => match fuel with
        | 0 => pure ()
        | fuel' + 1 => do
            let (s, ds, seen, i) ← stRef.get
            if seen.contains depNm then go fuel' rest
            else
              let ds' := if env.contains depNm then ds.push (Lean.mkConst depNm) else ds
              stRef.set (s, ds', seen.insert depNm, i)
              let next := match styleMetaMap.find? depNm with | some sm => sm.depStyles ++ rest | none => rest
              go fuel' next
    go 256 init
  walkAppDefs value (fun _ => pure ()) fun n d => do
    if d.type.isConstOf ``Qed.Style then
      stRef.modify fun (s, ds, sn, i) => (s.push (Lean.mkConst n), ds, sn, i)
      if let some sm := styleMetaMap.find? n then addDepStyles sm.depStyles
      return false
    if let some tm := tokMetaMap.find? n then
      if let some ownerNm := tm.ownerStyle? then addDepStyles [ownerNm]
      return false
    if !isFrameworkRoot env n then let (s, ds, sn, i) ← stRef.get; stRef.set (s, ds, sn, ← collectInlineStylesFromExpr env d.value i); return true
    return false
  let (styles, depStyles, _, inlines) ← stRef.get
  mkListLit (Lean.mkConst ``Qed.Style) ((styles ++ inlines).foldl (init := depStyles) fun acc s => if acc.contains s then acc else acc.push s).toList

syntax (name := registrationsTerm) "qedInternalLocalRegistrations% " term:max : term
syntax (name := stylesTerm) "qedInternalStyles% " term:max : term
private def elabValueThen (f : Expr → TermElabM Expr) : TermElab := fun stx _ => do let value ← elabTerm stx[1] none; synthesizeSyntheticMVarsNoPostponing; f (← instantiateMVars value)
@[term_elab registrationsTerm] def elabRegistrations : TermElab := elabValueThen discoverRegistrations
@[term_elab stylesTerm] def elabStyles : TermElab := elabValueThen discoverStyles
end Qed.Internal
