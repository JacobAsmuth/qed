module
public import Qed.Runtime.AppCore
public import QedElab.Lang

public section

namespace Qed

def expandQedArrType : Lean.Macro := fun stx => `(Array $(⟨stx.getArg 0⟩))
def expandQedOptType : Lean.Macro := fun stx => `(Option $(⟨stx.getArg 0⟩))

section RouterParsers
open Lean Parser Qed.Lang
private def routeParamP : Parser := node `Qed.routeParam (ident >> optional (":" >> withPosition (categoryParser `qedType 0)))
private def routeAltP : Parser := node `Qed.routeAlt (withPosition
  (optional (symbol "*") >> ident >> optional (checkLineEq >> "(" >> commaSep1 routeParamP >> ")") >> optional ("=" >> strLit)))
def routerCmd : Parser := opaqueP (node `Qed.routerCmd (
  optional Command.docComment >> withPosition (
    atomic (optional (symbol "private") >> identEq `router >> ident >> ":") >>
    checkColGt "expected indented `router` routes" >> many1Indent routeAltP)))
end RouterParsers

section RouterElab
open Lean Elab Command Qed.Lang

private structure RouteAltInfo where mk ::
  (ctor : Ident) (params : Array (Ident × Term)) (segments : Array (Sum String Ident)) (marked : Bool)

@[noinline] private def parseRouteAlt (tName : Name) (strTy : Term) (alt : Syntax) : CommandElabM RouteAltInfo := do
  let err (s : Syntax) (msg : String) := throwErrorAt s s!"router `{tName}`: {msg}"
  let (marked, c) := ((alt.getArg 0).getNumArgs == 1, (⟨alt.getArg 1⟩ : Ident))
  let rawBs := if (alt.getArg 2).getNumArgs == 3 then ((alt.getArg 2).getArg 1).getSepArgs else #[]
  let seg : Option (TSyntax `str) := if (alt.getArg 3).getNumArgs == 2 then some ⟨(alt.getArg 3).getArg 1⟩ else none
  let explicitBs ← Lang.mapCmd rawBs fun b => do
    let ty ← if (b.getArg 1).getNumArgs == 2 then do pure (← liftMacroM (lowerQedType ((b.getArg 1).getArg 1) false)).1 else pure strTy
    pure ((⟨b.getArg 0⟩ : Ident), ty)
  let _ ← Lang.foldlCmd explicitBs (#[] : Array String) fun seen (b, _) => do
    let nm := toString b.getId
    if seen.contains nm then err b s!"duplicate parameter `{nm}` on route `{c.getId}`"
    return seen.push nm
  let rawSegs := seg.elim #[toString c.getId] fun s => ((s.getString.splitOn "/").filter (· ≠ "")).toArray
  let pathDesc := seg.elim s!"`/{c.getId}`" fun s => s!"`{s.getString}`"
  if !rawSegs.any (·.startsWith ":") then return .mk c explicitBs (rawSegs.map Sum.inl ++ explicitBs.map (Sum.inr ·.1)) marked
  let mut params := #[]; let mut segs := #[]; let mut seen := #[]
  for rs in rawSegs do
    if !rs.startsWith ":" then segs := segs.push (.inl rs)
    else
      let pname := String.ofList (rs.toList.drop 1)
      if pname.isEmpty then err alt s!"route `{c.getId}` has an empty `:` parameter in path {pathDesc}"
      if seen.contains pname then err alt s!"route `{c.getId}` has duplicate `:{pname}` parameter in path {pathDesc}"
      let bt := (explicitBs.find? (toString ·.1.getId == pname)).getD (mkIdent (Name.mkSimple pname), strTy)
      params := params.push bt; segs := segs.push (.inr bt.1); seen := seen.push pname
  for (b, _) in explicitBs do
    unless seen.contains (toString b.getId) do err b s!"parameter `{b.getId}` on route `{c.getId}` is not referenced as `:{b.getId}` in path {pathDesc}"
  let finalParams ← if explicitBs.size == seen.size then pure explicitBs
    else do
      let explicitOrder := explicitBs.map (toString ·.1.getId)
      if explicitOrder != seen.filter explicitOrder.contains then
        err alt s!"route `{c.getId}` lists partial parameter types out of URL path order; either declare all parameters in `(...)` or match path order"
      pure params
  return .mk c finalParams segs marked

@[noinline] private def mkRouterRowPure (tName : Name) (a : RouteAltInfo) : PureQuotM (Term × Term × Term × Option Term × Term) := do
  let bs := a.params.map (·.1); let ctorId := mkIdent (tName ++ a.ctor.getId)
  let printSeg ← Lang.mapPQ a.segments fun | .inl s => pure (quote s : Term) | .inr b => `(RouteParam.toSeg $(⟨b.raw⟩))
  let (patVars, litConds) ← Lang.foldlPQ a.segments.zipIdx ((#[] : Array Term), (#[] : Array Term)) fun (pvs, lcs) (seg, i) => do
    match seg with
    | .inl s =>
        let pv := mkIdent (Name.mkSimple s!"_seg{i}")
        let sLit : Term := quote s
        pure (pvs.push ⟨pv.raw⟩, lcs.push (← `($pv == $sLit)))
    | .inr b => pure (pvs.push ⟨b.raw⟩, lcs)
  let cond? : Option Term ← if litConds.isEmpty then pure none
    else some <$> Lang.foldlPQ (litConds.extract 1 litConds.size) litConds[0]! fun acc c => `($acc && $c)
  let parseBody ← Lang.foldrPQ a.params (← `(some ($ctorId $bs*))) fun (b, bt) body =>
    let bT : Term := ⟨b.raw⟩; `(match (RouteParam.fromSeg $bT : Option $bt) with | some $bT => $body | none => none)
  return (← `($ctorId $bs*), ← `([$printSeg,*]), ← `([$patVars,*]), cond?, parseBody)

@[noinline] private def mkRouterCmdsPure (doc? : Option (TSyntax ``Lean.Parser.Command.docComment)) (t : Ident)
    (alts : Array RouteAltInfo) (markedCtor : Option Ident) : PureQuotM (Array (TSyntax `command)) := do
  let (printId, parseId, rtId) := (mkIdent (t.getId ++ `print), mkIdent (t.getId ++ `parse), mkIdent (t.getId ++ `round_trip))
  let (toPathId, toUrlId, fromPathId) := (mkIdent (t.getId ++ `toPath), mkIdent (t.getId ++ `toUrl), mkIdent (t.getId ++ `fromPath))
  let (ctorNames, ctorBs, ctorBts) := (alts.map (·.ctor), alts.map (·.params.map (·.1)), alts.map (·.params.map (·.2)))
  let rows ← Lang.mapPQ alts (mkRouterRowPure t.getId)
  let (printPats, printRhss) := (rows.map (·.1), rows.map (·.2.1))
  let parseChain ← Lang.foldrPQ rows (← `(none)) fun (_, _, patList, cond?, body) rest => do
    let armBody ← match cond? with | none => pure body | some c => `(if $c then $body else $rest)
    `(match p with | $patList => $armBody | _ => $rest)
  let inhCmd : TSyntax `command ← markedCtor.elim `(command| deriving instance Inhabited for $t) fun mc => `(command| instance : Inhabited $t := ⟨$(mkIdent (t.getId ++ mc.getId))⟩)
  return #[
    ← `(command| $[$doc?:docComment]? inductive $t:ident where $[| $ctorNames:ident $[($ctorBs:ident : $ctorBts:term)]*]* deriving Repr, DecidableEq),
    inhCmd,
    ← `(command| def $printId:ident (r : $t) : List String := match r with $[| $printPats:term => $printRhss:term]*),
    ← `(command| def $parseId:ident (p : List String) : Option $t := $parseChain),
    ← `(command| theorem $rtId:ident : ∀ a, $parseId:ident ($printId:ident a) = some a := by
      intro a; cases a <;>
        (try simp only [$printId:ident, $parseId:ident, beq_self_eq_true, Bool.and_true, Bool.true_and,
          Bool.and_false, Bool.false_and, ite_true, ite_false, RouteParam.round_trip, RouteParam.toSeg_string, RouteParam.fromSeg_string]) <;>
        (try simp [$printId:ident, $parseId:ident, RouteParam.round_trip])),
    ← `(command| instance : Router $t:ident := ⟨$printId, $parseId, $rtId⟩),
    ← `(command| @[inline, simp] def $toPathId:ident (r : $t) : String := Router.toURL r),
    ← `(command| @[inline, simp] def $toUrlId:ident (r : $t) : Url := Router.toUrl r),
    ← `(command| @[inline, simp] def $fromPathId:ident (p : String) : Option $t := Router.fromURL p),
    ← `(command| instance : ToString $t:ident := ⟨$toPathId⟩)]

@[noinline] def elabRouterCmd : CommandElab := fun stx => do
  let doc? := extractOptDoc (stx.getArg 0); let isPrivate := (stx.getArg 1).getNumArgs == 1
  let t : Ident := ⟨stx.getArg 3⟩; let strTy ← Lang.runPQ `(String)
  let err (s : Syntax) (msg : String) := throwErrorAt s s!"router `{t.getId}`: {msg}"
  let mut alts := #[]; let mut patShapes : Array (Ident × Array (Option String)) := #[]; let mut markedCtor : Option Ident := none
  for alt in (stx.getArg 5).getArgs do
    let info ← parseRouteAlt t.getId strTy alt
    let patShape := info.segments.map fun | .inl s => some s | .inr _ => none
    for (prevC, prevPat) in patShapes do
      if prevPat.size == patShape.size && (prevPat.zip patShape).all (fun | (some a, some b) => a == b | _ => true) then
        err info.ctor s!"route `{info.ctor.getId}` overlaps with earlier route `{prevC.getId}` (both match {patShape.size}-segment paths)"
    if info.marked then
      if let some prevC := markedCtor then err info.ctor s!"duplicate fallback route `*` on `{info.ctor.getId}` (already marked on `{prevC.getId}`)"
      if !info.params.isEmpty then err info.ctor s!"fallback route `{info.ctor.getId}` (marked `*`) must take no arguments because it handles arbitrary unmatched URLs"
      markedCtor := some info.ctor
    alts := alts.push info; patShapes := patShapes.push (info.ctor, patShape)
  let cmds ← Lang.runPQ (mkRouterCmdsPure doc? t alts markedCtor)
  elabQedPublicCmds cmds isPrivate
end RouterElab

initialize do
  Qed.Diag.addBuiltinLead `command ``routerCmd routerCmd
  Lean.Elab.Command.commandElabAttribute.addBuiltin ``routerCmd ``elabRouterCmd elabRouterCmd
  Lean.Elab.macroAttribute.addBuiltin ``qedArrType ``expandQedArrType expandQedArrType
  Lean.Elab.macroAttribute.addBuiltin ``qedOptType ``expandQedOptType expandQedOptType

end Qed

end
