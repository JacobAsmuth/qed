module
public import Lean

public section

open Lean

namespace Js

def allowedKernelAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]
@[inline] def isToolchainModule (modName : Name) : Bool := let r := modName.getRoot; r == `Init || r == `Std || r == `Lean || r == `Lake
@[inline] def definingModule (env : Environment) (declName : Name) : Name :=
  match env.getModuleIdxFor? declName with | some idx => env.header.moduleNames.getD idx.toNat Name.anonymous | none => Name.anonymous
@[inline] def isFrameworkModule (modName : Name) : Bool := let r := modName.getRoot; r == `Qed || r == `QedElab || r == `Js || r == `Cli
@[inline] private def withPriv (p : Name → Bool) (n : Name) : Bool := p n || (Lean.isPrivateName n && p (Lean.privateToUserName n))
@[specialize] private def hasNamePrefix (p : Name → Bool) : Name → Bool
  | .anonymous => false | .num parent _ => hasNamePrefix p parent | n@(.str parent _) => p n || hasNamePrefix p parent
@[specialize] private def exprHasConstSteps (p : Name → Bool) : Nat → Expr → Nat × Option Bool
  | 0, _ => (0, none)
  | fuel + 1, e => match e with
    | .const c _ => (fuel, some (p c))
    | .app fn a => match exprHasConstSteps p fuel fn with
        | (r, some false) => exprHasConstSteps p r a | res => res
    | .lam _ t b _ | .forallE _ t b _ => match exprHasConstSteps p fuel t with
        | (r, some false) => exprHasConstSteps p r b | res => res
    | .letE _ t v b _ => match exprHasConstSteps p fuel t with
        | (r1, some false) => match exprHasConstSteps p r1 v with
            | (r2, some false) => exprHasConstSteps p r2 b | res => res
        | res => res
    | .mdata _ b | .proj _ _ b => exprHasConstSteps p fuel b
    | _ => (fuel, some false)
@[inline] private def exprHasConst (p : Name → Bool) (e : Expr) : Bool :=
  match (exprHasConstSteps p 256 e).2 with | some b => b | none => e.foldConsts false fun c acc => acc || p c
private def rootTwoAux : Name → Option String → Option (String × Option String)
  | .str .anonymous r, second => some (r, second) | .str p s, _ => rootTwoAux p (some s) | .num p _, _ => rootTwoAux p none | .anonymous, _ => none
private def metaLeanPrefixes : Array String := #["Syntax", "TSyntax", "Macro", "Elab", "Meta", "Parser", "PrettyPrinter", "Environment", "IR"]
private def isMetaNamespaceConst (env : Environment) (n : Name) : Bool :=
  match rootTwoAux n none with
  | some ("Lean", some s) =>
      let dm := definingModule env n
      metaLeanPrefixes.any (s.startsWith ·) && (isToolchainModule dm || dm.isAnonymous)
  | _ => false

private instance : MonadEnv (ReaderM Environment) where
  getEnv := read
  modifyEnv _ := pure ()

@[inline] private def pureCollectAxioms (env : Environment) (n : Name) : Array Name :=
  (Lean.collectAxioms (m := ReaderM Environment) n).run env

@[inline] def moduleIrEntries (env : Environment) (modIdx : Nat) : Array Lean.IR.Decl :=
  let ir := Lean.IR.declMapExt.getModuleIREntries env modIdx
  if ir.isEmpty then Lean.IR.declMapExt.getModuleEntries env modIdx else ir

@[noinline] private def mkNameSet (s : String) : Std.HashSet Name :=
  ((s.replace "\n" " ").splitOn " ").foldl (init := {}) fun acc w =>
    if w.isEmpty then acc else acc.insert ((w.splitOn ".").foldl Name.mkStr .anonymous)

private def forbiddenRuntimeLoopExact : Std.HashSet Name := mkNameSet "
  IO.iterate repeatM runST runEST IO.FS.Stream.mk IO.FS.Stream.readToEnd IO.FS.Stream.readBinToEnd
  IO.FS.Stream.readBinToEndInto IO.FS.Stream.lines Std.Stream.forIn Std.instForInOfMonadOfStream
  Std.Rci.iter Std.Roi.iter Std.Rii.iter Std.Rcc.iter Std.Rco.iter Std.Roc.iter Std.Roo.iter
  Std.Ric.iter Std.Rio.iter Std.Rxi.Iterator Std.Rxi.instIteratorIteratorIdOfUpwardEnumerable
  Std.Rxc.instIteratorIteratorIdOfUpwardEnumerableOfDecidableLE
  Std.Rxo.instIteratorIteratorIdOfUpwardEnumerableOfDecidableLT
  Std.Rxi.Iterator.instIteratorLoop.loop Std.Rxc.Iterator.instIteratorLoop.loop
  Std.Rxo.Iterator.instIteratorLoop.loop Std.IterM.DefaultConsumers.forIn' Std.Iter.atIdxSlow?
  Std.IterM.toArray.go Std.IterM.toListRev.go Std.Iterator.mk Std.IteratorLoop.mk Std.Stream.mk
  Std.PRange.UpwardEnumerable.mk String.Slice.Pattern.ForwardPattern.mk String.Slice.Pattern.BackwardPattern.mk
  Std.Iter.repeat Std.IterM.repeat Std.Iterators.Types.RepeatIterator Std.Iter.allowNontermination
  Std.IterM.allowNontermination Std.Iter.Partial Std.IterM.Partial Std.IteratorLoop.defaultImplementation
  Std.Internal.Parsec.manyCore Std.Internal.Parsec.manyCharsCore Std.Internal.Parsec.many
  Std.Internal.Parsec.many1 Std.Internal.Parsec.manyChars Std.Internal.Parsec.many1Chars
  Std.Broadcast.Receiver.forAsync Std.Bounded.Receiver.forAsync Std.Broadcast.Sync.Receiver.forIn
  Std.Broadcast.Sync.Receiver.instForInOfInhabitedOfMonadOfMonadLiftTBaseIO
  Std.Channel.forAsync Std.CloseableChannel.forAsync Std.Channel.Sync.forIn Std.CloseableChannel.Sync.forIn
  Std.Channel.Sync.instForInOfInhabitedOfMonadOfMonadLiftTBaseIO
  Std.CloseableChannel.Sync.instForInOfMonadOfMonadLiftTBaseIO
  Std.Async.EAsync.forIn Std.Async.EAsync.instForInLoopUnit
  Std.Async.ContextAsync.forIn Std.Async.ContextAsync.instForInLoopUnit
  Std.Http.Body.Stream.forIn Std.Http.Body.Stream.forIn' Std.Http.Body.Stream.readAll
  Std.Http.Body.Stream.drain Std.Http.Body.instForInAsyncStreamChunk Std.Http.Body.instForInContextAsyncStreamChunk"
private def forbiddenRuntimeLoopDottedSubstrs : Array String := #[
  "IO.iterate", "repeatM.erased", "repeatM.impl", "IterM.Partial", "Lean.Loop.forIn", "Lean.Order.fix",
  "Std.Stream.forIn", "IteratorLoop.defaultImplementation", "Parsec.manyCore", "Parsec.manyCharsCore"]
private def wfOpaqueLeaves : Array String := #["opaqueFix", "opaqueFix₂", "opaqueFix₃"]
private def wfExtrinsicLeaves : Array String := #[
  "extrinsicFix", "extrinsicFix₂", "extrinsicFix₃", "partialExtrinsicFix", "partialExtrinsicFix₂", "partialExtrinsicFix₃"]
private def parsecLoopLeaves : Array String := #["manyCore", "manyCharsCore", "many", "many1", "manyChars", "many1Chars"]

private def isRuntimeLoopHit : Name → Bool
  | n@(.str _ s) =>
      forbiddenRuntimeLoopExact.contains n ||
      (s.length >= 10 &&
        ((s.length >= 14 && (s.contains "RepeatIterator" || s.contains "allowNontermination")) ||
         (s.contains '.' && forbiddenRuntimeLoopDottedSubstrs.any (s.contains ·)))) ||
      match n with
      | .str (.str (.str _ r) "Order") "fix" => r.endsWith "Lean"
      | .str (.str _ r) leaf =>
          (r.endsWith "Lean" && (leaf == "Loop" || leaf.startsWith "instForInLoop")) ||
          (r == "IO" && leaf == "iterate") || (r == "IterM" && leaf == "Partial") ||
          (r == "Stream" && leaf == "forIn") || (r == "IteratorLoop" && leaf == "defaultImplementation") ||
          (r == "WellFounded" && wfExtrinsicLeaves.contains leaf) || (r == "Parsec" && parsecLoopLeaves.contains leaf)
      | _ => false
  | _ => false

private def isWfFixLeaf (inclExt : Bool) : Name → Bool
  | .str (.str _ "WellFounded") leaf => wfOpaqueLeaves.contains leaf || (inclExt && wfExtrinsicLeaves.contains leaf)
  | _ => false
private def isRuntimeLoopConst (n : Name) : Bool := withPriv (hasNamePrefix isRuntimeLoopHit) n || withPriv (isWfFixLeaf false) n
private def isWhileLoopConst (n : Name) : Bool := isRuntimeLoopConst n || hasNamePrefix (isWfFixLeaf true) n

private def forbiddenUserMutableRefExact : Std.HashSet Name := mkNameSet "
  ST.mkRef ST.Prim.mkRef IO.mkRef ST.Ref.set ST.Prim.Ref.set ST.Ref.modify ST.Ref.modifyGet
  ST.Prim.Ref.modifyGet IO.Ref.set IO.Ref.modify IO.Ref.modifyGet ST.Ref.swap ST.Prim.Ref.swap
  IO.Ref.swap ST.Ref.take ST.Prim.Ref.take IO.Ref.take IO.Promise.new IO.Promise.resolve
  IO.Promise.result? IO.Promise.result! IO.Promise.resultD Std.BaseMutex.new Std.BaseRecursiveMutex.new
  Std.BaseSharedMutex.new Std.Condvar.new Std.Barrier.new Std.Notify.new Std.Semaphore.new
  Std.CancellationContext.new Std.CancellationToken.new Std.Mutex.new Std.Mutex.atomically
  Std.Mutex.tryAtomically Std.Mutex.atomicallyOnce Std.RecursiveMutex.new Std.RecursiveMutex.atomically
  Std.RecursiveMutex.tryAtomically Std.SharedMutex.new Std.SharedMutex.atomically Std.SharedMutex.tryAtomically
  Std.SharedMutex.atomicallyRead Std.SharedMutex.tryAtomicallyRead StateRefT'.run StateRefT'.run'
  StateRefT'.set StateRefT'.modifyGet StateRefT'.instMonadStateOfOfMonadLiftTST Std.Channel.new
  Std.Channel.Sync.new Std.CloseableChannel.new Std.CloseableChannel.Sync.new Std.Broadcast.new
  Std.Broadcast.Sync.new Std.Bounded.new Qed.Server.Prim.mkStateBox Qed.Server.Prim.atomicRead
  Qed.Server.Prim.atomicModify Qed.Server.Native.withStateBox Qed.Handlers.mkNew Qed.registerHandler
  Qed.dispatchStrWithRows Qed.localRerender Qed.localRun"

def isMutableRefConst (n : Name) : Bool := withPriv (hasNamePrefix forbiddenUserMutableRefExact.contains) n
private def hasRegBuiltin (n : Name) : Bool := hasNamePrefix (fun | .str _ s => s.contains "_regBuiltin" | _ => false) n
private def isRecCombinatorConst (c : Name) : Bool :=
  c == ``WellFounded.fix || c == `WellFounded.Nat.fix || match c with | .str _ s => s == "_f" || s.startsWith "brecOn" || s.startsWith "_unary" || s.startsWith "_mutual" | _ => false
private def isUnsafeRecName : Name → Bool | .str _ "_unsafe_rec" => true | _ => false
private def isProofApp (env : Environment) (e : Expr) : Bool :=
  match e.getAppFn.consumeMData with | .const c _ => (match env.find? c with | some (.thmInfo _) => true | _ => false) | _ => false

private def exprEqUpToProofs (env : Environment) (allowProof : Bool) (e1 e2 : Expr) : Nat → Bool
  | 0 => false
  | fuel + 1 =>
      let e1 := e1.consumeMData; let e2 := e2.consumeMData
      if allowProof && isProofApp env e2 then !exprHasConst isUnsafeRecName e1
      else match e1, e2 with
      | .bvar i, .bvar j => i == j | .fvar a, .fvar b => a == b | .mvar a, .mvar b => a == b | .sort u, .sort v => u == v | .lit a, .lit b => a == b
      | .const c1 l1, .const c2 l2 => (match c1 with | .str p "_unsafe_rec" => p | c => c) == c2 && l1 == l2
      | .app f1 a1, .app f2 a2 => exprEqUpToProofs env allowProof f1 f2 fuel && exprEqUpToProofs env true a1 a2 fuel
      | .lam _ t1 b1 _, .lam _ t2 b2 _ | .forallE _ t1 b1 _, .forallE _ t2 b2 _ => exprEqUpToProofs env true t1 t2 fuel && exprEqUpToProofs env allowProof b1 b2 fuel
      | .letE _ t1 v1 b1 _, .letE _ t2 v2 b2 _ => exprEqUpToProofs env true t1 t2 fuel && exprEqUpToProofs env true v1 v2 fuel && exprEqUpToProofs env allowProof b1 b2 fuel
      | .proj n1 i1 s1, .proj n2 i2 s2 => n1 == n2 && i1 == i2 && exprEqUpToProofs env false s1 s2 fuel | _, _ => false

def isTotalCompilerAux (env : Environment) (declName : Name) : Bool :=
  match declName with
  | .str root "_unsafe_rec" =>
      (Lean.declRangeExt.find? env declName).isNone && (Compiler.getImplementedBy? env root).isNone && env.getModuleIdxFor? declName == env.getModuleIdxFor? root &&
      match env.find? declName, env.find? root with
      | some (.defnInfo dv), some (.defnInfo rdv) =>
          dv.safety == .partial && rdv.safety == .safe && dv.type == rdv.type && dv.levelParams == rdv.levelParams &&
          exprHasConst isRecCombinatorConst rdv.value && exprHasConst isUnsafeRecName dv.value &&
          match (Lean.Elab.WF.eqnInfoExt.find? env root).map (·.value) |>.orElse fun _ => (Lean.Elab.Structural.eqnInfoExt.find? env root).map (·.value) with
          | some eqVal => !isProofApp env eqVal && exprEqUpToProofs env false dv.value eqVal 100000 | none => false
      | _, _ => false
  | _ => false

def isAllowedExternMod (modName : Name) : Bool := modName == `Qed.Dom || modName == `Qed.Server.Prim
private def isAllowedPureServerExtern (modName declName : Name) : Bool :=
  modName == `Qed.Server.Core &&
  (declName == `Qed.Crypto.sha256Bytes || declName == `Qed.Crypto.hmacSha256Bytes || declName == `Qed.Crypto.constEqBytes)
def isLegitOpaque (env : Environment) (modName declName : Name) : Bool :=
  (isAllowedExternMod modName && Lean.isExtern env declName) ||
  (modName == `Qed.Server.Prim && (declName == `Qed.Server.Prim.StateBoxPointed || declName == `Qed.Server.Prim.StaticDirPointed)) ||
  (isFrameworkModule modName && (Lean.getInitFnNameFor? env declName).isSome && (Compiler.getImplementedBy? env declName).isNone)
def isCompileTimeMetaDecl (env : Environment) (declName : Name) (ci : ConstantInfo) : Bool :=
  exprHasConst (isMetaNamespaceConst env) ci.type ||
  ((Lean.declRangeExt.find? env declName).isNone && (hasRegBuiltin declName ||
    match declName with
    | .str parent leaf => (leaf == "_unsafe_rec" || leaf.startsWith "match_" || leaf.startsWith "_cstage") && (env.find? parent).any fun pci => exprHasConst (isMetaNamespaceConst env) pci.type
    | _ => false))

@[inline] private def pushUnseen (clean : Std.HashSet Name) (stack : Array Name) (n : Name) : Array Name := if clean.contains n then stack else stack.push n
private def pushExprDepsSteps (clean : Std.HashSet Name) : Nat → Expr → Array Name → Nat × Array Name × Bool
  | 0, _, st => (0, st, false)
  | fuel + 1, e, st => match e with
    | .const c _ => (fuel, if clean.contains c then st else st.push c, true)
    | .app fn a =>
        let (r, st, ok) := pushExprDepsSteps clean fuel fn st
        if ok then pushExprDepsSteps clean r a st else (0, st, false)
    | .lam _ t b _ | .forallE _ t b _ =>
        let (r, st, ok) := pushExprDepsSteps clean fuel t st
        if ok then pushExprDepsSteps clean r b st else (0, st, false)
    | .letE _ t v b _ =>
        let (r1, st, ok1) := pushExprDepsSteps clean fuel t st
        if ok1 then
          let (r2, st, ok2) := pushExprDepsSteps clean r1 v st
          if ok2 then pushExprDepsSteps clean r2 b st else (0, st, false)
        else (0, st, false)
    | .mdata _ b | .proj _ _ b => pushExprDepsSteps clean fuel b st
    | _ => (fuel, st, true)
private def pushExprDeps (e : Expr) (clean : Std.HashSet Name) (stack : Array Name) : Array Name :=
  let (_, st, ok) := pushExprDepsSteps clean 512 e stack
  if ok then st else e.foldConsts stack fun c acc => if clean.contains c then acc else acc.push c
private def pushConstDeps (ci : ConstantInfo) (clean : Std.HashSet Name) (stack : Array Name) (withRecAll : Bool := true) : Array Name :=
  let s := pushExprDeps ci.type clean stack
  match ci with
  | .defnInfo v | .thmInfo v | .opaqueInfo v => pushExprDeps v.value clean s | .inductInfo v => v.ctors.foldl (pushUnseen clean) s
  | .ctorInfo v => if withRecAll then pushUnseen clean s v.name else s | .recInfo v => if withRecAll then v.all.foldl (pushUnseen clean) s else s | _ => s
mutual
def callees : Lean.IR.FnBody → Array Name → Array Name
  | .vdecl _ _ e b, acc => callees b (match e with | .fap c _ | .pap c _ => acc.push c | _ => acc)
  | .jdecl _ _ v b, acc => callees b (callees v acc)
  | .case _ _ _ alts, acc => calleesAlts alts.toList acc
  | .set _ _ _ b, acc | .setTag _ _ b, acc | .uset _ _ _ b, acc | .sset _ _ _ _ _ b, acc
  | .inc _ _ _ _ b, acc | .dec _ _ _ _ b, acc | .del _ b, acc => callees b acc
  | .ret _, acc | .jmp _ _, acc | .unreachable, acc => acc

def calleesAlts : List Lean.IR.Alt → Array Name → Array Name
  | [], acc => acc | .ctor _ b :: rest, acc | .default b :: rest, acc => calleesAlts rest (callees b acc)
end

def needTcPrivPrefix : String := "__QED_NEED_TC_PRIV__:"

private def extractPrivateTcMod? (n : Name) : Option Name :=
  if !Lean.isPrivateName n then none
  else
    let s := n.toString
    if !s.startsWith "_private." then none
    else match ((s.drop 9).toString).splitOn ".0." with
      | modStr :: _ =>
          let m := modStr.toName
          let r := m.getRoot
          if r == `Init || r == `Std then some m else none
      | _ => none

@[inline] private def missingPrivateTcMod? (env : Environment) (checked : Std.HashSet Name) (n : Name) : Option Name :=
  if env.contains n then none
  else match extractPrivateTcMod? n with
    | some pm => if checked.contains pm then none else some pm
    | none => none

private def pushIrCallees (env : Environment) (n : Name) (clean : Std.HashSet Name) (stack : Array Name) : Array Name :=
  match Lean.IR.findEnvDecl env n with
  | some (.fdecl (body := b) ..) => (callees b #[]).foldl (pushUnseen clean) stack
  | _ => stack
private def pushValAndImplDeps (env : Environment) (n : Name) (ci? : Option ConstantInfo) (clean : Std.HashSet Name) (stack : Array Name) : Array Name :=
  let s := (Compiler.getImplementedBy? env n).elim stack (pushUnseen clean stack)
  match ci? with
  | some (.defnInfo v) | some (.opaqueInfo v) => pushExprDeps v.value clean s
  | some (.axiomInfo _) | none =>
      let dm := definingModule env n
      if isToolchainModule dm || dm.isAnonymous then
        pushIrCallees env (Name.str n "_redArg") clean (pushIrCallees env n clean s)
      else s
  | _ => s

private def isAllowedToolchainPartialBase (c : Name) : Bool :=
  let base := match c with | .str p "_unsafe_rec" => p | n => n
  base == `Nat.toSubDigitsAux || base == `Nat.toSuperDigitsAux || base == `Lean.Name.needsNoEscapeAsciiRest || isWfFixLeaf false base

private def isExportedTcTotalAux (env : Environment) (declName : Name) : Bool :=
  match declName with
  | .str root "_unsafe_rec" =>
      (Lean.declRangeExt.find? env declName).isNone &&
      (Compiler.getImplementedBy? env root).isNone &&
      env.getModuleIdxFor? declName == env.getModuleIdxFor? root &&
      Lean.getOriginalConstKind? env root == some .defn
  | _ => false

def isDirectBadTcPartialInMod (env : Environment) (c : Name) : Bool :=
  !withPriv isAllowedToolchainPartialBase c &&
  match env.find? c with
  | some (.opaqueInfo _) => !Lean.isExtern env c && env.contains (Name.str c "_unsafe_rec")
  | some (.defnInfo dv) =>
      dv.safety == .partial && !isTotalCompilerAux env c &&
      !(match c with
        | .str root "_unsafe_rec" =>
            (Lean.declRangeExt.find? env c).isNone &&
            (Compiler.getImplementedBy? env root).isNone &&
            env.getModuleIdxFor? c == env.getModuleIdxFor? root &&
            (match env.find? root with | some (.defnInfo rdv) => rdv.safety == .safe | _ => false)
        | _ => false)
  | _ => false

private def owningKernelConst? (env : Environment) : Name → Option Name
  | .anonymous => none | n => if env.contains n then some n else match n with | .str p _ | .num p _ => owningKernelConst? env p | .anonymous => none

private def isForbiddenTcPartialCore (env : Environment) (c : Name) : Bool :=
  !withPriv isAllowedToolchainPartialBase c &&
  match env.find? c with
  | some (.opaqueInfo _) => !Lean.isExtern env c && env.contains (Name.str c "_unsafe_rec")
  | some (.defnInfo dv) =>
      dv.safety == .partial && !isTotalCompilerAux env c && !isExportedTcTotalAux env c
  | some (.axiomInfo _) =>
      !Lean.isExtern env c &&
      match Lean.getOriginalConstKind? env c with
      | some .opaque => env.contains (Name.str c "_unsafe_rec")
      | _ => isUnsafeRecName c && !isExportedTcTotalAux env c
  | _ => false

def isForbiddenToolchainPartial (env : Environment) (c : Name)
    (privTcPartials : Std.HashSet Name := {}) : Bool :=
  let dm := definingModule env c
  if dm.isAnonymous then
    let r := c.getRoot
    if r == `Lean || r == `Lake then true
    else if !privTcPartials.isEmpty && hasNamePrefix privTcPartials.contains c then true
    else match owningKernelConst? env c with
      | some owner => isToolchainModule (definingModule env owner) && isForbiddenTcPartialCore env owner
      | none => false
  else
    isToolchainModule dm &&
    match env.find? c with
    | some _ => isForbiddenTcPartialCore env c
    | none =>
        (!privTcPartials.isEmpty && hasNamePrefix privTcPartials.contains c) ||
        match owningKernelConst? env c with
        | some owner => isToolchainModule (definingModule env owner) && isForbiddenTcPartialCore env owner
        | none => false
private def forbiddenCustomClass (c : Name) : Bool := c == `Std.Iterator || c == `Std.IteratorLoop || c == `Std.Stream || c == `Std.PRange.UpwardEnumerable
private def metaAliasAllowlist : Std.HashSet Name := mkNameSet "
  Lean.MacroM Lean.Macro Lean.CoreM Lean.Meta.MetaM Lean.Elab.Command.CommandElabM Lean.Elab.Command.CommandElab
  Lean.Elab.Term.TermElabM Lean.Elab.Term.TermElab Lean.Elab.Tactic.TacticM Lean.Elab.Tactic.Tactic
  Lean.PrettyPrinter.Formatter Lean.PrettyPrinter.Parenthesizer Lean.PrettyPrinter.Unexpander Lean.PrettyPrinter.Delaborator.Delab"
private def stripTypeBinders : Expr → Expr | .forallE _ _ b _ | .lam _ _ b _ | .mdata _ b => stripTypeBinders b | e => e
private def unfoldReturnHead (env : Environment) (stop : Name → Bool) (e : Expr) (fuel : Nat := 16) : Except String (Option Name) :=
  let e0 := stripTypeBinders ((stripTypeBinders e).headBeta)
  match e0 with
  | .letE _ _ v b _ => match fuel with | 0 => .error "type alias unfolding exceeded depth limit in `let` binder" | f + 1 => unfoldReturnHead env stop (b.instantiate1 v) f
  | _ => match e0.getAppFn.consumeMData with
    | .const c _ =>
        if stop c then .ok (some c)
        else match env.find? c with
        | some (.defnInfo dv) => match fuel with | 0 => .error s!"type alias unfolding exceeded depth limit at `{c}`" | f + 1 => unfoldReturnHead env stop (dv.value.beta e0.getAppArgs) f
        | _ => .ok (some c)
    | _ => .ok none
private def hasMetaReturnType (env : Environment) (e : Expr) : Bool :=
  match unfoldReturnHead env (fun c => isMetaNamespaceConst env c && metaAliasAllowlist.contains c) e with | .ok (some c) => isMetaNamespaceConst env c | _ => false
private def csimpErr (declName modName : Name) : String := s!"kernel gate: `@[csimp]` declaration `{declName}` in `{modName}` is forbidden outside framework modules"

private def collectCSimpData (env : Environment) : Option (Name × Name) × Std.HashMap Name (Array Name) :=
  let step (modName : Name) (e : Lean.Compiler.CSimp.Entry) (acc : Option (Name × Name) × Std.HashMap Name (Array Name)) :=
    let bad := acc.1.orElse fun _ => if !isToolchainModule modName && !isFrameworkModule modName then some (modName, e.thmName) else none
    let cur := acc.2.getD e.fromDeclName #[]; (bad, if cur.contains e.toDeclName then acc.2 else acc.2.insert e.fromDeclName (cur.push e.toDeclName))
  let acc := env.header.moduleNames.size.fold (init := (none, {})) fun modIdx _ acc =>
    (Lean.Compiler.CSimp.ext.ext.getModuleEntries env modIdx).foldl (init := acc) fun a sc =>
      step env.header.moduleNames[modIdx]! (match sc with | .global e | .scoped _ e => e) a
  (Lean.Compiler.CSimp.ext.getState env).map.toList.foldl (init := acc) fun a (_, e) => step (definingModule env e.thmName) e a
private def verifyCSimpClean (env : Environment) : Except String (Std.HashMap Name (Array Name)) :=
  let (bad?, repls) := collectCSimpData env; bad?.elim (.ok repls) fun (modName, declName) => .error (csimpErr declName modName)

@[inline] private def hasOwnerMarker (env : Environment) (owner marker : Name) : Bool := !owner.isAnonymous && env.contains (owner ++ marker)

private def forbiddenServerRlsExact : Std.HashSet Name := mkNameSet "
  Qed.Server.AuthToken.mk Qed.Server.AuthToken.ofRaw Qed.Server.AuthToken.ofUser Qed.Server.AuthToken.ofPrincipal
  Qed.Server.RequestCtx.withAuth Qed.Server.RequestCtx.forUser Qed.Server.RequestCtx.forPrincipal
  Qed.Server.Eval.setUser Qed.Server.Eval.setRole Qed.Server.Eval.setSession Qed.Server.Eval.setPrincipal
  Qed.Server.ServerJob.mk Qed.Server.VerifiedJob.mk Qed.Server.ServerJob.runM Qed.Server.ServerJob.runWorkM?
  Qed.Server.ServerJob.toIoJob Qed.Server.IoJob.runOnce Qed.Server.IoJob.runWorkOnce
  Qed.Server.runServerJobs Qed.Server.spawnServerJobs
  Qed.Server.MonadServer.exec Qed.Server.MonadServer.dbExec Qed.Server.MonadServer.dbTxBegin
  Qed.Server.MonadServer.dbTxExec Qed.Server.MonadServer.dbTxCommit Qed.Server.MonadServer.dbTxRollback
  Qed.Server.ServerEffect.dbExec Qed.Server.ServerEffect.dbTxBegin Qed.Server.ServerEffect.dbTxExec
  Qed.Server.ServerEffect.dbTxCommit Qed.Server.ServerEffect.dbTxRollback
  Qed.Server.Db.execDbMaybeTx Qed.Server.Db.DbConfig.forPostgresUrl Qed.Server.Db.PgHandle.mk
  Qed.Server.Native.mkNativeServerInst Qed.Server.Native.mkNativeServerInstWith
  Qed.Server.Native.instMonadServerIO Qed.Server.Native.migrateDatabase
  Qed.Server.Native.execRawOnTransport Qed.Server.Native.execDdlOnTransport Qed.Server.Native.execPgTxBegin"

private def isNsPrefix (pfx : Name) : Name → Bool
  | .anonymous => false
  | n => if n == pfx then true else match n with | .str p _ | .num p _ => isNsPrefix pfx p | .anonymous => false

private def isServerEffectMatchSplitter (env : Environment) (n : Name) (val : Expr) : Bool :=
  (Lean.declRangeExt.find? env n).isNone && Lean.isPrivateName n &&
  let u := Lean.privateToUserName n
  isNsPrefix `Qed.Server.ServerEffect u && (u.toString.contains "splitter" || u.toString.contains "_sparseCasesOn_") &&
  !exprHasConst (fun c => c == `Qed.Server.MonadServer.exec || isNsPrefix `Qed.Server.Prim c || isNsPrefix `Qed.Server.Db.PgWire c) val
private def isDbExecDdlName (n : Name) : Bool :=
  n == `Qed.Server.MonadServer.dbExecDdl || n == `Qed.Server.ServerEffect.dbExecDdl

private def isDbEnsureSchemaDecl (env : Environment) : Name → Bool
  | .str dbOwner "ensureSchema" => hasOwnerMarker env dbOwner `_qed_database_marker
  | _ => false

private def isServerRlsForbiddenBase (env : Environment) (ownerDecl : Name) (transitive : Bool) (c : Name) : Bool :=
  let check1 (n : Name) : Bool :=
    forbiddenServerRlsExact.contains n ||
    isNsPrefix `Qed.Server.Prim n ||
    isNsPrefix `Qed.Server.Db.PgWire n ||
    (isDbExecDdlName n && (transitive || !isDbEnsureSchemaDecl env ownerDecl))
  withPriv (hasNamePrefix check1) c

private def dbVerifiedOpNames : Std.HashSet Name := mkNameSet "
  Qed.Server.Db.dbRunRows Qed.Server.Db.dbRunOneRow Qed.Server.Db.dbSelectProj Qed.Server.Db.dbFindOneProj
  Qed.Server.Db.dbCount Qed.Server.Db.dbSumNat Qed.Server.Db.dbSumInt Qed.Server.Db.dbAggOpt Qed.Server.Db.dbGroupAgg
  Qed.Server.Db.dbMultiAgg Qed.Server.Db.dbMultiAggOne Qed.Server.Db.dbWindowSelect Qed.Server.Db.dbWindowFindOne
  Qed.Server.Db.dbSetOpSelect Qed.Server.Db.dbSetOpFindOne Qed.Server.Db.dbRecurseSelect Qed.Server.Db.dbRecurseFindOne
  Qed.Server.Db.dbDelete Qed.Server.Db.dbInsert Qed.Server.Db.dbInsertOrIgnore Qed.Server.Db.dbInsertMany
  Qed.Server.Db.dbUpsert Qed.Server.Db.dbJoinSelect Qed.Server.Db.dbJoinFindOne"

private def restrictedServerExact : Std.HashSet Name := mkNameSet "
  Qed.Server.Db.dbRunChecked Qed.Server.Db.dbRun Qed.Server.Db.DbConfig.mk Qed.Server.dbRunTx
  Qed.Server.ServerJob.mkSystem Qed.Server.VerifiedJob.mkSystem Qed.Server.verifyRouteAuth"

@[inline] private def isDbVerifiedOpName (c : Name) : Bool := dbVerifiedOpNames.contains c
@[inline] private def isRestrictedServerConst (c : Name) : Bool :=
  restrictedServerExact.contains c || dbVerifiedOpNames.contains c || isNsPrefix `Qed.Server.RouteAuthSpec c

private def peelValWrap (e : Expr) (fuel : Nat := 16) : Expr :=
  match fuel with
  | 0 => e.consumeMData
  | f + 1 =>
      let e := e.consumeMData
      let fn := e.getAppFn.consumeMData
      let args := e.getAppArgs
      match fn with
      | .const `Qed.Lang.QedVal.val _ => if args.size == 4 then peelValWrap args[3]! f else e
      | .const ``id _ => if args.size == 2 then peelValWrap args[1]! f else e
      | .const ``Int.ofNat _ => if args.size == 1 then peelValWrap args[0]! f else e
      | .const ``Nat.cast _ => if args.size == 3 then peelValWrap args[2]! f else e
      | .const `Qed.Lang.QedSeqLit.ofList _ => if args.size == 4 then peelValWrap args[3]! f else e
      | _ => e

private def extractStrLit? (e : Expr) : Option String :=
  match (peelValWrap e).consumeMData with | .lit (.strVal s) => some s | _ => none

private def extractSqlIdent? (e : Expr) : Option String :=
  let e := e.consumeMData
  if e.getAppFn.consumeMData.isConstOf `Qed.Server.Db.SqlIdent.mk && e.getAppArgs.size >= 1 then
    extractStrLit? e.getAppArgs[0]!
  else none

private def extractBoolLit? (e : Expr) : Option Bool :=
  match (peelValWrap e).consumeMData with
  | .const ``Bool.true _ => some true | .const ``Bool.false _ => some false | _ => none

private def extractNatLit? (e : Expr) (fuel : Nat := 16) : Option Nat :=
  match fuel with
  | 0 => none
  | f + 1 =>
      let e := (peelValWrap e).consumeMData
      match e with
      | .lit (.natVal n) => some n
      | .const ``Nat.zero _ => some 0
      | _ =>
          let fn := e.getAppFn.consumeMData; let args := e.getAppArgs
          if fn.isConstOf ``OfNat.ofNat && args.size >= 2 then extractNatLit? args[1]! f
          else if fn.isConstOf ``Nat.succ && args.size == 1 then (extractNatLit? args[0]! f).map (· + 1)
          else none

private def extractListElems? (e : Expr) (fuel : Nat := 1024) : Option (Array Expr) :=
  let rec go (cur : Expr) (acc : Array Expr) : Nat → Option (Array Expr)
    | 0 => none
    | f + 1 =>
        let cur := (peelValWrap cur).consumeMData
        let fn := cur.getAppFn.consumeMData; let args := cur.getAppArgs
        if fn.isConstOf ``List.nil then some acc
        else if fn.isConstOf ``List.cons && args.size == 3 then go args[2]! (acc.push args[1]!) f
        else none
  go e #[] fuel

private def extractOpt? (e : Expr) : Option (Option Expr) :=
  let e := (peelValWrap e).consumeMData
  let fn := e.getAppFn.consumeMData; let args := e.getAppArgs
  if fn.isConstOf ``Option.none then some none
  else if fn.isConstOf ``Option.some && args.size == 2 then some (some args[1]!)
  else none

private def extractPair? (e : Expr) : Option (Expr × Expr) :=
  let e := (peelValWrap e).consumeMData
  let fn := e.getAppFn.consumeMData; let args := e.getAppArgs
  if fn.isConstOf ``Prod.mk && args.size == 4 then some (args[2]!, args[3]!) else none

private def extractStrListFromConst? (env : Environment) (c : Name) : Option (Array String) :=
  match env.find? c with
  | some (.defnInfo dv) => (extractListElems? dv.value).bind fun xs => xs.mapM extractStrLit?
  | _ => none

private def extractSqlIdentListFromConst? (env : Environment) (c : Name) : Option (Array String) :=
  match env.find? c with
  | some (.defnInfo dv) => (extractListElems? dv.value).bind fun xs => xs.mapM extractSqlIdent?
  | _ => none

private def extractAuthCtx? (e : Expr) : Option Expr :=
  let e := e.consumeMData
  match e with
  | .proj `Qed.Server.RequestCtx 3 ctx => some ctx.consumeMData
  | _ =>
      let fn := e.getAppFn.consumeMData; let args := e.getAppArgs
      if fn.isConstOf `Qed.Server.RequestCtx.auth && args.size == 1 then some args[0]!.consumeMData else none

private def extractDbConfigOwner? (env : Environment) (e : Expr) : Option Name :=
  match e.consumeMData with
  | .const (.str dbOwner "config") _ => if hasOwnerMarker env dbOwner `_qed_database_marker then some dbOwner else none
  | _ => none

private def fieldProjName? (env : Environment) (e : Expr) : Option (Expr × String) :=
  let e := (peelValWrap e).consumeMData
  match e with
  | .proj structName idx base =>
      ((Lean.getStructureFields env structName)[idx]?).map fun fld => (base.consumeMData, fld.toString)
  | _ =>
      let fn := e.getAppFn.consumeMData; let args := e.getAppArgs
      match fn with
      | .const (.str structName fld) _ =>
          if args.size == 1 && Lean.isStructure env structName && (Lean.getStructureFields env structName).contains (Name.mkSimple fld) then
            some (args[0]!.consumeMData, fld)
          else none
      | _ => none

private def isHardcodedSecretExpr (e : Expr) (fuel : Nat := 12) : Bool :=
  match fuel with
  | 0 => false
  | f + 1 =>
      let e := (peelValWrap e).consumeMData
      match e with
      | .lit (.strVal _) => true
      | _ =>
          let fn := e.getAppFn.consumeMData; let args := e.getAppArgs
          if fn.isConstOf `Qed.Server.ToSecretStr.toSecretStr && args.size >= 3 then isHardcodedSecretExpr args[2]! f
          else if fn.isConstOf `Qed.Secret.expose && args.size == 1 then isHardcodedSecretExpr args[0]! f
          else if fn.isConstOf `Qed.Secret.ofString && args.size == 1 then isHardcodedSecretExpr args[0]! f
          else false

private structure SqlMatchCtx where
  env        : Environment
  dbOwner    : Name := .anonymous
  ctxExpr?   : Option Expr := none
  sqlDepth   : Nat := 0
  leanDepth  : Nat := 0
  sqlToLean  : Array (Option Nat) := #[]
  rowScopes  : Array (Option String × Nat) := #[]
  snapLevel? : Option Nat := none

private def SqlMatchCtx.pushSharedBinder (c : SqlMatchCtx) : SqlMatchCtx :=
  { c with sqlDepth := c.sqlDepth + 1, leanDepth := c.leanDepth + 1, sqlToLean := c.sqlToLean.push (some c.leanDepth) }

private def SqlMatchCtx.pushRowScope (c : SqlMatchCtx) (qual? : Option String) : SqlMatchCtx :=
  { c with leanDepth := c.leanDepth + 1, rowScopes := c.rowScopes.push (qual?, c.leanDepth) }

private def SqlMatchCtx.pushLeanBinder (c : SqlMatchCtx) : SqlMatchCtx :=
  { c with leanDepth := c.leanDepth + 1 }

private def outerExprEq (c : SqlMatchCtx) (localD : Nat) (eSql eLean : Expr) : Nat → Bool
  | 0 => false
  | f + 1 =>
      let eSql := (peelValWrap eSql).consumeMData
      let eLean := (peelValWrap eLean).consumeMData
      match eSql, eLean with
      | .bvar i, .bvar j =>
          if i < localD then j == i
          else
            let si := i - localD
            if si < c.sqlDepth then
              let sqlLvl := c.sqlDepth - 1 - si
              match c.sqlToLean[sqlLvl]? with
              | some (some lLvl) => j >= localD && j - localD < c.leanDepth && c.leanDepth - 1 - (j - localD) == lLvl
              | _ => false
            else
              let outerIdx := si - c.sqlDepth
              j >= localD + c.leanDepth && j - localD - c.leanDepth == outerIdx
      | .fvar a, .fvar b => a == b
      | .mvar a, .mvar b => a == b
      | .sort u, .sort v => u == v
      | .lit a, .lit b => a == b
      | .const c1 _, .const c2 _ => c1 == c2
      | .app f1 a1, .app f2 a2 => outerExprEq c localD f1 f2 f && outerExprEq c localD a1 a2 f
      | .lam _ t1 b1 _, .lam _ t2 b2 _ | .forallE _ t1 b1 _, .forallE _ t2 b2 _ =>
          outerExprEq c localD t1 t2 f && outerExprEq c (localD + 1) b1 b2 f
      | .letE _ t1 v1 b1 _, .letE _ t2 v2 b2 _ =>
          outerExprEq c localD t1 t2 f && outerExprEq c localD v1 v2 f && outerExprEq c (localD + 1) b1 b2 f
      | .proj n1 i1 s1, .proj n2 i2 s2 => n1 == n2 && i1 == i2 && outerExprEq c localD s1 s2 f
      | _, _ =>
          match fieldProjName? c.env eSql, fieldProjName? c.env eLean with
          | some (b1, fld1), some (b2, fld2) => fld1 == fld2 && outerExprEq c localD b1 b2 f
          | _, _ => false

private def unwrapSqlParamVal? (e : Expr) : Option Expr :=
  let e := (peelValWrap e).consumeMData
  let fn := e.getAppFn.consumeMData; let args := e.getAppArgs
  if fn.isConstOf `Qed.Server.Db.ToSql.toSql && args.size == 3 then some args[2]!
  else if fn.isConstOf `Qed.Server.Db.toSqlLike && args.size == 5 then some args[4]!
  else if fn.isConstOf `Qed.Server.Db.SqlVal.text && args.size == 1 then some args[0]!
  else if fn.isConstOf `Qed.Server.Db.SqlVal.bool && args.size == 1 then some args[0]!
  else if fn.isConstOf `Qed.Server.Db.SqlVal.int && args.size == 1 then some args[0]!
  else if fn.isConstOf `Qed.Server.Db.SqlVal.ofFloat && args.size == 1 then some args[0]!
  else if fn.isConstOf `Qed.Server.Db.SqlVal.bytes && args.size == 1 then some args[0]!
  else none

private def unwrapToSqlList? (e : Expr) : Option Expr :=
  let e := (peelValWrap e).consumeMData
  let fn := e.getAppFn.consumeMData; let args := e.getAppArgs
  if fn.isConstOf `Qed.Server.Db.ToSqlList.toSqlList && args.size == 3 then some args[2]! else none

private def unwrapOptSome? (e : Expr) : Option Expr :=
  let e := (peelValWrap e).consumeMData
  let fn := e.getAppFn.consumeMData; let args := e.getAppArgs
  if fn.isConstOf ``Option.some && args.size == 2 then some args[1]! else none

private def isOptNoneExpr (e : Expr) : Bool :=
  (peelValWrap e).consumeMData.getAppFn.consumeMData.isConstOf ``Option.none

private def extractDecideInner? (e : Expr) : Option Expr :=
  let e := (peelValWrap e).consumeMData
  let fn := e.getAppFn.consumeMData; let args := e.getAppArgs
  if (fn.isConstOf ``decide || fn.isConstOf ``Decidable.decide) && args.size >= 1 then some args[0]! else none

private def extractBoolIte? (e : Expr) : Option (Expr × Expr × Expr × Bool) :=
  let e := (peelValWrap e).consumeMData
  let fn := e.getAppFn.consumeMData; let args := e.getAppArgs
  let unwrapEqTrue (condP : Expr) : Expr :=
    let condP := condP.consumeMData
    if condP.getAppFn.consumeMData.isConstOf ``Eq && condP.getAppArgs.size == 3 && extractBoolLit? condP.getAppArgs[2]! == some true then
      condP.getAppArgs[1]!
    else condP
  if fn.isConstOf ``ite && args.size == 5 then some (unwrapEqTrue args[1]!, args[3]!, args[4]!, false)
  else if fn.isConstOf ``dite && args.size == 5 then some (unwrapEqTrue args[1]!, args[3]!, args[4]!, true)
  else if fn.isConstOf ``cond && args.size == 4 then some (args[1]!, args[2]!, args[3]!, false)
  else none

private def unwrapPropNotEq? (e : Expr) : Option (Expr × Expr) :=
  let e := (peelValWrap e).consumeMData
  let fn := e.getAppFn.consumeMData; let args := e.getAppArgs
  if fn.isConstOf ``Ne && args.size == 3 then some (args[1]!, args[2]!)
  else if fn.isConstOf ``Not && args.size == 1 then
    let inner := args[0]!.consumeMData
    if inner.getAppFn.consumeMData.isConstOf ``Eq && inner.getAppArgs.size == 3 then some (inner.getAppArgs[1]!, inner.getAppArgs[2]!)
    else none
  else none

private def outerCondEq (c : SqlMatchCtx) (sc lc : Expr) : Nat → Bool
  | 0 => false
  | f + 1 =>
      let sc := (peelValWrap sc).consumeMData
      let lc := (peelValWrap lc).consumeMData
      if outerExprEq c 0 sc lc 512 then true
      else
        let sFn := sc.getAppFn.consumeMData; let sArgs := sc.getAppArgs
        let lFn := lc.getAppFn.consumeMData; let lArgs := lc.getAppArgs
        if sFn.isConstOf ``Bool.and && sArgs.size == 2 && lFn.isConstOf ``And && lArgs.size == 2 then
          outerCondEq c sArgs[0]! lArgs[0]! f && outerCondEq c sArgs[1]! lArgs[1]! f
        else if sFn.isConstOf ``Bool.or && sArgs.size == 2 && lFn.isConstOf ``Or && lArgs.size == 2 then
          outerCondEq c sArgs[0]! lArgs[0]! f && outerCondEq c sArgs[1]! lArgs[1]! f
        else if sFn.isConstOf ``Bool.not && sArgs.size == 1 && lFn.isConstOf ``Not && lArgs.size == 1 then
          outerCondEq c sArgs[0]! lArgs[0]! f
        else if sFn.isConstOf ``BEq.beq && sArgs.size == 4 && lFn.isConstOf ``Eq && lArgs.size == 3 then
          outerExprEq c 0 sArgs[2]! lArgs[1]! 512 && outerExprEq c 0 sArgs[3]! lArgs[2]! 512
        else if sFn.isConstOf ``bne && sArgs.size == 4 then
          match unwrapPropNotEq? lc with
          | some (a, b) => outerExprEq c 0 sArgs[2]! a 512 && outerExprEq c 0 sArgs[3]! b 512
          | none => false
        else if let some p := extractDecideInner? sc then
          outerExprEq c 0 p lc 512
        else false

private def extractSnapTableList? (c : SqlMatchCtx) (e : Expr) : Option String :=
  match c.snapLevel? with
  | none => none
  | some sLvl =>
      match fieldProjName? c.env e with
      | some (.bvar j, tbl) => if j < c.leanDepth && c.leanDepth - 1 - j == sLvl then some tbl else none
      | _ => none

private def matchRowCol (c : SqlMatchCtx) (qual? : Option String) (col : String) (eLean : Expr) : Bool :=
  match fieldProjName? c.env eLean with
  | some (.bvar j, fld) =>
      fld == col && j < c.leanDepth &&
      let lvl := c.leanDepth - 1 - j
      c.rowScopes.any fun (q?, rLvl) => rLvl == lvl && (qual?.isNone || q? == qual?)
  | _ => false

private def extractLeanBinCmp? (e : Expr) (fuel : Nat := 4) : Option (Name × Expr × Expr) :=
  match fuel with
  | 0 => none
  | f + 1 =>
      let e := (peelValWrap e).consumeMData
      let fn := e.getAppFn.consumeMData; let args := e.getAppArgs
      if fn.isConstOf ``BEq.beq && args.size == 4 then some (`eq, args[2]!, args[3]!)
      else if fn.isConstOf ``bne && args.size == 4 then some (`ne, args[2]!, args[3]!)
      else if fn.isConstOf ``Float.beq && args.size == 2 then some (`eq, args[0]!, args[1]!)
      else if fn.isConstOf ``Bool.not && args.size == 1 then
        match extractLeanBinCmp? args[0]! f with
        | some (`eq, a, b) => some (`ne, a, b)
        | _ => none
      else if let some p := extractDecideInner? e then
        let p := p.consumeMData; let pfn := p.getAppFn.consumeMData; let pargs := p.getAppArgs
        if pfn.isConstOf ``Eq && pargs.size == 3 then some (`eq, pargs[1]!, pargs[2]!)
        else if pfn.isConstOf ``Ne && pargs.size == 3 then some (`ne, pargs[1]!, pargs[2]!)
        else if pfn.isConstOf ``LT.lt && pargs.size == 4 then some (`lt, pargs[2]!, pargs[3]!)
        else if pfn.isConstOf ``LE.le && pargs.size == 4 then some (`le, pargs[2]!, pargs[3]!)
        else if pfn.isConstOf ``GT.gt && pargs.size == 4 then some (`gt, pargs[2]!, pargs[3]!)
        else if pfn.isConstOf ``GE.ge && pargs.size == 4 then some (`ge, pargs[2]!, pargs[3]!)
        else none
      else none

private def extractLeanArith? (e : Expr) : Option (Name × Expr × Expr) :=
  let e := (peelValWrap e).consumeMData
  let fn := e.getAppFn.consumeMData; let args := e.getAppArgs
  if fn.isConstOf ``HAdd.hAdd && args.size == 6 then some (`add, args[4]!, args[5]!)
  else if fn.isConstOf ``HSub.hSub && args.size == 6 then some (`sub, args[4]!, args[5]!)
  else if fn.isConstOf ``HMul.hMul && args.size == 6 then some (`mul, args[4]!, args[5]!)
  else if (fn.isConstOf ``Nat.add || fn.isConstOf ``Int.add || fn.isConstOf ``Float.add) && args.size == 2 then some (`add, args[0]!, args[1]!)
  else if (fn.isConstOf ``Nat.sub || fn.isConstOf ``Int.sub || fn.isConstOf ``Float.sub) && args.size == 2 then some (`sub, args[0]!, args[1]!)
  else if (fn.isConstOf ``Nat.mul || fn.isConstOf ``Int.mul || fn.isConstOf ``Float.mul) && args.size == 2 then some (`mul, args[0]!, args[1]!)
  else none

private def isCasesOrMatchName : Name → Bool
  | .str _ s => s == "casesOn" || s.startsWith "match_"
  | _ => false

private def findTrailingLamsStart (args : Array Expr) : Nat → Nat
  | 0 => 0
  | i + 1 => if args[i]!.consumeMData.isLambda then findTrailingLamsStart args i else i + 1

private def extractCasesCall? (e : Expr) : Option (Expr × Array Expr) :=
  let e := (peelValWrap e).consumeMData
  let fn := e.getAppFn.consumeMData; let args := e.getAppArgs
  match fn with
  | .const nm _ =>
      if !isCasesOrMatchName nm then none
      else if nm == ``Option.casesOn && args.size == 5 then some (args[2]!, #[args[3]!, args[4]!])
      else if args.size >= 3 then
        let i := findTrailingLamsStart args args.size
        if i >= 1 && i < args.size then some (args[i - 1]!, args.extract i args.size) else none
      else none
  | _ => none

private def peelSharedLams (c : SqlMatchCtx) (a b : Expr) : Nat → SqlMatchCtx × Expr × Expr
  | 0 => (c, a, b)
  | r + 1 => match a.consumeMData, b.consumeMData with
      | .lam _ _ ab _, .lam _ _ bb _ => peelSharedLams c.pushSharedBinder ab bb r
      | a', b' => (c, a', b')

private def extractStrPred2? (qedNm leanNm : Name) (lFn : Expr) (lArgs : Array Expr) : Option (Expr × Expr) :=
  if lFn.isConstOf qedNm && lArgs.size == 2 then some (lArgs[0]!, lArgs[1]!)
  else if lFn.isConstOf leanNm && lArgs.size >= 3 then some (lArgs[lArgs.size - 3]!, lArgs[lArgs.size - 2]!)
  else if lFn.isConstOf leanNm && lArgs.size == 2 then some (lArgs[0]!, lArgs[1]!)
  else none

private def sqlOrdBinOp? : Name → Option (Name × Name)
  | `Qed.Server.Db.SqlBinOp.lt => some (`lt, `gt) | `Qed.Server.Db.SqlBinOp.le => some (`le, `ge)
  | `Qed.Server.Db.SqlBinOp.gt => some (`gt, `lt) | `Qed.Server.Db.SqlBinOp.ge => some (`ge, `le)
  | _ => none

private def sqlArithBinOp? : Name → Option Name
  | `Qed.Server.Db.SqlBinOp.add => some `add | `Qed.Server.Db.SqlBinOp.sub => some `sub | `Qed.Server.Db.SqlBinOp.mul => some `mul | _ => none

private def extractStrAppend? (e : Expr) : Option (Expr × Expr) :=
  let e := (peelValWrap e).consumeMData
  let fn := e.getAppFn.consumeMData; let args := e.getAppArgs
  if fn.isConstOf ``HAppend.hAppend && args.size == 6 then some (args[4]!, args[5]!)
  else if fn.isConstOf ``String.append && args.size == 2 then some (args[0]!, args[1]!)
  else none

private def matchFtsDocCols (c : SqlMatchCtx) (cols : Array String) (docE : Expr) : Bool :=
  let rec go (n : Nat) (e : Expr) : Bool :=
    match n with
    | 0 => false
    | 1 => matchRowCol c none cols[0]! e
    | k + 1 =>
        match extractStrAppend? e with
        | some (leftWithSp, lastColE) =>
            matchRowCol c none cols[k]! lastColE &&
            match extractStrAppend? leftWithSp with
            | some (pfxE, spE) => extractStrLit? spE == some " " && go k pfxE
            | none => false
        | none => false
  go cols.size docE

private def unwrapCoalesceScrut (e : Expr) : Expr :=
  let e := (peelValWrap e).consumeMData
  let fn := e.getAppFn.consumeMData; let args := e.getAppArgs
  if fn.isConstOf `Qed.QedCoalesce.toOption && args.size == 4 then args[3]! else e

private def isIdLamExpr (e : Expr) : Bool :=
  match e.consumeMData with
  | .lam _ _ (.bvar 0) _ => true
  | _ => false

private def findDbRlsFnSpec? (env : Environment) (dbOwner : Name) (sqlNm : String) : Option (String × Nat) :=
  if dbOwner.isAnonymous || !hasOwnerMarker env dbOwner `_qed_database_marker then none
  else match env.find? (dbOwner ++ `config) with
    | some (.defnInfo dv) =>
        let v := dv.value.consumeMData
        if v.getAppFn.consumeMData.isConstOf `Qed.Server.Db.DbConfig.mk && v.getAppArgs.size == 12 then
          (extractListElems? v.getAppArgs[11]!).bind fun elems =>
            elems.findSome? fun elem =>
              let e := elem.consumeMData
              if e.getAppFn.consumeMData.isConstOf `Qed.Server.Db.RlsFnSchema.mk && e.getAppArgs.size == 4 then
                match extractStrLit? e.getAppArgs[0]!, extractStrLit? e.getAppArgs[1]!, extractListElems? e.getAppArgs[2]! with
                | some fnName, some sNm, some pTys => if sNm == sqlNm then some (fnName, pTys.size) else none
                | _, _, _ => none
              else none
        else none
    | _ => none

private def extractRlsFnArgs (e : Expr) : Nat → Option (Array Expr)
  | 0 => none
  | f + 1 =>
      let e := e.consumeMData
      let fn := e.getAppFn.consumeMData; let args := e.getAppArgs
      if fn.isConstOf `Qed.Server.Db.SqlExpr.rlsArgPair && args.size == 2 then
        (extractRlsFnArgs args[1]! f).map fun rest => #[args[0]!] ++ rest
      else some #[e]

private def betaApplyDef (v : Expr) (args : Array Expr) : Option Expr :=
  let rec go (e : Expr) (i : Nat) : Option Expr :=
    if h : i < args.size then
      match e.consumeMData with
      | .lam _ _ b _ => go (b.instantiate1 args[i]) (i + 1)
      | _ => none
    else some e
  go v 0

private def sqlExprMatchesLean (c : SqlMatchCtx) (sqlE leanE : Expr) : Nat → Bool
  | 0 => false
  | f + 1 =>
      let sqlE := sqlE.consumeMData.headBeta
      let leanE := (peelValWrap leanE).consumeMData.headBeta
      if let .letE _ _ v b _ := sqlE then
        sqlExprMatchesLean c (b.instantiate1 v) leanE f
      else if let .letE _ _ v b _ := leanE then
        sqlExprMatchesLean c sqlE (b.instantiate1 v) f
      else
        let sFn := sqlE.getAppFn.consumeMData; let sArgs := sqlE.getAppArgs
        let lFn := leanE.getAppFn.consumeMData; let lArgs := leanE.getAppArgs
        match sFn with
        | .const `Qed.Server.Db.SqlExpr.litTrue _ => extractBoolLit? leanE == some true
        | .const `Qed.Server.Db.SqlExpr.litFalse _ => extractBoolLit? leanE == some false
        | .const `Qed.Server.Db.SqlExpr.col _ =>
            sArgs.size == 1 && (extractSqlIdent? sArgs[0]!).any (matchRowCol c none · leanE)
        | .const `Qed.Server.Db.SqlExpr.qualCol _ =>
            sArgs.size == 2 && match extractSqlIdent? sArgs[0]!, extractSqlIdent? sArgs[1]! with
              | some q, some col => matchRowCol c (some q) col leanE | _, _ => false
        | .const `Qed.Server.Db.SqlExpr.strLen _ =>
            sArgs.size == 1 && lArgs.size == 1 &&
            (lFn.isConstOf ``String.length || lFn.isConstOf ``ByteArray.size || lFn.isConstOf ``String.utf8ByteSize) &&
            sqlExprMatchesLean c sArgs[0]! lArgs[0]! f
        | .const `Qed.Server.Db.SqlExpr.lower _ =>
            sArgs.size == 1 &&
            ((lArgs.size == 1 && (lFn.isConstOf ``String.toLower || lFn.isConstOf `Qed.Str.toLower) && sqlExprMatchesLean c sArgs[0]! lArgs[0]! f) ||
             (lArgs.size == 3 && lFn.isConstOf `Qed.QedCaseConv.toLower && sqlExprMatchesLean c sArgs[0]! lArgs[2]! f))
        | .const `Qed.Server.Db.SqlExpr.upper _ =>
            sArgs.size == 1 &&
            ((lArgs.size == 1 && (lFn.isConstOf ``String.toUpper || lFn.isConstOf `Qed.Str.toUpper) && sqlExprMatchesLean c sArgs[0]! lArgs[0]! f) ||
             (lArgs.size == 3 && lFn.isConstOf `Qed.QedCaseConv.toUpper && sqlExprMatchesLean c sArgs[0]! lArgs[2]! f))
        | .const `Qed.Server.Db.SqlExpr.param _ =>
            sArgs.size == 1 && (unwrapSqlParamVal? sArgs[0]!).any fun v => outerExprEq c 0 v leanE 512
        | .const `Qed.Server.Db.SqlExpr.not _ =>
            sArgs.size == 1 && lArgs.size == 1 && (lFn.isConstOf ``Bool.not || lFn.isConstOf ``not) &&
            sqlExprMatchesLean c sArgs[0]! lArgs[0]! f
        | .const `Qed.Server.Db.SqlExpr.isNull _ =>
            sArgs.size == 1 &&
            ((lFn.isConstOf ``Option.isNone && lArgs.size == 2 && sqlExprMatchesLean c sArgs[0]! lArgs[1]! f) ||
             match extractLeanBinCmp? leanE with
             | some (`eq, a, b) =>
                 (isOptNoneExpr b && sqlExprMatchesLean c sArgs[0]! a f) ||
                 (isOptNoneExpr a && sqlExprMatchesLean c sArgs[0]! b f)
             | _ => false)
        | .const `Qed.Server.Db.SqlExpr.isNotNull _ =>
            sArgs.size == 1 &&
            ((lFn.isConstOf ``Option.isSome && lArgs.size == 2 && sqlExprMatchesLean c sArgs[0]! lArgs[1]! f) ||
             match extractLeanBinCmp? leanE with
             | some (`ne, a, b) =>
                 (isOptNoneExpr b && sqlExprMatchesLean c sArgs[0]! a f) ||
                 (isOptNoneExpr a && sqlExprMatchesLean c sArgs[0]! b f)
             | _ => false)
        | .const `Qed.Server.Db.SqlExpr.startsWith _ =>
            sArgs.size == 2 && (extractStrPred2? `Qed.Str.startsWith ``String.startsWith lFn lArgs).any fun (a, b) =>
              sqlExprMatchesLean c sArgs[0]! a f && sqlExprMatchesLean c sArgs[1]! b f
        | .const `Qed.Server.Db.SqlExpr.contains _ =>
            sArgs.size == 2 &&
            (((extractStrPred2? `Qed.Str.contains `String.contains lFn lArgs <|> extractStrPred2? `Qed.Str.containsBytes `String.contains lFn lArgs).any fun (a, b) =>
                sqlExprMatchesLean c sArgs[0]! a f && sqlExprMatchesLean c sArgs[1]! b f) ||
             (lFn.isConstOf `Qed.Lang.QedMem.mem && lArgs.size == 5 &&
                sqlExprMatchesLean c sArgs[0]! lArgs[4]! f && sqlExprMatchesLean c sArgs[1]! lArgs[3]! f))
        | .const `Qed.Server.Db.SqlExpr.like _ =>
            sArgs.size == 2 &&
            match extractStrPred2? `Qed.Str.endsWith ``String.endsWith lFn lArgs with
            | some (a, b) =>
                let p := sArgs[1]!.consumeMData
                p.getAppFn.consumeMData.isConstOf `Qed.Server.Db.SqlExpr.param && p.getAppArgs.size == 1 &&
                let ew := p.getAppArgs[0]!.consumeMData
                ew.getAppFn.consumeMData.isConstOf `Qed.Server.Db.endsWithLikeVal && ew.getAppArgs.size == 1 &&
                sqlExprMatchesLean c sArgs[0]! a f && outerExprEq c 0 ew.getAppArgs[0]! b 512
            | none => (lFn.isConstOf `Qed.Str.like || lFn.isConstOf `String.like) && lArgs.size == 2 &&
                sqlExprMatchesLean c sArgs[0]! lArgs[0]! f && sqlExprMatchesLean c sArgs[1]! lArgs[1]! f
        | .const `Qed.Server.Db.SqlExpr.ilike _ =>
            sArgs.size == 2 && (lFn.isConstOf `Qed.Str.ilike || lFn.isConstOf `String.ilike) && lArgs.size == 2 &&
            sqlExprMatchesLean c sArgs[0]! lArgs[0]! f && sqlExprMatchesLean c sArgs[1]! lArgs[1]! f
        | .const `Qed.Server.Db.SqlExpr.inList _ =>
            sArgs.size == 2 && (unwrapToSqlList? sArgs[1]!).any fun sqlXs =>
              let checkPair (elem xs : Expr) : Bool := sqlExprMatchesLean c sArgs[0]! elem f && outerExprEq c 0 sqlXs xs 512
              if lFn.isConstOf `Qed.Lang.qedInList && lArgs.size == 4 then checkPair lArgs[2]! lArgs[3]!
              else if (lFn.isConstOf `Qed.QedMem.mem || lFn.isConstOf `Qed.Lang.QedMem.mem) && lArgs.size == 5 then checkPair lArgs[3]! lArgs[4]!
              else if (lFn.isConstOf ``List.contains || lFn.isConstOf ``Array.contains || lFn.isConstOf ``List.elem || lFn.isConstOf ``Array.elem) && lArgs.size >= 4 then
                checkPair lArgs[lArgs.size - 1]! lArgs[lArgs.size - 2]!
              else false
        | .const `Qed.Server.Db.SqlExpr.existsSubquery _ =>
            sArgs.size == 3 && lFn.isConstOf ``List.any && lArgs.size == 3 &&
            match extractSqlIdent? sArgs[0]!, extractSqlIdent? sArgs[1]!, extractSnapTableList? c lArgs[1]!, lArgs[2]!.consumeMData with
            | some subTbl, some al, some leanTbl, .lam _ _ lBody _ =>
                subTbl == leanTbl && sqlExprMatchesLean (c.pushRowScope (some al)) sArgs[2]! lBody f
            | _, _, _, _ => false
        | .const `Qed.Server.Db.SqlExpr.rlsFnCall0 _ | .const `Qed.Server.Db.SqlExpr.rlsFnCall _ =>
            let isZero := sFn.isConstOf `Qed.Server.Db.SqlExpr.rlsFnCall0
            if (if isZero then sArgs.size != 2 else sArgs.size != 3) then false
            else
              let fbE := if isZero then sArgs[1]! else sArgs[2]!
              let sqlArgs? := if isZero then some #[] else extractRlsFnArgs sArgs[1]! 64
              match extractSqlIdent? sArgs[0]!, sqlArgs?, c.snapLevel?, c.ctxExpr? with
              | some sqlNm, some sqlArgs, some sLvl, some ctxE =>
                  match findDbRlsFnSpec? c.env c.dbOwner sqlNm with
                  | some (fnName, expArity) =>
                      let boolConst := c.dbOwner ++ Name.mkSimple s!"{fnName}_rlsBool"
                      sqlArgs.size == expArity &&
                      lFn.isConstOf boolConst && lArgs.size == 2 + expArity &&
                      (match lArgs[0]!.consumeMData with
                       | .bvar j => j < c.leanDepth && c.leanDepth - 1 - j == sLvl
                       | _ => false) &&
                      outerExprEq { c with sqlDepth := 0, sqlToLean := #[] } 0 ctxE lArgs[1]! 512 &&
                      ((Array.range expArity).all fun i =>
                        let sa := sqlArgs[i]!; let la := lArgs[2 + i]!
                        sqlExprMatchesLean c sa la f ||
                        (unwrapOptSome? la).any (sqlExprMatchesLean c sa · f) ||
                        (let saC := sa.consumeMData
                         saC.getAppFn.consumeMData.isConstOf `Qed.Server.Db.SqlExpr.param &&
                         saC.getAppArgs.size == 1 &&
                         saC.getAppArgs[0]!.consumeMData.isConstOf `Qed.Server.Db.SqlVal.null &&
                         isOptNoneExpr la)) &&
                      match c.env.find? boolConst with
                      | some (.defnInfo dv) => (betaApplyDef dv.value lArgs).any (sqlExprMatchesLean c fbE · f)
                      | _ => false
                  | none => false
              | _, _, _, _ => false
        | .const `Qed.Server.Db.SqlExpr.fn1 _ =>
            if sArgs.size != 2 then false
            else match sArgs[0]!.consumeMData.constName? with
              | some `Qed.Server.Db.SqlFn1.neg =>
                  (lFn.isConstOf ``Neg.neg && lArgs.size == 3 && sqlExprMatchesLean c sArgs[1]! lArgs[2]! f) ||
                  ((lFn.isConstOf ``Int.neg || lFn.isConstOf ``Float.neg) && lArgs.size == 1 && sqlExprMatchesLean c sArgs[1]! lArgs[0]! f)
              | some `Qed.Server.Db.SqlFn1.arrLen =>
                  lFn.isConstOf ``Array.size && lArgs.size == 2 && sqlExprMatchesLean c sArgs[1]! lArgs[1]! f
              | _ => false
        | .const `Qed.Server.Db.SqlExpr.fn2 _ =>
            if sArgs.size != 3 then false
            else
              let (sl, sr) := (sArgs[1]!, sArgs[2]!)
              match sArgs[0]!.consumeMData.constName? with
              | some `Qed.Server.Db.SqlFn2.coalesce =>
                  if lFn.isConstOf ``Option.getD && lArgs.size == 3 then
                    sqlExprMatchesLean c sl lArgs[1]! f && sqlExprMatchesLean c sr lArgs[2]! f
                  else if let some (scrut, alts) := extractCasesCall? leanE then
                    alts.size == 2 && sqlExprMatchesLean c sl (unwrapCoalesceScrut scrut) f &&
                    let matchNoneBr (b : Expr) : Bool :=
                      sqlExprMatchesLean c sr b f ||
                      match b.consumeMData with | .lam _ _ bb _ => sqlExprMatchesLean c.pushLeanBinder sr bb f | _ => false
                    (isIdLamExpr alts[0]! && matchNoneBr alts[1]!) || (isIdLamExpr alts[1]! && matchNoneBr alts[0]!)
                  else false
              | some `Qed.Server.Db.SqlFn2.regex =>
                  (lFn.isConstOf `Qed.Str.regexMatch || lFn.isConstOf `String.matches) && lArgs.size == 2 &&
                  sqlExprMatchesLean c sl lArgs[0]! f && sqlExprMatchesLean c sr lArgs[1]! f
              | some `Qed.Server.Db.SqlFn2.iregex =>
                  (lFn.isConstOf `Qed.Str.iregexMatch || lFn.isConstOf `String.imatches) && lArgs.size == 2 &&
                  sqlExprMatchesLean c sl lArgs[0]! f && sqlExprMatchesLean c sr lArgs[1]! f
              | some `Qed.Server.Db.SqlFn2.jsonbGetText =>
                  lFn.isConstOf `Qed.Json.getText && lArgs.size == 2 && sqlExprMatchesLean c sl lArgs[0]! f && sqlExprMatchesLean c sr lArgs[1]! f
              | some `Qed.Server.Db.SqlFn2.jsonbHasKey =>
                  lFn.isConstOf `Qed.Json.hasKey && lArgs.size == 2 && sqlExprMatchesLean c sl lArgs[0]! f && sqlExprMatchesLean c sr lArgs[1]! f
              | some `Qed.Server.Db.SqlFn2.jsonbContains =>
                  (lFn.isConstOf `Qed.Json.contains && lArgs.size == 2 && sqlExprMatchesLean c sl lArgs[0]! f && sqlExprMatchesLean c sr lArgs[1]! f) ||
                  (lFn.isConstOf `Qed.Lang.QedMem.mem && lArgs.size == 5 && sqlExprMatchesLean c sl lArgs[4]! f && sqlExprMatchesLean c sr lArgs[3]! f)
              | some `Qed.Server.Db.SqlFn2.arrElemIn =>
                  if (lFn.isConstOf `Qed.QedMem.mem || lFn.isConstOf `Qed.Lang.QedMem.mem) && lArgs.size == 5 then
                    sqlExprMatchesLean c sl lArgs[3]! f && sqlExprMatchesLean c sr lArgs[4]! f
                  else if lFn.isConstOf `Qed.Lang.qedInList && lArgs.size == 4 then
                    sqlExprMatchesLean c sl lArgs[2]! f && sqlExprMatchesLean c sr lArgs[3]! f
                  else if (lFn.isConstOf ``Array.contains || lFn.isConstOf ``Array.elem) && lArgs.size >= 4 then
                    sqlExprMatchesLean c sl lArgs[lArgs.size - 1]! f && sqlExprMatchesLean c sr lArgs[lArgs.size - 2]! f
                  else false
              | some `Qed.Server.Db.SqlFn2.arrContains =>
                  lFn.isConstOf `Array.containsAll && lArgs.size == 4 && sqlExprMatchesLean c sl lArgs[2]! f && sqlExprMatchesLean c sr lArgs[3]! f
              | some `Qed.Server.Db.SqlFn2.arrOverlaps =>
                  lFn.isConstOf `Array.overlaps && lArgs.size == 4 && sqlExprMatchesLean c sl lArgs[2]! f && sqlExprMatchesLean c sr lArgs[3]! f
              | some `Qed.Server.Db.SqlFn2.trgmSim =>
                  (lFn.isConstOf `Qed.Str.similar || lFn.isConstOf `String.similar) && lArgs.size == 2 &&
                  sqlExprMatchesLean c sl lArgs[0]! f && sqlExprMatchesLean c sr lArgs[1]! f
              | some `Qed.Server.Db.SqlFn2.vecCosine =>
                  lFn.isConstOf `Qed.Vector.cosineDistance && lArgs.size == 3 && sqlExprMatchesLean c sl lArgs[1]! f && sqlExprMatchesLean c sr lArgs[2]! f
              | some `Qed.Server.Db.SqlFn2.vecL2 =>
                  lFn.isConstOf `Qed.Vector.l2Distance && lArgs.size == 3 && sqlExprMatchesLean c sl lArgs[1]! f && sqlExprMatchesLean c sr lArgs[2]! f
              | some `Qed.Server.Db.SqlFn2.vecIp =>
                  lFn.isConstOf `Qed.Vector.innerProduct && lArgs.size == 3 && sqlExprMatchesLean c sl lArgs[1]! f && sqlExprMatchesLean c sr lArgs[2]! f
              | _ => false
        | .const `Qed.Server.Db.SqlExpr.ftsMatch _ | .const `Qed.Server.Db.SqlExpr.ftsRank _ =>
            let isRank := sFn.isConstOf `Qed.Server.Db.SqlExpr.ftsRank
            sArgs.size == 3 &&
            match (extractListElems? sArgs[1]!).bind (·.mapM extractSqlIdent?) with
            | some colNames =>
                let dq? :=
                  if !isRank && lFn.isConstOf `String.search && lArgs.size == 3 then some (lArgs[0]!, lArgs[1]!)
                  else if !isRank && lFn.isConstOf `Qed.Str.ftsMatch && lArgs.size == 2 then some (lArgs[0]!, lArgs[1]!)
                  else if isRank && lFn.isConstOf `String.searchRank && lArgs.size == 3 then some (lArgs[0]!, lArgs[1]!)
                  else if isRank && lFn.isConstOf `Qed.Str.ftsRank && lArgs.size == 2 then some (lArgs[0]!, lArgs[1]!)
                  else none
                match dq? with
                | some (docE, qE) => matchFtsDocCols c colNames docE && sqlExprMatchesLean c sArgs[2]! qE f
                | none => false
            | none => false
        | .const `Qed.Server.Db.sqlEqSome _ =>
            sArgs.size == 5 &&
            let (inSql, optVal, isNe?) := (sArgs[2]!, sArgs[3]!, extractBoolLit? sArgs[4]!)
            match isNe?, extractLeanBinCmp? leanE with
            | some false, some (`eq, a, b) | some true, some (`ne, a, b) =>
                ((unwrapOptSome? a).any (sqlExprMatchesLean c inSql · f) && outerExprEq c 0 optVal b 512) ||
                ((unwrapOptSome? b).any (sqlExprMatchesLean c inSql · f) && outerExprEq c 0 optVal a 512)
            | _, _ => false
        | .const `Qed.Server.Db.SqlExpr.binOp _ =>
            if sArgs.size != 3 then false
            else
              let opNm := sArgs[0]!.consumeMData.constName?
              let (sl, sr) := (sArgs[1]!, sArgs[2]!)
              match opNm with
              | some `Qed.Server.Db.SqlBinOp.and =>
                  lFn.isConstOf ``Bool.and && lArgs.size == 2 &&
                  sqlExprMatchesLean c sl lArgs[0]! f && sqlExprMatchesLean c sr lArgs[1]! f
              | some `Qed.Server.Db.SqlBinOp.or =>
                  if lFn.isConstOf ``Bool.or && lArgs.size == 2 then
                    sqlExprMatchesLean c sl lArgs[0]! f && sqlExprMatchesLean c sr lArgs[1]! f
                  else if let some (lc, lt, le, isDep) := extractBoolIte? leanE then
                    -- Row-dependent `if c then t else e` lowers to `(c AND t) OR (NOT c AND e)`
                    let slF := sl.consumeMData; let srF := sr.consumeMData
                    let checkBranch (sB lB : Expr) : Bool :=
                      if !isDep then sqlExprMatchesLean c sB lB f
                      else match lB.consumeMData with | .lam _ _ b _ => sqlExprMatchesLean c.pushLeanBinder sB b f | _ => false
                    slF.getAppFn.consumeMData.isConstOf `Qed.Server.Db.SqlExpr.binOp && slF.getAppArgs.size == 3 &&
                    slF.getAppArgs[0]!.consumeMData.isConstOf `Qed.Server.Db.SqlBinOp.and &&
                    srF.getAppFn.consumeMData.isConstOf `Qed.Server.Db.SqlExpr.binOp && srF.getAppArgs.size == 3 &&
                    srF.getAppArgs[0]!.consumeMData.isConstOf `Qed.Server.Db.SqlBinOp.and &&
                    let nCond := srF.getAppArgs[1]!.consumeMData
                    nCond.getAppFn.consumeMData.isConstOf `Qed.Server.Db.SqlExpr.not && nCond.getAppArgs.size == 1 &&
                    sqlExprMatchesLean c slF.getAppArgs[1]! lc f &&
                    sqlExprMatchesLean c nCond.getAppArgs[0]! lc f &&
                    checkBranch slF.getAppArgs[2]! lt &&
                    checkBranch srF.getAppArgs[2]! le
                  else if let some (`ne, a, b) := extractLeanBinCmp? leanE then
                    -- Row-dependent `some(a) != b` lowers to `isNull b OR (a != b)`
                    let slF := sl.consumeMData; let srF := sr.consumeMData
                    slF.getAppFn.consumeMData.isConstOf `Qed.Server.Db.SqlExpr.isNull && slF.getAppArgs.size == 1 &&
                    srF.getAppFn.consumeMData.isConstOf `Qed.Server.Db.SqlExpr.binOp && srF.getAppArgs.size == 3 &&
                    srF.getAppArgs[0]!.consumeMData.isConstOf `Qed.Server.Db.SqlBinOp.ne &&
                    (((unwrapOptSome? a).any (sqlExprMatchesLean c srF.getAppArgs[1]! · f) &&
                      sqlExprMatchesLean c srF.getAppArgs[2]! b f && sqlExprMatchesLean c slF.getAppArgs[0]! b f) ||
                     ((unwrapOptSome? b).any (sqlExprMatchesLean c srF.getAppArgs[2]! · f) &&
                      sqlExprMatchesLean c srF.getAppArgs[1]! a f && sqlExprMatchesLean c slF.getAppArgs[0]! a f))
                  else false
              | some `Qed.Server.Db.SqlBinOp.eq =>
                  match extractLeanBinCmp? leanE with
                  | some (`eq, a, b) =>
                      let matchSide (s x : Expr) := sqlExprMatchesLean c s x f || (unwrapOptSome? x).any (sqlExprMatchesLean c s · f)
                      matchSide sl a && matchSide sr b
                  | _ => false
              | some `Qed.Server.Db.SqlBinOp.ne =>
                  match extractLeanBinCmp? leanE with
                  | some (`ne, a, b) => sqlExprMatchesLean c sl a f && sqlExprMatchesLean c sr b f
                  | _ => false
              | some op =>
                  if let some (sameOp, flipOp) := sqlOrdBinOp? op then
                    match extractLeanBinCmp? leanE with
                    | some (lop, a, b) =>
                        (lop == sameOp && sqlExprMatchesLean c sl a f && sqlExprMatchesLean c sr b f) ||
                        (lop == flipOp && sqlExprMatchesLean c sl b f && sqlExprMatchesLean c sr a f)
                    | none => false
                  else if let some arithOp := sqlArithBinOp? op then
                    match extractLeanArith? leanE with
                    | some (lop, a, b) => lop == arithOp && sqlExprMatchesLean c sl a f && sqlExprMatchesLean c sr b f
                    | none => false
                  else false
              | none => false
        | _ =>
            if let some (sc, st, se, sDep) := extractBoolIte? sqlE then
              match extractBoolIte? leanE with
              | some (lc, lt, le, lDep) =>
                  let matchBr (sb lb : Expr) : Bool :=
                    match sDep, lDep with
                    | false, false => sqlExprMatchesLean c sb lb f
                    | false, true => match lb.consumeMData with | .lam _ _ b _ => sqlExprMatchesLean c.pushLeanBinder sb b f | _ => false
                    | true, true =>
                        match sb.consumeMData, lb.consumeMData with
                        | .lam _ _ sb' _, .lam _ _ lb' _ => sqlExprMatchesLean c.pushSharedBinder sb' lb' f | _, _ => false
                    | true, false => false
                  outerCondEq c sc lc 16 && matchBr st lt && matchBr se le
              | none => false
            else if let some (sScrut, sAlts) := extractCasesCall? sqlE then
              match extractCasesCall? leanE with
              | some (lScrut, lAlts) =>
                  sAlts.size == lAlts.size && outerExprEq c 0 sScrut lScrut 512 &&
                  (sAlts.zip lAlts).all fun (sa, la) =>
                    let (cc, a', b') := peelSharedLams c sa la 32
                    sqlExprMatchesLean cc a' b' f
              | none => false
            else false

private def extractRowPredGoal? (dbOwner : Name) (tblName : String) (pExpr : Expr) :
    Option (Bool × Expr × Expr × Nat) :=
  let tblPrefix := dbOwner ++ Name.mkSimple tblName
  let rowInvConst := tblPrefix ++ `RowInv
  let checkInner (isCross : Bool) (depth : Nat) (e : Expr) : Option (Bool × Expr × Expr × Nat) :=
    match e.consumeMData with
    | .forallE _ rowInvTy (.forallE _ predEqTy concl _) _ =>
        let rFn := rowInvTy.consumeMData.getAppFn.consumeMData
        let rArgs := rowInvTy.consumeMData.getAppArgs
        let pEq := predEqTy.consumeMData
        if rFn.isConstOf rowInvConst && rArgs.size == 1 && rArgs[0]!.consumeMData == .bvar 0 &&
           pEq.getAppFn.consumeMData.isConstOf ``Eq && pEq.getAppArgs.size == 3 &&
           extractBoolLit? pEq.getAppArgs[2]! == some true then
          some (isCross, pEq.getAppArgs[1]!.headBeta, concl.consumeMData, depth + 2)
        else none
    | _ => none
  match pExpr.consumeMData with
  | .forallE _ ty1 (.forallE _ ty2 rest _) _ =>
      if ty1.consumeMData.isConstOf (dbOwner ++ `Snap) && ty2.consumeMData.isConstOf tblPrefix then
        checkInner true 2 rest
      else if ty1.consumeMData.isConstOf tblPrefix then
        checkInner false 1 (.forallE `_ ty2 rest .default)
      else none
  | _ => none

private def checkPolicyApp (tblPrefix : Name) (allowedLeaves : Array String) (isCross : Bool)
    (expectedCtx : Expr) (conclDepth : Nat) (expectedRow : Expr) (e : Expr) : Option String :=
  let e := e.consumeMData
  let fn := e.getAppFn.consumeMData; let args := e.getAppArgs
  let liftedCtx := expectedCtx.liftLooseBVars 0 conclDepth
  match fn with
  | .const (.str parent leaf) _ =>
      if parent != tblPrefix || !allowedLeaves.contains leaf then none
      else if args.size == 2 && args[0]!.consumeMData == liftedCtx && args[1]!.headBeta.consumeMData == expectedRow then some leaf
      else if isCross && args.size == 3 && args[0]!.consumeMData == .bvar (conclDepth - 1) &&
              args[1]!.consumeMData == liftedCtx && args[2]!.headBeta.consumeMData == expectedRow then some leaf
      else none
  | _ => none

private def collectColReadOrChain (tblPrefix : Name) (isCross : Bool) (expectedCtx : Expr) (conclDepth : Nat)
    (expectedRow : Expr) (e : Expr) : Nat → Option (Array String)
  | 0 => none
  | f + 1 =>
      let e := e.consumeMData
      let fn := e.getAppFn.consumeMData; let args := e.getAppArgs
      if fn.isConstOf ``Or && args.size == 2 then
        match collectColReadOrChain tblPrefix isCross expectedCtx conclDepth expectedRow args[0]! f,
              collectColReadOrChain tblPrefix isCross expectedCtx conclDepth expectedRow args[1]! f with
        | some a, some b => some (a ++ b)
        | _, _ => none
      else
        match fn with
        | .const (.str parent leaf) _ =>
            if parent == tblPrefix && (leaf == "ReadPolicy" || leaf.startsWith "ColReadPolicy_") then
              (checkPolicyApp tblPrefix #[leaf] isCross expectedCtx conclDepth expectedRow e).map (#[·])
            else none
        | _ => none

private def sqlWhereHasTopEqCol (col : String) (sqlW : Expr) : Nat → Bool
  | 0 => false
  | f + 1 =>
      let e := sqlW.consumeMData
      let fn := e.getAppFn.consumeMData; let args := e.getAppArgs
      if fn.isConstOf `Qed.Server.Db.SqlExpr.binOp && args.size == 3 then
        match args[0]!.consumeMData.constName? with
        | some `Qed.Server.Db.SqlBinOp.and => sqlWhereHasTopEqCol col args[1]! f || sqlWhereHasTopEqCol col args[2]! f
        | some `Qed.Server.Db.SqlBinOp.eq =>
            let isTargetCol (x : Expr) :=
              let x := x.consumeMData
              x.getAppFn.consumeMData.isConstOf `Qed.Server.Db.SqlExpr.col && x.getAppArgs.size == 1 && extractSqlIdent? x.getAppArgs[0]! == some col
            let isParam (x : Expr) := x.consumeMData.getAppFn.consumeMData.isConstOf `Qed.Server.Db.SqlExpr.param
            (isTargetCol args[1]! && isParam args[2]!) || (isTargetCol args[2]! && isParam args[1]!)
        | _ => false
      else false

private def mkWhereMatchCtx (env : Environment) (dbOwner : Name) (ctxE : Expr) (tblName : String) (isCross : Bool) : SqlMatchCtx :=
  if isCross then
    { env, dbOwner, ctxExpr? := some ctxE, sqlDepth := 0, leanDepth := 3, sqlToLean := #[], rowScopes := #[(some tblName, 1), (none, 1)], snapLevel? := some 0 }
  else
    { env, dbOwner, ctxExpr? := some ctxE, sqlDepth := 0, leanDepth := 2, sqlToLean := #[], rowScopes := #[(some tblName, 0), (none, 0)], snapLevel? := none }

private def checkFieldColVal (env : Environment) (expectedFld : String) (colE valE expectedBase : Expr) : Bool :=
  extractSqlIdent? colE == some expectedFld &&
  match unwrapSqlParamVal? valE with
  | some v => match fieldProjName? env v with | some (base, fld) => fld == expectedFld && base == expectedBase | none => false
  | none => false

private def verifyRowInsertPairs (env : Environment) (tblPrefix : Name) (newRow pairsExpr : Expr) : Bool :=
  let fields := Lean.getStructureFields env tblPrefix
  let base := newRow.consumeMData
  match extractListElems? pairsExpr with
  | none => false
  | some elems =>
      elems.size == fields.size &&
      let rec go (i : Nat) : Bool :=
        if h : i < elems.size then
          match extractPair? elems[i] with
          | some (colE, valE) => checkFieldColVal env fields[i]!.toString colE valE base && go (i + 1)
          | none => false
        else true
      go 0

private def verifyRowInsertManyEncode (env : Environment) (tblPrefix : Name) (colNamesExpr encodeExpr : Expr) : Bool :=
  let fields := Lean.getStructureFields env tblPrefix
  match extractListElems? colNamesExpr, encodeExpr.consumeMData with
  | some colElems, .lam _ _ body _ =>
      match extractListElems? body with
      | some valElems =>
          colElems.size == fields.size && valElems.size == fields.size &&
          let rec go (i : Nat) : Bool :=
            if h : i < fields.size then
              checkFieldColVal env fields[i]!.toString colElems[i]! valElems[i]! (.bvar 0) && go (i + 1)
            else true
          go 0
      | none => false
  | _, _ => false

private def verifyHavingExpr (allowedCols : Array String) (expectedOp expectedAggCol : Expr) (e : Expr) : Nat → Bool
  | 0 => false
  | f + 1 =>
      let e := e.consumeMData.headBeta
      if let .letE _ _ v b _ := e then verifyHavingExpr allowedCols expectedOp expectedAggCol (b.instantiate1 v) f
      else
        let fn := e.getAppFn.consumeMData; let args := e.getAppArgs
        match fn with
        | .const `Qed.Server.Db.SqlExpr.litTrue _ | .const `Qed.Server.Db.SqlExpr.litFalse _ => args.isEmpty
        | .const `Qed.Server.Db.SqlExpr.param _ => args.size == 1
        | .const `Qed.Server.Db.SqlExpr.col _ => args.size == 1 && (extractSqlIdent? args[0]!).any (allowedCols.contains ·)
        | .const `Qed.Server.Db.SqlExpr.groupAgg _ =>
            args.size == 2 && args[0]!.consumeMData == expectedOp.consumeMData && args[1]!.consumeMData == expectedAggCol.consumeMData
        | .const `Qed.Server.Db.SqlExpr.not _ | .const `Qed.Server.Db.SqlExpr.isNull _ | .const `Qed.Server.Db.SqlExpr.isNotNull _
        | .const `Qed.Server.Db.SqlExpr.strLen _ | .const `Qed.Server.Db.SqlExpr.lower _ | .const `Qed.Server.Db.SqlExpr.upper _ =>
            args.size == 1 && verifyHavingExpr allowedCols expectedOp expectedAggCol args[0]! f
        | .const `Qed.Server.Db.SqlExpr.binOp _ =>
            args.size == 3 && verifyHavingExpr allowedCols expectedOp expectedAggCol args[1]! f && verifyHavingExpr allowedCols expectedOp expectedAggCol args[2]! f
        | .const `Qed.Server.Db.SqlExpr.like _ | .const `Qed.Server.Db.SqlExpr.ilike _
        | .const `Qed.Server.Db.SqlExpr.startsWith _ | .const `Qed.Server.Db.SqlExpr.contains _ =>
            args.size == 2 && verifyHavingExpr allowedCols expectedOp expectedAggCol args[0]! f && verifyHavingExpr allowedCols expectedOp expectedAggCol args[1]! f
        | .const `Qed.Server.Db.SqlExpr.inList _ =>
            args.size == 2 && verifyHavingExpr allowedCols expectedOp expectedAggCol args[0]! f
        | .const `Qed.Server.Db.SqlExpr.fn1 _ =>
            args.size == 2 && verifyHavingExpr allowedCols expectedOp expectedAggCol args[1]! f
        | .const `Qed.Server.Db.SqlExpr.fn2 _ =>
            args.size == 3 && verifyHavingExpr allowedCols expectedOp expectedAggCol args[1]! f && verifyHavingExpr allowedCols expectedOp expectedAggCol args[2]! f
        | .const `Qed.Server.Db.SqlExpr.ftsMatch _ | .const `Qed.Server.Db.SqlExpr.ftsRank _ =>
            args.size == 3 &&
            ((extractListElems? args[1]!).bind (·.mapM extractSqlIdent?)).any (·.all (allowedCols.contains ·)) &&
            verifyHavingExpr allowedCols expectedOp expectedAggCol args[2]! f
        | .const `Qed.Server.Db.sqlEqSome _ =>
            args.size == 5 && verifyHavingExpr allowedCols expectedOp expectedAggCol args[2]! f
        | _ =>
            if let some (_, t, el, isDep) := extractBoolIte? e then
              let chkBr (b : Expr) := if !isDep then verifyHavingExpr allowedCols expectedOp expectedAggCol b f
                else match b.consumeMData with | .lam _ _ bb _ => verifyHavingExpr allowedCols expectedOp expectedAggCol bb f | _ => false
              chkBr t && chkBr el
            else if let some (_, alts) := extractCasesCall? e then
              alts.all fun a =>
                let rec peelLam (x : Expr) : Nat → Bool
                  | 0 => false
                  | r + 1 => match x.consumeMData with | .lam _ _ xb _ => peelLam xb r | x' => verifyHavingExpr allowedCols expectedOp expectedAggCol x' f
                peelLam a 32
            else false

private def collectSqlExprCols (e : Expr) : Nat → Option (Array String)
  | 0 => none
  | f + 1 =>
      let e := e.consumeMData.headBeta
      if let .letE _ _ v b _ := e then collectSqlExprCols (b.instantiate1 v) f
      else
        let fn := e.getAppFn.consumeMData; let args := e.getAppArgs
        match fn with
        | .const `Qed.Server.Db.SqlExpr.litTrue _ | .const `Qed.Server.Db.SqlExpr.litFalse _ => if args.isEmpty then some #[] else none
        | .const `Qed.Server.Db.SqlExpr.param _ => if args.size == 1 then some #[] else none
        | .const `Qed.Server.Db.SqlExpr.col _ => if args.size == 1 then (extractSqlIdent? args[0]!).map (#[·]) else none
        | .const `Qed.Server.Db.SqlExpr.qualCol _ => if args.size == 2 then (extractSqlIdent? args[1]!).map (#[·]) else none
        | .const `Qed.Server.Db.SqlExpr.not _ | .const `Qed.Server.Db.SqlExpr.isNull _ | .const `Qed.Server.Db.SqlExpr.isNotNull _
        | .const `Qed.Server.Db.SqlExpr.strLen _ | .const `Qed.Server.Db.SqlExpr.lower _ | .const `Qed.Server.Db.SqlExpr.upper _ =>
            if args.size == 1 then collectSqlExprCols args[0]! f else none
        | .const `Qed.Server.Db.SqlExpr.fn1 _ => if args.size == 2 then collectSqlExprCols args[1]! f else none
        | .const `Qed.Server.Db.SqlExpr.binOp _ | .const `Qed.Server.Db.SqlExpr.fn2 _ =>
            if args.size == 3 then do
              let a ← collectSqlExprCols args[1]! f; let b ← collectSqlExprCols args[2]! f
              return a ++ b
            else none
        | .const `Qed.Server.Db.SqlExpr.like _ | .const `Qed.Server.Db.SqlExpr.ilike _
        | .const `Qed.Server.Db.SqlExpr.startsWith _ | .const `Qed.Server.Db.SqlExpr.contains _ =>
            if args.size == 2 then do
              let a ← collectSqlExprCols args[0]! f; let b ← collectSqlExprCols args[1]! f
              return a ++ b
            else none
        | .const `Qed.Server.Db.SqlExpr.inList _ => if args.size == 2 then collectSqlExprCols args[0]! f else none
        | .const `Qed.Server.Db.SqlExpr.ftsMatch _ | .const `Qed.Server.Db.SqlExpr.ftsRank _ =>
            if args.size == 3 then do
              let cs ← (extractListElems? args[1]!).bind (·.mapM extractSqlIdent?)
              let qCs ← collectSqlExprCols args[2]! f
              return cs ++ qCs
            else none
        | .const `Qed.Server.Db.SqlExpr.aggExpr _ =>
            if args.size == 2 then
              match extractOpt? args[1]! with
              | some none => some #[]
              | some (some c) => (extractSqlIdent? c).map (#[·])
              | none => none
            else none
        | .const `Qed.Server.Db.SqlExpr.aggFiltered _ =>
            if args.size == 3 then do
              let colCs ← match extractOpt? args[1]! with
                | some none => some #[]
                | some (some c) => (extractSqlIdent? c).map (#[·])
                | none => none
              let fCs ← collectSqlExprCols args[2]! f
              return colCs ++ fCs
            else none
        | .const `Qed.Server.Db.SqlExpr.aggString _ =>
            if args.size == 2 then (extractSqlIdent? args[0]!).map (#[·]) else none
        | .const `Qed.Server.Db.sqlEqSome _ => if args.size == 5 then collectSqlExprCols args[2]! f else none
        | _ =>
            if let some (_, t, el, isDep) := extractBoolIte? e then
              let chkBr (b : Expr) := if !isDep then collectSqlExprCols b f
                else match b.consumeMData with | .lam _ _ bb _ => collectSqlExprCols bb f | _ => none
              do return (← chkBr t) ++ (← chkBr el)
            else if let some (_, alts) := extractCasesCall? e then
              alts.foldlM (init := #[]) fun acc a => do
                let rec peelLam (x : Expr) : Nat → Option (Array String)
                  | 0 => none
                  | r + 1 => match x.consumeMData with | .lam _ _ xb _ => peelLam xb r | x' => collectSqlExprCols x' f
                return acc ++ (← peelLam a 32)
            else none

private def collectOrderByCols (ob : Expr) : Option (Array String) := do
  let elems ← extractListElems? ob
  elems.mapM fun p => do let (c, _) ← extractPair? p; extractSqlIdent? c

private def collectOrderSpecCols (oEs : Expr) : Option (Array String) := do
  let elems ← extractListElems? oEs
  elems.foldlM (init := #[]) fun acc sp => do
    let sp := sp.consumeMData
    let fn := sp.getAppFn.consumeMData; let args := sp.getAppArgs
    if fn.isConstOf `Qed.Server.Db.SqlOrderSpec.mk && args.size == 3 then
      return acc ++ (← collectSqlExprCols args[0]! 256)
    else none

private def collectAggSpecCols (aggsExpr : Expr) : Option (Array String) := do
  let elems ← extractListElems? aggsExpr
  elems.foldlM (init := #[]) fun acc sp => do
    let sp := sp.consumeMData; let fn := sp.getAppFn.consumeMData; let args := sp.getAppArgs
    if fn.isConstOf `Qed.Server.Db.SqlAggSpec.mk && args.size == 4 then do
      let cCs ← match extractOpt? args[1]! with
        | some none => some #[]
        | some (some c) => (extractSqlIdent? c).map (#[·])
        | none => none
      let fCs ← match extractOpt? args[3]! with
        | some none => some #[]
        | some (some flt) => collectSqlExprCols flt 256
        | none => none
      return acc ++ cCs ++ fCs
    else none

private def collectWinSpecCols (winsExpr : Expr) : Option (Array String) := do
  let elems ← extractListElems? winsExpr
  elems.foldlM (init := #[]) fun acc sp => do
    let sp := sp.consumeMData; let fn := sp.getAppFn.consumeMData; let args := sp.getAppArgs
    if fn.isConstOf `Qed.Server.Db.SqlWinSpec.mk && args.size == 5 then do
      let cCs ← match extractOpt? args[1]! with
        | some none => some #[]
        | some (some c) => (extractSqlIdent? c).map (#[·])
        | none => none
      let pCs ← (extractListElems? args[3]!).bind (·.mapM extractSqlIdent?)
      let oCs ← collectOrderSpecCols args[4]!
      return acc ++ cCs ++ pCs ++ oCs
    else none

private def isSynthWinAlias (s : String) : Bool :=
  s.startsWith "_w" && s.length > 2 && (s.toList.drop 2).all Char.isDigit

private def isSynthAggAlias (s : String) : Bool :=
  s.startsWith "_a" && s.length > 2 && (s.toList.drop 2).all Char.isDigit

private def verifyUpdateSetsMatchNewRow (env : Environment) (tblPrefix : Name) (tblName : String) (isCross : Bool)
    (conclDepth : Nat) (sqlSetsExpr newRowExpr : Expr) : Bool :=
  let fields := Lean.getStructureFields env tblPrefix
  let newRowExpr := newRowExpr.headBeta.consumeMData
  let ctorFn := newRowExpr.getAppFn.consumeMData; let ctorArgs := newRowExpr.getAppArgs
  if !ctorFn.isConstOf (tblPrefix ++ `mk) || ctorArgs.size != fields.size then false
  else
    match extractListElems? sqlSetsExpr with
    | none => false
    | some setElems =>
        let rowBvarIdx := conclDepth - (if isCross then 2 else 1)
        let rowLvl := if isCross then 1 else 0
        let mCtx : SqlMatchCtx := { env, sqlDepth := 0, leanDepth := conclDepth, sqlToLean := #[], rowScopes := #[(some tblName, rowLvl), (none, rowLvl)], snapLevel? := if isCross then some 0 else none }
        let setMap? : Option (Std.HashMap String Expr) := setElems.foldlM (init := {}) fun m se => do
          let (colE, rhsE) ← extractPair? se
          let col ← extractSqlIdent? colE
          return m.insert col rhsE
        match setMap? with
        | none => false
        | some setMap =>
          if setMap.size != setElems.size then false
          else
            let rec checkField (i : Nat) : Bool :=
              if h : i < fields.size then
                let fld := fields[i]!.toString
                let arg := ctorArgs[i]!
                let ok := match setMap[fld]? with
                  | some rhsSql => sqlExprMatchesLean mCtx rhsSql arg 256
                  | none =>
                      match fieldProjName? env arg with
                      | some (.bvar j, f2) => f2 == fld && j == rowBvarIdx
                      | _ => false
                ok && checkField (i + 1)
              else true
            checkField 0

private def verifyDbVerifiedCall (env : Environment) (declName modName fnName : Name) (args : Array Expr) : Except String Unit := do
  let err {α : Type} (msg : String) : Except String α := throw s!"rls gate: invalid `{fnName}` call in `{declName}` ({modName}): {msg}"
  let requireCfg (cfgE : Expr) : Except String Name :=
    match extractDbConfigOwner? env cfgE with
    | some dbOwner => .ok dbOwner
    | none => err "`cfg` must be `<Db>.config` from a verified `database`"
  let requireAuthCtx (authE : Expr) : Except String Expr :=
    match extractAuthCtx? authE with
    | some ctxE => .ok ctxE
    | none => err "`auth` must be `ctx.auth` from an authentic `RequestCtx`"
  let checkSimpleSelectPolicy (dbOwner : Name) (tblName : String) (sqlW pExpr ctxE : Expr) (allowedPols : Array String) : Except String Unit := do
    let tblPrefix := dbOwner ++ Name.mkSimple tblName
    let some (isCross, predBody, concl, conclDepth) := extractRowPredGoal? dbOwner tblName pExpr
      | err s!"policy proof obligation for `{tblName}` does not match verified `RowInv → where → Policy` shape"
    let rowBvar := Expr.bvar (conclDepth - (if isCross then 2 else 1))
    unless (checkPolicyApp tblPrefix allowedPols isCross ctxE conclDepth rowBvar concl).isSome do
      err s!"policy proof for `{tblName}` must conclude one of {allowedPols.toList} for the same `ctx` as `auth`"
    unless sqlExprMatchesLean (mkWhereMatchCtx env dbOwner ctxE tblName isCross) sqlW predBody 512 do
      err s!"SQL `WHERE` predicate on `{tblName}` does not match the Lean policy proof predicate"
  let checkSimpleQueryOp (expArity pIdx cfgIdx qIdx authIdx : Nat) (qCtor : Name) (qArity tblIdx whereIdx : Nat) (allowedPols : Array String) : Except String Unit := do
    if args.size != expArity then err s!"expected {expArity} arguments, got {args.size}"
    let dbOwner ← requireCfg args[cfgIdx]!
    let ctxE ← requireAuthCtx args[authIdx]!
    let q := args[qIdx]!.consumeMData; let qFn := q.getAppFn.consumeMData; let qArgs := q.getAppArgs
    unless qFn.isConstOf qCtor && qArgs.size == qArity do err s!"expected `{qCtor}`"
    let some tblName := extractSqlIdent? qArgs[tblIdx]! | err "expected static table identifier"
    checkSimpleSelectPolicy dbOwner tblName qArgs[whereIdx]! args[pIdx]! ctxE allowedPols
  let verifyColPols (tblPrefix : Name) (polLeaves colNames : Array String) (byCheck : String → Array String → Except String Unit) (colCtx : String := "") : Except String Unit := do
    for leaf in polLeaves do
      if leaf != "ReadPolicy" then
        let some allowedCols := extractStrListFromConst? env (tblPrefix ++ Name.mkSimple s!"{leaf}_cols")
          | err s!"missing column metadata for `{tblPrefix}.{leaf}`"
        let byCols := (extractStrListFromConst? env (tblPrefix ++ Name.mkSimple s!"{leaf}_byCols")).getD #[]
        if !byCols.isEmpty then byCheck leaf byCols
        for cn in colNames do
          unless allowedCols.contains cn do
            err s!"column `{cn}`{colCtx} is not authorized by `{tblPrefix}.{leaf}`"
  let checkMultiRowColRead (dbOwner : Name) (tblName : String) (sqlW pExpr ctxE : Expr) (colNames : Array String) (opDesc opShort : String) : Except String Unit := do
    let tblPrefix := dbOwner ++ Name.mkSimple tblName
    let some (isCross, predBody, concl, conclDepth) := extractRowPredGoal? dbOwner tblName pExpr
      | err s!"{opDesc} policy obligation on `{tblName}` malformed"
    unless sqlExprMatchesLean (mkWhereMatchCtx env dbOwner ctxE tblName isCross) sqlW predBody 512 do
      err s!"SQL `WHERE` predicate on `{opShort} {tblName}` does not match Lean proof predicate"
    let rowBvar := Expr.bvar (conclDepth - (if isCross then 2 else 1))
    if (checkPolicyApp tblPrefix #["ReadPolicy"] isCross ctxE conclDepth rowBvar concl).isSome then
      pure ()
    else
      let some polLeaves := collectColReadOrChain tblPrefix isCross ctxE conclDepth rowBvar concl 32
        | err s!"{opDesc} on `{tblName}` must prove `ReadPolicy` or a multi-row `ColReadPolicy` covering referenced columns"
      verifyColPols tblPrefix polLeaves colNames (colCtx := s!" in `{opShort}`") fun leaf _ =>
        err s!"`{tblPrefix}.{leaf}` with `by` columns cannot authorize multi-row `{opShort}`"
  let rec peelPolicyChain (dbOwner : Name) (ctxE : Expr) (opDesc opShort : String) :
      List (String × Expr × Option (Array String)) → Expr → Except String Unit
    | [], _ => err s!"empty {opDesc} list"
    | [(tblName, sqlW, none)], pExpr => checkSimpleSelectPolicy dbOwner tblName sqlW pExpr ctxE #["ReadPolicy"]
    | [(tblName, sqlW, some cols)], pExpr => checkMultiRowColRead dbOwner tblName sqlW pExpr ctxE cols opDesc opShort
    | (tblName, sqlW, cols?) :: rest, pExpr => do
        let pC := pExpr.consumeMData
        unless pC.getAppFn.consumeMData.isConstOf ``And && pC.getAppArgs.size == 2 do
          err s!"{opDesc} policy proof chain missing proof for `{tblName}`"
        match cols? with
        | none => checkSimpleSelectPolicy dbOwner tblName sqlW pC.getAppArgs[0]! ctxE #["ReadPolicy"]
        | some cols => checkMultiRowColRead dbOwner tblName sqlW pC.getAppArgs[0]! ctxE cols opDesc opShort
        peelPolicyChain dbOwner ctxE opDesc opShort rest pC.getAppArgs[1]!
  match fnName with
  | `Qed.Server.Db.dbRunRows | `Qed.Server.Db.dbRunOneRow =>
      if args.size != 18 then err s!"expected 18 arguments, got {args.size}"
      let dbOwner ← requireCfg args[5]!
      let ctxE ← requireAuthCtx args[17]!
      let q := args[6]!.consumeMData; let qFn := q.getAppFn.consumeMData; let qArgs := q.getAppArgs
      if qFn.isConstOf `Qed.Server.Db.SqlQuery.select && qArgs.size == 10 then
        let some tblName := extractSqlIdent? qArgs[0]! | err "expected static table identifier in `SqlQuery.select`"
        checkSimpleSelectPolicy dbOwner tblName qArgs[2]! args[4]! ctxE #["ReadPolicy"]
      else if qFn.isConstOf `Qed.Server.Db.SqlQuery.update && qArgs.size == 4 then
        let some tblName := extractSqlIdent? qArgs[0]! | err "expected static table identifier in `SqlQuery.update`"
        let tblPrefix := dbOwner ++ Name.mkSimple tblName
        let pAll := args[4]!.consumeMData
        unless pAll.getAppFn.consumeMData.isConstOf ``And && pAll.getAppArgs.size == 2 do
          err s!"update policy obligation on `{tblName}` must bundle policy, RowInv, and TransInv proofs"
        let (polP, restP) := (pAll.getAppArgs[0]!.consumeMData, pAll.getAppArgs[1]!.consumeMData)
        unless restP.getAppFn.consumeMData.isConstOf ``And && restP.getAppArgs.size == 2 do
          err s!"update obligation on `{tblName}` missing RowInv/TransInv proofs"
        let (invP, transP) := (restP.getAppArgs[0]!.consumeMData, restP.getAppArgs[1]!.consumeMData)
        let some (isCross, invPred, invConcl, invDepth) := extractRowPredGoal? dbOwner tblName invP
          | err s!"update RowInv obligation on `{tblName}` malformed"
        unless invConcl.getAppFn.consumeMData.isConstOf (tblPrefix ++ `RowInv) && invConcl.getAppArgs.size == 1 do
          err s!"update RowInv obligation on `{tblName}` must conclude `{tblPrefix}.RowInv`"
        let newRowE := invConcl.getAppArgs[0]!.headBeta
        unless sqlExprMatchesLean (mkWhereMatchCtx env dbOwner ctxE tblName isCross) qArgs[2]! invPred 512 do
          err s!"SQL `WHERE` predicate on `update {tblName}` does not match Lean proof predicate"
        unless verifyUpdateSetsMatchNewRow env tblPrefix tblName isCross invDepth qArgs[1]! newRowE do
          err s!"SQL `SET` assignments on `update {tblName}` do not match verified post-update row expression"
        let rowBvar := Expr.bvar (invDepth - (if isCross then 2 else 1))
        let some (tCross, tPred, tConcl, tDepth) := extractRowPredGoal? dbOwner tblName transP
          | err s!"update TransInv obligation on `{tblName}` malformed"
        unless tCross == isCross && tDepth == invDepth && tPred == invPred &&
               tConcl.getAppFn.consumeMData.isConstOf (tblPrefix ++ `TransInv) && tConcl.getAppArgs.size == 2 &&
               tConcl.getAppArgs[0]!.consumeMData == rowBvar && tConcl.getAppArgs[1]!.headBeta == newRowE do
          err s!"update TransInv obligation on `{tblName}` does not match row/set expression"
        if polP.getAppFn.consumeMData.isConstOf ``And && polP.getAppArgs.size == 2 then
          -- Single-state update policy: both old row and new row satisfy UpdatePolicy
          let some (c1, p1, k1, d1) := extractRowPredGoal? dbOwner tblName polP.getAppArgs[0]!
            | err s!"single-state update old-row policy obligation on `{tblName}` malformed"
          let some (c2, p2, k2, d2) := extractRowPredGoal? dbOwner tblName polP.getAppArgs[1]!
            | err s!"single-state update new-row policy obligation on `{tblName}` malformed"
          unless c1 == isCross && c2 == isCross && d1 == invDepth && d2 == invDepth && p1 == invPred && p2 == invPred &&
                 (checkPolicyApp tblPrefix #["UpdatePolicy"] isCross ctxE invDepth rowBvar k1).isSome &&
                 (checkPolicyApp tblPrefix #["UpdatePolicy"] isCross ctxE invDepth newRowE k2.headBeta).isSome do
            err s!"single-state update policy on `{tblName}` must prove `UpdatePolicy` for both old and new rows with matching `ctx`"
        else
          -- Two-state update policy: UpdatePolicy [snap] ctx oldRow newRow
          let some (c1, p1, k1, d1) := extractRowPredGoal? dbOwner tblName polP
            | err s!"two-state update policy obligation on `{tblName}` malformed"
          let liftedCtx := ctxE.liftLooseBVars 0 invDepth
          let kFn := k1.getAppFn.consumeMData; let kArgs := k1.getAppArgs
          let okTwo := c1 == isCross && d1 == invDepth && p1 == invPred && kFn.isConstOf (tblPrefix ++ `UpdatePolicy) &&
            ((!isCross && kArgs.size == 3 && kArgs[0]!.consumeMData == liftedCtx && kArgs[1]!.consumeMData == rowBvar && kArgs[2]!.headBeta == newRowE) ||
             (isCross && kArgs.size == 4 && kArgs[0]!.consumeMData == .bvar (invDepth - 1) && kArgs[1]!.consumeMData == liftedCtx && kArgs[2]!.consumeMData == rowBvar && kArgs[3]!.headBeta == newRowE))
          unless okTwo do err s!"two-state update policy on `{tblName}` must prove `UpdatePolicy` for `(oldRow, newRow)` with matching `ctx`"
      else err "expected `SqlQuery.select` or `SqlQuery.update`"
  | `Qed.Server.Db.dbSelectProj | `Qed.Server.Db.dbFindOneProj =>
      if args.size != 12 then err s!"expected 12 arguments, got {args.size}"
      let dbOwner ← requireCfg args[5]!
      let ctxE ← requireAuthCtx args[11]!
      let q := args[6]!.consumeMData; let qFn := q.getAppFn.consumeMData; let qArgs := q.getAppArgs
      unless qFn.isConstOf `Qed.Server.Db.SqlQuery.select && qArgs.size == 10 do err "expected `SqlQuery.select`"
      let some tblName := extractSqlIdent? qArgs[0]! | err "expected static table identifier"
      let tblPrefix := dbOwner ++ Name.mkSimple tblName
      let some (isCross, predBody, concl, conclDepth) := extractRowPredGoal? dbOwner tblName args[4]!
        | err s!"projected select policy obligation on `{tblName}` malformed"
      unless sqlExprMatchesLean (mkWhereMatchCtx env dbOwner ctxE tblName isCross) qArgs[2]! predBody 512 do
        err s!"SQL `WHERE` predicate on projected select `{tblName}` does not match Lean proof predicate"
      let rowBvar := Expr.bvar (conclDepth - (if isCross then 2 else 1))
      if (checkPolicyApp tblPrefix #["ReadPolicy"] isCross ctxE conclDepth rowBvar concl).isSome then
        pure ()
      else
        let some obCols := collectOrderByCols qArgs[3]! | err "expected static `orderBy` list in projected select"
        let some oExprCols := collectOrderSpecCols qArgs[8]! | err "expected static `orderExprs` list in projected select"
        let some scoreOpt := extractOpt? qArgs[9]! | err "expected static `Option` scoreExpr in projected select"
        let scoreCols ← match scoreOpt with
          | none => pure #[]
          | some se => match collectSqlExprCols se 256 with
              | some cs => pure cs | none => err "projected select `.withScore(...)` contains disallowed SQL expression under column-restricted policy"
        let extraCols := obCols ++ oExprCols ++ scoreCols
        if (checkPolicyApp tblPrefix #["ReadMetaPolicy"] isCross ctxE conclDepth rowBvar concl).isSome then
          unless qArgs[1]!.consumeMData.isConstOf (tblPrefix ++ `metaColumns) do
            err s!"`ReadMetaPolicy` on `{tblName}` may only select `{tblPrefix}.metaColumns`"
          let some metaCols := extractSqlIdentListFromConst? env (tblPrefix ++ `metaColumns)
            | err s!"missing `{tblPrefix}.metaColumns` metadata"
          for cn in extraCols do
            unless metaCols.contains cn do
              err s!"column `{cn}` in `orderBy`/`withScore` is not authorized by `ReadMetaPolicy` on `{tblName}`"
        else
          let some polLeaves := collectColReadOrChain tblPrefix isCross ctxE conclDepth rowBvar concl 32
            | err s!"projected select on `{tblName}` must prove `ReadPolicy`, `ReadMetaPolicy`, or a verified `ColReadPolicy`"
          let some colExprs := extractListElems? qArgs[1]! | err "expected static column list in projected select"
          let some colNames := colExprs.mapM extractSqlIdent? | err "expected static column identifiers in projected select"
          verifyColPols tblPrefix polLeaves (colNames ++ extraCols) fun leaf byCols => do
            unless fnName == `Qed.Server.Db.dbFindOneProj &&
                   (extractOpt? qArgs[4]!).any (fun lim? => lim?.any (fun l => extractNatLit? l == some 1)) do
              err s!"`{tblPrefix}.{leaf}` with `by` columns requires `findOne` (`limit = some 1`)"
            for bc in byCols do
              unless sqlWhereHasTopEqCol bc qArgs[2]! 64 do
                err s!"`{tblPrefix}.{leaf}` requires top-level equality filter on `{bc}`"
  | `Qed.Server.Db.dbCount =>
      if args.size != 9 then err s!"expected 9 arguments, got {args.size}"
      let dbOwner ← requireCfg args[4]!
      let ctxE ← requireAuthCtx args[8]!
      let q := args[5]!.consumeMData; let qFn := q.getAppFn.consumeMData; let qArgs := q.getAppArgs
      unless qFn.isConstOf `Qed.Server.Db.SqlQuery.count && qArgs.size == 3 do err "expected `SqlQuery.count`"
      let some tblName := extractSqlIdent? qArgs[0]! | err "expected static table identifier in `SqlQuery.count`"
      let some distColExprs := extractListElems? qArgs[2]! | err "expected static `distinctCols` list in `SqlQuery.count`"
      if distColExprs.isEmpty then
        checkSimpleSelectPolicy dbOwner tblName qArgs[1]! args[3]! ctxE #["CountPolicy", "ReadPolicy"]
      else
        let some distColNames := distColExprs.mapM extractSqlIdent? | err "expected static distinct column identifiers in `SqlQuery.count`"
        checkMultiRowColRead dbOwner tblName qArgs[1]! args[3]! ctxE distColNames "distinct count" "distinct().count()"
  | `Qed.Server.Db.dbSumNat | `Qed.Server.Db.dbSumInt =>
      checkSimpleQueryOp 9 3 4 5 8 `Qed.Server.Db.SqlQuery.aggregate 4 1 3 #["ReadPolicy"]
  | `Qed.Server.Db.dbAggOpt =>
      checkSimpleQueryOp 13 6 7 8 12 `Qed.Server.Db.SqlQuery.aggregate 4 1 3 #["ReadPolicy"]
  | `Qed.Server.Db.dbGroupAgg =>
      if args.size != 11 then err s!"expected 11 arguments, got {args.size}"
      let dbOwner ← requireCfg args[5]!
      let ctxE ← requireAuthCtx args[10]!
      let q := args[6]!.consumeMData; let qFn := q.getAppFn.consumeMData; let qArgs := q.getAppArgs
      unless qFn.isConstOf `Qed.Server.Db.SqlQuery.groupAggregate && qArgs.size == 9 do err "expected `SqlQuery.groupAggregate`"
      let some tblName := extractSqlIdent? qArgs[1]! | err "expected static table identifier in `SqlQuery.groupAggregate`"
      let some gColExprs := extractListElems? qArgs[2]! | err "expected static group column list in `SqlQuery.groupAggregate`"
      let some gColNames := gColExprs.mapM extractSqlIdent? | err "expected static group column identifiers"
      if gColNames.isEmpty then err "expected at least one group column in `SqlQuery.groupAggregate`"
      let some aggColOpt := extractOpt? qArgs[3]! | err "expected static `Option` aggregate column in `SqlQuery.groupAggregate`"
      let aggCols ← match aggColOpt with
        | none => pure #[]
        | some ac => match extractSqlIdent? ac with | some n => pure #[n] | none => err "expected static aggregate column identifier"
      let some havingOpt := extractOpt? qArgs[8]! | err "expected static `Option` HAVING expression in `SqlQuery.groupAggregate`"
      if let some hExpr := havingOpt then
        unless verifyHavingExpr gColNames qArgs[0]! qArgs[3]! hExpr 256 do
          err s!"`HAVING` clause on `{tblName}` may only reference grouped columns and the query aggregate (no subqueries or ungrouped columns)"
      checkMultiRowColRead dbOwner tblName qArgs[4]! args[4]! ctxE (gColNames ++ aggCols) "`groupBy`" "groupBy"
  | `Qed.Server.Db.dbDelete =>
      checkSimpleQueryOp 9 3 4 5 8 `Qed.Server.Db.SqlQuery.delete 3 0 1 #["DeletePolicy"]
  | `Qed.Server.Db.dbInsert | `Qed.Server.Db.dbInsertOrIgnore =>
      let isIgn := fnName == `Qed.Server.Db.dbInsertOrIgnore
      let expArity := if isIgn then 14 else 15
      if args.size != expArity then err s!"expected {expArity} arguments, got {args.size}"
      let dbOwner ← requireCfg args[5]!
      let ctxE ← requireAuthCtx args[expArity - 1]!
      let q := args[6]!.consumeMData; let qFn := q.getAppFn.consumeMData; let qArgs := q.getAppArgs
      let (tblName, pairsE, guardOptE) ←
        if !isIgn && qFn.isConstOf `Qed.Server.Db.SqlQuery.insert && qArgs.size == 5 then
          let some tn := extractSqlIdent? qArgs[0]! | err "expected static table identifier in `SqlQuery.insert`"
          pure (tn, qArgs[1]!, qArgs[3]!)
        else if isIgn && qFn.isConstOf `Qed.Server.Db.SqlQuery.insertOrIgnore && qArgs.size == 6 then
          let some tn := extractSqlIdent? qArgs[0]! | err "expected static table identifier in `SqlQuery.insertOrIgnore`"
          pure (tn, qArgs[1]!, qArgs[4]!)
        else err "unexpected `SqlQuery` constructor for insert"
      let tblPrefix := dbOwner ++ Name.mkSimple tblName
      let newRowE := args[7]!.consumeMData
      unless args[8]!.consumeMData.isConstOf (tblPrefix ++ `RowInv) do
        err s!"insert `RowInv` must be `{tblPrefix}.RowInv`"
      unless verifyRowInsertPairs env tblPrefix newRowE pairsE do
        err s!"SQL insert column pairs on `{tblName}` do not match verified `newRow`"
      let some guard? := extractOpt? guardOptE | err "expected static `Option` insert guard"
      let pExpr := args[4]!.consumeMData
      match guard? with
      | none =>
          let okDirect :=
            (checkPolicyApp tblPrefix #["InsertPolicy"] false ctxE 0 newRowE pExpr).isSome ||
            match pExpr with
            | .forallE _ ty body _ =>
                ty.consumeMData.isConstOf (dbOwner ++ `Snap) &&
                (checkPolicyApp tblPrefix #["InsertPolicy"] true ctxE 1 (newRowE.liftLooseBVars 0 1) body).isSome
            | _ => false
          unless okDirect do err s!"unguarded insert on `{tblName}` must directly prove `{tblPrefix}.InsertPolicy` for `ctx` and `newRow`"
      | some guardSql =>
          if !isIgn then
            unless extractBoolLit? args[13]! == some true do
              err s!"guarded `dbInsert` on `{tblName}` must set `requireReturning := true`"
          let checkGuarded (isCross : Bool) (depth : Nat) (e : Expr) : Except String Unit := do
            match e.consumeMData with
            | .forallE _ rowInvTy (.forallE _ predEqTy concl _) _ =>
                let liftedRow := newRowE.liftLooseBVars 0 depth
                let rFn := rowInvTy.consumeMData.getAppFn.consumeMData; let rArgs := rowInvTy.consumeMData.getAppArgs
                let pEq := predEqTy.consumeMData
                unless rFn.isConstOf (tblPrefix ++ `RowInv) && rArgs.size == 1 && rArgs[0]!.consumeMData == liftedRow &&
                       pEq.getAppFn.consumeMData.isConstOf ``Eq && pEq.getAppArgs.size == 3 &&
                       extractBoolLit? pEq.getAppArgs[2]! == some true do
                  err s!"guarded insert proof shape on `{tblName}` malformed"
                let conclDepth := depth + 2
                unless (checkPolicyApp tblPrefix #["InsertPolicy"] isCross ctxE conclDepth (newRowE.liftLooseBVars 0 conclDepth) concl).isSome do
                  err s!"guarded insert on `{tblName}` must conclude `{tblPrefix}.InsertPolicy` for matching `ctx` and `newRow`"
                let mCtx : SqlMatchCtx := { env, dbOwner, ctxExpr? := some ctxE, sqlDepth := 0, leanDepth := depth + 1, sqlToLean := #[], rowScopes := #[], snapLevel? := if isCross then some 0 else none }
                unless sqlExprMatchesLean mCtx guardSql pEq.getAppArgs[1]!.headBeta 512 do
                  err s!"SQL insert guard on `{tblName}` does not match Lean proof predicate"
            | _ => err s!"guarded insert proof shape on `{tblName}` malformed"
          match pExpr with
          | .forallE _ ty body _ =>
              if ty.consumeMData.isConstOf (dbOwner ++ `Snap) then checkGuarded true 1 body
              else checkGuarded false 0 pExpr
          | _ => err s!"guarded insert proof shape on `{tblName}` malformed"
  | `Qed.Server.Db.dbUpsert =>
      if args.size != 24 then err s!"expected 24 arguments, got {args.size}"
      let dbOwner ← requireCfg args[4]!
      let q := args[5]!.consumeMData; let qFn := q.getAppFn.consumeMData; let qArgs := q.getAppArgs
      unless qFn.isConstOf `Qed.Server.Db.SqlQuery.upsert && qArgs.size == 6 do err "expected `SqlQuery.upsert`"
      let some tblName := extractSqlIdent? qArgs[0]! | err "expected static table identifier in `SqlQuery.upsert`"
      let tblPrefix := dbOwner ++ Name.mkSimple tblName
      unless args[8]!.consumeMData.isConstOf (tblPrefix ++ `RowInv) && args[11]!.consumeMData.isConstOf (tblPrefix ++ `TransInv) do
        err s!"upsert `RowInv`/`TransInv` must match `{tblPrefix}`"
      let insArg := args[13]!.consumeMData
      let okInsPol := insArg.isConstOf (tblPrefix ++ `InsertPolicy) ||
        match insArg with
        | .lam _ _ (.lam _ _ (.forallE _ snapTy body _) _) _ =>
            snapTy.consumeMData.isConstOf (dbOwner ++ `Snap) &&
            body.consumeMData.getAppFn.consumeMData.isConstOf (tblPrefix ++ `InsertPolicy) &&
            body.consumeMData.getAppArgs == #[.bvar 0, .bvar 2, .bvar 1]
        | _ => false
      unless okInsPol && args[14]!.consumeMData.isConstOf (tblPrefix ++ `UpdatePolicy) do
        err s!"upsert policies must be `{tblPrefix}.InsertPolicy` and `{tblPrefix}.UpdatePolicy`"
      unless verifyRowInsertPairs env tblPrefix args[6]! qArgs[1]! do
        err s!"upsert SQL insert pairs on `{tblName}` do not match verified `newRow`"
      let some cwOpt := extractOpt? qArgs[4]! | err "expected static `Option` conflictWhere in `SqlQuery.upsert`"
      let cwSql := cwOpt.getD (mkConst `Qed.Server.Db.SqlExpr.litTrue)
      match args[12]!.consumeMData with
      | .lam _ _ predBody _ =>
          let mCtx : SqlMatchCtx := { env, sqlDepth := 0, leanDepth := 1, sqlToLean := #[], rowScopes := #[(some tblName, 0), (none, 0)], snapLevel? := none }
          unless sqlExprMatchesLean mCtx cwSql predBody 512 do
            err s!"upsert SQL `conflictWhere` on `{tblName}` does not match Lean `conflictPred`"
      | _ => err s!"upsert `conflictPred` on `{tblName}` must be a row lambda"
  | `Qed.Server.Db.dbInsertMany =>
      if args.size != 24 then err s!"expected 24 arguments, got {args.size}"
      let dbOwner ← requireCfg args[5]!
      let ctxE ← requireAuthCtx args[23]!
      let some tblName := extractSqlIdent? args[6]! | err "expected static table identifier in `dbInsertMany`"
      let tblPrefix := dbOwner ++ Name.mkSimple tblName
      unless args[15]!.consumeMData.isConstOf (tblPrefix ++ `RowInv) do
        err s!"insertMany `RowInv` must be `{tblPrefix}.RowInv`"
      unless verifyRowInsertManyEncode env tblPrefix args[7]! args[8]! do
        err s!"SQL insertMany column names / `encodeRow` on `{tblName}` do not match `{tblPrefix}` fields"
      let some guard? := extractOpt? args[11]! | err "expected static `Option` insertMany guard"
      let rowsE := args[13]!.consumeMData
      let peelForallMem (depth : Nat) (e : Expr) : Option Expr :=
        match e.consumeMData with
        | .forallE _ rowTy (.forallE _ memTy body _) _ =>
            let mFn := memTy.consumeMData.getAppFn.consumeMData; let mArgs := memTy.consumeMData.getAppArgs
            if rowTy.consumeMData.isConstOf tblPrefix &&
               mFn.isConstOf ``Membership.mem && mArgs.size == 5 &&
               mArgs[3]!.consumeMData == rowsE.liftLooseBVars 0 (depth + 1) &&
               mArgs[4]!.consumeMData == .bvar 0 then
              some body
            else none
        | _ => none
      let pExpr := args[1]!.consumeMData
      let (isCross, bodyAfterMem, baseDepth) ← match pExpr with
        | .forallE _ ty rest _ =>
            if ty.consumeMData.isConstOf (dbOwner ++ `Snap) then
              match peelForallMem 1 rest with
              | some b => pure (true, b, 1)
              | none => err s!"insertMany policy proof on `{tblName}` must quantify `∀ snap, ∀ r ∈ rows, ...`"
            else
              match peelForallMem 0 pExpr with
              | some b => pure (false, b, 0)
              | none => err s!"insertMany policy proof on `{tblName}` must quantify `∀ r ∈ rows, ...`"
        | _ => err s!"insertMany policy proof on `{tblName}` malformed"
      match guard? with
      | none =>
          unless (checkPolicyApp tblPrefix #["InsertPolicy"] isCross ctxE (baseDepth + 2) (.bvar 1) bodyAfterMem).isSome do
            err s!"unguarded insertMany on `{tblName}` must prove `{tblPrefix}.InsertPolicy` for every `r ∈ rows` with matching `ctx`"
      | some guardSql =>
          match bodyAfterMem.consumeMData with
          | .forallE _ rowInvTy (.forallE _ predEqTy concl _) _ =>
              let rFn := rowInvTy.consumeMData.getAppFn.consumeMData; let rArgs := rowInvTy.consumeMData.getAppArgs
              let pEq := predEqTy.consumeMData
              unless rFn.isConstOf (tblPrefix ++ `RowInv) && rArgs.size == 1 && rArgs[0]!.consumeMData == .bvar 1 &&
                     pEq.getAppFn.consumeMData.isConstOf ``Eq && pEq.getAppArgs.size == 3 &&
                     extractBoolLit? pEq.getAppArgs[2]! == some true do
                err s!"guarded insertMany proof shape on `{tblName}` malformed"
              let conclDepth := baseDepth + 4
              unless (checkPolicyApp tblPrefix #["InsertPolicy"] isCross ctxE conclDepth (.bvar 3) concl).isSome do
                err s!"guarded insertMany on `{tblName}` must conclude `{tblPrefix}.InsertPolicy` for matching `ctx` and `r`"
              let rowLvl := if isCross then 1 else 0
              let mCtx : SqlMatchCtx := {
                env, dbOwner, ctxExpr? := some ctxE, sqlDepth := 0, leanDepth := baseDepth + 3, sqlToLean := #[],
                rowScopes := #[(some "_v", rowLvl), (none, rowLvl)], snapLevel? := if isCross then some 0 else none }
              unless sqlExprMatchesLean mCtx guardSql pEq.getAppArgs[1]!.headBeta 512 do
                err s!"SQL insertMany guard on `{tblName}` does not match Lean proof predicate"
          | _ => err s!"guarded insertMany proof shape on `{tblName}` malformed"
  | `Qed.Server.Db.dbMultiAgg | `Qed.Server.Db.dbMultiAggOne =>
      let isOne := fnName == `Qed.Server.Db.dbMultiAggOne
      let expArity := if isOne then 12 else 11
      if args.size != expArity then err s!"expected {expArity} arguments, got {args.size}"
      let dbOwner ← requireCfg args[5]!
      let ctxE ← requireAuthCtx args[expArity - 1]!
      let q := args[6]!.consumeMData; let qFn := q.getAppFn.consumeMData; let qArgs := q.getAppArgs
      unless qFn.isConstOf `Qed.Server.Db.SqlQuery.multiAgg && qArgs.size == 8 do err "expected `SqlQuery.multiAgg`"
      let some tblName := extractSqlIdent? qArgs[0]! | err "expected static table identifier in `SqlQuery.multiAgg`"
      let some gColNames := (extractListElems? qArgs[1]!).bind (·.mapM extractSqlIdent?) | err "expected static group columns in `SqlQuery.multiAgg`"
      let some aggCols := collectAggSpecCols qArgs[2]! | err "expected static aggregate specs in `SqlQuery.multiAgg`"
      let some havOpt := extractOpt? qArgs[4]! | err "expected static HAVING in `SqlQuery.multiAgg`"
      let havCols ← match havOpt with
        | none => pure #[]
        | some h => match collectSqlExprCols h 256 with | some cs => pure cs | none => err "`HAVING` in `SqlQuery.multiAgg` contains disallowed SQL expression"
      let some ordCols := collectOrderSpecCols qArgs[5]! | err "expected static orderBy specs in `SqlQuery.multiAgg`"
      checkMultiRowColRead dbOwner tblName qArgs[3]! args[4]! ctxE (gColNames ++ aggCols ++ havCols ++ ordCols) "multi-aggregate" "aggregate"
  | `Qed.Server.Db.dbWindowSelect | `Qed.Server.Db.dbWindowFindOne =>
      if args.size != 12 then err s!"expected 12 arguments, got {args.size}"
      let dbOwner ← requireCfg args[5]!
      let ctxE ← requireAuthCtx args[11]!
      let q := args[6]!.consumeMData; let qFn := q.getAppFn.consumeMData; let qArgs := q.getAppArgs
      unless qFn.isConstOf `Qed.Server.Db.SqlQuery.windowSelect && qArgs.size == 8 do err "expected `SqlQuery.windowSelect`"
      let some tblName := extractSqlIdent? qArgs[0]! | err "expected static table identifier in `SqlQuery.windowSelect`"
      let some colNames := (extractListElems? qArgs[1]!).bind (·.mapM extractSqlIdent?) | err "expected static columns in `SqlQuery.windowSelect`"
      let some winCols := collectWinSpecCols qArgs[2]! | err "expected static window specs in `SqlQuery.windowSelect`"
      let some qualOpt := extractOpt? qArgs[4]! | err "expected static qualify expression in `SqlQuery.windowSelect`"
      let qualCols ← match qualOpt with
        | none => pure #[]
        | some qe => match collectSqlExprCols qe 256 with
            | some cs => pure (cs.filter (!isSynthWinAlias ·))
            | none => err "`.qualify(...)` contains disallowed SQL expression"
      let some ordColsRaw := collectOrderSpecCols qArgs[5]! | err "expected static orderBy specs in `SqlQuery.windowSelect`"
      let ordCols := ordColsRaw.filter (!isSynthWinAlias ·)
      checkMultiRowColRead dbOwner tblName qArgs[3]! args[4]! ctxE (colNames ++ winCols ++ qualCols ++ ordCols) "window select" "window"
  | `Qed.Server.Db.dbSetOpSelect | `Qed.Server.Db.dbSetOpFindOne =>
      if args.size != 12 then err s!"expected 12 arguments, got {args.size}"
      let dbOwner ← requireCfg args[5]!
      let ctxE ← requireAuthCtx args[11]!
      let q := args[6]!.consumeMData; let qFn := q.getAppFn.consumeMData; let qArgs := q.getAppArgs
      unless qFn.isConstOf `Qed.Server.Db.SqlQuery.setOp && qArgs.size == 5 do err "expected `SqlQuery.setOp`"
      let extractArm (e : Expr) : Except String (String × Array String × Expr) := do
        let e := e.consumeMData; let fn := e.getAppFn.consumeMData; let aArgs := e.getAppArgs
        unless fn.isConstOf `Qed.Server.Db.SqlSelectArm.mk && aArgs.size == 4 do err "expected static `SqlSelectArm.mk` in `SqlQuery.setOp`"
        let some tn := extractSqlIdent? aArgs[0]! | err "expected static table identifier in `SqlSelectArm`"
        let some cs := (extractListElems? aArgs[1]!).bind (·.mapM extractSqlIdent?) | err "expected static column list in `SqlSelectArm`"
        return (tn, cs, aArgs[2]!)
      let firstArm ← extractArm qArgs[0]!
      let some restElems := extractListElems? qArgs[1]! | err "expected static arm list in `SqlQuery.setOp`"
      if restElems.isEmpty then err "expected at least two arms in `SqlQuery.setOp`"
      let mut allArms : List (String × Array String × Expr) := [firstArm]
      for re in restElems do
        let some (_, armE) := extractPair? re | err "expected `(SqlSetOp, SqlSelectArm)` pair in `SqlQuery.setOp`"
        allArms := allArms ++ [← extractArm armE]
      let some ordCols := collectOrderSpecCols qArgs[2]! | err "expected static orderBy specs in `SqlQuery.setOp`"
      for oc in ordCols do
        unless firstArm.2.1.contains oc do
          err s!"`orderBy` column `{oc}` in set operation must be in the selected columns"
      let armObs := allArms.map fun (tn, cs, sqlW) => (tn, sqlW, some cs)
      peelPolicyChain dbOwner ctxE "set operation" "union/intersect/except" armObs args[4]!
  | `Qed.Server.Db.dbRecurseSelect | `Qed.Server.Db.dbRecurseFindOne =>
      if args.size != 12 then err s!"expected 12 arguments, got {args.size}"
      let dbOwner ← requireCfg args[5]!
      let ctxE ← requireAuthCtx args[11]!
      let q := args[6]!.consumeMData; let qFn := q.getAppFn.consumeMData; let qArgs := q.getAppArgs
      unless qFn.isConstOf `Qed.Server.Db.SqlQuery.recurseSelect && qArgs.size == 10 do err "expected `SqlQuery.recurseSelect`"
      let some tblName := extractSqlIdent? qArgs[0]! | err "expected static table identifier in `SqlQuery.recurseSelect`"
      let some cteCols := (extractListElems? qArgs[1]!).bind (·.mapM extractSqlIdent?) | err "expected static CTE columns in `SqlQuery.recurseSelect`"
      let some outCols := (extractListElems? qArgs[2]!).bind (·.mapM extractSqlIdent?) | err "expected static output columns in `SqlQuery.recurseSelect`"
      let some onCols := collectSqlExprCols qArgs[4]! 256 | err "`.recurse(on = ...)` contains disallowed SQL expression"
      let some ordCols := collectOrderSpecCols qArgs[7]! | err "expected static orderBy specs in `SqlQuery.recurseSelect`"
      let allCols := cteCols ++ outCols ++ onCols ++ ordCols
      let pC := args[4]!.consumeMData
      unless pC.getAppFn.consumeMData.isConstOf ``And && pC.getAppArgs.size == 2 do
        err s!"recursive CTE on `{tblName}` must bundle both seed and recursive-step policy proofs"
      checkMultiRowColRead dbOwner tblName qArgs[3]! pC.getAppArgs[0]! ctxE allCols "recursive seed" "recurse"
      checkMultiRowColRead dbOwner tblName qArgs[5]! pC.getAppArgs[1]! ctxE allCols "recursive step" "recurse"
  | `Qed.Server.Db.dbJoinSelect | `Qed.Server.Db.dbJoinFindOne =>
      if args.size != 15 then err s!"expected 15 arguments, got {args.size}"
      let dbOwner ← requireCfg args[5]!
      let ctxE ← requireAuthCtx args[14]!
      let q := args[6]!.consumeMData; let qFn := q.getAppFn.consumeMData; let qArgs := q.getAppArgs
      unless qFn.isConstOf `Qed.Server.Db.SqlQuery.joinSelect && qArgs.size == 9 do err "expected `SqlQuery.joinSelect`"
      let some baseTbl := extractSqlIdent? qArgs[0]! | err "expected static base table identifier in `SqlQuery.joinSelect`"
      let some joinElems := extractListElems? qArgs[3]! | err "expected static join step list in `SqlQuery.joinSelect`"
      if joinElems.isEmpty then err "expected at least one join step in `SqlQuery.joinSelect`"
      unless (collectOrderSpecCols qArgs[7]!).isSome do err "disallowed SQL expression in join `orderExprs`"
      let some cteElems := extractListElems? qArgs[8]! | err "expected static CTE list in `SqlQuery.joinSelect`"
      let mut cteMap : Std.HashMap String (String × Expr × Array String) := {}
      for ce in cteElems do
        let cC := ce.consumeMData; let cFn := cC.getAppFn.consumeMData; let cArgs := cC.getAppArgs
        unless cFn.isConstOf `Qed.Server.Db.SqlCteDef.mk && cArgs.size == 10 do err "expected static `SqlCteDef.mk` in `SqlQuery.joinSelect`"
        let some al := extractSqlIdent? cArgs[0]! | err "expected static CTE alias"
        let some cTbl := extractSqlIdent? cArgs[1]! | err "expected static CTE table"
        let some cCols := (extractListElems? cArgs[2]!).bind (·.mapM extractSqlIdent?) | err "expected static CTE columns"
        let some cAggCols := collectAggSpecCols cArgs[3]! | err "expected static CTE aggregate specs"
        let some cHavOpt := extractOpt? cArgs[5]! | err "expected static CTE HAVING"
        let cHavCols ← match cHavOpt with
          | none => pure #[]
          | some h => match collectSqlExprCols h 256 with | some cs => pure cs | none => err "disallowed SQL expression in CTE `HAVING`"
        let some cOrdCols := collectOrderSpecCols cArgs[6]! | err "expected static CTE orderBy"
        let allCteCols := (cCols ++ cAggCols ++ cHavCols ++ cOrdCols).filter (!isSynthAggAlias ·)
        if cteMap.contains al then err s!"duplicate CTE alias `{al}` in `SqlQuery.joinSelect`"
        cteMap := cteMap.insert al (cTbl, cArgs[4]!, allCteCols)
      -- Each proof obligation in `args[1]` is either a real table (full ReadPolicy) or a CTE (multi-row ReadPolicy/ColReadPolicy)
      let mut obligations : List (String × Expr × Option (Array String)) := [(baseTbl, qArgs[2]!, none)]
      for je in joinElems do
        let jC := je.consumeMData; let jFn := jC.getAppFn.consumeMData; let jArgs := jC.getAppArgs
        unless jFn.isConstOf `Qed.Server.Db.SqlJoinStep.mk && jArgs.size == 8 do
          err "expected static `SqlJoinStep.mk` in `SqlQuery.joinSelect`"
        let some onOpt := extractOpt? jArgs[7]! | err "expected static `Option` onExpr in `SqlJoinStep`"
        if let some onE := onOpt then
          unless (collectSqlExprCols onE 256).isSome do err "disallowed SQL expression in join `on` clause"
        let some rTbl := extractSqlIdent? jArgs[2]! | err "expected static right table identifier in `SqlJoinStep`"
        if let some (cteTbl, cteW, cteCols) := cteMap[rTbl]? then
          unless jArgs[6]!.consumeMData.isConstOf `Qed.Server.Db.SqlExpr.litTrue do
            err s!"CTE join `{rTbl}` must keep outer `rightWhere` as `litTrue`"
          obligations := obligations ++ [(cteTbl, cteW, some cteCols)]
        else
          obligations := obligations ++ [(rTbl, jArgs[6]!, none)]
      peelPolicyChain dbOwner ctxE "joinSelect" "join(cte)" obligations args[1]!
  | _ => err "unsupported database runner"

private def verifyServerRlsExpr (env : Environment) (declName modName : Name) (root : Expr) : Except String Unit :=
  let rec go (e : Expr) : Nat → Except String Unit
    | 0 => throw s!"rls gate: expression walk exceeded fuel limit in `{declName}` ({modName})"
    | f + 1 => do
        let e := e.consumeMData
        match e with
        | .const c _ =>
            if isServerRlsForbiddenBase env declName false c then
              throw s!"rls gate: forbidden server/DB/auth primitive `{c}` inside `{declName}` ({modName})"
            if isRestrictedServerConst c then
              throw s!"rls gate: unapplied or partially-applied security primitive `{c}` inside `{declName}` ({modName})"
        | .app _ _ =>
            let fn := e.getAppFn.consumeMData; let args := e.getAppArgs
            match fn with
            | .const c _ =>
                if isServerRlsForbiddenBase env declName false c then
                  throw s!"rls gate: forbidden server/DB/auth primitive `{c}` inside `{declName}` ({modName})"
                if c == `Qed.Server.Db.dbRunChecked || c == `Qed.Server.Db.dbRun then
                  throw s!"rls gate: direct call to `{c}` inside `{declName}` ({modName}) is forbidden outside verified database queries"
                else if c == `Qed.Server.Db.DbConfig.mk then
                  match declName with
                  | .str dbOwner "config" =>
                      unless hasOwnerMarker env dbOwner `_qed_database_marker && env.contains (dbOwner ++ `tables) &&
                             args.size == 12 && extractBoolLit? args[7]! == some false do
                        throw s!"rls gate: `DbConfig.mk` in `{declName}` ({modName}) must be an authentic `database` config"
                  | _ => throw s!"rls gate: `DbConfig.mk` is forbidden outside `<Db>.config` (found in `{declName}` in `{modName}`)"
                else if c == `Qed.Server.ServerJob.mkSystem || c == `Qed.Server.VerifiedJob.mkSystem then
                  let isVer := c == `Qed.Server.VerifiedJob.mkSystem
                  let expectedLeaf := if isVer then "verifiedJobs" else "jobs"
                  let srvNameIdx := if isVer then 2 else 1
                  match declName with
                  | .str srvOwner@(.str _ srvLeaf) leaf =>
                      if leaf != expectedLeaf then
                        throw s!"rls gate: `{c}` is forbidden outside `<Server>.{expectedLeaf}` (found in `{declName}` in `{modName}`)"
                      else unless hasOwnerMarker env srvOwner `_qed_server_marker &&
                             args.size > srvNameIdx && extractStrLit? args[srvNameIdx]! == some srvLeaf do
                        throw s!"rls gate: `{c}` in `{declName}` ({modName}) must match owning server `{srvLeaf}`"
                  | _ => throw s!"rls gate: `{c}` is forbidden outside `<Server>.{expectedLeaf}` (found in `{declName}` in `{modName}`)"
                else if c == `Qed.Server.verifyRouteAuth || isNsPrefix `Qed.Server.RouteAuthSpec c then
                  match declName with
                  | .str srvOwner "httpDispatchM" =>
                      unless hasOwnerMarker env srvOwner `_qed_server_marker do
                        throw s!"rls gate: `{c}` in `{declName}` ({modName}) requires a verified `server`"
                      if isNsPrefix `Qed.Server.RouteAuthSpec c then
                        let secIdx? := match c with
                          | `Qed.Server.RouteAuthSpec.hmacSha256 | `Qed.Server.RouteAuthSpec.stripe => some 2
                          | `Qed.Server.RouteAuthSpec.headerSecret => some 1
                          | `Qed.Server.RouteAuthSpec.bearerSecret => some 0
                          | _ => none
                        match secIdx? with
                        | some idx =>
                            if args.size <= idx || isHardcodedSecretExpr args[idx]! then
                              throw s!"rls gate: `{c}` in `{declName}` ({modName}) forbids hardcoded string literal secrets"
                        | none => pure ()
                  | _ => throw s!"rls gate: `{c}` is forbidden outside `<Server>.httpDispatchM` (found in `{declName}` in `{modName}`)"
                else if c == `Qed.Server.dbRunTx then
                  if args.size != 9 then
                    throw s!"rls gate: partially applied `dbRunTx` in `{declName}` ({modName})"
                  if (extractDbConfigOwner? env args[6]!).isNone then
                    throw s!"rls gate: `dbRunTx` in `{declName}` ({modName}) requires `<Db>.config` from a verified `database`"
                  if (extractAuthCtx? args[8]!).isNone then
                    throw s!"rls gate: `dbRunTx` in `{declName}` ({modName}) requires `ctx.auth` from an authentic `RequestCtx`"
                else if isDbVerifiedOpName c then
                  verifyDbVerifiedCall env declName modName c args
            | _ => go fn f
            for a in args do go a f
        | .lam _ t b _ | .forallE _ t b _ => go t f; go b f
        | .letE _ t v b _ => go t f; go v f; go b f
        | .proj _ _ s => go s f
        | _ => pure ()
  go root 1000000

private def irCallSite (irName modName : Name) (transitive : Bool) : String :=
  s!"{if transitive then "transitively called in IR" else "called"} by `{irName}` in `{modName}`"

structure TcSummaryHints where
  scanned        : Bool := false
  badAxioms      : Std.HashMap Name Name := {}
  badPartials    : Std.HashSet Name := {}
  badMutRefs     : Std.HashSet Name := {}
  tcUnsafe       : Std.HashSet Name := {}
  initLeanConsts : Std.HashSet Name := {}

@[inline] private def isInitLeanConst (tc : TcSummaryHints) (n : Name) : Bool :=
  tc.scanned && !tc.initLeanConsts.isEmpty && tc.initLeanConsts.contains n &&
  n != `Lean.ofReduceBool && n != `Lean.trustCompiler

@[inline] private def isTcSummaryBadPartial (tc : TcSummaryHints) (n : Name) : Bool :=
  tc.scanned && !tc.badPartials.isEmpty && !withPriv isAllowedToolchainPartialBase n && hasNamePrefix tc.badPartials.contains n

@[inline] private def isTcSummaryBadMutRef (tc : TcSummaryHints) (n : Name) : Bool :=
  tc.scanned && !tc.badMutRefs.isEmpty && hasNamePrefix tc.badMutRefs.contains n

@[inline] private def isForbiddenTcPartWithSummary (env : Environment) (c : Name)
    (privTcPartials : Std.HashSet Name) (tc : TcSummaryHints) : Bool :=
  if isTcSummaryBadPartial tc c then true
  else if definingModule env c == .anonymous && isInitLeanConst tc c then false
  else isForbiddenToolchainPartial env c privTcPartials

private def checkIrCallee (env : Environment) (checkNonFw checkTcPartials : Bool)
    (irName modName : Name) (transitive : Bool) (c : Name) (cleanPartials : Std.HashSet Name := {})
    (checkedPrivTcMods : Std.HashSet Name := {}) (privTcPartials : Std.HashSet Name := {})
    (tc : TcSummaryHints := {}) : Except String Unit := do
  if isRuntimeLoopConst c then
    throw s!"kernel gate: unbounded `while`/`repeat`/`partial_fixpoint` loop (`{c}`) is {irCallSite irName modName transitive}"
  if checkNonFw && (isMutableRefConst c || isTcSummaryBadMutRef tc c) then
    throw s!"kernel gate: mutable reference primitive (`{c}`, Landin's knot) is {irCallSite irName modName transitive} outside framework modules"
  if checkNonFw && checkTcPartials then
    let irOwner := (owningKernelConst? env irName).getD irName
    if isServerRlsForbiddenBase env irOwner transitive c then
      throw s!"rls gate: forbidden server/DB/auth primitive (`{c}`) is {irCallSite irName modName transitive} outside framework modules"
  if checkTcPartials then
    let owner := (owningKernelConst? env c).getD c
    if !cleanPartials.contains owner then
      if !tc.scanned then
        if let some pm := missingPrivateTcMod? env checkedPrivTcMods owner then
          throw s!"{needTcPrivPrefix}{pm}"
      if isForbiddenTcPartWithSummary env owner privTcPartials tc || isTcSummaryBadPartial tc c then
        throw s!"kernel gate: non-total toolchain `partial` declaration `{owner}` (via `{c}`) is {irCallSite irName modName transitive}"

private def scanDefnBadSteps (isNonFw : Bool) : Nat → Expr → UInt8 → Nat × UInt8 × Bool
  | 0, _, acc => (0, acc, false)
  | fuel + 1, e, acc =>
      if acc == 1 then (fuel, 1, true)
      else match e with
      | .const c _ =>
          let acc' := if isWhileLoopConst c then 1 else if isNonFw && acc == 0 && isMutableRefConst c then 2 else acc
          (fuel, acc', true)
      | .app fn a =>
          let (r, acc', ok) := scanDefnBadSteps isNonFw fuel fn acc
          if !ok || acc' == 1 then (r, acc', ok) else scanDefnBadSteps isNonFw r a acc'
      | .lam _ t b _ | .forallE _ t b _ =>
          let (r, acc', ok) := scanDefnBadSteps isNonFw fuel t acc
          if !ok || acc' == 1 then (r, acc', ok) else scanDefnBadSteps isNonFw r b acc'
      | .letE _ t v b _ =>
          let (r1, acc1, ok1) := scanDefnBadSteps isNonFw fuel t acc
          if !ok1 || acc1 == 1 then (r1, acc1, ok1)
          else
            let (r2, acc2, ok2) := scanDefnBadSteps isNonFw r1 v acc1
            if !ok2 || acc2 == 1 then (r2, acc2, ok2) else scanDefnBadSteps isNonFw r2 b acc2
      | .mdata _ b | .proj _ _ b => scanDefnBadSteps isNonFw fuel b acc
      | _ => (fuel, acc, true)

private def scanDefnBad (isNonFw : Bool) (e : Expr) : UInt8 :=
  let (_, bad, ok) := scanDefnBadSteps isNonFw 512 e 0
  if ok || bad == 1 then bad
  else e.foldConsts bad fun c acc =>
    if acc == 1 || isWhileLoopConst c then 1 else if isNonFw && acc == 0 && isMutableRefConst c then 2 else acc

private def isCompilerCtorIdxImpl (env : Environment) (n : Name) : Bool :=
  match n with
  | .str (.str ind "ctorIdx") "_impl" =>
      match env.find? ind, env.find? n, Compiler.getImplementedBy? env (Name.str ind "ctorIdx") with
      | some (.inductInfo _), some (.defnInfo dv), some impl =>
          let rec peel : Expr → Expr | .lam _ _ b _ => peel b | e => e
          impl == n && match peel dv.value with
            | .app (.app (.const ``getObjTagNat _) ty) (.bvar 0) => match ty.getAppFn with | .const c _ => c == ind | _ => false
            | _ => false
      | _, _, _ => false
  | _ => false

private def verifyUserDecl (env : Environment) (modName n : Name) (ci? : Option ConstantInfo) (checkIr : Bool := true)
    (checkedPrivTcMods : Std.HashSet Name := {}) (privTcPartials : Std.HashSet Name := {})
    (tc : TcSummaryHints := {}) : Except String Unit := do
  let ownerMod := if !modName.isAnonymous then modName else definingModule env ((owningKernelConst? env n).getD n)
  let isNonFw := !isFrameworkModule ownerMod
  let gate (msg : String) := s!"kernel gate: {msg}"
  if isNonFw && (Lean.isIOUnitInitFn env n || Lean.isIOUnitBuiltinInitFn env n ||
      (Lean.getInitFnNameFor? env n).isSome || (Lean.builtinInitAttr.getParam? env n).isSome) then
    throw (gate s!"`initialize`/`@[init]` declaration `{n}` in `{modName}` is forbidden outside framework modules")
  if (Lean.getExportNameFor? env n).isSome && ownerMod != `Qed.Driver.Runtime then
    throw (gate s!"`@[export]` declaration `{n}` in `{modName}` is forbidden outside `Qed.Driver.Runtime`")
  if let some impl := Compiler.getImplementedBy? env n then
    if !(impl == Name.str n "_impl" && isCompilerCtorIdxImpl env impl) then
      throw (gate s!"`@[implemented_by {impl}]` or `partial def` on `{n}` in `{modName}` is forbidden")
  if let some ci := ci? then
    let isCtorIdxImpl := isCompilerCtorIdxImpl env n
    if ci.isUnsafe && !isCtorIdxImpl then throw (gate s!"`unsafe` declaration `{n}` in `{modName}` is forbidden")
    let checkRetTy := match ci with | .inductInfo _ | .ctorInfo _ | .recInfo _ => false | _ => true
    if checkRetTy then
      let isBadClass (c : Name) := forbiddenCustomClass c || (isNonFw && (c == `Qed.Server.MonadServer || c == `Qed.Server.MonadAtomic))
      match unfoldReturnHead env isBadClass ci.type with
      | .error err => throw (gate s!"`{n}` in `{modName}` failed return-type check ({err})")
      | .ok (some rtHead) => if isBadClass rtHead then throw (gate s!"custom `{rtHead}` instance `{n}` in `{modName}` is forbidden")
      | .ok none => pure ()
    let opaqueErr (nm : Name) := gate s!"`partial` or `opaque` declaration `{nm}` in `{modName}` is forbidden outside `Qed.Dom` and `Qed.Server.Prim`"
    match ci with
    | .opaqueInfo _ => if !isLegitOpaque env modName n then throw (opaqueErr n)
    | .defnInfo dv =>
        if dv.safety != .safe && !isTotalCompilerAux env n && !isCtorIdxImpl then
          let opaqueRoot? := match n with | .str root "_unsafe_rec" => if (env.find? root).any (· matches ConstantInfo.opaqueInfo _) then some root else none | _ => none
          throw (opaqueRoot?.elim (gate s!"`partial` or non-safe definition `{n}` in `{modName}` is forbidden") opaqueErr)
        let bad : UInt8 := scanDefnBad isNonFw dv.value
        if bad == 1 then throw (gate s!"unbounded `while`/`repeat`/`partial_fixpoint` loop inside `{n}` in `{modName}` is forbidden")
        if bad == 2 then throw (gate s!"mutable reference primitive (Landin's knot) inside `{n}` in `{modName}` is forbidden outside framework modules")
        if isNonFw && !hasMetaReturnType env ci.type && !isServerEffectMatchSplitter env n dv.value then
          verifyServerRlsExpr env n modName dv.value
    | _ => pure ()
  if checkIr then
    let checkTcPartials := isNonFw && !ci?.any (hasMetaReturnType env ·.type)
    for irName in #[n, Name.str n "_redArg"] do
      if let some (.fdecl (body := b) ..) := Lean.IR.findEnvDecl env irName then
        for c in callees b #[] do checkIrCallee env isNonFw checkTcPartials n modName false c {} checkedPrivTcMods privTcPartials tc
  if Lean.isExtern env n && !isAllowedExternMod modName && !isAllowedPureServerExtern modName n then
    throw (gate s!"unverified `@[extern]` `{n}` in `{modName}` is forbidden outside `Qed.Dom` and `Qed.Server.Prim`")

private def isServerOwner (env : Environment) (owner : Name) : Bool :=
  !owner.isAnonymous && (hasOwnerMarker env owner `_qed_server_marker || (env.find? (owner ++ `dispatchM)).any (exprHasConst (· == `Qed.Server.RequestCtx) ·.type))

private def collectExprStrLits : Expr → Std.HashSet String → Std.HashSet String
  | .lit (.strVal s), acc => acc.insert s
  | .app f a, acc | .lam _ f a _, acc | .forallE _ f a _, acc => collectExprStrLits a (collectExprStrLits f acc)
  | .letE _ t v b _, acc => collectExprStrLits b (collectExprStrLits v (collectExprStrLits t acc))
  | .mdata _ e, acc | .proj _ _ e, acc => collectExprStrLits e acc
  | _, acc => acc

private def externalHasSecrets (env : Environment) (owner : Name) : Bool :=
  hasOwnerMarker env owner `_qed_external_marker && match env.find? (owner ++ `secrets) with
    | some (.defnInfo dv) => !(collectExprStrLits dv.value {}).isEmpty | _ => false

private def isBenignEmptyCseThunk (env : Environment) (n : Name) : Bool :=
  match Lean.IR.findEnvDecl env n with
  | some (.fdecl _ xs _ (.vdecl v1 _ (.lit (.num 0)) (.vdecl v2 _ (.fap fn args) (.ret (.var v2')))) _) =>
      xs.isEmpty && v2 == v2' && (fn == `Array.mkEmpty || fn == `ByteArray.emptyWithCapacity) &&
      match args with | #[.erased, .var v1'] | #[.var v1'] => v1 == v1' | _ => false
  | _ => false

private def serverOnlyLeaves : Array String := #[
  "dispatchM", "wsDispatchM", "wsProject", "httpDispatchM", "authHookM", "initState", "runServer",
  "jobs", "verifiedJobs", "jobNames", "readOnlyMethods", "methods", "channels"]
private def dbOnlyLeaves : Array String := #["config", "ensureSchema", "ddl", "rlsDdl", "instSafeIOEnsureSchema", "Snap"]
private def dbMetaLeaves : Array String := #["schema", "decodeRow", "decodeMetaRow", "metaColumns"]
private def secretOwnerMarkers : Array Name := #[`_qed_external_marker, `_qed_service_marker, `_qed_database_marker, `_qed_auth_marker]

def isServerOnlyDeclName (env : Environment) : Name → Bool
  | .anonymous => false | .num p _ => isServerOnlyDeclName env p
  | .str owner s =>
      if s.startsWith "_closed_" then isServerOnlyDeclName env owner && !isBenignEmptyCseThunk env (.str owner s)
      else ((serverOnlyLeaves.contains s || s.endsWith "_step" || s.endsWith "_handler" || s.endsWith "_project") && isServerOwner env owner) ||
        (dbOnlyLeaves.contains s && hasOwnerMarker env owner `_qed_database_marker) ||
        ((dbMetaLeaves.contains s || s.startsWith "ColReadPolicy_" || s.endsWith "_rlsBool") && (hasOwnerMarker env owner `_qed_database_marker || hasOwnerMarker env owner.getPrefix `_qed_database_marker)) ||
        (s == "config" && hasOwnerMarker env owner `_qed_auth_marker) || (s == "spec" && hasOwnerMarker env owner `_qed_deploy_marker) ||
        (s == "baseUrl" && externalHasSecrets env owner) ||
        (s == "secrets" && (isServerOwner env owner || secretOwnerMarkers.any (hasOwnerMarker env owner ·))) ||
        isServerOnlyDeclName env owner

private def serverOnlyModules : Std.HashSet Name := mkNameSet "
  Qed.Server.Prim Qed.Server.Native Qed.Server.Http Qed.Server.Net Qed.Server.Db.PgWire
  Qed.Auth.Oidc Qed.Deploy Qed.Cloud.Compile Qed.Cloud.Proofs Qed.Cloud.GcpApi Qed.Cloud.Executor"
private def serverOnlyDecls : Std.HashSet Name := mkNameSet "
  Qed.Server.ServerEffect Qed.Server.execExternalRaw Qed.Server.MonadServer.exec Qed.Server.MonadServer.httpCall
  Qed.Server.MonadServer.dbExec Qed.Server.MonadServer.dbExecDdl Qed.Server.MonadServer.dbTxBegin
  Qed.Server.MonadServer.dbTxExec Qed.Server.MonadServer.dbTxCommit Qed.Server.MonadServer.dbTxRollback
  Qed.Server.MonadServer.setCookie Qed.Server.MonadServer.sendSse Qed.Server.MonadServer.readEnv
  Qed.Server.MonadServer.nowMs Qed.Server.MonadServer.randomHex Qed.Server.MonadServer.randomBytes
  Qed.Server.MonadServer.aeadEncrypt Qed.Server.MonadServer.aeadDecrypt Qed.Server.MonadServer.wsBroadcast
  Qed.Server.flushWsEmits Qed.Server.MonadAtomic.runAtomic Qed.Server.MonadAtomic.runAtomicRead
  Qed.Server.Webhook.postJson Qed.Server.Webhook.postBytes Qed.Crypto.sha256Bytes Qed.Crypto.hmacSha256Bytes
  Qed.Crypto.constEqBytes Qed.Crypto.hmacSha256 Qed.Crypto.hmacSha256Hex
  Qed.Crypto.constEq Qed.Crypto.sha256 Qed.Crypto.sha256Hex Qed.Time.nowMs Qed.Time.nowSec
  Qed.Random.hex Qed.Random.bytes Qed.Random.uuid"

def clientLeakReason? (env : Environment) (n : Name) : Option String :=
  let modName := definingModule env n
  if serverOnlyModules.contains modName then some s!"client bundle leak gate: server runtime primitive `{n}` (`{modName}`) cannot be bundled into client JavaScript"
  else if serverOnlyDecls.contains n || n.getPrefix == `Qed.Server.ServerEffect then some s!"client bundle leak gate: server I/O or state primitive `{n}` cannot be bundled into client JavaScript"
  else if isServerOnlyDeclName env n then some s!"client bundle leak gate: server secret/state/handler `{n}` cannot be bundled into client JavaScript"
  else none

def verifyNoServerLeakInClient (env : Environment) (reachable : Array Name) : Except String Unit := do
  for n in reachable do if let some err := clientLeakReason? env n then throw err

structure VerifyHints where
  cleanAxiomMods    : Array Bool := #[]
  verifiedFwMods    : Array Bool := #[]
  checkedPrivTcMods : Std.HashSet Name := {}
  privTcPartials    : Std.HashSet Name := {}
  skipFramework     : Bool := false
  tcSummary         : TcSummaryHints := {}

private inductive DfsMode where
  | partials (declName : Name) (checkedPrivTcMods privTcPartials : Std.HashSet Name) (tc : TcSummaryHints := {})
  | mutRefs (declName : Name) (tc : TcSummaryHints := {})
  | axioms (declName : Name) (cleanMods : Array Bool) (allowUnloadedLean : Bool := false) (tc : TcSummaryHints := {})
  | kernel (csimpRepls : Std.HashMap Name (Array Name)) (checkLeak : Bool)

private def isCompilerAuxComp : Name → Bool
  | .str _ s => s.startsWith "_" || s.startsWith "match_" || s.startsWith "spec_"
  | .num _ _ => true
  | .anonymous => false

private def irAuxLoadedOwner? (env : Environment) (n : Name) : Option Name :=
  let rec go : Name → Option Name
    | .anonymous => none
    | cur@(.str p _) | cur@(.num p _) =>
        if isCompilerAuxComp cur && env.contains p then some p else go p
  go n

private def envDfsAux (mode : DfsMode) (env : Environment) :
    Nat → Std.HashSet Name → Array Name → Option ConstantInfo → Std.HashSet String → Except String (Std.HashSet Name × Std.HashSet String)
  | fuel, visited, stack, firstCi?, strLits =>
      if stack.isEmpty then .ok (visited, strLits)
      else
        let n := stack.back!; let stack := stack.pop
        match fuel with
        | 0 =>
            let pfx := match mode with
              | .partials d _ _ _ => s!"kernel gate: toolchain totality check for `{d}`" | .mutRefs d _ => s!"kernel gate: mutable-reference check for `{d}`"
              | .axioms d _ _ _ => s!"kernel gate: axiom check for `{d}`" | .kernel _ lk => if lk then "client bundle leak gate: kernel expression check" else "kernel gate: reachability closure"
            .error s!"{pfx} exceeded fuel limit while inspecting `{n}`"
        | fuel + 1 =>
            if firstCi?.isNone && visited.contains n then envDfsAux mode env fuel visited stack none strLits
            else match mode with
              | .axioms d cleanMods allowLean tc =>
                  let skipMod := firstCi?.isNone && !cleanMods.isEmpty && match env.getModuleIdxFor? n with
                    | some idx => cleanMods.getD idx.toNat false | none => false
                  let visited := visited.insert n
                  if skipMod then envDfsAux mode env fuel visited stack none strLits
                  else match firstCi?.orElse fun _ => env.find? n with
                  | some (.axiomInfo ax) =>
                      if allowedKernelAxioms.contains ax.name && !ax.isUnsafe then envDfsAux mode env fuel visited stack none strLits
                      else if (let dm := definingModule env n; isToolchainModule dm || isFrameworkModule dm) && Lean.getOriginalConstKind? env n != some .axiom then
                        match (pureCollectAxioms env n).find? (!allowedKernelAxioms.contains ·) with
                        | none => envDfsAux mode env fuel visited stack none strLits
                        | some bad => .error s!"kernel gate: `{d}` depends on disallowed axiom `{bad}` (only {allowedKernelAxioms} are permitted)"
                      else .error s!"kernel gate: `{d}` depends on disallowed axiom `{ax.name}` (only {allowedKernelAxioms} are permitted)"
                  | some ci => envDfsAux mode env fuel visited (pushConstDeps ci visited stack) none strLits
                  | none =>
                      match irAuxLoadedOwner? env n with
                      | some base =>
                          let stack' := if base != n then pushUnseen visited stack base else stack
                          envDfsAux mode env fuel visited stack' none strLits
                      | none =>
                          let r := n.getRoot
                          if (r == `Lean || r == `Lake) && !isInitLeanConst tc n then
                            let forbiddenLean := n == `Lean.ofReduceBool || n == `Lean.trustCompiler
                            if !forbiddenLean && r == `Lean && allowLean then envDfsAux mode env fuel visited stack none strLits
                            else .error s!"kernel gate: `{d}` depends on unloaded toolchain constant `{n}` (from `{r}.*`)"
                          else if (r == `QedElab || r == `Qed || r == `Js || r == `Cli) && !allowLean then
                            .error s!"kernel gate: `{d}` depends on unloaded framework/elaborator constant `{n}` (from `{r}.*`)"
                          else if tc.scanned then
                            match tc.badAxioms.get? n with
                            | some bad => .error s!"kernel gate: `{d}` depends on disallowed axiom `{bad}` (only {allowedKernelAxioms} are permitted)"
                            | none => envDfsAux mode env fuel visited stack none strLits
                          else envDfsAux mode env fuel visited stack none strLits
              | .partials d checkedPriv privPartials tc =>
                  if !tc.scanned && (missingPrivateTcMod? env checkedPriv n).isSome then
                    .error s!"{needTcPrivPrefix}{(missingPrivateTcMod? env checkedPriv n).get!}"
                  else if isForbiddenTcPartWithSummary env n privPartials tc then
                    .error s!"kernel gate: `{d}` depends on non-total toolchain `partial` declaration `{n}`"
                  else
                    let ci? := firstCi?.orElse fun _ => env.find? n
                    let visited := visited.insert n
                    envDfsAux mode env fuel visited (pushValAndImplDeps env n ci? visited stack) none strLits
              | .mutRefs d tc =>
                  if isMutableRefConst n || isTcSummaryBadMutRef tc n then .error s!"kernel gate: `{d}` transitively uses mutable reference primitive `{n}` (Landin's knot) outside framework modules"
                  else
                    let visited := visited.insert n
                    if isFrameworkModule (definingModule env n) then envDfsAux mode env fuel visited stack none strLits
                    else
                      let ci? := firstCi?.orElse fun _ => env.find? n
                      envDfsAux mode env fuel visited (pushValAndImplDeps env n ci? visited stack) none strLits
              | .kernel csimpRepls checkLeak =>
                  match if checkLeak then clientLeakReason? env n else none with
                  | some err => .error err
                  | none =>
                      let isTc := isToolchainModule (definingModule env n)
                      let visited := if checkLeak || !isTc then visited.insert n else visited
                      if isTc then envDfsAux mode env fuel visited stack none strLits
                      else
                        let ci? := firstCi?.orElse fun _ => env.find? n
                        let stack := (Lean.getInitFnNameFor? env n).elim stack (pushUnseen visited stack)
                        let stack := (Compiler.getImplementedBy? env n).elim stack (pushUnseen visited stack)
                        let stack := let u := Name.str n "_unsafe_rec"; if env.contains u then pushUnseen visited stack u else stack
                        let stack := (csimpRepls.getD n #[]).foldl (pushUnseen visited) stack
                        let (stack, strLits) := ci?.elim (stack, strLits) fun ci =>
                          (pushConstDeps ci visited stack (withRecAll := false),
                           if checkLeak then match ci with | .defnInfo v | .opaqueInfo v => collectExprStrLits v.value strLits | _ => strLits else strLits)
                        envDfsAux mode env fuel visited stack none strLits

private def dfsClean (mode : DfsMode) (env : Environment) (declName : Name) (clean : Std.HashSet Name) (initCi? : Option ConstantInfo := none) : Except String (Std.HashSet Name) :=
  if clean.contains declName then .ok clean else (envDfsAux mode env 2000000 clean #[declName] initCi? {}).map Prod.fst
private def walkKernelClosure (env : Environment) (csimpRepls : Std.HashMap Name (Array Name)) (checkLeak : Bool) (seeds : Array Name) (initVisited : Std.HashSet Name) (initStrLits : Std.HashSet String := {}) : Except String (Std.HashSet Name × Std.HashSet String) :=
  envDfsAux (.kernel csimpRepls checkLeak) env 1000000 initVisited seeds none initStrLits

private def isCompilerNumSuffix (pfx s : String) : Bool := s.startsWith pfx && let tail := s.toList.drop pfx.length; !tail.isEmpty && tail.all fun c => '0' ≤ c && c ≤ '9'
private def hasStrictSharedIrAuxSuffix : Name → Bool
  | .str p s => isCompilerNumSuffix "_closed_" s || isCompilerNumSuffix "_lam_" s || ((s == "_redArg" || s == "_boxed" || isCompilerNumSuffix "_boxed_const_" s) && hasStrictSharedIrAuxSuffix p) | _ => false
private def closedIrStrLit? (env : Environment) (n : Name) : Option String :=
  match Lean.IR.findEnvDecl env n with | some (.fdecl _ xs _ (.vdecl v1 _ (.lit (.str s)) (.ret (.var v2))) _) => if xs.isEmpty && v1 == v2 then some s else none | _ => none
private def isRuntimeDbgPrim (n : Name) : Bool := n == ``dbgTrace || n == ``dbgTraceIfShared || n == ``dbgSleep || n == ``panicCore || n == ``dbgStackTrace

@[noinline] private def checkClientLeakSeed (env : Environment) (exprVis exprMods : Std.HashSet Name)
    (exprStrLits : Std.HashSet String) (extraSeeds : Array Name) (n : Name) : Except String (Array Name) := do
  let err (what wh : String) := s!"client bundle leak gate: IR-reachable {what} is absent from {wh} (possible `@[local csimp]` rewrite)"
  if isRuntimeDbgPrim n && !exprVis.contains n then throw (err s!"`{n}`" "kernel dependencies of client entrypoints")
  let base := (owningKernelConst? env n).getD n; let baseMod := definingModule env base
  let isSharedAux := !env.contains n && hasStrictSharedIrAuxSuffix n
  let missingUserBase := !exprVis.contains base && env.contains base && !isToolchainModule baseMod && !isFrameworkModule baseMod
  if !isSharedAux then
    if missingUserBase then throw (err s!"`{n}` (owner `{base}`)" "kernel dependencies of client entrypoints")
    return if base != n then extraSeeds.push base else extraSeeds
  else if missingUserBase then
    if !exprMods.contains baseMod then throw (err s!"`{n}` (owner `{base}` in `{baseMod}`)" "client entrypoint modules")
    return if !isBenignEmptyCseThunk env n && !((closedIrStrLit? env n).any exprStrLits.contains) then extraSeeds.push base else extraSeeds
  else return extraSeeds

def verifyNoServerLeakInClientExprs (env : Environment) (roots : List Name) (irReachable : Array Name := #[])
    (csimpRepls? : Option (Std.HashMap Name (Array Name)) := none) : Except String Unit := do
  let csimpRepls := match csimpRepls? with | some m => m | none => (collectCSimpData env).2
  let (exprVis, exprStrLits) ← walkKernelClosure env csimpRepls true roots.toArray
    (Std.HashSet.emptyWithCapacity 4096) (Std.HashSet.emptyWithCapacity 1024)
  let exprMods := exprVis.fold (init := ({} : Std.HashSet Name)) fun acc c =>
    let m := definingModule env c; if !m.isAnonymous && !isToolchainModule m then acc.insert m else acc
  let extraSeeds ← irReachable.foldlM (checkClientLeakSeed env exprVis exprMods exprStrLits) irReachable
  discard <| walkKernelClosure env csimpRepls true extraSeeds exprVis exprStrLits

private structure VerifyCache where
  axioms            : Std.HashSet Name
  partials          : Std.HashSet Name
  mutRefs           : Std.HashSet Name
  irNodes           : Std.HashSet Name := {}
  cleanAxiomMods    : Array Bool := #[]
  checkedPrivTcMods : Std.HashSet Name := {}
  privTcPartials    : Std.HashSet Name := {}
  tcSummary         : TcSummaryHints := {}

@[noinline] private def checkDeclCache (env : Environment) (n : Name) (ci? : Option ConstantInfo)
    (doAx doPart doRef : Bool) (c : VerifyCache) (allowUnloadedLean : Bool := false) : Except String VerifyCache := do
  let { axioms, partials, mutRefs, irNodes, cleanAxiomMods, checkedPrivTcMods, privTcPartials, tcSummary } := c
  let axioms ← if doAx then dfsClean (.axioms n cleanAxiomMods allowUnloadedLean tcSummary) env n axioms ci? else pure axioms
  let partials ← if doPart then dfsClean (.partials n checkedPrivTcMods privTcPartials tcSummary) env n partials ci? else pure partials
  let mutRefs ← if doRef then dfsClean (.mutRefs n tcSummary) env n mutRefs ci? else pure mutRefs
  return { axioms, partials, mutRefs, irNodes, cleanAxiomMods, checkedPrivTcMods, privTcPartials, tcSummary }

@[noinline] private def verifyReachableEntry (env : Environment) (envVerifiedAll : Bool) (hints : VerifyHints)
    (st : Std.HashSet Name × Std.HashSet Name × Array Name) (n : Name) :
    Except String (Std.HashSet Name × Std.HashSet Name × Array Name) := do
  if isRuntimeLoopConst n then throw s!"kernel gate: unbounded `while`/`repeat`/`partial_fixpoint` loop (`{n}`) is reachable at runtime"
  let (clean, tcOk, seeds) := st
  let owner := (owningKernelConst? env n).getD n
  let modName := definingModule env n; let ownerMod := definingModule env owner
  let isTc := isToolchainModule modName || isToolchainModule ownerMod ||
    (hints.tcSummary.scanned && ownerMod.isAnonymous && !env.contains owner &&
      ((let r := owner.getRoot; r != `Lean && r != `Lake) || isInitLeanConst hints.tcSummary owner))
  let isFw := isFrameworkModule modName || (!isTc && isFrameworkModule ownerMod)
  let ci? := if isTc then none else env.find? n
  let fwMeta := !isTc && isFw && ci?.any (isCompileTimeMetaDecl env n ·)
  let skipFwNode := hints.skipFramework && isFw
  let tcUnsafeImpl := isTc && ((env.find? n).any (·.isUnsafe) || (hints.tcSummary.scanned && (hints.tcSummary.tcUnsafe.contains n || hints.tcSummary.tcUnsafe.contains owner)))
  let clean ← if (!envVerifiedAll || isTc || fwMeta) && !tcUnsafeImpl && !skipFwNode then dfsClean (.axioms n hints.cleanAxiomMods false hints.tcSummary) env n clean ci? else pure clean
  if !isTc && !skipFwNode && (!envVerifiedAll || fwMeta) then verifyUserDecl env modName n ci? true hints.checkedPrivTcMods hints.privTcPartials hints.tcSummary
  let tcOk ← if tcOk.contains owner then pure tcOk
    else if !hints.tcSummary.scanned && (missingPrivateTcMod? env hints.checkedPrivTcMods owner).isSome then
      throw s!"{needTcPrivPrefix}{(missingPrivateTcMod? env hints.checkedPrivTcMods owner).get!}"
    else if isForbiddenTcPartWithSummary env owner hints.privTcPartials hints.tcSummary || isTcSummaryBadPartial hints.tcSummary n then
      throw s!"kernel gate: non-total toolchain `partial` declaration `{owner}` (via `{n}`) is reachable at runtime"
    else pure (tcOk.insert owner)
  return (clean, tcOk, if !isToolchainModule ownerMod && env.contains owner then seeds.push owner else seeds)

@[noinline] private def verifyReachableKernelEntry (env : Environment) (envVerifiedAll skipFramework : Bool) (c : VerifyCache) (k : Name) : Except String VerifyCache := do
  let modName := definingModule env k; if isToolchainModule modName then return c
  let isFw := isFrameworkModule modName
  if skipFramework && isFw then return c
  let ci? := env.find? k
  if envVerifiedAll then
    if isFw then
      let isMeta := ci?.any (isCompileTimeMetaDecl env k ·)
      if isMeta then verifyUserDecl env modName k ci? true c.checkedPrivTcMods c.privTcPartials c.tcSummary
      checkDeclCache env k ci? isMeta (!isMeta) false c
    else if ci?.any (hasMetaReturnType env ·.type) then
      checkDeclCache env k ci? false true true c
    else return c
  else
    verifyUserDecl env modName k ci? true c.checkedPrivTcMods c.privTcPartials c.tcSummary
    checkDeclCache env k ci? true (!(isFw && ci?.any (isCompileTimeMetaDecl env k ·))) (!isFw) c

def verifyReachableWithCSimp (env : Environment) (reachable : Array Name) (roots : List Name := [])
    (envVerifiedAll : Bool := false) (hints : VerifyHints := {}) : Except String (Std.HashMap Name (Array Name)) := do
  let csimpRepls ← if envVerifiedAll then pure (collectCSimpData env).2 else verifyCSimpClean env
  let (clean, _, kernelSeeds) ← reachable.foldlM (verifyReachableEntry env envVerifiedAll hints)
    (Std.HashSet.emptyWithCapacity (if envVerifiedAll then 64 else 1024), Std.HashSet.emptyWithCapacity 512, roots.toArray)
  let (kernelClosure, _) ← walkKernelClosure env csimpRepls false kernelSeeds (Std.HashSet.emptyWithCapacity 4096)
  discard <| kernelClosure.foldM (verifyReachableKernelEntry env envVerifiedAll hints.skipFramework)
    { axioms := clean, partials := Std.HashSet.emptyWithCapacity 4096, mutRefs := Std.HashSet.emptyWithCapacity (if envVerifiedAll then 64 else 4096),
      cleanAxiomMods := hints.cleanAxiomMods, checkedPrivTcMods := hints.checkedPrivTcMods, privTcPartials := hints.privTcPartials, tcSummary := hints.tcSummary }
  return csimpRepls

def verifyReachable (env : Environment) (reachable : Array Name) (roots : List Name := []) : Except String Unit :=
  discard <| verifyReachableWithCSimp env reachable roots false

private def irSpecTarget? (env : Environment) (n : Name) : Option Name :=
  let rec parts : Name → List (Sum String Nat) → List (Sum String Nat)
    | .anonymous, acc => acc | .str p s, acc => parts p (.inl s :: acc) | .num p k, acc => parts p (.inr k :: acc)
  let rec find : List (Sum String Nat) → Option Name
    | [] => none
    | .inl "_at_" :: rest =>
        let cand := rest.foldl (init := Name.anonymous) fun a => fun | .inl s => .str a s | .inr k => .num a k
        match owningKernelConst? env cand with
        | some o => if !isToolchainModule (definingModule env o) then some o else find rest | none => find rest
    | _ :: rest => find rest
  find (parts n [])

private def resolveIrTarget (env : Environment) (n : Name) : Name :=
  match owningKernelConst? env n with
  | some o => if isToolchainModule (definingModule env o) then (irSpecTarget? env n).getD o else o
  | none   => (irSpecTarget? env n).getD n

@[inline] private def checkNonFwPartRefs (env : Environment) (n : Name) (c : VerifyCache) : Except String VerifyCache :=
  if isFrameworkModule (definingModule env n) then .ok c else checkDeclCache env n none false true true c

private def checkTransitiveIr (env : Environment) (modIrMap : Std.HashMap Name Lean.IR.FnBody)
    (irName modName : Name) : Nat → Array Name → VerifyCache → Except String VerifyCache
  | fuel, irStack, cache =>
      if irStack.isEmpty then .ok cache
      else match fuel with
        | 0 => .error s!"kernel gate: transitive IR callee check for `{irName}` in `{modName}` exceeded fuel limit"
        | fuel + 1 => do
            let c := irStack.back!; let irStack := irStack.pop
            if cache.irNodes.contains c then checkTransitiveIr env modIrMap irName modName fuel irStack cache
            else
              let { axioms, partials, mutRefs, irNodes, cleanAxiomMods, checkedPrivTcMods, privTcPartials, tcSummary } := cache
              let mut cache : VerifyCache := { axioms, partials, mutRefs, irNodes := irNodes.insert c, cleanAxiomMods, checkedPrivTcMods, privTcPartials, tcSummary }
              checkIrCallee env true true irName modName true c cache.partials checkedPrivTcMods privTcPartials tcSummary
              let cOwner := (owningKernelConst? env c).getD c; let cTarget := resolveIrTarget env c
              cache ← checkNonFwPartRefs env cOwner cache
              if cTarget != cOwner then cache ← checkNonFwPartRefs env cTarget cache
              let cTargetMod := definingModule env cTarget
              let cb? := (modIrMap.get? c).orElse fun _ =>
                if !isToolchainModule cTargetMod && !isFrameworkModule cTargetMod then
                  match Lean.IR.findEnvDecl env c with | some (.fdecl (body := cb) ..) => some cb | _ => none
                else none
              checkTransitiveIr env modIrMap irName modName fuel (cb?.elim irStack (callees · irStack)) cache

@[noinline] private def verifyConstEntry (env : Environment) (modName : Name) (isNonFw : Bool)
    (csimpThms : SSet Name) (c : VerifyCache) (ci : ConstantInfo) : Except String VerifyCache := do
  let n := ci.name
  if isNonFw && csimpThms.contains n then throw (csimpErr n modName)
  match ci with
  | .axiomInfo _ => throw s!"kernel gate: custom `axiom {n}` declared in `{modName}` is forbidden"
  | .thmInfo _   =>
      let isRealizedLeanMetaEq :=
        (Lean.declRangeExt.find? env n).isNone &&
        (match n with | .str base s => (s.startsWith "eq_" || s == "eq_def") && !env.contains base | _ => false) &&
        exprHasConst (isMetaNamespaceConst env) ci.type
      checkDeclCache env n (some ci) true false false c (allowUnloadedLean := !isNonFw || isRealizedLeanMetaEq)
  | _ =>
      if !isNonFw && isCompileTimeMetaDecl env n ci then return c
      verifyUserDecl env modName n (some ci) (checkIr := false)
      let isUserMeta := isNonFw && hasMetaReturnType env ci.type
      let chk := isNonFw && !isUserMeta
      checkDeclCache env n (some ci) true chk chk c (allowUnloadedLean := !isNonFw || isUserMeta)

@[noinline] private def verifyIrDeclEntry (env : Environment) (modIrMap : Std.HashMap Name Lean.IR.FnBody)
    (modName : Name) (isNonFw : Bool) (c : VerifyCache) (d : Lean.IR.Decl) : Except String VerifyCache := do
  let .fdecl (f := irName) (body := b) .. := d | return c
  let irCallees := callees b #[]
  if !isNonFw then
    if !irCallees.any isRuntimeLoopConst then return c
    let owner := resolveIrTarget env irName; let ownerCi? := env.find? owner
    if ownerCi?.elim (hasRegBuiltin irName) (isCompileTimeMetaDecl env owner ·) then return c
    for callee in irCallees do checkIrCallee env false false irName modName false callee
    return c
  let owner := resolveIrTarget env irName; let ownerCi? := env.find? owner
  let checkTcPartials := !ownerCi?.any (hasMetaReturnType env ·.type)
  for callee in irCallees do checkIrCallee env true checkTcPartials irName modName false callee c.partials c.checkedPrivTcMods c.privTcPartials c.tcSummary
  if checkTcPartials && !c.irNodes.contains irName then
    let { axioms, partials, mutRefs, irNodes, cleanAxiomMods, checkedPrivTcMods, privTcPartials, tcSummary } := c
    checkTransitiveIr env modIrMap irName modName 200000 irCallees { axioms, partials, mutRefs, irNodes := irNodes.insert irName, cleanAxiomMods, checkedPrivTcMods, privTcPartials, tcSummary }
  else return c

private structure VerifySlice where
  modIdx  : Nat
  cStart  : Nat
  cEnd    : Nat
  irStart : Nat
  irEnd   : Nat
  modIr   : Std.HashMap Name Lean.IR.FnBody := {}

private def verifyRangeAux {α : Type} (arr : Array α) (stop : Nat) (f : VerifyCache → α → Except String VerifyCache) :
    Nat → Nat → VerifyCache → Except String VerifyCache
  | 0, _, c => .ok c
  | fuel + 1, i, c => if h : i < arr.size then if i < stop then do verifyRangeAux arr stop f fuel (i + 1) (← f c arr[i]) else .ok c else .ok c

private def verifySlices (env : Environment) (slices : Array VerifySlice) (initCap : Nat) (hints : VerifyHints) : Except String Nat := do
  let mk (_ : Unit) := Std.HashSet.emptyWithCapacity initCap
  let c0 : VerifyCache := {
    axioms := mk (), partials := mk (), mutRefs := mk (), irNodes := mk (),
    cleanAxiomMods := hints.cleanAxiomMods, checkedPrivTcMods := hints.checkedPrivTcMods, privTcPartials := hints.privTcPartials, tcSummary := hints.tcSummary }
  let (modNames, modData) := (env.header.moduleNames, env.header.moduleData)
  let csimpThms := (Lean.Compiler.CSimp.ext.getState env).thmNames
  let (_, checkedCount) ← slices.foldlM (init := (c0, 0)) fun (c, cnt) sl => do
    let modName := modNames[sl.modIdx]!; let isNonFw := !isFrameworkModule modName
    let c ← if sl.cStart < sl.cEnd then
      let consts := modData[sl.modIdx]!.constants
      verifyRangeAux consts sl.cEnd (verifyConstEntry env modName isNonFw csimpThms) (sl.cEnd - sl.cStart) sl.cStart c
    else pure c
    let c ← if sl.irStart < sl.irEnd then
      let irEntries := moduleIrEntries env sl.modIdx
      verifyRangeAux irEntries sl.irEnd (verifyIrDeclEntry env sl.modIr modName isNonFw) (sl.irEnd - sl.irStart) sl.irStart c
    else pure c
    return (c, cnt + (sl.cEnd - sl.cStart))
  return checkedCount

private def pushSliceChunks (total chunkSz : Nat) (mk : Nat → Nat → VerifySlice × Nat)
    (st : Array (VerifySlice × Nat) × Nat) : Array (VerifySlice × Nat) × Nat :=
  let nChunks := (total + chunkSz - 1) / chunkSz
  nChunks.fold (init := st) fun k _ (acc, tot) =>
    let s := k * chunkSz; let item := mk s (min total (s + chunkSz)); (acc.push item, tot + item.2)

private def clearOverrideTargets {α : Type} (env : Environment) (srcModIdx : Nat) (entries : Array (Name × α)) (fwOk : Array Bool) : Array Bool :=
  entries.foldl (init := fwOk) fun acc (declName, _) =>
    match env.getModuleIdxFor? declName with
    | some tgt => if tgt.toNat != srcModIdx && acc.getD tgt.toNat false then acc.set! tgt.toNat false else acc
    | none => acc

private def sanitizeVerifiedFwMods (env : Environment) (verifiedFwMods : Array Bool) : Array Bool :=
  if verifiedFwMods.isEmpty then verifiedFwMods
  else
    let modNames := env.header.moduleNames
    (min modNames.size verifiedFwMods.size).fold (init := verifiedFwMods) fun i _ acc =>
      if isToolchainModule modNames[i]! then acc
      else
        let acc := clearOverrideTargets env i (Lean.Compiler.implementedByAttr.ext.getModuleEntries env i) acc
        let acc := clearOverrideTargets env i (Lean.externAttr.ext.getModuleEntries env i) acc
        let acc := clearOverrideTargets env i (Lean.exportAttr.ext.getModuleEntries env i) acc
        let acc := clearOverrideTargets env i (Lean.regularInitAttr.ext.getModuleEntries env i) acc
        clearOverrideTargets env i (Lean.builtinInitAttr.ext.getModuleEntries env i) acc

def isAxiomCacheTarget (m : Name) (fwVerified : Bool) : Bool :=
  fwVerified || m.getRoot == `Init || m.getRoot == `Std

private def constHitsDirty (env : Environment) (isExportedTc : Bool) (dirty : Std.HashSet Name) (ci : ConstantInfo) : Bool :=
  match ci with
  | .axiomInfo ax =>
      if allowedKernelAxioms.contains ax.name && !ax.isUnsafe then false
      else if isExportedTc && Lean.getOriginalConstKind? env ax.name != some .axiom then
        (pureCollectAxioms env ax.name).any (!allowedKernelAxioms.contains ·)
      else true
  | .defnInfo v | .thmInfo v | .opaqueInfo v =>
      !dirty.isEmpty && (exprHasConst dirty.contains ci.type || exprHasConst dirty.contains v.value)
  | .inductInfo v => !dirty.isEmpty && (exprHasConst dirty.contains ci.type || v.ctors.any dirty.contains)
  | .ctorInfo v   => !dirty.isEmpty && (exprHasConst dirty.contains ci.type || dirty.contains v.name)
  | .recInfo v    => !dirty.isEmpty && (exprHasConst dirty.contains ci.type || v.all.any dirty.contains)
  | _             => !dirty.isEmpty && exprHasConst dirty.contains ci.type

private def scanModDirtyFixpoint (env : Environment) (isExportedTc : Bool) (consts : Array ConstantInfo) :
    Nat → Std.HashSet Name → Bool → Std.HashSet Name × Bool
  | 0, dirty, anyDirty => (dirty, anyDirty)
  | fuel + 1, dirty, anyDirty =>
      let (dirty', added) := consts.foldl (init := (dirty, false)) fun (d, ch) ci =>
        if d.contains ci.name then (d, ch)
        else if constHitsDirty env isExportedTc d ci then (d.insert ci.name, true)
        else (d, ch)
      if added then scanModDirtyFixpoint env isExportedTc consts fuel dirty' true else (dirty', anyDirty)

private def scanModNewlyDirty (env : Environment) (isExportedTc : Bool) (consts : Array ConstantInfo) (baseDirty : Std.HashSet Name) : Bool × Array Name :=
  let (d', anyDirty) := scanModDirtyFixpoint env isExportedTc consts (consts.size + 1) baseDirty false
  if !anyDirty then (false, #[])
  else (true, consts.foldl (init := #[]) fun acc ci => if !baseDirty.contains ci.name && d'.contains ci.name then acc.push ci.name else acc)

private def computeDirtyFixpoint (env : Environment) (modNames : Array Name) (modData : Array ModuleData) (idxMap : Std.HashMap Name Nat) (n : Nat) :
    Nat → Array Nat → Std.HashSet Name → Array Bool → Array Bool
  | 0, _, _, _ => Array.replicate n true
  | fuel + 1, cands, dirty, dirtyMod =>
      if cands.isEmpty then dirtyMod
      else
        let nW := min 4 cands.size
        let chunk := (cands.size + nW - 1) / nW
        let tasks := nW.fold (init := #[]) fun w _ acc =>
          let s := w * chunk; let e := min cands.size (s + chunk)
          if s < e then acc.push (Task.spawn fun _ => (cands.extract s e).map fun i => (i, scanModNewlyDirty env (modData[i]!.isModule && isToolchainModule modNames[i]!) modData[i]!.constants dirty)) else acc
        let (dirty', dirtyMod', newDirtyMod, grew) := tasks.foldl (init := (dirty, dirtyMod, Array.replicate n false, false)) fun st t =>
          t.get.foldl (init := st) fun (d, dm, ndm, g) (i, (anyD, added)) =>
            if !anyD then (d, dm, ndm, g)
            else
              let d' := added.foldl (init := d) fun s nm => s.insert nm
              (d', dm.set! i true, if added.isEmpty then ndm else ndm.set! i true, g || !added.isEmpty)
        if !grew then dirtyMod'
        else
          let impAffected := n.fold (init := Array.mkEmpty n) fun i _ aff =>
            let hit := modData[i]!.imports.any fun imp =>
              match idxMap.get? imp.module with | some j => newDirtyMod.getD j false || aff.getD j false | none => false
            aff.push hit
          let nextCands := cands.filter fun i => impAffected[i]!
          computeDirtyFixpoint env modNames modData idxMap n fuel nextCands dirty' dirtyMod'

def computeCleanAxiomMods (env : Environment) (initClean : Array Bool) (verifiedFw : Array Bool) : Array Bool :=
  let (modNames, modData) := (env.header.moduleNames, env.header.moduleData)
  let n := min modNames.size modData.size
  let idxMap := n.fold (init := Std.HashMap.emptyWithCapacity n) fun i _ m => m.insert modNames[i]! i
  let init := n.fold (init := Array.mkEmpty n) fun i _ acc => acc.push (initClean.getD i false)
  let tracked := n.fold (init := Array.mkEmpty n) fun i _ tr =>
    let m := modNames[i]!
    let okSelf := init[i]! || isAxiomCacheTarget m (verifiedFw.getD i false)
    let okImps := okSelf && modData[i]!.imports.all fun imp =>
      match idxMap.get? imp.module with | some j => tr.getD j false | none => false
    tr.push okImps
  let (dirty0, dirtyMod0, cands0) := n.fold (init := (Std.HashSet.emptyWithCapacity 64, Array.replicate n false, Array.mkEmpty n)) fun i _ (d, dm, cs) =>
    if init[i]! || !tracked[i]! then (d, dm, cs)
    else if modNames[i]! == `Init.Prelude then
      let (d', anyD) := scanModDirtyFixpoint env (modData[i]!.isModule && isToolchainModule modNames[i]!) modData[i]!.constants (modData[i]!.constants.size + 1) d false
      (d', if anyD then dm.set! i true else dm, cs)
    else (d, dm, cs.push i)
  let dirtyMod := computeDirtyFixpoint env modNames modData idxMap n (n + 1) cands0 dirty0 dirtyMod0
  n.fold (init := init) fun i _ acc => if tracked[i]! && !dirtyMod[i]! then acc.set! i true else acc

def verifyProjectEnv (env : Environment) (skipFramework : Bool := false) (hints : VerifyHints := {}) : Except String Nat := do
  discard <| verifyCSimpClean env
  let fwOk := sanitizeVerifiedFwMods env hints.verifiedFwMods
  let (modNames, modData) := (env.header.moduleNames, env.header.moduleData)
  let (slices, totalWeight, cachedCnt) := (min modNames.size modData.size).fold (init := (#[], 0, 0)) fun i _ (sls, wTot, cCnt) =>
    let m := modNames[i]!
    if isToolchainModule m || (skipFramework && isFrameworkModule m) then (sls, wTot, cCnt)
    else
      let cSz := modData[i]!.constants.size
      if isFrameworkModule m && fwOk.getD i false then (sls, wTot, cCnt + cSz)
      else
        let irEntries := moduleIrEntries env i; let irSz := irEntries.size
        if cSz == 0 && irSz == 0 then (sls, wTot, cCnt)
        else
          let isNonFw := !isFrameworkModule m
          let modIr := if !isNonFw then {} else irEntries.foldl (init := ({} : Std.HashMap Name Lean.IR.FnBody)) fun mp d =>
            match d with | .fdecl (f := irName) (body := b) .. => mp.insert irName b | _ => mp
          let chunkSz := 1200
          let (sls', wTot') := if cSz <= chunkSz && irSz <= chunkSz * 2 then
              let w := cSz * (if isNonFw then 3 else 1) + irSz / (if isNonFw then 2 else 8) + 1
              (sls.push ({ modIdx := i, cStart := 0, cEnd := cSz, irStart := 0, irEnd := irSz, modIr }, w), wTot + w)
            else
              let st1 := pushSliceChunks cSz chunkSz (fun s e => ({ modIdx := i, cStart := s, cEnd := e, irStart := 0, irEnd := 0, modIr }, (e - s) * (if isNonFw then 3 else 1) + 1)) (sls, wTot)
              pushSliceChunks irSz (chunkSz * 2) (fun s e => ({ modIdx := i, cStart := 0, cEnd := 0, irStart := s, irEnd := e, modIr }, (e - s) / (if isNonFw then 2 else 8) + 1)) st1
          (sls', wTot', cCnt)
  if slices.isEmpty then return cachedCnt
  if totalWeight < 3500 || slices.size < 4 then
    return cachedCnt + (← verifySlices env (slices.map Prod.fst) (max 2048 (totalWeight * 2)) hints)
  let nWorkers := min 4 slices.size
  let (buckets, _) := (slices.qsort (·.2 > ·.2)).foldl (init := (Array.replicate nWorkers #[], Array.replicate nWorkers 0))
    fun (bs, ls) (sl, w) =>
      let bestW := nWorkers.fold (init := 0) fun wi _ best => if ls[wi]! < ls[best]! then wi else best
      (bs.set! bestW (bs[bestW]!.push sl), ls.set! bestW (ls[bestW]! + w))
  let tasks := buckets.map fun b => Task.spawn fun _ => verifySlices env b 2048 hints
  tasks.foldlM (init := cachedCnt) fun acc t => return acc + (← t.get)

def verifyDeclsInModule (env : Environment) (modName : Name) (declNames : List Name) (hints : VerifyHints := {}) :
    Except String (List (Name × Except String Unit)) := do
  let some modIdx := env.header.moduleNames.idxOf? modName
    | throw s!"module `{modName}` not loaded in environment"
  let isNonFw := !isFrameworkModule modName
  let csimpThms := (Lean.Compiler.CSimp.ext.getState env).thmNames
  let irEntries := moduleIrEntries env modIdx
  let modIrMap := if !isNonFw then {} else irEntries.foldl (init := ({} : Std.HashMap Name Lean.IR.FnBody)) fun m d =>
    match d with | .fdecl (f := irName) (body := b) .. => m.insert irName b | _ => m
  return declNames.map fun declName => (declName, do
    let some ci := env.find? declName | throw s!"declaration `{declName}` not found in `{modName}`"
    let c0 : VerifyCache := {
      axioms := {}, partials := {}, mutRefs := {}, irNodes := {},
      checkedPrivTcMods := hints.checkedPrivTcMods, privTcPartials := hints.privTcPartials, tcSummary := hints.tcSummary }
    let c1 ← verifyConstEntry env modName isNonFw csimpThms c0 ci
    discard <| irEntries.foldlM (init := c1) fun c d =>
      match d with
      | .fdecl (f := irName) .. =>
          if resolveIrTarget env irName == declName then verifyIrDeclEntry env modIrMap modName isNonFw c d else pure c
      | _ => pure c)

end Js

end
