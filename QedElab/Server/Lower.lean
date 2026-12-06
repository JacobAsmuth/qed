module
public import Qed.Server.Core
public import QedElab.Server.Syntax
public import QedElab.Server.Registry
public import QedElab.Server.Db.QueryLower

public section

namespace Qed.Server
open Qed.Lang

/-! ## Compile-Time Unhandled-Error Guards (`srvEnsureUnit` & `srvRejectUnhandledErr`) -/

section Guards
open Lean Meta Elab Term

@[noinline] private def isApiErrExcept (ty : Expr) : MetaM Bool := do
  if ty.isAppOfArity ``Except 2 then return (← whnf ty.getAppArgs[0]!).isConstOf ``ApiError else return false

@[noinline] private def elabSrvGuard (kind : Nat) (errMsg : String) : TermElab := fun stx expectedType? => do
  let e ← elabTerm (stx.getArg 1) (if kind == 0 then none else expectedType?); synthesizeSyntheticMVarsNoPostponing
  let ty ← whnf (← inferType e)
  if kind == 0 then
    if ty.isAppOf ``Except || ty.isAppOf ``Option then throwErrorAt stx m!"unhandled fallible or optional expression of type `{← ppExpr ty}`; append `?` to propagate or `catch` to handle"
    return ← ensureHasType (mkConst ``Unit) e
  if kind == 1 then
    if ← isApiErrExcept ty then throwErrorAt stx m!"unhandled fallible `T!` value of type `{← ppExpr ty}`; append `?` to propagate errors or use `catch` to recover"
  else if let some inner := ty.getAppArgs.back? then if ← isApiErrExcept (← whnf inner) then throwErrorAt stx errMsg
  return e

@[noinline] def elabSrvEnsureUnit : TermElab := elabSrvGuard 0 ""
@[noinline] def elabSrvRejectErr  : TermElab := elabSrvGuard 1 ""
@[noinline] def elabSrvAwaitPlain : TermElab := elabSrvGuard 2 "unhandled fallible `await` expression; append `?` to propagate errors or use `let x = await ... catch err:` to handle them inline"
@[noinline] def elabSrvLocalPlain : TermElab := elabSrvGuard 2 "unhandled fallible expression; append `?` to propagate errors or use `let x = ... catch err:` to handle them inline"

initialize do
  Term.termElabAttribute.addBuiltin ``srvEnsureUnitStx ``elabSrvEnsureUnit elabSrvEnsureUnit
  Term.termElabAttribute.addBuiltin ``srvRejectErrStx ``elabSrvRejectErr elabSrvRejectErr
  Term.termElabAttribute.addBuiltin ``srvAwaitPlainStx ``elabSrvAwaitPlain elabSrvAwaitPlain
  Term.termElabAttribute.addBuiltin ``srvLocalPlainStx ``elabSrvLocalPlain elabSrvLocalPlain

end Guards

/-! ## Persistent Registries & Lowering State -/

export Qed (ServerMethodInfo ServerInfo serverRegistry)

inductive StateAccessRule where
  | pureStep (stateVar : Lean.Ident) (overrides : Array (String × Lean.Ident) := #[])
  | invariantProp (curVar oldVar : Lean.Ident) (inOld : Bool)
  | forbidAsyncOutsideAtomic | forbidInRequires | forbidInEnsures | statelessServer

structure SrvChanSig where (name : String) (mkEmitId : Lean.Ident) (paramCount : Nat) (hasEnsures : Bool)

structure SrvHelperSig where
  (name : String) (defId : Lean.Ident) (minParamCount paramCount : Nat)
  (isMonadic : Bool) (isFallible : Bool := true) (isAsyncIo : Bool := false) (txUnsafeReason : String := "")
  (takesAtomic : Bool) (usedEnvs : Array Lean.Ident := #[]) (takesCtx : Bool := true)
  (mutatesState dbWrite : Bool) (hasCookieOp : Bool := false)

inductive CallHoistCtx where | normal | unwrap | rawMonadic deriving BEq

structure LowerCtx where
  (fnName : String) (stateFields envVars locals : Array String := #[]) (envIdents : Array Lean.Ident := #[])
  (stateRule : StateAccessRule := .statelessServer) (allowAwait allowUnwrap hasFallible forbidCtxEnv wrapReturnSumInl isHttpRoute isStreamRoute : Bool := false)
  (innerOptTy? domainErrTy? ctxTerm? : Option Lean.Term := none)
  (channels : Array SrvChanSig := #[]) (helpers : Array SrvHelperSig := #[]) (emitAcc? : Option Lean.Ident := none)
  (dbs : Array (String × DatabaseInfo) := #[]) (services : Array (String × ServiceInfo) := #[])
  (activeDbTx? : Option (String × Lean.Ident) := none) (txDbAliases : Array (String × DatabaseInfo × Lean.Term) := #[])
  (txScopeLabel? : Option String := none) (callHoist : CallHoistCtx := .normal)
  (mutLocals : Array Lean.Ident := #[]) (loopMuts? : Option (Array Lean.Ident) := none)

inductive HoistedStep where
  | awaitUnwrap (ref : Lean.Syntax) (tmp : Lean.Ident) (callTerm : Lean.Term)
  | awaitPlain  (ref : Lean.Syntax) (tmp : Lean.Ident) (callTerm : Lean.Term) (isExplicit : Bool := true)
  | pureUnwrap  (tmp : Lean.Ident) (valTerm : Lean.Term)

structure LowerState where
  (nextId : Nat := 0) (mutated : Array String := #[]) (dbWrite hasCookieOp hasSseOp hasAsyncIo : Bool := false)
  (txUnsafeReason : String := "") (extRoots : Array Lean.Name := #[]) (hoisted : Array HoistedStep := #[])

abbrev LowerM := StateRefT LowerState Lean.Elab.Command.CommandElabM

@[noinline] private def recordTxUnsafe (reason : String) : LowerM Unit :=
  if reason.isEmpty then pure () else modify fun s => if s.txUnsafeReason.isEmpty then { s with txUnsafeReason := reason } else s

private inductive LValStep where | field (id : Lean.Ident) | index (idxTerm : Lean.Term)
private inductive AtomicKind where | sync | explicit | inferred deriving BEq
private inductive BlockMode where | pure (kind : AtomicKind) (s₀ sCur : Lean.Ident) | async (stateTyTerm? : Option Lean.Term) | infallibleAsync

@[noinline, nospecialize] private def lowerErr {α : Type} (ref : Lean.Syntax) (msg : String) : LowerM α := Lean.throwErrorAt ref msg
@[noinline, nospecialize] private def foldlLower {α β : Type} (xs : Array α) (init : β) (f : β → α → LowerM β) : LowerM β := xs.foldlM f init
@[noinline, nospecialize] private def foldrLower {α β : Type} (xs : Array α) (init : β) (f : α → β → LowerM β) : LowerM β := xs.foldrM f init
@[noinline, nospecialize] private def mapLower {α β : Type} (xs : Array α) (f : α → LowerM β) : LowerM (Array β) := xs.mapM f
@[noinline, nospecialize] private def liftLowerMacro {α : Type} (m : Lean.MacroM α) : LowerM α := liftM (liftMacroCmd m)
@[noinline] private def freshIdent (pfx : String) : LowerM Lean.Ident := do
  let n := (← get).nextId; modify fun s => { s with nextId := n + 1 }; return Lean.mkIdent (Lean.Name.mkSimple s!"{pfx}{n}")

/-! ## Static AST Queries -/

private def matchTxStmt? (stx : Lean.Syntax) : Option (Lean.Syntax × String × Option Lean.Ident × Array Lean.Syntax) :=
  if stx.getKind == ``qedStmtDbTransaction then
    let dotStx := stx.getArg 0; let idNode := if dotStx.isIdent then dotStx else dotStx.getArg 0
    let aliasName := match idNode.getId.eraseMacroScopes with | .str (.str .anonymous a) "transaction" => a | _ => ""
    let optAs := stx.getArg 1
    some (dotStx, aliasName, if optAs.getNumArgs == 2 then some ⟨optAs.getArg 1⟩ else none, suiteStmts (stx.getArg 3))
  else none

private def matchNamedStmtCall? (stx : Lean.Syntax) : Option (String × Array Lean.Syntax) := do
  guard (stx.getKind == ``qedStmtExpr)
  let e := unwrapParens1 (stx.getArg 0); guard (e.getKind == ``qedCall)
  match extractDottedChain? (e.getArg 0) with | some [nm] => some (nm, (e.getArg 2).getSepArgs) | _ => none

private def matchSrvEmitStmt? (stx : Lean.Syntax) : Option (Lean.Ident × Array Lean.Syntax) := do
  guard (stx.getKind == ``qedStmtExpr)
  let (chId, meth, rawArgs) ← matchIdentMethodCall? (stx.getArg 0); guard (meth == "emit"); return (chId, rawArgs)

private def stripQedPrefix : List String → List String
  | "Qed" :: rest => rest | xs => xs

private def localEffectBuiltins : Array (List String × String) := #[
  (["Time", "nowMs"], "Time.nowMs"), (["Time", "nowSec"], "Time.nowSec"), (["Timestamp", "now"], "Timestamp.now"),
  (["Random", "hex"], "Random.hex"), (["Random", "bytes"], "Random.bytes"), (["Random", "uuid"], "Random.uuid"),
  (["Uuid", "v4"], "Uuid.v4"), (["Uuid", "v7"], "Uuid.v7"),
  (["newId"], "newId"), (["Server", "newId"], "newId"), (["mintBearerToken"], "mintBearerToken"), (["Server", "mintBearerToken"], "mintBearerToken")]
private def matchLocalEffectBuiltin? (chain : List String) : Option String := (localEffectBuiltins.find? (·.1 == stripQedPrefix chain)).map Prod.snd

private def matchPureCryptoBuiltin? (chain : List String) : Option String :=
  match stripQedPrefix chain with
  | ["Crypto", m] => if ["sha256", "sha256Hex", "hmacSha256", "hmacSha256Hex", "constEq"].contains m then some s!"Crypto.{m}" else none
  | ["hashBearerToken"] | ["Server", "hashBearerToken"] => some "hashBearerToken"
  | _ => none

private def classifyTxUnsafeBuiltin? (chain : List String) : Option (String × String) :=
  let d := String.intercalate "." chain
  match stripQedPrefix chain with
  | "Webhook" :: _ | "Server" :: "Webhook" :: _ | "Http" :: _ => some (s!"performs outbound HTTP (`{d}`)", s!"cannot perform outbound HTTP call `{d}`")
  | ["Time", "sleep"] => some (s!"sleeps (`{d}`)", s!"cannot sleep (`{d}`)")
  | "Proc" :: _ => some (s!"spawns a subprocess (`{d}`)", s!"cannot spawn subprocess `{d}`")
  | "Fs" :: _ => some (s!"performs filesystem I/O (`{d}`)", s!"cannot perform filesystem I/O `{d}`")
  | ["Db", "postgres"] => some ("queries an external PostgreSQL database", "cannot query external PostgreSQL via `Db.postgres`")
  | _ => none

def exprHasAwait (stx : Lean.Syntax) : Bool := stxAny (·.getKind == ``qedAwait) stx
def exprHasLocalEffectBuiltin (stx : Lean.Syntax) : Bool :=
  stxAny (fun s => s.getKind == ``qedCall && match extractDottedChain? (s.getArg 0) with | some ch => (matchLocalEffectBuiltin? ch).isSome | none => false) stx
def blockHasAwait (stmts : Array Lean.Syntax) : Bool :=
  stmts.any (stxAny fun s => s.getKind == ``qedAwait || (matchTxStmt? s).isSome ||
    (matchNamedStmtCall? s).any fun (nm, _) => nm == "setCookie" || nm == "clearCookie" || nm == "send")
def blockHasMonadicEffect (env : Lean.Environment) (currNs : Lean.Name) (openDecls : List Lean.OpenDecl)
    (helpers : Array SrvHelperSig) (services : Array (String × ServiceInfo)) (stmts : Array Lean.Syntax) : Bool :=
  blockHasAwait stmts || stmts.any (stxAny fun s =>
    if s.getKind != ``qedCall then false
    else (extractDottedChain? (s.getArg 0)).any fun ch =>
      (matchLocalEffectBuiltin? ch).isSome || match ch with
        | [nm] => helpers.any fun h => h.isMonadic && h.name == nm
        | [al, m] => ((services.find? (·.1 == al)).map Prod.snd |>.orElse fun _ => lookupService? env currNs openDecls (.mkSimple al)).any fun si =>
            si.methods.any fun mi => mi.isMonadic && mi.name == m
        | _ => false)
def blockHasEmit (stmts : Array Lean.Syntax) : Bool := stmts.any (stxAny fun s => (matchSrvEmitStmt? s).isSome)
def blockHasAtomic (stmts : Array Lean.Syntax) : Bool := stmts.any (stxAny (·.getKind == ``qedStmtAtomic))

private def ifCondParts (condN : Lean.Syntax) : Lean.Syntax × Array Lean.Name :=
  match matchIfCondLet? condN with | some (pat, sc) => (sc, collectQedPatIds pat) | none => (condN, #[])

private def stmtChildSuites (stx : Lean.Syntax) : Array Lean.Syntax × Array (Array Lean.Name × Array Lean.Syntax) :=
  match stx.getKind with
  | ``qedStmtIf =>
      let (hdrE, patIds) := ifCondParts (stx.getArg 1)
      (#[hdrE], #[(patIds, suiteStmts (stx.getArg 3))] ++ (desugarElifs (stx.getArg 4).getArgs (stx.getArg 5)).elim #[] fun es => #[(#[], es)])
  | ``qedStmtMatch => ((stx.getArg 1).getSepArgs, (stx.getArg 3).getArgs.map fun c => (collectCasePatIds (extractCasePatAlts (c.getArg 1)), suiteStmts (c.getArg 3)))
  | ``qedStmtFor => (#[stx.getArg 3], #[(collectLetBinderIds (stx.getArg 1), suiteStmts (stx.getArg 5))])
  | ``qedStmtAtomic => (#[], #[(#[], suiteStmts (stx.getArg 2))])
  | `Qed.Server.inferredAtomic => (#[], #[(#[], suiteStmts (stx.getArg 0))])
  | ``qedStmtDbTransaction => (#[], #[(#[], suiteStmts (stx.getArg 3))])
  | ``qedStmtLetElse => (#[stx.getArg 3], #[(#[], extractLetElseStmts stx)])
  | _ => (#[], #[])

private def stmtAlwaysTerminates (allowLoopExit : Bool) (stx : Lean.Syntax) (fuel : Nat := 256) : Bool :=
  match fuel with
  | 0 => false
  | fuel + 1 => match stx.getKind with
      | ``qedStmtReturn => true | ``qedStmtBreak | ``qedStmtContinue => allowLoopExit
      | ``qedStmtAtomic => (suiteStmts (stx.getArg 2)).any (stmtAlwaysTerminates allowLoopExit · fuel)
      | `Qed.Server.inferredAtomic => (suiteStmts (stx.getArg 0)).any (stmtAlwaysTerminates allowLoopExit · fuel)
      | ``qedStmtDbTransaction => (suiteStmts (stx.getArg 3)).any (stmtAlwaysTerminates false · fuel)
      | ``qedStmtIf => let ss := (stmtChildSuites stx).2; ss.size == 2 && ss.all fun (_, bs) => bs.any (stmtAlwaysTerminates allowLoopExit · fuel)
      | ``qedStmtMatch => let ss := (stmtChildSuites stx).2; !ss.isEmpty && ss.all fun (_, bs) => bs.any (stmtAlwaysTerminates allowLoopExit · fuel)
      | _ => false
def blockAlwaysTerminates (allowLoopExit : Bool) (stmts : Array Lean.Syntax) : Bool := stmts.any (stmtAlwaysTerminates allowLoopExit ·)
abbrev blockAlwaysReturns := blockAlwaysTerminates false

def ensureUnitReturn (ref : Lean.Syntax) (stmts : Array Lean.Syntax) : Array Lean.Syntax :=
  if blockAlwaysReturns stmts then stmts
  else let i := Lean.SourceInfo.fromRef ref; stmts.push (Lean.Syntax.node i ``qedStmtReturn #[Lean.Syntax.atom i "return", Lean.Syntax.node i Lean.nullKind #[]])

private def knownQMethodSet : Std.HashSet String :=
  #["toNat?", "toInt?", "head?", "back?", "getLast?", "get?", "find?", "findIdx?", "findSome?", "indexOf?",
    "str?", "nat?", "int?", "bool?", "num?", "arr?", "obj?", "strAt?", "natAt?", "intAt?", "boolAt?", "pathStr?",
    "parse?", "decode?", "decodeUrl?", "decodeString?", "fromUTF8?", "fromIso?", "parseNat?", "parseInt?",
    "lookup?", "getElem?", "maxAge?", "ofString?", "sqlIdent?"].foldl (·.insert ·) {}
private def leafOfDottedStr (s : String) : String := match s.splitOn "." |>.reverse with | h :: _ => h | [] => s

def exprHasUnwrapWith (knownQ boundLocals : Std.HashSet String) (stx : Lean.Syntax) (fuel : Nat := 2048) : Bool :=
  match fuel with
  | 0 => false
  | fuel + 1 => match stx.getKind with
      | ``qedUnwrap => true | ``qedDotIdent | ``qedLam1 | ``qedLamN | `Qed.Lang.qedQuantIn | `Qed.Lang.qedQuantVars => false
      | ``qedIdent => let s := (stx.getArg 0).getId.toString; s.endsWith "?" && !knownQ.contains (leafOfDottedStr s) && !boundLocals.contains s
      | ``qedProj => ((stx.getArg 2).isIdent && let f := (stx.getArg 2).getId.toString; f.endsWith "?" && !knownQ.contains f) || exprHasUnwrapWith knownQ boundLocals (stx.getArg 0) fuel
      | _ => stx.getArgs.any (exprHasUnwrapWith knownQ boundLocals · fuel)
def exprHasUnwrap (stx : Lean.Syntax) : Bool := exprHasUnwrapWith knownQMethodSet {} stx

private def stmtMayReturnEarly (stx : Lean.Syntax) (fuel : Nat := 256) : Bool :=
  match fuel with
  | 0 => true
  | fuel + 1 => match stx.getKind with
      | ``qedStmtReturn | ``qedStmtAtomic | `Qed.Server.inferredAtomic | ``qedStmtDbTransaction | ``qedStmtLetElse => true
      | ``qedStmtLet => (stx.getArg 5).getNumArgs > 0 || exprHasUnwrap (stx.getArg 4)
      | ``qedStmtIf | ``qedStmtMatch => let (es, suites) := stmtChildSuites stx; es.any exprHasUnwrap || suites.any fun (_, bs) => bs.any (stmtMayReturnEarly · fuel)
      | _ => exprHasUnwrap stx
def blockMayReturnEarly (stmts : Array Lean.Syntax) : Bool := stmts.any (stmtMayReturnEarly ·)

private def insertBoundNames (b : Std.HashSet String) (ns : Array Lean.Name) : Std.HashSet String :=
  ns.foldl (·.insert ·.toString) b

mutual
partial def findFreeVarInStx? (targets : Array String) (bound : Std.HashSet String) (stx : Lean.Syntax) (skipAtomic : Bool := false) : Option (Lean.Syntax × String) :=
  match stx.getKind with
  | ``qedStmtAtomic | `Qed.Server.inferredAtomic =>
      if skipAtomic then none
      else findFreeVarInStmts? targets bound (suiteStmts (if stx.getKind == ``qedStmtAtomic then stx.getArg 2 else stx.getArg 0)) 0 skipAtomic
  | ``qedIdent =>
      match (stx.getArg 0).getId.eraseMacroScopes.components with
      | root :: _ => let r := root.toString; if targets.contains r && !bound.contains r then some (stx, r) else none
      | [] => none
  | ``qedProj => findFreeVarInStx? targets bound (stx.getArg 0) skipAtomic
  | ``qedLam1 =>
      let b' := if (stx.getArg 0).isIdent then bound.insert (stx.getArg 0).getId.eraseMacroScopes.toString else bound
      findFreeVarInStx? targets b' (stx.getArg 2) skipAtomic
  | ``qedLamN =>
      let b' := (stx.getArg 1).getSepArgs.foldl (init := bound) fun acc p => insertBoundNames acc (collectLetBinderIds (p.getArg 0))
      findFreeVarInStx? targets b' (stx.getArg 4) skipAtomic
  | `Qed.Lang.qedQuantIn =>
      (findFreeVarInStx? targets bound (stx.getArg 3) skipAtomic).orElse fun _ =>
        findFreeVarInStx? targets (insertBoundNames bound (collectLetBinderIds (stx.getArg 1))) (stx.getArg 5) skipAtomic
  | `Qed.Lang.qedQuantVars =>
      let b' := (stx.getArg 1).getSepArgs.foldl (init := bound) fun acc b => acc.insert (qedAllVarIdent b).getId.eraseMacroScopes.toString
      findFreeVarInStx? targets b' (stx.getArg 3) skipAtomic
  | ``qedExprLet =>
      (findFreeVarInStx? targets bound (stx.getArg 4) skipAtomic).orElse fun _ =>
        findFreeVarInStx? targets (insertBoundNames bound (collectLetBinderIds (stx.getArg 1))) (stx.getArg 6) skipAtomic
  | ``qedExprFor =>
      (findFreeVarInStx? targets bound (stx.getArg 3) skipAtomic).orElse fun _ =>
        findFreeVarInStx? targets (insertBoundNames bound (collectQedPatIds (stx.getArg 1))) (stx.getArg 5) skipAtomic
  | ``qedExprIf =>
      let (hdrE, patIds) := ifCondParts (stx.getArg 1)
      (findFreeVarInStx? targets bound hdrE skipAtomic).orElse fun _ =>
        (findFreeVarInStx? targets (insertBoundNames bound patIds) (stx.getArg 3) skipAtomic).orElse fun _ =>
          (findFreeVarInStx? targets bound (stx.getArg 4) skipAtomic).orElse fun _ => findFreeVarInStx? targets bound (stx.getArg 5) skipAtomic
  | `Qed.Lang.exprElif =>
      let (hdrE, patIds) := ifCondParts (stx.getArg 1)
      (findFreeVarInStx? targets bound hdrE skipAtomic).orElse fun _ =>
        findFreeVarInStx? targets (insertBoundNames bound patIds) (stx.getArg 3) skipAtomic
  | ``qedExprMatch =>
      ((stx.getArg 1).getSepArgs.findSome? (findFreeVarInStx? targets bound · skipAtomic)).orElse fun _ =>
        (stx.getArg 3).getArgs.findSome? fun c =>
          findFreeVarInStx? targets (insertBoundNames bound (collectCasePatIds (extractCasePatAlts (c.getArg 1)))) (c.getArg 3) skipAtomic
  | `Qed.Lang.elifClause =>
      let (hdrE, patIds) := ifCondParts (stx.getArg 1)
      (findFreeVarInStx? targets bound hdrE skipAtomic).orElse fun _ =>
        findFreeVarInStmts? targets (insertBoundNames bound patIds) (suiteStmts (stx.getArg 3)) 0 skipAtomic
  | `Qed.Lang.catchSingle =>
      let b' := if (stx.getArg 0).isIdent then bound.insert (stx.getArg 0).getId.eraseMacroScopes.toString else bound
      findFreeVarInStmts? targets b' (suiteStmts (stx.getArg 2)) 0 skipAtomic
  | `Qed.Lang.qedStmtCase =>
      findFreeVarInStmts? targets (insertBoundNames bound (collectCasePatIds (extractCasePatAlts (stx.getArg 1)))) (suiteStmts (stx.getArg 3)) 0 skipAtomic
  | `Qed.Lang.suite => findFreeVarInStmts? targets bound (suiteStmts stx) 0 skipAtomic
  | ``qedStmtLet | ``qedStmtLetMut | ``qedStmtLetElse | ``qedStmtFor | ``qedStmtIf | ``qedStmtMatch =>
      findFreeVarInStmts? targets bound #[stx] 0 skipAtomic
  | _ => stx.getArgs.findSome? (findFreeVarInStx? targets bound · skipAtomic)

partial def findFreeVarInStmts? (targets : Array String) (bound : Std.HashSet String) (stmts : Array Lean.Syntax) (i : Nat) (skipAtomic : Bool := false) : Option (Lean.Syntax × String) :=
  if h : i < stmts.size then
    let st := stmts[i]
    match st.getKind with
    | ``qedStmtLet =>
        (findFreeVarInStx? targets bound (st.getArg 4) skipAtomic).orElse fun _ =>
          (findFreeVarInStx? targets bound (st.getArg 5) skipAtomic).orElse fun _ =>
            findFreeVarInStmts? targets (insertBoundNames bound (collectLetBinderIds (st.getArg 1))) stmts (i + 1) skipAtomic
    | ``qedStmtLetMut =>
        (findFreeVarInStx? targets bound (st.getArg 5) skipAtomic).orElse fun _ =>
          findFreeVarInStmts? targets (bound.insert (st.getArg 2).getId.eraseMacroScopes.toString) stmts (i + 1) skipAtomic
    | ``qedStmtLetElse =>
        (findFreeVarInStx? targets bound (st.getArg 3) skipAtomic).orElse fun _ =>
          (findFreeVarInStmts? targets bound (extractLetElseStmts st) 0 skipAtomic).orElse fun _ =>
            findFreeVarInStmts? targets (insertBoundNames bound (collectQedPatIds (st.getArg 1))) stmts (i + 1) skipAtomic
    | ``qedStmtFor =>
        (findFreeVarInStx? targets bound (st.getArg 3) skipAtomic).orElse fun _ =>
          (findFreeVarInStmts? targets (insertBoundNames bound (collectLetBinderIds (st.getArg 1))) (suiteStmts (st.getArg 5)) 0 skipAtomic).orElse fun _ =>
            findFreeVarInStmts? targets bound stmts (i + 1) skipAtomic
    | ``qedStmtIf =>
        let (hdrE, patIds) := ifCondParts (st.getArg 1)
        (findFreeVarInStx? targets bound hdrE skipAtomic).orElse fun _ =>
          (findFreeVarInStmts? targets (insertBoundNames bound patIds) (suiteStmts (st.getArg 3)) 0 skipAtomic).orElse fun _ =>
            (findFreeVarInStx? targets bound (st.getArg 4) skipAtomic).orElse fun _ =>
              (findFreeVarInStx? targets bound (st.getArg 5) skipAtomic).orElse fun _ =>
                findFreeVarInStmts? targets bound stmts (i + 1) skipAtomic
    | ``qedStmtMatch =>
        ((st.getArg 1).getSepArgs.findSome? (findFreeVarInStx? targets bound · skipAtomic)).orElse fun _ =>
          ((st.getArg 3).getArgs.findSome? (findFreeVarInStx? targets bound · skipAtomic)).orElse fun _ =>
            findFreeVarInStmts? targets bound stmts (i + 1) skipAtomic
    | _ => (findFreeVarInStx? targets bound st skipAtomic).orElse fun _ => findFreeVarInStmts? targets bound stmts (i + 1) skipAtomic
  else none
end

/-! ## Expression Lowering (`lowerExpr`) -/

section ExprLowering
open Lean Elab Command

private initialize importedQNamesCache : IO.Ref (Name × Std.HashSet String) ← IO.mkRef (.anonymous, {})

private def userQLeaf? (env : Environment) (n : Name) : Option String :=
  match n with
  | .str _ leaf => if leaf.endsWith "?" && !Qed.Diag.isToolchainRoot (Qed.Diag.modRootOf env n env.header.mainModule) (includeQed := true) then some leaf else none
  | _ => none

@[noinline] def getKnownQLeafNames : CommandElabM (Std.HashSet String) := do
  let env ← getEnv; let mod := env.header.mainModule; let (cMod, impSet) ← importedQNamesCache.get
  let base ← if cMod == mod then pure impSet else do
    let s := env.constants.map₁.fold (init := knownQMethodSet) fun acc n _ => match userQLeaf? env n with | some l => acc.insert l | none => acc
    importedQNamesCache.set (mod, s); pure s
  return env.constants.map₂.foldl (init := base) fun acc n _ => match userQLeaf? env n with | some l => acc.insert l | none => acc

private def stmtsHaveUnwrapAux (knownQ : Std.HashSet String) : Nat → Std.HashSet String → Array Syntax → Bool
  | 0, _, _ => false
  | fuel + 1, bound0, stmts =>
      let addIds (ns : Array Name) (b : Std.HashSet String) := ns.foldl (fun acc n => acc.insert n.toString) b
      (stmts.foldl (init := (false, bound0)) fun (found, bound) st =>
        if found then (true, bound)
        else
          let hasE := exprHasUnwrapWith knownQ bound
          match st.getKind with
          | ``qedStmtLet => (hasE (st.getArg 4) || hasE (st.getArg 5), addIds (collectLetBinderIds (st.getArg 1)) bound)
          | ``qedStmtLetMut => (hasE (st.getArg 5), bound.insert (st.getArg 2).getId.eraseMacroScopes.toString)
          | ``qedStmtLetElse | ``qedStmtIf | ``qedStmtMatch | ``qedStmtFor | ``qedStmtAtomic | ``qedStmtDbTransaction =>
              let (es, suites) := stmtChildSuites st
              (es.any hasE || suites.any fun (ids, bs) => stmtsHaveUnwrapAux knownQ fuel (addIds ids bound) bs,
               if st.getKind == ``qedStmtLetElse then addIds (collectQedPatIds (st.getArg 1)) bound else bound)
          | _ => (hasE st, bound)).1

@[noinline] def stmtsHaveUnwrapM (initLocals : Array String) (stmts : Array Syntax) : CommandElabM Bool := do
  return stmtsHaveUnwrapAux (← getKnownQLeafNames) 512 (initLocals.foldl (·.insert ·) {}) stmts

private def peelTrailingQ (knownQ : Std.HashSet String) (isBound : String → Bool) (id : Ident) : Ident × Nat :=
  let rec go : List Char → Nat → List Char × Nat
    | '?' :: rest, q => let cand := String.ofList ('?' :: rest).reverse; if knownQ.contains (leafOfDottedStr cand) || isBound cand then ('?' :: rest, q) else go rest (q + 1)
    | rev, q => (rev, q)
  let (revBase, q) := go id.getId.toString.toList.reverse 0
  if q == 0 then (id, 0) else (mkIdentFrom id ((String.ofList revBase.reverse |>.splitOn ".").foldl Name.str .anonymous), q)

@[noinline] private def checkStateRead (ref : Syntax) (ctx : LowerCtx) (field : String) : LowerM Ident :=
  match ctx.stateRule with
  | .pureStep sv _ => return sv
  | .invariantProp curV oldV inOld => return if inOld then oldV else curV
  | .forbidAsyncOutsideAtomic => lowerErr ref s!"cannot access server state `{field}` outside an `atomic:` block in `{ctx.fnName}`"
  | .forbidInRequires => lowerErr ref s!"`requires` precondition in `{ctx.fnName}` cannot reference mutable server state `{field}`; check `{field}` inside the function body instead"
  | .forbidInEnsures => lowerErr ref s!"`ensures` postcondition in `{ctx.fnName}` cannot reference mutable server state `{field}`; state postconditions on `result` and parameters only"
  | .statelessServer => lowerErr ref s!"unknown identifier `{field}`"

@[noinline] private def resolveStateFieldBase (qctx : PureQuotCtx) (ref : Syntax) (ctx : LowerCtx) (field : Name) : LowerM Term := do
  let sv ← checkStateRead ref ctx field.toString
  if let .pureStep _ ovs := ctx.stateRule then if let some (_, ovId) := ovs.find? (·.1 == field.toString) then return ⟨mkIdentFrom ref ovId.getId⟩
  return qctx.runPure `(($sv).$(mkIdentFrom ref field):ident)

@[noinline] private def resolveDottedIdent (qctx : PureQuotCtx) (ref : Syntax) (ctx : LowerCtx) (id : Ident) : LowerM Term := do
  match id.getId.components with
  | [] => lowerErr ref "empty identifier"
  | root :: rest =>
      let rStr := root.toString
      if rest.isEmpty && (rStr == "true" || rStr == "false" || rStr == "none") then
        return mkCIdent (if rStr == "true" then ``Bool.true else if rStr == "false" then ``Bool.false else `Option.none)
      else if ctx.locals.contains rStr then return qctx.runPure (foldProjTerms ref ⟨mkIdentFrom ref root⟩ rest)
      else if rStr == "ctx" || ctx.envVars.contains rStr then
        if ctx.forbidCtxEnv then
          lowerErr ref s!"`ensures` postcondition in `{ctx.fnName}` cannot reference {if rest.isEmpty && rStr != "ctx" then s!"`env` binding `{rStr}`" else s!"`{rStr}`"} because client decoders re-verify `ensures` on the wire"
        return qctx.runPure (foldProjTerms ref ⟨mkIdentFrom ref root⟩ rest)
      else if ctx.stateFields.contains rStr then
        return qctx.runPure (foldProjTerms ref (← resolveStateFieldBase qctx ref ctx root) rest)
      else do
        if !rest.isEmpty then modify fun s => { s with extRoots := pushUnique s.extRoots root }
        return ⟨id⟩

@[noinline] private def checkAllowUnwrap (ref : Syntax) (ctx : LowerCtx)
    (msg : String := s!"operator `?` cannot be used here in `{ctx.fnName}` (return type must be `T!` or `T?`, and `?` cannot appear inside lambdas or invariants)") : LowerM Unit := do
  unless ctx.allowUnwrap do lowerErr ref msg

@[noinline] private def hoistPureUnwraps (ref : Syntax) (ctx : LowerCtx) (qCount : Nat) (term0 : Term) : LowerM Term := do
  if qCount == 0 then return term0
  checkAllowUnwrap ref ctx
  let rec go : Nat → Term → LowerM Term
    | 0, t => pure t
    | n + 1, t => do let tmp ← freshIdent "_srvUnw"; modify fun s => { s with hoisted := s.hoisted.push (.pureUnwrap tmp t) }; go n ⟨tmp⟩
  go qCount term0

private abbrev SrvExprM := ReaderT (LowerCtx × PureQuotCtx) LowerM
@[noinline, nospecialize] private def exprErr {α : Type} (ref : Syntax) (msg : String) : SrvExprM α := liftM (lowerErr ref msg)
@[noinline, nospecialize] private def mapSrvExpr {α β : Type} (xs : Array α) (f : α → SrvExprM β) : SrvExprM (Array β) := fun r => mapLower xs (f · r)

@[noinline] private def lowerJsonPayload (go : ExprMode → Syntax → SrvExprM Term) (stx : Syntax) (fuel : Nat := 256) : SrvExprM Term :=
  match fuel with
  | 0 => exprErr stx "JSON literal nesting depth limit exceeded"
  | fuel + 1 => do
      let (qctx, u) := ((← read).2, unwrapParens1 stx)
      if let some (none, fields) := matchBraceRec? u then
        let pairs ← mapSrvExpr fields fun f => do
          let op := (f.getArg 1).getAtomVal; if op != "=" then exprErr f s!"`{op}` is not allowed inside a JSON object literal"
          return qctx.runPure (Db.mkPairTerm (Syntax.mkStrLit (f.getArg 0).getId.eraseMacroScopes.toString) (← lowerJsonPayload go (f.getArg 2) fuel))
        return qctx.runPure do Db.mkAppC `Qed.Json.obj #[← Db.mkListTerm pairs]
      else if u.getKind == ``qedArrLit then
        let items ← mapSrvExpr (u.getArg 1).getSepArgs (lowerJsonPayload go · fuel)
        return qctx.runPure do Db.mkAppC `Qed.Json.arr #[← Db.mkListTerm items]
      else return qctx.runPure (Db.mkAppC `Qed.ToJson.toJson #[← go .val stx])

private def ctxHasIdent (ctx : LowerCtx) (s : String) : Bool := ctx.locals.contains s || ctx.stateFields.contains s || ctx.envVars.contains s
@[noinline] private def withNormalHoist (act : SrvExprM Term) : SrvExprM Term := withReader (fun (c, q) => ({ c with callHoist := .normal }, q)) act
@[noinline] private def lookupCallService? (ctx : LowerCtx) (aliasName : String) : CommandElabM (Option (ServiceInfo × Bool)) := do
  match ctx.services.find? (·.1 == aliasName) with
  | some (_, si) => return some (si, false)
  | none => return (lookupService? (← getEnv) (← getCurrNamespace) (← getOpenDecls) (Name.mkSimple aliasName)).map (·, true)
@[noinline] private def lookupCallTargetInfo? (ctx : LowerCtx) (ch : List String) : CommandElabM (Option (String × String × Bool × Bool × String)) := do
  let some hd := ch.head? | return none
  if ctxHasIdent ctx hd then return none
  match ch with
  | [_] => return (ctx.helpers.find? (·.name == hd)).map fun h => ("helper", hd, h.isMonadic, h.isAsyncIo, h.txUnsafeReason)
  | [_, mNm] => return (← lookupCallService? ctx hd).bind fun (si, _) => (si.methods.find? (·.name == mNm)).map fun m => ("service method", s!"{si.shortName}.{mNm}", m.isMonadic, m.isAsyncIo, m.txUnsafeReason)
  | _ => return none
@[noinline] private def isLocalEffectCall? (ctx : LowerCtx) (stx : Syntax) : CommandElabM Bool := do
  let u := unwrapParens1 stx; if u.getKind != ``qedCall then return false
  let some ch := extractDottedChain? (u.getArg 0) | return false
  if ch.head?.any (ctxHasIdent ctx) then return false
  if (matchLocalEffectBuiltin? ch).isSome then return true
  return (← lookupCallTargetInfo? ctx ch).any fun (_, _, isMon, isAsyncIo, _) => isMon && !isAsyncIo
@[noinline] private def checkOrRecordNonTxDb (ctx : LowerCtx) (ref : Syntax) (aliasName : String) : LowerM Unit := do
  if let some txLbl := ctx.txScopeLabel? then
    lowerErr ref (if ctx.activeDbTx?.isSome then s!"cannot query database `{aliasName}` inside {txLbl}; run cross-database queries outside the transaction"
      else s!"cannot query database `{aliasName}` directly inside {txLbl}; run queries through transaction parameter {String.intercalate ", " (ctx.txDbAliases.toList.map fun p => s!"`{p.1}`")} instead")
  else recordTxUnsafe s!"queries database `{aliasName}` outside the transaction (pass `tx: {aliasName}.Tx` to join a transaction)"
@[noinline] private def checkAwaitTarget (ctx : LowerCtx) (awaitRef rawCallStx : Syntax) : LowerM Unit := do
  let u0 := unwrapParens1 rawCallStx; let callStx := if u0.getKind == ``qedUnwrap then unwrapParens1 (u0.getArg 0) else u0
  let failOrRecord (txMsg reason : String) : LowerM Unit := if let some txLbl := ctx.txScopeLabel? then lowerErr awaitRef (txMsg.replace "{tx}" txLbl) else recordTxUnsafe reason
  if callStx.getKind == ``qedCall then
    let (calleeStx, rawArgs) := (callStx.getArg 0, (callStx.getArg 2).getSepArgs); let ch? := extractDottedChain? calleeStx; let extCh? := ch?.filter fun ch => ch.head?.any (!ctxHasIdent ctx ·)
    let targetInfo? ← match ch? with | some ch => liftM (lookupCallTargetInfo? ctx ch) | none => pure none
    if let some ch := extCh? then
      if let some nm := matchPureCryptoBuiltin? ch then lowerErr awaitRef s!"unnecessary `await` on pure function `{nm}`; call it directly without `await`"
      if let some nm := matchLocalEffectBuiltin? ch then lowerErr awaitRef s!"unnecessary `await` on local operation `{nm}`; call it directly without `await`"
    if let some (kind, disp, isMon, isAsyncIo, _) := targetInfo? then
      if !isMon || !isAsyncIo then lowerErr awaitRef s!"unnecessary `await` on {if !isMon then "pure" else "local"} {kind} `{disp}`; call it directly without `await`"
    modify fun s => { s with hasAsyncIo := true }
    if let some (aliasName, _, _) := Db.extractDbQueryChain? calleeStx rawArgs then
      if ctx.txDbAliases.any (·.1 == aliasName) || ctx.activeDbTx?.any (·.1 == aliasName) then return
      if ctx.dbs.any (·.1 == aliasName) then checkOrRecordNonTxDb ctx awaitRef aliasName; return
    if let some (kind, disp, _, _, txReason) := targetInfo? then
      if !txReason.isEmpty then failOrRecord s!"cannot call {kind} `{disp}` inside \{tx} because it {txReason}" txReason
      return
    if let some ch := extCh? then
      if (Qed.Diag.lookupNameMapExt? externalRegistry (← getEnv) (← getCurrNamespace) (← getOpenDecls) (.mkSimple ch.head!)).isSome then
        let disp := String.intercalate "." ch
        failOrRecord s!"cannot call external HTTP service `{disp}` inside \{tx}; perform external I/O outside the transaction" s!"calls external HTTP service `{disp}`"; return
      if let some (reason, errHead) := classifyTxUnsafeBuiltin? ch then failOrRecord s!"{errHead} inside \{tx}; perform external I/O outside the transaction" reason; return
  else modify fun s => { s with hasAsyncIo := true }
  let sn := stxSnippet callStx
  failOrRecord s!"cannot `await` non-transactional operation{if sn.isEmpty then "" else s!" `{sn}`"} inside \{tx}; only queries on this transaction and transactional helpers may be awaited inside a transaction" "performs non-transactional async I/O"

@[noinline] private def finishLocalEffectCall (stx : Syntax) (mode : ExprMode) (dispName txUnsafeReason : String) (callTerm : Term) : SrvExprM Term := do
  let (ctx, qctx) ← read
  unless ctx.allowAwait do
    let whereDesc := match ctx.stateRule with | .pureStep .. => "inside an `atomic:` block; call it before `atomic:`" | .forbidInRequires => "inside `requires`" | .forbidInEnsures => "inside `ensures`" | .invariantProp .. => "inside `invariant`" | _ => "inside a pure lambda, query predicate, `atomic:`, `requires`, `ensures`, or `invariant`"
    exprErr stx s!"`{dispName}` is a server effect and cannot be used {whereDesc}"
  if !txUnsafeReason.isEmpty then
    if let some txLbl := ctx.txScopeLabel? then exprErr stx s!"cannot call `{dispName}` inside {txLbl} because it {txUnsafeReason}"
    liftM <| recordTxUnsafe txUnsafeReason
  match ctx.callHoist with
  | .rawMonadic => return callTerm
  | h => let tmp ← liftM <| freshIdent "_srvLoc"; modify fun s => { s with hoisted := s.hoisted.push (if h == .unwrap then .awaitUnwrap stx tmp callTerm else .awaitPlain stx tmp callTerm false) }; return qctx.runPure (finishTermMode mode ⟨tmp⟩)

@[noinline] private def lowerCheckedCall (stx : Syntax) (mode : ExprMode) (rawArgs : Array Syntax) (go : ExprMode → Syntax → SrvExprM Term)
    (kindLabel arityLabel dispName : String) (isMonadic forbidInEnsures : Bool) (minP maxP : Nat)
    (dbWrite hasCookieOp mutatesState isAsyncIo : Bool) (txUnsafeReason : String)
    (extRoot? : Option Name) (fnTerm : Term) (preArgs : Array Term) : SrvExprM Term := do
  let (ctx, qctx) ← read
  if isMonadic && isAsyncIo && ctx.callHoist != .rawMonadic then exprErr stx s!"async {arityLabel} `{dispName}` requires `await`"
  if ctx.forbidCtxEnv && forbidInEnsures then exprErr stx s!"{kindLabel} `{dispName}` cannot be called inside `ensures` or client-checked `requires`"
  if rawArgs.any (·.getKind == ``qedCallArgNamed) then exprErr stx s!"named arguments are not supported when calling {kindLabel} `{dispName}`"
  if rawArgs.size < minP || rawArgs.size > maxP then exprErr stx s!"{arityLabel} `{dispName}` expects {if minP == maxP then s!"{maxP}" else s!"{minP}..{maxP}"} argument(s), got {rawArgs.size}"
  let argTerms ← mapSrvExpr rawArgs fun ra => withNormalHoist (go .val (ra.getArg 0))
  if dbWrite || hasCookieOp || mutatesState || isAsyncIo || extRoot?.isSome then
    modify fun s => { s with
      dbWrite := s.dbWrite || dbWrite, hasCookieOp := s.hasCookieOp || hasCookieOp, hasAsyncIo := s.hasAsyncIo || isAsyncIo,
      mutated := if mutatesState then pushUnique s.mutated "__helper__" else s.mutated, extRoots := extRoot?.elim s.extRoots (pushUnique s.extRoots) }
  liftM <| recordTxUnsafe txUnsafeReason
  let callT := qctx.runPure (mkAppTermsPure fnTerm (preArgs ++ argTerms))
  if isMonadic && !isAsyncIo then finishLocalEffectCall stx mode dispName txUnsafeReason callT else return callT

@[noinline] private def lowerFailCall (stx : Syntax) (rawArgs : Array Syntax) (go : ExprMode → Syntax → SrvExprM Term) : SrvExprM Term := do
  let (ctx, qctx) ← read
  if rawArgs.any (·.getKind == ``qedCallArgNamed) then exprErr stx "`fail(...)` takes positional arguments `fail(.tag)`, `fail(.tag, msg)`, `fail(msg)`, or `fail(code, msg)`"
  if (rawArgs.size == 1 || rawArgs.size == 2) && (unwrapParens1 rawArgs[0]![0]).getKind == ``qedDotIdent then
    let uDot := unwrapParens1 rawArgs[0]![0]; let tagId : Ident := ⟨uDot.getArg 1⟩
    let some errTy := ctx.domainErrTy? | exprErr stx "internal error: missing inferred domain error type for `fail(.tag)`"
    let msgTerm ← if rawArgs.size == 2 then go .val rawArgs[1]![0] else pure (Syntax.mkStrLit tagId.getId.toString)
    let dotNode : Term := ⟨Syntax.node (.fromRef uDot) ``Lean.Parser.Term.dotIdent #[Syntax.atom (.fromRef uDot) ".", tagId.raw]⟩
    return qctx.runPure `(Qed.Server.mkFailDom (ε := $errTy) ($dotNode : $errTy) $msgTerm)
  if ctx.domainErrTy?.isSome then exprErr stx "cannot mix typed `fail(.tag)` and untyped `fail(...)` inside the same function; use `fail(.tag, msg)`"
  if rawArgs.size == 1 then return qctx.runPure (Db.mkAppC `Qed.Server.mkFail1 #[← go .val rawArgs[0]![0]])
  if rawArgs.size == 2 then return qctx.runPure (Db.mkAppC `Qed.Server.mkFail2 #[← go .val rawArgs[0]![0], ← go .val rawArgs[1]![0]])
  exprErr stx "`fail(...)` expects `(.tag)`, `(.tag, msg)`, `(message)`, or `(code, message)`"

private def httpRespSpecs : Array (String × Name × Nat) := #[
  ("text", `Qed.Server.HttpResponse.text, 200), ("json", `Qed.Server.HttpResponse.jsonOf, 200),
  ("html", `Qed.Server.HttpResponse.html, 200), ("redirect", `Qed.Server.HttpResponse.redirect, 302), ("bytes", `Qed.Server.HttpResponse.bytes, 200)]

@[noinline] private def lowerSrvCallHook (stx calleeStx : Syntax) (rawArgs : Array Syntax) (mode : ExprMode) (go : ExprMode → Syntax → SrvExprM Term) : SrvExprM (Option Term) := do
  let (ctx, qctx) ← read
  if let some (aliasName, tblPath, steps) := Db.extractDbQueryChain? calleeStx rawArgs then
    let dbHit? : Option (DatabaseInfo × Option Term) := match ctx.txDbAliases.find? (·.1 == aliasName) with
      | some (_, dbi, txT) => some (dbi, some txT)
      | none => (ctx.dbs.find? (·.1 == aliasName)).map fun (_, dbi) => (dbi, ctx.activeDbTx?.bind fun (a, tid) => if a == aliasName then some ⟨tid.raw⟩ else none)
    if let some (dbInfo, txIdTerm?) := dbHit? then
      if txIdTerm?.isNone then liftM <| checkOrRecordNonTxDb ctx stx aliasName
      let stRef ← liftM (show LowerM (IO.Ref LowerState) from fun ref => pure ref)
      let (dbTerm, isWrite) ← liftM <| Db.lowerDbCallChain
        (fun locs e => ((go .val e).run ({ ctx with locals := ctx.locals ++ locs, allowAwait := locs.isEmpty && ctx.allowAwait, callHoist := .normal }, qctx)) stRef)
        ctx.fnName dbInfo stx aliasName tblPath steps txIdTerm? (fun t => `(srvAutoField($t))) ctx.ctxTerm?
      modify fun s => { s with dbWrite := s.dbWrite || isWrite }; return some dbTerm
  if let some chain := extractDottedChain? calleeStx then if let some aliasName := chain.head? then
    if !ctxHasIdent ctx aliasName then
      if let some dispName := matchLocalEffectBuiltin? chain then
        if rawArgs.any (·.getKind == ``qedCallArgNamed) then exprErr stx s!"named arguments are not supported when calling `{dispName}`"
        return some (← finishLocalEffectCall stx mode dispName "" (qctx.runPure (mkAppTermsPure (← withNormalHoist (go .val calleeStx)) (← mapSrvExpr rawArgs fun ra => withNormalHoist (go .val (ra.getArg 0))))))
      if chain.length == 2 then
        let methName := chain[1]!
        if aliasName == "Db" && methName == "postgres" then
          if let some txLbl := ctx.txScopeLabel? then exprErr stx s!"cannot open external PostgreSQL handle `Db.postgres` inside {txLbl}; query external databases outside the transaction"
          liftM <| recordTxUnsafe "queries an external PostgreSQL database"
          let (posArgs, namedArgs) ← splitCallArgs "Db.postgres" rawArgs (some ["ssrfGuard", "name"])
          if posArgs.size < 1 || posArgs.size > 2 then exprErr stx "`Db.postgres(url[, ssrfGuard = true][, name = \"dynamic_pg\"])` expects a PostgreSQL URL"
          let optV (k : String) (fb? : Option Syntax) (defT : Term) := match (findNamedArg? namedArgs k).orElse fun _ => fb? with | some s => withNormalHoist (go .val s) | none => pure defT
          return some (qctx.runPure (Db.mkAppC `Qed.Server.Db.PgHandle.connect #[← withNormalHoist (go .val posArgs[0]!), ← optV "ssrfGuard" posArgs[1]? (mkCIdent `Bool.true), ← optV "name" none (Syntax.mkStrLit "dynamic_pg")]))
        if let some (svcInfo, isDirect) ← liftM (m := CommandElabM) (lookupCallService? ctx aliasName) then
          let some m := svcInfo.methods.find? (·.name == methName) | exprErr stx s!"service `{svcInfo.shortName}` has no method `{methName}`{Qed.Diag.didYouMean methName (svcInfo.methods.toList.map (·.name))}"
          return some (← lowerCheckedCall stx mode rawArgs go (if m.isMonadic then "monadic service method" else "service method") "service method" s!"{svcInfo.shortName}.{methName}"
            m.isMonadic m.isMonadic m.minParamCount m.paramCount m.dbWrite m.hasCookieOp false m.isAsyncIo m.txUnsafeReason
            (if isDirect then some (.mkSimple aliasName) else none) (mkIdentFrom stx m.defConst : Term) (if m.takesCtx then #[ctx.ctxTerm?.getD ⟨(mkIdent `ctx).raw⟩] else #[]))
  if calleeStx.getKind == ``qedIdent then
    let cname := (calleeStx.getArg 0).getId.eraseMacroScopes
    if cname == `old then match ctx.stateRule with
      | .invariantProp curV oldV _ =>
          if rawArgs.size != 1 || rawArgs[0]!.getKind != ``qedCallArgPos then exprErr stx "`old(...)` expects exactly one positional expression argument"
          return some (← withReader (fun (c, q) => ({ c with stateRule := .invariantProp curV oldV true }, q)) (go mode rawArgs[0]![0]))
      | _ => exprErr stx "`old(...)` may only be used inside `invariant` declarations"
    if cname == `fail then return some (← lowerFailCall stx rawArgs go)
    let cstr := cname.toString
    if !ctxHasIdent ctx cstr then
      if let some h := ctx.helpers.find? (·.name == cstr) then
        return some (← lowerCheckedCall stx mode rawArgs go "server helper" "helper" cstr h.isMonadic true h.minParamCount h.paramCount
          h.dbWrite h.hasCookieOp h.mutatesState h.isAsyncIo h.txUnsafeReason none (h.defId : Term)
          (h.usedEnvs.map (⟨·.raw⟩) ++ (if h.takesCtx then #[ctx.ctxTerm?.getD ⟨(mkIdent `ctx).raw⟩] else #[])))
      if ctx.isHttpRoute then if let some (_, ctorNm, defSt) := httpRespSpecs.find? (·.1 == cstr) then
        let (posArgs, namedArgs) ← splitCallArgs cstr rawArgs (some ["status"])
        let stT ← match findNamedArg? namedArgs "status" with | some s => go .val s | none => pure (Syntax.mkNumLit (toString defSt))
        if cstr == "bytes" then
          if posArgs.size != 2 then exprErr stx "`bytes(contentType, body[, status = 200])` expects a content type and body"
          return some (qctx.runPure (Db.mkAppC ctorNm #[← go .val posArgs[0]!, ← go .val posArgs[1]!, stT]))
        if posArgs.size != 1 then exprErr stx s!"`{cstr}(...)` expects one positional argument (and optional `status = ...`)"
        return some (qctx.runPure (Db.mkAppC ctorNm #[← (if cstr == "json" then lowerJsonPayload go posArgs[0]! else go .val posArgs[0]!), stT]))
  return none

@[noinline] private def hoistAwait (recGo : ExprMode → Syntax → SrvExprM Term) (stx awaitRef callStx : Syntax) (isUnwrap : Bool) (mode : ExprMode) : SrvExprM Term := do
  let (ctx, qctx) ← read
  unless ctx.allowAwait do exprErr awaitRef "`await` cannot be used inside an `atomic` block, lambda, `requires`, or `invariant`; perform external I/O outside `atomic`"
  liftM <| checkAwaitTarget ctx awaitRef callStx
  let callTerm ← withReader (fun (c, q) => ({ c with callHoist := .rawMonadic }, q)) (recGo .val callStx)
  let tmp ← liftM <| freshIdent "_srvAw"
  modify fun s => { s with hoisted := s.hoisted.push (if isUnwrap then .awaitUnwrap stx tmp callTerm else .awaitPlain stx tmp callTerm true) }
  return qctx.runPure (finishTermMode mode ⟨tmp⟩)

@[noinline] private def mkSrvLowerHooks (recGo : ExprMode → Syntax → SrvExprM Term) : LowerHooks SrvExprM :=
  { LowerHooks.mkDefault (fun ref msg => exprErr ref msg) with
    lowerIdent := fun stx id mode => do
      let (ctx, qctx) ← read; let (cid, q) := peelTrailingQ (← liftM (m := CommandElabM) getKnownQLeafNames) (ctxHasIdent ctx) id
      return qctx.runPure (finishTermMode mode (← liftM <| hoistPureUnwraps stx ctx q (← resolveDottedIdent qctx stx ctx cid)))
    lowerProj := fun stx objT fld mode => do
      let (ctx, qctx) ← read
      if fld.isIdent then
        let (cf, q) := peelTrailingQ (← liftM (m := CommandElabM) getKnownQLeafNames) (fun _ => false) ⟨fld⟩
        return qctx.runPure (finishTermMode mode (← liftM <| hoistPureUnwraps stx ctx q (qctx.runPure `(($objT).$cf:ident))))
      else return qctx.runPure (finishTermMode mode (qctx.runPure (mkProjTermPure objT fld)))
    lowerIndex := fun _ arrT idxT mode => do return (← read).2.runPure (finishTermMode mode (← `(srvGetElem($arrT, $idxT))))
    lowerCall := lowerSrvCallHook
    lowerUnwrap := fun stx innerRaw mode => do
      let (ctx, qctx) ← read; liftM <| checkAllowUnwrap stx ctx; let inner := unwrapParens1 innerRaw
      if inner.getKind == ``qedAwait then hoistAwait recGo stx inner (inner.getArg 1) true mode
      else if ← liftM (m := CommandElabM) (isLocalEffectCall? ctx inner) then
        withReader (fun (c, q) => ({ c with callHoist := .unwrap }, q)) (recGo mode inner)
      else return qctx.runPure (finishTermMode mode (← liftM <| hoistPureUnwraps stx ctx 1 (← withNormalHoist (recGo .val innerRaw))))
    lowerAwait := fun stx argRaw mode => do
      let inner := unwrapParens1 argRaw
      if inner.getKind == ``qedUnwrap then
        let ctx := (← read).1
        liftM <| checkAllowUnwrap stx ctx s!"operator `?` cannot be used in `{ctx.fnName}` because its return type is neither fallible (`T!`) nor optional (`T?`); handle the `await` error with `let x = await ... catch err:`"
        hoistAwait recGo stx stx (inner.getArg 0) true mode
      else hoistAwait recGo stx stx argRaw false mode
    lowerArrElem := fun t => do return (← read).2.runPure `(srvAutoField($t))
    wrapNamedField := fun t => do return (← read).2.runPure `(srvAutoField($t))
    lowerType := fun t => liftM (liftLowerMacro (return (← lowerQedType t false).1))
    lowerPat := fun p => liftM (liftLowerMacro (lowerQedPat p))
    withLocals := fun names k => withReader (fun (c, q) => ({ c with locals := c.locals ++ names, allowAwait := false, allowUnwrap := false, callHoist := .normal }, q)) k
    useDirectArray := false
    freshIdent := fun pfx => liftM <| freshIdent pfx }

@[noinline] private def lowerExprM (mode : ExprMode) (stx : Syntax) (fuel : Nat := 1024) : SrvExprM Term :=
  match fuel with | 0 => exprErr stx "expression nesting depth limit exceeded" | fuel + 1 => lowerQedExpr (mkSrvLowerHooks (lowerExprM · · fuel)) mode stx
@[noinline] def lowerExpr (ctx : LowerCtx) (mode : ExprMode) (stx : Syntax) : LowerM Term := do (lowerExprM mode stx).run (ctx, ← liftM Lang.getPureQuotCtxCmd)
@[noinline, nospecialize] private def withCollectedHoists {α : Type} (act : LowerM α) : LowerM (α × Array HoistedStep) := do
  let saved := (← get).hoisted; modify fun s => { s with hoisted := #[] }; let res ← act; let steps := (← get).hoisted; modify fun s => { s with hoisted := saved }; return (res, steps)
@[noinline] private def lowerValHoist (qctx : PureQuotCtx) (ctx : LowerCtx) (stx : Syntax) (mode : ExprMode := .val) : LowerM (Term × Array HoistedStep) :=
  withCollectedHoists ((lowerExprM mode stx).run (ctx, qctx))

/-! ## LValue Mutation Path Parsing & Pure Quotation Builders -/

@[noinline] private def parseLValPath (qctx : PureQuotCtx) (ctx : LowerCtx) (stx : Syntax) (fuel : Nat := 64) : LowerM (Ident × Array LValStep) :=
  match fuel with
  | 0 => lowerErr stx "mutation target nesting depth limit exceeded"
  | fuel + 1 => do
      match stx.getKind with
      | ``qedIdent => match (stx.getArg 0).getId.components with
          | [] => lowerErr stx "invalid assignment target"
          | root :: rest =>
              let rStr := root.toString
              unless ctx.stateFields.contains rStr do
                if ctx.locals.contains rStr || ctx.envVars.contains rStr || rStr == "ctx" then
                  lowerErr stx s!"cannot mutate `{rStr}`: parameters, `env`/`secret` bindings, `ctx`, and immutable `let` bindings cannot be mutated; declare a local with `let mut {rStr} = ...` or mutate a `state` field"
                let avail := if ctx.stateFields.isEmpty then "this server declares no `state` fields" else s!"`state` fields: {String.intercalate ", " (ctx.stateFields.toList.map fun f => s!"`{f}`")}"
                lowerErr stx s!"cannot mutate unknown state field `{rStr}` ({avail})"
              let _ ← checkStateRead stx ctx rStr; modify fun s => { s with mutated := pushUnique s.mutated rStr }
              return (mkIdentFrom stx root, rest.toArray.map (LValStep.field <| mkIdentFrom stx ·))
      | ``qedProj =>
          unless (stx.getArg 2).isIdent do lowerErr stx "cannot mutate a tuple projection"
          let (r, ps) ← parseLValPath qctx ctx (stx.getArg 0) fuel
          return (r, ps.push (.field ⟨stx.getArg 2⟩))
      | ``qedIndex =>
          if (stx.getArg 4).getNumArgs != 0 then lowerErr stx "invalid mutation target; expected `stateField`, `stateField.sub`, or `stateField[i].sub`"
          let (r, ps) ← parseLValPath qctx ctx (stx.getArg 0) fuel
          return (r, ps.push (.index (← (lowerExprM .val (stx.getArg 2)).run (ctx, qctx))))
      | _ => lowerErr stx "invalid mutation target; expected `stateField`, `stateField.sub`, or `stateField[i].sub`"

@[noinline] private def withUpdatedPathCPS (qctx : PureQuotCtx) (steps : Array LValStep) (idx : Nat) (curVal : Term)
    (mkLeafNew : Term → LowerM Term) (k : Term → LowerM Term) : LowerM Term := do
  if h : idx < steps.size then
    match steps[idx] with
    | .field fid =>
        withUpdatedPathCPS qctx steps (idx + 1) (qctx.runPure `(($curVal).$fid:ident)) mkLeafNew fun ch =>
          k (qctx.runPure `(qedRecUpd($curVal with [$fid:ident][srvAutoField($ch)])))
    | .index idxT =>
        let elemId ← freshIdent "_elem"; let hElemId ← freshIdent "_srvEqElem"
        let body ← withUpdatedPathCPS qctx steps (idx + 1) ⟨elemId⟩ mkLeafNew fun el => k (qctx.runPure `(srvSetElem($curVal, $idxT, $el)))
        return qctx.runPure `(Qed.Server.srvLetEq (srvGetElem($curVal, $idxT)) (fun $elemId:ident $hElemId:ident => $body))
  else k (← mkLeafNew curVal)
termination_by steps.size - idx

private def pureOvs (ctx : LowerCtx) : Array (String × Ident) := match ctx.stateRule with | .pureStep _ ovs => ovs | _ => #[]
@[noinline] private def materializeState (sCur : Ident) (ovs : Array (String × Ident)) : PureQuotM Term := do
  if ovs.isEmpty then pure sCur
  else let fIds := ovs.map fun p => mkIdent (Name.mkSimple p.1); let fVars : Array Term := ovs.map (⟨·.2.raw⟩); `({ $sCur with $[$fIds:ident := $fVars:term],* })
@[noinline] private def mkPureLeaf (ctx : LowerCtx) (stTerm optTerm : Term) (resetEmit : Bool := false) : PureQuotM Term :=
  match ctx.emitAcc? with
  | some esId => do let esT ← (if resetEmit then `(([] : List Qed.Server.WsEmit)) else pure (esId : Term)); Db.mkPairTerm stTerm (← Db.mkPairTerm esT optTerm)
  | none => Db.mkPairTerm stTerm optTerm
@[noinline] private def wrapLoopStep (isPure : Bool) (lm : Array Ident) (ctor : Name) (val? : Option Term := none) : PureQuotM Term := do
  let pack ← mkMutPack lm.toList; let step ← Db.mkAppC ctor (val?.elim #[pack] fun v => #[pack, v])
  if isPure then pure step else Db.mkAppC ``Pure.pure #[step]
@[noinline] private def wrapLoopRet (mode : BlockMode) (ctx : LowerCtx) (val : Term) (pureLeaf : Term → PureQuotM Term) : PureQuotM Term :=
  match ctx.loopMuts? with
  | some lm => wrapLoopStep (mode matches .pure ..) lm ``Qed.QedLoopStep.ret (some val)
  | none => match mode with | .pure .. => pureLeaf val | .async _ => do Db.mkAppC ``Pure.pure #[← Db.mkOptTerm (some val)] | .infallibleAsync => Db.mkAppC ``Pure.pure #[val]
@[noinline] private def mkOkLeaf (mode : BlockMode) (ctx : LowerCtx) (valTerm : Term) (isUnitEmpty : Bool := false) : PureQuotM Term := do
  let ok ← match mode with
    | .infallibleAsync => if isUnitEmpty then pure valTerm else `(srvAutoField($valTerm))
    | _ => do
        let inner ← match ctx.innerOptTy? with
          | some innerTy => if valTerm.raw.isIdent && let n := valTerm.raw.getId.eraseMacroScopes; n == `none || n == `Option.none then `((none : Option $innerTy)) else `(Qed.Server.SrvLiftOpt.liftOpt (Inner := $innerTy) $valTerm)
          | none => `(srvAutoField($valTerm))
        let payload ← if ctx.wrapReturnSumInl then Db.mkAppC ``Sum.inl #[inner] else pure inner
        Db.mkAppC ``Except.ok #[payload]
  wrapLoopRet mode ctx ok fun v => do match mode with | .pure _ _ sCur => mkPureLeaf ctx (← materializeState sCur (pureOvs ctx)) (← Db.mkOptTerm (some v)) | _ => pure v
@[noinline] private def mkErrLeaf (mode : BlockMode) (ctx : LowerCtx) (errTerm : Term) : PureQuotM Term := do
  let errVal ← Db.mkAppC ``Except.error #[errTerm]
  wrapLoopRet mode ctx errVal fun _ => match mode with | .pure _ s₀ _ => do mkPureLeaf ctx s₀ (← Db.mkOptTerm (some errVal)) true | _ => unreachable!
@[noinline] private def mkEmptyLeaf (qctx : PureQuotCtx) (mode : BlockMode) (ctx : LowerCtx) : LowerM Term := do
  if let some lm := ctx.loopMuts? then return qctx.runPure (wrapLoopStep (mode matches .pure ..) lm ``Qed.QedLoopStep.next)
  match mode with
  | .pure _ _ sCur => return qctx.runPure do mkPureLeaf ctx (← materializeState sCur (pureOvs ctx)) (mkCIdent `Option.none)
  | .async _ => return qctx.runPure (Db.mkAppC ``Pure.pure #[mkCIdent `Option.none])
  | .infallibleAsync => lowerErr Syntax.missing s!"missing `return` on fallthrough path of `{ctx.fnName}`"

@[noinline] private def lowerEmitCall (qctx : PureQuotCtx) (ctx : LowerCtx) (stmt : Syntax) (chId : Ident) (rawArgs : Array Syntax) : LowerM (Term × Array HoistedStep) := do
  let chStr := chId.getId.eraseMacroScopes.toString
  let some chSig := ctx.channels.find? (·.name == chStr)
    | lowerErr chId s!"unknown WebSocket `channel` `{chStr}` in `.emit(...)` (declared channels: [{String.intercalate ", " (ctx.channels.toList.map (·.name))}])"
  if rawArgs.size != chSig.paramCount + 1 then
    lowerErr stmt s!"`{chStr}.emit(...)` expects {chSig.paramCount + 1} argument(s) ({chSig.paramCount} channel param(s) + 1 event), got {rawArgs.size}"
  let (argTerms, allSteps) ← withCollectedHoists <| mapLower rawArgs fun ra => do
    unless ra.getKind == ``qedCallArgPos do lowerErr ra s!"named arguments are not supported in `{chStr}.emit(...)`"
    (lowerExprM .val (ra.getArg 0)).run (ctx, qctx)
  return (qctx.runPure do
    let args := argTerms.extract 0 chSig.paramCount |>.push (← `(srvAutoField($(argTerms[chSig.paramCount]!))))
    let args ← if chSig.hasEnsures then pure (args.push (← `(srvAutoEmit(True)))) else pure args
    mkAppTermsPure (chSig.mkEmitId : Term) args, allSteps)

@[noinline] def mkAtomicRunTerm (s0Id : Ident) (stateTyTerm committed : Term) (readOnly hasEmit : Bool)
    (onResult? : Option (Ident × (Term → CommandElabM Term)) := none) : CommandElabM Term := do
  let qctx ← Lang.getPureQuotCtxCmd
  let onBody? ← match hasEmit, onResult? with
    | true, some (pairId, onRes) => some <$> onRes (qctx.runPure `(($pairId).1))
    | false, some (resId, onRes) => some <$> onRes ⟨resId.raw⟩
    | _, none => pure none
  return qctx.runPure do
    let runCall ← if readOnly then `(Qed.Server.MonadAtomic.runAtomicRead (fun ($s0Id:ident : $stateTyTerm) => ($committed).2))
      else `(Qed.Server.MonadAtomic.runAtomic (fun ($s0Id:ident : $stateTyTerm) => $committed))
    match hasEmit, onResult?, onBody? with
    | true, some (pairId, _), some r => `($runCall >>= fun $pairId:ident => Qed.Server.flushWsEmits ($pairId).2 >>= fun _ => $r)
    | true, _, _ => `($runCall >>= fun _emitPair => Qed.Server.flushWsEmits (_emitPair).2 >>= fun _ => Pure.pure (_emitPair).1)
    | false, some (resId, _), some r => `($runCall >>= fun $resId:ident => $r)
    | false, _, _ => pure runCall

end ExprLowering

section BlockLowering
open Lean Elab Command

private def isFailCallExpr (e : Syntax) : Bool :=
  let u := unwrapParens1 e
  u.getKind == ``qedCall && (u.getArg 0).getKind == ``qedIdent && ((u.getArg 0).getArg 0).getId == `fail

private def srvErrTyTerm (ctx : LowerCtx) : PureQuotM Term :=
  match ctx.domainErrTy? with | some et => Db.mkAppC `Qed.Server.SrvFailure #[et] | none => pure (mkCIdent `Qed.Server.ApiError)

@[noinline] private def wrapUnwrapStep (mode : BlockMode) (ctx : LowerCtx) (tmp : Ident) (valTerm acc : Term) : PureQuotM Term := do
  let (eId, earlyId) := (mkIdent `_e, mkIdent `_early)
  if !ctx.hasFallible then if let some innerTy := ctx.innerOptTy? then
    let scrut ← `(Qed.Server.SrvUnwrapOpt.unwrapOpt (Inner := $innerTy) $valTerm)
    if let some lm := ctx.loopMuts? then
      return ← `(match $scrut:term with | Except.error $earlyId:ident => $(← wrapLoopStep (mode matches .pure ..) lm ``Qed.QedLoopStep.ret (some earlyId)) | Except.ok $tmp:ident => $acc)
    match mode with
    | .pure _ s₀ sCur =>
        let noneVal ← if ctx.wrapReturnSumInl then Db.mkAppC ``Sum.inl #[mkCIdent `Option.none] else pure (mkCIdent `Option.none)
        let noneLeaf ← mkPureLeaf ctx (← materializeState sCur (pureOvs ctx)) (← Db.mkOptTerm (some (← Db.mkAppC ``Except.ok #[noneVal])))
        let errLeaf ← mkPureLeaf ctx s₀ (← Db.mkOptTerm (some (← Db.mkAppC ``Except.error #[eId]))) true
        return ← `(match $scrut:term with | Except.error (Except.ok none) => $noneLeaf | Except.error (Except.error $eId:ident) => $errLeaf | Except.ok $tmp:ident => $acc)
    | .async _ => return ← `(match $scrut:term with | Except.error _early => Pure.pure (some _early) | Except.ok $tmp:ident => $acc)
    | .infallibleAsync => unreachable!
  `(match Qed.Server.SrvUnwrap.unwrap (E := $(← srvErrTyTerm ctx)) $valTerm with | Except.error $eId:ident => $(← mkErrLeaf mode ctx eId) | Except.ok $tmp:ident => $acc)

@[noinline] private def wrapHoists (qctx : PureQuotCtx) (mode : BlockMode) (ctx : LowerCtx) (steps : Array HoistedStep) (body : Term) : LowerM Term :=
  foldrLower steps body fun step acc => do
    match step, mode with
    | .awaitUnwrap ref _ _, .pure .. | .awaitPlain ref _ _ _, .pure .. => lowerErr ref "`await` cannot appear inside a pure/atomic block"
    | .awaitUnwrap ref _ _, .infallibleAsync => lowerErr ref "operator `?` cannot be used in an infallible function; declare its return type `-> T!` or use `catch`"
    | .pureUnwrap _ _, .infallibleAsync => lowerErr Syntax.missing "operator `?` cannot be used in an infallible function"
    | .awaitUnwrap _ tmp callTerm, .async _ =>
        let rawTmp ← freshIdent "_srvRaw"
        return qctx.runPure do `($callTerm >>= fun $rawTmp:ident => $(← wrapUnwrapStep mode ctx tmp ⟨rawTmp⟩ acc))
    | .awaitPlain _ tmp callTerm isExp, .async _ | .awaitPlain _ tmp callTerm isExp, .infallibleAsync =>
        return qctx.runPure (if isExp then `((srvAwaitPlain($callTerm)) >>= fun $tmp:ident => $acc) else `((srvLocalPlain($callTerm)) >>= fun $tmp:ident => $acc))
    | .pureUnwrap tmp valTerm, _ => return qctx.runPure (wrapUnwrapStep mode ctx tmp valTerm acc)

@[noinline] private def lowerOptTypeNode (optNode : Syntax) : LowerM (Option Term) :=
  if optNode.getNumArgs == 2 then some <$> liftLowerMacro (return (← lowerQedType (optNode.getArg 1) false).1) else pure none

@[noinline] private def bindLet (qctx : PureQuotCtx) (mode : BlockMode) (xStx : Syntax) (ty? : Option Term) (val cont : Term) : LowerM Term := do
  match mode with
  | .pure .. =>
      let hEq ← freshIdent "_srvEq"
      let (bindId, body) ← if xStx.isIdent then pure (⟨xStx⟩, cont)
        else if xStx.getKind == ``qedLetPatTuple then
          let tupId ← freshIdent "_srvTup"; let pat ← liftLowerMacro (lowerLetBinderPat xStx)
          pure (tupId, qctx.runPure `(let $pat:term := $tupId:ident; $cont))
        else pure (← freshIdent "_srvDiscard", cont)
      return qctx.runPure do
        let tv ← match ty? with | some ty => `(($val : $ty)) | none => pure val
        `(Qed.Server.srvLetEq $tv (fun $bindId:ident $hEq:ident => $body))
  | .async _ | .infallibleAsync => return qctx.runPure (mkLetBindTerm xStx ty? val cont)

private def pushPatLocals (ctx : LowerCtx) (patIds : Array Name) : LowerCtx :=
  if patIds.isEmpty then ctx else
  { ctx with locals := ctx.locals ++ patIds.map (·.toString), mutLocals := ctx.mutLocals.filter fun m => !patIds.contains m.getId.eraseMacroScopes }

private def isBareUnwrapExpr (allowAwait : Bool) (knownQ : Std.HashSet String) (ctx : LowerCtx) (eStx : Syntax) : Bool :=
  let u := unwrapParens1 eStx
  u.getKind == ``qedUnwrap || (allowAwait && u.getKind == ``qedAwait && (unwrapParens1 (u.getArg 1)).getKind == ``qedUnwrap) ||
  (eStx.getKind == ``qedIdent && let s := (eStx.getArg 0).getId.toString; s.endsWith "?" && !knownQ.contains (leafOfDottedStr s) && !ctxHasIdent ctx s) ||
  (eStx.getKind == ``qedProj && (eStx.getArg 2).isIdent && let f := (eStx.getArg 2).getId.toString; f.endsWith "?" && !knownQ.contains f)

/-! ## Unified Pure & Async Statement Block Lowering (`lowerBlock`) -/

@[noinline] private def lowerCatchFallback? (qctx : PureQuotCtx) (ctx : LowerCtx) (stmts : Array Syntax) (fuel : Nat := 256) : LowerM (Option Term) :=
  match fuel with
  | 0 => return none
  | fuel + 1 => do
      let knownQ ← liftM getKnownQLeafNames; let bound := (ctx.locals ++ ctx.stateFields ++ ctx.envVars).foldl (·.insert ·) {}
      let lowerPureNoHoist (eStx : Syntax) : LowerM (Option Term) := do
        if exprHasAwait eStx || exprHasLocalEffectBuiltin eStx || exprHasUnwrapWith knownQ bound eStx then return none
        if ← liftM (isLocalEffectCall? ctx eStx) then return none
        let (t, steps) ← withCollectedHoists ((lowerExprM .val eStx).run ({ ctx with allowAwait := false }, qctx))
        return if steps.isEmpty then some t else none
      if stmts.isEmpty then return none
      else if stmts.size == 1 && stmts[0]!.getKind == ``qedStmtExpr then
        let eStx := stmts[0]![0]
        if (matchPushCall? eStx).isSome || (matchRemoveCall? eStx).isSome || (matchSrvEmitStmt? stmts[0]!).isSome then return none
        (·.map fun eTerm => qctx.runPure `(srvAutoField($eTerm))) <$> lowerPureNoHoist eStx
      else if stmts[0]!.getKind == ``qedStmtLet && stmts[0]![5].getNumArgs == 0 then
        let st := stmts[0]!
        let some rhsTerm ← lowerPureNoHoist (st.getArg 4) | return none
        let ty? ← lowerOptTypeNode (st.getArg 2)
        let some tailTerm ← lowerCatchFallback? qctx (pushPatLocals ctx (collectLetBinderIds (st.getArg 1))) (stmts.extract 1 stmts.size) fuel | return none
        return some (qctx.runPure do mkLetBindTerm (st.getArg 1) ty? (← `(srvRejectUnhandledErr($rhsTerm))) tailTerm)
      else return none

@[noinline] private def lowerMatchScrutineesAndAlts (qctx : PureQuotCtx) (ctx : LowerCtx) (stmt : Syntax) (rest : Array Syntax)
    (lowerArm : LowerCtx → Array Syntax → LowerM Term) : LowerM (Term × Array HoistedStep) := do
  let (scrutTerms, allSteps) ← withCollectedHoists <| mapLower (stmt.getArg 1).getSepArgs fun s => (lowerExprM .val s).run (ctx, qctx)
  let termCheck := blockAlwaysTerminates ctx.loopMuts?.isSome
  let alts ← mapLower (stmt.getArg 3).getArgs fun c => do
    let altTerms ← liftLowerMacro (lowerCasePatAlts (c.getArg 1))
    let pIds := collectCasePatIds (extractCasePatAlts (c.getArg 1)); let cStmts := suiteStmts (c.getArg 3)
    return qctx.runPure (mkMatchAltFromAlts altTerms (← lowerArm (pushPatLocals ctx pIds) (if termCheck cStmts then cStmts else cStmts ++ rest)))
  return (qctx.runPure `(match $[$scrutTerms:term],* with $[$alts:matchAlt]*), allSteps)

@[noinline] private def rejectSrvAssignPredict (stmt : Syntax) : LowerM Unit := do
  if stmt.getKind == ``qedStmtAssign && stmt.getNumArgs > 3 && (stmt.getArg 3).getNumArgs > 0 then
    lowerErr ((stmt.getArg 3).getArg 0) "`predict` is only supported on client `component` `await` calls, not in `server` functions"

@[noinline] private def lowerBranch (qctx : PureQuotCtx) (mode : BlockMode) (ctx : LowerCtx) (rest thenStmts : Array Syntax) (thenCtx : LowerCtx)
    (elseStmts? : Option (Array Syntax)) (allowPureLetJoin : Bool) (mkBranch : Term → Term → PureQuotM Term)
    (recSame : LowerCtx → Array Syntax → LowerM Term) (recWithState : LowerCtx → Ident → Array Syntax → LowerM Term) : LowerM Term := do
  let termCheck := blockAlwaysTerminates ctx.loopMuts?.isSome
  let (thenRet, elseRet) := (termCheck thenStmts, elseStmts?.any termCheck)
  let lowerElseOpt := elseStmts?.elim (mkEmptyLeaf qctx mode ctx) (recSame ctx)
  if rest.isEmpty || (mode matches .infallibleAsync) || ctx.loopMuts?.isSome || !ctx.mutLocals.isEmpty || thenRet != elseRet then
    let tT ← recSame thenCtx (if !rest.isEmpty && !thenRet then thenStmts ++ rest else thenStmts)
    let eT ← if !rest.isEmpty && !elseRet then recSame ctx ((elseStmts?.getD #[]) ++ rest) else lowerElseOpt
    return qctx.runPure (mkBranch tT eT)
  let br := qctx.runPure (mkBranch (← recSame thenCtx thenStmts) (← lowerElseOpt))
  match mode with
  | .pure .. =>
      let sNext ← freshIdent "_s"
      let baseJoinCtx := { ctx with stateRule := if ctx.stateFields.isEmpty then .statelessServer else .pureStep sNext #[] }
      match ctx.emitAcc? with
      | some _ =>
          let esNext ← freshIdent "_es"; let cont ← recWithState { baseJoinCtx with emitAcc? := some esNext } sNext rest
          return qctx.runPure do Db.mkAppC `Qed.Server.srvEmitSeq #[br, ← `(fun $sNext:ident $esNext:ident => $cont)]
      | none =>
          let cont ← recWithState baseJoinCtx sNext rest
          if allowPureLetJoin && !blockMayReturnEarly thenStmts && !(elseStmts?.any blockMayReturnEarly) then
            return qctx.runPure `(Qed.Server.srvLetEq (($br : _ × Option Unit).1) (fun $sNext:ident $(← freshIdent "_srvEq"):ident => $cont))
          else return qctx.runPure do Db.mkAppC `Qed.Server.srvSeq #[br, ← `(fun $sNext:ident => $cont)]
  | .async _ => let cont ← recSame ctx rest; return qctx.runPure do Db.mkAppC `Qed.Server.srvSeqM #[br, ← `(fun _ => $cont)]
  | .infallibleAsync => unreachable!

@[noinline] private def matchMonadicTarget? (mode : BlockMode) (ctx : LowerCtx) (rawRef uStx : Syntax) (skipUnwrapAwait : Bool) : LowerM (Option Syntax) := do
  if uStx.getKind == ``qedAwait && (!skipUnwrapAwait || !(unwrapParens1 (uStx.getArg 1)).isOfKind ``qedUnwrap) then
    if mode matches .pure .. then lowerErr rawRef "`await` cannot be used inside a synchronous or `atomic` block"
    checkAwaitTarget ctx uStx (uStx.getArg 1); return some (uStx.getArg 1)
  if ← liftM (isLocalEffectCall? ctx uStx) then
    if mode matches .pure .. then lowerErr rawRef "server effect cannot be used inside a synchronous or `atomic` block"
    return some uStx
  return none

@[noinline] private def lowerReturn (qctx : PureQuotCtx) (mode : BlockMode) (ctx : LowerCtx) (stmt : Syntax) : LowerM Term := do
  if (stmt.getArg 1).getNumArgs == 0 then return qctx.runPure (mkOkLeaf mode ctx (mkCIdent ``Unit.unit) (isUnitEmpty := true))
  let retExpr := (stmt.getArg 1).getArg 0; let uRet := unwrapParens1 retExpr
  match mode with
  | .pure .. => if exprHasAwait retExpr && !uRet.isOfKind ``qedUnwrap then lowerErr retExpr "`await` cannot be used inside a synchronous or `atomic` block"
  | .infallibleAsync => pure ()
  | .async _ =>
      if ctx.hasFallible then if let some targetStx ← matchMonadicTarget? mode ctx retExpr uRet true then
        let (callTerm, steps) ← lowerValHoist qctx { ctx with callHoist := .rawMonadic } targetStx; let rawId ← freshIdent "_retAw"
        return ← wrapHoists qctx mode ctx steps <| qctx.runPure do
          let liftCall ← `(Qed.Server.SrvRetAwait.liftRet (E := $(← srvErrTyTerm ctx)) $rawId)
          let innerRes ← match ctx.innerOptTy? with
            | some innerTy => `(match $liftCall:term with | Except.ok _v => Except.ok (Qed.Server.SrvLiftOpt.liftOpt (Inner := $innerTy) _v) | Except.error _e => Except.error _e)
            | none => pure liftCall
          let wrappedRes ← match ctx.loopMuts? with | none => Db.mkOptTerm (some innerRes) | some lm => wrapLoopStep true lm ``Qed.QedLoopStep.ret (some innerRes)
          `($callTerm >>= fun $rawId:ident => Pure.pure $wrappedRes)
  let isFail := isFailCallExpr uRet
  if isFail && !ctx.hasFallible then lowerErr retExpr s!"`fail(...)` can only be returned from a fallible `T!` function (`{ctx.fnName}` is not declared `-> ...!`)"
  let (term, steps) ← lowerValHoist qctx ctx retExpr
  wrapHoists qctx mode ctx steps (qctx.runPure <| if isFail then mkErrLeaf mode ctx term else mkOkLeaf mode ctx term)

@[noinline] private def lowerLetCore (qctx : PureQuotCtx) (mode : BlockMode) (ctx : LowerCtx) (stmt : Syntax) (rest : Array Syntax)
    (recBlock : LowerCtx → Array Syntax → LowerM Term) : LowerM Term := do
  let (xStx, ty?, rhsRaw) := (stmt.getArg 1, ← lowerOptTypeNode (stmt.getArg 2), stmt.getArg 4)
  let nextCtx := pushPatLocals ctx (collectLetBinderIds xStx)
  let catchNode? ← foldlLower (stmt.getArg 5).getArgs none fun acc cl => match cl.getKind with
    | `Qed.Lang.letCatch => if acc.isSome then lowerErr cl "duplicate `catch` clause on `let`" else pure (some (cl.getArg 1))
    | `Qed.Lang.letPredictBlock | `Qed.Lang.letPredictExpr | `Qed.Lang.letOnConfirm | `Qed.Lang.letRollback => lowerErr cl "`predict`, `onConfirm`, and `rollback` are only supported on client `component` `await` calls, not in `server` functions"
    | _ => pure acc
  let some catchNode := catchNode? | do
    let (rhsTerm, steps) ← lowerValHoist qctx ctx rhsRaw
    wrapHoists qctx mode ctx steps (← bindLet qctx mode xStx ty? (if steps.isEmpty then qctx.runPure `(srvRejectUnhandledErr($rhsTerm)) else rhsTerm) (← recBlock nextCtx rest))
  let rhsStx := unwrapParens1 rhsRaw
  let (scrutTerm, steps, awaitCall?) : Term × Array HoistedStep × Option (Term × Ident) ← match ← matchMonadicTarget? mode ctx rhsRaw rhsStx false with
    | some tgt => let (c, s) ← lowerValHoist qctx { ctx with callHoist := .rawMonadic } tgt; let r ← freshIdent "_catchAw"; pure (⟨r⟩, s, some (c, r))
    | none => let (r, s) ← lowerValHoist qctx ctx rhsStx; pure (r, s, none)
  let okTerm ← recBlock nextCtx rest
  let wrapOkBranch (mkMatch : Term → Term → Term) : LowerM Term := do
    match ty? with
    | some ty =>
        let okValId ← freshIdent "_catchOk"
        pure <| mkMatch ⟨okValId.raw⟩ (qctx.runPure (mkLetBindTerm xStx (some ty) ⟨okValId.raw⟩ okTerm))
    | none =>
        let okPat ← if xStx.isIdent then pure ⟨xStx⟩ else if xStx.getKind == ``qedLetPatTuple then liftLowerMacro (lowerLetBinderPat xStx) else pure ⟨(mkIdent `_srvDiscard).raw⟩
        pure <| mkMatch okPat okTerm
  let requireTerminating (ref : Syntax) (label : String) (stmts : Array Syntax) : LowerM Unit := do
    unless blockAlwaysTerminates ctx.loopMuts?.isSome stmts do
      lowerErr ref (if ctx.loopMuts?.isSome then s!"{label} must end with `return`, `break`, `continue`, or a fallback value expression" else s!"{label} must either `return` on all paths or end with a fallback value expression")
  let innerTerm ←
    if catchNode.getKind == `Qed.Lang.catchArms then
      let errId ← freshIdent "_srvCatchErr"
      let armInfo ← mapLower (catchNode.getArg 1).getArgs fun c => do
        let altTerms ← liftLowerMacro (lowerCasePatAlts (c.getArg 1))
        let armCtx := pushPatLocals ctx (collectCasePatIds (extractCasePatAlts (c.getArg 1)))
        let cStmts := suiteStmts (c.getArg 3)
        let fb? ← lowerCatchFallback? qctx armCtx cStmts
        pure (c, altTerms, armCtx, cStmts, fb?)
      let mkUnwrapArms (errBody okPat okBody : Term) : Term :=
        qctx.runPure `(match Qed.Server.SrvCatchArms.unwrap $scrutTerm with | Except.error $errId:ident => $errBody | Except.ok $okPat:term => $okBody)
      if armInfo.all (·.2.2.2.2.isSome) then
        let errMatch := qctx.runPure do
          let alts ← Lang.mapPQ armInfo fun (_, altTerms, _, _, fb?) => mkMatchAltFromAlts altTerms fb?.get!
          `(match $errId:ident with $[$alts:matchAlt]*)
        let okValId ← freshIdent "_catchOk"
        bindLet qctx mode xStx ty? (mkUnwrapArms errMatch ⟨okValId.raw⟩ ⟨okValId.raw⟩) okTerm
      else
        let alts ← mapLower armInfo fun (c, altTerms, armCtx, cStmts, fb?) => do
          let armBody ← match fb? with
            | some fbTerm => bindLet qctx mode xStx ty? fbTerm okTerm
            | none => requireTerminating c "each `catch` `case` arm" cStmts; recBlock armCtx cStmts
          return qctx.runPure (mkMatchAltFromAlts altTerms armBody)
        let errMatch := qctx.runPure `(match $errId:ident with $[$alts:matchAlt]*)
        wrapOkBranch (mkUnwrapArms errMatch)
    else
      let (binderStx, catchStmts) := (catchNode.getArg 0, suiteStmts (catchNode.getArg 2))
      let (errId, catchCtx) : Ident × LowerCtx := (if binderStx.isIdent then ⟨binderStx⟩ else mkIdent `_srvCatchErr, pushPatLocals ctx (collectLetBinderIds binderStx))
      let mkUnwrap (errBody okPat okBody : Term) : Term :=
        qctx.runPure `(match Qed.Server.SrvUnwrap.unwrap (E := Qed.Server.ApiError) $scrutTerm with | Except.error $errId:ident => $errBody | Except.ok $okPat:term => $okBody)
      if let some fbTerm ← lowerCatchFallback? qctx catchCtx catchStmts then
        let okValId ← freshIdent "_catchOk"; bindLet qctx mode xStx ty? (mkUnwrap fbTerm ⟨okValId.raw⟩ ⟨okValId.raw⟩) okTerm
      else
        requireTerminating stmt "the `catch` block" catchStmts
        wrapOkBranch (mkUnwrap (← recBlock catchCtx catchStmts))
  wrapHoists qctx mode ctx steps (match awaitCall? with | some (c, r) => qctx.runPure `($c >>= fun $r:ident => $innerTerm) | none => innerTerm)

@[noinline] private def lowerPureMutationStmt (qctx : PureQuotCtx) (mode : BlockMode) (pCtx : LowerCtx) (sCur : Ident) (stmt : Syntax) (rest : Array Syntax)
    (recPure : LowerCtx → Array Syntax → LowerM Term) : LowerM Term := do
  rejectSrvAssignPredict stmt
  let (lvalStx, steps, mkLeaf) : Syntax × Array HoistedStep × (Array LValStep → Term → LowerM Term) ←
    if stmt.getKind == ``qedStmtAssign then
      let opStr := ((stmt.getArg 1).reprint.getD "=").trimAscii.toString
      let (rhsTerm, steps) ← lowerValHoist qctx pCtx (stmt.getArg 2)
      pure (stmt.getArg 0, steps, fun pathSteps curLeaf => do
        let val ← match applyAssignOpPure qctx (stmt.getArg 1) opStr curLeaf rhsTerm with
          | .ok t => pure t | .error (ref, msg) => lowerErr ref msg
        return if pathSteps.isEmpty then qctx.runPure `(srvAutoField($val)) else val)
    else if let some (targetStx, elemStx) := matchPushCall? (stmt.getArg 0) then
      let (elemTerm, steps) ← lowerValHoist qctx pCtx elemStx
      pure (targetStx, steps, fun _ curArr => pure <| qctx.runPure `(($curArr).push (srvAutoField($elemTerm))))
    else
      let some (targetStx, keyStx) := matchRemoveCall? (stmt.getArg 0) | unreachable!
      let (keyTerm, steps) ← lowerValHoist qctx pCtx keyStx
      pure (targetStx, steps, fun _ curDict => pure <| qctx.runPure (Db.mkAppC `Qed.Dict.remove #[curDict, keyTerm]))
  let (rootField, pathSteps) ← parseLValPath qctx pCtx lvalStx; let curRoot ← resolveStateFieldBase qctx lvalStx pCtx rootField.getId
  let fNext ← freshIdent s!"_fld_{rootField.getId}_"; let hFNext ← freshIdent "_srvEq"
  let fldStr := rootField.getId.toString
  let cont ← recPure { pCtx with stateRule := .pureStep sCur ((pureOvs pCtx).filter (·.1 != fldStr) |>.push (fldStr, fNext)) } rest
  let chain ← withUpdatedPathCPS qctx pathSteps 0 curRoot (mkLeaf pathSteps) fun updatedRaw =>
    return qctx.runPure do
      let updatedRoot ← if pathSteps.isEmpty then `(srvTypedAs(($sCur).$rootField:ident, $updatedRaw)) else pure updatedRaw
      `(Qed.Server.srvLetEq $updatedRoot (fun $fNext:ident $hFNext:ident => $cont))
  wrapHoists qctx mode pCtx steps chain

@[noinline] private def collectAtomicExports (aCtx : LowerCtx) (atomStmts rest : Array Syntax) : Array Ident × Array Ident :=
  let pushImm (s : Syntax) (nms : Array Name) (st : Array Ident × Array Ident × Std.HashSet String) :=
    nms.foldl (init := st) fun (d, m, sh) nm =>
      let sNm := nm.toString
      if sNm == "_" then (d, m, sh)
      else (d.filter (·.getId.eraseMacroScopes.toString != sNm) |>.push (mkIdentFrom s nm),
            m.filter (·.getId.eraseMacroScopes.toString != sNm), sh.insert sNm)
  let (decls, newMuts, shadowed) := atomStmts.foldl (init := (#[], #[], ({} : Std.HashSet String))) fun acc s =>
    match s.getKind with
    | ``qedStmtLet => pushImm s (collectLetBinderIds (s.getArg 1)) acc
    | ``qedStmtLetElse => pushImm s (collectQedPatIds (s.getArg 1)) acc
    | ``qedStmtLetMut =>
        let (ds, ms, sh) := acc; let id : Ident := ⟨s.getArg 2⟩; let sNm := id.getId.eraseMacroScopes.toString
        (ds.filter (·.getId.eraseMacroScopes.toString != sNm) |>.push id,
         ms.filter (·.getId.eraseMacroScopes.toString != sNm) |>.push id, sh.insert sNm)
    | _ => acc
  let usedInRest (id : Ident) := rest.any (stxMentionsVar id.getId.eraseMacroScopes.toString)
  let mutated := collectMutatedIds atomStmts
  let outerMutExports := aCtx.mutLocals.filter fun m =>
    let nm := m.getId.eraseMacroScopes; !shadowed.contains nm.toString && mutated.contains nm && usedInRest m
  let exports := outerMutExports.foldl (init := decls.filter usedInRest) fun acc id =>
    let sNm := id.getId.eraseMacroScopes.toString
    if acc.any (·.getId.eraseMacroScopes.toString == sNm) then acc else acc.push id
  (exports, aCtx.mutLocals.filter (fun m => !shadowed.contains m.getId.eraseMacroScopes.toString) ++ newMuts.filter usedInRest)

@[noinline] private def lowerAtomicStmt (qctx : PureQuotCtx) (aCtx : LowerCtx) (stateTyTerm? : Option Term) (stmt : Syntax) (isInferred : Bool) (rest : Array Syntax)
    (lowerPure : LowerCtx → Ident → Ident → Array Syntax → LowerM Term) (lowerRest : LowerCtx → Array Syntax → LowerM Term) : LowerM Term := do
  let atomStmts := suiteStmts (if isInferred then stmt.getArg 0 else stmt.getArg 2); let alwaysRet := blockAlwaysReturns atomStmts
  let (exportedIds, restMuts) := if alwaysRet then (#[], aCtx.mutLocals) else collectAtomicExports aCtx atomStmts rest
  let mkLoopRet (retTerm : Term) : PureQuotM Term := wrapLoopRet (.async none) aCtx retTerm (fun _ => unreachable!)
  let baseAtomCtx := { aCtx with loopMuts? := none }
  let (atomCtx, bodyStmts, isFinish, mkOnResult) : LowerCtx × Array Syntax × Bool × (Term → LowerM Term) ←
    if alwaysRet then pure (baseAtomCtx, atomStmts, true, fun res => pure <| qctx.runPure (mkLoopRet res))
    else if !exportedIds.isEmpty then
      let hasRetOk := atomStmts.any (stxAny fun s => s.getKind == ``qedStmtReturn && ((s.getArg 1).getNumArgs == 0 || !isFailCallExpr (s.getArg 1)[0]))
      let hasOptUnwrap ← if !hasRetOk && !baseAtomCtx.hasFallible && baseAtomCtx.innerOptTy?.isSome then
          liftM <| stmtsHaveUnwrapM (baseAtomCtx.locals ++ baseAtomCtx.stateFields ++ baseAtomCtx.envVars) atomStmts
        else pure false
      let hasEarlyOk := hasRetOk || hasOptUnwrap
      let expTuple := qctx.runPure (buildTupleVal (exportedIds.map (⟨·.raw⟩)))
      let nextLocals := exportedIds.foldl (init := aCtx.locals) fun acc id =>
        let sNm := id.getId.eraseMacroScopes.toString; if acc.contains sNm then acc else acc.push sNm
      pure (if hasEarlyOk then { baseAtomCtx with wrapReturnSumInl := true } else { baseAtomCtx with innerOptTy? := none },
        atomStmts.push (Syntax.node (.fromRef stmt) `Qed.Server.atomicExport #[expTuple.raw]), true, fun res => do
          let cont ← lowerRest { aCtx with locals := nextLocals, mutLocals := restMuts } rest
          return qctx.runPure do
            let (eId, vId) := (mkIdent `_e, mkIdent `_v)
            let errRet ← mkLoopRet (← Db.mkAppC ``Except.error #[eId])
            if hasEarlyOk then
              let okRet ← mkLoopRet (← Db.mkAppC ``Except.ok #[vId])
              `(match $res:term with | Except.error $eId:ident => $errRet | Except.ok (Sum.inl $vId:ident) => $okRet | Except.ok (Sum.inr $expTuple:term) => $cont)
            else `(match $res:term with | Except.error $eId:ident => $errRet | Except.ok $expTuple:term => $cont))
    else pure (baseAtomCtx, atomStmts, false, fun early => do
      let cont ← lowerRest aCtx rest
      return qctx.runPure do let rId := mkIdent `_r; `(match $early:term with | some $rId:ident => $(← mkLoopRet rId) | none => $cont))
  let some stateTyTerm := stateTyTerm? | lowerErr stmt "`atomic` is only valid in a `server` with `state` declarations"
  if blockHasAwait bodyStmts then lowerErr stmt "cannot use `await` inside an `atomic` block; perform external I/O outside `atomic` so shared locks never span network calls"
  let s0Id ← freshIdent "_sAtom"; let hasEmit := blockHasEmit bodyStmts; let es0Id ← freshIdent "_es0"
  let savedMut := (← get).mutated; modify fun s => { s with mutated := #[] }
  let rawAtomBody ← lowerPure (if hasEmit then { atomCtx with emitAcc? := some es0Id } else atomCtx) s0Id s0Id bodyStmts
  let atomMut := (← get).mutated; modify fun s => { s with mutated := savedMut ++ atomMut.filter (!savedMut.contains ·) }
  let readOnly := atomMut.isEmpty
  let committed := qctx.runPure do
    let atomBody ← if hasEmit then `(let $es0Id:ident : List Qed.Server.WsEmit := []; $rawAtomBody) else pure rawAtomBody
    match isFinish, hasEmit, readOnly with
    | true, true, _ => Db.mkAppC `Qed.Server.srvFinishEmit #[s0Id, atomBody]
    | false, true, _ => Db.mkAppC `Qed.Server.srvAtomicCommitEmit #[s0Id, atomBody]
    | true, false, _ => Db.mkAppC `Qed.Server.srvFinish #[s0Id, atomBody]
    | false, false, true => pure atomBody
    | false, false, false => Db.mkAppC `Qed.Server.srvAtomicCommit #[s0Id, atomBody]
  let bindId ← freshIdent (if hasEmit then "_atomPair" else "_atomRes")
  let onResBody ← mkOnResult (if hasEmit then qctx.runPure `(($bindId).1) else ⟨bindId.raw⟩)
  liftM <| mkAtomicRunTerm s0Id stateTyTerm committed readOnly hasEmit (some (bindId, fun _ => pure onResBody))

@[noinline] private def lowerSideEffectCall (qctx : PureQuotCtx) (ctx : LowerCtx) (isPure : Bool) (stmt : Syntax) (fn : String) (rawArgs : Array Syntax) : LowerM (Name × Term × Array HoistedStep) := do
  let (isSend, isClear, noneT) := (fn == "send", fn == "clearCookie", mkCIdent `Option.none)
  if isPure then lowerErr stmt (if isSend then "cannot call `send(...)` inside an `atomic:` block; emit SSE events outside `atomic:`" else "cannot call `setCookie`/`clearCookie` inside an `atomic:` block; emit cookies outside `atomic:`")
  if let some txLbl := ctx.txScopeLabel? then
    lowerErr stmt (if isSend then s!"cannot call `send(...)` inside {txLbl}; emit SSE events after the transaction commits" else s!"cannot call `{fn}` inside {txLbl}; modify cookies after the transaction commits")
  recordTxUnsafe (if isSend then "streams an SSE event" else "modifies cookies")
  let ev (s : Syntax) := (lowerExprM .val s).run (ctx, qctx)
  let optArg (named : Array (String × Syntax)) (k : String) (defT : Term) (someTy? : Option Name := none) : LowerM Term :=
    match findNamedArg? named k with
    | none => pure defT
    | some s => do let v ← ev s; return match someTy? with | some tn => qctx.runPure do Db.mkOptTerm (some (← `(($v : $(mkCIdent tn))))) | none => v
  if isSend then
    unless ctx.isStreamRoute do lowerErr stmt "`send(...)` is only available inside `stream \"/...\":` routes"
    let (argT, steps) ← withCollectedHoists do
      let (pos, named) ← splitCallArgs "send" rawArgs (some ["data", "event", "id", "retry"]) (errRef := stmt)
      let some dataStx := pos[0]? |>.orElse (fun _ => findNamedArg? named "data") | lowerErr stmt "`send(data[, event = ..., id = ..., retry = ...])` requires an event data string"
      if pos.size > 1 then lowerErr stmt "`send(...)` takes one positional `data` argument; pass `event = ...`, `id = ...`, or `retry = ...` as named arguments"
      let retryT : Term ← match findNamedArg? named "retry" with
        | none => pure noneT
        | some s => do let v ← ev s; pure <| qctx.runPure do Db.mkOptTerm (some (← `(($v : Qed.Duration).ms)))
      return qctx.runPure (Db.mkAppC `Qed.Server.SseEvent.mk #[← ev dataStx, ← optArg named "event" noneT (some ``String), ← optArg named "id" noneT (some ``String), retryT])
    modify fun s => { s with hasSseOp := true }; return (`Qed.Server.MonadServer.sendSse, argT, steps)
  let (argT, steps) ← withCollectedHoists do
    let (pos, named) ← splitCallArgs fn rawArgs (if isClear then some ["name", "path", "secure"] else some ["name", "value", "path", "httpOnly", "secure", "sameSite", "maxAge", "domain"]) (errRef := stmt)
    let some nameStx := pos[0]? |>.orElse (fun _ => findNamedArg? named "name") | lowerErr stmt (if isClear then "`clearCookie(name[, path = \"/\", secure = true])` requires a cookie name" else "`setCookie(name, value, ...)` requires a cookie name")
    let nT ← ev nameStx
    if isClear then
      let pT ← match (findNamedArg? named "path").orElse (fun _ => pos[1]?) with | some s => ev s | none => pure (Syntax.mkStrLit "/")
      let secT ← match (findNamedArg? named "secure").orElse (fun _ => pos[2]?) with | some s => ev s | none => pure (mkCIdent ``Bool.true)
      return qctx.runPure (Db.mkAppC `Qed.Server.SetCookie.clear #[nT, pT, secT])
    let some valStx := pos[1]? |>.orElse (fun _ => findNamedArg? named "value") | lowerErr stmt "`setCookie(name, value, ...)` requires a cookie value"
    let litStr? (s : Syntax) : Option String := let u := unwrapParens1 s; if u.getKind == ``qedLitStr then some (⟨u.getArg 0⟩ : TSyntax `str).getString else none
    let isLitFalse (s : Syntax) : Bool := let u := unwrapParens1 s; u.getKind == ``qedIdent && (u.getArg 0).getId.eraseMacroScopes == `false
    let (isHostLit, isSecLit) := (litStr? nameStx).elim (false, false) fun nm => (Qed.Server.isHostCookieName nm, Qed.Server.isSecureCookieName nm)
    if isHostLit then
      if let some domStx := findNamedArg? named "domain" then lowerErr domStx "`__Host-` cookies must not specify a `domain` attribute"
      if let some pStx := findNamedArg? named "path" then if (litStr? pStx).any (· != "/") then lowerErr pStx "`__Host-` cookies must use `path = \"/\"`"
      if let some sStx := findNamedArg? named "secure" then if isLitFalse sStx then lowerErr sStx "`__Host-` cookies must set `secure = true`"
    if isSecLit then
      if let some sStx := findNamedArg? named "secure" then if isLitFalse sStx then lowerErr sStx "`__Secure-` cookies must set `secure = true`"
    if let some domStx := findNamedArg? named "domain" then
      if let some domLit := litStr? domStx then
        if !Qed.Server.isValidCookieDomain domLit then lowerErr domStx s!"invalid cookie `domain` \"{domLit}\": must be a valid multi-label domain"
    let maT : Term ← match findNamedArg? named "maxAge" with
      | none => pure noneT
      | some s => do
          match parseDurationExprSec? s "`setCookie` `maxAge`" with
          | .error e => lowerErr s e
          | .ok _ => let v ← ev s; pure <| qctx.runPure do Db.mkOptTerm (some (← `(($v : Qed.Duration).sec)))
    let (vT, pT, hoT, ssT, secT, domT) := (← ev valStx, ← optArg named "path" (Syntax.mkStrLit "/"), ← optArg named "httpOnly" (mkCIdent ``Bool.true),
      ← optArg named "sameSite" (mkCIdent `Qed.Server.SameSite.lax), ← optArg named "secure" (mkCIdent (if isHostLit || isSecLit then ``Bool.true else ``Bool.false)), ← optArg named "domain" noneT (some ``String))
    return qctx.runPure do Db.mkAppC `Qed.Server.SetCookie.mk #[nT, vT, pT, hoT, ← `(($ssT : Qed.Server.SameSite)), secT, maT, domT]
  modify fun s => { s with hasCookieOp := true }; return (`Qed.Server.MonadServer.setCookie, argT, steps)

@[noinline] private def lowerTxStmt (qctx : PureQuotCtx) (aCtx : LowerCtx) (stmt aliasRef : Syntax) (aliasName : String) (txVar? : Option Ident) (txStmts rest : Array Syntax)
    (recAsync : LowerCtx → Array Syntax → LowerM Term) : LowerM Term := do
  let some (_, dbInfo) := aCtx.dbs.find? (·.1 == aliasName) | lowerErr aliasRef s!"unknown database alias `{aliasName}` in `transaction` (declared `use` databases: [{String.intercalate ", " (aCtx.dbs.toList.map Prod.fst)}])"
  if let some txLbl := aCtx.txScopeLabel? then lowerErr stmt s!"nested database transactions are not supported (already inside {txLbl})"
  modify fun s => { s with hasAsyncIo := true }; recordTxUnsafe s!"starts a `{aliasName}.transaction:`"
  let txId ← freshIdent "_dbTxId"
  let baseTxCtx := { aCtx with activeDbTx? := some (aliasName, txId), txScopeLabel? := some s!"`{aliasName}.transaction:`", loopMuts? := none }
  let (innerCtx, wrapTxVar) ← match txVar? with
    | none => pure (baseTxCtx, id)
    | some tv =>
        let tvName := tv.getId.eraseMacroScopes.toString
        if aCtx.dbs.any (·.1 == tvName) || aCtx.txDbAliases.any (·.1 == tvName) then lowerErr tv s!"transaction variable `{tvName}` collides with an existing database alias"
        pure ({ baseTxCtx with txDbAliases := aCtx.txDbAliases.push (tvName, dbInfo, ⟨txId.raw⟩), locals := aCtx.locals.push tvName },
          fun b => qctx.runPure `(let $tv:ident : Qed.Server.Db.DbTx $(Syntax.mkStrLit dbInfo.dbName.toString) := Qed.Server.Db.DbTx.mk $txId; $b))
  let bodyTerm := wrapTxVar (← recAsync innerCtx txStmts)
  let restTerm? ← if aCtx.loopMuts?.isSome || !(rest.isEmpty || blockAlwaysReturns txStmts) then some <$> recAsync aCtx rest else pure none
  return qctx.runPure do
    let txRun ← Db.mkAppC `Qed.Server.dbRunTx #[mkIdentFrom aliasRef dbInfo.configConst, ← `(fun ($txId:ident : UInt64) => $bodyTerm), ← `(($(aCtx.ctxTerm?.getD ⟨(mkIdent `ctx).raw⟩)).auth)]
    match aCtx.loopMuts?, restTerm? with
    | some lm, some rt => let txRetId := mkIdent `_txRet; let stepRet ← wrapLoopStep false lm ``Qed.QedLoopStep.ret (some txRetId); `($txRun >>= fun | Option.some $txRetId:ident => $stepRet | Option.none => $rt)
    | none, some rt => Db.mkAppC `Qed.Server.srvSeqM #[txRun, ← `(fun _ => $rt)] | _, _ => pure txRun

@[noinline] private def lowerSrvForFoldCore (qctx : PureQuotCtx) (mode : BlockMode) (ctx : LowerCtx) (stmt : Syntax) (rest : Array Syntax)
    (recBlock : LowerCtx → Array Syntax → LowerM Term) : LowerM Term := do
  let (binderStx, iterStx, bodyStmts) := (stmt.getArg 1, stmt.getArg 3, suiteStmts (stmt.getArg 5))
  if let some badInv := (forSuiteInvs (stmt.getArg 5))[0]? then lowerErr badInv "loop `invariant` clauses are only supported in pure `fn` functions"
  let binderIds := collectLetBinderIds binderStx
  foldlLower binderIds () fun _ bNm => if ctx.mutLocals.any (·.getId.eraseMacroScopes == bNm) then lowerErr binderStx s!"`for` loop variable `{bNm}` shadows mutable variable `{bNm}`; use a different loop variable name" else pure ()
  let (iterTerm, steps) ← lowerValHoist qctx ctx iterStx
  let mutated := collectMutatedIds bodyStmts; let usedMuts := ctx.mutLocals.filter fun m => mutated.contains m.getId.eraseMacroScopes
  let (stParam, resSt, resRet, retValId) := (← freshIdent "_srvLoopSt", ← freshIdent "_srvLoopStOut", ← freshIdent "_srvLoopRetOut", ← freshIdent "_srvLoopRet")
  let (bodyInner, restTerm, isRange, isPure) := (← recBlock { pushPatLocals ctx binderIds with loopMuts? := some usedMuts } bodyStmts, ← recBlock ctx rest, isRangeCallExpr iterStx, mode matches .pure ..)
  let fullTerm := qctx.runPure do
    let (initSt, lam) := (← mkMutPack usedMuts.toList, ← mkForLoopLamPure "_srvElem" stParam binderStx (← wrapMutUnpack stParam usedMuts.toList bodyInner))
    let someArm ← wrapLoopRet mode ctx ⟨retValId.raw⟩ fun v => do match mode with | .pure _ _ sCur => mkPureLeaf ctx (← materializeState sCur (pureOvs ctx)) (← Db.mkOptTerm (some v)) | _ => pure v
    let afterLoop ← wrapMutUnpack resSt usedMuts.toList (← `(match $resRet:ident with | Option.some $retValId:ident => $someArm | Option.none => $restTerm))
    if isPure then let call ← Db.mkAppC (if isRange then ``Qed.qedForRange else ``Qed.qedForFold) #[iterTerm, initSt, lam]; `(let ($resSt:ident, $resRet:ident) := $call; $afterLoop)
    else let call ← if isRange then Db.mkAppC `Qed.Server.srvForRangeM #[iterTerm, initSt, lam] else Db.mkAppC `Qed.Server.srvForFoldM #[← Db.mkAppC ``Qed.QedIterable.toList #[iterTerm], initSt, lam]
         `($call >>= fun ($resSt:ident, $resRet:ident) => $afterLoop)
  wrapHoists qctx mode ctx steps fullTerm

@[noinline] private def lowerAssignOrExprStmt (qctx : PureQuotCtx) (mode : BlockMode) (bCtx : LowerCtx) (stmt : Syntax) (rest : Array Syntax)
    (recSame : LowerCtx → Array Syntax → LowerM Term) : LowerM Term := do
  if let some act := tryMatchLocalMut? bCtx.mutLocals stmt then
    rejectSrvAssignPredict stmt
    let (termSteps, idxSteps) ← withCollectedHoists <| mapLower act.path fun
      | .field fid => pure (LValTermStep.field fid)
      | .index idxStx => LValTermStep.index <$> (lowerExprM .val idxStx).run (bCtx, qctx)
    let (rhsTerm, rhsSteps) ← lowerValHoist qctx bCtx act.rhsSyntax
    let newVal ← match applyLocalMutTermPathPure qctx act termSteps rhsTerm
        (wrapField := fun t => `(srvAutoField($t)))
        (mkGetElem := fun arr idx => `(srvGetElem($arr, $idx)))
        (mkSetElem := fun arr idx val => `(srvSetElem($arr, $idx, $val))) with
      | .ok t => pure t | .error (ref, msg) => lowerErr ref msg
    let lId := act.targetIdent; let cont ← recSame bCtx rest
    return ← wrapHoists qctx mode bCtx (idxSteps ++ rhsSteps) (qctx.runPure `(let $lId:ident := $newVal; $cont))
  let (isPure, isInf) := (mode matches .pure .., mode matches .infallibleAsync)
  if !isInf then
    if let some (chId, rawArgs) := matchSrvEmitStmt? stmt then
      if let some txLbl := bCtx.txScopeLabel? then lowerErr stmt s!"cannot call `emit` inside {txLbl}; emit WebSocket events after the transaction commits"
      recordTxUnsafe "emits a WebSocket event"; let (emitTerm, steps) ← lowerEmitCall qctx bCtx stmt chId rawArgs
      let body ← match mode with
        | .pure .. =>
            let some esId := bCtx.emitAcc? | lowerErr stmt "internal error: `emit` accumulator not initialized"
            let esNext ← freshIdent "_es"; let cont ← recSame { bCtx with emitAcc? := some esNext } rest
            pure <| qctx.runPure `(let $esNext:ident : List Qed.Server.WsEmit := $esId ++ [$emitTerm]; $cont)
        | .async _ => let evId ← freshIdent "_wsEv"; let cont ← recSame bCtx rest; pure <| qctx.runPure `(let $evId:ident := $emitTerm; Qed.Server.MonadServer.wsBroadcast ($evId).topic ($evId).payload >>= fun _ => $cont)
        | .infallibleAsync => unreachable!
      return ← wrapHoists qctx mode bCtx steps body
    if let some (fn, rawArgs) := (matchNamedStmtCall? stmt).filter fun (n, _) => n == "setCookie" || n == "clearCookie" || n == "send" then
      let (effNm, argT, steps) ← lowerSideEffectCall qctx bCtx isPure stmt fn rawArgs; let cont ← recSame bCtx rest
      return ← wrapHoists qctx mode bCtx steps (qctx.runPure `($(mkCIdent effNm) $argT >>= fun _ => $cont))
    let targetStx? := if stmt.getKind == ``qedStmtAssign then some (stmt.getArg 0) else ((matchPushCall? (stmt.getArg 0)).orElse fun _ => matchRemoveCall? (stmt.getArg 0)).map Prod.fst
    if let some targetStx := targetStx? then match mode with
      | .pure atomKind _ sCur =>
          if bCtx.loopMuts?.isSome then
            let whereDesc := match atomKind with | .explicit => "a `for` loop inside `atomic:`" | .sync => "a synchronous `for` loop" | .inferred => "a `for` loop"
            lowerErr stmt s!"cannot mutate server `state` field inside {whereDesc}; accumulate into a `let mut` local and assign to the state field after the loop"
          return ← lowerPureMutationStmt qctx mode bCtx sCur stmt rest recSame
      | _ => rejectSrvAssignPredict stmt; let _ ← parseLValPath qctx bCtx targetStx; lowerErr stmt s!"cannot mutate server state outside an `atomic:` block in `{bCtx.fnName}`"
  let eStx := stmt.getArg 0; let (eTerm, steps) ← lowerValHoist qctx bCtx eStx
  let valTerm := if !isInf && isBareUnwrapExpr (!isPure) (← liftM getKnownQLeafNames) bCtx eStx then eTerm else qctx.runPure `(srvEnsureUnit($eTerm))
  wrapHoists qctx mode bCtx steps (← bindLet qctx mode Syntax.missing none valTerm (← recSame bCtx rest))

/-! ## Hybrid Automatic Atomicity Planner (`planAsyncAtomicStmts`) -/

private inductive SrvEffKind where
  | awaitIo | dbTx (aliasName : String) | statefulHelper (name : String) | fallibleLocal | infallibleLocal
  deriving BEq, Inhabited

private structure SrvEffInfo where
  (ref : Syntax) (kind : SrvEffKind) (label : String)
  deriving Inhabited

private def mkSuiteStx (ref : Syntax) (stmts : Array Syntax) : Syntax :=
  let i := SourceInfo.fromRef ref
  Syntax.node i `Qed.Lang.suite #[Syntax.node i nullKind stmts]

private def mkInferredAtomicStx (ref : Syntax) (stmts : Array Syntax) : Syntax :=
  Syntax.node (.fromRef ref) `Qed.Server.inferredAtomic #[mkSuiteStx ref stmts]

private def mkForSuiteStx (orig : Syntax) (stmts : Array Syntax) : Syntax :=
  let i := SourceInfo.fromRef orig
  let invs := if orig.getKind == `Qed.Lang.forSuite && orig.getNumArgs == 2 then orig.getArg 0 else Syntax.node i nullKind #[]
  Syntax.node i `Qed.Lang.forSuite #[invs, Syntax.node i nullKind stmts]

private def mkLetElseTailStx (ref : Syntax) (stmts : Array Syntax) : Syntax :=
  let i := SourceInfo.fromRef ref
  Syntax.node i `Qed.Lang.letElseBlock #[Syntax.atom i ":", mkSuiteStx ref stmts]

private def formatAwaitLabel (callStx : Syntax) : String :=
  let u0 := unwrapParens1 callStx
  let u := if u0.getKind == ``qedUnwrap then unwrapParens1 (u0.getArg 0) else u0
  if u.getKind == ``qedCall then
    let callee := u.getArg 0; let rawArgs := (u.getArg 2).getSepArgs
    if let some (al, tblPath, steps) := Db.extractDbQueryChain? callee rawArgs then
      let mid := if tblPath.isEmpty then "" else "." ++ String.intercalate "." tblPath
      let m := steps.back?.map (·.2.1) |>.getD "query"
      s!"`await {al}{mid}.{m}(...)`"
    else if let some ch := extractDottedChain? callee then
      s!"`await {String.intercalate "." ch}(...)`"
    else "`await`"
  else
    let sn := stxSnippet u
    if !sn.isEmpty && sn.length <= 32 && !sn.contains '\n' then s!"`await {sn}`" else "`await`"

private def advanceBoundForStmt (bound : Std.HashSet String) (st : Syntax) : Std.HashSet String :=
  match st.getKind with
  | ``qedStmtLet     => insertBoundNames bound (collectLetBinderIds (st.getArg 1))
  | ``qedStmtLetMut  => bound.insert (st.getArg 2).getId.eraseMacroScopes.toString
  | ``qedStmtLetElse => insertBoundNames bound (collectQedPatIds (st.getArg 1))
  | _                => bound

private partial def findBareStateMutInStmts? (stateFields : Array String) (bound : Std.HashSet String) (stmts : Array Syntax) (i : Nat) : Option (Syntax × String) :=
  if h : i < stmts.size then
    let st := stmts[i]
    let checkTarget (tgt : Syntax) : Option (Syntax × String) :=
      match parseLValStx? tgt with
      | some (rootId, _) =>
          let r := rootId.getId.eraseMacroScopes.toString
          if stateFields.contains r && !bound.contains r then some (st, r) else none
      | none => none
    let hit? : Option (Syntax × String) := match st.getKind with
      | ``qedStmtAtomic | `Qed.Server.inferredAtomic => none
      | ``qedStmtAssign => checkTarget (st.getArg 0)
      | ``qedStmtExpr =>
          match matchPushCall? (st.getArg 0) <|> matchRemoveCall? (st.getArg 0) with
          | some (t, _) => checkTarget t | none => none
      | ``qedStmtLet =>
          (st.getArg 5).getArgs.findSome? fun cl =>
            if cl.getKind == `Qed.Lang.letCatch then
              let cn := cl.getArg 1
              if cn.getKind == `Qed.Lang.catchArms then
                (cn.getArg 1).getArgs.findSome? fun c =>
                  findBareStateMutInStmts? stateFields (insertBoundNames bound (collectCasePatIds (extractCasePatAlts (c.getArg 1)))) (suiteStmts (c.getArg 3)) 0
              else
                let b' := if (cn.getArg 0).isIdent then bound.insert (cn.getArg 0).getId.eraseMacroScopes.toString else bound
                findBareStateMutInStmts? stateFields b' (suiteStmts (cn.getArg 2)) 0
            else none
      | _ => (stmtChildSuites st).2.findSome? fun (ids, bs) => findBareStateMutInStmts? stateFields (insertBoundNames bound ids) bs 0
    hit?.orElse fun _ => findBareStateMutInStmts? stateFields (advanceBoundForStmt bound st) stmts (i + 1)
  else none

private structure PlanCtx where
  (env : Environment) (currNs : Name) (openDecls : List OpenDecl) (ctx : LowerCtx)
  (allowLoopExit hasExplicitAtomic : Bool := false)
  (inLoopWithEff? : Option SrvEffInfo := none)
  (inDbTx? : Option String := none)
  (priorState? : Option (Syntax × String × Option SrvEffInfo) := none)
  (priorSplitKw? : Option (String × SrvEffInfo) := none)
  (followingState? : Option (Syntax × String) := none)
  (followingFallibleEff? : Option SrvEffInfo := none)

private def classifyCallEff? (pctx : PlanCtx) (bound : Std.HashSet String) (stx : Syntax) (onlyFallible : Bool) : Option SrvEffInfo :=
  let callee := stx.getArg 0
  match extractDottedChain? callee with
  | none => none
  | some ch =>
      match ch.head? with
      | none => none
      | some hd =>
          if bound.contains hd || pctx.ctx.stateFields.contains hd || pctx.ctx.envVars.contains hd then none
          else if let some disp := matchLocalEffectBuiltin? ch then
            let isFal := disp == "newId" || disp == "mintBearerToken"
            if !onlyFallible || isFal then some ⟨stx, if isFal then .fallibleLocal else .infallibleLocal, s!"`{disp}(...)`"⟩ else none
          else match ch with
            | [nm] =>
                (pctx.ctx.helpers.find? (·.name == nm)).bind fun h =>
                  if h.takesAtomic then some ⟨stx, .statefulHelper h.name, s!"`{h.name}(...)`"⟩
                  else if !h.isMonadic then none
                  else
                    let k := if h.isAsyncIo then SrvEffKind.awaitIo else if h.isFallible then .fallibleLocal else .infallibleLocal
                    if !onlyFallible || k != .infallibleLocal then some ⟨stx, k, s!"`{h.name}(...)`"⟩ else none
            | [al, m] =>
                let svc? := (pctx.ctx.services.find? (·.1 == al)).map Prod.snd |>.orElse fun _ =>
                  lookupService? pctx.env pctx.currNs pctx.openDecls (.mkSimple al)
                svc?.bind fun si => (si.methods.find? (·.name == m)).bind fun mi =>
                  if !mi.isMonadic then none
                  else
                    let k := if mi.isAsyncIo then SrvEffKind.awaitIo else if mi.isFallible then .fallibleLocal else .infallibleLocal
                    if !onlyFallible || k != .infallibleLocal then some ⟨stx, k, s!"`{si.shortName}.{m}(...)`"⟩ else none
            | _ => none

mutual
private partial def findEffInStx? (pctx : PlanCtx) (bound : Std.HashSet String) (stx : Syntax) (onlyFallible : Bool := false) : Option SrvEffInfo :=
  match stx.getKind with
  | ``qedStmtAtomic | `Qed.Server.inferredAtomic => none
  | ``qedAwait => some ⟨stx, .awaitIo, formatAwaitLabel (stx.getArg 1)⟩
  | ``qedStmtDbTransaction =>
      match matchTxStmt? stx with
      | some (_, al, _, _) => some ⟨stx, .dbTx al, s!"`{al}.transaction:`"⟩
      | none => none
  | ``qedStmtExpr =>
      match matchNamedStmtCall? stx with
      | some (nm, rawArgs) =>
          if nm == "setCookie" || nm == "clearCookie" || nm == "send" then
            (rawArgs.findSome? (findEffInStx? pctx bound · onlyFallible)).orElse fun _ =>
              if onlyFallible then none else some ⟨stx, .infallibleLocal, s!"`{nm}(...)`"⟩
          else findEffInStx? pctx bound (stx.getArg 0) onlyFallible
      | none => findEffInStx? pctx bound (stx.getArg 0) onlyFallible
  | ``qedCall =>
      ((stx.getArg 2).getSepArgs.findSome? (findEffInStx? pctx bound · onlyFallible)).orElse fun _ =>
        (findEffInStx? pctx bound (stx.getArg 0) onlyFallible).orElse fun _ =>
          classifyCallEff? pctx bound stx onlyFallible
  | ``qedLam1 | ``qedLamN | `Qed.Lang.qedQuantIn | `Qed.Lang.qedQuantVars => none
  | ``qedExprLet =>
      (findEffInStx? pctx bound (stx.getArg 4) onlyFallible).orElse fun _ =>
        findEffInStx? pctx (insertBoundNames bound (collectLetBinderIds (stx.getArg 1))) (stx.getArg 6) onlyFallible
  | ``qedExprFor =>
      (findEffInStx? pctx bound (stx.getArg 3) onlyFallible).orElse fun _ =>
        findEffInStx? pctx (insertBoundNames bound (collectQedPatIds (stx.getArg 1))) (stx.getArg 5) onlyFallible
  | ``qedExprIf =>
      let (hdrE, patIds) := ifCondParts (stx.getArg 1)
      (findEffInStx? pctx bound hdrE onlyFallible).orElse fun _ =>
        (findEffInStx? pctx (insertBoundNames bound patIds) (stx.getArg 3) onlyFallible).orElse fun _ =>
          (findEffInStx? pctx bound (stx.getArg 4) onlyFallible).orElse fun _ => findEffInStx? pctx bound (stx.getArg 5) onlyFallible
  | `Qed.Lang.exprElif =>
      let (hdrE, patIds) := ifCondParts (stx.getArg 1)
      (findEffInStx? pctx bound hdrE onlyFallible).orElse fun _ =>
        findEffInStx? pctx (insertBoundNames bound patIds) (stx.getArg 3) onlyFallible
  | `Qed.Lang.elifClause =>
      let (hdrE, patIds) := ifCondParts (stx.getArg 1)
      (findEffInStx? pctx bound hdrE onlyFallible).orElse fun _ =>
        findEffInStmts? pctx (insertBoundNames bound patIds) (suiteStmts (stx.getArg 3)) 0 onlyFallible
  | `Qed.Lang.catchSingle =>
      let b' := if (stx.getArg 0).isIdent then bound.insert (stx.getArg 0).getId.eraseMacroScopes.toString else bound
      findEffInStmts? pctx b' (suiteStmts (stx.getArg 2)) 0 onlyFallible
  | `Qed.Lang.qedStmtCase =>
      findEffInStmts? pctx (insertBoundNames bound (collectCasePatIds (extractCasePatAlts (stx.getArg 1)))) (suiteStmts (stx.getArg 3)) 0 onlyFallible
  | `Qed.Lang.suite => findEffInStmts? pctx bound (suiteStmts stx) 0 onlyFallible
  | ``qedStmtLet | ``qedStmtLetMut | ``qedStmtLetElse | ``qedStmtFor | ``qedStmtIf | ``qedStmtMatch =>
      findEffInStmts? pctx bound #[stx] 0 onlyFallible
  | _ => stx.getArgs.findSome? (findEffInStx? pctx bound · onlyFallible)

private partial def findEffInStmts? (pctx : PlanCtx) (bound : Std.HashSet String) (stmts : Array Syntax) (i : Nat) (onlyFallible : Bool := false) : Option SrvEffInfo :=
  if h : i < stmts.size then
    let st := stmts[i]
    let hit? := match st.getKind with
      | ``qedStmtLet =>
          (findEffInStx? pctx bound (st.getArg 4) onlyFallible).orElse fun _ => findEffInStx? pctx bound (st.getArg 5) onlyFallible
      | ``qedStmtLetMut => findEffInStx? pctx bound (st.getArg 5) onlyFallible
      | ``qedStmtLetElse =>
          (findEffInStx? pctx bound (st.getArg 3) onlyFallible).orElse fun _ => findEffInStmts? pctx bound (extractLetElseStmts st) 0 onlyFallible
      | ``qedStmtFor =>
          (findEffInStx? pctx bound (st.getArg 3) onlyFallible).orElse fun _ =>
            findEffInStmts? pctx (insertBoundNames bound (collectLetBinderIds (st.getArg 1))) (suiteStmts (st.getArg 5)) 0 onlyFallible
      | ``qedStmtIf =>
          let (hdrE, patIds) := ifCondParts (st.getArg 1)
          (findEffInStx? pctx bound hdrE onlyFallible).orElse fun _ =>
            (findEffInStmts? pctx (insertBoundNames bound patIds) (suiteStmts (st.getArg 3)) 0 onlyFallible).orElse fun _ =>
              (findEffInStx? pctx bound (st.getArg 4) onlyFallible).orElse fun _ => findEffInStx? pctx bound (st.getArg 5) onlyFallible
      | ``qedStmtMatch =>
          ((st.getArg 1).getSepArgs.findSome? (findEffInStx? pctx bound · onlyFallible)).orElse fun _ =>
            (st.getArg 3).getArgs.findSome? (findEffInStx? pctx bound · onlyFallible)
      | _ => findEffInStx? pctx bound st onlyFallible
    hit?.orElse fun _ => findEffInStmts? pctx (advanceBoundForStmt bound st) stmts (i + 1) onlyFallible
  else none
end

private def stmtIsBranching (st : Syntax) : Bool :=
  let k := st.getKind
  k == ``qedStmtIf || k == ``qedStmtMatch || k == ``qedStmtLetElse

private def stmtHasCatchClause (st : Syntax) : Bool :=
  st.getKind == ``qedStmtLet && (st.getArg 5).getArgs.any (·.getKind == `Qed.Lang.letCatch)

private def stmtIsCompoundPlan (st : Syntax) : Bool :=
  stmtIsBranching st || st.getKind == ``qedStmtFor || st.getKind == ``qedStmtDbTransaction || stmtHasCatchClause st

private def stmtKwLabel (st : Syntax) : String :=
  match st.getKind with
  | ``qedStmtIf => if (matchIfCondLet? (st.getArg 1)).isSome then "if let" else "if"
  | ``qedStmtMatch => "match"
  | ``qedStmtFor => "for" | ``qedStmtLetElse => "let ... else" | ``qedStmtDbTransaction => "transaction"
  | ``qedStmtLet => "let ... catch" | _ => "statement"

private partial def stmtMayFallthroughWith? (stateFields : Array String) (allowLoopExit isMut : Bool) (bound : Std.HashSet String) (st : Syntax) : Option (Syntax × String) :=
  let scanBlock (b : Std.HashSet String) (bs : Array Syntax) :=
    if isMut then findBareStateMutInStmts? stateFields b bs 0 else findFreeVarInStmts? stateFields b bs 0 true
  if stmtAlwaysTerminates allowLoopExit st then none
  else if stmtIsBranching st then
    let (hdrs, suites) := stmtChildSuites st
    let hdrHit? := if isMut then none else hdrs.findSome? (findFreeVarInStx? stateFields bound · true)
    hdrHit?.orElse fun _ =>
      if st.getKind == ``qedStmtLetElse then none
      else suites.findSome? fun (ids, bs) =>
        let b' := insertBoundNames bound ids
        if blockAlwaysTerminates allowLoopExit bs then none
        else if bs.size == 1 && stmtIsBranching bs[0]! then stmtMayFallthroughWith? stateFields allowLoopExit isMut b' bs[0]!
        else scanBlock b' bs
  else scanBlock bound #[st]

private structure StmtPlanInfo where
  (stx : Syntax) (boundBefore : Std.HashSet String) (hasAtomic hasEmit alwaysTerm : Bool)
  (bareState? bareMut? fallthroughState? fallthroughMut? : Option (Syntax × String))
  (eff? fallibleEff? : Option SrvEffInfo)
  deriving Inhabited

@[noinline] private def errAcrossEff {α : Type} (ref : Syntax) (fnName firstField secondField : String) (eff : SrvEffInfo)
    (firstPos : String := "before") (secondPos : String := "after") : LowerM α :=
  let fmtFld (f : String) := if f.isEmpty then "server state (inside `atomic:`)" else s!"state `{f}`"
  match eff.kind with
  | .statefulHelper hName =>
      lowerErr ref <|
        s!"cannot implicitly combine server {fmtFld secondField} with stateful helper `{hName}(...)` in `{fnName}`:\n" ++
        s!"  `{hName}(...)` runs in its own atomic step, so concurrent requests can interleave between `{hName}(...)` and direct accesses to {fmtFld secondField}.\n\n" ++
        s!"Hint: Wrap direct state accesses in explicit `atomic:` blocks so each lock boundary is clear, or move the `{secondField}` logic into `{hName}`."
  | .awaitIo | .dbTx _ =>
      lowerErr ref <|
        s!"cannot implicitly access server state across {eff.label} in `{fnName}`:\n" ++
        s!"  • {fmtFld firstField} is accessed {firstPos} {eff.label}\n" ++
        s!"  • {fmtFld secondField} is also accessed {secondPos} it\n" ++
        s!"  Concurrent requests can modify server state while {eff.label} is running, which can cause a TOCTOU race.\n\n" ++
        s!"Hint: Wrap each critical section in its own `atomic:` block and re-check any state conditions after {eff.label}, or move all state accesses to one side of it."
  | .fallibleLocal | .infallibleLocal =>
      lowerErr ref <|
        s!"cannot implicitly access server state both {firstPos} and {secondPos} {eff.label} in `{fnName}`:\n" ++
        s!"  • {fmtFld firstField} is accessed {firstPos} {eff.label}\n" ++
        s!"  • {fmtFld secondField} is also accessed {secondPos} it\n" ++
        s!"  Server effects cannot execute while holding the server state lock, so this would split into two separate locks.\n\n" ++
        s!"Hint: Move {eff.label} before the first state access (or after the last one) so all state operations run in one atomic section, or wrap each section in explicit `atomic:` blocks."

@[noinline] private def errMutBeforeEff {α : Type} (ref : Syntax) (fnName field : String) (eff : SrvEffInfo) : LowerM α :=
  lowerErr ref <|
    s!"cannot implicitly mutate server state `{field}` before {eff.label} in `{fnName}`:\n" ++
    s!"  state changes must commit before {eff.label} runs and will NOT roll back if it fails.\n\n" ++
    s!"Hint: Move the `{field}` update after {eff.label} (no `atomic:` needed), or wrap the mutation before {eff.label} in an explicit `atomic:` block to make the early commit intentional."

@[noinline] private def errSplitAcrossBranch {α : Type} (ref : Syntax) (fnName kw firstField secondField : String) (eff : SrvEffInfo) (isBefore : Bool) : LowerM α :=
  if isBefore then
    lowerErr ref <|
      s!"cannot implicitly split server state accesses across an `{kw}` block containing {eff.label} in `{fnName}`:\n" ++
      s!"  • state `{firstField}` is accessed before the `{kw}` block\n" ++
      s!"  • state `{secondField}` is also accessed inside the `{kw}` branch\n" ++
      s!"  These accesses cannot share a single lock across an effectful `{kw}` block.\n\n" ++
      s!"Hint: Move the state access inside each terminating branch, or wrap each critical section in explicit `atomic:` blocks."
  else
    lowerErr ref <|
      s!"cannot implicitly split server state accesses across an `{kw}` block containing {eff.label} in `{fnName}`:\n" ++
      s!"  • state `{firstField}` is accessed inside the `{kw}` branch\n" ++
      s!"  • state `{secondField}` is also accessed after the `{kw}` block\n" ++
      s!"  These accesses cannot share a single lock across an effectful `{kw}` block.\n\n" ++
      s!"Hint: Compute a local value inside the `{kw}` and perform all state updates together after it, return from each branch, or wrap each critical section in explicit `atomic:` blocks."

@[noinline] private def errSameStmtMix {α : Type} (ref : Syntax) (fnName field : String) (isMut : Bool) (eff : SrvEffInfo) : LowerM α :=
  if isMut then
    lowerErr ref <|
      s!"cannot mix server state mutation `{field}` and {eff.label} in the same statement in `{fnName}`:\n" ++
      s!"  {eff.label} cannot run while holding the server state lock.\n\n" ++
      s!"Hint: Bind {eff.label} to a local first (e.g. `let v = ...`), then update `{field}` on the next line."
  else
    lowerErr ref <|
      s!"cannot mix server state `{field}` and {eff.label} in the same statement in `{fnName}`:\n" ++
      s!"  {eff.label} cannot run while holding the server state lock.\n\n" ++
      s!"Hint: Read `{field}` into a local on the previous line (e.g. `let v = {field}`), or bind {eff.label} to a local first, so state access and {eff.label} are separate statements."

@[noinline] private def errCondStateWithBranchEff {α : Type} (ref : Syntax) (fnName condDesc field : String) (eff : SrvEffInfo) : LowerM α :=
  lowerErr ref <|
    s!"cannot implicitly read server state `{field}` in {condDesc} when a branch contains {eff.label} in `{fnName}`:\n" ++
    s!"  the condition and branches cannot share a single lock across {eff.label}.\n\n" ++
    s!"Hint: Move the pure state check/update into an `atomic:` block that returns early before {eff.label}, or read `{field}` inside an `atomic:` block first."

private def summarizeBlockStmts (pctx : PlanCtx) (bound0 : Std.HashSet String) (stmts : Array Syntax) : Array StmtPlanInfo :=
  (stmts.foldl (init := (#[], bound0)) fun (acc, b) st =>
    let sf := pctx.ctx.stateFields
    let info : StmtPlanInfo := {
      stx := st, boundBefore := b,
      hasAtomic := stxAny (·.getKind == ``qedStmtAtomic) st,
      hasEmit := stxAny (fun s => (matchSrvEmitStmt? s).isSome) st,
      alwaysTerm := stmtAlwaysTerminates pctx.allowLoopExit st,
      bareState? := findFreeVarInStx? sf b st true,
      bareMut? := findBareStateMutInStmts? sf b #[st] 0,
      fallthroughState? := stmtMayFallthroughWith? sf pctx.allowLoopExit false b st,
      fallthroughMut? := stmtMayFallthroughWith? sf pctx.allowLoopExit true b st,
      eff? := findEffInStx? pctx b st false,
      fallibleEff? := findEffInStx? pctx b st true }
    (acc.push info, advanceBoundForStmt b st)).1

private def firstStateInInfos? (infos : Array StmtPlanInfo) (start : Nat) : Option (Syntax × String) :=
  let rec go (i : Nat) : Option (Syntax × String) :=
    if h : i < infos.size then
      let inf := infos[i]
      if let some bs := inf.bareState? then some bs
      else if inf.hasAtomic then some (inf.stx, "")
      else if let some e := inf.eff? then
        if e.kind matches .statefulHelper _ then some (e.ref, e.label) else go (i + 1)
      else go (i + 1)
    else none
  go start

private def firstFallibleEffInInfos? (infos : Array StmtPlanInfo) (start : Nat) : Option SrvEffInfo :=
  let rec go (i : Nat) : Option SrvEffInfo :=
    if h : i < infos.size then
      if let some e := infos[i].fallibleEff? then some e else go (i + 1)
    else none
  go start

@[noinline] private def planBlockGo : Nat → PlanCtx → Std.HashSet String → Array Syntax → LowerM (Array Syntax)
  | 0, _, _, stmts => return stmts
  | fuel + 1, pctx, bound0, stmts => do
      let infos := summarizeBlockStmts pctx bound0 stmts
      if !infos.any (·.bareState?.isSome) then return stmts
      let fnName := pctx.ctx.fnName; let sf := pctx.ctx.stateFields
      -- Rule B: bare state inside a `for` loop containing an effect
      if let some loopEff := pctx.inLoopWithEff? then
        if let some (ref, fld) := infos.findSome? (·.bareState?) then
          lowerErr ref <|
            s!"cannot implicitly access server state `{fld}` inside a `for` loop containing {loopEff.label} in `{fnName}`:\n" ++
            s!"  each loop iteration crosses {loopEff.label}, so state accesses inside the loop run as separate critical sections and mutations commit before the next iteration.\n\n" ++
            s!"Hint: Wrap the state operations inside the loop in an explicit `atomic:` block, or accumulate values in a `let mut` local and update server state once after the loop."
      -- Rule D: bare state mutation inside `db.transaction:`
      if let some txAlias := pctx.inDbTx? then
        if let some (ref, fld) := infos.findSome? (·.bareMut?) then
          lowerErr ref <|
            s!"cannot implicitly mutate server state `{fld}` inside `{txAlias}.transaction:` in `{fnName}`:\n" ++
            s!"  in-memory server `state` commits immediately and will NOT roll back if `{txAlias}.transaction:` rolls back or fails to commit.\n\n" ++
            s!"Hint: Move the `{fld}` update after `{txAlias}.transaction:` commits (no `atomic:` needed), or wrap it in an explicit `atomic:` block if immediate commit is intentional."
      -- Rule A/B/C/F: scan sequentially for cross-effect, stateful-helper, and same-statement violations
      let planChildBranch (kw : String) (branchEff? : Option SrvEffInfo) (bChild : Std.HashSet String)
          (armStmts : Array Syntax) (priorS? : Option (Syntax × String × Option SrvEffInfo))
          (priorSplit? : Option (String × SrvEffInfo)) (afterState? : Option (Syntax × String))
          (afterFalEff? : Option SrvEffInfo) : LowerM (Array Syntax) := do
        let armTerm := blockAlwaysTerminates pctx.allowLoopExit armStmts
        if !armTerm then
          if let some eff := branchEff? then
            if let some (bRef, bFld) := findFreeVarInStmts? sf bChild armStmts 0 true then
              if let some (_, aFld) := afterState? then
                errSplitAcrossBranch bRef fnName kw bFld aFld eff false
        let childCtx : PlanCtx := { pctx with
          priorState? := priorS?, priorSplitKw? := priorSplit?,
          followingState? := if armTerm then none else afterState?,
          followingFallibleEff? := if armTerm then none else afterFalEff? }
        planBlockGo fuel childCtx bChild armStmts
      let planCompound (inf : StmtPlanInfo) (priorS? : Option (Syntax × String × Option SrvEffInfo))
          (priorSplit? : Option (String × SrvEffInfo)) (afterState? : Option (Syntax × String))
          (afterFalEff? : Option SrvEffInfo) : LowerM Syntax := do
        let st := inf.stx; let b := inf.boundBefore; let k := st.getKind; let kw := stmtKwLabel st
        let upgradePrior (p : Option (Syntax × String × Option SrvEffInfo)) (e? : Option SrvEffInfo) :=
          match p, e? with | some (r, f, none), some e => some (r, f, some e) | p, _ => p
        let checkHdr (hdrs : Array Syntax) (condDesc : String) (branchEff? : Option SrvEffInfo) : LowerM (Option SrvEffInfo) := do
          let hdrEff? := hdrs.findSome? (findEffInStx? pctx b · false)
          if let some hEff := hdrEff? then
            if let some (hRef, hFld) := hdrs.findSome? (findFreeVarInStx? sf b · true) then errSameStmtMix hRef fnName hFld false hEff
          if let some bEff := branchEff? then
            if let some (hRef, hFld) := hdrs.findSome? (findFreeVarInStx? sf b · true) then errCondStateWithBranchEff hRef fnName condDesc hFld bEff
          return hdrEff?
        match k with
        | ``qedStmtIf =>
            let (condStx, patIds) := ifCondParts (st.getArg 1)
            let (bTh, condDesc) := if patIds.isEmpty && (matchIfCondLet? (st.getArg 1)).isNone then (b, "an `if` condition") else (insertBoundNames b patIds, "an `if let` expression")
            let thStmts := suiteStmts (st.getArg 3); let optEl := desugarElifs (st.getArg 4).getArgs (st.getArg 5)
            let branchEff? := (findEffInStmts? pctx bTh thStmts 0 false).orElse fun _ => optEl.bind (findEffInStmts? pctx b · 0 false)
            let condEff? ← checkHdr #[condStx] condDesc branchEff?
            let stmtEff? := condEff?.orElse fun _ => branchEff?
            let childPrior := upgradePrior priorS? condEff?
            let pSplit := if stmtEff?.isSome then priorSplit? else none
            let th' ← planChildBranch kw stmtEff? bTh thStmts childPrior pSplit afterState? afterFalEff?
            let el'? ← match optEl with | none => pure none | some es => some <$> planChildBranch kw stmtEff? b es childPrior pSplit afterState? afterFalEff?
            let i := SourceInfo.fromRef st; let st1 := st.setArg 3 (mkSuiteStx (st.getArg 3) th')
            match el'? with
            | none => return st1
            | some es' => return (st1.setArg 4 (Syntax.node i nullKind #[])).setArg 5 (Syntax.node i nullKind #[Syntax.atom i "else", Syntax.atom i ":", mkSuiteStx st es'])
        | ``qedStmtMatch =>
            let scruts := (st.getArg 1).getSepArgs; let cases := (st.getArg 3).getArgs
            let branchEff? := cases.findSome? fun c =>
              findEffInStmts? pctx (insertBoundNames b (collectCasePatIds (extractCasePatAlts (c.getArg 1)))) (suiteStmts (c.getArg 3)) 0 false
            let scrutEff? ← checkHdr scruts "a `match` scrutinee" branchEff?
            let stmtEff? := scrutEff?.orElse fun _ => branchEff?
            let childPrior := upgradePrior priorS? scrutEff?
            let pSplit := if stmtEff?.isSome then priorSplit? else none
            let cases' ← mapLower cases fun c => do
              let bArm := insertBoundNames b (collectCasePatIds (extractCasePatAlts (c.getArg 1)))
              return c.setArg 3 (mkSuiteStx (c.getArg 3) (← planChildBranch kw stmtEff? bArm (suiteStmts (c.getArg 3)) childPrior pSplit afterState? afterFalEff?))
            return st.setArg 3 (Syntax.node (.fromRef (st.getArg 3)) nullKind cases')
        | ``qedStmtLetElse =>
            let scrutStx := st.getArg 3; let elseStmts := extractLetElseStmts st
            let scrutEff? ← checkHdr #[scrutStx] "a `let ... else` expression" (findEffInStmts? pctx b elseStmts 0 false)
            let else' ← planBlockGo fuel { pctx with priorState? := upgradePrior priorS? scrutEff?, priorSplitKw? := priorSplit?, followingState? := none, followingFallibleEff? := none } b elseStmts
            return st.setArg 5 (mkLetElseTailStx (st.getArg 5) else')
        | ``qedStmtFor =>
            let iterStx := st.getArg 3; let bodyStmts := suiteStmts (st.getArg 5)
            let bBody := insertBoundNames b (collectLetBinderIds (st.getArg 1))
            let bodyEff? := findEffInStmts? pctx bBody bodyStmts 0 false
            if let some iEff := findEffInStx? pctx b iterStx false then
              if let some (iRef, iFld) := findFreeVarInStx? sf b iterStx true then errSameStmtMix iRef fnName iFld false iEff
            if let some bEff := bodyEff? then
              if let some (iRef, iFld) := findFreeVarInStx? sf b iterStx true then
                lowerErr iRef <|
                  s!"cannot implicitly read server state `{iFld}` in a `for` loop iterable whose body contains {bEff.label} in `{fnName}`:\n" ++
                  s!"  server state cannot stay locked across {bEff.label}.\n\n" ++
                  s!"Hint: Snapshot `{iFld}` into a local before the loop (e.g. `let snapshot = {iFld}`) so the snapshot boundary is explicit."
            let loopEff? := bodyEff?.orElse fun _ => findEffInStx? pctx b iterStx false
            let body' ← planBlockGo fuel { pctx with allowLoopExit := true, inLoopWithEff? := loopEff?.orElse fun _ => pctx.inLoopWithEff?, priorState? := none, priorSplitKw? := none, followingState? := none, followingFallibleEff? := none } bBody bodyStmts
            return st.setArg 5 (mkForSuiteStx (st.getArg 5) body')
        | ``qedStmtDbTransaction =>
            let some (_, txAl, txVar?, txStmts) := matchTxStmt? st | return st
            let txEff : SrvEffInfo := ⟨st, .dbTx txAl, s!"`{txAl}.transaction:`"⟩
            let bTx := match txVar? with | some tv => b.insert tv.getId.eraseMacroScopes.toString | none => b
            if let some (tRef, tFld) := findFreeVarInStmts? sf bTx txStmts 0 true then
              if let some (_, aFld) := afterState? then errAcrossEff tRef fnName tFld aFld txEff (firstPos := "inside")
            let tx' ← planBlockGo fuel { pctx with inDbTx? := some txAl, priorState? := upgradePrior priorS? (some txEff), priorSplitKw? := none, followingState? := none, followingFallibleEff? := none } bTx txStmts
            return st.setArg 3 (mkSuiteStx (st.getArg 3) tx')
        | ``qedStmtLet =>
            let rhsStx := st.getArg 4; let clauses := (st.getArg 5).getArgs
            let rhsEff? ← checkHdr #[rhsStx] "a `let ... catch` expression" (findEffInStx? pctx b (st.getArg 5) false)
            let catchPrior := upgradePrior priorS? rhsEff?
            let planCatchSuite (bArm : Std.HashSet String) (cStmts : Array Syntax) : LowerM (Array Syntax) := do
              if !blockAlwaysTerminates pctx.allowLoopExit cStmts then
                if let some (cRef, cFld) := findFreeVarInStmts? sf bArm cStmts 0 true then
                  lowerErr cRef <|
                    s!"cannot implicitly read server state `{cFld}` in a `catch` fallback expression in `{fnName}`:\n" ++
                    s!"  `catch` fallback expressions cannot acquire the server state lock inline.\n\n" ++
                    s!"Hint: Snapshot `{cFld}` into a local before `await` (e.g. `let fallback = {cFld}`), or use a terminating `catch` block with `return` (or an explicit `atomic:` block)."
                return cStmts
              planBlockGo fuel { pctx with priorState? := catchPrior, priorSplitKw? := priorSplit?, followingState? := none, followingFallibleEff? := none } bArm cStmts
            let clauses' ← mapLower clauses fun cl => do
              if cl.getKind != `Qed.Lang.letCatch then return cl
              let cn := cl.getArg 1
              if cn.getKind == `Qed.Lang.catchArms then
                let arms' ← mapLower (cn.getArg 1).getArgs fun c => do
                  let bArm := insertBoundNames b (collectCasePatIds (extractCasePatAlts (c.getArg 1)))
                  return c.setArg 3 (mkSuiteStx (c.getArg 3) (← planCatchSuite bArm (suiteStmts (c.getArg 3))))
                return cl.setArg 1 (cn.setArg 1 (Syntax.node (.fromRef (cn.getArg 1)) nullKind arms'))
              else
                let bArm := if (cn.getArg 0).isIdent then b.insert (cn.getArg 0).getId.eraseMacroScopes.toString else b
                return cl.setArg 1 (cn.setArg 2 (mkSuiteStx (cn.getArg 2) (← planCatchSuite bArm (suiteStmts (cn.getArg 2)))))
            return st.setArg 5 (Syntax.node (.fromRef (st.getArg 5)) nullKind clauses')
        | _ => return st
      let errOutsideExplicitAtomic (ref : Syntax) (fld : String) : LowerM Unit :=
        lowerErr ref <|
          s!"cannot access server state `{fld}` outside an `atomic:` block in `{fnName}`:\n" ++
          s!"  `{fnName}` already uses explicit `atomic:` blocks, so accessing `{fld}` outside `atomic:` would run in a separate lock.\n\n" ++
          s!"Hint: Move this access inside the `atomic:` block so it shares the same lock, or wrap it in its own `atomic:` block if a separate critical section is intended."
      -- Walk sequentially to check Rules A/B/C/D/E/F and rewrite compound statements / guard branches
      let mut rewritten := stmts
      let mut pureBareIndices : Array Nat := #[]
      let mut seenState? : Option (Syntax × String × Bool) := none
      let mut seenEffAfterState? : Option SrvEffInfo := none
      let mut seenPriorEff? : Option SrvEffInfo := pctx.priorState?.bind (·.2.2)
      let mut seenStatefulHelper? : Option SrvEffInfo := none
      let mut unreachable := false
      for idx in [:infos.size] do
        if unreachable then continue
        let inf := infos[idx]!
        let afterState? := (firstStateInInfos? infos (idx + 1)).orElse fun _ => pctx.followingState?
        let afterFalEff? := (firstFallibleEffInInfos? infos (idx + 1)).orElse fun _ => pctx.followingFallibleEff?
        -- Check stateful helper interaction with prior bare state
        if let some eff := inf.eff? then
          if eff.kind matches .statefulHelper _ then
            if let some (sRef, sFld, false) := seenState? then
              errAcrossEff sRef fnName sFld sFld eff
            seenStatefulHelper? := some eff
        -- Check pure bare state against outer priorState?, statefulHelper, or local seenEffAfterState?
        let isPureGuardBranch := inf.eff?.isNone && !inf.hasAtomic && inf.bareState?.isSome &&
          stmtIsBranching inf.stx && inf.fallthroughState?.isNone && seenState?.isNone && pctx.priorState?.isNone && !pctx.hasExplicitAtomic
        if isPureGuardBranch then
          rewritten := rewritten.set! idx (← planCompound inf none none afterState? afterFalEff?)
        else if inf.eff?.isNone && !inf.hasAtomic then
          if let some (cRef, cFld) := inf.bareState? then
            if let some hEff := seenStatefulHelper? then
              errAcrossEff cRef fnName cFld cFld hEff
            if let some (_, pFld, _) := pctx.priorState? then
              if let some pEff := seenPriorEff? then
                let sPos := if pctx.inDbTx?.isSome && (pEff.kind matches .dbTx _) then "inside" else "after"
                errAcrossEff cRef fnName pFld cFld pEff (secondPos := sPos)
              else if let some (kw, kwEff) := pctx.priorSplitKw? then errSplitAcrossBranch cRef fnName kw pFld cFld kwEff true
            if let some eff := seenEffAfterState? then
              if let some (_, pFld, _) := seenState? then errAcrossEff cRef fnName pFld cFld eff
            if let some (mRef, mFld) := inf.fallthroughMut? then
              if let some fEff := afterFalEff? then errMutBeforeEff mRef fnName mFld fEff
            if pctx.hasExplicitAtomic then errOutsideExplicitAtomic cRef cFld
            pureBareIndices := pureBareIndices.push idx
            if seenState?.isNone then
              if let some (fsRef, fsFld) := inf.fallthroughState? then seenState? := some (fsRef, fsFld, false)
        else if inf.eff?.isNone && inf.hasAtomic then
          if let some eff := seenEffAfterState? then
            if let some (pRef, pFld, false) := seenState? then errAcrossEff pRef fnName pFld "" eff
          if let some (bRef, bFld) := inf.bareState? then errOutsideExplicitAtomic bRef bFld
          if seenState?.isNone && !inf.alwaysTerm then seenState? := some (inf.stx, "", true)
        else if let some eff := inf.eff? then
          if stmtIsCompoundPlan inf.stx then
            let childPrior? : Option (Syntax × String × Option SrvEffInfo) :=
              match seenState? with
              | some (r, f, _) => some (r, f, seenEffAfterState?)
              | none => pctx.priorState?.map fun (r, f, _) => (r, f, seenPriorEff?)
            let childSplit? : Option (String × SrvEffInfo) :=
              if seenState?.isSome && seenEffAfterState?.isNone then some (stmtKwLabel inf.stx, eff) else pctx.priorSplitKw?
            rewritten := rewritten.set! idx (← planCompound inf childPrior? childSplit? afterState? afterFalEff?)
            if seenPriorEff?.isNone then seenPriorEff? := some eff
            if seenState?.isSome && seenEffAfterState?.isNone then seenEffAfterState? := some eff
            else if !inf.alwaysTerm && (inf.hasAtomic || (eff.kind matches .statefulHelper _)) then
              if seenState?.isNone then seenState? := some (inf.stx, "", true)
              if seenEffAfterState?.isNone then seenEffAfterState? := some eff
          else if let some (bRef, bFld) := inf.bareState? then
            if eff.kind matches .statefulHelper _ then errAcrossEff bRef fnName bFld bFld eff
            else errSameStmtMix bRef fnName bFld inf.bareMut?.isSome eff
          else
            if seenPriorEff?.isNone then seenPriorEff? := some eff
            if seenState?.isSome && seenEffAfterState?.isNone then seenEffAfterState? := some eff
        if inf.alwaysTerm then unreachable := true
      -- Trailing cross-effect check against outer followingState?
      if !unreachable then
        if let some (sRef, sFld, false) := seenState? then
          if let some eff := seenEffAfterState? then
            if let some (_, fFld) := pctx.followingState? then errAcrossEff sRef fnName sFld fFld eff
      if pureBareIndices.isEmpty then return rewritten
      let firstIdx := pureBareIndices[0]!; let lastIdx := pureBareIndices[pureBareIndices.size - 1]!
      let anyMut := pureBareIndices.any fun i => infos[i]!.bareMut?.isSome
      let rec findSegStart : Nat → Nat → Nat
        | 0, best => best
        | j + 1, best =>
            let prev := infos[j]!
            if prev.eff?.isSome || prev.hasAtomic then best
            else findSegStart j (if prev.hasEmit then j else best)
      let rec findNextBarrier (k : Nat) : Nat :=
        if h : k < infos.size then
          let inf := infos[k]
          if inf.eff?.isSome || inf.hasAtomic then k else findNextBarrier (k + 1)
        else infos.size
      termination_by infos.size - k
      let segStart := findSegStart firstIdx firstIdx
      let nextEffIdx := findNextBarrier (lastIdx + 1)
      let segEnd :=
        if nextEffIdx == infos.size then infos.size - 1
        else if anyMut then nextEffIdx - 1
        else lastIdx
      let wrapped := mkInferredAtomicStx rewritten[segStart]! (rewritten.extract segStart (segEnd + 1))
      return (rewritten.extract 0 segStart).push wrapped ++ rewritten.extract (segEnd + 1) rewritten.size

@[noinline] private def planAsyncAtomicStmts (ctx : LowerCtx) (stmts : Array Syntax) : LowerM (Array Syntax) := do
  if ctx.stateFields.isEmpty then return stmts
  let pctx : PlanCtx := {
    env := ← getEnv, currNs := ← getCurrNamespace, openDecls := ← getOpenDecls, ctx,
    allowLoopExit := ctx.loopMuts?.isSome, hasExplicitAtomic := blockHasAtomic stmts }
  let bound0 : Std.HashSet String := ctx.locals.foldl (·.insert ·) {}
  planBlockGo 256 pctx bound0 stmts

@[noinline] private def lowerBlockGo (qctx : PureQuotCtx) : Nat → BlockMode → LowerCtx → Array Syntax → LowerM Term
  | 0, _, ctx, stmts => lowerErr (stmts[0]?.getD Syntax.missing) s!"server function `{ctx.fnName}` body nesting/length limit exceeded"
  | fuel + 1, mode, ctx, stmts => do
      if stmts.isEmpty then return ← mkEmptyLeaf qctx mode ctx
      let (isPure, isInf, stmt, rest) := (mode matches .pure .., mode matches .infallibleAsync, stmts[0]!, stmts.extract 1 stmts.size)
      let k := stmt.getKind
      let bCtx := if isInf then ctx else { ctx with stateRule := if ctx.stateFields.isEmpty then .statelessServer else match mode with | .pure _ _ sCur => .pureStep sCur (pureOvs ctx) | _ => .forbidAsyncOutsideAtomic, allowAwait := !isPure }
      let recSame := lowerBlockGo qctx fuel mode
      let recWithState (c : LowerCtx) (s : Ident) := lowerBlockGo qctx fuel (match mode with | .pure ak s₀ _ => .pure ak s₀ s | other => other) c
      match k with
      | ``qedStmtPass => recSame bCtx rest
      | ``qedStmtBreak =>
          let some lm := bCtx.loopMuts? | lowerErr stmt "`break` can only be used inside a `for` loop"
          return qctx.runPure (wrapLoopStep isPure lm ``Qed.QedLoopStep.breakLoop)
      | ``qedStmtContinue =>
          let some _ := bCtx.loopMuts? | lowerErr stmt "`continue` can only be used inside a `for` loop"
          mkEmptyLeaf qctx mode bCtx
      | ``qedStmtLetMut =>
          let lId : Ident := ⟨stmt.getArg 2⟩; let nm := lId.getId.eraseMacroScopes
          if bCtx.mutLocals.any (·.getId.eraseMacroScopes == nm) then lowerErr lId s!"mutable variable `{nm}` is already declared in this scope; update it with `{nm} = ...`"
          let (rhsTerm, steps) ← lowerValHoist qctx bCtx (stmt.getArg 5)
          let checkedRhs := if steps.isEmpty then qctx.runPure `(srvRejectUnhandledErr($rhsTerm)) else rhsTerm
          let cont ← recSame { bCtx with locals := bCtx.locals.push nm.toString, mutLocals := bCtx.mutLocals.push lId } rest
          wrapHoists qctx mode bCtx steps (qctx.runPure <| match ← lowerOptTypeNode (stmt.getArg 3) with | some lTy => `(let $lId:ident : $lTy := $checkedRhs; $cont) | none => `(let $lId:ident := $checkedRhs; $cont))
      | ``qedStmtReturn => lowerReturn qctx mode bCtx stmt
      | ``qedStmtLet => lowerLetCore qctx mode bCtx stmt rest recSame
      | ``qedStmtLetElse =>
          let patStx := stmt.getArg 1; let patTerm ← liftLowerMacro (lowerQedPat patStx)
          let (scrutTerm, steps) ← lowerValHoist qctx bCtx (stmt.getArg 3); let elseStmts := extractLetElseStmts stmt
          unless blockAlwaysTerminates bCtx.loopMuts?.isSome elseStmts do lowerErr stmt (if bCtx.loopMuts?.isSome then "guard `let ... = ... else` branch must `return`, `break`, or `continue` on all paths" else "guard `let ... = ... else` branch must `return` on all paths")
          let hMatch ← freshIdent "_srvM"; let thenT ← recSame (pushPatLocals bCtx (collectQedPatIds patStx)) rest; let elseT ← recSame bCtx elseStmts
          wrapHoists qctx mode bCtx steps (qctx.runPure `(match $hMatch:ident : $scrutTerm:term with | $patTerm => $thenT | _ => $elseT))
      | ``qedStmtIf =>
          match matchIfCondLet? (stmt.getArg 1) with
          | some (patStx, scrutStx) =>
              let patTerm ← liftLowerMacro (lowerQedPat patStx)
              let (scrutTerm, steps) ← lowerValHoist qctx bCtx scrutStx; let hMatch ← freshIdent "_srvM"
              wrapHoists qctx mode bCtx steps (← lowerBranch qctx mode bCtx rest (suiteStmts (stmt.getArg 3)) (pushPatLocals bCtx (collectQedPatIds patStx)) (desugarElifs (stmt.getArg 4).getArgs (stmt.getArg 5)) false (fun t e => `(match $hMatch:ident : $scrutTerm:term with | $patTerm => $t | _ => $e)) recSame recWithState)
          | none =>
              let (condTerm, steps) ← lowerValHoist qctx bCtx (stmt.getArg 1) .propGuard; let hGuard ← freshIdent "_srvG"
              wrapHoists qctx mode bCtx steps (← lowerBranch qctx mode bCtx rest (suiteStmts (stmt.getArg 3)) bCtx (desugarElifs (stmt.getArg 4).getArgs (stmt.getArg 5)) isPure (fun t e => `(if $hGuard:ident : $condTerm then $t else $e)) recSame recWithState)
      | ``qedStmtMatch => let (matchT, allSteps) ← lowerMatchScrutineesAndAlts qctx bCtx stmt rest recSame; wrapHoists qctx mode bCtx allSteps matchT
      | ``qedStmtFor => lowerSrvForFoldCore qctx mode bCtx stmt rest recSame
      | ``qedStmtAssign | ``qedStmtExpr => lowerAssignOrExprStmt qctx mode bCtx stmt rest recSame
      | ``qedStmtDbTransaction =>
          if isInf then lowerErr stmt s!"unsupported statement `{stxSnippet stmt}` in infallible async function `{ctx.fnName}`"
          if isPure then lowerErr stmt "cannot start a database `transaction` inside an `atomic:` block; run database transactions outside `atomic:`"
          let some (aliasRef, aliasName, txVar?, txStmts) := matchTxStmt? stmt | unreachable!
          lowerTxStmt qctx bCtx stmt aliasRef aliasName txVar? txStmts rest recSame
      | ``qedStmtAtomic | `Qed.Server.inferredAtomic =>
          let isInferred := k == `Qed.Server.inferredAtomic
          match mode with
          | .pure ak .. => lowerErr stmt (if ak != .sync then "nested `atomic` blocks are forbidden" else if ctx.stateFields.isEmpty then "`atomic` is only valid in a `server` with `state` declarations" else s!"redundant `atomic` block: `{ctx.fnName}` has no `await` calls, so it already executes atomically")
          | .async stateTyTerm? =>
              let childKind : AtomicKind := if isInferred then .inferred else .explicit
              lowerAtomicStmt qctx bCtx stateTyTerm? stmt isInferred rest (fun c s0 s st => lowerBlockGo qctx fuel (.pure childKind s0 s) c st) recSame
          | .infallibleAsync => lowerErr stmt s!"unsupported statement `{stxSnippet stmt}` in infallible async function `{ctx.fnName}`"
      | `Qed.Server.atomicExport =>
          let .pure _ _ sCur := mode | unreachable!
          let expTerm : Term := ⟨stmt.getArg 0⟩
          return qctx.runPure do
            let payload ← if bCtx.wrapReturnSumInl then Db.mkAppC ``Sum.inr #[expTerm] else pure expTerm
            mkPureLeaf bCtx (← materializeState sCur (pureOvs ctx)) (← Db.mkOptTerm (some (← Db.mkAppC ``Except.ok #[payload])))
      | _ => let sn := stxSnippet stmt; lowerErr stmt s!"unsupported statement{if sn.isEmpty then s!"({k})" else s!" `{sn}`"} in {if isPure then "server" else if isInf then "infallible async" else "async server"} function `{ctx.fnName}`"

@[noinline] private def lowerBlock (mode : BlockMode) (ctx : LowerCtx) (stmts : Array Syntax) : LowerM Term := do
  lowerBlockGo (← liftM Lang.getPureQuotCtxCmd) 10000 mode ctx stmts

@[noinline] def lowerPureBlock (ctx : LowerCtx) (inAtomic : Bool) (s₀ sCur : Ident) (stmts : Array Syntax) : LowerM Term :=
  lowerBlock (.pure (if inAtomic then .explicit else .sync) s₀ sCur) ctx stmts
@[noinline] def lowerAsyncBlock (ctx : LowerCtx) (stateTyTerm? : Option Term) (stmts : Array Syntax) : LowerM Term := do
  let planned ← if stateTyTerm?.isSome then planAsyncAtomicStmts ctx stmts else pure stmts
  lowerBlock (.async stateTyTerm?) ctx planned
@[noinline] def lowerInfallibleAsyncBlock (ctx : LowerCtx) (stmts : Array Syntax) : LowerM Term := lowerBlock .infallibleAsync ctx stmts

end BlockLowering
end Qed.Server

end
