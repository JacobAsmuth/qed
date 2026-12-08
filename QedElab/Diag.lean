module
public import Lean.Elab.Command
public import Lean.Elab.Term
public import Lean.Elab.Tactic.Basic
public import Lean.Parser.Extension
public import Lean.Meta.Transform
public import Lean.PrettyPrinter

public section

namespace Qed.Diag

/-! ## Edit Distance & "Did You Mean?" Suggestions -/

def editDistance (a b : String) : Nat := Id.run do
  let xs := a.toLower.toList.toArray; let ys := b.toLower.toList.toArray
  let mut prev := Array.range (ys.size + 1)
  for i in [0:xs.size] do
    let mut curr := (Array.replicate (ys.size + 1) 0).set! 0 (i + 1)
    for j in [0:ys.size] do
      curr := curr.set! (j + 1) (min (prev[j + 1]! + 1) (min (curr[j]! + 1) (prev[j]! + if xs[i]! == ys[j]! then 0 else 1)))
    prev := curr
  return prev[ys.size]!

def suggestClosest (needle : String) (candidates : List String) : Option String :=
  if needle.isEmpty then none else
    let maxDist := if needle.length <= 3 then 1 else if needle.length <= 7 then 2 else 3
    let byDist := (candidates.foldl (init := none) fun (best : Option (Nat × String)) cand =>
      if cand == needle then best else
        let d := editDistance needle cand
        if d <= maxDist && best.all (d < ·.1) then some (d, cand) else best).map (·.2)
    match byDist with
    | some c => some c
    | none =>
      if needle.length < 3 then none else
        let lo := needle.toLower
        match candidates.filter fun cand => cand != needle && cand.toLower.startsWith lo with
        | [single] => some single
        | _ => none

def didYouMean (needle : String) (candidates : List String) : String :=
  (suggestClosest needle candidates).elim "" (s!" (did you mean `{·}`?)")

/-! ## Qed-Native ASCII Formatting for Proof Obligations -/

private def stripMacroDaggersLoop (skip : Bool) : List Char → List Char
  | [] => [] | '✝' :: r => stripMacroDaggersLoop true r
  | c :: r => if skip && (c.isDigit || "⁰¹²³⁴⁵⁶⁷⁸⁹".contains c) then stripMacroDaggersLoop true r else c :: stripMacroDaggersLoop false r

def stripStatePrefixes (s : String) (prefixes : List String := []) : String := Id.run do
  let allPfx := (["_qed_s", "_s0", "_s1", "_s"] ++ prefixes).filter (!·.isEmpty) |>.map (·.toList.toArray)
  let cs := s.toList.toArray; let n := cs.size; let mut out : Array Char := #[]; let mut i : Nat := 0
  for _ in [0:n] do
    if i >= n then break
    let prevIdent := i > 0 && (cs[i - 1]!.isAlphanum || cs[i - 1]! == '_' || cs[i - 1]! == '\'')
    let hit := if prevIdent then none else allPfx.find? fun p =>
      i + p.size + 1 < n && cs[i + p.size]! == '.' && (cs[i + p.size + 1]!.isAlpha || cs[i + p.size + 1]! == '_') && cs.extract i (i + p.size) == p
    match hit with | some p => i := i + p.size + 1 | none => out := out.push cs[i]!; i := i + 1
  return String.ofList out.toList

private def rewriteNotEqAtom (chunk : String) : String :=
  let t := chunk.trimAscii.toString
  let inner? := if t.startsWith "¬(" && t.endsWith ")" then some (String.ofList (t.toList.drop 2).dropLast).trimAscii.toString
    else if t.startsWith "¬" && !t.startsWith "¬(" then some (String.ofList (t.toList.drop 1)).trimAscii.toString else none
  match inner? with
  | some inner => if (inner.splitOn " = ").length == 2 && !inner.toList.any ("∧∨→".contains ·) then inner.replace " = " " != " else chunk
  | none => chunk

private def asciiReplacements : Array (String × String) := #[
  (" ≤ ", " <= "), (" ≥ ", " >= "), (" ≠ ", " != "), (" ∧ ", " and "), (" ∨ ", " or "), (" → ", " -> "), (" ↔ ", " <-> "),
  (" ^ ", " ** "), (" &&& ", " & "), (" ||| ", " | "), (" ^^^ ", " ^ "), (" <<< ", " << "), (" >>> ", " >> "), ("~~~", "~"),
  ("≤", "<="), ("≥", ">="), ("≠", "!="), ("¬(", "not ("), ("¬", "not "), ("∀ ", "all "), ("∃ ", "any ")]

def toQedAscii (raw : String) (stripPrefixes : List String := []) : String :=
  let collapsed := String.intercalate " " (((String.ofList (stripMacroDaggersLoop false raw.toList)).split Char.isWhitespace).toList.filterMap fun sl => if sl.isEmpty then none else some sl.toString)
  let s := ([" ∨ ", " ∧ ", " → "].foldr (fun sep f t => String.intercalate sep ((t.splitOn sep).map f)) rewriteNotEqAtom) (stripStatePrefixes collapsed stripPrefixes)
  (asciiReplacements.foldl (fun acc (a, b) => acc.replace a b) s).trimAscii.toString

/-! ## Case Tag Formatting -/

private def isSplitSuffix (s : String) : Bool :=
  ["pos", "neg", "inl", "inr", "isTrue", "isFalse", "intro", "mk", "left", "right",
   "some", "none", "ok", "err", "failed", "loading", "idle"].contains s || s.startsWith "h_" || s.startsWith "case" || s.all Char.isDigit

def rootCaseTag (tag : Lean.Name) : String :=
  let parts := match tag.components.map (·.toString) with | "step" :: rest => rest | other => other
  String.intercalate "." (match parts with | [] => [] | first :: rest => first :: rest.takeWhile (!isSplitSuffix ·))

private def caseTagPrefixes : Array (String × (String → String)) := #[
  ("_query_", (s!"query `{·}`")), ("_wsJoin_", (s!"subscribe `{·}` (`onJoin`)")), ("_wsMsg_", (s!"subscribe `{·}` (`onMessage`)")),
  ("_wsStatus_", (s!"subscribe `{·}` (`onStatus`)")), ("_specRollback_", fun _ => "`rollback` branch"), ("_specConfirm_", fun _ => "`onConfirm` branch"),
  ("_specCont_", fun _ => "speculative `predict` update"), ("_specPre_", fun _ => "before speculative `await`"), ("_specRes_", fun _ => "speculative resolution"),
  ("_cont_", fun _ => "continuation after `await`"), ("_form_reset_", fun _ => "form `reset`"), ("_sub_", fun _ => "child component update"), ("_inline", fun _ => "inline JSX handler"), ("set_", (s!"handler updating `{·}`"))]

def formatCaseTag (tag : Lean.Name) : String :=
  match rootCaseTag tag with
  | "" | "_" | "anonymous" => "this branch" | "init" => "initial state" | "_onRoute" => "route change"
  | raw => match caseTagPrefixes.find? (raw.startsWith ·.1) with | some (pfx, fmt) => fmt (raw.drop pfx.length).toString | none => s!"action `{raw}`"

/-! ## MetaM Expression Cleaner & Pretty-Printer -/

private def cleanQedUnwrapTable : Array (Lean.Name × Nat × Nat) := #[
  (`Qed.Lang.QedVal.val, 4, 3), (`Qed.Field.val, 3, 2), (`Qed.Ensured.val, 3, 2), (`Qed.Server.SrvIdx.toNat, 3, 2),
  (`Qed.Server.SrvLiftOpt.liftOpt, 4, 3), (`Qed.Lang.QedSeqLit.ofList, 4, 3), (``id, 2, 1)]

section MetaHelpers
open Lean Meta Elab Tactic Command

def cleanQedExpr (e : Expr) : MetaM Expr := do
  Meta.transform (← instantiateMVars e) (pre := fun sub => do
    if let .proj nm 0 inner := sub then return if nm == `Qed.Field || nm == `Qed.Ensured then .visit inner else .continue
    if let some c := sub.getAppFn.constName? then
      let args := sub.getAppArgs
      if let some (_, _, idx) := cleanQedUnwrapTable.find? fun (nm, ar, _) => nm == c && args.size == ar then return .visit args[idx]!
    return .continue)

def modRootOf (env : Environment) (n : Name) (fallback : Name := .anonymous) : Name :=
  ((env.getModuleIdxFor? n).map (env.header.moduleNames.getD ·.toNat fallback)).getD fallback |>.getRoot
def isToolchainRoot (root : Name) (includeQed : Bool := false) : Bool :=
  root == `Init || root == `Std || root == `Lean || root == `Lake || (includeQed && (root == `Qed || root == `QedElab))
def isUserOrUiDef (env : Environment) (n : Name) : Bool :=
  !isToolchainRoot (modRootOf env n n) (includeQed := true) || (`Qed.Ui).isPrefixOf n
@[inline] def nameHasDotLeaf (n : Name) (leaf : String) : Bool :=
  n.casesOn false (fun p s => !p.isAnonymous && s == leaf) (fun _ _ => false)
partial def nameHasSegmentPrefix (n : Name) (pfx : String) : Bool :=
  n.casesOn false (fun p s => (!p.isAnonymous && s.startsWith pfx) || nameHasSegmentPrefix p pfx) (fun p _ => nameHasSegmentPrefix p pfx)
def ppQedExpr (e : Expr) (stripPrefixes : List String := []) : MetaM String := do
  return toQedAscii (← Meta.ppExpr (← cleanQedExpr e)).pretty stripPrefixes

def mkNameMapExt {α : Type} [Inhabited α] (keyOf : α → Name) (name : Name := by exact decl_name%) : IO (SimplePersistentEnvExtension α (NameMap α)) :=
  registerSimplePersistentEnvExtension {
    name
    addImportedFn := fun arrs => arrs.foldl (fun acc arr => arr.foldl (fun m i => m.insert (keyOf i) i) acc) {}
    addEntryFn := fun m i => m.insert (keyOf i) i
  }

def lookupNameMap? {α : Type} (reg : NameMap α) (env : Environment) (currNs : Name) (openDecls : List OpenDecl)
    (ref : Name) (probeSuffix? : Option Name := none) : Option α :=
  let clean := ref.eraseMacroScopes
  (reg.find? (currNs ++ clean)).orElse fun _ => (reg.find? clean).orElse fun _ =>
    (openDecls.findSome? fun | .simple ns _ => reg.find? (ns ++ clean) | .explicit id d => if id == clean then reg.find? d else none).orElse fun _ =>
      (ResolveName.resolveGlobalName env {} currNs openDecls (probeSuffix?.elim clean (clean ++ ·))).findSome? fun (full, _) =>
        reg.find? (if probeSuffix?.isSome then full.getPrefix else full)

def lookupNameMapExt? {α : Type} [Inhabited α] (ext : SimplePersistentEnvExtension α (NameMap α))
    (env : Environment) (currNs : Name) (openDecls : List OpenDecl) (ref : Name) (probeSuffix? : Option Name := none) : Option α :=
  lookupNameMap? (ext.getState env) env currNs openDecls ref probeSuffix?

def snapshotTreeHasErrors : Nat → Language.SnapshotTree → Bool
  | 0, tree => tree.element.diagnostics.msgLog.hasErrors
  | fuel + 1, tree => tree.element.diagnostics.msgLog.hasErrors || tree.children.any (snapshotTreeHasErrors fuel ·.get)

/-- Check whether any `SnapshotTask` added since `priorTasks` recorded an error. -/
def hasNewSnapshotErrors (tasks : Array (Language.SnapshotTask Language.SnapshotTree)) (priorTasks : Nat) : Bool :=
  let rec go (i : Nat) : Bool :=
    if h : i < tasks.size then
      if snapshotTreeHasErrors 64 tasks[i].get then true else go (i + 1)
    else false
  go priorTasks

/-- Synchronously drain `SnapshotTask`s added since `priorTasks`, folding their diagnostics into
    `Command.State.messages` and dropping the tasks so rolled-back environments are not pinned in memory. -/
@[noinline] def drainSnapshotTasks (priorTasks : Nat) : CommandElabM Unit := do
  let st ← get
  if st.snapshotTasks.size <= priorTasks then return
  let rec collect (i : Nat) (acc : MessageLog) : MessageLog :=
    if h : i < st.snapshotTasks.size then
      let acc' := st.snapshotTasks[i].get.getAll.foldl (· ++ ·.diagnostics.msgLog) acc
      collect (i + 1) acc'
    else acc
  let drained := collect priorTasks .empty
  modify fun s => { s with messages := s.messages ++ drained, snapshotTasks := s.snapshotTasks.extract 0 priorTasks }

@[inline] def msgLogSize (log : MessageLog) : Nat := log.unreported.size
@[inline] def msgLogMark (log : MessageLog) : Nat × Nat := (log.reported.size, log.unreported.size)

private partial def sliceAnySev (arr : PersistentArray Message) (stop : Nat) (sev : MessageSeverity) (i : Nat) : Bool :=
  if i < stop then if arr[i]!.severity == sev then true else sliceAnySev arr stop sev (i + 1) else false

def hasSliceErr (arr : PersistentArray Message) (lo hi : Nat) : Bool :=
  sliceAnySev arr (min hi arr.size) .error lo

def hasNewLogErrors (log : MessageLog) (priorRep priorUnrep : Nat) : Bool :=
  hasSliceErr log.reported priorRep log.reported.size || hasSliceErr log.unreported priorUnrep log.unreported.size

private partial def countLogErrGo (arr : PersistentArray Message) (n i acc : Nat) : Nat :=
  if i < n then countLogErrGo arr n (i + 1) (if arr[i]!.severity == .error then acc + 1 else acc) else acc

def countLogErrors (log : MessageLog) : Nat :=
  countLogErrGo log.unreported log.unreported.size 0 0

private partial def filterNewWarnGo (src : PersistentArray Message) (n priorSize i : Nat) (acc : PersistentArray Message) : PersistentArray Message :=
  if acc.size > priorSize && i == priorSize then filterNewWarnGo src n priorSize i acc.pop
  else if i < n then
    let m := src[i]!
    filterNewWarnGo src n priorSize (i + 1) (if m.severity != .warning then acc.push m else acc)
  else acc

def filterNewWarnings (arr : PersistentArray Message) (priorSize : Nat) : PersistentArray Message :=
  let n := arr.size
  if !sliceAnySev arr n .warning priorSize then arr
  else filterNewWarnGo arr n priorSize priorSize arr

def throwUnsolvedGoals (header : MessageData) (footer : MessageData := m!"") (ref? : Option Syntax := none)
    (stripPrefixes : List String := []) (bulletPrefix : String := "  • must satisfy:  ")
    (formatGoal? : Option (MVarId → MetaM (Option String)) := none) (maxShown? : Option Nat := none)
    (moreLabel : String := "failing branch(es)") (goals? : Option (List MVarId) := none) : TacticM Unit := do
  let goals ← goals?.elim getUnsolvedGoals pure
  if goals.isEmpty then return
  let fmtGoal := formatGoal?.getD fun g => do return some s!"{bulletPrefix}{← g.withContext (ppQedExpr (← instantiateMVars (← g.getType)) stripPrefixes)}"
  let mut lines : Array String := #[]
  for g in goals do if let some line ← fmtGoal g then if !lines.contains line then lines := lines.push line
  let (shown, extra) := match maxShown? with
    | some k => (lines.extract 0 (min lines.size k), if lines.size > k then s!"\n  • (+ {lines.size - k} more {moreLabel})" else "")
    | none => (lines, "")
  let fullMsg := m!"{header}{if shown.isEmpty then m!"" else m!"\n{String.intercalate "\n" shown.toList}{extra}"}{footer}"
  match ref? with | some ref => throwErrorAt ref fullMsg | none => throwError fullMsg

private def isInternalErrMsg (includeTacticFail : Bool := true) (s : String) : Bool :=
  if s.startsWith "Internal prover error while " || s.startsWith "Internal elaboration error in " then false
  else if s.contains "\n\nHint:" && !s.contains "Additional diagnostic information" then false
  else
    s.contains "maximum recursion depth" || s.contains "maximum number of heartbeats" ||
    s.contains "deterministic) timeout" || s.contains "deterministic timeout" ||
    s.contains "unknown free variable" || s.contains "unknown metavariable" ||
    s.contains "deep recursion" || s.contains "PANIC" ||
    (includeTacticFail && (s.contains "Tactic '" || s.contains "Tactic `" || s.contains "tactic '" || s.contains "tactic `") && s.contains "failed")

private def conciseInternalErr (raw : String) : String :=
  let lines := (raw.splitOn "\n").filterMap fun l =>
    let t := l.trimAscii.toString
    if t.isEmpty || t.startsWith "use `set_option" || t.startsWith "Note: Use `set_option" || t.startsWith "Hint: Additional diagnostic information" then none else some t
  let joined := String.intercalate " " lines
  if joined.length > 260 then (joined.take 260).toString ++ "..." else joined

private def isSynthSimpDef (cmd : TSyntax `command) : Bool :=
  (cmd.raw.find? (·.getKind == ``Lean.Parser.Command.definition)).isSome &&
  (cmd.raw.find? (·.getKind == ``Lean.Parser.Attr.simp)).isSome

private def internalErrHint (raw : String) (synthSimpDef : Bool := false) : String :=
  if raw.contains "maximum recursion depth" then
    "A simplifier rewrite or definition unfolding looped inside Qed's automatic prover (not a `maxRecDepth` setting issue). Try simplifying the expression/helper, adding an explicit `prove:` block, or filing a Qed bug with this message."
  else if raw.contains "maximum number of heartbeats" || raw.contains "deterministic) timeout" || raw.contains "deterministic timeout" then
    if synthSimpDef then
      "Synthesized `@[simp] def` triggers `getEqnsFor?` equation generation, which can time out on `match`/`if` bodies. Register delta unfolding via `Qed.Verify.Core.addSimpToUnfold` (`SimpEntry.toUnfold`) instead."
    else
      "Automatic verification timed out (heartbeat budget exceeded). Try splitting complex logic into smaller helpers or adding an explicit `prove:` block."
  else if raw.contains "unknown free variable" then
    "An internal elaborator variable escaped its local scope (likely a Qed compiler bug). Please report a minimal repro with this message."
  else
    "An unexpected internal prover error occurred. Try simplifying the expression, adding an explicit `prove:` block, or reporting a minimal repro."

private def formatGoalSummary? (goals : List MVarId) (stripPrefixes : List String := []) : MetaM (Option String) := do
  let some g := goals.head? | return none
  try
    let ty ← g.withContext (instantiateMVars (← g.getType))
    let headStr := match ty.getAppFn.constName? with | some c => s!" (head `{c}`)" | none => ""
    let pp ← g.withContext (ppQedExpr ty stripPrefixes)
    let trimmed := if pp.length > 180 then (pp.take 180).toString ++ "..." else pp
    return some s!"{trimmed}{headStr}"
  catch _ => return none

/-- Wrap unexpected internal Lean/prover exceptions (`maxRecDepth`, timeouts, leaked fvars, raw tactic
    crashes) with Qed construct, stage, current goal head, and actionable guidance, while letting
    already-formatted Qed diagnostics and internal control exceptions pass through untouched. -/
@[noinline, nospecialize] def withInternalProverDiag {α : Type} (what stage : String)
    (ref? : Option Syntax := none) (stripPrefixes : List String := []) (k : TacticM α) : TacticM α :=
  tryCatchRuntimeEx k fun ex => do
    match ex with
    | .internal .. => throw ex
    | .error errRef msg =>
      let raw ← msg.toString
      if !ex.isRuntime && !isInternalErrMsg true raw then throw ex
      if raw.startsWith "Internal prover error while " || raw.startsWith "Internal elaboration error in " then throw ex
      let goalLine ← Core.withCurrHeartbeats do
        match ← formatGoalSummary? (← getGoals) stripPrefixes with
        | some gs => pure s!"\n  • current goal: {gs}"
        | none => pure ""
      let tgtRef := match ref? with
        | some r => if r.getPos?.isSome then r else errRef
        | none => errRef
      throwErrorAt tgtRef m!"Internal prover error while {what} (stage: {stage}):\n  • underlying error: {conciseInternalErr raw}{goalLine}\n\nHint: {internalErrHint raw}"

private partial def annotateInternalMsgsGo (n : Nat) (what : String) (fbPos? fbEndPos? : Option String.Pos.Raw)
    (fm : FileMap) (synthSimpDef : Bool) (i : Nat) (out : PersistentArray Message) : IO (PersistentArray Message) := do
  if i >= n then return out
  let m := out[i]!
  let out' ← if m.severity == .error then do
      let raw ← m.data.toString
      if isInternalErrMsg false raw then
        let (pos, endPos) := if m.pos == { line := 1, column := 0 } then
            match fbPos? with | some fp => (fm.toPosition fp, fbEndPos?.map fm.toPosition) | none => (m.pos, m.endPos)
          else (m.pos, m.endPos)
        pure (out.set i { m with pos, endPos, data := m!"Internal elaboration error in {what}:\n  • underlying error: {conciseInternalErr raw}\n\nHint: {internalErrHint raw synthSimpDef}" })
      else pure out
    else pure out
  annotateInternalMsgsGo n what fbPos? fbEndPos? fm synthSimpDef (i + 1) out'

private def annotateInternalMsgs (arr : PersistentArray Message) (lo : Nat) (what : String)
    (fbPos? fbEndPos? : Option String.Pos.Raw) (fm : FileMap) (synthSimpDef : Bool) : IO (PersistentArray Message) :=
  if !hasSliceErr arr lo arr.size then pure arr
  else annotateInternalMsgsGo arr.size what fbPos? fbEndPos? fm synthSimpDef lo arr

private partial def annotateSnapshotTree (what : String) (fbPos? fbEndPos? : Option String.Pos.Raw)
    (fm : FileMap) (synthSimpDef : Bool) (tree : Language.SnapshotTree) : BaseIO Language.SnapshotTree := do
  let log := tree.element.diagnostics.msgLog
  let diags' ← if !log.hasErrors then pure tree.element.diagnostics else do
    let rep' := (← (annotateInternalMsgs log.reported 0 what fbPos? fbEndPos? fm synthSimpDef).toBaseIO).toOption.getD log.reported
    let unrep' := (← (annotateInternalMsgs log.unreported 0 what fbPos? fbEndPos? fm synthSimpDef).toBaseIO).toOption.getD log.unreported
    Language.Snapshot.Diagnostics.ofMessageLog { log with reported := rep', unreported := unrep' }
  let children' ← tree.children.mapM fun ct =>
    ct.bindIO (cancelTk? := ct.cancelTk?) fun child => do
      let c' ← annotateSnapshotTree what fbPos? fbEndPos? fm synthSimpDef child
      pure (Language.SnapshotTask.finished ct.stx? c')
  return { element := { tree.element with diagnostics := diags' }, children := children' }

/-- Elaborate a synthesized command under `ref`, wrapping any raw Lean internal errors logged or
    thrown during elaboration (both sync and `Elab.async` snapshot tasks) with `what` context
    while leaving normal user diagnostics untouched. -/
@[noinline] def elabCmdWithContext (ref : Syntax) (what : String) (cmd : TSyntax `command) : CommandElabM Unit := do
  let st0 ← get
  let ((priorRep, priorUnrep), priorTasks) := (msgLogMark st0.messages, st0.snapshotTasks.size)
  try
    withRef ref (elabCommand cmd)
  catch ex =>
    match ex with
    | .internal .. => throw ex
    | .error errRef msg =>
      let raw ← msg.toString
      if !ex.isRuntime && !isInternalErrMsg false raw then throw ex
      let tgtRef := if ref.getPos?.isSome then ref else errRef
      throwErrorAt tgtRef m!"Internal elaboration error in {what}:\n  • underlying error: {conciseInternalErr raw}\n\nHint: {internalErrHint raw (isSynthSimpDef cmd)}"
  let st1 ← get
  let (log, tasks) := (st1.messages, st1.snapshotTasks)
  let hasSyncErr := hasNewLogErrors log priorRep priorUnrep
  let hasNewTasks := tasks.size > priorTasks
  if hasSyncErr || hasNewTasks then
    let fm ← getFileMap
    let (fbPos?, fbEndPos?) := (ref.getPos?, ref.getTailPos?)
    let synthSimpDef := isSynthSimpDef cmd
    let log' ← if !hasSyncErr then pure log else do
      let rep' ← annotateInternalMsgs log.reported priorRep what fbPos? fbEndPos? fm synthSimpDef
      let unrep' ← annotateInternalMsgs log.unreported priorUnrep what fbPos? fbEndPos? fm synthSimpDef
      pure { log with reported := rep', unreported := unrep' }
    let tasks' ← if !hasNewTasks then pure tasks else do
      let mut out := tasks
      for i in [priorTasks:tasks.size] do
        let t := out[i]!
        let t' ← t.bindIO (cancelTk? := t.cancelTk?) fun tree => do
          let tree' ← annotateSnapshotTree what fbPos? fbEndPos? fm synthSimpDef tree
          pure (Language.SnapshotTask.finished t.stx? tree')
        out := out.set! i t'
      pure out
    modify fun s => { s with messages := log', snapshotTasks := tasks' }

def probeTermElabOk (action : Term.TermElabM Bool) : CommandElabM Bool := do
  let saved ← get; let preCount := msgLogSize saved.messages
  let res? ← try some <$> liftTermElabM action catch _ => pure none
  let curLog := (← get).messages
  let ok := res? == some true && !hasSliceErr curLog.unreported preCount curLog.unreported.size
  set saved; return ok

def addBuiltinCat (cat : Name) (behavior : Parser.LeadingIdentBehavior := .default) : IO Unit :=
  Parser.builtinParserCategoriesRef.modify fun m =>
    if m.contains cat then m else m.insert cat { declName := `Lean.Parser.Category ++ cat, behavior }

def addBuiltinLead (cat kind : Name) (p : Parser.Parser) (prio : Nat := eval_prio default) : IO Unit :=
  Parser.addBuiltinLeadingParser cat kind p prio

def addBuiltinTrail (cat kind : Name) (p : Parser.TrailingParser) (prio : Nat := eval_prio default) : IO Unit :=
  Parser.addBuiltinTrailingParser cat kind p prio

end MetaHelpers
end Qed.Diag

end
