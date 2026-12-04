module
prelude
public import Qed.Prelude
public import Qed.Verify.Lemmas
public import Qed.Runtime.Cmd

@[expose] public section

namespace Qed
section
variable {State Msg Out : Type} [InvTarget Out State]

class InvOut (Out : Type) (Ev : outParam Type) where projOut : Out → Option Ev
instance {S E : Type} : InvOut (S × Option E) E := ⟨Prod.snd⟩
instance {S E C : Type} : InvOut (S × Option E × C) E := ⟨fun r => r.2.1⟩
class InvCmd (Out : Type) (Msg : outParam Type) where projCmd : Out → Cmd Msg
instance {S M : Type} : InvCmd (S × Cmd M) M := ⟨Prod.snd⟩
instance {S E M : Type} : InvCmd (S × Option E × Cmd M) M := ⟨fun r => r.2.2⟩

def optSat {α : Type} (o : Option α) (P : α → Prop) : Prop := match o with | some a => P a | none => False
instance {α : Type} (o : Option α) (P : α → Prop) [∀ a, Decidable (P a)] : Decidable (optSat o P) :=
  match o with | some a => inferInstanceAs (Decidable (P a)) | none => isFalse id

def runTrace (update : State → Msg → Out) : State → List Msg → State
  | s, [] => s | s, m :: ms => runTrace update (InvTarget.proj (update s m)) ms
@[simp] theorem runTrace_nil (update : State → Msg → Out) (s : State) : runTrace update s [] = s := rfl
@[simp] theorem runTrace_cons (update : State → Msg → Out) (s : State) (m : Msg) (ms : List Msg) :
    runTrace update s (m :: ms) = runTrace update (InvTarget.proj (update s m)) ms := rfl

def runTraceEmits {Ev : Type} [InvOut Out Ev] (update : State → Msg → Out) : State → List Msg → State × List Ev
  | s, [] => (s, [])
  | s, m :: ms => let r := update s m; let (s', es) := runTraceEmits update (InvTarget.proj r) ms; (s', match InvOut.projOut r with | some e => e :: es | none => es)

inductive TraceStep (Msg : Type) where
  | msg (m : Msg) | rpcReply (urlSuffix : String) (resp : Except String ByteArray)

def extractPendingRpc {M : Type} (c : Cmd M) : List (String × (Except String ByteArray → M)) :=
  (Cmd.flatten c).filterMap fun | .requestBytes _ url _ cb => some (url, cb) | _ => none

def popMatchingRpc {M : Type} (sfx : String) :
    List (String × (Except String ByteArray → M)) → Option ((Except String ByteArray → M) × List (String × (Except String ByteArray → M)))
  | [] => none
  | (u, cb) :: rest => if Qed.Str.endsWith u sfx then some (cb, rest) else (popMatchingRpc sfx rest).map fun (f, r') => (f, (u, cb) :: r')

def runTraceAsyncCore {Ev : Type} [InvCmd Out Msg] (getOut : Out → Option Ev) (update : State → Msg → Out)
    (s : State) (outs : List Ev) (pending : List (String × (Except String ByteArray → Msg))) :
    List (TraceStep Msg) → Option (State × List Ev)
  | [] => some (s, outs.reverse)
  | step :: rest =>
      let advance (m : Msg) (p' : List (String × (Except String ByteArray → Msg))) :=
        let r := update s m; let outs' := match getOut r with | some o => o :: outs | none => outs
        runTraceAsyncCore getOut update (InvTarget.proj r) outs' (p' ++ extractPendingRpc (InvCmd.projCmd r)) rest
      match step with
      | .msg m => advance m pending
      | .rpcReply sfx resp => match popMatchingRpc sfx pending with | none => none | some (cb, p') => advance (cb resp) p'

def runTraceAsync [InvCmd Out Msg] (update : State → Msg → Out) (init : State) (steps : List (TraceStep Msg)) : Option State :=
  (runTraceAsyncCore (Ev := Unit) (fun _ => none) update init [] [] steps).map Prod.fst
def runTraceAsyncEmits {Ev : Type} [InvOut Out Ev] [InvCmd Out Msg] (update : State → Msg → Out) (init : State) (steps : List (TraceStep Msg)) : Option (State × List Ev) :=
  runTraceAsyncCore InvOut.projOut update init [] [] steps

def Reachable (update : State → Msg → Out) (init : State) (target : State → Prop) : Prop := ∃ trace : List Msg, target (runTrace update init trace)
theorem reachable_of_trace (update : State → Msg → Out) (init : State) (target : State → Prop) (trace : List Msg) (h : target (runTrace update init trace)) : Reachable update init target := ⟨trace, h⟩
theorem inv_holds_on_runTrace {update : State → Msg → Out} {init : State} {Inv : State → Prop}
    (hinit : Inv init) (hstep : ∀ s m, Inv s → Inv (InvTarget.proj (update s m))) : ∀ trace, Inv (runTrace update init trace)
  | [] => hinit | m :: ms => inv_holds_on_runTrace (hstep init m hinit) hstep ms
theorem inv_nonvacuous_of_reachable {update : State → Msg → Out} {init : State} {Inv target : State → Prop}
    (hreach : Reachable update init target) (hinit : Inv init) (hstep : ∀ s m, Inv s → Inv (InvTarget.proj (update s m))) :
    ∃ s, Inv s ∧ target s := let ⟨tr, ht⟩ := hreach; ⟨runTrace update init tr, inv_holds_on_runTrace hinit hstep tr, ht⟩
end
end Qed

end
