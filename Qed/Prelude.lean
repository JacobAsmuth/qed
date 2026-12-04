module
prelude
public import Init.Prelude
public import Init.Core
public import Init.Notation
public import Init.Control.Basic
public import Init.Control.State
public import Init.Control.Except
public import Init.Control.Id
public import Init.Tactics
public import Init.TacticsExtra
public import Init.SimpLemmas
public import Init.Sym.Lemmas
public import Init.PropLemmas
public import Init.Omega
public import Init.Grind.Tactics
public import Init.Grind.Lemmas
public import Init.Grind.Cases
public import Init.Grind.Offset
public import Init.Grind.Util
public import Init.Grind.Propagator
public import Init.ByCases
public import Init.Classical
public import Init.Ext
public import Init.RCases
public import Init.Conv
public import Init.Data.Bool
public import Init.Data.Nat.Basic
public import Init.Data.Nat.Lemmas
public import Init.Data.Int.Basic
public import Init.Data.Int.Lemmas
public import Init.Data.Char.Basic
public import Init.Data.String.Basic
public import Init.Data.String.TakeDrop
public import Init.Data.String.Length
public import Init.Data.String.Search
public import Init.Data.String.Modify
public import Init.Data.String.Hashable
public import Init.Data.String.Csimp
public import Init.Data.String.Legacy
public import Init.Data.Array.Basic
public import Init.Data.Array.Bootstrap
public import Init.Data.Array.Lemmas
public import Init.Data.List.Basic
public import Init.Data.List.Impl
public import Init.Data.List.Lemmas
public import Init.Data.List.TakeDrop
public import Init.Data.List.Nat.TakeDrop
public import Init.Data.List.Range
public import Init.Data.List.Find
public import Init.Data.List.Pairwise
public import Init.Data.List.MapIdx
public import Init.Data.Option.Basic
public import Init.Data.Option.Coe
public import Init.Data.ByteArray.Basic
public import Init.Data.UInt.Basic
public import Init.Data.Float
public import Init.Data.OfScientific
public import Init.Data.Repr
public import Init.Data.ToString.Basic
public import Init.Data.ToString.Macro
public import Init.System.IO

@[expose] public section

instance (priority := low) {ε : Type u} {α : Type v} [DecidableEq ε] [DecidableEq α] : DecidableEq (Except ε α)
  | .error e₁, .error e₂ => match decEq e₁ e₂ with | isTrue h => isTrue (h ▸ rfl) | isFalse h => isFalse fun e => h (Except.error.inj e)
  | .ok a₁, .ok a₂ => match decEq a₁ a₂ with | isTrue h => isTrue (h ▸ rfl) | isFalse h => isFalse fun e => h (Except.ok.inj e)
  | .error _, .ok _ => isFalse nofun
  | .ok _, .error _ => isFalse nofun

end
