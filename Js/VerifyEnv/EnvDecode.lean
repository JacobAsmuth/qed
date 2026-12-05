module
public import Lean.Environment
public import Qed.Style.Core
public import Qed.Server.Db.Core

public section
open Lean

namespace Js

/-! ## Pure Declarative Environment `Expr` Decoders (`Js.VerifyEnv.EnvDecode`)

Extracts CSS (`Qed.Style` / `stylesheets`) and database schema configs (`Qed.Server.Db.DbConfig`)
directly from Lean kernel `Expr` terms in an `Environment` without executing native code from
`.olean` artifacts. All reduction is strictly fuel-bounded, read-only, and works with
`loadExts := false` (inspecting only kernel `ConstantInfo` terms and constructor types). -/

private def defaultFuel : Nat := 16384
private def maxDecodedListLen : Nat := 16384
private def maxDecodedStrBytes : Nat := 4 * 1024 * 1024

private def checkListCap {α : Type} (xs : List α) : Except String (List α) :=
  if xs.length > maxDecodedListLen then .error s!"env decoder: decoded list length exceeds limit ({maxDecodedListLen})"
  else .ok xs

private def appendStrCapped (a b : String) : Except String String :=
  if a.utf8ByteSize + b.utf8ByteSize > maxDecodedStrBytes then
    .error s!"env decoder: decoded string exceeds limit ({maxDecodedStrBytes} bytes)"
  else .ok (a ++ b)

private def joinStrCapped (sep : String) : List String → Except String String
  | [] => .ok ""
  | s :: ss => do
      if s.utf8ByteSize > maxDecodedStrBytes then
        return ← .error s!"env decoder: decoded string exceeds limit ({maxDecodedStrBytes} bytes)"
      ss.foldlM (init := s) fun acc x => do
        if acc.utf8ByteSize + sep.utf8ByteSize + x.utf8ByteSize > maxDecodedStrBytes then
          .error s!"env decoder: decoded string exceeds limit ({maxDecodedStrBytes} bytes)"
        else .ok (acc ++ sep ++ x)

private def isPassThroughAppWrapper : Name → Bool
  | `Qed.Internal.App.withDehydrate
  | `Qed.Internal.App.withDehydrateCore
  | `Qed.Internal.App.withFullDehydrate
  | `Qed.App.guardRehydrate
  | `Qed.App.guardRehydrateCore
  | `Qed.App.withHead
  | `Qed.App.withSsrStatus
  | `Qed.Internal.App.setInitAndUpdate
  | `Qed.Internal.App.setInitUpdateHydrate
  | `Qed.Internal.App.liftModel
  | `Qed.App.withQueries
  | `Qed.App.withSubscriptions
  | `Qed.App.withSpeculative => true
  | _ => false

private def isMkAppWrapper : Name → Bool
  | `Qed.Internal.mkApp
  | `Qed.Internal.mkAppCore
  | `Qed.Internal.mkRoutedApp
  | `Qed.Internal.mkRoutedAppCore => true
  | _ => false

private def isStopHead (c : Name) : Bool :=
  isPassThroughAppWrapper c || isMkAppWrapper c ||
  match c with
  | `Qed.App.mk | `Qed.Internal.App.withStylesheets | ``Qed.Style.mk
  | ``String.append | ``HAppend.hAppend | ``Append.append
  | ``String.ofList | ``Qed.Str.ofListFast | ``String.singleton | ``String.ofByteArray
  | ``Qed.Str.intercalate | ``String.intercalate | ``Qed.cssJoinLines
  | ``Qed.Str.natToString | ``Nat.repr | ``ToString.toString
  | ``List.nil | ``List.cons | ``List.append | ``List.flatten | ``List.map | ``List.replicate
  | ``Array.mk | ``Array.toList | ``ByteArray.mk | ``ByteArray.empty | ``ByteArray.emptyWithCapacity | ``String.toUTF8
  | ``Option.none | ``Option.some | ``Bool.true | ``Bool.false | ``Bool.not | ``Bool.and | ``Bool.or | ``Prod.mk
  | ``Nat.zero | ``Nat.succ | ``Nat.add | ``Nat.sub | ``Nat.mul
  | ``HAdd.hAdd | ``HSub.hSub | ``HMul.hMul
  | ``Int.ofNat | ``Int.negSucc | ``Int.neg | ``Neg.neg | ``OfNat.ofNat
  | ``Char.ofNat | ``Char.mk | ``UInt8.ofNat | ``UInt32.ofNat | ``UInt64.ofNat
  | ``Float.ofScientific | ``OfScientific.ofScientific | ``Float.ofNat | ``Float.toBits
  | ``Qed.Server.Db.DbConfig.mk | ``Qed.Server.Db.TableSchema.mk | ``Qed.Server.Db.ColumnSchema.mk
  | ``Qed.Server.Db.IndexSchema.mk | ``Qed.Server.Db.IndexSchema.ofCols
  | ``Qed.Server.Db.RlsFnSchema.mk | `Qed.Server.Db.RlsNarrowSchema.mk
  | `Qed.Server.Db.RlsNarrowKind.readMeta | `Qed.Server.Db.RlsNarrowKind.colRead | `Qed.Server.Db.RlsNarrowKind.count
  | ``Qed.Server.Db.SqlIdent.mk | ``Qed.Server.Db.SqlVal.ofFloat
  | ``Qed.Server.Db.SqlQuery.update
  | ``Qed.Cloud.EnvMap.mk => true
  | _ => false

private def betaApply (fn : Expr) (args : Array Expr) (idx : Nat) : Expr :=
  if h : idx < args.size then
    match fn.consumeMData with
    | .lam _ _ body _ => betaApply (body.instantiate1 args[idx]) args (idx + 1)
    | other => mkAppN other (args.extract idx args.size)
  else fn

private def whnfPure (env : Environment) : Nat → Expr → Except String Expr
  | 0, e => .error s!"env decoder exceeded fuel limit while reducing `{e.getAppFn}`"
  | fuel + 1, e => do
      match e with
      | .mdata _ b => whnfPure env fuel b
      | .letE _ _ v b _ => whnfPure env fuel (b.instantiate1 v)
      | .proj _ idx s =>
          let s' ← whnfPure env fuel s
          let sfn := s'.getAppFn.consumeMData; let sargs := s'.getAppArgs
          match sfn with
          | .const ctorNm _ =>
              match env.find? ctorNm with
              | some (.ctorInfo ci) =>
                  let pos := ci.numParams + idx
                  if h : pos < sargs.size then whnfPure env fuel sargs[pos] else pure e
              | _ => pure e
          | _ => pure e
      | .app .. | .const .. =>
          let fn := e.getAppFn.consumeMData; let args := e.getAppArgs
          match fn with
          | .lam .. => if args.isEmpty then pure e else whnfPure env fuel (betaApply fn args 0)
          | .letE _ _ v b _ => whnfPure env fuel (mkAppN (b.instantiate1 v) args)
          | .proj .. =>
              let fn' ← whnfPure env fuel fn
              if fn' == fn then pure e else whnfPure env fuel (mkAppN fn' args)
          | .const c _ =>
              if c == ``id && args.size >= 2 then
                whnfPure env fuel (mkAppN args[1]! (args.extract 2 args.size))
              else if c == ``cond && args.size >= 4 then
                let disc ← whnfPure env fuel args[1]!
                let dfn := disc.getAppFn.consumeMData
                if dfn.isConstOf ``Bool.true then whnfPure env fuel (mkAppN args[2]! (args.extract 4 args.size))
                else if dfn.isConstOf ``Bool.false then whnfPure env fuel (mkAppN args[3]! (args.extract 4 args.size))
                else pure e
              else if (c == ``ite || c == ``dite) && args.size >= 5 then
                let prop := args[1]!.consumeMData
                let pfn := prop.getAppFn.consumeMData; let pargs := prop.getAppArgs
                let boolEq? : Option Bool ←
                  if pfn.isConstOf ``Eq && pargs.size == 3 && pargs[0]!.consumeMData.isConstOf ``Bool then
                    let lhs ← whnfPure env fuel pargs[1]!
                    let rhs ← whnfPure env fuel pargs[2]!
                    let lfn := lhs.getAppFn.consumeMData; let rfn := rhs.getAppFn.consumeMData
                    if (lfn.isConstOf ``Bool.true || lfn.isConstOf ``Bool.false) &&
                       (rfn.isConstOf ``Bool.true || rfn.isConstOf ``Bool.false) then
                      pure (some (lfn.isConstOf ``Bool.true == rfn.isConstOf ``Bool.true))
                    else pure none
                  else pure none
                match boolEq? with
                | some true  => if c == ``ite then whnfPure env fuel (mkAppN args[3]! (args.extract 5 args.size)) else pure e
                | some false => if c == ``ite then whnfPure env fuel (mkAppN args[4]! (args.extract 5 args.size)) else pure e
                | none =>
                    let dec ← whnfPure env fuel args[2]!
                    let dfn := dec.getAppFn.consumeMData; let dargs := dec.getAppArgs
                    if dfn.isConstOf ``Decidable.isTrue then
                      let br := if c == ``dite && dargs.size >= 2 then Expr.app args[3]! dargs[1]! else args[3]!
                      whnfPure env fuel (mkAppN br (args.extract 5 args.size))
                    else if dfn.isConstOf ``Decidable.isFalse then
                      let br := if c == ``dite && dargs.size >= 2 then Expr.app args[4]! dargs[1]! else args[4]!
                      whnfPure env fuel (mkAppN br (args.extract 5 args.size))
                    else pure e
              else if (c == ``Option.casesOn || c == ``Option.rec) && args.size >= 5 then
                let (discIdx, noneIdx, someIdx) := if c == ``Option.casesOn then (2, 3, 4) else (4, 2, 3)
                let disc ← whnfPure env fuel args[discIdx]!
                let dfn := disc.getAppFn.consumeMData; let dargs := disc.getAppArgs
                if dfn.isConstOf ``Option.none then
                  whnfPure env fuel (mkAppN args[noneIdx]! (args.extract 5 args.size))
                else if dfn.isConstOf ``Option.some && dargs.size >= 2 then
                  whnfPure env fuel (mkAppN (Expr.app args[someIdx]! dargs[1]!) (args.extract 5 args.size))
                else pure e
              else if (c == ``Bool.casesOn || c == ``Bool.rec) && args.size >= 4 then
                let (discIdx, fIdx, tIdx) := if c == ``Bool.casesOn then (1, 2, 3) else (3, 1, 2)
                let disc ← whnfPure env fuel args[discIdx]!
                let dfn := disc.getAppFn.consumeMData
                if dfn.isConstOf ``Bool.false then whnfPure env fuel (mkAppN args[fIdx]! (args.extract 4 args.size))
                else if dfn.isConstOf ``Bool.true then whnfPure env fuel (mkAppN args[tIdx]! (args.extract 4 args.size))
                else pure e
              else if (c == ``Prod.casesOn || c == ``Prod.rec) && args.size >= 5 then
                let (discIdx, mkIdx) := if c == ``Prod.casesOn then (3, 4) else (4, 3)
                let disc ← whnfPure env fuel args[discIdx]!
                let dfn := disc.getAppFn.consumeMData; let dargs := disc.getAppArgs
                if dfn.isConstOf ``Prod.mk && dargs.size >= 4 then
                  whnfPure env fuel (mkAppN (mkApp2 args[mkIdx]! dargs[2]! dargs[3]!) (args.extract 5 args.size))
                else pure e
              else if (c == ``List.casesOn || c == ``List.rec) && args.size >= 5 then
                let (discIdx, nilIdx, consIdx) := if c == ``List.casesOn then (2, 3, 4) else (4, 2, 3)
                let disc ← whnfPure env fuel args[discIdx]!
                let dfn := disc.getAppFn.consumeMData; let dargs := disc.getAppArgs
                if dfn.isConstOf ``List.nil then
                  whnfPure env fuel (mkAppN args[nilIdx]! (args.extract 5 args.size))
                else if dfn.isConstOf ``List.cons && dargs.size >= 3 && c == ``List.casesOn then
                  whnfPure env fuel (mkAppN (mkApp2 args[consIdx]! dargs[1]! dargs[2]!) (args.extract 5 args.size))
                else pure e
              else if isStopHead c then pure e
              else match env.find? c with
                | some (.defnInfo di) => whnfPure env fuel (mkAppN di.value args)
                | _ => pure e
          | _ => pure e
      | _ => pure e

private def findBinderIdx (ty : Expr) (want : Name) : Option Nat :=
  let rec go (idx : Nat) : Expr → Option Nat
    | .forallE nm _ body _ => if nm == want then some idx else go (idx + 1) body
    | .mdata _ b => go idx b
    | _ => none
  go 0 ty

private def findAppBinderIdx (ty : Expr) : Option Nat :=
  let rec go (idx : Nat) : Expr → Option Nat
    | .forallE nm dom body _ =>
        if nm == `app || dom.consumeMData.getAppFn.isConstOf `Qed.App then some idx else go (idx + 1) body
    | .mdata _ b => go idx b
    | _ => none
  go 0 ty

private def ctorFieldArg? (env : Environment) (ctorName fieldName : Name) (args : Array Expr) : Option Expr :=
  match env.find? ctorName with
  | some ci => findBinderIdx ci.type fieldName |>.bind fun i => args[i]?
  | none => none

private def reqField (env : Environment) (ctorName fieldName : Name) (args : Array Expr) : Except String Expr :=
  (ctorFieldArg? env ctorName fieldName args).elim (.error s!"env decoder: missing `{ctorName}.{fieldName}`") .ok

private def reqArg (ctx : String) (args : Array Expr) (idx : Nat) : Except String Expr :=
  match args[idx]? with
  | some a => .ok a
  | none => .error s!"env decoder: missing argument {idx} for `{ctx}` (got {args.size})"

private def decodeBool (env : Environment) : Nat → Expr → Except String Bool
  | 0, _ => .error "env decoder: fuel exceeded decoding Bool"
  | fuel + 1, e => do
      let e' ← whnfPure env fuel e
      let fn := e'.getAppFn.consumeMData; let args := e'.getAppArgs
      if fn.isConstOf ``Bool.true then return true
      else if fn.isConstOf ``Bool.false then return false
      else if fn.isConstOf ``Bool.not && args.size == 1 then return !(← decodeBool env fuel args[0]!)
      else if fn.isConstOf ``Bool.and && args.size == 2 then
        if ← decodeBool env fuel args[0]! then decodeBool env fuel args[1]! else return false
      else if fn.isConstOf ``Bool.or && args.size == 2 then
        if ← decodeBool env fuel args[0]! then return true else decodeBool env fuel args[1]!
      else .error s!"env decoder: expected Bool literal, got `{fn}`"

private def decodeNat (env : Environment) : Nat → Expr → Except String Nat
  | 0, _ => .error "env decoder: fuel exceeded decoding Nat"
  | fuel + 1, e => do
      let e' ← whnfPure env fuel e
      match e' with
      | .lit (.natVal n) => return n
      | _ =>
          let fn := e'.getAppFn.consumeMData; let args := e'.getAppArgs
          if fn.isConstOf ``Nat.zero then return 0
          else if fn.isConstOf ``Nat.succ && args.size == 1 then return (← decodeNat env fuel args[0]!) + 1
          else if fn.isConstOf ``OfNat.ofNat && args.size >= 2 then decodeNat env fuel args[1]!
          else if fn.isConstOf ``Nat.add && args.size == 2 then return (← decodeNat env fuel args[0]!) + (← decodeNat env fuel args[1]!)
          else if fn.isConstOf ``HAdd.hAdd && args.size >= 6 then return (← decodeNat env fuel args[4]!) + (← decodeNat env fuel args[5]!)
          else if fn.isConstOf ``Nat.sub && args.size == 2 then return (← decodeNat env fuel args[0]!) - (← decodeNat env fuel args[1]!)
          else if fn.isConstOf ``HSub.hSub && args.size >= 6 then return (← decodeNat env fuel args[4]!) - (← decodeNat env fuel args[5]!)
          else if fn.isConstOf ``Nat.mul && args.size == 2 then return (← decodeNat env fuel args[0]!) * (← decodeNat env fuel args[1]!)
          else if fn.isConstOf ``HMul.hMul && args.size >= 6 then return (← decodeNat env fuel args[4]!) * (← decodeNat env fuel args[5]!)
          else .error s!"env decoder: expected Nat literal, got `{fn}`"

private def decodeInt (env : Environment) : Nat → Expr → Except String Int
  | 0, _ => .error "env decoder: fuel exceeded decoding Int"
  | fuel + 1, e => do
      let e' ← whnfPure env fuel e
      let fn := e'.getAppFn.consumeMData; let args := e'.getAppArgs
      if fn.isConstOf ``Int.ofNat && args.size == 1 then return Int.ofNat (← decodeNat env fuel args[0]!)
      else if fn.isConstOf ``Int.negSucc && args.size == 1 then return Int.negSucc (← decodeNat env fuel args[0]!)
      else if fn.isConstOf ``OfNat.ofNat && args.size >= 2 then return Int.ofNat (← decodeNat env fuel args[1]!)
      else if fn.isConstOf ``Neg.neg && args.size >= 3 then return -(← decodeInt env fuel args[2]!)
      else if fn.isConstOf ``Int.neg && args.size == 1 then return -(← decodeInt env fuel args[0]!)
      else .error s!"env decoder: expected Int literal, got `{fn}`"

private def decodeFloat (env : Environment) : Nat → Expr → Except String Float
  | 0, _ => .error "env decoder: fuel exceeded decoding Float"
  | fuel + 1, e => do
      let e' ← whnfPure env fuel e
      let fn := e'.getAppFn.consumeMData; let args := e'.getAppArgs
      if fn.isConstOf ``Float.ofScientific && args.size == 3 then
        return Float.ofScientific (← decodeNat env fuel args[0]!) (← decodeBool env fuel args[1]!) (← decodeNat env fuel args[2]!)
      else if fn.isConstOf ``OfScientific.ofScientific && args.size >= 5 then
        return Float.ofScientific (← decodeNat env fuel args[2]!) (← decodeBool env fuel args[3]!) (← decodeNat env fuel args[4]!)
      else if fn.isConstOf ``Float.ofNat && args.size == 1 then return Float.ofNat (← decodeNat env fuel args[0]!)
      else if fn.isConstOf ``OfNat.ofNat && args.size >= 2 then return Float.ofNat (← decodeNat env fuel args[1]!)
      else if fn.isConstOf ``Neg.neg && args.size >= 3 then return -(← decodeFloat env fuel args[2]!)
      else .error s!"env decoder: expected Float literal, got `{fn}`"

private def decodeUInt64 (env : Environment) (fuel : Nat) (e : Expr) : Except String UInt64 := do
  let e' ← whnfPure env fuel e
  let fn := e'.getAppFn.consumeMData; let args := e'.getAppArgs
  if fn.isConstOf ``UInt64.ofNat && args.size == 1 then return UInt64.ofNat (← decodeNat env fuel args[0]!)
  else if fn.isConstOf ``OfNat.ofNat && args.size >= 2 then return UInt64.ofNat (← decodeNat env fuel args[1]!)
  else if fn.isConstOf ``Float.toBits && args.size == 1 then return (← decodeFloat env fuel args[0]!).toBits
  else .error s!"env decoder: expected UInt64 literal, got `{fn}`"

private def decodeChar (env : Environment) (fuel : Nat) (e : Expr) : Except String Char := do
  let e' ← whnfPure env fuel e
  let fn := e'.getAppFn.consumeMData; let args := e'.getAppArgs
  if fn.isConstOf ``Char.ofNat && args.size == 1 then return Char.ofNat (← decodeNat env fuel args[0]!)
  else if fn.isConstOf ``Char.mk && args.size >= 1 then
    let u ← whnfPure env fuel args[0]!
    let ufn := u.getAppFn.consumeMData; let uargs := u.getAppArgs
    if ufn.isConstOf ``UInt32.ofNat && uargs.size == 1 then return Char.ofNat (← decodeNat env fuel uargs[0]!)
    else if ufn.isConstOf ``OfNat.ofNat && uargs.size >= 2 then return Char.ofNat (← decodeNat env fuel uargs[1]!)
    else .error s!"env decoder: expected UInt32 in Char.mk, got `{ufn}`"
  else .error s!"env decoder: expected Char literal, got `{fn}`"

private def decodeUInt8 (env : Environment) (fuel : Nat) (e : Expr) : Except String UInt8 := do
  let e' ← whnfPure env fuel e
  let fn := e'.getAppFn.consumeMData; let args := e'.getAppArgs
  if fn.isConstOf ``UInt8.ofNat && args.size == 1 then return UInt8.ofNat (← decodeNat env fuel args[0]!)
  else if fn.isConstOf ``OfNat.ofNat && args.size >= 2 then return UInt8.ofNat (← decodeNat env fuel args[1]!)
  else .error s!"env decoder: expected UInt8 literal, got `{fn}`"

private def decodeListExprs (env : Environment) : Nat → Expr → Except String (List Expr)
  | 0, _ => .error "env decoder: fuel exceeded decoding List"
  | fuel + 1, e => do
      let e' ← whnfPure env fuel e
      let fn := e'.getAppFn.consumeMData; let args := e'.getAppArgs
      if fn.isConstOf ``List.nil then return []
      else if fn.isConstOf ``List.cons && args.size >= 3 then
        checkListCap (args[1]! :: (← decodeListExprs env fuel args[2]!))
      else if fn.isConstOf ``List.append && args.size >= 3 then
        let a ← decodeListExprs env fuel args[1]!; let b ← decodeListExprs env fuel args[2]!
        if a.length + b.length > maxDecodedListLen then .error s!"env decoder: decoded list length exceeds limit ({maxDecodedListLen})"
        else return a ++ b
      else if fn.isConstOf ``HAppend.hAppend && args.size >= 6 then
        let a ← decodeListExprs env fuel args[4]!; let b ← decodeListExprs env fuel args[5]!
        if a.length + b.length > maxDecodedListLen then .error s!"env decoder: decoded list length exceeds limit ({maxDecodedListLen})"
        else return a ++ b
      else if fn.isConstOf ``Append.append && args.size >= 4 then
        let a ← decodeListExprs env fuel args[2]!; let b ← decodeListExprs env fuel args[3]!
        if a.length + b.length > maxDecodedListLen then .error s!"env decoder: decoded list length exceeds limit ({maxDecodedListLen})"
        else return a ++ b
      else if fn.isConstOf ``Array.toList && args.size >= 2 then
        let arr ← whnfPure env fuel args[1]!
        let afn := arr.getAppFn.consumeMData; let aargs := arr.getAppArgs
        if afn.isConstOf ``Array.mk && aargs.size >= 2 then decodeListExprs env fuel aargs[1]!
        else .error s!"env decoder: expected Array.mk in Array.toList, got `{afn}`"
      else if fn.isConstOf ``List.flatten && args.size >= 2 then
        let outers ← decodeListExprs env fuel args[1]!
        outers.foldlM (init := []) fun acc x => do
          let inner ← decodeListExprs env fuel x
          if acc.length + inner.length > maxDecodedListLen then .error s!"env decoder: decoded list length exceeds limit ({maxDecodedListLen})"
          else return acc ++ inner
      else if fn.isConstOf ``List.map && args.size >= 4 then
        return (← decodeListExprs env fuel args[3]!).map (Expr.app args[2]!)
      else if fn.isConstOf ``List.replicate && args.size >= 3 then
        let n ← decodeNat env fuel args[1]!
        if n > maxDecodedListLen then .error s!"env decoder: List.replicate count {n} exceeds limit ({maxDecodedListLen})"
        else return List.replicate n args[2]!
      else .error s!"env decoder: expected List expression, got `{fn}`"

private def decodeOption {α : Type} (env : Environment) (fuel : Nat) (dec : Expr → Except String α) (e : Expr) : Except String (Option α) := do
  let e' ← whnfPure env fuel e
  let fn := e'.getAppFn.consumeMData; let args := e'.getAppArgs
  if fn.isConstOf ``Option.none then return none
  else if fn.isConstOf ``Option.some && args.size >= 2 then return some (← dec args[1]!)
  else .error s!"env decoder: expected Option, got `{fn}`"

private def decodeProd {α β : Type} (env : Environment) (fuel : Nat)
    (decA : Expr → Except String α) (decB : Expr → Except String β) (e : Expr) : Except String (α × β) := do
  let e' ← whnfPure env fuel e
  let fn := e'.getAppFn.consumeMData; let args := e'.getAppArgs
  if fn.isConstOf ``Prod.mk && args.size >= 4 then return (← decA args[2]!, ← decB args[3]!)
  else .error s!"env decoder: expected Prod.mk, got `{fn}`"

mutual
private def decodeString (env : Environment) : Nat → Expr → Except String String
  | 0, _ => .error "env decoder: fuel exceeded decoding String"
  | fuel + 1, e => do
      let e' ← whnfPure env fuel e
      match e' with
      | .lit (.strVal s) =>
          if s.utf8ByteSize > maxDecodedStrBytes then .error s!"env decoder: decoded string exceeds limit ({maxDecodedStrBytes} bytes)"
          else return s
      | _ =>
          let fn := e'.getAppFn.consumeMData; let args := e'.getAppArgs
          if fn.isConstOf ``String.append && args.size == 2 then
            appendStrCapped (← decodeString env fuel args[0]!) (← decodeString env fuel args[1]!)
          else if fn.isConstOf ``HAppend.hAppend && args.size >= 6 then
            appendStrCapped (← decodeString env fuel args[4]!) (← decodeString env fuel args[5]!)
          else if fn.isConstOf ``Append.append && args.size >= 4 then
            appendStrCapped (← decodeString env fuel args[2]!) (← decodeString env fuel args[3]!)
          else if (fn.isConstOf ``String.ofList || fn.isConstOf ``Qed.Str.ofListFast) && args.size == 1 then
            let s := String.ofList (← (← decodeListExprs env fuel args[0]!).mapM (decodeChar env fuel))
            if s.utf8ByteSize > maxDecodedStrBytes then .error s!"env decoder: decoded string exceeds limit ({maxDecodedStrBytes} bytes)"
            else return s
          else if fn.isConstOf ``String.singleton && args.size == 1 then
            return String.singleton (← decodeChar env fuel args[0]!)
          else if (fn.isConstOf ``Qed.Str.intercalate || fn.isConstOf ``String.intercalate) && args.size == 2 then
            let sep ← decodeString env fuel args[0]!
            let xs ← (← decodeListExprs env fuel args[1]!).mapM (decodeString env fuel)
            joinStrCapped sep xs
          else if fn.isConstOf ``Qed.cssJoinLines && args.size == 1 then
            let xs ← (← decodeListExprs env fuel args[0]!).mapM (decodeString env fuel)
            joinStrCapped "\n" xs
          else if (fn.isConstOf ``Qed.Str.natToString || fn.isConstOf ``Nat.repr) && args.size == 1 then
            return toString (← decodeNat env fuel args[0]!)
          else if fn.isConstOf ``ToString.toString && args.size >= 3 then
            let ty := args[0]!.consumeMData
            if ty.isConstOf ``String then decodeString env fuel args[2]!
            else if ty.isConstOf ``Nat then return toString (← decodeNat env fuel args[2]!)
            else if ty.isConstOf ``Int then return toString (← decodeInt env fuel args[2]!)
            else if ty.isConstOf ``Bool then return toString (← decodeBool env fuel args[2]!)
            else
              let inst ← whnfPure env fuel args[1]!
              let ifn := inst.getAppFn.consumeMData; let iargs := inst.getAppArgs
              if ifn.isConstOf ``ToString.mk && iargs.size >= 2 then
                decodeString env fuel (Expr.app iargs[1]! args[2]!)
              else .error s!"env decoder: unsupported ToString.toString for `{ty}`"
          else if fn.isConstOf ``String.ofByteArray && args.size >= 1 then
            match String.fromUTF8? (← decodeByteArray env fuel args[0]!) with
            | some s => return s
            | none => .error "env decoder: invalid UTF-8 in String.ofByteArray"
          else .error s!"env decoder: expected String expression, got `{fn}`"

private def decodeByteArray (env : Environment) : Nat → Expr → Except String ByteArray
  | 0, _ => .error "env decoder: fuel exceeded decoding ByteArray"
  | fuel + 1, e => do
      let e' ← whnfPure env fuel e
      let fn := e'.getAppFn.consumeMData; let args := e'.getAppArgs
      if fn.isConstOf ``ByteArray.empty || fn.isConstOf ``ByteArray.emptyWithCapacity then return ByteArray.empty
      else if fn.isConstOf ``String.toUTF8 && args.size == 1 then return (← decodeString env fuel args[0]!).toUTF8
      else if fn.isConstOf ``ByteArray.mk && args.size == 1 then
        let arr ← whnfPure env fuel args[0]!
        let afn := arr.getAppFn.consumeMData; let aargs := arr.getAppArgs
        if afn.isConstOf ``Array.mk && aargs.size >= 2 then
          let bs ← (← decodeListExprs env fuel aargs[1]!).mapM (decodeUInt8 env fuel)
          if bs.length > maxDecodedStrBytes then .error s!"env decoder: decoded ByteArray exceeds limit ({maxDecodedStrBytes} bytes)"
          else return ByteArray.mk bs.toArray
        else .error s!"env decoder: expected Array.mk in ByteArray.mk, got `{afn}`"
      else .error s!"env decoder: expected ByteArray expression, got `{fn}`"
end

private def decodeList {α : Type} (env : Environment) (fuel : Nat) (dec : Expr → Except String α) (e : Expr) : Except String (List α) := do
  (← decodeListExprs env fuel e).mapM dec

/-! ### 1. Pure CSS & Stylesheet Extraction (`decodeCssForApp`) -/

private def decodeStyle (env : Environment) (fuel : Nat) (e : Expr) : Except String Qed.Style := do
  let e' ← whnfPure env fuel e
  let fn := e'.getAppFn.consumeMData; let args := e'.getAppArgs
  if !fn.isConstOf ``Qed.Style.mk then return ← .error s!"env decoder: expected Qed.Style.mk, got `{fn}`"
  let f (nm : Name) := reqField env ``Qed.Style.mk nm args
  return {
    className := ← decodeString env fuel (← f `className),
    raw := ← decodeString env fuel (← f `raw),
    extraRules := ← decodeList env fuel (decodeString env fuel) (← f `extraRules),
    isGlobal := ← decodeBool env fuel (← f `isGlobal) }

private def extractAppStylesAndSheets (env : Environment) : Nat → Expr → Except String (List Qed.Style × List String)
  | 0, _ => .error "env decoder: fuel exceeded while extracting App styles"
  | fuel + 1, e => do
      let e' ← whnfPure env fuel e
      let fn := e'.getAppFn.consumeMData; let args := e'.getAppArgs
      match fn with
      | .const c _ =>
          if c == `Qed.App.mk then
            let styles ← decodeList env fuel (decodeStyle env fuel) (← reqField env `Qed.App.mk `styles args)
            let sheets ← decodeList env fuel (decodeString env fuel) (← reqField env `Qed.App.mk `stylesheets args)
            return (styles, sheets)
          else if c == `Qed.Internal.App.withStylesheets then
            let some ci := env.find? c | return ← .error "env decoder: missing Qed.Internal.App.withStylesheets"
            let some shIdx := findBinderIdx ci.type `sheets | return ← .error "env decoder: missing `sheets` binder on withStylesheets"
            let some appIdx := findAppBinderIdx ci.type | return ← .error "env decoder: missing `app` binder on withStylesheets"
            let sh ← decodeList env fuel (decodeString env fuel) (← reqArg "withStylesheets.sheets" args shIdx)
            let (styles, baseSh) ← extractAppStylesAndSheets env fuel (← reqArg "withStylesheets.app" args appIdx)
            return (styles, baseSh ++ sh)
          else if isMkAppWrapper c then
            let some ci := env.find? c | return ← .error s!"env decoder: missing `{c}`"
            let some stIdx := findBinderIdx ci.type `styles | return ← .error s!"env decoder: missing `styles` binder on `{c}`"
            return (← decodeList env fuel (decodeStyle env fuel) (← reqArg s!"{c}.styles" args stIdx), [])
          else if isPassThroughAppWrapper c then
            let some ci := env.find? c | return ← .error s!"env decoder: missing `{c}`"
            let some appIdx := findAppBinderIdx ci.type | return ← .error s!"env decoder: missing `app` binder on `{c}`"
            extractAppStylesAndSheets env fuel (← reqArg s!"{c}.app" args appIdx)
          else .error s!"env decoder: unsupported Qed.App expression head `{c}`"
      | _ => .error s!"env decoder: unsupported Qed.App expression head `{fn}`"

private def isQedAppTypeExprPure (env : Environment) : Nat → Expr → Bool
  | 0, _ => false
  | f + 1, e =>
      let e := e.consumeMData; let fn := e.getAppFn.consumeMData
      if fn.isConstOf `Qed.App && e.getAppNumArgs == 2 then true
      else match fn with
        | .const c _ => match env.find? c with | some (.defnInfo dv) => isQedAppTypeExprPure env f (dv.value.beta e.getAppArgs) | _ => false
        | _ => false

def decodeCssForApp (env : Environment) (appName : Name) : Except String (Option (String × List String)) := do
  let some ci := env.find? appName | return none
  if !isQedAppTypeExprPure env 16 ci.type then return none
  let (styles, sheets) ← extractAppStylesAndSheets env defaultFuel (Expr.const appName [])
  return some (Qed.renderStyleSheet styles, sheets)

/-! ### 2. Pure Database Config Extraction (`decodeDbConfig`) -/

open Qed.Server.Db Qed.Cloud

private def decodeEnum {α : Type} (env : Environment) (fuel : Nat) (tyName : String) (tbl : List (Name × α)) (e : Expr) : Except String α := do
  let e' ← whnfPure env fuel e
  match e'.getAppFn.consumeMData with
  | .const c _ => match tbl.lookup c with | some v => .ok v | none => .error s!"env decoder: expected {tyName}, got `{c}`"
  | fn => .error s!"env decoder: expected {tyName}, got `{fn}`"

private def decodeSqlIdent (env : Environment) (fuel : Nat) (e : Expr) : Except String SqlIdent := do
  let e' ← whnfPure env fuel e
  let fn := e'.getAppFn.consumeMData; let args := e'.getAppArgs
  if fn.isConstOf ``SqlIdent.mk && args.size >= 1 then
    let raw ← decodeString env fuel args[0]!
    if h : isSafeSqlIdent raw = true then return ⟨raw, h⟩ else .error s!"env decoder: unsafe SqlIdent `{raw}`"
  else .error s!"env decoder: expected SqlIdent.mk, got `{fn}`"

private def decodeDbEndpoint (env : Environment) (fuel : Nat) (e : Expr) : Except String DbEndpoint := do
  let e' ← whnfPure env fuel e
  let fn := e'.getAppFn.consumeMData; let args := e'.getAppArgs
  match fn with
  | .const ``DbEndpoint.urlEnv _ => return .urlEnv (← decodeString env fuel (← reqArg "urlEnv" args 0))
  | .const ``DbEndpoint.postgresEnv _ => return .postgresEnv (← decodeString env fuel (← reqArg "postgresEnv" args 0))
  | .const ``DbEndpoint.postgresUrl _ =>
      return .postgresUrl (← decodeString env fuel (← reqArg "postgresUrl.url" args 0)) (← decodeBool env fuel (← reqArg "postgresUrl.ssrfGuard" args 1))
  | .const ``DbEndpoint.localPostgres _ => return .localPostgres (← decodeString env fuel (← reqArg "localPostgres" args 0))
  | .const ``DbEndpoint.managedPostgres _ =>
      let de ← decodeEnum env fuel "DeployEnv" [(``DeployEnv.dev, .dev), (``DeployEnv.preview, .preview), (``DeployEnv.staging, .staging), (``DeployEnv.prod, .prod)] (← reqArg "managedPostgres.env" args 1)
      return .managedPostgres (← decodeString env fuel (← reqArg "managedPostgres.dbName" args 0)) de
  | _ => .error s!"env decoder: expected DbEndpoint, got `{fn}`"

private def decodeEnvMap {α : Type} (env : Environment) (fuel : Nat) (dec : Expr → Except String α) (e : Expr) : Except String (EnvMap α) := do
  let e' ← whnfPure env fuel e
  let fn := e'.getAppFn.consumeMData; let args := e'.getAppArgs
  if fn.isConstOf ``EnvMap.mk && args.size >= 5 then
    return { dev := ← dec args[1]!, preview := ← dec args[2]!, staging := ← dec args[3]!, prod := ← dec args[4]! }
  else .error s!"env decoder: expected EnvMap.mk, got `{fn}`"

private def decodeSqlColType (env : Environment) : Nat → Expr → Except String SqlColType
  | 0, _ => .error "env decoder: fuel exceeded decoding SqlColType"
  | fuel + 1, e => do
      let e' ← whnfPure env fuel e
      let fn := e'.getAppFn.consumeMData; let args := e'.getAppArgs
      match fn with
      | .const ``SqlColType.text _ => return .text | .const ``SqlColType.int _ => return .int
      | .const ``SqlColType.bool _ => return .bool | .const ``SqlColType.bytes _ => return .bytes
      | .const ``SqlColType.float _ => return .float | .const ``SqlColType.timestamptz _ => return .timestamptz
      | .const ``SqlColType.uuid _ => return .uuid | .const ``SqlColType.jsonb _ => return .jsonb
      | .const ``SqlColType.array _ => return .array (← decodeSqlColType env fuel (← reqArg "SqlColType.array" args 0))
      | .const ``SqlColType.vector _ => return .vector (← decodeNat env fuel (← reqArg "SqlColType.vector" args 0))
      | _ => .error s!"env decoder: expected SqlColType, got `{fn}`"

private def decodeColumnSchema (env : Environment) (fuel : Nat) (e : Expr) : Except String ColumnSchema := do
  let e' ← whnfPure env fuel e
  let fn := e'.getAppFn.consumeMData; let args := e'.getAppArgs
  if !fn.isConstOf ``ColumnSchema.mk then return ← .error s!"env decoder: expected ColumnSchema.mk, got `{fn}`"
  let f (nm : Name) := reqField env ``ColumnSchema.mk nm args
  return {
    name := ← decodeSqlIdent env fuel (← f `name),
    colType := ← decodeSqlColType env fuel (← f `colType),
    nullable := ← decodeBool env fuel (← f `nullable),
    isPrimaryKey := ← decodeBool env fuel (← f `isPrimaryKey),
    isUnique := ← decodeBool env fuel (← f `isUnique),
    isImmutable := ← decodeBool env fuel (← f `isImmutable),
    references? := ← decodeOption env fuel (decodeProd env fuel (decodeSqlIdent env fuel) (decodeSqlIdent env fuel)) (← f `references?),
    onDelete := ← decodeEnum env fuel "OnDeleteAction"
      [(``OnDeleteAction.noAction, .noAction), (``OnDeleteAction.cascade, .cascade), (``OnDeleteAction.setNull, .setNull), (``OnDeleteAction.restrict, .restrict)] (← f `onDelete),
    checkSql? := ← decodeOption env fuel (decodeString env fuel) (← f `checkSql?) }

private def decodeIndexMethod (env : Environment) (fuel : Nat) (e : Expr) : Except String IndexMethod := do
  let e' ← whnfPure env fuel e
  let fn := e'.getAppFn.consumeMData; let args := e'.getAppArgs
  match fn with
  | .const ``IndexMethod.btree _   => return .btree | .const ``IndexMethod.gin _ => return .gin | .const ``IndexMethod.trgm _ => return .trgm
  | .const ``IndexMethod.search _  => return .search (← decodeString env fuel (← reqArg "IndexMethod.search" args 0))
  | .const ``IndexMethod.hnsw _    => return .hnsw (← decodeString env fuel (← reqArg "IndexMethod.hnsw" args 0))
  | .const ``IndexMethod.ivfflat _ => return .ivfflat (← decodeString env fuel (← reqArg "IndexMethod.ivfflat" args 0))
  | _ => .error s!"env decoder: expected IndexMethod, got `{fn}`"

private def decodeIndexSchema (env : Environment) (fuel : Nat) (e : Expr) : Except String IndexSchema := do
  let e' ← whnfPure env fuel e
  let fn := e'.getAppFn.consumeMData; let args := e'.getAppArgs
  if fn.isConstOf ``IndexSchema.ofCols && args.size >= 4 then
    return IndexSchema.ofCols (← decodeList env fuel (decodeSqlIdent env fuel) args[0]!)
      (← decodeBool env fuel args[1]!) (← decodeIndexMethod env fuel args[2]!)
      (← decodeOption env fuel (decodeString env fuel) args[3]!)
  if !fn.isConstOf ``IndexSchema.mk then return ← .error s!"env decoder: expected IndexSchema.mk, got `{fn}`"
  let f (nm : Name) := reqField env ``IndexSchema.mk nm args
  return {
    exprs := ← decodeList env fuel (decodeString env fuel) (← f `exprs),
    isUnique := ← decodeBool env fuel (← f `isUnique),
    method := ← decodeIndexMethod env fuel (← f `method),
    whereSql? := ← decodeOption env fuel (decodeString env fuel) (← f `whereSql?),
    pureCols := ← decodeList env fuel (decodeSqlIdent env fuel) (← f `pureCols) }

private def decodeRlsNarrowKind (env : Environment) (fuel : Nat) (e : Expr) : Except String RlsNarrowKind := do
  let e' ← whnfPure env fuel e
  let fn := e'.getAppFn.consumeMData; let args := e'.getAppArgs
  match fn with
  | .const ``RlsNarrowKind.readMeta _ => return .readMeta
  | .const ``RlsNarrowKind.count _    => return .count
  | .const ``RlsNarrowKind.colRead _  =>
      return .colRead (← decodeList env fuel (decodeProd env fuel (decodeSqlIdent env fuel) (decodeSqlColType env fuel)) (← reqArg "RlsNarrowKind.colRead" args 0))
  | _ => .error s!"env decoder: expected RlsNarrowKind, got `{fn}`"

private def decodeRlsNarrowSchema (env : Environment) (fuel : Nat) (e : Expr) : Except String RlsNarrowSchema := do
  let e' ← whnfPure env fuel e
  let fn := e'.getAppFn.consumeMData; let args := e'.getAppArgs
  if !fn.isConstOf ``RlsNarrowSchema.mk then return ← .error s!"env decoder: expected RlsNarrowSchema.mk, got `{fn}`"
  let f (nm : Name) := reqField env ``RlsNarrowSchema.mk nm args
  return {
    kind := ← decodeRlsNarrowKind env fuel (← f `kind),
    sqlName := ← decodeSqlIdent env fuel (← f `sqlName),
    cols := ← decodeList env fuel (decodeProd env fuel (decodeSqlIdent env fuel) (decodeSqlColType env fuel)) (← f `cols),
    whereSql := ← decodeString env fuel (← f `whereSql) }

private def decodeTableSchema (env : Environment) (fuel : Nat) (e : Expr) : Except String TableSchema := do
  let e' ← whnfPure env fuel e
  let fn := e'.getAppFn.consumeMData; let args := e'.getAppArgs
  if !fn.isConstOf ``TableSchema.mk then return ← .error s!"env decoder: expected TableSchema.mk, got `{fn}`"
  let f (nm : Name) := reqField env ``TableSchema.mk nm args
  let rlsNarrows ← match ctorFieldArg? env ``TableSchema.mk `rlsNarrows args with
    | some a => decodeList env fuel (decodeRlsNarrowSchema env fuel) a
    | none => pure []
  return {
    name := ← decodeSqlIdent env fuel (← f `name),
    columns := ← decodeList env fuel (decodeColumnSchema env fuel) (← f `columns),
    primaryKey := ← decodeList env fuel (decodeSqlIdent env fuel) (← f `primaryKey),
    indexes := ← decodeList env fuel (decodeIndexSchema env fuel) (← f `indexes),
    checks := ← decodeList env fuel (decodeString env fuel) (← f `checks),
    rlsRead? := ← decodeOption env fuel (decodeString env fuel) (← f `rlsRead?),
    rlsInsert? := ← decodeOption env fuel (decodeString env fuel) (← f `rlsInsert?),
    rlsUpdate? := ← decodeOption env fuel (decodeString env fuel) (← f `rlsUpdate?),
    rlsDelete? := ← decodeOption env fuel (decodeString env fuel) (← f `rlsDelete?),
    rlsUpdateTrigger? := ← decodeOption env fuel (decodeString env fuel) (← f `rlsUpdateTrigger?),
    rlsNarrows }

private def decodeRlsFnSchema (env : Environment) (fuel : Nat) (e : Expr) : Except String RlsFnSchema := do
  let e' ← whnfPure env fuel e
  let fn := e'.getAppFn.consumeMData; let args := e'.getAppArgs
  if !fn.isConstOf ``RlsFnSchema.mk then return ← .error s!"env decoder: expected RlsFnSchema.mk, got `{fn}`"
  let f (nm : Name) := reqField env ``RlsFnSchema.mk nm args
  return {
    name := ← decodeString env fuel (← f `name),
    sqlName := ← decodeString env fuel (← f `sqlName),
    paramTypes := ← decodeList env fuel (decodeSqlColType env fuel) (← f `paramTypes),
    bodySql := ← decodeString env fuel (← f `bodySql) }

private def decodeSqlVal (env : Environment) (fuel : Nat) (e : Expr) : Except String SqlVal := do
  let e' ← whnfPure env fuel e
  let fn := e'.getAppFn.consumeMData; let args := e'.getAppArgs
  match fn with
  | .const ``SqlVal.null _    => return .null
  | .const ``SqlVal.int _     => return .int (← decodeInt env fuel (← reqArg "SqlVal.int" args 0))
  | .const ``SqlVal.text _    => return .text (← decodeString env fuel (← reqArg "SqlVal.text" args 0))
  | .const ``SqlVal.bool _    => return .bool (← decodeBool env fuel (← reqArg "SqlVal.bool" args 0))
  | .const ``SqlVal.bytes _   => return .bytes (← decodeByteArray env fuel (← reqArg "SqlVal.bytes" args 0))
  | .const ``SqlVal.float _   => return .float (← decodeUInt64 env fuel (← reqArg "SqlVal.float" args 0))
  | .const ``SqlVal.ofFloat _ => return .ofFloat (← decodeFloat env fuel (← reqArg "SqlVal.ofFloat" args 0))
  | _ => .error s!"env decoder: expected SqlVal, got `{fn}`"

private def decodeSqlExpr (env : Environment) : Nat → Expr → Except String SqlExpr
  | 0, _ => .error "env decoder: fuel exceeded decoding SqlExpr"
  | fuel + 1, e => do
      let e' ← whnfPure env fuel e
      let fn := e'.getAppFn.consumeMData; let args := e'.getAppArgs
      let sub (i : Nat) := reqArg s!"{fn}" args i >>= decodeSqlExpr env fuel
      let decAggKind (x : Expr) := decodeEnum env fuel "SqlAggKind"
        [(``SqlAggKind.count, .count), (``SqlAggKind.sum, .sum), (``SqlAggKind.min, .min), (``SqlAggKind.max, .max),
         (``SqlAggKind.avg, .avg), (``SqlAggKind.arrayAgg, .arrayAgg), (``SqlAggKind.stringAgg, .stringAgg)] x
      match fn with
      | .const ``SqlExpr.litTrue _    => return .litTrue
      | .const ``SqlExpr.litFalse _   => return .litFalse
      | .const ``SqlExpr.col _        => return .col (← decodeSqlIdent env fuel (← reqArg "SqlExpr.col" args 0))
      | .const ``SqlExpr.qualCol _    => return .qualCol (← decodeSqlIdent env fuel (← reqArg "qualCol.0" args 0)) (← decodeSqlIdent env fuel (← reqArg "qualCol.1" args 1))
      | .const ``SqlExpr.param _      => return .param (← decodeSqlVal env fuel (← reqArg "SqlExpr.param" args 0))
      | .const ``SqlExpr.binOp _      =>
          let op ← decodeEnum env fuel "SqlBinOp"
            [(``SqlBinOp.eq, .eq), (``SqlBinOp.ne, .ne), (``SqlBinOp.lt, .lt), (``SqlBinOp.le, .le), (``SqlBinOp.gt, .gt), (``SqlBinOp.ge, .ge),
             (``SqlBinOp.and, .and), (``SqlBinOp.or, .or), (``SqlBinOp.add, .add), (``SqlBinOp.sub, .sub), (``SqlBinOp.mul, .mul)] (← reqArg "binOp.0" args 0)
          return .binOp op (← sub 1) (← sub 2)
      | .const ``SqlExpr.not _        => return .not (← sub 0)
      | .const ``SqlExpr.isNull _     => return .isNull (← sub 0)
      | .const ``SqlExpr.isNotNull _  => return .isNotNull (← sub 0)
      | .const ``SqlExpr.strLen _     => return .strLen (← sub 0)
      | .const ``SqlExpr.lower _      => return .lower (← sub 0)
      | .const ``SqlExpr.upper _      => return .upper (← sub 0)
      | .const ``SqlExpr.like _       => return .like (← sub 0) (← sub 1)
      | .const ``SqlExpr.ilike _      => return .ilike (← sub 0) (← sub 1)
      | .const ``SqlExpr.startsWith _ => return .startsWith (← sub 0) (← sub 1)
      | .const ``SqlExpr.contains _   => return .contains (← sub 0) (← sub 1)
      | .const ``SqlExpr.inList _     => return .inList (← sub 0) (← decodeList env fuel (decodeSqlVal env fuel) (← reqArg "inList.1" args 1))
      | .const ``SqlExpr.fn1 _        =>
          let op ← decodeEnum env fuel "SqlFn1" [(``SqlFn1.neg, .neg), (``SqlFn1.arrLen, .arrLen)] (← reqArg "fn1.0" args 0)
          return .fn1 op (← sub 1)
      | .const ``SqlExpr.fn2 _        =>
          let op ← decodeEnum env fuel "SqlFn2"
            [(``SqlFn2.coalesce, .coalesce), (``SqlFn2.regex, .regex), (``SqlFn2.iregex, .iregex), (``SqlFn2.jsonbGetText, .jsonbGetText),
             (``SqlFn2.jsonbHasKey, .jsonbHasKey), (``SqlFn2.jsonbContains, .jsonbContains), (``SqlFn2.arrElemIn, .arrElemIn),
             (``SqlFn2.arrContains, .arrContains), (``SqlFn2.arrOverlaps, .arrOverlaps), (``SqlFn2.trgmSim, .trgmSim),
             (``SqlFn2.vecCosine, .vecCosine), (``SqlFn2.vecL2, .vecL2), (``SqlFn2.vecIp, .vecIp)] (← reqArg "fn2.0" args 0)
          return .fn2 op (← sub 1) (← sub 2)
      | .const ``SqlExpr.ftsMatch _   => return .ftsMatch (← decodeSqlIdent env fuel (← reqArg "ftsMatch.0" args 0)) (← decodeList env fuel (decodeSqlIdent env fuel) (← reqArg "ftsMatch.1" args 1)) (← sub 2)
      | .const ``SqlExpr.ftsRank _    => return .ftsRank (← decodeSqlIdent env fuel (← reqArg "ftsRank.0" args 0)) (← decodeList env fuel (decodeSqlIdent env fuel) (← reqArg "ftsRank.1" args 1)) (← sub 2)
      | .const ``SqlExpr.existsSubquery _ => return .existsSubquery (← decodeSqlIdent env fuel (← reqArg "exists.0" args 0)) (← decodeSqlIdent env fuel (← reqArg "exists.1" args 1)) (← sub 2)
      | .const ``SqlExpr.rlsFnCall0 _ => return .rlsFnCall0 (← decodeSqlIdent env fuel (← reqArg "rlsFnCall0.0" args 0)) (← sub 1)
      | .const ``SqlExpr.rlsFnCall _  => return .rlsFnCall (← decodeSqlIdent env fuel (← reqArg "rlsFnCall.0" args 0)) (← sub 1) (← sub 2)
      | .const ``SqlExpr.rlsArgPair _ => return .rlsArgPair (← sub 0) (← sub 1)
      | .const ``SqlExpr.groupAgg _   =>
          let op ← decodeEnum env fuel "SqlGroupAggOp"
            [(``SqlGroupAggOp.count, .count), (``SqlGroupAggOp.sum, .sum), (``SqlGroupAggOp.min, .min), (``SqlGroupAggOp.max, .max)] (← reqArg "groupAgg.0" args 0)
          return .groupAgg op (← decodeOption env fuel (decodeSqlIdent env fuel) (← reqArg "groupAgg.1" args 1))
      | .const ``SqlExpr.aggExpr _    => return .aggExpr (← decAggKind (← reqArg "aggExpr.0" args 0)) (← decodeOption env fuel (decodeSqlIdent env fuel) (← reqArg "aggExpr.1" args 1))
      | .const ``SqlExpr.aggFiltered _ => return .aggFiltered (← decAggKind (← reqArg "aggFiltered.0" args 0)) (← decodeOption env fuel (decodeSqlIdent env fuel) (← reqArg "aggFiltered.1" args 1)) (← sub 2)
      | .const ``SqlExpr.aggString _  => return .aggString (← decodeSqlIdent env fuel (← reqArg "aggString.0" args 0)) (← decodeSqlVal env fuel (← reqArg "aggString.1" args 1))
      | _ => .error s!"env decoder: expected SqlExpr, got `{fn}`"

private def decodeBackfillQuery (env : Environment) (fuel : Nat) (e : Expr) : Except String SqlQuery := do
  let e' ← whnfPure env fuel e
  let fn := e'.getAppFn.consumeMData; let args := e'.getAppArgs
  if fn.isConstOf ``SqlQuery.update && args.size >= 4 then
    return .update (← decodeSqlIdent env fuel args[0]!)
      (← decodeList env fuel (decodeProd env fuel (decodeSqlIdent env fuel) (decodeSqlExpr env fuel)) args[1]!)
      (← decodeSqlExpr env fuel args[2]!) (← decodeList env fuel (decodeSqlIdent env fuel) args[3]!)
  else .error s!"env decoder: expected SqlQuery.update in DbConfig.backfills, got `{fn}`"

def decodeDbConfig (env : Environment) (cfgConst : Name) : Except String DbConfig := do
  let e' ← whnfPure env defaultFuel (Expr.const cfgConst [])
  let fn := e'.getAppFn.consumeMData; let args := e'.getAppArgs
  if !fn.isConstOf ``DbConfig.mk then
    return ← .error s!"env decoder: expected `{cfgConst}` to unfold to `DbConfig.mk`, got `{fn}`"
  let f (nm : Name) := reqField env ``DbConfig.mk nm args
  let fl := defaultFuel
  return {
    name := ← decodeString env fl (← f `name),
    endpoint := ← decodeDbEndpoint env fl (← f `endpoint),
    devFallback? := ← decodeOption env fl (decodeDbEndpoint env fl) (← f `devFallback?),
    envEndpoints? := ← decodeOption env fl (decodeEnvMap env fl (decodeDbEndpoint env fl)) (← f `envEndpoints?),
    isManaged := ← decodeBool env fl (← f `isManaged),
    tables := ← decodeList env fl (decodeTableSchema env fl) (← f `tables),
    backfills := ← decodeList env fl (decodeBackfillQuery env fl) (← f `backfills),
    isDynamicExternal := ← decodeBool env fl (← f `isDynamicExternal),
    extensions := ← decodeList env fl (decodeString env fl) (← f `extensions),
    migrationEndpoint? := ← decodeOption env fl (decodeDbEndpoint env fl) (← f `migrationEndpoint?),
    migrationEnvEndpoints? := ← decodeOption env fl (decodeEnvMap env fl (decodeDbEndpoint env fl)) (← f `migrationEnvEndpoints?),
    rlsFns := ← decodeList env fl (decodeRlsFnSchema env fl) (← f `rlsFns) }

end Js
end
