module
prelude
public import Qed.Prelude
public import Qed.Runtime.AppCore
public import Qed.Syntax
import all Qed.Runtime.AppCore

@[expose] public section

namespace Qed

@[inline] def LocalDef.of {S M O : Type} [ToJson S] [FromJson S] [ToJson O] (id : String) (init : S) (view : S → Html M) (update : S → M → S × Option O)
    (hvalid : ∀ s, Html.valid (view s) = true := by qedProveValidHtml) : LocalDef := LocalDef.ofCore id init view update hvalid
@[inline] def LocalDef.ofSimple {S M : Type} [ToJson S] [FromJson S] (id : String) (init : S) (view : S → Html M) (update : S → M → S)
    (hvalid : ∀ s, Html.valid (view s) = true := by qedProveValidHtml) : LocalDef := LocalDef.ofSimpleCore id init view update hvalid
@[inline] def LocalDef.ofProps {P S M O : Type} [FromJson P] [ToJson S] [FromJson S] [ToJson O] (id : String) (init : S) (view : P → S → Html M) (update : P → S → M → S × Option O)
    (hvalid : ∀ p s, Html.valid (view p s) = true := by qedProveValidHtml) : LocalDef := LocalDef.ofPropsCore id init view update hvalid

theorem LocalDef.of_view_roundtrip {S M O : Type} [LawfulJson S] [ToJson O] (id : String) (init s : S) (view : S → Html M)
    (update : S → M → S × Option O) (hvalid : ∀ x, Html.valid (view x) = true) (hdepth : LawfulJson.depthBound S ≤ 64) :
    (LocalDef.of id init view update hvalid).view (Json.render (toJson s)) =
      (view s).map (fun m => { run := fun st => let (s', o) := update (((Json.parse st).bind FromJson.fromJson).toOption.getD init) m
        (Json.render (ToJson.toJson s'), o.map fun x => Json.render (ToJson.toJson x)) }) := by
  simp only [LocalDef.of, LocalDef.ofCore, LocalDef.wrapView, LocalDef.decode_toJson_eq s init hdepth]; rfl

theorem LocalDef.ofProps_view_roundtrip {P S M O : Type} [LawfulJson P] [LawfulJson S] [ToJson O] (id : String) (init s : S) (p : P)
    (view : P → S → Html M) (update : P → S → M → S × Option O) (hvalid : ∀ p x, Html.valid (view p x) = true)
    (hdepthP : LawfulJson.depthBound P ≤ 64) (hdepthS : LawfulJson.depthBound S ≤ 64) :
    (LocalDef.ofProps id init view update hvalid).viewForProps (Json.render (toJson p)) (Json.render (toJson s)) =
      (view p s).map (fun m => { run := fun st => let (next, out) := update p (((Json.parse st).bind FromJson.fromJson).toOption.getD init) m
        (Json.render (toJson next), out.map (Json.render ∘ toJson)) }) := by
  simp only [LocalDef.viewForProps, LocalDef.ofProps, LocalDef.ofPropsCore, LocalDef.wrapView, Option.map_some, Option.getD_some]
  rw [LawfulJson.parse_render_toJson p hdepthP]; simp only [LocalDef.decode_toJson_eq s init hdepthS]

namespace Internal
@[inline] def mkApp (init : Model) (update : Model → Msg → Model × Cmd Msg) (template : View Model Msg) (start : Cmd Msg := .none)
    (locals : List LocalDef := []) (styles : List Style := []) (onPort : Option (String → String → Option Msg) := none)
    (onSession : Option (Option String → Msg) := none) (valid_view : ∀ m, Html.valid (View.render template m) = true := by qedProveValidHtml) : App Model Msg :=
  mkAppCore init update template start locals styles onPort onSession valid_view
@[inline] def mkRoutedApp {R : Type} [Router R] [Inhabited R] (init : Model) (update : Model → Msg → Model × Cmd Msg) (template : View Model Msg)
    (onRoute : R → Msg) (start : Cmd Msg := .none) (locals : List LocalDef := []) (styles : List Style := [])
    (onPort : Option (String → String → Option Msg) := none) (onSession : Option (Option String → Msg) := none)
    (valid_view : ∀ m, Html.valid (View.render template m) = true := by qedProveValidHtml) : App Model Msg :=
  mkRoutedAppCore init update template onRoute start locals styles onPort onSession valid_view
defAppProjSimps mkApp (init : Model) (u : Model → Msg → Model × Cmd Msg) (t : View Model Msg) (s l st p os hv) => mkApp init u t s l st p os hv with
  [init := (init, s), update := u, template := t, dehydrate := fun _ => "", rehydrate := fun _ => none, styles := st, locals := l, ssrStatus := fun _ => 200, headFor := fun _ => {}]
defAppProjSimps mkRoutedApp {R : Type} [Router R] [Inhabited R] (init : Model) (u : Model → Msg → Model × Cmd Msg) (t : View Model Msg) (r : R → Msg) (s l st p os hv) =>
  mkRoutedApp init u t r s l st p os hv with [init := (init, s), update := u, template := t, dehydrate := fun _ => "", rehydrate := fun _ => none, styles := st, locals := l, ssrStatus := fun _ => 200, headFor := fun _ => {}]
@[reducible, inline] def App.withDehydrate {Model Msg : Type} (d : Dehydrate Model) (app : App Model Msg)
    (hview : ∀ m, View.render app.template (d.project m) = View.render app.template m := by qedProveDehydrateView) : App Model Msg := App.withDehydrateCore d app hview
defAppProjSimps App.withDehydrate (d : Dehydrate Model) (app : App Model Msg) (hv) => App.withDehydrate d app hv with
  [init := app.init, update := app.update, template := app.template, dehydrate := d.dehydrate, rehydrate := d.rehydrate, styles := app.styles, locals := app.locals, ssrStatus := app.ssrStatus, headFor := app.headFor]
@[simp] theorem App.withDehydrate_rehydrate_dehydrate (d : Dehydrate Model) (app : App Model Msg) (hv) (m : Model) :
    (App.withDehydrate d app hv).rehydrate ((App.withDehydrate d app hv).dehydrate m) = some (d.project m) := d.round_trip m
@[reducible, inline] def App.withFullDehydrate {Model Msg : Type} [LawfulJson Model] (app : App Model Msg) : App Model Msg := App.withDehydrateCore Dehydrate.full app (fun _ => rfl)
defAppProjSimps App.withFullDehydrate {Model Msg : Type} [LawfulJson Model] (app : App Model Msg) => App.withFullDehydrate app with
  [init := app.init, update := app.update, template := app.template, dehydrate := Dehydrate.full.dehydrate, rehydrate := Dehydrate.full.rehydrate, styles := app.styles, locals := app.locals, ssrStatus := app.ssrStatus, headFor := app.headFor]
@[simp] theorem App.withFullDehydrate_rehydrate_dehydrate {Model Msg : Type} [LawfulJson Model] (app : App Model Msg) (m : Model) :
    (App.withFullDehydrate app).rehydrate ((App.withFullDehydrate app).dehydrate m) = some m :=
  App.withDehydrateCore_rehydrate_dehydrate Dehydrate.full app (fun _ => rfl) m
end Internal

set_option linter.unusedVariables false in
@[inline] def App.guardRehydrate {Model Msg : Type} (Inv : Model → Prop) [DecidablePred Inv] (app : App Model Msg)
    (hpres : ∀ m m', Inv m → app.rehydrate (app.dehydrate m) = some m' → Inv m' := by qedProveDehydrateInv) : App Model Msg := App.guardRehydrateCore Inv app hpres
defAppProjSimps App.guardRehydrate {Model Msg : Type} (Inv : Model → Prop) [DecidablePred Inv] (app : App Model Msg) (hp) =>
  App.guardRehydrate Inv app hp with [init := app.init, update := app.update, template := app.template, dehydrate := app.dehydrate, rehydrate := fun s => match app.rehydrate s with | some m => if decide (Inv m) then some m else none | none => none, styles := app.styles, locals := app.locals, ssrStatus := app.ssrStatus, headFor := app.headFor]
theorem App.guardRehydrate_sound {Model Msg : Type} (Inv : Model → Prop) [DecidablePred Inv] (app : App Model Msg) (hp) (raw : String) (m' : Model)
    (h : (App.guardRehydrate Inv app hp).rehydrate raw = some m') : Inv m' := (App.guardRehydrate_step_eq_some Inv app.rehydrate h).2
theorem App.guardRehydrate_complete {Model Msg : Type} (Inv : Model → Prop) [DecidablePred Inv] (app : App Model Msg) (hp) (m : Model) (hm : Inv m) :
    (App.guardRehydrate Inv app hp).rehydrate ((App.guardRehydrate Inv app hp).dehydrate m) = app.rehydrate (app.dehydrate m) := by
  dsimp only [App.guardRehydrate, App.guardRehydrateCore]; cases hr : app.rehydrate (app.dehydrate m) with | none => rfl | some m' => simp [decide_eq_true (hp m m' hm hr)]

end Qed

end
