module
prelude
public import Qed.Prelude
public import Qed.Runtime.Cmd
public import Qed.Runtime.LocalCore
public import Qed.Render
public import Qed.View.Core
public import Qed.Router.Basic
public import Qed.Proto.Lawful
public meta import Init.Data.ToString.Name

@[expose] public section

namespace Qed

def decodeRouteSegs [Router R] (segs : List String) : Except String R := (Router.parse segs).elim (.error "invalid route") .ok
instance [Router R] : ToJson R := .ofEquiv Router.print
instance [Router R] : FromJson R := .ofRetract decodeRouteSegs
instance [Router R] : LawfulJson R := .ofRetract Router.print decodeRouteSegs fun r => by simp [decodeRouteSegs, Router.round_trip]
instance [Router R] : NonNullJson R := ⟨nofun⟩
instance [Router R] : ToProto R := .ofEquiv Router.print
instance [Router R] : FromProto R := .ofRetract decodeRouteSegs
instance [Router R] : LawfulProto R := .ofRetract Router.print decodeRouteSegs fun r => by simp [decodeRouteSegs, Router.round_trip]
instance (priority := low) {α : Type} [LawfulJson α] : LawfulKey α where
  toKey a := Json.render (toJson a)
  injective a₁ a₂ h := Except.ok.inj <|
    (h ▸ LawfulJson.parse_render_toJson a₁ (maxDepth := LawfulJson.depthBound α) (Nat.le_refl _)).symm.trans
      (LawfulJson.parse_render_toJson a₂ (maxDepth := LawfulJson.depthBound α) (Nat.le_refl _))

structure HeadMeta where
  (title description : Option String := none) (metaTags : List (String × String) := []) (canonical redirect : Option String := none)
deriving Inhabited, DecidableEq

structure App (Model Msg : Type) where
  private mk ::
  (init : Model × Cmd Msg) (update : Model → Msg → Model × Cmd Msg) (template : View Model Msg)
  (onUrlChange : Option (String → Msg) := none) (onSession : Option (Option String → Msg) := none)
  (onHydrate : Model → Cmd Msg := fun _ => .none) (locals : List LocalDef := [])
  (onPort : Option (String → String → Option Msg) := none)
  (dehydrate : Model → String := fun _ => "") (rehydrate : String → Option Model := fun _ => none)
  (styles : List Style := []) (stylesheets : List String := [])
  (headFor : Model → HeadMeta := fun _ => {}) (ssrStatus : Model → Nat := fun _ => 200)
  (valid_view : ∀ m, Html.valid (View.render template m) = true)
  (dehydrate_view : ∀ m m', rehydrate (dehydrate m) = some m' → View.render template m' = View.render template m := by intro _ _ h; cases h)

def App.view (app : App Model Msg) (m : Model) : Html Msg := View.render app.template m

declare_syntax_cat appProjPair
syntax ident " := " term : appProjPair
macro "defAppProjSimps " pre:ident binders:bracketedBinder* " => " lhs:term " with " "[" pairs:appProjPair,* "]" : command => do
  let cmds ← pairs.getElems.mapM fun
    | `(appProjPair| $fld:ident := $rhs:term) => `(command| @[simp, cbv_eval] theorem $(Lean.mkIdentFrom pre (pre.getId.appendAfter ("_" ++ fld.getId.eraseMacroScopes.toString))) $binders* : ($lhs).$fld = $rhs := by first | rfl | simp [$pre:term])
    | _ => Lean.Macro.throwUnsupported
  return ⟨Lean.mkNullNode cmds⟩
macro "defAppProjSimps " pre:ident binders:bracketedBinder* " => " lhs:term " preserves " app:ident : command =>
  `(command| defAppProjSimps $pre $binders* => $lhs with [init := ($app).init, update := ($app).update, template := ($app).template, dehydrate := ($app).dehydrate, rehydrate := ($app).rehydrate, styles := ($app).styles, locals := ($app).locals, ssrStatus := ($app).ssrStatus, headFor := ($app).headFor])

end Qed
end
public section
namespace Qed

namespace Internal
def mkAppCore (init : Model) (update : Model → Msg → Model × Cmd Msg) (template : View Model Msg) (start : Cmd Msg := .none)
    (locals : List LocalDef := []) (styles : List Style := []) (onPort : Option (String → String → Option Msg) := none)
    (onSession : Option (Option String → Msg) := none) (valid_view : ∀ m, Html.valid (View.render template m) = true) : App Model Msg :=
  { init := (init, start), update, template, locals, styles, onPort, onSession, valid_view }
defAppProjSimps mkAppCore (init : Model) (u : Model → Msg → Model × Cmd Msg) (t : View Model Msg) (s l st p os hv) => mkAppCore init u t s l st p os hv with
  [init := (init, s), update := u, template := t, dehydrate := fun _ => "", rehydrate := fun _ => none, styles := st, locals := l, ssrStatus := fun _ => 200, headFor := fun _ => {}]
@[noinline, nospecialize] def mkRoutedAppCore {R : Type} [Router R] [Inhabited R] (init : Model) (update : Model → Msg → Model × Cmd Msg) (template : View Model Msg)
    (onRoute : R → Msg) (start : Cmd Msg := .none) (locals : List LocalDef := []) (styles : List Style := [])
    (onPort : Option (String → String → Option Msg) := none) (onSession : Option (Option String → Msg) := none)
    (valid_view : ∀ m, Html.valid (View.render template m) = true) : App Model Msg :=
  { mkAppCore init update template start locals styles onPort onSession valid_view with onUrlChange := some fun p => onRoute ((Router.fromURL p).getD default) }
defAppProjSimps mkRoutedAppCore {R : Type} [Router R] [Inhabited R] (init : Model) (u : Model → Msg → Model × Cmd Msg) (t : View Model Msg) (r : R → Msg) (s l st p os hv) =>
  mkRoutedAppCore init u t r s l st p os hv with [init := (init, s), update := u, template := t, dehydrate := fun _ => "", rehydrate := fun _ => none, styles := st, locals := l, ssrStatus := fun _ => 200, headFor := fun _ => {}]
def App.setInitAndUpdate (app : App Model Msg) (init : Model × Cmd Msg) (u : Model → Msg → Model × Cmd Msg) : App Model Msg := { app with init, update := u }
defAppProjSimps App.setInitAndUpdate (app : App Model Msg) (i : Model × Cmd Msg) (u : Model → Msg → Model × Cmd Msg) => App.setInitAndUpdate app i u with
  [init := i, update := u, template := app.template, dehydrate := app.dehydrate, rehydrate := app.rehydrate, styles := app.styles, locals := app.locals, ssrStatus := app.ssrStatus, headFor := app.headFor]
def App.setInitUpdateHydrate (app : App Model Msg) (init : Model × Cmd Msg) (u : Model → Msg → Model × Cmd Msg) (onHydrate : Model → Cmd Msg) : App Model Msg := { app with init, update := u, onHydrate }
defAppProjSimps App.setInitUpdateHydrate (app : App Model Msg) (i : Model × Cmd Msg) (u : Model → Msg → Model × Cmd Msg) (oh : Model → Cmd Msg) => App.setInitUpdateHydrate app i u oh with
  [init := i, update := u, template := app.template, dehydrate := app.dehydrate, rehydrate := app.rehydrate, styles := app.styles, locals := app.locals, ssrStatus := app.ssrStatus, headFor := app.headFor]

@[noinline, nospecialize] def App.liftModel {Model Model' Msg : Type} (embed : Model → Model') (proj : Model' → Model)
    (hproj : ∀ m, proj (embed m) = m) (u : Model' → Msg → Model' × Cmd Msg) (app : App Model Msg) : App Model' Msg where
  init := (embed app.init.1, app.init.2); update := u; template := app.template.mapScope proj
  onUrlChange := app.onUrlChange; onSession := app.onSession; onHydrate := app.onHydrate ∘ proj
  locals := app.locals; onPort := app.onPort; dehydrate := app.dehydrate ∘ proj
  rehydrate := fun raw => (app.rehydrate raw).map embed; styles := app.styles; stylesheets := app.stylesheets
  headFor := app.headFor ∘ proj; ssrStatus := app.ssrStatus ∘ proj
  valid_view := fun st => by rw [View.render_mapScope]; exact app.valid_view (proj st)
  dehydrate_view := fun st st' h => by rcases Option.map_eq_some_iff.1 h with ⟨m', hm', rfl⟩; simp only [View.render_mapScope, hproj]; exact app.dehydrate_view (proj st) m' hm'
defAppProjSimps App.liftModel {Model Model' Msg : Type} (embed : Model → Model') (proj : Model' → Model) (hproj : ∀ m, proj (embed m) = m) (u : Model' → Msg → Model' × Cmd Msg) (app : App Model Msg) =>
  App.liftModel embed proj hproj u app with [init := (embed app.init.1, app.init.2), update := u, template := app.template.mapScope proj, dehydrate := app.dehydrate ∘ proj, rehydrate := fun raw => (app.rehydrate raw).map embed, styles := app.styles, locals := app.locals, ssrStatus := app.ssrStatus ∘ proj, headFor := app.headFor ∘ proj]

def App.withStylesheets (sheets : List String) (app : App Model Msg) : App Model Msg := { app with stylesheets := app.stylesheets ++ sheets }
defAppProjSimps App.withStylesheets (sheets : List String) (app : App Model Msg) => App.withStylesheets sheets app preserves app
end Internal

end Qed
end
@[expose] public section
namespace Qed

structure Dehydrate (Model : Type) where
  (project : Model → Model := id) (dehydrate : Model → String) (rehydrate : String → Option Model)
  (round_trip : ∀ m, rehydrate (dehydrate m) = some (project m))

namespace Dehydrate
@[noinline, nospecialize] def parseLawful (α : Type) [LawfulJson α] (s : String) : Option α := ((Json.parse s (max 64 (LawfulJson.depthBound α))).bind fromJson).toOption
theorem parseLawful_render {α : Type} [LawfulJson α] (a : α) : parseLawful α (Json.render (toJson a)) = some a := by
  simp [parseLawful, LawfulJson.parse_render_toJson a (Nat.le_max_right 64 _), Except.toOption]
@[noinline, nospecialize] def full {Model : Type} [LawfulJson Model] : Dehydrate Model := ⟨id, fun m => Json.render (toJson m), parseLawful Model, parseLawful_render⟩
@[noinline, nospecialize] def slice {Model α : Type} [LawfulJson α] (init : Model) (get : Model → α) (set : Model → α → Model) : Dehydrate Model :=
  ⟨fun m => set init (get m), fun m => Json.render (toJson (get m)), fun s => (parseLawful α s).map (set init), fun m => by simp [parseLawful_render]⟩
@[noinline, nospecialize] def const {Model : Type} (init : Model) : Dehydrate Model := slice (α := Unit) init (fun _ => ()) (fun m _ => m)
@[simp] theorem full_project {Model : Type} [LawfulJson Model] (m : Model) : (full : Dehydrate Model).project m = m := rfl
@[simp] theorem slice_project {Model α : Type} [LawfulJson α] (init : Model) (get : Model → α) (set : Model → α → Model) (m : Model) : (slice init get set).project m = set init (get m) := rfl
@[simp] theorem const_project {Model : Type} (init m : Model) : (const init).project m = init := rfl
theorem dehydrate_view_of_project {Model Msg : Type} (d : Dehydrate Model) (tmpl : View Model Msg)
    (hproj : ∀ m, View.render tmpl (d.project m) = View.render tmpl m) :
    ∀ m m', d.rehydrate (d.dehydrate m) = some m' → View.render tmpl m' = View.render tmpl m := fun m m' h => by rw [d.round_trip m] at h; cases h; exact hproj m
end Dehydrate

end Qed
end
public section
namespace Qed

namespace Internal
@[noinline, nospecialize] def App.withDehydrateCore {Model Msg : Type} (d : Dehydrate Model) (app : App Model Msg)
    (hview : ∀ m, View.render app.template (d.project m) = View.render app.template m) : App Model Msg :=
  { app with dehydrate := d.dehydrate, rehydrate := d.rehydrate, dehydrate_view := Dehydrate.dehydrate_view_of_project d app.template hview }
defAppProjSimps App.withDehydrateCore (d : Dehydrate Model) (app : App Model Msg) (hv) => App.withDehydrateCore d app hv with
  [init := app.init, update := app.update, template := app.template, dehydrate := d.dehydrate, rehydrate := d.rehydrate, styles := app.styles, locals := app.locals, ssrStatus := app.ssrStatus, headFor := app.headFor]
@[simp] theorem App.withDehydrateCore_rehydrate_dehydrate {Model Msg : Type} (d : Dehydrate Model) (app : App Model Msg) (hv) (m : Model) :
    (App.withDehydrateCore d app hv).rehydrate ((App.withDehydrateCore d app hv).dehydrate m) = some (d.project m) := d.round_trip m
theorem App.dehydrate_preserves_of_project {Model Msg : Type} (Inv : Model → Prop) (app : App Model Msg) (proj : Model → Model)
    (hrt : ∀ m, app.rehydrate (app.dehydrate m) = some (proj m)) (hproj : ∀ m, Inv m → Inv (proj m)) :
    ∀ m m', Inv m → app.rehydrate (app.dehydrate m) = some m' → Inv m' := fun m m' hm hr => by rw [hrt m] at hr; cases hr; exact hproj m hm
end Internal

theorem App.guardRehydrate_step_eq_some {Model : Type} (Inv : Model → Prop) [DecidablePred Inv] (rehydrate : String → Option Model) {raw : String} {m' : Model}
    (h : (match rehydrate raw with | some m => if decide (Inv m) then some m else none | none => none) = some m') : rehydrate raw = some m' ∧ Inv m' := by
  cases hr : rehydrate raw with | none => simp [hr] at h | some m => simp only [hr] at h; split at h <;> simp at h; subst h; exact ⟨rfl, of_decide_eq_true ‹_›⟩

set_option linter.unusedVariables false in
@[noinline, nospecialize] def App.guardRehydrateCore {Model Msg : Type} (Inv : Model → Prop) [DecidablePred Inv] (app : App Model Msg)
    (hpres : ∀ m m', Inv m → app.rehydrate (app.dehydrate m) = some m' → Inv m') : App Model Msg :=
  { app with rehydrate := fun s => match app.rehydrate s with | some m => if decide (Inv m) then some m else none | none => none
             dehydrate_view := fun m m' h => app.dehydrate_view m m' (App.guardRehydrate_step_eq_some Inv app.rehydrate h).1 }
defAppProjSimps App.guardRehydrateCore {Model Msg : Type} (Inv : Model → Prop) [DecidablePred Inv] (app : App Model Msg) (hp) =>
  App.guardRehydrateCore Inv app hp with [init := app.init, update := app.update, template := app.template, dehydrate := app.dehydrate, rehydrate := fun s => match app.rehydrate s with | some m => if decide (Inv m) then some m else none | none => none, styles := app.styles, locals := app.locals, ssrStatus := app.ssrStatus, headFor := app.headFor]

def App.withHead (f : Model → HeadMeta) (app : App Model Msg) : App Model Msg := { app with headFor := f }
def App.withSsrStatus (f : Model → Nat) (app : App Model Msg) : App Model Msg := { app with ssrStatus := f }
defAppProjSimps App.withHead (f : Model → HeadMeta) (app : App Model Msg) => App.withHead f app with
  [init := app.init, update := app.update, template := app.template, dehydrate := app.dehydrate, rehydrate := app.rehydrate, styles := app.styles, locals := app.locals, ssrStatus := app.ssrStatus, headFor := f]
defAppProjSimps App.withSsrStatus (f : Model → Nat) (app : App Model Msg) => App.withSsrStatus f app with
  [init := app.init, update := app.update, template := app.template, dehydrate := app.dehydrate, rehydrate := app.rehydrate, styles := app.styles, locals := app.locals, ssrStatus := f, headFor := app.headFor]

end Qed
end
@[expose] public section
namespace Qed

namespace KeyedLifecycle
def composeKey {PModel CModel Props : Type} (getKey : PModel → String) (getProps : PModel → Option Props)
    (getState : PModel → CModel) (childKey : Props → CModel → String) (pm : PModel) : String :=
  let pk := getKey pm
  if pk.isEmpty then "" else match getProps pm with
    | none => "" | some p => let ck := childKey p (getState pm); if ck.isEmpty then "" else pk ++ "|" ++ ck
end KeyedLifecycle

@[noinline, nospecialize] def LocalDef.wrapView {S M O : Type} [ToJson S] [FromJson S] [ToJson O] (init : S) (view : S → Html M) (update : S → M → S × Option O) : String → Html LocalMsg :=
  let dec (s : String) : S := ((Json.parse s).bind FromJson.fromJson).toOption.getD init
  fun s => (view (dec s)).map fun m => { run := fun st => let (s', o) := update (dec st) m; (Json.render (ToJson.toJson s'), o.map (Json.render ∘ toJson)) }

@[noinline, nospecialize] def LocalDef.ofCore {S M O : Type} [ToJson S] [FromJson S] [ToJson O] (id : String) (init : S) (view : S → Html M) (update : S → M → S × Option O)
    (hvalid : ∀ s, Html.valid (view s) = true) : LocalDef :=
  { id, init := Json.render (ToJson.toJson init), view := LocalDef.wrapView init view update, valid_view := ⟨fun _ => by simpa [LocalDef.wrapView, Html.valid] using hvalid _, trivial⟩ }

@[noinline, nospecialize] def LocalDef.ofSimpleCore {S M : Type} [ToJson S] [FromJson S] (id : String) (init : S) (view : S → Html M) (update : S → M → S)
    (hvalid : ∀ s, Html.valid (view s) = true) : LocalDef :=
  LocalDef.ofCore (O := String) id init view (fun s m => (update s m, none)) hvalid

@[noinline, nospecialize] def LocalDef.ofPropsCore {P S M O : Type} [FromJson P] [ToJson S] [FromJson S] [ToJson O] (id : String) (init : S) (view : P → S → Html M) (update : P → S → M → S × Option O)
    (hvalid : ∀ p s, Html.valid (view p s) = true) : LocalDef :=
  { id, init := Json.render (toJson init), view := fun _ => .text ""
    viewProps := some fun props => match (Json.parse props).bind (FromJson.fromJson (α := P)) with
      | .error e => fun _ => .text s!"Invalid component props: {e}" | .ok p => LocalDef.wrapView init (view p) (update p)
    valid_view := ⟨fun _ => rfl, fun props _ => by dsimp only; cases (Json.parse props).bind (FromJson.fromJson (α := P)) with | error _ => rfl | ok p => simpa [LocalDef.wrapView, Html.valid] using hvalid p _⟩ }
end Qed

end
