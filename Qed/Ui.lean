module
prelude
public import Qed.Client

@[expose] public section

namespace Qed.Ui
open Qed

/-! ## Design Token Theme (`Qed.Ui.Theme`) -/

/-- Default design token theme (`Qed.Ui.Theme`) with kernel-verified light/dark
    WCAG 2.2 AA/AAA contrast, zero-specificity `:where(...)` base resets, and default accessible
    styling for `<Schema.Form>`. -/
style Theme:
  -- Light surface & neutral tokens
  color bg           = #ffffff
  color surface      = #ffffff
  color subtle       = #f4f4f5
  color text         = #09090b
  color muted        = #52525b
  color border       = #e4e4e7
  color borderCtrl   = #71717a

  -- Primary monochrome & semantic accents (deuteranopia-safe teal success)
  color primary      = #18181b
  color primaryHover = #27272a
  color primaryFg    = #fafafa
  color primaryBg    = #f4f4f5
  color info         = #1d4ed8
  color infoBg       = #eff6ff
  color danger       = #b91c1c
  color dangerHover  = #991b1b
  color dangerFg     = #fafafa
  color dangerBg     = #fef2f2
  color success      = #0f766e
  color successBg    = #f0fdfa
  color warning      = #b45309
  color warningBg    = #fffbeb
  color focus        = #18181b

  -- Spacing, radius, sizing, typography, and motion scale
  len   spaceXs      = 0.25rem
  len   spaceSm      = 0.5rem
  len   spaceMd      = 0.75rem
  len   spaceLg      = 1rem
  len   spaceXl      = 1.5rem
  len   radiusSm     = 0.25rem
  len   radius       = 0.375rem
  len   radiusLg     = 0.5rem
  len   radiusPill   = 999px
  len   ctrlHeight   = 2.25rem
  len   ctrlFont     = 0.875rem
  num   lineHeight        = 1.5
  num   headingLineHeight = 1.2
  font  fontSans     = system-ui, -apple-system, BlinkMacSystemFont, "Segoe UI", sans-serif
  font  fontDisplay  = Georgia, Cambria, "Times New Roman", Times, serif
  font  fontMono     = ui-monospace, SFMono-Regular, Menlo, Monaco, Consolas, monospace
  time  fast         = 150ms

  -- Dark mode overrides
  dark:
    color bg           = #09090b
    color surface      = #18181b
    color subtle       = #27272a
    color text         = #fafafa
    color muted        = #a1a1aa
    color border       = #27272a
    color borderCtrl   = #71717a
    color primary      = #fafafa
    color primaryHover = #e4e4e7
    color primaryFg    = #18181b
    color primaryBg    = #27272a
    color info         = #93c5fd
    color infoBg       = #172554
    color danger       = #f87171
    color dangerHover  = #fca5a5
    color dangerFg     = #18181b
    color dangerBg     = #3f1517
    color success      = #2dd4bf
    color successBg    = #0b2928
    color warning      = #fbbf24
    color warningBg    = #2e1f06
    color focus        = #d4d4d8

  -- Zero-specificity base resets (`:where(...)` keeps user styles cleanly overridable)
  reset :root:
    color-scheme: light dark
  reset [data-theme="dark"]:
    color-scheme: dark
  reset [data-theme="light"]:
    color-scheme: light
  reset :where(*), :where(*)::before, :where(*)::after:
    box-sizing: border-box
  reset body:
    margin: 0
    background-color: bg
    color: text
    font-family: fontSans
    line-height: lineHeight
    overflow-wrap: break-word
  reset h1, h2:
    font-family: fontDisplay
    line-height: headingLineHeight
    letter-spacing: -0.015em
    margin-top: 0
    text-wrap: balance
  reset h3, h4, h5, h6:
    font-family: fontSans
    line-height: 1.3
    margin-top: 0
    text-wrap: balance
  reset p:
    text-wrap: pretty
  reset code, pre:
    font-family: fontMono
    font-variant-numeric: tabular-nums
  reset a:
    color: primary
    text-decoration: underline
    text-underline-offset: 0.18em
    text-decoration-thickness: 1px
  reset a:hover:
    color: primaryHover
    text-decoration-thickness: 2px
  reset :is(a, button, input, select, textarea, summary):focus-visible:
    outline: 2px solid focus
    outline-offset: 2px

  -- Touch-target & mobile auto-zoom adaptation (WCAG 2.2 SC 2.5.8)
  reset @media (pointer: coarse):
    :where(.qed-form input:not([type="checkbox"]):not([type="radio"]), .qed-form select, .qed-form textarea, .qed-submit):
      min-height: 2.75rem
      font-size: 1rem
    :where(.qed-radios):
      min-height: 2.75rem
    :where(.qed-radios label, .qed-field:has(input[type="checkbox"])):
      min-height: 2.75rem
      font-size: 1rem

  -- Windows High Contrast / Forced Colors support
  reset @media (forced-colors: active):
    :where([aria-selected="true"], [aria-current="page"], [aria-current="date"]):
      outline: 2px solid Highlight
      outline-offset: -2px
    :where(:is(a, button, input, select, textarea, summary):focus-visible):
      outline: 2px solid Highlight

  -- Default `<Schema.Form>` styling
  reset .qed-form:
    display: flex
    flex-direction: column
    gap: spaceMd
  reset .qed-field:
    display: flex
    flex-direction: column
    gap: spaceXs
    margin: 0
    padding: 0
    border: 0
  reset .qed-label:
    font-size: 0.8125rem
    font-weight: 500
    color: text
    line-height: 1.25
  reset .qed-form input:not([type="checkbox"]):not([type="radio"]), .qed-form select, .qed-form textarea:
    width: 100%
    min-height: ctrlHeight
    padding: 0.4rem 0.65rem
    font-family: fontSans
    font-size: ctrlFont
    background-color: surface
    color: text
    border: 1px solid borderCtrl
    border-radius: radius
    transition: border-color fast ease
  reset :where(.qed-form input:not([type="checkbox"]):not([type="radio"]))::placeholder, :where(.qed-form textarea)::placeholder:
    color: muted
  reset .qed-form textarea:
    min-height: 5.5rem
    max-height: 20rem
    field-sizing: content
    resize: vertical
  reset .qed-form input:not([type="checkbox"]):not([type="radio"])[aria-invalid="true"], .qed-form select[aria-invalid="true"], .qed-form textarea[aria-invalid="true"]:
    border-color: danger
    border-width: 2px
    padding: calc(0.4rem - 1px) calc(0.65rem - 1px)
  reset .qed-error:
    font-size: 0.8125rem
    color: danger
    line-height: 1.3
  reset :where(.qed-error)::before:
    content: "! "
    font-weight: 700
  reset .qed-radios:
    display: flex
    flex-wrap: wrap
    align-items: center
    gap: spaceLg
    min-height: ctrlHeight
  reset .qed-radios label:
    display: inline-flex
    align-items: center
    gap: spaceSm
    min-height: 2rem
    font-size: ctrlFont
    color: text
    cursor: pointer
  reset .qed-field:has(input[type="checkbox"]):
    flex-direction: row
    flex-wrap: wrap
    align-items: center
    gap: spaceSm
    min-height: 2rem
    cursor: pointer
  reset .qed-field:has(input[type="checkbox"]) .qed-error:
    order: 1
    flex-basis: 100%
  reset .qed-form input[type="checkbox"], .qed-form input[type="radio"]:
    accent-color: primary
    width: 1.125rem
    height: 1.125rem
    margin: 0
    cursor: pointer
  reset .qed-submit:
    align-self: flex-start
    min-height: ctrlHeight
    padding: 0.45rem 1rem
    background-color: primary
    color: primaryFg
    border: 1px solid transparent
    border-radius: radius
    font-family: fontSans
    font-size: ctrlFont
    font-weight: 600
    cursor: pointer
    transition: background-color fast ease
    @media (forced-colors: active):
      border-color: ButtonText
  reset .qed-submit:hover:not(:disabled):
    background-color: primaryHover
  reset .qed-submit:disabled:
    background-color: subtle
    color: muted
    border: 1px solid border
    cursor: not-allowed

  -- Scoped root styling when applied as `<main style={Ui.Theme}>`
  background-color: bg
  color: text
  font-family: fontSans
  line-height: lineHeight

  -- Compile-time WCAG 2.2 AA/AAA contrast proofs (light and dark modes)
  invariant textOnBg:            contrast(text, bg) >= 7.0
  invariant textOnSurface:       contrast(text, surface) >= 7.0
  invariant textOnSubtle:        contrast(text, subtle) >= 7.0
  invariant mutedOnBg:           contrast(muted, bg) >= 4.5
  invariant mutedOnSurface:      contrast(muted, surface) >= 4.5
  invariant mutedOnSubtle:       contrast(muted, subtle) >= 4.5
  invariant primaryFgOnPrimary:  contrast(primaryFg, primary) >= 4.5
  invariant primaryFgOnHover:    contrast(primaryFg, primaryHover) >= 4.5
  invariant primaryOnBg:         contrast(primary, bg) >= 4.5
  invariant primaryOnSurface:    contrast(primary, surface) >= 4.5
  invariant primaryOnPrimaryBg:  contrast(primary, primaryBg) >= 4.5
  invariant infoOnSurface:       contrast(info, surface) >= 4.5
  invariant infoOnInfoBg:        contrast(info, infoBg) >= 4.5
  invariant dangerFgOnDanger:    contrast(dangerFg, danger) >= 4.5
  invariant dangerFgOnHover:     contrast(dangerFg, dangerHover) >= 4.5
  invariant dangerOnBg:          contrast(danger, bg) >= 4.5
  invariant dangerOnSurface:     contrast(danger, surface) >= 4.5
  invariant dangerOnDangerBg:    contrast(danger, dangerBg) >= 4.5
  invariant successOnSurface:    contrast(success, surface) >= 4.5
  invariant successOnSuccessBg:  contrast(success, successBg) >= 4.5
  invariant warningOnSurface:    contrast(warning, surface) >= 4.5
  invariant warningOnWarningBg:  contrast(warning, warningBg) >= 4.5
  invariant ctrlBorderOnSurface: contrast(borderCtrl, surface) >= 3.0
  invariant ctrlBorderOnBg:      contrast(borderCtrl, bg) >= 3.0
  invariant focusOnBg:           contrast(focus, bg) >= 3.0
  invariant focusOnSurface:      contrast(focus, surface) >= 3.0
  invariant contrast >= 7.0

theorem Theme.darkComplete_ok : Theme.darkComplete = true := rfl

/-! ## Phase 1: Shared Enums & Helpers -/

enum ButtonVariant:
  primary
  secondary
  ghost
  danger

enum Size:
  sm
  md
  lg

enum Tone:
  neutral
  info
  success
  warning
  danger

def isNonEmptyHtml {msg : Type} : Html msg → Bool
  | .text s => !s.isEmpty
  | .element .. => true

def toneSymbol : Tone → String
  | .neutral => "-"
  | .info    => "i"
  | .success => "✓"
  | .warning => "▲"
  | .danger  => "!"

/-! ## Spinner (`Ui.Spinner`) -/

style spinBase:
  @keyframes qedSpin:
    from:
      transform: rotate(0deg)
    to:
      transform: rotate(360deg)
  appearance: none
  display: inline-block
  background-color: transparent
  vertical-align: middle
  border-radius: Theme.radiusPill
  border: 2px solid currentColor
  border-right-color: transparent
  animation: qedSpin 650ms linear infinite
  flex-shrink: 0
  &::-webkit-progress-bar:
    background-color: transparent
    display: none
  &::-webkit-progress-value:
    background-color: transparent
    display: none
  &::-moz-progress-bar:
    background-color: transparent
    display: none
  @media (prefers-reduced-motion: reduce):
    animation-duration: 6s
  @media (forced-colors: active):
    border-color: CanvasText
    border-right-color: transparent

style spinSm:
  width: 0.875rem
  height: 0.875rem

style spinMd:
  width: 1.125rem
  height: 1.125rem

style spinLg:
  width: 1.5rem
  height: 1.5rem
  border-width: 2.5px

def spinSizeStyle : Size → Style | .sm => spinSm | .md => spinMd | .lg => spinLg

component Spinner:
  prop size  : Size   = .md
  prop label : String = "Loading..."
  view:
    <progress aria-label={label} style={[spinBase, spinSizeStyle(size)]}></progress>
  invariant accessible: a11yValid holdsIn view

/-! ## Buttons & Typed Link Buttons (`Ui.Button`, `Ui.LinkButton`) -/

style btnBase:
  display: inline-flex
  align-items: center
  justify-content: center
  gap: 0.4rem
  border-radius: Theme.radius
  border: 1px solid transparent
  font-family: Theme.fontSans
  font-weight: 600
  text-decoration: none
  white-space: nowrap
  cursor: pointer
  transition: background-color Theme.fast ease, border-color Theme.fast ease
  &:disabled:
    background-color: Theme.subtle
    color: Theme.muted
    border-color: Theme.border
    cursor: not-allowed
  @media (forced-colors: active):
    border-color: ButtonText

style btnSm:
  min-height: 2rem
  padding: 0.25rem 0.65rem
  font-size: 0.75rem
  @media (pointer: coarse):
    min-height: 2.75rem
    font-size: 0.875rem

style btnMd:
  min-height: Theme.ctrlHeight
  padding: 0.4rem 0.9rem
  font-size: 0.8125rem
  @media (pointer: coarse):
    min-height: 2.75rem
    font-size: 1rem

style btnLg:
  min-height: 2.75rem
  padding: 0.55rem 1.15rem
  font-size: 0.875rem
  @media (pointer: coarse):
    font-size: 1rem

style btnPrimary extends btnBase:
  background-color: Theme.primary
  color: Theme.primaryFg
  &:hover:not(:disabled):
    background-color: Theme.primaryHover
  invariant contrast >= 4.5

style btnSecondary extends btnBase:
  background-color: Theme.surface
  color: Theme.text
  border: 1px solid Theme.borderCtrl
  font-weight: 500
  &:hover:not(:disabled):
    background-color: Theme.subtle
  invariant contrast >= 4.5

style btnGhost extends btnBase:
  background-color: transparent
  color: Theme.text
  font-weight: 500
  &:hover:not(:disabled):
    background-color: Theme.subtle
  invariant contrast >= 4.5 on Theme.bg
  invariant onSurface: contrast >= 4.5 on Theme.surface

style btnDanger extends btnBase:
  background-color: Theme.danger
  color: Theme.dangerFg
  &:hover:not(:disabled):
    background-color: Theme.dangerHover
  invariant contrast >= 4.5

def btnVariantStyle : ButtonVariant → Style | .primary => btnPrimary | .secondary => btnSecondary | .ghost => btnGhost | .danger => btnDanger
def btnSizeStyle : Size → Style | .sm => btnSm | .md => btnMd | .lg => btnLg

component Button:
  prop variant   : ButtonVariant = .primary
  prop size      : Size          = .md
  prop disabled  : Bool          = false
  prop loading   : Bool          = false
  prop ariaLabel : String        = ""
  prop title     : String        = ""
  event onClick
  view:
    <button type="button"
      disabled={disabled or loading}
      aria-busy={"true" if loading else "false"}
      aria-label={ariaLabel if ariaLabel != ""}
      title={title if title != ""}
      style={[btnVariantStyle(variant), btnSizeStyle(size)]}
      onClick={onClick}>
      {if loading: <span aria-hidden="true" style={[spinBase, spinSm]}/>}
      {children}
    </button>

component LinkButton:
  prop href      : Url
  prop variant   : ButtonVariant = .secondary
  prop size      : Size          = .md
  prop external  : Bool          = false
  prop ariaLabel : String        = ""
  prop title     : String        = ""
  view:
    <a href={href}
      target={"_blank" if external}
      rel={"noopener noreferrer" if external}
      aria-label={ariaLabel if ariaLabel != ""}
      title={title if title != ""}
      style={[btnVariantStyle(variant), btnSizeStyle(size)]}>
      {children}
    </a>

/-! ## Badges & Alerts (`Ui.Badge`, `Ui.Alert`) -/

style badgeBase:
  display: inline-flex
  align-items: center
  gap: 0.25rem
  border-radius: Theme.radiusPill
  font-size: 0.75rem
  font-weight: 600
  line-height: 1.35
  padding: 0.1rem 0.55rem
  border: 1px solid transparent
  white-space: nowrap
  @media (forced-colors: active):
    border-color: ButtonText

style badgeNeutral extends badgeBase:
  background-color: Theme.subtle
  color: Theme.text
  border-color: Theme.borderCtrl
  invariant contrast >= 7.0

style badgeInfo extends badgeBase:
  background-color: Theme.infoBg
  color: Theme.info
  border-color: Theme.info
  invariant contrast >= 4.5

style badgeSuccess extends badgeBase:
  background-color: Theme.successBg
  color: Theme.success
  border-color: Theme.success
  invariant contrast >= 4.5

style badgeWarning extends badgeBase:
  background-color: Theme.warningBg
  color: Theme.warning
  border-color: Theme.warning
  invariant contrast >= 4.5

style badgeDanger extends badgeBase:
  background-color: Theme.dangerBg
  color: Theme.danger
  border-color: Theme.danger
  invariant contrast >= 4.5

def badgeToneStyle : Tone → Style | .neutral => badgeNeutral | .info => badgeInfo | .success => badgeSuccess | .warning => badgeWarning | .danger => badgeDanger

component Badge:
  prop tone  : Tone   = .neutral
  prop title : String = ""
  view:
    <span title={title if title != ""} style={badgeToneStyle(tone)}>{children}</span>

style alertBase:
  display: flex
  align-items: flex-start
  gap: 0.6rem
  padding: 0.65rem 0.8rem
  border-radius: Theme.radius
  border: 1px solid transparent
  border-left-width: 3px
  font-size: 0.8125rem

style alertNeutral extends alertBase:
  background-color: Theme.subtle
  color: Theme.text
  border-color: Theme.borderCtrl
  border-left-color: Theme.borderCtrl
  invariant contrast >= 7.0

style alertInfo extends alertBase:
  background-color: Theme.infoBg
  color: Theme.info
  border-color: Theme.info
  border-left-color: Theme.info
  invariant contrast >= 4.5

style alertSuccess extends alertBase:
  background-color: Theme.successBg
  color: Theme.success
  border-color: Theme.success
  border-left-color: Theme.success
  invariant contrast >= 4.5

style alertWarning extends alertBase:
  background-color: Theme.warningBg
  color: Theme.warning
  border-color: Theme.warning
  border-left-color: Theme.warning
  invariant contrast >= 4.5

style alertDanger extends alertBase:
  background-color: Theme.dangerBg
  color: Theme.danger
  border-color: Theme.danger
  border-left-color: Theme.danger
  invariant contrast >= 4.5

style alertIconStyle:
  display: inline-flex
  align-items: center
  justify-content: center
  width: 1.2rem
  height: 1.2rem
  border-radius: Theme.radiusPill
  border: 1px solid currentColor
  font-size: 0.75rem
  font-weight: 700
  flex-shrink: 0
  margin-top: 0.05rem

style alertBodyStyle:
  min-width: 0
  flex: 1

style alertTitleStyle:
  font-weight: 600
  line-height: 1.3

style alertTextStyle:
  color: Theme.text
  line-height: 1.4
  margin-top: 0.125rem
  invariant onPrimary: contrast >= 7.0 on Theme.primaryBg
  invariant onInfo:    contrast >= 7.0 on Theme.infoBg
  invariant onSuccess: contrast >= 7.0 on Theme.successBg
  invariant onWarning: contrast >= 7.0 on Theme.warningBg
  invariant onDanger:  contrast >= 7.0 on Theme.dangerBg
  invariant onSubtle:  contrast >= 7.0 on Theme.subtle

def alertToneStyle : Tone → Style | .neutral => alertNeutral | .info => alertInfo | .success => alertSuccess | .warning => alertWarning | .danger => alertDanger

component Alert:
  prop tone  : Tone   = .info
  prop title : String = ""
  view:
    <div role={"alert" if tone == .danger or tone == .warning else "status"}
      style={alertToneStyle(tone)}>
      <span aria-hidden="true" style={alertIconStyle}>{toneSymbol(tone)}</span>
      <div style={alertBodyStyle}>
        {if title != "": <div style={alertTitleStyle}>{title}</div>}
        <div style={alertTextStyle}>{children}</div>
      </div>
    </div>

/-! ## Cards & Empty States (`Ui.Card`, `Ui.EmptyState`) -/

style cardStyle:
  background-color: Theme.surface
  color: Theme.text
  border: 1px solid Theme.border
  border-radius: Theme.radiusLg
  box-shadow: 0 1px 2px rgba(28, 25, 23, 0.05)
  overflow: hidden
  @media (prefers-color-scheme: dark):
    box-shadow: none
  invariant contrast >= 7.0

style cardHeadStyle:
  padding: 0.65rem 0.85rem
  border-bottom: 1px solid Theme.border
  display: flex
  align-items: center
  justify-content: space-between
  gap: Theme.spaceSm

style cardTitleStyle:
  font-family: Theme.fontSans
  font-size: 0.875rem
  font-weight: 600
  color: Theme.text
  line-height: 1.3
  invariant contrast >= 7.0 on Theme.surface

style cardSubtitleStyle:
  font-size: 0.75rem
  color: Theme.muted
  margin-top: 0.125rem
  invariant contrast >= 4.5 on Theme.surface

style cardBodyStyle:
  padding: 0.75rem 0.85rem

style cardBodyFlushStyle:
  padding: 0

def cardBodyPadStyle (padded : Bool) : Style := if padded then cardBodyStyle else cardBodyFlushStyle

style cardFooterStyle:
  padding: 0.55rem 0.85rem
  border-top: 1px solid Theme.border
  background-color: Theme.subtle
  display: flex
  align-items: center
  justify-content: flex-end
  gap: Theme.spaceSm

component Card:
  prop title        : String = ""
  prop subtitle     : String = ""
  prop padded       : Bool   = true
  prop headerAction : Html
  prop footer       : Html
  view:
    <section style={cardStyle}>
      {if title != "" or subtitle != "" or isNonEmptyHtml(headerAction):
        <div style={cardHeadStyle}>
          <div>
            {if title != "": <div style={cardTitleStyle}>{title}</div>}
            {if subtitle != "": <div style={cardSubtitleStyle}>{subtitle}</div>}
          </div>
          {headerAction}
        </div>}
      <div style={cardBodyPadStyle(padded)}>{children}</div>
      {if isNonEmptyHtml(footer): <div style={cardFooterStyle}>{footer}</div>}
    </section>

style emptyStateStyle:
  background-color: Theme.subtle
  color: Theme.text
  border: 1px dashed Theme.borderCtrl
  border-radius: Theme.radiusLg
  padding: 1.5rem 1rem
  text-align: center
  display: flex
  flex-direction: column
  align-items: center
  gap: Theme.spaceSm
  invariant contrast >= 7.0

style emptyTitleStyle:
  font-family: Theme.fontDisplay
  font-size: 1.0625rem
  font-weight: 600
  color: Theme.text
  line-height: 1.25
  invariant contrast >= 7.0 on Theme.subtle

style emptyDescStyle:
  font-size: 0.8125rem
  color: Theme.muted
  margin: 0
  max-width: 28rem
  line-height: 1.45
  invariant contrast >= 4.5 on Theme.subtle

style emptyActionStyle:
  margin-top: Theme.spaceXs

component EmptyState:
  prop title       : String
  prop description : String = ""
  prop action      : Html
  view:
    <div style={emptyStateStyle}>
      <div style={emptyTitleStyle}>{title}</div>
      {if description != "": <p style={emptyDescStyle}>{description}</p>}
      {if isNonEmptyHtml(action): <div style={emptyActionStyle}>{action}</div>}
    </div>

/-! ## Form Controls & Toggles (`Ui.Input`, `Ui.Textarea`, `Ui.Checkbox`, `Ui.Switch`) -/

style fieldWrapStyle:
  display: flex
  flex-direction: column
  gap: Theme.spaceXs

style fieldInlineWrapStyle:
  display: inline-flex
  align-items: center
  gap: Theme.spaceSm

style fieldInlineColStyle:
  display: inline-flex
  flex-direction: column
  gap: Theme.spaceXs

def fieldWrapColStyle (inline : Bool) : Style := if inline then fieldInlineColStyle else fieldWrapStyle
def fieldLabelWrapStyle (inline : Bool) : Style := if inline then fieldInlineWrapStyle else fieldWrapStyle

style fieldLabelStyle:
  font-size: 0.8125rem
  font-weight: 500
  color: Theme.text
  line-height: 1.25
  invariant contrast >= 7.0 on Theme.bg
  invariant onSurface: contrast >= 7.0 on Theme.surface

style controlBaseStyle:
  width: 100%
  min-height: Theme.ctrlHeight
  padding: 0.4rem 0.65rem
  font-family: Theme.fontSans
  font-size: Theme.ctrlFont
  background-color: Theme.surface
  color: Theme.text
  border: 1px solid Theme.borderCtrl
  border-radius: Theme.radius
  transition: border-color Theme.fast ease
  &:disabled:
    background-color: Theme.subtle
    color: Theme.muted
    border-color: Theme.border
    cursor: not-allowed
  @media (pointer: coarse):
    min-height: 2.75rem
    font-size: 1rem
  invariant contrast >= 4.5

style controlInvalidStyle extends controlBaseStyle:
  border-color: Theme.danger
  border-width: 2px
  padding: calc(0.4rem - 1px) calc(0.65rem - 1px)
  invariant contrast >= 4.5

def controlStyle (err : String) : Style := if err == "" then controlBaseStyle else controlInvalidStyle

style controlFullStyle:
  width: 100%

style controlInlineStyle:
  width: auto
  min-width: 0

def controlWidthStyle (inline : Bool) : Style := if inline then controlInlineStyle else controlFullStyle

style controlSmStyle:
  min-height: 2rem
  padding: 0.25rem 0.55rem
  font-size: 0.75rem
  @media (pointer: coarse):
    min-height: 2.75rem
    font-size: 1rem

style controlMdStyle:
  min-height: Theme.ctrlHeight

style controlLgStyle:
  min-height: 2.75rem
  padding: 0.55rem 0.85rem
  font-size: 0.9375rem

def controlSizeStyle : Size → Style | .sm => controlSmStyle | .md => controlMdStyle | .lg => controlLgStyle

style textareaExtraStyle:
  min-height: 5.5rem
  max-height: 20rem
  field-sizing: content
  resize: vertical

style fieldErrorStyle:
  font-size: 0.8125rem
  color: Theme.danger
  line-height: 1.3
  invariant contrast >= 4.5 on Theme.bg
  invariant onSurface: contrast >= 4.5 on Theme.surface

style fieldHintStyle:
  font-size: 0.75rem
  color: Theme.muted
  line-height: 1.3
  invariant contrast >= 4.5 on Theme.bg
  invariant onSurface: contrast >= 4.5 on Theme.surface

def fieldFeedback {msg : Type} (error hint : String) : Html msg :=
  if error == "" then
    if hint == "" then .text "" else el "span" [fieldHintStyle] [.text hint]
  else el "span" [role "alert", fieldErrorStyle] [.text ("! " ++ error)]

def wrapField {msg : Type} (label ariaLabel error hint id : String) (inline : Bool := false)
    (mkCtrl : String → String → Html msg) : Html msg :=
  let hasId := id != ""
  let descBy := if hasId && (error != "" || hint != "") then id ++ "-fb" else ""
  let ctrl := if label == "" then mkCtrl ariaLabel descBy
    else el "label" [Attr.opt "for" id, fieldLabelWrapStyle inline] [el "span" [fieldLabelStyle] [.text label], mkCtrl "" descBy]
  let fbId := Attr.opt "id" (if hasId then id ++ "-fb" else "")
  if error != "" then el "div" [fieldWrapColStyle inline] [ctrl, el "span" [fbId, role "alert", fieldErrorStyle] [.text ("! " ++ error)]]
  else if hint != "" then el "div" [fieldWrapColStyle inline] [ctrl, el "span" [fbId, fieldHintStyle] [.text hint]]
  else ctrl

component Input:
  prop label          : String = ""
  prop ariaLabel      : String = ""
  prop inputType      : String = "text"
  prop placeholder    : String = ""
  prop id             : String = ""
  prop name           : String = ""
  prop autocomplete   : String = ""
  prop inputmode      : String = ""
  prop enterkeyhint   : String = ""
  prop autocorrect    : String = ""
  prop autocapitalize : String = ""
  prop spellcheck     : String = ""
  prop size           : Size   = .md
  prop inline         : Bool   = false
  prop error          : String = ""
  prop hint           : String = ""
  prop disabled       : Bool   = false
  prop required       : Bool   = false
  prop value          : String
  event onInput(value : String)
  view:
    wrapField(label, ariaLabel, error, hint, id, inline, (lbl, descBy) =>
      el("input", [
        Attr.attr("type", inputType), Attr.attr("placeholder", placeholder),
        Attr.flag("disabled", disabled), Attr.flag("required", required),
        Attr.opt("id", id), Attr.opt("name", name), Attr.opt("autocomplete", autocomplete),
        Attr.opt("inputmode", inputmode), Attr.opt("enterkeyhint", enterkeyhint),
        Attr.opt("autocorrect", autocorrect), Attr.opt("autocapitalize", autocapitalize),
        Attr.opt("spellcheck", spellcheck),
        Attr.opt("aria-label", lbl), Attr.opt("aria-describedby", descBy),
        Attr.attr("aria-invalid", "false" if error == "" else "true"),
        Attr.cls(controlStyle(error).className), Attr.cls(controlSizeStyle(size).className), Attr.cls(controlWidthStyle(inline).className),
        Attr.attr("value", value), Qed.onInput(onInput)
      ], []))
  invariant accessible: a11yValid holdsIn view

component Textarea:
  prop label        : String = ""
  prop ariaLabel    : String = ""
  prop placeholder  : String = ""
  prop id           : String = ""
  prop name         : String = ""
  prop autocomplete : String = ""
  prop error        : String = ""
  prop hint         : String = ""
  prop rows         : Nat    = 4
  prop disabled     : Bool   = false
  prop required     : Bool   = false
  prop value        : String
  event onInput(value : String)
  view:
    wrapField(label, ariaLabel, error, hint, id, false, (lbl, descBy) =>
      el("textarea", [
        Attr.attr("rows", toString(rows)), Attr.attr("placeholder", placeholder),
        Attr.flag("disabled", disabled), Attr.flag("required", required),
        Attr.opt("id", id), Attr.opt("name", name), Attr.opt("autocomplete", autocomplete),
        Attr.opt("aria-label", lbl), Attr.opt("aria-describedby", descBy),
        Attr.attr("aria-invalid", "false" if error == "" else "true"),
        Attr.cls(controlStyle(error).className), Attr.cls(textareaExtraStyle.className),
        Attr.attr("value", value), Qed.onInput(onInput)
      ], []))
  invariant accessible: a11yValid holdsIn view

style checkRowStyle:
  display: inline-flex
  align-items: flex-start
  gap: Theme.spaceSm
  min-height: 2rem
  font-size: Theme.ctrlFont
  color: Theme.text
  cursor: pointer
  @media (pointer: coarse):
    min-height: 2.75rem
    font-size: 1rem
  invariant contrast >= 7.0 on Theme.bg
  invariant onSurface: contrast >= 7.0 on Theme.surface

style checkBoxStyle:
  accent-color: Theme.primary
  width: 1.125rem
  height: 1.125rem
  margin: 0.1rem 0 0 0
  flex-shrink: 0
  cursor: pointer

style checkTextStyle:
  display: flex
  flex-direction: column
  gap: 0.125rem

component Checkbox:
  prop label    : String
  prop hint     : String = ""
  prop id       : String = ""
  prop name     : String = ""
  prop title    : String = ""
  prop disabled : Bool   = false
  prop checked  : Bool
  event onChange(checked : Bool)
  view:
    <div style={checkTextStyle}>
      <label for={id if id != ""} style={checkRowStyle} title={title if title != ""}>
        <input type="checkbox" disabled={disabled}
          id={id if id != ""} name={name if name != ""}
          aria-describedby={id ++ "-hint" if id != "" and hint != ""}
          style={checkBoxStyle} checked={checked} onCheck={onChange}/>
        <span>{label}</span>
      </label>
      {if hint != "": <span id={id ++ "-hint" if id != ""} style={fieldHintStyle}>{hint}</span>}
    </div>
  invariant accessible: a11yValid holdsIn view

style switchRowStyle:
  display: flex
  align-items: center
  justify-content: space-between
  gap: Theme.spaceMd
  min-height: Theme.ctrlHeight
  cursor: pointer
  @media (pointer: coarse):
    min-height: 2.75rem

style switchLabelStyle:
  font-size: 0.875rem
  font-weight: 500
  color: Theme.text
  invariant contrast >= 7.0 on Theme.bg
  invariant onSurface: contrast >= 7.0 on Theme.surface

style switchTrackOff:
  appearance: none
  margin: 0
  position: relative
  display: inline-flex
  align-items: center
  width: 2.75rem
  height: 1.5rem
  padding: 0
  border-radius: Theme.radiusPill
  border: 2px solid Theme.borderCtrl
  background-color: Theme.subtle
  color: Theme.muted
  cursor: pointer
  flex-shrink: 0
  transition: background-color Theme.fast ease, border-color Theme.fast ease
  &::before:
    content: ""
    display: block
    width: 1rem
    height: 1rem
    border-radius: Theme.radiusPill
    background-color: currentColor
    transform: translateX(0.15rem)
    @media (prefers-reduced-motion: no-preference):
      transition: transform Theme.fast ease
    @media (forced-colors: active):
      border: 0.5rem solid CanvasText
  &:disabled:
    border-color: Theme.border
    cursor: not-allowed
  invariant contrast >= 4.5

style switchTrackOn extends switchTrackOff:
  background-color: Theme.primary
  border-color: Theme.primary
  color: Theme.primaryFg
  &::before:
    transform: translateX(1.35rem)
  &:hover:not(:disabled):
    background-color: Theme.primaryHover
    border-color: Theme.primaryHover
  &:disabled:
    background-color: Theme.subtle
    border-color: Theme.border
    color: Theme.muted
  invariant contrast >= 4.5

def switchTrackStyle (checked : Bool) : Style := if checked then switchTrackOn else switchTrackOff

component Switch:
  prop label    : String
  prop hint     : String = ""
  prop title    : String = ""
  prop disabled : Bool   = false
  prop checked  : Bool
  event onChange(checked : Bool)
  view:
    <label style={switchRowStyle} title={title if title != ""}>
      <span style={checkTextStyle}>
        <span style={switchLabelStyle}>{label}</span>
        {if hint != "": <span style={fieldHintStyle}>{hint}</span>}
      </span>
      <input type="checkbox" switch role="switch"
        disabled={disabled} checked={checked}
        style={switchTrackStyle(checked)} onCheck={onChange}/>
    </label>
  invariant validAria: validAriaRoles holdsIn view

/-! ## Phase 2: Interactive & Overlay Primitives -/

/-! ### Phase 2 Data Types & Verified Pure Helpers -/

structure TabItem where
  id       : String
  label    : String
  badge    : String := ""
  disabled : Bool   := false
deriving Repr, BEq, DecidableEq

inductive PageItem where
  | page (n : Nat)
  | ellipsis
deriving Repr, BEq, DecidableEq

structure ToastItem where
  id      : Nat
  tone    : Tone   := .info
  title   : String := ""
  message : String
deriving Repr, BEq, DecidableEq

structure TzOption where
  label     : String
  offsetMin : Int
  iana      : String := ""
deriving Repr, BEq, DecidableEq

structure CalendarMonth where
  year  : Int := 2026
  month : Nat := 1
deriving Repr, BEq, DecidableEq, Inhabited

structure CalendarCell where
  date    : Date
  inMonth : Bool
deriving Repr, BEq, DecidableEq

def Toast.scheduleDismiss {msg : Type} (id : Nat) (onDismiss : Nat → msg) (ms : Nat := 4500) : Cmd msg := Cmd.afterKeyed s!"toast:{id}" (Duration.ofMs ms) (onDismiss id)
abbrev pad2Str : Nat → String := Qed.pad2

def natRangeGo (cur : Nat) : Nat → List Nat
  | 0 => []
  | fuel + 1 => cur :: natRangeGo (cur + 1) fuel

def natRange (lo hi : Nat) : List Nat :=
  if lo ≤ hi then natRangeGo lo (hi - lo + 1) else []

theorem natRangeGo_length (cur fuel : Nat) : (natRangeGo cur fuel).length = fuel := by
  induction fuel generalizing cur with
  | zero => rfl
  | succ f ih => simp only [natRangeGo, List.length_cons, ih]

theorem natRange_length (lo hi : Nat) : (natRange lo hi).length = if lo ≤ hi then hi - lo + 1 else 0 := by
  unfold natRange; split
  · exact natRangeGo_length lo (hi - lo + 1)
  · rfl

theorem natRangeGo_mem (cur fuel n : Nat) (h : n ∈ natRangeGo cur fuel) : cur ≤ n ∧ n < cur + fuel := by
  induction fuel generalizing cur with
  | zero => simp [natRangeGo] at h
  | succ f ih =>
      simp only [natRangeGo, List.mem_cons] at h
      rcases h with rfl | h'
      · omega
      · have ⟨h1, h2⟩ := ih (cur + 1) h'; omega

theorem natRange_mem (lo hi n : Nat) (h : n ∈ natRange lo hi) : lo ≤ n ∧ n ≤ hi := by
  unfold natRange at h
  split at h
  · have ⟨h1, h2⟩ := natRangeGo_mem lo (hi - lo + 1) n h; omega
  · simp at h

def clampPage (page totalPages : Nat) : Nat :=
  if totalPages == 0 then 1 else min (max page 1) totalPages

def paginationItems (page totalPages siblingCount : Nat) : List PageItem :=
  if totalPages == 0 then []
  else
    let cur := min (max page 1) totalPages
    let lo := max 2 (cur - siblingCount)
    let hi := min (totalPages - 1) (cur + siblingCount)
    let hasMid := lo ≤ hi
    let mid := (natRange lo hi).map PageItem.page
    [.page 1] ++
    (if hasMid && lo > 2 then [.ellipsis] else []) ++
    mid ++
    (if hasMid && hi + 1 < totalPages then [.ellipsis] else []) ++
    (if totalPages > 1 then [.page totalPages] else [])

theorem paginationItems_in_bounds (page totalPages sib n : Nat)
    (h : PageItem.page n ∈ paginationItems page totalPages sib) : 1 ≤ n ∧ n ≤ totalPages := by
  unfold paginationItems at h
  split at h
  · simp at h
  · rename_i hne
    have ht : totalPages ≠ 0 := by simpa using hne
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map] at h
    rcases h with (((h1 | h2) | ⟨k, hk, hkn⟩) | h3) | h4
    · cases h1; omega
    · split at h2 <;> simp at h2
    · cases hkn
      have ⟨hlo, hhi⟩ := natRange_mem _ _ n hk
      omega
    · split at h3 <;> simp at h3
    · split at h4
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h4
        cases h4; omega
      · simp at h4

def strictlyIncFrom : Nat → List PageItem → Bool
  | _, [] => true
  | b, .ellipsis :: rest => strictlyIncFrom b rest
  | b, .page n :: rest => decide (b < n) && strictlyIncFrom n rest

def strictlyIncPages (items : List PageItem) : Bool := strictlyIncFrom 0 items

private theorem strictlyIncFrom_append_natRangeGo (cur fuel b : Nat) (tail : List PageItem)
    (hb : b < cur) (htail : strictlyIncFrom (if fuel == 0 then b else cur + fuel - 1) tail = true) :
    strictlyIncFrom b ((natRangeGo cur fuel).map PageItem.page ++ tail) = true := by
  induction fuel generalizing cur b with
  | zero => simpa [natRangeGo] using htail
  | succ f ih =>
      simp only [natRangeGo, List.map_cons, List.cons_append, strictlyIncFrom, Bool.and_eq_true, decide_eq_true_eq]
      refine ⟨hb, ?_⟩
      cases f with
      | zero => simpa [natRangeGo] using htail
      | succ f' =>
          apply ih (cur + 1) cur (by omega)
          have heq : cur + 1 + (f' + 1) - 1 = cur + (f' + 1 + 1) - 1 := by omega
          simpa [heq] using htail

private theorem strictlyIncFrom_optEllipsis (p : Prop) [Decidable p] (b : Nat) (tail : List PageItem)
    (h : strictlyIncFrom b tail = true) :
    strictlyIncFrom b ((if p then [PageItem.ellipsis] else []) ++ tail) = true := by
  split <;> simpa [strictlyIncFrom] using h

theorem paginationItems_strictly_inc (page totalPages sib : Nat) :
    strictlyIncPages (paginationItems page totalPages sib) = true := by
  unfold strictlyIncPages paginationItems
  split
  · rfl
  · rename_i hne
    have ht : totalPages ≠ 0 := by simpa using hne
    dsimp only
    simp only [List.append_assoc, List.cons_append, strictlyIncFrom, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨by omega, ?_⟩
    apply strictlyIncFrom_optEllipsis
    unfold natRange
    split
    · rename_i hle
      apply strictlyIncFrom_append_natRangeGo _ _ 1 _ (by omega)
      have hne0 : (min (totalPages - 1) (min (max page 1) totalPages + sib) - max 2 (min (max page 1) totalPages - sib) + 1 == 0) = false := by
        simp
      rw [ite_eq_right (fun hc => by simp [hne0] at hc)]
      apply strictlyIncFrom_optEllipsis
      split
      · simp only [strictlyIncFrom, Bool.and_true, decide_eq_true_eq]; omega
      · rfl
    · simp only [List.map_nil, List.nil_append]
      apply strictlyIncFrom_optEllipsis
      split
      · simp only [strictlyIncFrom, Bool.and_true, decide_eq_true_eq]; omega
      · rfl

abbrev findIdxBy {α : Type} : (α → Bool) → List α → Option Nat := List.findIdx?

def nextTabId (tabs : Array TabItem) (active key : String) : Option String :=
  let enabled := tabs.toList.filter (!·.disabled)
  let n := enabled.length
  if n == 0 then none
  else
    let cur := (findIdxBy (·.id == active) enabled).getD 0
    let idx? : Option Nat := match key with
      | "ArrowRight" => some ((cur + 1) % n)
      | "ArrowLeft"  => some ((cur + n - 1) % n)
      | "Home"       => some 0
      | "End"        => some (n - 1)
      | _            => none
    idx?.bind fun i => (enabled[i]?).map (·.id)

theorem nextTabId_enabled (tabs : Array TabItem) (active key id : String)
    (h : nextTabId tabs active key = some id) :
    ∃ t ∈ tabs.toList, t.id = id ∧ t.disabled = false := by
  unfold nextTabId at h
  dsimp only at h
  split at h
  · cases h
  · rw [Option.bind_eq_some_iff] at h
    rcases h with ⟨i, _, hmap⟩
    rw [Option.map_eq_some_iff] at hmap
    rcases hmap with ⟨t, hget, rfl⟩
    have hmem := List.mem_of_getElem? hget
    rw [List.mem_filter] at hmem
    exact ⟨t, hmem.1, rfl, by simpa using hmem.2⟩

def CalendarMonth.clampMonth (m : Nat) : Nat :=
  if m < 1 then 1 else if m > 12 then 12 else m

private theorem CalendarMonth.clampMonth_bounds (m : Nat) : 1 ≤ clampMonth m ∧ clampMonth m ≤ 12 := by
  unfold clampMonth; split
  · omega
  · split <;> omega

def CalendarMonth.prev (cm : CalendarMonth) : CalendarMonth :=
  let m := clampMonth cm.month
  if m ≤ 1 then { year := cm.year - 1, month := 12 } else { year := cm.year, month := m - 1 }

def CalendarMonth.next (cm : CalendarMonth) : CalendarMonth :=
  let m := clampMonth cm.month
  if m ≥ 12 then { year := cm.year + 1, month := 1 } else { year := cm.year, month := m + 1 }

def CalendarMonth.ofDate (d : Date) : CalendarMonth :=
  { year := d.year, month := d.month }

theorem CalendarMonth.prev_valid (cm : CalendarMonth) : 1 ≤ cm.prev.month ∧ cm.prev.month ≤ 12 := by
  have hb := clampMonth_bounds cm.month
  unfold CalendarMonth.prev; dsimp only; split <;> dsimp only <;> omega

theorem CalendarMonth.next_valid (cm : CalendarMonth) : 1 ≤ cm.next.month ∧ cm.next.month ≤ 12 := by
  have hb := clampMonth_bounds cm.month
  unfold CalendarMonth.next; dsimp only; split <;> dsimp only <;> omega

def monthName : Nat → String
  | 1 => "January" | 2 => "February" | 3 => "March" | 4 => "April"
  | 5 => "May" | 6 => "June" | 7 => "July" | 8 => "August"
  | 9 => "September" | 10 => "October" | 11 => "November" | _ => "December"

def mkCalCell (y : Int) (m d : Nat) (inMonth : Bool) : CalendarCell :=
  { date := (Date.mk? y m d).getD default, inMonth }

def monthGrid (year : Int) (month : Nat) : List CalendarCell :=
  let m := CalendarMonth.clampMonth month
  let dim := daysInMonth year m
  let firstDate := (Date.mk? year m 1).getD default
  let lead := firstDate.weekday
  let prev := CalendarMonth.prev { year, month := m }
  let next := CalendarMonth.next { year, month := m }
  let prevDim := daysInMonth prev.year prev.month
  let leadDays := if lead == 0 then [] else (natRange (prevDim + 1 - lead) prevDim).map (mkCalCell prev.year prev.month · false)
  let curDays := (natRange 1 dim).map (mkCalCell year m · true)
  let trail := (7 - (leadDays.length + curDays.length) % 7) % 7
  let trailDays := if trail == 0 then [] else (natRange 1 trail).map (mkCalCell next.year next.month · false)
  leadDays ++ curDays ++ trailDays

private theorem padToMult7_mod (base : Nat) (f : Nat → CalendarCell) :
    (base + (if (7 - base % 7) % 7 == 0 then [] else (natRange 1 ((7 - base % 7) % 7)).map f).length) % 7 = 0 := by
  by_cases hz : (7 - base % 7) % 7 = 0
  · simp only [hz, beq_self_eq_true, ↓reduceIte, List.length_nil, Nat.add_zero]; omega
  · have hbz : ((7 - base % 7) % 7 == 0) = false := beq_false_of_ne hz
    rw [ite_eq_right (fun hc => by simp [hbz] at hc), List.length_map, natRange_length]
    split <;> omega

theorem monthGrid_len_mod7 (year : Int) (month : Nat) : (monthGrid year month).length % 7 = 0 := by
  unfold monthGrid
  dsimp only
  simp only [List.length_append]
  exact padToMult7_mod _ _

def dateOutOfRange (d : Date) (minDate maxDate : Option Date) : Bool :=
  (match minDate with | some lo => d.before lo | none => false) ||
  (match maxDate with | some hi => hi.before d | none => false)

def hourOptions : List Nat := natRange 0 23

def minuteOptions (step : Nat) : List Nat :=
  let s := max step 1
  let rec go (cur : Nat) : Nat → List Nat
    | 0 => []
    | fuel + 1 => if cur < 60 then cur :: go (cur + s) fuel else []
  go 0 60

def snapMinute (minute step : Nat) : Nat :=
  let s := max step 1
  min ((minute / s) * s) (59 - 59 % s)

def formatTzOffset (offsetMin : Int) : String :=
  if offsetMin == 0 then "UTC"
  else
    let sign := if offsetMin < 0 then "-" else "+"
    let absMin := offsetMin.natAbs
    s!"UTC{sign}{pad2Str (absMin / 60)}:{pad2Str (absMin % 60)}"

def commonTimezones : Array TzOption := #[
  { label := "UTC-08:00 (Pacific)", offsetMin := -480, iana := "America/Los_Angeles" },
  { label := "UTC-07:00 (Mountain)", offsetMin := -420, iana := "America/Denver" },
  { label := "UTC-06:00 (Central)", offsetMin := -360, iana := "America/Chicago" },
  { label := "UTC-05:00 (Eastern)", offsetMin := -300, iana := "America/New_York" },
  { label := "UTC (Coordinated)", offsetMin := 0, iana := "UTC" },
  { label := "UTC+01:00 (Central Europe)", offsetMin := 60, iana := "Europe/Berlin" },
  { label := "UTC+05:30 (India)", offsetMin := 330, iana := "Asia/Kolkata" },
  { label := "UTC+08:00 (Singapore)", offsetMin := 480, iana := "Asia/Singapore" },
  { label := "UTC+09:00 (Tokyo)", offsetMin := 540, iana := "Asia/Tokyo" },
  { label := "UTC+10:00 (Sydney)", offsetMin := 600, iana := "Australia/Sydney" }
]

/-! ### Dialog & AlertDialog (`Ui.Dialog`) -/

style dialogPanelBase:
  @keyframes qedDialogIn:
    from:
      opacity: 0
      transform: translateY(6px)
    to:
      opacity: 1
      transform: translateY(0)
  margin: auto
  padding: 0
  width: calc(100% - 2rem)
  background-color: Theme.surface
  color: Theme.text
  border: 1px solid Theme.borderCtrl
  border-radius: Theme.radiusLg
  box-shadow: 0 14px 32px rgba(9, 9, 11, 0.2)
  overflow: auto
  overscroll-behavior: contain
  &::backdrop:
    background-color: rgba(9, 9, 11, 0.55)
    backdrop-filter: blur(2px)
    overflow: hidden
    overscroll-behavior: contain
  @media (prefers-reduced-motion: no-preference):
    animation: qedDialogIn 140ms ease-out
  invariant contrast >= 7.0

style dialogSm extends dialogPanelBase:
  max-width: 24rem

style dialogMd extends dialogPanelBase:
  max-width: 32rem

style dialogLg extends dialogPanelBase:
  max-width: 42rem

def dialogSizeStyle : Size → Style | .sm => dialogSm | .md => dialogMd | .lg => dialogLg

style dialogHeadStyle:
  padding: 0.75rem 1rem
  border-bottom: 1px solid Theme.border
  display: flex
  align-items: flex-start
  justify-content: space-between
  gap: Theme.spaceMd

style dialogTitleStyle:
  font-family: Theme.fontDisplay
  font-size: 1.0625rem
  font-weight: 600
  color: Theme.text
  line-height: 1.25
  invariant contrast >= 7.0 on Theme.surface

style dialogCloseStyle:
  display: inline-flex
  align-items: center
  justify-content: center
  min-width: 2rem
  min-height: 2rem
  border-radius: Theme.radius
  background-color: transparent
  color: Theme.muted
  border: 1px solid transparent
  font-size: 1rem
  line-height: 1
  cursor: pointer
  flex-shrink: 0
  &:hover:
    background-color: Theme.subtle
    color: Theme.text
  @media (pointer: coarse):
    min-width: 2.75rem
    min-height: 2.75rem
  @media (forced-colors: active):
    border-color: ButtonText
  invariant contrast >= 4.5 on Theme.surface

style dialogBodyStyle:
  padding: 0.85rem 1rem
  font-size: 0.875rem

style dialogFootStyle:
  padding: 0.65rem 1rem
  border-top: 1px solid Theme.border
  background-color: Theme.subtle
  display: flex
  align-items: center
  justify-content: flex-end
  gap: Theme.spaceSm

component Dialog:
  prop isOpen          : Bool   = false
  prop title           : String
  prop subtitle        : String = ""
  prop size            : Size   = .md
  prop alert           : Bool   = false
  prop closeOnBackdrop : Bool   = true
  prop footer          : Html
  event onClose
  view:
    if isOpen:
      <dialog data-qed-modal="true"
        closedby={"any" if closeOnBackdrop else "closerequest"}
        role={"alertdialog" if alert}
        aria-label={title}
        style={dialogSizeStyle(size)}
        onClose={onClose}>
        <div style={dialogHeadStyle}>
          <div>
            <div role="heading" aria-level="1" style={dialogTitleStyle}>{title}</div>
            {if subtitle != "": <div style={cardSubtitleStyle}>{subtitle}</div>}
          </div>
          <button type="button" aria-label="Close dialog" style={dialogCloseStyle} onClick={onClose}>×</button>
        </div>
        <div style={dialogBodyStyle}>{children}</div>
        {if isNonEmptyHtml(footer): <div style={dialogFootStyle}>{footer}</div>}
      </dialog>
    else:
      ""

/-! ### Tabs (`Ui.Tabs`) -/

style tablistStyle:
  display: flex
  align-items: center
  gap: 0.15rem
  border-bottom: 1px solid Theme.border
  overflow-x: auto
  overflow-y: hidden

style tabBtnBase:
  display: inline-flex
  align-items: center
  gap: 0.4rem
  min-height: Theme.ctrlHeight
  padding: 0.45rem 0.75rem
  font-family: Theme.fontSans
  font-size: 0.8125rem
  font-weight: 500
  color: Theme.muted
  background-color: transparent
  border: 0
  border-bottom: 2px solid transparent
  cursor: pointer
  white-space: nowrap
  flex-shrink: 0
  transition: color Theme.fast ease, border-color Theme.fast ease
  &:hover:not(:disabled):
    color: Theme.text
    background-color: Theme.subtle
    border-radius: 0.25rem 0.25rem 0 0
  &:disabled:
    opacity: 0.5
    cursor: not-allowed
  @media (pointer: coarse):
    min-height: 2.75rem
    font-size: 0.9375rem
  invariant contrast >= 4.5 on Theme.surface
  invariant onBg: contrast >= 4.5 on Theme.bg

style tabBtnActive extends tabBtnBase:
  color: Theme.primary
  border-bottom-color: Theme.primary
  @media (forced-colors: active):
    border-bottom-color: Highlight
  invariant contrast >= 4.5 on Theme.surface
  invariant onBg: contrast >= 4.5 on Theme.bg

def tabBtnStyle (selected : Bool) : Style := if selected then tabBtnActive else tabBtnBase

style tabPanelStyle:
  padding-top: Theme.spaceMd

component Tabs:
  prop tabs      : TabItem[]
  prop active    : String
  prop ariaLabel : String = "Tabs"
  prop idPrefix  : String = "qed-tab"
  event onSelect(id : String)
  view:
    <div>
      <div role="tablist" aria-label={ariaLabel} style={tablistStyle}
        onKeyDown={k => onSelect((nextTabId(tabs, active, k)).getD(active))}>
        {for t in tabs:
          <button key={t.id} type="button" role="tab"
            id={f"{idPrefix}-{t.id}"}
            aria-selected={"true" if active == t.id else "false"}
            tabindex={"0" if active == t.id else "-1"}
            disabled={t.disabled}
            style={tabBtnStyle(active == t.id)}
            onClick={onSelect(t.id)}>
            <span>{t.label}</span>
            {if t.badge != "": <span style={badgeNeutral}>{t.badge}</span>}
          </button>}
      </div>
      <div role="tabpanel" aria-labelledby={f"{idPrefix}-{active}"} tabindex="0" style={tabPanelStyle}>{children}</div>
    </div>

/-! ### Accordion (`Ui.Accordion`, `Ui.AccordionItem`) -/

style accordionGroupStyle:
  background-color: Theme.surface
  border: 1px solid Theme.border
  border-radius: Theme.radiusLg
  overflow: hidden

style accItemStyle:
  border-bottom: 1px solid Theme.border
  &:last-child:
    border-bottom: 0
  &::details-content:
    interpolate-size: allow-keywords
    overflow: clip
    contain: layout
  &:not([open])::details-content:
    block-size: 0
  @media (prefers-reduced-motion: no-preference):
    &::details-content:
      transition: block-size 220ms ease-in-out, content-visibility 220ms ease-in-out, display 220ms ease-in-out
      transition-behavior: allow-discrete

style accTriggerStyle:
  width: 100%
  display: flex
  align-items: center
  justify-content: space-between
  gap: Theme.spaceMd
  min-height: 2.5rem
  padding: 0.55rem 0.85rem
  text-align: left
  background-color: Theme.surface
  color: Theme.text
  border: 0
  list-style: none
  font-family: Theme.fontSans
  font-size: 0.875rem
  font-weight: 600
  cursor: pointer
  transition: background-color Theme.fast ease
  &::-webkit-details-marker:
    display: none
  &:hover:
    background-color: Theme.subtle
  @media (pointer: coarse):
    min-height: 2.75rem
    font-size: 1rem
  invariant contrast >= 7.0

style accLeadStyle:
  display: inline-flex
  align-items: center
  gap: Theme.spaceSm
  min-width: 0

style accChevClosed:
  display: inline-block
  color: Theme.muted
  font-size: 0.75rem
  flex-shrink: 0
  @media (prefers-reduced-motion: no-preference):
    transition: transform Theme.fast ease
  invariant contrast >= 4.5 on Theme.surface

style accChevOpen extends accChevClosed:
  transform: rotate(90deg)
  color: Theme.primary
  invariant contrast >= 4.5 on Theme.surface

def accChevStyle (isOpen : Bool) : Style := if isOpen then accChevOpen else accChevClosed

style accPanelStyle:
  padding: 0.7rem 0.85rem 0.85rem
  border-top: 1px solid Theme.border
  background-color: Theme.bg
  color: Theme.text
  font-size: 0.875rem
  invariant contrast >= 7.0

component Accordion:
  view:
    <div style={accordionGroupStyle}>{children}</div>

component AccordionItem:
  prop title  : String
  prop badge  : String = ""
  prop isOpen : Bool   = false
  prop name   : String = ""
  event onToggle
  view:
    <details style={accItemStyle} open={isOpen} name={name if name != ""} onToggle={onToggle}>
      <summary style={accTriggerStyle}>
        <span style={accLeadStyle}>
          <span aria-hidden="true" style={accChevStyle(isOpen)}>▸</span>
          <span>{title}</span>
        </span>
        {if badge != "": <span style={badgeNeutral}>{badge}</span>}
      </summary>
      <div style={accPanelStyle}>{children}</div>
    </details>

/-! ### Pagination (`Ui.Pagination`) -/

style pagNavStyle:
  display: flex
  align-items: center
  justify-content: space-between
  flex-wrap: wrap
  gap: Theme.spaceSm

style pagSummaryStyle:
  font-family: Theme.fontMono
  font-variant-numeric: tabular-nums
  font-size: 0.75rem
  color: Theme.muted
  invariant contrast >= 4.5 on Theme.bg
  invariant onSurface: contrast >= 4.5 on Theme.surface

style pagListStyle:
  display: inline-flex
  align-items: center
  gap: Theme.spaceXs
  list-style: none
  margin: 0
  padding: 0

style pagBtnBase:
  display: inline-flex
  align-items: center
  justify-content: center
  min-width: Theme.ctrlHeight
  min-height: Theme.ctrlHeight
  padding: 0 0.55rem
  border-radius: Theme.radius
  font-family: Theme.fontSans
  font-variant-numeric: tabular-nums
  font-size: 0.8125rem
  font-weight: 500
  background-color: Theme.surface
  color: Theme.text
  border: 1px solid Theme.borderCtrl
  cursor: pointer
  transition: background-color Theme.fast ease, border-color Theme.fast ease
  &:hover:not(:disabled):
    background-color: Theme.subtle
  &:disabled:
    background-color: Theme.subtle
    color: Theme.muted
    border-color: Theme.border
    cursor: not-allowed
  @media (pointer: coarse):
    min-width: 2.75rem
    min-height: 2.75rem
    font-size: 0.9375rem
  invariant contrast >= 4.5

style pagBtnActive extends pagBtnBase:
  background-color: Theme.primary
  color: Theme.primaryFg
  border-color: Theme.primary
  font-weight: 600
  &:hover:not(:disabled):
    background-color: Theme.primaryHover
  invariant contrast >= 4.5

def pagBtnStyle (current : Bool) : Style := if current then pagBtnActive else pagBtnBase

style pagEllipsisStyle:
  display: inline-flex
  align-items: center
  justify-content: center
  min-width: 1.75rem
  color: Theme.muted
  font-size: 0.875rem
  user-select: none
  invariant contrast >= 4.5 on Theme.bg
  invariant onSurface: contrast >= 4.5 on Theme.surface

component Pagination:
  prop page         : Nat
  prop totalPages   : Nat
  prop siblingCount : Nat  = 1
  prop showSummary  : Bool = true
  event onPage(page : Nat)
  let current = clampPage(page, totalPages)
  let safeTotal = max(totalPages, 1)
  view:
    <nav aria-label="Pagination" style={pagNavStyle}>
      {if showSummary:
        <span style={pagSummaryStyle}>Page {current} of {safeTotal}</span>}
      <ul style={pagListStyle}>
        <li>
          <button type="button" aria-label="Previous page"
            disabled={current <= 1}
            style={pagBtnBase}
            onClick={onPage(max(current - 1, 1))}>‹ Prev</button>
        </li>
        {for item in paginationItems(page, totalPages, siblingCount):
          <li>
            {match item:
              case .ellipsis: <span aria-hidden="true" style={pagEllipsisStyle}>…</span>
              case .page(n):
                <button type="button"
                  aria-current={"page" if n == current}
                  style={pagBtnStyle(n == current)}
                  onClick={onPage(n)}>{n}</button>}
          </li>}
        <li>
          <button type="button" aria-label="Next page"
            disabled={current >= totalPages}
            style={pagBtnBase}
            onClick={onPage(min(current + 1, safeTotal))}>Next ›</button>
        </li>
      </ul>
    </nav>

/-! ### ToastHost (`Ui.ToastHost`) -/

style toastHostStyle:
  position: fixed
  inset: auto Theme.spaceLg Theme.spaceLg auto
  margin: 0
  padding: 0
  border: 0
  background-color: transparent
  z-index: 60
  flex-direction: column
  gap: Theme.spaceSm
  width: 22rem
  max-width: calc(100vw - 2rem)
  pointer-events: none
  overflow: visible
  &:popover-open:
    display: flex
  @supports not selector(:popover-open):
    display: flex

style toastCardBase:
  @keyframes qedToastIn:
    from:
      opacity: 0
      transform: translateY(6px)
    to:
      opacity: 1
      transform: translateY(0)
  pointer-events: auto
  display: flex
  align-items: flex-start
  gap: 0.6rem
  padding: 0.65rem 0.75rem
  border-radius: Theme.radius
  background-color: Theme.surface
  color: Theme.text
  border: 1px solid Theme.borderCtrl
  border-left-width: 3px
  box-shadow: 0 10px 24px rgba(9, 9, 11, 0.16)
  font-size: 0.8125rem
  @media (prefers-reduced-motion: no-preference):
    animation: qedToastIn 150ms ease-out
  invariant contrast >= 7.0

style toastNeutral extends toastCardBase:
  border-left-color: Theme.borderCtrl

style toastInfo extends toastCardBase:
  border-left-color: Theme.info

style toastSuccess extends toastCardBase:
  border-left-color: Theme.success

style toastWarning extends toastCardBase:
  border-left-color: Theme.warning

style toastDanger extends toastCardBase:
  border-left-color: Theme.danger

def toastToneStyle : Tone → Style | .neutral => toastNeutral | .info => toastInfo | .success => toastSuccess | .warning => toastWarning | .danger => toastDanger

style toastIconNeutral extends alertIconStyle:
  color: Theme.text
  background-color: Theme.subtle
  invariant contrast >= 7.0

style toastIconInfo extends alertIconStyle:
  color: Theme.info
  background-color: Theme.infoBg
  invariant contrast >= 4.5

style toastIconSuccess extends alertIconStyle:
  color: Theme.success
  background-color: Theme.successBg
  invariant contrast >= 4.5

style toastIconWarning extends alertIconStyle:
  color: Theme.warning
  background-color: Theme.warningBg
  invariant contrast >= 4.5

style toastIconDanger extends alertIconStyle:
  color: Theme.danger
  background-color: Theme.dangerBg
  invariant contrast >= 4.5

def toastIconStyle : Tone → Style | .neutral => toastIconNeutral | .info => toastIconInfo | .success => toastIconSuccess | .warning => toastIconWarning | .danger => toastIconDanger

style toastMsgStyle:
  color: Theme.muted
  line-height: 1.35
  margin-top: 0.125rem
  invariant contrast >= 4.5 on Theme.surface

component ToastHost:
  prop toasts : ToastItem[]
  event onDismiss(id : Nat)
  view:
    <div popover="manual" data-qed-toasts="true" role="region" aria-live="polite" aria-label="Notifications" style={toastHostStyle}>
      {for t in toasts:
        <div key={toString(t.id)}
          role={"alert" if t.tone == .danger or t.tone == .warning else "status"}
          style={toastToneStyle(t.tone)}>
          <span aria-hidden="true" style={toastIconStyle(t.tone)}>{toneSymbol(t.tone)}</span>
          <div style={alertBodyStyle}>
            {if t.title != "": <div style={alertTitleStyle}>{t.title}</div>}
            <div style={toastMsgStyle}>{t.message}</div>
          </div>
          <button type="button" aria-label="Dismiss notification"
            style={dialogCloseStyle} onClick={onDismiss(t.id)}>×</button>
        </div>}
    </div>

/-! ### Calendar, DatePicker, DateTimePicker & TimezoneSelect -/

style calInlineStyle:
  width: 18.5rem
  background-color: Theme.surface
  color: Theme.text
  border: 1px solid Theme.border
  border-radius: Theme.radiusLg
  overflow: hidden
  invariant contrast >= 7.0

style calCardStyle extends calInlineStyle:
  border-color: Theme.borderCtrl
  box-shadow: 0 10px 24px rgba(9, 9, 11, 0.14)
  invariant contrast >= 7.0

style calHeadStyle:
  display: flex
  align-items: center
  justify-content: space-between
  gap: Theme.spaceSm
  padding: 0.5rem 0.65rem
  border-bottom: 1px solid Theme.border

style calMonthTitleStyle:
  font-family: Theme.fontDisplay
  font-size: 0.9375rem
  font-weight: 600
  color: Theme.text
  invariant contrast >= 7.0 on Theme.surface

style calNavBtnStyle:
  display: inline-flex
  align-items: center
  justify-content: center
  width: 2rem
  height: 2rem
  border-radius: Theme.radius
  background-color: transparent
  color: Theme.text
  border: 1px solid Theme.border
  cursor: pointer
  font-size: 0.9375rem
  line-height: 1
  &:hover:
    background-color: Theme.subtle
  @media (pointer: coarse):
    width: 2.5rem
    height: 2.5rem
  invariant contrast >= 7.0 on Theme.surface

style calGridWrapStyle:
  padding: 0.45rem 0.55rem 0.55rem

style calWeekdaysStyle:
  display: grid
  grid-template-columns: repeat(7, 1fr)
  gap: 2px
  margin-bottom: 0.25rem
  text-align: center

style calWeekdayStyle:
  font-size: 0.75rem
  font-weight: 600
  color: Theme.muted
  padding: 0.15rem 0
  invariant contrast >= 4.5 on Theme.surface

style calDaysStyle:
  display: grid
  grid-template-columns: repeat(7, 1fr)
  gap: 2px

style calDayBase:
  display: inline-flex
  align-items: center
  justify-content: center
  min-height: 2rem
  border-radius: Theme.radiusSm
  border: 1px solid transparent
  background-color: transparent
  color: Theme.text
  font-family: Theme.fontSans
  font-variant-numeric: tabular-nums
  font-size: 0.8125rem
  cursor: pointer
  transition: background-color Theme.fast ease, border-color Theme.fast ease
  &:hover:not(:disabled):
    background-color: Theme.subtle
  &:disabled:
    color: Theme.muted
    opacity: 0.42
    text-decoration: line-through
    cursor: not-allowed
  @media (pointer: coarse):
    min-height: 2.4rem
    font-size: 0.875rem
  @media (forced-colors: active):
    border-color: ButtonText
  invariant contrast >= 7.0 on Theme.surface

style calDayOut extends calDayBase:
  color: Theme.muted
  invariant contrast >= 4.5 on Theme.surface

style calDayToday extends calDayBase:
  border-color: Theme.primary
  font-weight: 700
  invariant contrast >= 7.0 on Theme.surface

style calDaySelected extends calDayBase:
  background-color: Theme.primary
  color: Theme.primaryFg
  border-color: Theme.primary
  font-weight: 600
  &:hover:not(:disabled):
    background-color: Theme.primaryHover
  &:disabled:
    background-color: Theme.subtle
    color: Theme.muted
    border-color: Theme.border
  invariant contrast >= 4.5

def calDayStyle (inMonth isSelected isToday : Bool) : Style :=
  if isSelected then calDaySelected else if isToday then calDayToday else if inMonth then calDayBase else calDayOut

style calEmbedStyle:
  width: 100%

def calWrapStyle (embedded : Bool) : Style := if embedded then calEmbedStyle else calInlineStyle
def calWeekdayNames : List String := ["Su", "Mo", "Tu", "We", "Th", "Fr", "Sa"]
def calDayLabel (d : Date) : String := s!"{monthName d.month} {d.day}, {d.year}"

component Calendar:
  prop selected : Date? = none
  prop today    : Date? = none
  prop minDate  : Date? = none
  prop maxDate  : Date? = none
  prop embedded : Bool  = false
  bind month    : CalendarMonth
  event onSelect(d : Date)
  view:
    <div style={calWrapStyle(embedded)}>
      <div style={calHeadStyle}>
        <button type="button" aria-label="Previous month" style={calNavBtnStyle}
          onClick={month = month.prev}>‹</button>
        <div style={calMonthTitleStyle}>{monthName(CalendarMonth.clampMonth(month.month))} {month.year}</div>
        <button type="button" aria-label="Next month" style={calNavBtnStyle}
          onClick={month = month.next}>›</button>
      </div>
      <div style={calGridWrapStyle}>
        <div aria-hidden="true" style={calWeekdaysStyle}>
          {for wd in calWeekdayNames: <span style={calWeekdayStyle}>{wd}</span>}
        </div>
        <div role="group" aria-label="Calendar days" style={calDaysStyle}>
          {for cell in monthGrid(month.year, month.month):
            <button type="button"
              aria-label={calDayLabel(cell.date)}
              aria-current={"date" if selected == some(cell.date)}
              disabled={dateOutOfRange(cell.date, minDate, maxDate)}
              style={calDayStyle(cell.inMonth, selected == some(cell.date), today == some(cell.date))}
              onClick={onSelect(cell.date)}>{cell.date.day}</button>}
        </div>
      </div>
    </div>

style dtTriggerStyle:
  anchor-name: --qed-dp
  width: 100%
  min-height: Theme.ctrlHeight
  padding: 0.4rem 0.65rem
  display: flex
  align-items: center
  justify-content: space-between
  gap: Theme.spaceSm
  background-color: Theme.surface
  color: Theme.text
  border: 1px solid Theme.borderCtrl
  border-radius: Theme.radius
  font-family: Theme.fontMono
  font-variant-numeric: tabular-nums
  font-size: 0.8125rem
  cursor: pointer
  text-align: left
  transition: border-color Theme.fast ease, background-color Theme.fast ease
  &:hover:
    background-color: Theme.subtle
  @media (pointer: coarse):
    min-height: 2.75rem
    font-size: 1rem
  invariant contrast >= 7.0

style dtTriggerInvalidStyle extends dtTriggerStyle:
  border-color: Theme.danger
  border-width: 2px
  padding: calc(0.4rem - 1px) calc(0.65rem - 1px)
  invariant contrast >= 7.0

def dtTriggerClass (err : String) : Style := if err == "" then dtTriggerStyle else dtTriggerInvalidStyle

style dtPlaceholderStyle:
  color: Theme.muted
  font-family: Theme.fontSans
  invariant contrast >= 4.5 on Theme.surface

style dtPopoverWrapStyle:
  position: relative
  anchor-scope: all

style dtPopoverPosStyle:
  margin: auto
  padding: 0
  position-anchor: --qed-dp
  @supports (position-area: block-end) and (anchor-scope: all):
    inset: auto
    margin: 0
    margin-top: Theme.spaceXs
    position-area: block-end span-inline-end
    position-try-fallbacks: flip-block, flip-inline, flip-block flip-inline

style dtTimeRowStyle:
  display: flex
  align-items: center
  justify-content: space-between
  gap: Theme.spaceSm
  padding: 0.5rem 0.65rem
  border-top: 1px solid Theme.border
  background-color: Theme.subtle

style dtTimeControlsStyle:
  display: inline-flex
  align-items: center
  gap: 0.35rem

style dtSelectStyle:
  min-height: 2rem
  padding: 0.15rem 0.4rem
  border-radius: Theme.radiusSm
  background-color: Theme.surface
  color: Theme.text
  border: 1px solid Theme.borderCtrl
  font-family: Theme.fontMono
  font-variant-numeric: tabular-nums
  font-size: 0.8125rem
  cursor: pointer
  @media (pointer: coarse):
    min-height: 2.5rem
    font-size: 0.9375rem
  invariant contrast >= 7.0

style dtFootStyle:
  display: flex
  align-items: center
  justify-content: space-between
  gap: Theme.spaceXs
  padding: 0.45rem 0.65rem
  border-top: 1px solid Theme.border

style dtFootLeftStyle:
  display: inline-flex
  align-items: center
  gap: Theme.spaceXs

component DatePopoverShell:
  prop label       : String = ""
  prop displayText : String = ""
  prop placeholder : String = "Select date..."
  prop error       : String = ""
  prop hint        : String = ""
  prop hasValue    : Bool   = false
  prop hasToday    : Bool   = false
  bind isOpen      : Bool
  event onToday
  event onClear
  view:
    <div style={[fieldWrapStyle, dtPopoverWrapStyle]}>
      {if label != "": <span style={fieldLabelStyle}>{label}</span>}
      <button type="button" aria-haspopup="dialog"
        aria-expanded={"true" if isOpen else "false"}
        aria-label={placeholder if label == "" else label}
        aria-invalid={"false" if error == "" else "true"}
        style={dtTriggerClass(error)}
        onClick={isOpen = not isOpen}>
        {if hasValue: <span>{displayText}</span>
         else: <span style={dtPlaceholderStyle}>{placeholder}</span>}
        <span aria-hidden="true">▾</span>
      </button>
      {if isOpen:
        <div popover="auto" data-qed-popover-open="true" role="dialog"
          aria-label={"Choose date" if label == "" else label}
          style={[calCardStyle, dtPopoverPosStyle]}
          onToggle={isOpen = false} onEscape={isOpen = false}>
          {children}
          <div style={dtFootStyle}>
            <div style={dtFootLeftStyle}>
              {if hasToday: <button type="button" style={[btnGhost, btnSm]} onClick={onToday}>Today</button>}
              <button type="button" style={[btnGhost, btnSm]} onClick={onClear}>Clear</button>
            </div>
            <button type="button" style={[btnPrimary, btnSm]} onClick={isOpen = false}>Done</button>
          </div>
        </div>}
      {fieldFeedback(error, hint)}
    </div>

component DatePicker:
  prop label       : String = ""
  prop placeholder : String = "Select date..."
  prop error       : String = ""
  prop hint        : String = ""
  prop today       : Date?  = none
  prop minDate     : Date?  = none
  prop maxDate     : Date?  = none
  bind isOpen      : Bool
  bind month       : CalendarMonth
  bind value       : Date?
  view:
    <DatePopoverShell label={label} displayText={(value.map(toString)).getD("")}
      placeholder={placeholder} error={error} hint={hint}
      hasValue={value.isSome} hasToday={today.isSome}
      bind:isOpen={isOpen} onToday={value = today} onClear={value = none}>
      <Calendar embedded={true} bind:month={month} selected={value}
        today={today} minDate={minDate} maxDate={maxDate}
        onSelect={d => value = some(d)}/>
    </DatePopoverShell>

def parseIntOr (raw : String) (fallback : Int) : Int := (raw.toInt?).getD fallback
def parseNatOr (raw : String) (fallback : Nat) : Nat := (raw.toNat?).getD fallback

component TimezoneSelect:
  prop options   : TzOption[] = commonTimezones
  prop ariaLabel : String     = "Timezone"
  bind offsetMin : Int
  view:
    <select aria-label={ariaLabel} value={toString(offsetMin)} style={dtSelectStyle}
      onChange={raw => offsetMin = parseIntOr(raw, offsetMin)}>
      {for opt in options:
        <option value={toString(opt.offsetMin)}>{opt.label}</option>}
    </select>

def dtDate (v : Option Timestamp) (tzOffsetMin : Int) : Option Date := v.map fun ts => (ts.toDateTimeParts tzOffsetMin).1
def dtHour (v : Option Timestamp) (tzOffsetMin : Int) : Nat := (v.map fun ts => (ts.toDateTimeParts tzOffsetMin).2.1).getD 9
def dtMinute (v : Option Timestamp) (tzOffsetMin : Int) : Nat := (v.map fun ts => (ts.toDateTimeParts tzOffsetMin).2.2).getD 0

def dtDisplayParts (p? : Option (Date × Nat × Nat)) (tzOffsetMin : Int) (tzLabel : String) : String :=
  match p? with
  | none => ""
  | some (d, h, m) =>
      let tz := if tzLabel == "" then formatTzOffset tzOffsetMin else tzLabel
      s!"{d} {pad2Str h}:{pad2Str m} {tz}"

def dtDisplay (v : Option Timestamp) (tzOffsetMin : Int) (tzLabel : String) : String :=
  dtDisplayParts (v.map (·.toDateTimeParts tzOffsetMin)) tzOffsetMin tzLabel

def dtParts (v : Option Timestamp) (cm : CalendarMonth) (today : Option Date) (tzOffsetMin : Int) : Date × Nat × Nat :=
  match v with
  | some ts => ts.toDateTimeParts tzOffsetMin
  | none    => (today.getD ((Date.mk? cm.year (CalendarMonth.clampMonth cm.month) 1).getD default), 9, 0)

def dtWithDate (v : Option Timestamp) (d : Date) (tzOffsetMin : Int) : Timestamp :=
  let (_, h, m) := match v with | some ts => ts.toDateTimeParts tzOffsetMin | none => (d, 9, 0)
  Timestamp.fromDateTime d h m tzOffsetMin

def dtWithHour (v : Option Timestamp) (raw : String) (cm : CalendarMonth) (today : Option Date) (tzOffsetMin : Int) : Timestamp :=
  let (d, h, m) := dtParts v cm today tzOffsetMin
  Timestamp.fromDateTime d (parseNatOr raw h) m tzOffsetMin

def dtWithMinute (v : Option Timestamp) (raw : String) (cm : CalendarMonth) (today : Option Date) (tzOffsetMin : Int) : Timestamp :=
  let (d, h, m) := dtParts v cm today tzOffsetMin
  Timestamp.fromDateTime d h (parseNatOr raw m) tzOffsetMin

component DateTimePicker:
  prop label       : String     = ""
  prop placeholder : String     = "Select date & time..."
  prop error       : String     = ""
  prop hint        : String     = ""
  prop today       : Date?      = none
  prop minDate     : Date?      = none
  prop maxDate     : Date?      = none
  prop minuteStep  : Nat        = 5
  prop tzOffsetMin : Int        = 0
  prop tzLabel     : String     = ""
  prop tzSlot      : Html
  bind isOpen      : Bool
  bind month       : CalendarMonth
  bind value       : Timestamp?
  let curParts = value.map(ts => ts.toDateTimeParts(tzOffsetMin))
  view:
    <DatePopoverShell label={label} displayText={dtDisplayParts(curParts, tzOffsetMin, tzLabel)}
      placeholder={placeholder} error={error} hint={hint}
      hasValue={value.isSome} hasToday={today.isSome}
      bind:isOpen={isOpen}
      onToday={value = today.map(d => dtWithDate(value, d, tzOffsetMin))}
      onClear={value = none}>
      <Calendar embedded={true} bind:month={month} selected={curParts.map(p => p.1)}
        today={today} minDate={minDate} maxDate={maxDate}
        onSelect={d => value = some(dtWithDate(value, d, tzOffsetMin))}/>
      <div style={dtTimeRowStyle}>
        <span style={fieldLabelStyle}>Time</span>
        <div style={dtTimeControlsStyle}>
          <select aria-label="Hour" value={toString((curParts.map(p => p.2.1)).getD(9))} style={dtSelectStyle}
            onChange={raw => value = some(dtWithHour(value, raw, month, today, tzOffsetMin))}>
            {for h in hourOptions: <option value={toString(h)}>{pad2Str(h)}</option>}
          </select>
          <span aria-hidden="true">:</span>
          <select aria-label="Minute" value={toString(snapMinute((curParts.map(p => p.2.2)).getD(0), minuteStep))} style={dtSelectStyle}
            onChange={raw => value = some(dtWithMinute(value, raw, month, today, tzOffsetMin))}>
            {for m in minuteOptions(minuteStep): <option value={toString(m)}>{pad2Str(m)}</option>}
          </select>
          {if not isNonEmptyHtml(tzSlot):
            <span style={badgeNeutral}>{tzLabel if tzLabel != "" else formatTzOffset(tzOffsetMin)}</span>}
        </div>
      </div>
      {if isNonEmptyHtml(tzSlot):
        <div style={dtTimeRowStyle}>
          <span style={fieldLabelStyle}>Timezone</span>
          {tzSlot}
        </div>}
    </DatePopoverShell>

end Qed.Ui

end
