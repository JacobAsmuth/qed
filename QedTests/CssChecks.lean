import Qed
import QedTests.CheckHelper
open Qed

namespace CssChecks
style AppTheme:
  color brand   = #0055aa
  color surface = #ffffff
  color text    = #111827
  color muted   = #4b5563
  len   spaceSm = 0.5rem
  len   spaceMd = 1rem
  len   radius  = 8px
  num   lineH   = 1.5
  font  sans    = system-ui, sans-serif
  time  fast    = 150ms
  dark:
    color brand   = #60a5fa
    color surface = #111827
    color text    = #f9fafb
    color muted   = #d1d5db
  reset *:
    box-sizing: border-box
    margin: 0
  @keyframes fadeIn:
    from:
      opacity: 0
      transform: translateY(4px)
    to:
      opacity: 1
      transform: translateY(0)
  invariant textReadable:  contrast(text, surface) >= 4.5
  invariant brandReadable: contrast(brand, surface) >= 4.5
  invariant mutedReadable: contrast(muted, surface) >= 4.5
expect_err "WCAG contrast invariant `badContrast` failed in light mode: contrast(fg=#777777, bg=#ffffff) is 4.47:1, required >= 4.50:1" in
style BadLightTheme:
  color fg = #777777
  color bg = #ffffff
  invariant badContrast: contrast(fg, bg) >= 4.5
expect_err "WCAG contrast invariant `badDark` failed in dark mode: contrast(fg=#222222, bg=#111111) is 1.18:1, required >= 4.50:1" in
style BadDarkTheme:
  color fg = #111111
  color bg = #ffffff
  dark:
    color fg = #222222
    color bg = #111111
  invariant badDark: contrast(fg, bg) >= 4.5
style baseBtn:
  display: inline-flex
  align-items: center
  padding: AppTheme.spaceSm AppTheme.spaceMd
  border-radius: AppTheme.radius
  border: 1px solid #d1d5db
  cursor: pointer
  font-family: AppTheme.sans
  &:hover:
    opacity: 0.9
  &:focus-visible:
    outline: 2px solid AppTheme.brand
style primaryBtn extends baseBtn:
  background-color: AppTheme.brand
  color: AppTheme.surface
  border: 1px solid AppTheme.brand
  animation: fadeIn 200ms ease-out
  &:hover:
    opacity: 1
    transform: translateY(-1px)
  @media (max-width: 600px):
    width: 100%
style strictCard:
  invariant strict_tokens
  padding: AppTheme.spaceMd
  background-color: AppTheme.surface
  color: AppTheme.text
  border-radius: AppTheme.radius
  margin: 0 auto
  max-width: 100%
bad_style "unknown CSS property `border-raduis` (did you mean `border-radius`?)" badPropTypo : border-raduis: 8px
bad_style "type mismatch in CSS `padding`: token `CssChecks.AppTheme.brand` has kind `color`, expected `len`" badTokenType : padding: AppTheme.brand
bad_style "in `color`: invalid hex color `#xyz`" badHexLit : color: #xyz
bad_style "in `color`: `rgb(300, 0, 0)`: channel value `300` is out of range (must be 0..255)" badRgbLit : color: rgb(300, 0, 0)
bad_style "`strict_tokens` violation on `color`: raw color `#ffffff` is disallowed" badStrictColor :
  invariant strict_tokens
  color: #ffffff
bad_style "`strict_tokens` violation on `padding`: raw length `12px` is disallowed" badStrictLen :
  invariant strict_tokens
  padding: 12px
style modernStyle:
  box-sizing: border-box
  flex-wrap: wrap
  overflow: hidden
  text-decoration: underline
  white-space: nowrap
  min-height: 100dvh
  max-width: 65ch
  width: clamp(20rem, 50vw, 45rem)
  color: oklch(0.6 0.15 250)
  background-color: rgb(255, 255, 255)
  @media (prefers-color-scheme: dark):
    background-color: #111827
bad_style "unknown style `noSuchStyle` in `extends`" badExtends extends noSuchStyle : color: #ffffff
component StyledCard:
  prop title : String
  style wrapper:
    padding: AppTheme.spaceMd
    background-color: AppTheme.surface
    color: AppTheme.text
    border-radius: AppTheme.radius
  view: <article {wrapper}><h2>{title}</h2></article>
component StyledShowcase:
  stylesheet "app.css"
  state active   : Bool = false
  state progress : Nat  = 40
  style shell:
    max-width: 40rem
    margin: 2rem auto
    font-family: AppTheme.sans
    line-height: AppTheme.lineH
  style pill extends baseBtn:
    border-radius: 999px
  style pillActive extends pill:
    background-color: AppTheme.brand
    color: AppTheme.surface
  style progressBox:
    padding: 0.5rem
    margin-top: 1rem
  action toggle: active = not active
  invariant activeValid: roleHasOneOf("toggle", [pillActive, pill])
  invariant exclusive:   noConflictingStyles([pillActive, pill])
  view: <div {shell}><StyledCard title="Verified CSS"/><button role="toggle" {pillActive if active else pill} onClick={.toggle}>Toggle</button><div {progressBox} {inlineStyle([width(pct(progress))])} {styleVars([cssVar(AppTheme.brand, hex("0055aa"))])}>Progress: {progress}%</div></div>
invariant showcaseThemeCovered: AppTheme.coversAll(StyledShowcase.app.styles)
style OtherTheme:
  color doesNotExist = #123456
style orphanStyle:
  color: OtherTheme.doesNotExist
invariant orphanMissingTokens: AppTheme.missingTokens([orphanStyle]) == ["does-not-exist"]
expect_err "Invariant `badOrphanTheme` failed" in invariant badOrphanTheme: AppTheme.coversAll([orphanStyle])

/-! ## Unified Root Style (Tokens + Dark + Reset + Keyframes + Scoped Rules + Invariants) -/
style RootShell:
  color bg     = #ffffff
  color ink    = #0f172a
  color accent = #15694b
  len   pad    = 24px
  font  bodyF  = system-ui, sans-serif
  dark:
    color bg  = #0f172a
    color ink = #f8fafc
  reset body:
    margin: 0
    background-color: RootShell.bg
    color: ink
  @keyframes pulse:
    from:
      opacity: 0.8
    to:
      opacity: 1
  background-color: bg
  color: ink
  padding: pad
  font-family: bodyF
  cursor: text
  animation: pulse 1s ease
  invariant strict_tokens
  invariant pairReadable: contrast(ink, bg) >= 4.5
  invariant whiteOnAccent: contrast(#ffffff, accent) >= 4.5
  invariant contrast >= 4.5
component RootShellDemo:
  state count : Nat = 0
  view: <main {RootShell}><span>{count}</span></main>
check_decls [RootShell.pairReadable, RootShell.whiteOnAccent, RootShell_contrast]
invariant rootShellCovered: RootShell.coversAll(RootShellDemo.app.styles)
invariant rootShellContrast: RootShell.checkContrast(RootShellDemo.app.styles)

/-! ## Style & Stylesheet WCAG Contrast Verification -/
style goodContrastBtn extends baseBtn:
  color: #ffffff
  background-color: #15694b
  &:hover:
    background-color: #0d4a34
  invariant contrast >= 4.5
style goodThemedCard:
  color: AppTheme.text
  background-color: AppTheme.surface
  invariant contrast >= 4.5
style goodFgOnlyLabel:
  color: AppTheme.muted
  invariant contrast >= 4.5 on AppTheme.surface
style goodNamedOnHex:
  color: #15694b
  invariant readable: contrast >= 4.5 on #ffffff
style goodRgbPill:
  color: rgb(255, 255, 255)
  background-color: rgb(20, 21, 24)
  invariant contrast >= 4.5
component ContrastCard:
  style body:
    color: AppTheme.text
    background-color: AppTheme.surface
    invariant contrast >= 4.5
  view: <div {body}>Readable</div>
check_decls [goodContrastBtn_contrast, goodThemedCard_contrast, goodFgOnlyLabel_contrast, goodNamedOnHex.readable, goodRgbPill_contrast, ContrastCard.body_contrast]
invariant showcaseContrast: AppTheme.checkContrast(StyledShowcase.app.styles)
invariant styleListContrast: AppTheme.checkContrast([goodContrastBtn, goodThemedCard, goodRgbPill, primaryBtn, strictCard])
invariant fgOnlyContrast: AppTheme.checkContrast([goodFgOnlyLabel], 450, some(AppTheme.surface))
bad_style "WCAG contrast check failed (required >= 4.50:1):\n  • style `qed-lowContrastBtn-" lowContrastBtn :
  color: #888888
  background-color: #ffffff
  invariant contrast >= 4.5
bad_style "WCAG contrast check failed (required >= 4.50:1):\n  • style `qed-badHoverContrast-" badHoverContrast :
  color: #ffffff
  background-color: #141518
  &:hover:
    background-color: #cccccc
  invariant contrast >= 4.5
style SplitContrastTheme:
  color ink = #111827
  color bg  = #ffffff
  dark:
    color ink = #222222
    color bg  = #111111
bad_style "(dark): color `var(--ink)` on background-color `var(--bg)` is 1.18:1" badDarkModeBtn :
  color: SplitContrastTheme.ink
  background-color: SplitContrastTheme.bg
  invariant contrast >= 4.5
bad_style "`contrast >= 4.50:1` on style `fgOnlyMissingBg` requires both `color` and `background-color` (or `on <bg>`)." fgOnlyMissingBg :
  color: #141518
  invariant contrast >= 4.5
bad_style "dark override for unknown token `ghost`" badDarkUnknown :
  color bg = #ffffff
  dark:
    color ghost = #000000
bad_style "dark override kind mismatch for `bg`: declared as `color`, overridden as `len`" badDarkKind :
  color bg = #ffffff
  dark:
    len bg = 4px
bad_style "unknown style invariant `bogus`" badInvSyntax :
  color: #ffffff
  invariant bogus
style badVerifyBtn:
  color: #999999
  background-color: #ffffff
invariant badVerifyBtnReport:
  (findStylesContrastViolations(450, [], none, [goodContrastBtn, badVerifyBtn])).map(v => formatContrastX100(v.ratioX100)) == ["2.84:1"]
expect_err "Invariant `badVerifyContrast` failed" in invariant badVerifyContrast: checkStylesContrast(450, [], none, [goodContrastBtn, badVerifyBtn])

style blockCommentedCard:
  /* leading full-line comment */
  color: #111827 /* trailing comment */
  /* multi-line
     block comment */
  background-color: #ffffff
  grid-column: 1/-1
  &:hover: /* header comment */
    /* nested comment */
    background-color: #f3f4f6
  /* trailing comment at end of block */

component BlockCommentStyleComp:
  style box:
    /* inside component style */
    padding: 8px /* inline note */
  view: <div {box}>ok</div>

invariant blockCommentedCardOk:
  Qed.Str.contains(blockCommentedCard.raw, "1/-1"),
  Qed.Str.contains(blockCommentedCard.raw, "#111827"),
  not Qed.Str.contains(blockCommentedCard.raw, "comment")
end CssChecks
