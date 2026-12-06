module
prelude
public import Qed
public import Qed.Ui
import QedTests.CheckHelper

@[expose] public section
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
  invariant strictTokens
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
bad_style "`strictTokens` violation on `color`: raw color `#ffffff` is disallowed" badStrictColor :
  invariant strictTokens
  color: #ffffff
bad_style "`strictTokens` violation on `padding`: raw length `12px` is disallowed" badStrictLen :
  invariant strictTokens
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
  view: <article style={wrapper}><h2>{title}</h2></article>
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
  invariant activeValid: testIdHasOneOf("toggle", [pillActive, pill])
  invariant exclusive:   noConflictingStyles([pillActive, pill])
  view: <div style={shell}><StyledCard title="Verified CSS"/><button testId="toggle" style={pillActive if active else pill} onClick={.toggle}>Toggle</button><div style={[progressBox, inlineStyle([width(pct(progress))]), styleVars([cssVar(AppTheme.brand, hex("0055aa"))])]}>Progress: {progress}%</div></div>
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
  invariant strictTokens
  invariant pairReadable: contrast(ink, bg) >= 4.5
  invariant whiteOnAccent: contrast(#ffffff, accent) >= 4.5
  invariant contrast >= 4.5
component RootShellDemo:
  state count : Nat = 0
  view: <main style={RootShell}><span>{count}</span></main>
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
  view: <div style={body}>Readable</div>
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
  view: <div style={box}>ok</div>

invariant blockCommentedCardOk:
  Qed.Str.contains(blockCommentedCard.raw, "1/-1"),
  Qed.Str.contains(blockCommentedCard.raw, "#111827"),
  not Qed.Str.contains(blockCommentedCard.raw, "comment")

/-! ## Built-in `Qed.Ui.Theme` & CSS `color-scheme` / `font-variant-numeric` Checks -/
style numericSchemeBox:
  color-scheme: light dark
  font-variant-numeric: tabular-nums lining-nums
  background-color: Ui.Theme.surface
  color: Ui.Theme.text
  border: 1px solid Ui.Theme.borderCtrl
  border-radius: Ui.Theme.radius
  invariant strictTokens
  invariant contrast >= 7.0

bad_style "invalid value `sepia` for CSS property `color-scheme`" badColorScheme : color-scheme: sepia
bad_style "invalid value `bogus-nums` for CSS property `font-variant-numeric`" badFontVarNum : font-variant-numeric: bogus-nums

schema UiDemoAccount:
  email : String where '@' in email, email.length >= 3
  role  : radios("role", [("reader", "Reader"), ("author", "Author")])
  agree : Bool where agree

component UiThemeFormDemo:
  state submitted : UiDemoAccount?
  view:
    <main style={Ui.Theme}>
      <h1>Create account</h1>
      <div style={numericSchemeBox}>
        <UiDemoAccount.Form reset onSubmit={submitted = some(_)}/>
      </div>
    </main>

invariant uiThemeCovered: Ui.Theme.coversAll(UiThemeFormDemo.app.styles)
invariant uiThemeContrast: Ui.Theme.checkContrast(UiThemeFormDemo.app.styles)

/-! ## Phase 1 `Qed.Ui` Core Pure Primitives Checks -/
router UiDemoRoute:
  * catalog = "/"
  detail(id: Nat) = "/books/:id"

component UiBadgeOnly:
  state ok : Bool = true
  view:
    <div><Ui.Badge tone={.success}>Ready</Ui.Badge></div>

component UiPrimitivesShowcase:
  state slug            : String   = "qed-ui"
  state search          : String   = ""
  state pw              : String   = ""
  state bio             : String   = "Verified UI"
  state strictOn        : Bool     = false
  state requireVerified : Bool     = false
  state autoCss         : Bool     = true
  state accessLogs      : Bool     = false
  state loading         : Bool     = false
  state showErr         : Bool     = false
  state items           : String[] = ["Lean 4"]
  state clicks          : Nat      = 0

  action save:
    clicks += 1
  action clearItems:
    items = []
  action setSearch(q : String):
    search = q
  action setPw(v : String):
    pw = v
  action setRequireVerified(v : Bool):
    requireVerified = v
  action toggleAccessLogs:
    accessLogs = not accessLogs

  view:
    <main style={Ui.Theme}>
      <h1>Primitives Showcase</h1>
      <Ui.Card title="Settings" subtitle="Verified controls"
        headerAction={<Ui.Badge tone={.success} title="Protected production branch">Healthy</Ui.Badge>}
        footer={<Ui.Button variant={.primary} size={.sm} loading={loading} title="Save settings" onClick={.save}>Save</Ui.Button>}>
        <Ui.Input label="Slug" id="slug" placeholder="my-app" hint="Lowercase only" error={"Invalid slug" if showErr else ""} bind:value={slug}/>
        <Ui.Input inline={true} size={.sm} ariaLabel="Filter items" placeholder="Search..." value={search} onInput={.setSearch}/>
        <Ui.Input label="New password" inputType="password" id="new-pw" name="password" autocomplete="new-password" value={pw} onInput={.setPw}/>
        <Ui.Textarea label="Summary" rows={3} bind:value={bio}/>
        <Ui.Switch label="Strict tokens" hint="Reject raw hex" bind:checked={strictOn}/>
        <Ui.Switch label="Require verified" title="Enforce verified email" checked={requireVerified} onChange={.setRequireVerified}/>
        <Ui.Checkbox label="Extract CSS" bind:checked={autoCss}/>
        <Ui.Checkbox label="Access logs" id="access-logs" name="access_logs" hint="Store request logs" checked={accessLogs} onChange={_ => .toggleAccessLogs}/>
      </Ui.Card>
      <Ui.Card title="Links & Feedback">
        <Ui.LinkButton href={UiDemoRoute.detail(1)} variant={.secondary}>Book 1</Ui.LinkButton>
        <Ui.LinkButton href={url("https://lean-lang.org")} variant={.ghost} external={true} title="Open Lean docs">Lean Docs</Ui.LinkButton>
        <Ui.Button variant={.danger} size={.lg} disabled={true} onClick={.clearItems}>Delete</Ui.Button>
        <Ui.Alert tone={.danger if showErr else .info} title="Status">All invariants checked.</Ui.Alert>
        <Ui.Spinner size={.sm} label="Syncing"/>
      </Ui.Card>
      {if items.isEmpty:
        <Ui.EmptyState title="No items" description="Add one to begin."
          action={<Ui.Button variant={.secondary} onClick={.save}>Restore</Ui.Button>}/>
      else:
        <ul>{for item in items:
          <li key={item}><Ui.Badge tone={.neutral}>{item}</Ui.Badge></li>}</ul>}
    </main>

component UiA11yComposed:
  state name    : String = ""
  state enabled : Bool   = true
  action ping:
    enabled = not enabled
  view:
    <main>
      <h1>Settings</h1>
      <Ui.Card title="Profile" headerAction={<Ui.Badge tone={.success}>Active</Ui.Badge>}>
        <Ui.Input label="Display name" bind:value={name}/>
        <Ui.Switch label="Alerts" bind:checked={enabled}/>
        <Ui.Button variant={.primary} onClick={.ping}>Save</Ui.Button>
      </Ui.Card>
    </main>
  invariant accessible: a11yValid holdsIn view

invariant uiBadgeOnlyCovered: Ui.Theme.coversAll(UiBadgeOnly.app.styles)
invariant uiBadgeOnlyContrast: Ui.Theme.checkContrast(UiBadgeOnly.app.styles)
invariant uiPrimCovered: Ui.Theme.coversAll(UiPrimitivesShowcase.app.styles)
invariant uiPrimContrast: Ui.Theme.checkContrast(UiPrimitivesShowcase.app.styles)

/-! ## Phase 2 `Qed.Ui` Interactive, Overlay & Date/Time Checks -/
schema UiEventForm:
  title    : String    where title.length > 0
  startsAt : Timestamp

def phase2Tabs : Array Ui.TabItem := #[
  { id := "overview", label := "Overview", badge := "3" },
  { id := "proofs",   label := "Proofs" },
  { id := "legacy",   label := "Legacy", disabled := true }
]

def phase2Today : Date := (Date.mk? 2026 12 1).getD default
def phase2MinD  : Date := (Date.mk? 2026 12 1).getD default
def phase2MaxD  : Date := (Date.mk? 2026 12 20).getD default

component UiPhase2Showcase:
  state dlgOpen   : Bool             = false
  state activeTab : String           = "overview"
  state accOpen   : Bool             = true
  state curPage   : Nat              = 6
  state toasts    : Ui.ToastItem[]   = [{ id = 1, tone = .success, title = "Saved", message = "Record verified." }]
  state calMonth  : Ui.CalendarMonth = { year = 2026, month = 12 }
  state pickedD   : Date?            = some(phase2Today)
  state dpOpen    : Bool             = false
  state dtOpen    : Bool             = false
  state publishAt : Timestamp?       = some(Timestamp.fromDateTime(phase2Today, 14, 30, 0))
  state tzOffset  : Int              = -480
  state savedEvt  : UiEventForm?     = none

  action openDlg: dlgOpen = true
  action closeDlg: dlgOpen = false
  action pickTab(id : String): activeTab = id
  action toggleAcc: accOpen = not accOpen
  action goPage(p : Nat): curPage = p
  action dismissToast(id : Nat): toasts = toasts.filter(t => t.id != id)
  action setTz(off : Int): tzOffset = off
  start Cmd.localTzOffset(.setTz)
  action notify:
    toasts = toasts.push({ id = 2, tone = .info, title = "Queued", message = "Auto-dismiss scheduled." })
    Ui.Toast.scheduleDismiss(2, .dismissToast)

  view:
    <main style={Ui.Theme}>
      <h1>Phase 2 Showcase</h1>
      <Ui.Tabs tabs={phase2Tabs} active={activeTab} onSelect={.pickTab}>
        <Ui.Accordion>
          <Ui.AccordionItem title="Schedule" badge="UTC" isOpen={accOpen} onToggle={.toggleAcc}>
            <Ui.DatePicker label="Release date" today={some(phase2Today)}
              minDate={some(phase2MinD)} maxDate={some(phase2MaxD)}
              bind:isOpen={dpOpen} bind:month={calMonth} bind:value={pickedD}/>
            <Ui.DateTimePicker label="Publish at" today={some(phase2Today)}
              minDate={some(phase2MinD)} maxDate={some(phase2MaxD)}
              tzOffsetMin={tzOffset}
              tzSlot={<Ui.TimezoneSelect bind:offsetMin={tzOffset}/>}
              bind:isOpen={dtOpen} bind:month={calMonth} bind:value={publishAt}/>
            <Ui.Calendar bind:month={calMonth} selected={pickedD} today={some(phase2Today)}
              onSelect={pickedD = some(_)}/>
          </Ui.AccordionItem>
        </Ui.Accordion>
      </Ui.Tabs>
      <Ui.Pagination page={curPage} totalPages={12} onPage={.goPage}/>
      <Ui.Button variant={.primary} onClick={.openDlg}>Open Dialog</Ui.Button>
      <Ui.Button variant={.secondary} onClick={.notify}>Notify</Ui.Button>
      <UiEventForm.Form reset onSubmit={savedEvt = some(_)}/>
      <Ui.Dialog isOpen={dlgOpen} title="Confirm Release" subtitle="Modal check"
        size={.sm} alert={true} closeOnBackdrop={false} onClose={.closeDlg}
        footer={<Ui.Button variant={.danger} onClick={.closeDlg}>Confirm</Ui.Button>}>
        <p>Publish this release now?</p>
      </Ui.Dialog>
      <Ui.ToastHost toasts={toasts} onDismiss={.dismissToast}/>
    </main>

invariant uiPhase2Covered: Ui.Theme.coversAll(UiPhase2Showcase.app.styles)
invariant uiPhase2Contrast: Ui.Theme.checkContrast(UiPhase2Showcase.app.styles)
end CssChecks

end
