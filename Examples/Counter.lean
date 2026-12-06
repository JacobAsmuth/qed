module
prelude
public import Qed.Client
public import Qed.Ui
open Qed

namespace Counter

style shell:
  max-width: 28rem
  margin: 3rem auto
  padding: 0 Ui.Theme.spaceLg

style row:
  display: flex
  align-items: center
  gap: Ui.Theme.spaceSm
  margin-bottom: Ui.Theme.spaceMd

style countValue:
  font-family: Ui.Theme.fontMono
  font-variant-numeric: tabular-nums
  font-size: 1.5rem
  font-weight: 600
  min-width: 3rem
  text-align: center
  color: Ui.Theme.text
  invariant contrast >= 7.0 on Ui.Theme.surface

end Counter

component Counter:
  state count : Int = 0
  action increment: count += 1
  action decrement:
    if count > 0:
      count -= 1
  action reset: count = 0
  invariant counterSafe: count >= 0
  view:
    <main style={[Ui.Theme, Counter.shell]}>
      <Ui.Card title="Counter" subtitle="Verified non-negative state"
        headerAction={<Ui.Badge tone={.success if count > 0 else .neutral}>count >= 0</Ui.Badge>}>
        <div style={Counter.row}>
          <Ui.Button variant={.secondary} size={.sm} disabled={count <= 0} ariaLabel="Decrement" onClick={.decrement}>−</Ui.Button>
          <span style={Counter.countValue}>{count}</span>
          <Ui.Button variant={.primary} size={.sm} ariaLabel="Increment" onClick={.increment}>+</Ui.Button>
          <Ui.Button variant={.ghost} size={.sm} disabled={count == 0} onClick={.reset}>Reset</Ui.Button>
        </div>
        <input aria-label="Focus test" placeholder="Type here, focus survives every click" style={Ui.controlBaseStyle}/>
      </Ui.Card>
    </main>
