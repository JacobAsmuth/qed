module
prelude
public import Qed.Client
public import Qed.Ui
open Qed

namespace Todo

style shell:
  max-width: 36rem
  margin: 2.5rem auto
  padding: 0 Ui.Theme.spaceLg

style addRow:
  display: flex
  align-items: flex-start
  gap: Ui.Theme.spaceSm
  margin-bottom: Ui.Theme.spaceMd

style addInput:
  flex: 1

style listStyle:
  list-style: none
  margin: 0
  padding: 0
  display: flex
  flex-direction: column
  gap: Ui.Theme.spaceXs

style rowWrap:
  display: flex
  align-items: center
  justify-content: space-between
  gap: Ui.Theme.spaceSm
  padding: 0.45rem 0.65rem
  border: 1px solid Ui.Theme.border
  border-radius: Ui.Theme.radius
  background-color: Ui.Theme.surface

style doneStyle:
  text-decoration: line-through
  color: Ui.Theme.muted
  cursor: pointer
  invariant contrast >= 4.5 on Ui.Theme.surface

style openStyle:
  color: Ui.Theme.text
  cursor: pointer
  invariant contrast >= 7.0 on Ui.Theme.surface

component Row:
  state id      : Nat
  state text    : String
  state done    : Bool
  state toggles : Nat
  key id
  action toggle:
    done = not done
    toggles += 1
  invariant rowSafe: done -> toggles >= 1
  invariant rowStyled: roleHasOneOf("item", [doneStyle, openStyle])
  view:
    <span role="item" {doneStyle if done else openStyle}
          class={"item done" if done else "item"} onClick={.toggle}>{text}</span>

end Todo

component Todo:
  collection rows : Row
  state draft = ""
  state nextId = 0
  action add:
    rows.push(Row.State(id=nextId, text=draft.trimmed, done=false, toggles=0))
    draft = ""
    nextId += 1
  action remove(id: Nat):
    rows = rows.filter(r => r.id != id)
  action sort:
    rows = rows.sortBy((a, b) => compare(a.text, b.text) == .lt)
  invariant rowsSafe: Row.rowSafe for_each rows
  invariant rowsStyled: Row.rowStyled for_each rows
  view:
    <main {Ui.Theme} {Todo.shell}>
      <Ui.Card title="Tasks" subtitle="Keyed collection with verified row invariants"
        headerAction={<Ui.Badge tone={.neutral}>{rows.size} items</Ui.Badge>}>
        <div {Todo.addRow}>
          <div {Todo.addInput}>
            <Ui.Input ariaLabel="New task" placeholder="What needs doing?" bind:value={draft}/>
          </div>
          <Ui.Button variant={.primary} disabled={draft.trimmed.isEmpty} onClick={.add}>Add</Ui.Button>
          <Ui.Button variant={.secondary} onClick={.sort}>Sort</Ui.Button>
        </div>
        {if rows.isEmpty:
          <Ui.EmptyState title="No tasks yet" description="Add a task above to get started."/>
        else:
          <ul {Todo.listStyle}>{for r in rows:
            <li {Todo.rowWrap}>
              <Row state={r}/>
              <Ui.Button variant={.ghost} size={.sm} ariaLabel="Remove task" onClick={.remove(r.id)}>×</Ui.Button>
            </li>}</ul>}
      </Ui.Card>
    </main>
