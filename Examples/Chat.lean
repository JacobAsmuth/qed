module
prelude
public import Qed
public import Qed.Ui
open Qed

namespace Chat

schema Turn:
  role    : String
  content : String

schema ChatReq:
  model    : String
  stream   : Bool
  messages : Turn[]

style shell:
  max-width: 40rem
  margin: 2.5rem auto
  padding: 0 Ui.Theme.spaceLg

style logStyle:
  display: flex
  flex-direction: column
  gap: Ui.Theme.spaceSm
  margin-bottom: Ui.Theme.spaceMd

style bubbleBase:
  padding: 0.55rem 0.8rem
  border-radius: Ui.Theme.radius
  font-size: 0.875rem
  line-height: 1.45
  max-width: 85%

style userBubble extends bubbleBase:
  align-self: flex-end
  background-color: Ui.Theme.primary
  color: Ui.Theme.primaryFg
  invariant contrast >= 7.0

style botBubble extends bubbleBase:
  align-self: flex-start
  background-color: Ui.Theme.subtle
  color: Ui.Theme.text
  border: 1px solid Ui.Theme.border
  invariant contrast >= 7.0

@[expose] public def bubbleStyle (role : String) : Style :=
  if role == "user" then userBubble else botBubble

style composer:
  display: flex
  align-items: flex-start
  gap: Ui.Theme.spaceSm

style composerInput:
  flex: 1

component Bubble:
  prop turn : Turn
  view: <div {bubbleStyle(turn.role)}>{turn.content}</div>

end Chat

component Chat:
  state turns   : Turn[]
  state draft   = ""
  state pending = false

  action send:
    if not draft.trimmed.isEmpty:
      let convo = turns.push(Turn(role="user", content=draft.trimmed))
      turns = convo.push(Turn(role="assistant", content=""))
      draft = ""
      pending = true
      Cmd.streamJson("/v1/chat/completions", ChatReq(model="qed-mock", stream=true, messages=convo), .chunk, .done)
  action chunk(raw: String):
    let d = Json.pathStr(raw, "choices.0.delta.content")
    turns = turns.modify(turns.size - 1, t => { t with content = t.content ++ d })
  action done: pending = false

  invariant streamSafe: pending -> turns.size > 0

  view:
    <main {Ui.Theme} {Chat.shell}>
      <Ui.Card title="Streaming Chat" subtitle="SSE token stream with verified non-empty turns"
        headerAction={<Ui.Badge tone={.info if pending else .neutral}>{"Streaming" if pending else "Ready"}</Ui.Badge>}>
        {if turns.isEmpty:
          <div {Chat.logStyle}>
            <Ui.EmptyState title="No messages yet" description="Send a prompt below to start a streamed conversation."/>
          </div>
        else:
          <div {Chat.logStyle}>{for t in turns: <Bubble turn={t}/>}</div>}
        <div {Chat.composer}>
          <div {Chat.composerInput}>
            <Ui.Input ariaLabel="Message" placeholder="Message the model..." bind:value={draft}/>
          </div>
          <Ui.Button variant={.primary} loading={pending} disabled={draft.trimmed.isEmpty} onClick={.send}>Send</Ui.Button>
        </div>
      </Ui.Card>
    </main>
