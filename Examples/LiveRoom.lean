module
prelude
public import Qed
public import Qed.Ui
open Qed

namespace LiveRoom

router R:
  home = "/"
  room(id: Nat) = "/rooms/:id"

schema ChatMsg:
  roomId : Nat    where roomId <= 100
  author : String where 1 <= author.length <= 64
  body   : String where 1 <= body.length <= 280

schema RoomSnapshot:
  roomId  : Nat       where roomId <= 100
  online  : Nat
  history : ChatMsg[]

schema PriceTick:
  symbol : String
  price  : Nat

schema PricePing:
  action : String

schema SecretBroadcast:
  roomId      : Nat
  secret      : String
  redactedFor : String[]

schema SecretView:
  roomId : Nat
  secret : String?

external TickerWs:
  base "ws://127.0.0.1:19455"

  ws "/ticks/:symbol"
    ticks(symbol: String) -> PriceTick:
      requires 1 <= symbol.length <= 16
      reconnect fixed(120ms, 3)
      send(cmd: PricePing)

  ws "/proto/:topic"
    proto(topic: String) -> Proto(PriceTick):
      reconnect fixed(70ms, 2)
      send(cmd: Proto(PricePing))

server Hub:
  state online    : Nat       = 0
  state totalMsgs : Nat       = 0
  state recent    : ChatMsg[] = []

  invariant msgsMonotonic: totalMsgs >= old(totalMsgs)
  invariant roomsValid: all m in recent: m.roomId <= 100

  rpc onlineCount() -> Nat:
    return online

  rpc announce(roomId: Nat, text: String) -> ChatMsg!:
    requires ctx.userId != none
    requires roomId <= 100, 1 <= text.length <= 280
    ensures result.roomId == roomId
    let who = ctx.userId.getD("system")
    if not (1 <= who.length <= 64): return fail(.invalidAuthor)
    let m = ChatMsg(roomId=roomId, author=who, body=text)
    room.emit(roomId, m)
    if text == "ROLLBACK": return fail(.rejected)
    recent.push(m)
    totalMsgs += 1
    return m

  channel room(id: Nat) -> ChatMsg:
    requires ctx.userId != none
    requires id <= 100
    ensures event.roomId == id
    reconnect backoff(100ms, 2s)

    onJoin -> RoomSnapshot:
      online += 1
      return RoomSnapshot(roomId=id, online=online, history=recent)

    onSend(body: String):
      requires 1 <= body.length <= 280
      let who = ctx.userId.getD("anon")
      if 1 <= who.length <= 64:
        let m = ChatMsg(roomId=id, author=who, body=body)
        recent.push(m)
        totalMsgs += 1
        room.emit(id, m)

    onLeave:
      if online > 0: online -= 1

  rpc broadcastSecret(roomId: Nat, secretVal: String, hideFrom: String) -> Unit:
    requires ctx.userId != none
    requires roomId <= 100
    secretFeed.emit(roomId, { roomId = roomId, secret = secretVal, redactedFor = [hideFrom] })

  channel secretFeed(id: Nat) -> SecretView:
    requires ctx.userId != none
    requires id <= 100
    ensures event.roomId == id
    project(raw: SecretBroadcast):
      if ctx.userId.getD("") in raw.redactedFor:
        ensures result.secret == none
        blindTo raw.secret
      let hidden = ctx.userId.getD("") in raw.redactedFor
      return { roomId = id, secret = none if hidden else some(raw.secret) }
    onJoin:
      pass

fn statusLabel(s: Qed.SocketStatus) -> String:
  match s:
    case .disconnected: return "disconnected"
    case .connecting: return "connecting"
    case .connected: return "connected"
    case .reconnecting(n): return f"reconnecting:{n}"
    case .failed(e): return f"failed:{e}"

fn statusTone(s: Qed.SocketStatus) -> Ui.Tone:
  match s:
    case .disconnected: return .neutral
    case .connecting: return .warning
    case .connected: return .success
    case .reconnecting(_): return .warning
    case .failed(_): return .danger

style shell:
  max-width: 44rem
  margin: 2rem auto
  padding: 0 Ui.Theme.spaceLg

style topnav:
  display: flex
  align-items: center
  justify-content: space-between
  flex-wrap: wrap
  gap: Ui.Theme.spaceSm
  margin-bottom: Ui.Theme.spaceLg

style navGroup:
  display: flex
  align-items: center
  gap: Ui.Theme.spaceXs

style msgList:
  list-style: none
  margin: 0
  padding: 0
  display: flex
  flex-direction: column
  gap: Ui.Theme.spaceXs

style msgItem:
  padding: 0.45rem 0.7rem
  border: 1px solid Ui.Theme.border
  border-radius: Ui.Theme.radius
  background-color: Ui.Theme.subtle
  color: Ui.Theme.text
  font-size: 0.875rem
  invariant contrast >= 7.0

style composer:
  display: flex
  align-items: flex-start
  gap: Ui.Theme.spaceSm
  margin-top: Ui.Theme.spaceMd

style composerInput:
  flex: 1

component LiveApp:
  session user
  route : R = .home:
    case .home:    pass
    case .room(_): pass

  state onlineCount : Nat       = 0
  state messages    : ChatMsg[] = []
  state lastPrice   : Nat       = 0
  state draft       : String    = ""
  state symbol      : String    = "BTC"

  invariant allMsgsValidRoom: all m in messages: m.roomId <= 100

  subscribe chat = Hub.room(id) if let .room(id) = route, id <= 100, user.isSome:
    reconnect backoff(80ms, 1s)
    onJoin(snap):
      onlineCount = snap.online
      messages = snap.history
    onMessage(msg):
      messages.push(msg)

  subscribe ticker = TickerWs.ticks(symbol) if 1 <= symbol.length <= 16:
    onMessage(t): lastPrice = t.price

  subscribe protoFeed = TickerWs.proto("btc"):
    onMessage(t): lastPrice = t.price

  action sendChat:
    if 1 <= draft.length <= 280:
      chat.send(draft)
      draft = ""

  action pingTicker:
    ticker.send(PricePing(action="ping"))

  view:
    <main style={[Ui.Theme, shell]} class="live-room">
      <nav style={topnav}>
        <div style={navGroup}>
          <Ui.LinkButton href={R.home} variant={.ghost} size={.sm}>Home</Ui.LinkButton>
          <Ui.LinkButton href={R.room(1)} variant={.secondary} size={.sm}>Room 1</Ui.LinkButton>
          <Ui.LinkButton href={R.room(2)} variant={.secondary} size={.sm}>Room 2</Ui.LinkButton>
        </div>
        <div style={navGroup}>
          <Ui.Badge tone={statusTone(chat)}>{statusLabel(chat)}</Ui.Badge>
          <Ui.Badge tone={.neutral}>Online: {onlineCount}</Ui.Badge>
          <Ui.Badge tone={.info}>{symbol}: {lastPrice}</Ui.Badge>
        </div>
      </nav>
      <Ui.Card title="Live Room" subtitle="Multiplexed WebSocket chat & live price ticker">
        {if messages.isEmpty:
          <Ui.EmptyState title="No messages yet" description="Join a room and send a message below."/>
        else:
          <ul style={msgList} class="msg-list">
            {for m in messages:
              <li style={msgItem} key={f"{m.roomId}:{m.author}:{m.body}"}>{f"[{m.roomId}] {m.author}: {m.body}"}</li>}
          </ul>}
        <div style={composer}>
          <Ui.Input ariaLabel="Chat message" placeholder="Send a message..." bind:value={draft} style={composerInput}/>
          <Ui.Button variant={.primary} disabled={draft.length == 0} onClick={.sendChat}>Send</Ui.Button>
          <Ui.Button variant={.secondary} onClick={.pingTicker}>Ping Ticker</Ui.Button>
        </div>
      </Ui.Card>
    </main>

fullstack App:
  server Hub
  client LiveApp
  title "LiveRoom"

end LiveRoom
