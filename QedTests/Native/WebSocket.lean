module
prelude
public import Qed.Prelude
import QedTests.Native.Harness
import Examples.LiveRoom
open Qed Qed.Server Qed.Server.Http

namespace QedTests.Native.WebSocket

private def encodeClientWsFrame (opcode : UInt8) (payload : ByteArray) (fin : Bool := true) (masked : Bool := true) (rsv : UInt8 := 0) : ByteArray := Id.run do
  let (len, mask) := (payload.size, (#[0x37, 0xFA, 0x21, 0x3D] : Array UInt8))
  let b0 : UInt8 := (if fin then (0x80 : UInt8) else 0) ||| ((rsv &&& 0x07) <<< 4) ||| (opcode &&& 0x0F)
  let maskBit : UInt8 := if masked then 0x80 else 0
  let hdr := ByteArray.empty.push b0
  let mut out := if len < 126 then hdr.push (maskBit ||| UInt8.ofNat len)
    else if len < 65536 then Net.pushU16BE (hdr.push (maskBit ||| 126)) len
    else Net.pushU32BE (Net.pushU32BE (hdr.push (maskBit ||| 127)) (len >>> 32)) len
  if masked then
    for m in mask do out := out.push m
    for i in [0 : len] do out := out.push (payload[i]! ^^^ mask[i % 4]!)
  else
    out := out ++ payload
  return out
private def decodeServerWsFrame (buf : ByteArray) : Option (UInt8 × ByteArray × ByteArray) := do
  if buf.size < 2 then failure
  let (op, b1) := (buf[0]! &&& 0x0F, (buf[1]! &&& 0x7F).toNat)
  let (len, off) ← if b1 < 126 then some (b1, 2) else if b1 == 126 then (Net.readU16BE buf 2).map (·, 4)
    else (Net.readU32BE buf 2).bind fun hi => (Net.readU32BE buf 6).map fun lo => ((hi <<< 32) ||| lo, 10)
  if buf.size < off + len then failure
  return (op, buf.extract off (off + len), buf.extract (off + len) buf.size)

structure WsClient where (handle : UInt64) (bufRef : IO.Ref ByteArray)
private def WsClient.sendRaw (ws : WsClient) (raw : ByteArray) : IO Unit := discard <| Prim.outboundWriteAll ws.handle raw
private def WsClient.sendBin (ws : WsClient) (payload : ByteArray) : IO Unit := ws.sendRaw (encodeClientWsFrame 0x02 payload)
private def WsClient.close (ws : WsClient) : IO Unit := do
  (try ws.sendRaw (encodeClientWsFrame 0x08 ByteArray.empty) catch _ => pure ()); Prim.outboundRelease ws.handle 0
private def WsClient.recvFrame (ws : WsClient) (maxReads : Nat := 16) : IO (Option (UInt8 × ByteArray)) := do
  for _ in [0 : maxReads] do
    let buf ← ws.bufRef.get
    if let some (op, payload, rest) := decodeServerWsFrame buf then
      ws.bufRef.set rest
      return some (op, payload)
    else match ← Prim.outboundReadSome ws.handle 65536 with
      | .ok c => if c.size == 0 then return none else ws.bufRef.set (buf ++ c)
      | .error _ => return none
  return none
private def WsClient.recvMux (ws : WsClient) (maxReads : Nat := 16) : IO (Option WsMuxFrame) := do
  for _ in [0 : maxReads] do
    match ← ws.recvFrame maxReads with
    | none => return none
    | some (0x09, payload) => ws.sendRaw (encodeClientWsFrame 0x0A payload)
    | some (0x02, payload) => return (WsMuxFrame.decode payload).toOption
    | some _ => pure ()
  return none

private def connectWs (port : UInt16) (wsPath : String) (origin? : Option String) (extraHdrs : Array (String × String) := #[]) : IO (Except String (Nat × String × Option WsClient)) := do
  match ← Prim.outboundAcquire 0 "127.0.0.1" port 0 (fun _ => false) with
  | .error e => return .error e
  | .ok (hNat, _) =>
      let handle := hNat.toUInt64
      let origLine := origin?.elim "" (s!"Origin: {·}\r\n")
      let hdrLines := extraHdrs.foldl (init := "") fun acc (k, v) => acc ++ s!"{k}: {v}\r\n"
      let req := s!"GET {wsPath} HTTP/1.1\r\nHost: 127.0.0.1:{port}\r\nUpgrade: websocket\r\nConnection: Upgrade\r\nSec-WebSocket-Key: dGhlIHNhbXBsZSBub25jZQ==\r\nSec-WebSocket-Version: 13\r\n{origLine}{hdrLines}\r\n"
      match ← Prim.outboundWriteAll handle req.toUTF8 with
      | .error e => Prim.outboundRelease handle 0; return .error e
      | .ok () =>
          match (← readHeadUntilCrlfCrlf handle 16).bind fun (buf, _) => (parseHttpResp buf).toOption with
          | none => Prim.outboundRelease handle 0; return .error "truncated WS handshake response"
          | some resp =>
              let acc := (resp.header? "sec-websocket-accept").getD ""
              if resp.status != 101 then Prim.outboundRelease handle 0; return .ok (resp.status, acc, none)
              return .ok (resp.status, acc, some { handle, bufRef := ← IO.mkRef resp.body })

private def withWsConn (c : TestChecker) (who : String) (port : UInt16) (origin : String) (extraHdrs : Array (String × String) := #[]) (k : String → WsClient → IO Unit) : IO Unit := do
  c.expectOk s!"{who} WS connect" (← connectWs port "/_qed/ws/Hub" (some origin) extraHdrs) fun
    | (st, _, none) => c.checkEq s!"{who} WS upgrade returns 101" st 101 | (st, acc, some ws) => try c.checkEq s!"{who} WS upgrade returns 101" st 101; k acc ws finally ws.close

public def run : IO Bool := do
  let c ← mkChecker "websockets"
  withDevApp c "Examples.LiveRoom" fun dir => do
    let authSecret := "ws-test-secret-key"; let (aliceTok, bobTok) := (← signSessionToken authSecret "alice", ← signSessionToken authSecret "bob")
    runTasks [
      checkLeakGate c "Examples.LiveRoom" #["LiveRoom.Hub.initState", "LiveRoom.Hub.dispatchM", "LiveRoom.Hub.wsDispatchM", "LiveRoom.Hub.wsProject"],
      withNativeServer c "LiveRoom native server healthy" dir #[("QED_AUTH_SECRET", some authSecret)] (dev := true) (workers := 2) fun srv => do
        let sameOrigin := s!"http://127.0.0.1:{srv.port}"
        let hubRpc (fn : String) (body := ByteArray.empty) (tok? : Option String := none) := httpRpc srv.port "Hub" fn body tok?
        let subJoin (who : String) (ws : WsClient) (sid : UInt32) (ch := "room") : IO Unit := do
          ws.sendBin (WsMuxFrame.encode (.sub sid ch (Qed.Proto.encode (1 : Nat))))
          match ← ws.recvMux with | some (.joinOk got _) => c.checkEq s!"{who} {ch} joinOk subId={sid}" got sid | other => c.check s!"{who} {ch} received joinOk" false (toString other.isSome)
        let expectEvent {α β : Type} [FromProto α] [BEq β] [Repr β] (label : String) (ws : WsClient) (wantSid? : Option UInt32) (proj : α → β) (want : β) : IO Unit := do
          match ← ws.recvMux with
          | some (.event sid payload) =>
              if let some wantSid := wantSid? then c.checkEq s!"{label} subId={wantSid}" sid wantSid
              c.checkProtoBy (α := α) s!"{label} payload" (.ok (ε := String) payload) proj want
          | _ => c.check s!"{label} received event" false
        let expectChat (label : String) (ws : WsClient) (wantSid? : Option UInt32) (wantBody : String) :=
          expectEvent (α := LiveRoom.ChatMsg) label ws wantSid? (·.body.val) wantBody
        forList [("CSWSH cross-origin WS upgrade rejected 403", some "https://evil.example.com", #[("Authorization", s!"Bearer {aliceTok}")], 403),
            ("cross-site Sec-Fetch-Site WS upgrade rejected 403", none, #[("Sec-Fetch-Site", "cross-site"), ("Authorization", s!"Bearer {aliceTok}")], 403),
            ("duplicate Origin WS upgrade rejected 400", some sameOrigin, #[("Origin", sameOrigin), ("Authorization", s!"Bearer {aliceTok}")], 400),
            ("duplicate Sec-Fetch-Site WS upgrade rejected 400", some sameOrigin, #[("Sec-Fetch-Site", "same-origin"), ("Sec-Fetch-Site", "same-origin"), ("Authorization", s!"Bearer {aliceTok}")], 400)] fun (lbl, orig?, hdrs, wantSt) => do
          c.expectOk lbl (← connectWs srv.port "/_qed/ws/Hub" orig? hdrs) fun (st, _, _) => c.checkEq lbl st wantSt
        let waitOnline (want : Nat) : IO Bool :=
          waitUntil 40 10 do
            match ← hubRpc "onlineCount" with
            | .ok r => return Qed.Proto.decode (α := Nat) r.body == .ok want
            | .error _ => return false
        withWsConn c "alice" srv.port sameOrigin #[("Authorization", s!"Bearer {aliceTok}")] fun accA wsA => do
          c.checkEq "RFC 6455 Sec-WebSocket-Accept matches" accA ((wsComputeAccept "dGhlIHNhbXBsZSBub25jZQ==").getD ""); subJoin "alice" wsA 1
          withWsConn c "bob" srv.port sameOrigin #[("Authorization", s!"Bearer {bobTok}")] fun _ wsB => do
            subJoin "bob" wsB 2; c.checkRpcProto "onlineCount == 2" (← hubRpc "onlineCount") (2 : Nat)
            c.checkStatus "announce RPC status 200" (← hubRpc "announce" (Qed.Proto.encode ((1 : Nat), "hello live room")) (some aliceTok)) 200
            expectChat "alice broadcast" wsA (some 1) "hello live room"; expectChat "bob broadcast" wsB (some 2) "hello live room"
            c.checkRpcDomainErr (E := LiveRoom.Hub.announce.Error) (α := LiveRoom.ChatMsg) "ROLLBACK returned domain error" ((← hubRpc "announce" (Qed.Proto.encode ((1 : Nat), "ROLLBACK")) (some aliceTok)).map (·.body))
            discard <| hubRpc "announce" (Qed.Proto.encode ((1 : Nat), "after rollback")) (some aliceTok)
            expectChat "after-rollback" wsA none "after rollback"; expectChat "after-rollback bob" wsB none "after rollback"
            subJoin "alice" wsA 3 "secretFeed"; subJoin "bob" wsB 4 "secretFeed"
            c.checkStatus "broadcastSecret RPC status 200" (← hubRpc "broadcastSecret" (Qed.Proto.encode ((1 : Nat), ("Casino", "bob"))) (some aliceTok)) 200
            expectEvent (α := LiveRoom.SecretView) "alice projected" wsA (some 3) (·.secret) (some "Casino")
            expectEvent (α := LiveRoom.SecretView) "bob projected" wsB (some 4) (·.secret) none
            -- Extended 16-bit frame lengths (126..65535): ~1KB client->server & server->client via WsMuxFrame.send (onSend)
            let bigChat := String.ofList (List.replicate 260 '🚀')
            wsA.sendBin (WsMuxFrame.encode (.send 1 (Qed.Proto.encode bigChat)))
            expectChat "alice 1KB extended onSend" wsA (some 1) bigChat
            expectChat "bob 1KB extended onSend" wsB (some 2) bigChat
            -- Extended 16-bit frame length: 4KB server->client broadcast + 4KB client->server masked frame
            let bigSecret := String.ofList (List.replicate 4096 'S')
            c.checkStatus "broadcastSecret 4KB status 200" (← hubRpc "broadcastSecret" (Qed.Proto.encode ((1 : Nat), (bigSecret, "bob"))) (some aliceTok)) 200
            expectEvent (α := LiveRoom.SecretView) "alice 4KB extended secret" wsA (some 3) (·.secret) (some bigSecret)
            expectEvent (α := LiveRoom.SecretView) "bob 4KB redacted" wsB (some 4) (·.secret) none
            wsA.sendBin (WsMuxFrame.encode (.sub 88 "room" (ByteArray.mk (Array.replicate 4096 0x41))))
            match ← wsA.recvMux with
            | some (.err sid _) => c.checkEq "4KB client->server extended frame decoded cleanly" sid 88
            | _ => c.check "4KB client->server extended frame decoded cleanly" false
            -- Client Ping (0x09) -> server Pong (0x0A)
            let pingData := "qed-ping-42".toUTF8
            wsA.sendRaw (encodeClientWsFrame 0x09 pingData)
            c.checkEq "client Ping (0x09) gets Pong (0x0A) with exact payload" (← wsA.recvFrame) (some (0x0A, pingData))
            -- Fragmented binary message (fin=false + interleaved Ping + continuation 0x00 + final 0x00)
            let fragWire := WsMuxFrame.encode (.send 1 (Qed.Proto.encode "fragmented-live-msg"))
            let (p1, p2, p3) := (fragWire.extract 0 5, fragWire.extract 5 12, fragWire.extract 12 fragWire.size)
            wsA.sendRaw (encodeClientWsFrame 0x02 p1 (fin := false)); IO.sleep 2
            let midPing := "mid-frag".toUTF8
            wsA.sendRaw (encodeClientWsFrame 0x09 midPing)
            c.checkEq "interleaved Ping during fragmented message gets Pong" (← wsA.recvFrame) (some (0x0A, midPing))
            wsA.sendRaw (encodeClientWsFrame 0x00 p2 (fin := false)); IO.sleep 2
            wsA.sendRaw (encodeClientWsFrame 0x00 p3 (fin := true))
            expectChat "alice reassembled fragmented send" wsA (some 1) "fragmented-live-msg"
            expectChat "bob reassembled fragmented send" wsB (some 2) "fragmented-live-msg"
            wsB.sendBin (WsMuxFrame.encode (.unsub 2)); discard <| waitOnline 1
            c.checkRpcProto "onlineCount == 1 after bob unsub" (← hubRpc "onlineCount") (1 : Nat)
          -- Abrupt TCP disconnect (no unsub, no Close frame) triggers onWsLeave
          c.expectOk "abrupt-drop WS connect" (← connectWs srv.port "/_qed/ws/Hub" (some sameOrigin) #[("Authorization", s!"Bearer {bobTok}")]) fun
            | (_, _, some wsDrop) => do
                subJoin "drop" wsDrop 5
                c.checkRpcProto "onlineCount == 2 before abrupt disconnect" (← hubRpc "onlineCount") (2 : Nat)
                Prim.outboundRelease wsDrop.handle 0
                c.check "abrupt TCP disconnect triggered onWsLeave (onlineCount -> 1)" (← waitOnline 1)
            | (st, _, none) => c.checkEq "abrupt-drop WS upgrade returns 101" st 101
        -- Protocol error close (1002): unmasked frame, non-zero RSV, stray continuation, fragmented control frame
        forList [
            ("unmasked client frame", encodeClientWsFrame 0x02 "hi".toUTF8 (masked := false)),
            ("non-zero RSV1 bit", encodeClientWsFrame 0x02 "hi".toUTF8 (rsv := 1)),
            ("unexpected continuation 0x00", encodeClientWsFrame 0x00 "orphan".toUTF8 (fin := true)),
            ("fragmented Ping control frame", encodeClientWsFrame 0x09 "bad".toUTF8 (fin := false))] fun (lbl, badFrame) =>
          withWsConn c s!"protoErr-{lbl}" srv.port sameOrigin #[("Authorization", s!"Bearer {aliceTok}")] fun _ wsBad => do
            wsBad.sendRaw badFrame
            match ← wsBad.recvFrame with
            | some (0x08, payload) => c.checkEq s!"protocol error ({lbl}) closes with 1002" (Net.readU16BE payload 0) (some 1002)
            | other => c.check s!"protocol error ({lbl}) closes with 1002" false (toString other.isSome)
        withWsConn c "anon" srv.port sameOrigin #[] fun _ wsAnon => do
          wsAnon.sendBin (WsMuxFrame.encode (.sub 9 "room" (Qed.Proto.encode (1 : Nat))))
          match ← wsAnon.recvMux with | some (.err sid _) => c.checkEq "unauth room subscribe rejected with mux err" sid 9 | _ => c.check "unauth room subscribe rejected" false,
      withNativeServer c "LiveRoom TS client server healthy" dir
          #[("QED_AUTH_SECRET", some authSecret)] (dev := true) (workers := 2) fun srv => do
        let tsPath := s!"{dir}/hub_client.ts"
        let (cgCode, cgOut, cgErr) ← runCmd (← qedBinPath) #["client", tsPath, "--mod", "Examples.LiveRoom"]
        let tsExists ← (System.FilePath.mk tsPath).pathExists
        c.check "qed client emits LiveRoom TS client" (cgCode == 0 && tsExists) (cgOut ++ cgErr)
        if cgCode == 0 then
          let driverPath := s!"{dir}/ts_ws_driver.mjs"
          IO.FS.writeFile driverPath <|
            "import assert from 'node:assert/strict';\n" ++
            s!"import \{ createHubClient, QedRpcError } from '{tsPath}';\n" ++
            "const [baseUrl, aliceTok, bobTok] = process.argv.slice(2);\n" ++
            "const origin = baseUrl;\n" ++
            "const mkWs = (url, headers) => new WebSocket(url, { headers: { ...headers, Origin: origin } });\n" ++
            "const alice = createHubClient({ baseUrl, token: aliceTok, headers: { Origin: origin }, createWebSocket: mkWs });\n" ++
            "const bob = createHubClient({ baseUrl, token: () => bobTok, headers: { Origin: origin }, createWebSocket: mkWs });\n" ++
            "const anon = createHubClient({ baseUrl, headers: { Origin: origin } });\n" ++
            "assert.equal(await alice.onlineCount(), 0);\n" ++
            "await assert.rejects(() => anon.announce(1, 'hi'), (e) => e instanceof QedRpcError && e.status === 401);\n" ++
            "const okRes = await alice.announce(1, 'hello from ts');\n" ++
            "assert.equal(okRes.ok, true); assert.equal(okRes.value.body, 'hello from ts'); assert.equal(okRes.value.author, 'alice');\n" ++
            "const errRes = await alice.announce(1, 'ROLLBACK');\n" ++
            "assert.equal(errRes.ok, false); assert.equal(errRes.tag, 'rejected');\n" ++
            "const wait = (fn) => new Promise((res, rej) => { const t = setTimeout(() => rej(new Error('timeout')), 5000); fn((v) => { clearTimeout(t); res(v); }, rej); });\n" ++
            "const aliceRoomEvs = []; const bobRoomEvs = []; let aliceSnap = null;\n" ++
            "const aRoom = await wait((res, rej) => { const h = alice.channels.room(1, { onJoin: (s) => { aliceSnap = s; res(h); }, onEvent: (e) => aliceRoomEvs.push(e), onError: (m) => rej(new Error(m)) }); });\n" ++
            "assert.equal(aliceSnap.roomId, 1); assert.equal(aliceSnap.online, 1); assert.ok(aliceSnap.history.length >= 1);\n" ++
            "const bRoom = await wait((res, rej) => { const h = bob.channels.room(1, { onJoin: () => res(h), onEvent: (e) => bobRoomEvs.push(e), onError: (m) => rej(new Error(m)) }); });\n" ++
            "aRoom.send('ts-ws-msg');\n" ++
            "await wait((res) => { const iv = setInterval(() => { if (aliceRoomEvs.some((e) => e.body === 'ts-ws-msg') && bobRoomEvs.some((e) => e.body === 'ts-ws-msg')) { clearInterval(iv); res(null); } }, 15); });\n" ++
            "const aSec = []; const bSec = [];\n" ++
            "await wait((res, rej) => { alice.channels.secretFeed(1, { onJoin: () => res(null), onEvent: (e) => aSec.push(e), onError: (m) => rej(new Error(m)) }); });\n" ++
            "await wait((res, rej) => { bob.channels.secretFeed(1, { onJoin: () => res(null), onEvent: (e) => bSec.push(e), onError: (m) => rej(new Error(m)) }); });\n" ++
            "await alice.broadcastSecret(1, 'TopSecret', 'bob');\n" ++
            "await wait((res) => { const iv = setInterval(() => { if (aSec.length >= 1 && bSec.length >= 1) { clearInterval(iv); res(null); } }, 15); });\n" ++
            "assert.equal(aSec[0].secret, 'TopSecret'); assert.equal(bSec[0].secret, null);\n" ++
            "aRoom.unsubscribe(); bRoom.unsubscribe(); alice.close(); bob.close(); anon.close();\n" ++
            "console.log('TS_WS_OK');\n"
          let (nc, no, ne) ← runCmd "node" #["--experimental-strip-types", driverPath, s!"http://127.0.0.1:{srv.port}", aliceTok, bobTok]
          c.check "Node 22 executes generated LiveRoom TS client (RPC + domain errors + WsMux + project)" (nc == 0 && no.contains "TS_WS_OK") (no ++ ne)]
  c.finish

end QedTests.Native.WebSocket
