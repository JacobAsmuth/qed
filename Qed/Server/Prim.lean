module
prelude
public import Qed.Prelude
public import Qed.Server.Core
public import Qed.Base64

public section

namespace Qed.Server.Prim

/-! ## Trusted Native Server FFI Boundary (`Qed.Server.Prim`)
    Sole server module permitted by `Js.VerifyEnv` to declare `@[extern]` native bindings
    (implemented in `rust/qed_server`) and guaranteed unreachable from client JS bundles. -/

opaque StateBoxPointed : NonemptyType.{0}
def StateBox (_ : Type) : Type := StateBoxPointed.type
instance {σ : Type} : Nonempty (StateBox σ) := StateBoxPointed.property

@[extern "qed_server_state_new"]    opaque mkStateBox   {σ : Type} (init : σ) : IO (StateBox σ)
@[extern "qed_server_state_read"]   opaque atomicRead   {σ α : Type} (box : @& StateBox σ) (f : σ → α) : IO α
@[extern "qed_server_state_modify"] opaque atomicModify {σ α : Type} (box : @& StateBox σ) (f : σ → σ × α) : IO α

opaque StaticDirPointed : NonemptyType.{0}
def StaticDir : Type := StaticDirPointed.type
instance : Nonempty StaticDir := StaticDirPointed.property

@[extern "qed_server_open_static_dir"]  opaque openStaticDir  (path : @& String) : IO StaticDir
@[extern "qed_server_read_static_file"] opaque readStaticFile (dir : @& StaticDir) (relPath : @& String) (headOnly : UInt8) : IO (Option (Nat × Nat × ByteArray))

-- Environment, clock, CSPRNG, pure-Lean DER/PEM/PBKDF2, crypto (`ring`) & DEFLATE gzip
@[inline] def getEnv (name : String) : IO (Option String) := IO.getEnv name
@[extern "qed_server_now_ms"] opaque nowMs : IO UInt64
def nowSec : IO Nat := return (← nowMs).toNat / 1000
def randomBytes (numBytes : UInt32) : IO ByteArray := IO.getRandomBytes (min numBytes.toNat 65536).toUSize
def randomHex (numBytes : UInt32) : IO String := Qed.Proto.encodeHex <$> randomBytes numBytes
@[inline] def hmacSha256 (key msg : ByteArray) : IO ByteArray := pure (Qed.Crypto.hmacSha256Bytes key msg)
@[inline] def hmacSha256Verify (key msg sig : ByteArray) : IO Bool := pure (Qed.Crypto.constEqBytes (Qed.Crypto.hmacSha256Bytes key msg) sig)
@[inline] def sha256 (data : ByteArray) : IO ByteArray := pure (Qed.Crypto.sha256Bytes data)

private def decodePemBlock (pem label : String) : Option ByteArray :=
  match pem.splitOn s!"-----BEGIN {label}-----" with
  | _ :: rest :: _ =>
      match rest.splitOn s!"-----END {label}-----" with
      | body :: _ :: _ =>
          let clean := filterAsciiBytesFast (fun b => !Net.isAsciiWsByte b) body
          let rem := clean.utf8ByteSize % 4
          if clean.isEmpty then none else Qed.Base64.decode? (if rem == 0 then clean else clean.pushn '=' (4 - rem))
      | _ => none
  | _ => none

private def derPushLen (out : ByteArray) (len : Nat) : ByteArray :=
  if len < 0x80 then out.push len.toUInt8
  else if len < 0x100 then (out.push 0x81).push len.toUInt8
  else ((out.push 0x82).push (len >>> 8).toUInt8).push len.toUInt8

private def derSkipZeros (raw : ByteArray) (i : Nat := 0) : Nat :=
  if h : i < raw.size then if raw[i] == 0 then derSkipZeros raw (i + 1) else i else raw.size
termination_by raw.size - i

private def derPushInt (out raw : ByteArray) (s : Nat) : ByteArray :=
  if h : s < raw.size then
    let pad := (raw[s] &&& 0x80) != 0
    let o := derPushLen (out.push 0x02) (raw.size - s + if pad then 1 else 0)
    let o := if pad then o.push 0 else o
    raw.copySlice s o o.size (raw.size - s) false
  else ((out.push 0x02).push 1).push 0

private def encodeRsaPubDer (n e : ByteArray) : Option ByteArray :=
  if n.size > 1025 || e.size > 65 then none
  else
    let (ns, es) := (derSkipZeros n, derSkipZeros e)
    let (nl, el) := (n.size - ns, e.size - es)
    if nl == 0 || el == 0 || nl > 1024 || el > 64 then none
    else
      let body := derPushInt (derPushInt (ByteArray.emptyWithCapacity (nl + el + 12)) n ns) e es
      some (Net.appendByteSlice (derPushLen (ByteArray.emptyWithCapacity (body.size + 4) |>.push 0x30) body.size) body)

private def derReadTlv (b : ByteArray) (pos : Nat) : Option (UInt8 × Nat × Nat) := do
  let tag ← b[pos]?; let l0 ← b[pos + 1]?
  let (vs, len) ←
    if l0 < 0x80 then some (pos + 2, l0.toNat)
    else if l0 == 0x81 then some (pos + 3, (← b[pos + 2]?).toNat)
    else if l0 == 0x82 then some (pos + 4, ((← b[pos + 2]?).toNat <<< 8) ||| (← b[pos + 3]?).toNat)
    else none
  if vs + len <= b.size then some (tag, vs, vs + len) else none

private def extractRsaPubFromPkcs1 (der : ByteArray) : Option ByteArray := do
  let (0x30, s, e) ← derReadTlv der 0 | none
  let (0x02, _, p1) ← derReadTlv der s | none
  let (0x02, ns, ne) ← derReadTlv der p1 | none
  let (0x02, es, ee) ← derReadTlv der ne | none
  if ee <= e then encodeRsaPubDer (der.extract ns ne) (der.extract es ee) else none

private def extractRsaPubFromPem (pem : String) : Option ByteArray :=
  (do
    let der ← decodePemBlock pem "PRIVATE KEY"
    let (0x30, s, e) ← derReadTlv der 0 | none
    let (0x02, _, p1) ← derReadTlv der s | none
    let (0x30, _, p2) ← derReadTlv der p1 | none
    let (0x04, os, oe) ← derReadTlv der p2 | none
    if oe <= e then extractRsaPubFromPkcs1 (der.extract os oe) else none)
  <|> (decodePemBlock pem "RSA PRIVATE KEY" >>= extractRsaPubFromPkcs1)

private def xorInto32 (acc u : ByteArray) (i : Nat := 0) : ByteArray :=
  if h : i < 32 then
    let ub := if h2 : i < u.size then u[i] else 0
    if h1 : i < acc.size then xorInto32 (acc.set i (acc[i] ^^^ ub) h1) u (i + 1)
    else xorInto32 (acc.push ub) u (i + 1)
  else acc
termination_by 32 - i

def pbkdf2HmacSha256 (password salt : ByteArray) (iterations : UInt32) : IO ByteArray := do
  let u1 := Qed.Crypto.hmacSha256Bytes password (salt ++ ByteArray.mk #[0, 0, 0, 1])
  let rec go : Nat → ByteArray → ByteArray → ByteArray
    | 0, _, acc => acc
    | k + 1, u, acc => let u' := Qed.Crypto.hmacSha256Bytes password u; go k u' (xorInto32 acc u')
  return go (iterations.toNat - 1) u1 (Net.appendByteSlice (ByteArray.emptyWithCapacity 32) u1)

@[extern "qed_server_priv_sign"]     private opaque privSign  (alg : UInt8) (keyDer msg : @& ByteArray) : IO (Except String ByteArray)
@[extern "qed_server_pub_verify"]    private opaque pubVerify (alg : UInt8) (pubKey msg sig : @& ByteArray) : IO Bool
@[extern "qed_server_aead_crypt"]    private opaque aeadCrypt (encrypt : UInt8) (key aad data : @& ByteArray) : IO (Except String ByteArray)
@[extern "qed_server_ec_p256_keygen"] opaque ecP256Keygen     : IO (Except String (ByteArray × ByteArray × ByteArray))
@[extern "qed_server_gzip_compress"]  opaque gzipCompress     (data : @& ByteArray) : IO ByteArray

def rsaSha256Sign (pemPrivateKey : String) (msg : ByteArray) : IO (Except String ByteArray) := do
  if let some der := decodePemBlock pemPrivateKey "PRIVATE KEY" then
    let r ← privSign 0 der msg
    if r.isOk then return r
  if let some der := decodePemBlock pemPrivateKey "RSA PRIVATE KEY" then return ← privSign 1 der msg
  return .error "failed to parse RSA private key PEM"
def rsaSha256Verify (pemPrivateKey : String) (msg sig : ByteArray) : IO Bool :=
  match extractRsaPubFromPem pemPrivateKey with | some der => pubVerify 0 der msg sig | none => pure false
def rsaJwkVerify (nBytes eBytes msg sig : ByteArray) : IO Bool :=
  match encodeRsaPubDer nBytes eBytes with | some der => pubVerify 0 der msg sig | none => pure false
def ecP256JwkVerify (xBytes yBytes msg sig : ByteArray) : IO Bool :=
  if xBytes.size == 32 && yBytes.size == 32 then
    pubVerify 1 (Net.appendByteSlice (Net.appendByteSlice (ByteArray.emptyWithCapacity 65 |>.push 4) xBytes) yBytes) msg sig
  else pure false
def ecP256Sign (pkcs8Der msg : ByteArray) : IO (Except String ByteArray) := privSign 2 pkcs8Der msg
def aeadEncrypt (key aad pt : ByteArray) : IO (Except String ByteArray) := aeadCrypt 1 key aad pt
def aeadDecrypt (key aad ct : ByteArray) : IO (Except String ByteArray) := aeadCrypt 0 key aad ct

-- Outbound TCP/TLS (`rustls`) pool & test TCP listener
@[extern "qed_server_outbound_acquire"]         opaque outboundAcquire        (isTls : UInt8) (host : @& String) (port : UInt16) (ssrfGuard : UInt8) (isBlockedIp : @& (ByteArray → Bool)) : IO (Except String (Nat × Nat))
@[extern "qed_server_outbound_acquire_timeout"] opaque outboundAcquireTimeout (isTls : UInt8) (host : @& String) (port : UInt16) (ssrfGuard : UInt8) (isBlockedIp : @& (ByteArray → Bool)) (connectMs ioMs : UInt32) : IO (Except String (Nat × Nat))
@[extern "qed_server_outbound_write_all"]       opaque outboundWriteAll       (handle : UInt64) (data : @& ByteArray) : IO (Except String Unit)
@[extern "qed_server_outbound_read_some"]       opaque outboundReadSome       (handle : UInt64) (maxBytes : UInt32) : IO (Except String ByteArray)
@[extern "qed_server_outbound_upgrade_tls"]     opaque outboundUpgradeTls     (handle : UInt64) (host : @& String) (verifyMode : UInt8) : IO (Except String Unit)
@[extern "qed_server_outbound_is_alive"]    opaque outboundIsAlive    (handle : UInt64) : IO Bool
@[extern "qed_server_outbound_release"]     opaque outboundRelease    (handle : UInt64) (keepAlive : UInt8) : IO Unit
@[extern "qed_server_tcp_listen"]           opaque tcpListen          (port : UInt16) : IO (Except String (UInt64 × UInt16))
@[extern "qed_server_tcp_accept"]           opaque tcpAccept          (listenerId : UInt64) (timeoutMs : UInt32) : IO (Except String UInt64)
@[extern "qed_server_tcp_close_listener"]   opaque tcpCloseListener   (listenerId : UInt64) : IO Unit
def freePort : IO UInt16 := do match ← tcpListen 0 with | .ok (id, port) => tcpCloseListener id; return port | .error _ => return 0
@[extern "qed_server_file_lock"]   opaque fileLock   (path : @& String) (nonblock : UInt8) : IO (Except String UInt64)
@[extern "qed_server_file_unlock"] opaque fileUnlock (fd : UInt64) : IO Unit
@[extern "qed_server_ws_broadcast"]         opaque wsBroadcast        (topicKey : @& String) (payload : @& ByteArray) : IO Unit

inductive HttpHeadAction (Req Ctx : Type) where
  | doneClose      (respHead : ByteArray) (respBody : ByteArray := ByteArray.empty) (bodyConsumed : Nat := 0)
  | doneKeepAlive  (respHead : ByteArray) (respBody : ByteArray := ByteArray.empty) (bodyConsumed : Nat := 0)
  | needBodyClose  (contentLen : Nat) (req : Req)
  | needBodyKeep   (contentLen : Nat) (req : Req)
  | wsUpgrade      (respWire : ByteArray) (wsCtx : Ctx)
  | deferBodyClose (contentLen : Nat) (req : Req)
  | deferBodyKeep  (contentLen : Nat) (req : Req)
  | deferHead

inductive WsSubOp where
  | addSub (subId : Nat) (topic channel : String) (params : ByteArray) (projected : Nat := 1) | removeSub (subId : Nat)

structure WsStepOut (Frag : Type) where
  (consumed : Nat) (outWire : ByteArray) (closeFlag : Nat) (fragState : Frag) (subOps : Array WsSubOp)

@[extern "qed_server_run"] opaque serveNativeCore {Req Ctx Frag : Type}
    (host : @& String) (port : UInt16) (numWorkers : UInt32) (rlRules : @& ByteArray) (proxyHops : UInt8) (initFrag : Frag)
    (onHead : ByteArray → ByteArray → String → Nat → IO (HttpHeadAction Req Ctx))
    (onBody : Req → ByteArray → String → IO (ByteArray × ByteArray))
    (onWsBytes : Ctx → ByteArray → Frag → Array (Nat × String × ByteArray) → Nat → IO (WsStepOut Frag))
    (onWsLeave : Ctx → String → ByteArray → IO Unit)
    (onWsProject : Option (Ctx → String → ByteArray → ByteArray → Option (Option ByteArray))) : IO UInt32

@[extern "qed_server_start"] opaque startNativeCore {Req Ctx Frag : Type}
    (host : @& String) (port : UInt16) (numWorkers : UInt32) (rlRules : @& ByteArray) (proxyHops : UInt8) (initFrag : Frag)
    (onHead : ByteArray → ByteArray → String → Nat → IO (HttpHeadAction Req Ctx))
    (onBody : Req → ByteArray → String → IO (ByteArray × ByteArray))
    (onWsBytes : Ctx → ByteArray → Frag → Array (Nat × String × ByteArray) → Nat → IO (WsStepOut Frag))
    (onWsLeave : Ctx → String → ByteArray → IO Unit)
    (onWsProject : Option (Ctx → String → ByteArray → ByteArray → Option (Option ByteArray))) : IO (Except String (UInt64 × UInt16))

@[extern "qed_server_stop"] opaque stopNative (handle : UInt64) : IO Unit

def startNative {Req Ctx Frag : Type} (host : String) (port : UInt16) (numWorkers : UInt32) (initFrag : Frag)
    (onHead : ByteArray → String → Nat → IO (HttpHeadAction Req Ctx)) (onBody : Req → ByteArray → String → IO ByteArray)
    (onWsBytes : Ctx → ByteArray → Frag → Array (Nat × String × ByteArray) → IO (WsStepOut Frag))
    (onWsLeave : Ctx → String → ByteArray → IO Unit)
    (onWsProject : Option (Ctx → String → ByteArray → ByteArray → Option (Option ByteArray))) : IO (Except String (UInt64 × UInt16)) :=
  startNativeCore host port numWorkers ByteArray.empty 255 initFrag (fun h _ ip inl => onHead h ip inl)
    (fun r b ip => return (← onBody r b ip, ByteArray.empty)) (fun ctx rx frag subs _ => onWsBytes ctx rx frag subs) onWsLeave onWsProject

end Qed.Server.Prim

end
