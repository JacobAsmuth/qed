module
prelude
public import Qed.Prelude
import QedTests.Native.Harness
import Examples.CloudBooks
import QedTests.ServerChecks
import Qed.Server.Native
open System (FilePath)
open Qed.Server Qed.Server.Http

namespace QedTests.Native.FullstackRpc

structure MockExtState where
  (tokenExchanges d1Count : Nat := 0) (rsaVerified sawUnescaped failD1 : Bool := false) (gcsObjects : Std.HashMap String ByteArray := {})

private def startMockExternal (pemKey : String) : IO (Except String (String × IO.Ref MockExtState × IO Unit)) := do
  let stRef ← IO.mkRef ({} : MockExtState); let b64Url (s : String) := (Qed.Base64.decodeUrl s).toOption.getD ByteArray.empty
  let res ← startMockHttpServer fun method target hdrs body => do
    let authHdr := (getHeader? hdrs "authorization").getD ""; let (pathOnly, queryStr) := splitPathQuery target
    if method == "POST" && pathOnly == "/oauth2/token" then
      let assertion := ((Qed.Auth.parseQueryParams (utf8Str body)).lookup "assertion").getD ""
      match assertion.splitOn "." with
      | [p0, p1, p2] =>
          let okSig ← Prim.rsaSha256Verify pemKey (s!"{p0}.{p1}").toUTF8 (b64Url p2); let claims := utf8Str (b64Url p1)
          if okSig && claims.contains "qed-test@proj.iam.gserviceaccount.com" && claims.contains "devstorage.read_write" then
            stRef.modify fun s => { s with rsaVerified := true, tokenExchanges := s.tokenExchanges + 1 }
            return jsonStrResp 200 "{\"access_token\":\"mock-gcs-token-777\",\"expires_in\":3600}"
          else return jsonStrResp 401 "{\"error\":\"invalid_grant\"}"
      | _ => return jsonStrResp 401 "{\"error\":\"invalid_grant\"}"
    else if pathOnly.startsWith "/upload/storage/v1/b/" || pathOnly.startsWith "/storage/v1/b/" then
      if authHdr != "Bearer mock-gcs-token-777" then return txtResp 401 "unauthorized gcs"
      else if method == "POST" && pathOnly == "/upload/storage/v1/b/qed-covers/o" then
        let name := ((Qed.Auth.parseQueryParams queryStr).lookup "name").getD ""
        stRef.modify fun s => { s with gcsObjects := s.gcsObjects.insert name body }
        return jsonStrResp 200 s!"\{\"name\":\"{name}\",\"size\":{body.size}}"
      else if method == "GET" && pathOnly.startsWith "/storage/v1/b/qed-covers/o/" then
        if target.contains "/o/covers/" then stRef.modify fun s => { s with sawUnescaped := true }
        match (← stRef.get).gcsObjects[dropChars pathOnly "/storage/v1/b/qed-covers/o/".length]? with
        | some stored => return (200, "application/octet-stream", stored) | none => return txtResp 404 "object not found"
      else return txtResp 404 "unknown gcs"
    else if method == "POST" && pathOnly == "/accounts/demo-account/d1/database/demo-db/query" then
      if authHdr != "Bearer test-cf-d1-secret" then return txtResp 401 "unauthorized d1"
      let fail := (← stRef.get).failD1; stRef.modify fun s => { s with d1Count := s.d1Count + 1 }
      return if fail then jsonStrResp 500 "{\"success\":false,\"error\":\"simulated D1 outage\"}" else jsonStrResp 200 "{\"success\":true}"
    else return txtResp 404 s!"unknown mock route: {target}"
  return res.map fun (port, stop) => (s!"http://127.0.0.1:{port}", stRef, stop)

private def gunzipBytes (gz : ByteArray) : IO (Except String ByteArray) :=
  withTempDir "qed-gz-test" fun tmp => do
    let (gzFile, outFile) := (s!"{tmp}/in.gz", s!"{tmp}/out.bin"); IO.FS.writeBinFile gzFile gz
    let (code, _, err) ← runCmd "sh" #["-c", s!"gzip -dc '{gzFile}' > '{outFile}'"]
    if code != 0 then return .error s!"gzip -dc failed ({code}): {err}" else return .ok (← IO.FS.readBinFile outFile)

private def checkGzipResp (c : TestChecker) (label : String) (res : Except String HttpResp) (rawWant : String) (wantVary : String := "Accept-Encoding") : IO Unit :=
  c.checkHttp label res (headers := [("content-encoding", some "gzip"), ("vary", some wantVary)]) (extra := fun r => do
    c.check s!"{label} smaller than raw ({r.body.size} < {rawWant.utf8ByteSize})" (r.body.size < rawWant.utf8ByteSize)
    c.expectOk s!"{label} gunzip" (← gunzipBytes r.body) fun raw => c.checkEq s!"{label} decompresses identically" (String.fromUTF8? raw) (some rawWant))

private def runMovedServerChecks (c : TestChecker) : IO Unit := do
  let ck := (Qed.Server.SetCookie.mkSafe "qed_session" "tok\r\nX-Evil: 1" (maxAge? := some 3600) (secure := true)).render
  let parseGz (h : String) := (parseRequestHead s!"GET /app.js HTTP/1.1\r\nHost: localhost\r\nAccept-Encoding: {h}".toUTF8).toOption.map (·.acceptsGzip)
  let doc := Qed.renderDocument "Default" "<p>ok</p>" "/qed_host.mjs" (headMeta := { title := some "Page </title><script>alert(1)</script>", description := some "Desc \"quoted\" <tag>", metaTags := [("og:title", "OG \"bad\"")], canonical := some "https://example.com/posts/1" })
  let badDoc := Qed.renderDocument "Default" "<p>ok</p>" "/qed_host.mjs" (headMeta := { canonical := some "javascript:alert(1)" })
  let rawRoom : ServerChecks.RawGameRoom := { code := "ABCD", secretLocation := "Casino", secretPack := "Classic", spyIds := #["bob"] }
  let (params, payload) := (Qed.Proto.encode "ABCD", Qed.Proto.encode rawRoom)
  let aliceOut := (ServerChecks.RedactedHub.wsProject (RequestCtx.forUser "alice") "room" params payload).bind id
  let bobOut := (ServerChecks.RedactedHub.wsProject (RequestCtx.forUser "bob") "room" params payload).bind id
  c.checkAll [
    ("[srv-pure] SetCookie.mkSafe strips CRLF and emits flags",
      hasAll ck ["qed_session=tokX-Evil: 1", "HttpOnly", "SameSite=Lax", "Secure", "Max-Age=3600"] && !ck.toList.contains '\r' && !ck.toList.contains '\n'),
    ("[srv-pure] parseRequestHead acceptsGzip", parseGz "br, gzip, deflate" == some true && parseGz "gzip;q=0" == some false),
    ("[srv-pure] renderDocument escapes head meta & strips javascript: canonical",
      hasAll doc ["<title>Page &lt;/title&gt;&lt;script&gt;alert(1)&lt;/script&gt;</title>", "<meta name=\"description\" content=\"Desc &quot;quoted&quot; &lt;tag&gt;\">",
       "<meta name=\"og:title\" content=\"OG &quot;bad&quot;\">", "<link rel=\"canonical\" href=\"https://example.com/\">".replace "example.com/" "example.com/posts/1"] &&
      !doc.contains "<script>alert(1)</script>" && !badDoc.contains "rel=\"canonical\"" && !badDoc.contains "javascript:"),
    ("[srv-pure] RedactedHub.wsProject exposes secrets to alice & redacts for bob",
      (aliceOut.bind fun bs => (Qed.Proto.decode (α := ServerChecks.RedactedGameView) bs).toOption) == some { code := "ABCD", secretLocation := some "Casino", secretPack := some "Classic", isSpy := false } &&
      (bobOut.bind fun bs => (Qed.Proto.decode (α := ServerChecks.RedactedGameView) bs).toOption) == some { code := "ABCD", secretLocation := none, secretPack := none, isSpy := true }),
    ("[srv-pure] Webhooks.parseSigHeader & Base64.decodeString?",
      ServerChecks.Webhooks.parseSigHeader "1700000000,deadbeef" == some (1700000000, "deadbeef") &&
      ServerChecks.Webhooks.parseSigHeader "bad" == none && Qed.Base64.decodeString? (Qed.Base64.encodeString "qed-ok") == some "qed-ok"),
    ("[srv-pure] buildExternalSuffix compound & query params",
      (Qed.Server.buildExternalSuffix [.lit "v1", .lit "projects", .seg "p1", .lit "secrets", .compound [.param "my-sec", .lit ":addVersion"]] [("pageSize", .omit), ("filter", .omit)]).toOption == some "v1/projects/p1/secrets/my-sec:addVersion" &&
      (Qed.Server.buildExternalSuffix [.lit "v1", .lit "customers"] [("starting_after", Qed.Server.ToQueryVal.toQueryVal (none : Option String)), ("limit", Qed.Server.ToQueryVal.toQueryVal (some (25 : Nat)))]).toOption == some "v1/customers?limit=25"),
    ("[srv-pure] encodeFormBodyOf StripeCheckoutReq",
      String.fromUTF8? (Qed.Server.encodeFormBodyOf ({ mode := "payment", successUrl := "https://a.test/ok", quantity := 2, coupon := none : ServerChecks.StripeCheckoutReq })) == some "mode=payment&successUrl=https%3A%2F%2Fa.test%2Fok&quantity=2"),
    ("[srv-pure] GuardedApi methods/readOnly/wireMessage/redirect/queryParam & GcpAdc/GcpId secrets",
      ServerChecks.GcpAdcExt.secrets.isEmpty && ServerChecks.GcpIdExt.secrets.isEmpty &&
      ["bump", "formatGreeting", "mintAndHash"].all (!ServerChecks.GuardedApi.methods.contains ·) &&
      ["hello", "whoNamed", "createToken"].all ServerChecks.GuardedApi.methods.contains &&
      ["readHits", "billingUrl"].all ServerChecks.GuardedApi.readOnlyMethods.contains &&
      (ApiError.internal "pg password leaked").wireMessage false == "internal server error" &&
      (ApiError.internal "pg password leaked").wireMessage true == "pg password leaked" &&
      (ApiError.forbidden "nope").wireMessage false == "nope" &&
      (HttpResponse.redirect ServerChecks.GuardedRoute.home).headers == [("Location", "/")] &&
      (HttpResponse.redirect (ServerChecks.GuardedRoute.project "demo")).headers == [("Location", "/projects/demo")] &&
      (HttpResponse.redirect "/raw").headers == [("Location", "/raw")] &&
      (HttpResponse.redirect (WebhookUrl.make "https://hooks.example.com/ok")).headers == [("Location", "https://hooks.example.com/ok")] &&
      (WebhookUrl.parse? "http://insecure.example.com").isNone &&
      ({ query := "?a=1&tag=hi+qed", body := "{\"msg\":\"yo\"}" : RequestCtx }).queryParam "tag" == some "hi qed"),
    ("[srv-pure] Webhooks/ServiceHost secrets, Secret redaction, checkPureGuardAndProve, absDiff",
      ServerChecks.Webhooks.secrets == #["WEBHOOK_SECRET"] && ServerChecks.ServiceHost.secrets.contains "WEBHOOK_SECRET" &&
      ServerChecks.ServiceHost.secrets.contains "STRIPE_API_KEY" && toString (Qed.Secret.ofString "super-secret") == "<redacted>" &&
      ServerChecks.checkPureGuardAndProve none == 3 && ServerChecks.checkPureGuardAndProve (some (2, 3)) 4 == 19 &&
      Qed.absDiff (10 : Nat) 3 == 7 && Qed.absDiff (3 : Nat) 10 == 7),
    ("[srv-pure] Multi-origin CloudRunApi/RegionalCdnApi, WorkerLoopSrv jobs, SseEvent, encodeMultiSeg",
      ServerChecks.CloudRunApi.allowedBaseOrigins == #["https://us-east1-run.googleapis.com", "https://europe-west1-run.googleapis.com"] &&
      ServerChecks.CloudRunApi.resolveBaseOrigin .usEast == "https://us-east1-run.googleapis.com" && ServerChecks.RegionalCdnApi.allowedBaseOrigins.size == 4 &&
      (match ServerChecks.RegionalCdnApi.resolveBaseOrigin "edge" .euWest with | .ok s => s == "https://edge.europe-west1.cdn.example.com" | .error _ => false) &&
      !(ServerChecks.RegionalCdnApi.resolveBaseOrigin "evil" .usEast).isOk &&
      ServerChecks.WorkerLoopSrv.jobs.size == 2 && ServerChecks.WorkerLoopSrv.jobs[0]?.map (·.name) == some "drainOne" &&
      ServerChecks.WorkerLoopSrv.jobs[0]?.map (·.runWorkM?.isSome) == some true &&
      ({ data := "line1\nline2", event := some "msg" : SseEvent }).render == "event: msg\ndata: line1\ndata: line2\n\n" &&
      Qed.Server.encodeMultiSeg "/a/b c" == .ok "a/b%20c" && !(Qed.Server.encodeMultiSeg "/a/b c/").isOk)]

private def runStaticEdgeChecks (c : TestChecker) (port : UInt16) (jsContent plainContent tinyContent : String) : IO Unit := do
  let etagRef ← IO.mkRef ""
  let gzLenRef ← IO.mkRef 0
  forList [1, 2] fun pass => do
    let res ← httpReq port "GET" "/bundle.deadbeef.mjs" #[("Accept-Encoding", "gzip")]
    checkGzipResp c s!"[web-essentials] hashed JS gzip pass {pass}" res jsContent
    if pass == 1 then if let .ok r := res then gzLenRef.set r.body.size
  c.checkHttp "[web-essentials] hashed JS plain" (← httpReq port "GET" "/bundle.deadbeef.mjs")
    (headers := [("content-encoding", none), ("cache-control", some "public, max-age=31536000, immutable"), ("vary", some "Accept-Encoding")])
    (bodyEq? := some jsContent) (extra := fun r => do
      let et := (r.header? "etag").getD ""
      c.check "[web-essentials] hashed JS emits weak ETag" (et.startsWith "W/\"" && et.endsWith "\"") et
      etagRef.set et)
  let etag ← etagRef.get
  if !etag.isEmpty then
    let strongEtag := if etag.startsWith "W/" then dropChars etag 2 else etag
    forList [("exact ETag", etag, 304), ("strong form matching W/ ETag", strongEtag, 304),
        ("comma list with W/ prefix", s!"\"other\", {etag}", 304), ("wildcard *", "*", 304), ("mismatch", "\"stale-etag\"", 200)] fun (lbl, inm, wantSt) => do
      c.checkHttp s!"[static-etag] hashed If-None-Match {lbl}" (← httpReq port "GET" "/bundle.deadbeef.mjs" #[("If-None-Match", inm)])
        (status? := some wantSt) (bodyEq? := if wantSt == 304 then some "" else some jsContent)
  c.checkHttp "[static-head] HEAD hashed JS plain" (← httpReq port "HEAD" "/bundle.deadbeef.mjs")
    (headers := [("content-length", some (toString jsContent.utf8ByteSize)), ("content-encoding", none)]) (bodyEq? := some "")
  c.checkHttp "[static-head] HEAD hashed JS gzip" (← httpReq port "HEAD" "/bundle.deadbeef.mjs" #[("Accept-Encoding", "gzip")])
    (headers := [("content-encoding", some "gzip"), ("content-length", some (toString (← gzLenRef.get)))]) (bodyEq? := some "")
  let plainEtagRef ← IO.mkRef ""
  c.checkHttp "[static-nonhash] plain JS GET" (← httpReq port "GET" "/app_plain.js")
    (headers := [("cache-control", some "public, max-age=0, must-revalidate"), ("content-encoding", none)])
    (bodyEq? := some plainContent) (extra := fun r => plainEtagRef.set ((r.header? "etag").getD ""))
  let plainEtag ← plainEtagRef.get
  c.checkHttp "[static-nonhash] plain JS If-None-Match 304" (← httpReq port "GET" "/app_plain.js" #[("If-None-Match", plainEtag)])
    (status? := some 304) (bodyEq? := some "")
  checkGzipResp c "[static-nonhash] plain JS gzip" (← httpReq port "GET" "/app_plain.js" #[("Accept-Encoding", "gzip")]) plainContent
  c.checkHttp "[static-head] HEAD plain JS" (← httpReq port "HEAD" "/app_plain.js")
    (headers := [("content-length", some (toString plainContent.utf8ByteSize))]) (bodyEq? := some "")
  c.checkHttp "[static-small] tiny JS (<256B) skips gzip" (← httpReq port "GET" "/tiny.js" #[("Accept-Encoding", "gzip")])
    (headers := [("content-encoding", none)]) (bodyEq? := some tinyContent)
  c.checkHttp "[static-favicon] GET /favicon.ico 204" (← httpReq port "GET" "/favicon.ico")
    (status? := some 204) (headers := [("cache-control", some "public, max-age=86400")]) (bodyEq? := some "")
  c.checkHttp "[static-favicon] HEAD /favicon.ico 204" (← httpReq port "HEAD" "/favicon.ico") (status? := some 204) (bodyEq? := some "")
  c.checkHttp "[static-head] HEAD /robots.txt dynamic route" (← httpReq port "HEAD" "/robots.txt")
    (headers := [("content-length", some (toString "User-agent: *\nAllow: /\n".utf8ByteSize))]) (bodyEq? := some "")
  -- Verify keep-alive framing stays aligned across bodyless responses (HEAD, 304, 204) + GET on one socket.
  withKeepAliveConn c "[static-ka] connect" port fun ka => do
    c.checkHttp "[static-ka] 1 HEAD /bundle.deadbeef.mjs" (← ka.req port "HEAD" "/bundle.deadbeef.mjs")
      (headers := [("connection", some "keep-alive"), ("content-length", some (toString jsContent.utf8ByteSize))]) (bodyEq? := some "")
    c.checkHttp "[static-ka] 2 304 /bundle.deadbeef.mjs" (← ka.req port "GET" "/bundle.deadbeef.mjs" #[("If-None-Match", etag)])
      (status? := some 304) (headers := [("connection", some "keep-alive")]) (bodyEq? := some "")
    c.checkHttp "[static-ka] 3 204 /favicon.ico" (← ka.req port "GET" "/favicon.ico")
      (status? := some 204) (headers := [("connection", some "keep-alive")]) (bodyEq? := some "")
    c.checkHttp "[static-ka] 4 GET /_qed/health" (← ka.req port "GET" "/_qed/health" (close := true))
      (headers := [("connection", some "close")]) (bodyEq? := some "{\"ok\":true}")

private def runKeepAliveAndFramingChecks (c : TestChecker) (port : UInt16) : IO Unit := do
  -- 1. Multi-request HTTP/1.1 keep-alive connection reuse (GET + POST RPC + GET /stats + GET /hits on one TCP socket)
  withKeepAliveConn c "[http-ka] connect" port fun ka => do
    c.checkHttp "[http-ka] 1 GET /_qed/health" (← ka.req port "GET" "/_qed/health")
      (headers := [("connection", some "keep-alive")]) (bodyEq? := some "{\"ok\":true}")
    c.checkHttp "[http-ka] 2 POST RPC login" (← ka.rpc port "WebEssentialsSrv" "login" (Qed.Proto.encode "ka_sess_1"))
      (headers := [("connection", some "keep-alive")]) (extra := fun r => do
        c.checkEq "[http-ka] 2 RPC login payload" (Qed.Proto.decode (α := String) r.body) (.ok "ok")
        r.checkCookieFlag c "[http-ka] 2 RPC login Set-Cookie" ["qed_session=ka_sess_1", "HttpOnly"])
    c.checkHttp "[http-ka] 3 GET /stats" (← ka.req port "GET" "/stats")
      (headers := [("connection", some "keep-alive")]) (bodyEq? := some "{\"ok\":true,\"hits\":2}")
    c.checkHttp "[http-ka] 4 GET /hits" (← ka.req port "GET" "/hits")
      (headers := [("connection", some "keep-alive")]) (bodyEq? := some "2")
    -- 2. Split/fragmented header + body TCP writes on the SAME keep-alive socket (splits \r\n\r\n and body)
    let splitChunks := [
      "POST /echo-cookie HTTP/1.".toUTF8,
      s!"1\r\nHost: 127.0.0.1:{port}\r\nContent-Length: ".toUTF8,
      "11\r\n\r".toUTF8,
      "\nhello".toUTF8,
      "-world".toUTF8]
    c.expectOk "[http-split] write fragmented header+body" (← ka.writeChunks splitChunks) fun () => do
      c.checkHttp "[http-split] fragmented POST /echo-cookie" (← ka.readResp)
        (headers := [("connection", some "keep-alive")]) (bodyEq? := some "{\"ok\":true}")
        (extra := (·.checkCookieFlag c "[http-split] Set-Cookie echo_ck=hello-world" ["echo_ck=hello-world", "HttpOnly"]))
    let rpcBody := Qed.Proto.encode "split_rpc_tok"
    let rpcRaw := formatRawHttpReq port "POST" "/_qed/rpc/WebEssentialsSrv/login" (rpcHeaders none) rpcBody
    let splitAt := rpcRaw.size - rpcBody.size
    c.expectOk "[http-split] write split RPC" (← ka.writeChunks [rpcRaw.extract 0 splitAt, rpcRaw.extract splitAt rpcRaw.size]) fun () => do
      c.checkHttp "[http-split] split RPC login" (← ka.readResp) (extra := fun r =>
        c.checkEq "[http-split] split RPC payload" (Qed.Proto.decode (α := String) r.body) (.ok "ok"))
    c.checkHttp "[http-ka] 5 GET /hits after split POST" (← ka.req port "GET" "/hits" (close := true))
      (headers := [("connection", some "close")]) (bodyEq? := some "3")
    c.check "[http-ka] server closed after Connection: close" (← ka.waitClosed)
  -- 3. HTTP/1.1 Pipelining (3 requests in a single TCP write)
  withKeepAliveConn c "[http-pipe] connect" port fun ka => do
    let pipeReq :=
      formatRawHttpReq port "GET" "/_qed/health" ++
      formatRawHttpReq port "POST" "/_qed/rpc/WebEssentialsSrv/login" (rpcHeaders none) (Qed.Proto.encode "pipe_tok") ++
      formatRawHttpReq port "GET" "/hits" (close := true)
    c.expectOk "[http-pipe] write 3 pipelined requests" (← ka.writeRaw pipeReq) fun () => do
      c.checkHttp "[http-pipe] resp 1 GET /_qed/health" (← ka.readResp) (headers := [("connection", some "keep-alive")]) (bodyEq? := some "{\"ok\":true}")
      c.checkHttp "[http-pipe] resp 2 POST RPC login" (← ka.readResp) (headers := [("connection", some "keep-alive")]) (extra := fun r =>
        c.checkEq "[http-pipe] resp 2 RPC payload" (Qed.Proto.decode (α := String) r.body) (.ok "ok"))
      c.checkHttp "[http-pipe] resp 3 GET /hits" (← ka.readResp) (headers := [("connection", some "close")]) (bodyEq? := some "3")
      c.check "[http-pipe] server closed after final pipelined Connection: close" (← ka.waitClosed)
  -- 4. HTTP/1.0 default close (no Host required) & explicit HTTP/1.0 keep-alive reuse
  withKeepAliveConn c "[http10] connect default close" port fun ka => do
    c.checkHttp "[http10] GET /_qed/health without Host" (← ka.req port "GET" "/_qed/health" (httpVer := "HTTP/1.0") (includeHost := false))
      (headers := [("connection", some "close")]) (bodyEq? := some "{\"ok\":true}")
    c.check "[http10] server closed default HTTP/1.0 socket" (← ka.waitClosed)
  withKeepAliveConn c "[http10] connect keep-alive" port fun ka => do
    c.checkHttp "[http10] GET 1 with Connection: keep-alive"
      (← ka.req port "GET" "/_qed/health" #[("Connection", "keep-alive")] (httpVer := "HTTP/1.0") (includeHost := false))
      (headers := [("connection", some "keep-alive")]) (bodyEq? := some "{\"ok\":true}")
    c.checkHttp "[http10] GET 2 reused HTTP/1.0 socket"
      (← ka.req port "GET" "/robots.txt" (httpVer := "HTTP/1.0") (includeHost := false))
      (headers := [("connection", some "close")]) (bodyEq? := some "User-agent: *\nAllow: /\n")
    c.check "[http10] server closed after 2nd HTTP/1.0 req" (← ka.waitClosed)
  -- 5. Malformed framing matrix (413, 431 too many / too large headers, 501 TE, conflicting CL, bare LF, NUL byte)
  let manyHdrs := String.join (List.replicate 97 "X-H: 1\r\n")
  let bigHdr := String.ofList (List.replicate 66000 'a')
  let nulHdr := ("GET /_qed/health HTTP/1.1\r\nHost: 127.0.0.1\r\nX-Bad: a" ++ String.singleton (Char.ofNat 0) ++ "b\r\nConnection: close\r\n\r\n").toUTF8
  let ctlHdr := ("GET /_qed/health HTTP/1.1\r\nHost: 127.0.0.1\r\nX-Ctl: a" ++ String.singleton (Char.ofNat 1) ++ "b\r\nConnection: close\r\n\r\n").toUTF8
  forList [
      ("413 Content-Length > 32MB", s!"POST /echo-cookie HTTP/1.1\r\nHost: 127.0.0.1:{port}\r\nContent-Length: 33554433\r\nConnection: close\r\n\r\n".toUTF8, 413),
      ("431 too many headers (>=96)", s!"GET /_qed/health HTTP/1.1\r\nHost: 127.0.0.1:{port}\r\n{manyHdrs}Connection: close\r\n\r\n".toUTF8, 431),
      ("431 header block > 64KB", s!"GET /_qed/health HTTP/1.1\r\nHost: 127.0.0.1:{port}\r\nX-Big: {bigHdr}\r\nConnection: close\r\n\r\n".toUTF8, 431),
      ("501 Transfer-Encoding unsupported", s!"POST /echo-cookie HTTP/1.1\r\nHost: 127.0.0.1:{port}\r\nTransfer-Encoding: chunked\r\nConnection: close\r\n\r\n0\r\n\r\n".toUTF8, 501),
      ("400 conflicting Content-Length", s!"POST /echo-cookie HTTP/1.1\r\nHost: 127.0.0.1:{port}\r\nContent-Length: 1\r\nContent-Length: 2\r\nConnection: close\r\n\r\nab".toUTF8, 400),
      ("400 bare LF line ending", s!"GET /_qed/health HTTP/1.1\nHost: 127.0.0.1:{port}\r\nConnection: close\r\n\r\n".toUTF8, 400),
      ("400 NUL byte in headers", nulHdr, 400),
      ("400 CTL byte in header value", ctlHdr, 400),
      ("400 malformed Host with path", "GET /_qed/health HTTP/1.1\r\nHost: evil.com/path\r\nConnection: close\r\n\r\n".toUTF8, 400),
      ("400 malformed Host with userinfo", "GET /_qed/health HTTP/1.1\r\nHost: user@evil.com\r\nConnection: close\r\n\r\n".toUTF8, 400),
      ("400 duplicate Authorization header", s!"GET /_qed/health HTTP/1.1\r\nHost: 127.0.0.1:{port}\r\nAuthorization: Bearer a\r\nAuthorization: Bearer b\r\nConnection: close\r\n\r\n".toUTF8, 400)] fun (lbl, raw, wantSt) =>
    c.checkRawStatus port s!"[http-malformed] {lbl}" raw wantSt

private def runWebEssentialsSuite (c : TestChecker) : IO Unit :=
  withDevApp c "QedTests.WebEssentialsFixture" fun dir => do
    let jsContent := String.join (List.replicate 40 "export function qedHello(x) { return 'hello-' + x; }\n")
    let plainContent := String.join (List.replicate 25 "export const plainAsset = 'qed-non-hashed-static';\n")
    let tinyContent := "export const tiny = 1;\n"
    let (hashedFile, plainFile, tinyFile) := (s!"{dir}/bundle.deadbeef.mjs", s!"{dir}/app_plain.js", s!"{dir}/tiny.js")
    IO.FS.writeFile hashedFile jsContent; IO.FS.writeFile plainFile plainContent; IO.FS.writeFile tinyFile tinyContent
    let authSecret := "web-essentials-hmac-secret"; let aliceTok ← signSessionToken authSecret "alice"
    let aliceV2 ← Qed.Auth.Oidc.signSessionCookieV2 authSecret { userId := "alice", claims := [("email_verified", "true")] } 3600
    try
      withNativeServer c "[web-essentials] child native server healthy" dir #[("QED_AUTH_SECRET", some authSecret), ("WEB_ESS_WH_SECRET", some "wh-secret-42")] (dev := false) (workers := 2) fun srv => do
        runStaticEdgeChecks c srv.port jsContent plainContent tinyContent
        c.checkHttp "[web-essentials] GET /robots.txt" (← httpReq srv.port "GET" "/robots.txt")
          (headers := [("strict-transport-security", some defaultHsts), ("referrer-policy", some defaultReferrerPolicy),
            ("permissions-policy", some defaultPermissionsPolicy), ("x-frame-options", some defaultXFrameOptions),
            ("cross-origin-resource-policy", some defaultCorp)])
          (bodyEq? := some "User-agent: *\nAllow: /\n")
        c.checkStatus "[web-essentials] unauth POST /webhook rejected 401" (← httpReq srv.port "POST" "/webhook" #[] "{}".toUTF8) 401
        forList [
            ("auth POST /webhook", "/webhook", #[("Authorization", s!"Bearer {aliceTok}")], "{}", "auth POST /webhook emitted Set-Cookie wh_seen=1", ["wh_seen=1", "HttpOnly", "SameSite=Lax"]),
            ("POST /echo-cookie", "/echo-cookie", #[], "val123\r\nX-Inject: bad", "POST /echo-cookie emitted sanitized HttpOnly SameSite=Lax cookie", ["echo_ck=val123X-Inject: bad", "HttpOnly", "SameSite=Lax"])] fun (lbl, path, hdrs, body, cLbl, ckFlags) => do
          c.checkHttp s!"[web-essentials] {lbl}" (← httpReq srv.port "POST" path hdrs body.toUTF8)
            (headers := [("cache-control", some "private, no-store"), ("vary", some s!"Cookie, {fetchMetadataVary}")])
            (bodyEq? := some "{\"ok\":true}") (extra := (·.checkCookieFlag c s!"[web-essentials] {cLbl}" ckFlags))
        c.checkHttp "[web-essentials] RPC login" (← httpRpc srv.port "WebEssentialsSrv" "login" (Qed.Proto.encode "sess_tok_42"))
          (headers := [("cache-control", some "private, no-store"), ("strict-transport-security", some defaultHsts)])
          (extra := fun r => do
            c.checkEq "[web-essentials] RPC login payload" (Qed.Proto.decode (α := String) r.body) (.ok "ok")
            r.checkCookieFlag c "[web-essentials] RPC login emitted Set-Cookie qed_session" ["qed_session=sess_tok_42", "HttpOnly", "SameSite=Lax"])
        c.checkHttp "[web-essentials] RPC clearDemo emits Secure clear cookie" (← httpRpc srv.port "WebEssentialsSrv" "clearDemo" (Qed.Proto.encode ()))
          (headers := [("cache-control", some "private, no-store"), ("strict-transport-security", some defaultHsts)])
          (extra := (·.checkCookieFlag c "[web-essentials] clearDemo Set-Cookie has Secure + Max-Age=0" ["sid=", "Path=/", "Max-Age=0", "Secure", "HttpOnly"]))
        runKeepAliveAndFramingChecks c srv.port
        -- Default CSRF on cookie-accepting mutating custom HTTP routes, prod __Host- session cookie enforcement, and requires system(...) exemption
        let (sameOrig, hostCk) := (s!"http://127.0.0.1:{srv.port}", ("Cookie", s!"__Host-qed_session={aliceV2}"))
        c.checkStatusAll [
          ("[http-csrf] cross-origin POST /echo-cookie rejected 403", httpReq srv.port "POST" "/echo-cookie" #[("Origin", "https://evil.example")] "x".toUTF8, 403),
          ("[http-csrf] cross-site Sec-Fetch-Site POST /echo-cookie rejected 403", httpReq srv.port "POST" "/echo-cookie" #[("Sec-Fetch-Site", "cross-site")] "x".toUTF8, 403),
          ("[http-csrf] duplicate Origin POST /echo-cookie rejected 400", httpReq srv.port "POST" "/echo-cookie" #[("Origin", sameOrig), ("Origin", sameOrig)] "x".toUTF8, 400),
          ("[http-csrf] cross-origin POST /webhook with cookie rejected 403", httpReq srv.port "POST" "/webhook" #[hostCk, ("Origin", "https://evil.example")] "{}".toUTF8, 403),
          ("[http-cookie] plain qed_session cookie rejected in prod mode 401", httpReq srv.port "POST" "/webhook" #[("Cookie", s!"qed_session={aliceV2}"), ("Origin", sameOrig)] "{}".toUTF8, 401),
          ("[http-cookie] __Host-qed_session cookie + same-origin accepted 200", httpReq srv.port "POST" "/webhook" #[hostCk, ("Origin", sameOrig)] "{}".toUTF8, 200),
          ("[http-sys] requires system(...) rejects cookie-only auth 401", httpReq srv.port "POST" "/system-hook" #[hostCk] "{}".toUTF8, 401)]
        c.checkHttp "[http-sys] requires system(...) exempt from CSRF and strips session cookie"
          (← httpReq srv.port "POST" "/system-hook" #[hostCk, ("Origin", "https://stripe.example"), ("Sec-Fetch-Site", "cross-site"), ("X-Webhook-Secret", "wh-secret-42")] "{}".toUTF8)
          (bodyEq? := some "{\"ok\":true,\"isSession\":false}")
        c.checkHttp "[web-essentials] GET /events SSE" (← httpReq srv.port "GET" "/events")
          (headers := [("content-type", some "text/event-stream; charset=utf-8"), ("cache-control", some "no-cache")]) (bodyEq? := some "event: greeting\nid: 1\ndata: hello\n\ndata: world\n\n")
        c.checkHttp "[web-essentials] SSR GET / (public prod)" (← httpReq srv.port "GET" "/")
          (headers := [("strict-transport-security", some defaultHsts), ("referrer-policy", some defaultReferrerPolicy),
            ("permissions-policy", some defaultPermissionsPolicy), ("x-frame-options", some defaultXFrameOptions),
            ("cross-origin-opener-policy", some defaultCoop), ("cross-origin-resource-policy", some defaultCorp),
            ("vary", some "Accept-Encoding"), ("cache-control", none)])
          (contains := ["<meta name=\"color-scheme\" content=\"light dark\">", "<title>Home &lt;/title&gt;&lt;script&gt;alert(1)&lt;/script&gt;</title>", "<meta name=\"description\" content=\"Verified &quot;SSR&quot; &lt;head&gt;\">", "<link rel=\"canonical\" href=\"https://example.com/\">"])
          (notContains := ["<script>alert(1)</script>"]) (extra := (·.checkDefaultCsp c "[web-essentials] SSR GET / has strict default CSP"))
        c.checkHttp "[web-essentials] SSR GET / (authenticated prod)" (← httpReq srv.port "GET" "/" #[hostCk])
          (headers := [("strict-transport-security", some defaultHsts), ("cache-control", some "private, no-store"), ("vary", some "Accept-Encoding, Cookie")])
        c.checkHttp "[web-essentials] SSR GET / (authenticated prod gzip)" (← httpReq srv.port "GET" "/" #[hostCk, ("Accept-Encoding", "gzip")])
          (headers := [("strict-transport-security", some defaultHsts), ("cache-control", some "private, no-store"), ("vary", some "Accept-Encoding, Cookie")])
        c.checkHttp "[web-essentials] SSR GET /missing" (← httpReq srv.port "GET" "/missing") (status? := some 404) (contains := ["<title>404 Not Found</title>"])
        c.checkHttp "[web-essentials] SSR GET /old" (← httpReq srv.port "GET" "/old") (status? := some 302) (headers := [("location", some "/new")])
    finally rmRf hashedFile; rmRf plainFile; rmRf tinyFile

private def runServiceAndExternalSuite (c : TestChecker) : IO Unit := do
  let logRef ← IO.mkRef (#[] : Array (String × String × Option String × Option String × String))
  let ssrfSeenRef ← IO.mkRef false
  let startMock := startMockHttpServer fun method target hdrs body => do
    logRef.modify (·.push (method, target, getHeader? hdrs "content-type", getHeader? hdrs "idempotency-key", utf8Str body))
    let (pathOnly, queryStr) := splitPathQuery target
    if method == "POST" && pathOnly == "/v1/checkout/sessions" then return jsonStrResp 200 "{\"id\":\"cs_live_1\"}"
    else if method == "GET" && pathOnly == "/v1/customers" then return jsonStrResp 200 "{\"data\":[]}"
    else if method == "POST" && pathOnly == "/v1/projects/p1/secrets" && queryStr == "secretId=my-key" then return jsonStrResp 409 "{\"error\":\"ALREADY_EXISTS\"}"
    else if method == "POST" && pathOnly == "/v1/projects/p1/secrets/my-key:addVersion" then return jsonStrResp 200 "{\"name\":\"projects/p1/secrets/my-key/versions/1\"}"
    else return txtResp 404 s!"unexpected mock route: {method} {target}"
  withMockServer c "[svc-ext] start mock" startMock (·.2) fun (port, _) => do
    let baseInst := Native.mkNativeServerInst none none
    let envMap : List (String × String) := [("WEBHOOK_SECRET", "whsec_test_key_99"), ("STRIPE_API_KEY", "sk_test_123")]
    let srvInst := withMockEnvInst baseInst (fun v => pure (envMap.lookup v)) (onHttp? := some fun req => do
      if req.ssrfGuard then ssrfSeenRef.set true
      let target := if req.pathAndQuery.startsWith "/" then req.pathAndQuery else "/" ++ req.pathAndQuery
      let authHdrs := match req.auth with | .bearerSecret k => (envMap.lookup k).elim [] fun v => [("Authorization", "Bearer " ++ v)] | _ => []
      match ← httpReq port req.method target (authHdrs ++ req.headers).toArray req.body with
      | .error e => return .error (ApiError.internal e)
      | .ok r => return .ok { status := r.status.toUInt32, body := r.body })
    let _ ← (letI : MonadServer IO := srvInst; do
      let uuid ← Qed.Random.uuid
      let (parts, verChar, varChar) := (uuid.splitOn "-", uuid.toList[14]?, uuid.toList[19]?)
      c.check s!"[svc-ext] Random.uuid v4 valid format ({uuid})" (uuid.length == 36 && parts.map (·.length) == [8, 4, 4, 4, 12] && verChar == some '4' && varChar.any fun ch => ch == '8' || ch == '9' || ch == 'a' || ch == 'b')
      let (nowSec, payload) := (← Qed.Time.nowSec, "{\"type\":\"invoice.paid\"}")
      let oldTs := if nowSec > 900 then nowSec - 900 else 0
      let goodSig := Qed.Crypto.hmacSha256Hex (Qed.Secret.ofString "whsec_test_key_99") s!"{nowSec}.{payload}"
      let oldSig := Qed.Crypto.hmacSha256Hex (Qed.Secret.ofString "whsec_test_key_99") s!"{oldTs}.{payload}"
      let callHost (fn : String) (req : ByteArray) := @ServerChecks.ServiceHost.dispatchM IO _ srvInst {} fn req
      forList [("accepts valid HMAC within tolerance", s!"{nowSec},{goodSig}", true),
          ("rejects tampered HMAC (constEq)", s!"{nowSec},0000000000000000000000000000000000000000000000000000000000000000", false),
          ("rejects replayed timestamp outside tolerance", s!"{oldTs},{oldSig}", false)] fun (lbl, hdr, want) => do
        c.checkProto s!"[svc-ext] verifyWebhook {lbl}" (← callHost "verifyWebhook" (Qed.Proto.encode (payload, hdr))) want
      c.checkProto "[svc-ext] getOddToken proves ensures via prove: and returns 15" (← callHost "getOddToken" (Qed.Proto.encode (7 : Nat))) (15 : Nat)
      let checkoutReq : ServerChecks.StripeCheckoutReq := { mode := "payment", successUrl := "https://app.test/ok", quantity := 3, coupon := none }
      c.checkProtoBy (α := String) "[svc-ext] createCheckout sends Form(T) and returns cs_live_1" (← callHost "createCheckout" (Qed.Proto.encode checkoutReq)) (·.contains "cs_live_1") true
      c.expectOk "[svc-ext] StripeFormApi.createSession with Idempotency-Key" (← @ServerChecks.StripeFormApi.createSession IO _ srvInst (some "idem-42") checkoutReq) fun j =>
        c.check "[svc-ext] createSession response id" (j.render.contains "cs_live_1")
      c.expectOk "[svc-ext] StripeFormApi.listCustomers omits none query param" (← @ServerChecks.StripeFormApi.listCustomers IO _ srvInst none (some 25)) fun _ => pure ()
      c.checkProtoBy (α := String) "[svc-ext] rotateSecret accepts 409 on createSecret and hits {id}:addVersion" (← callHost "rotateSecret" (Qed.Proto.encode ("p1", ("my-key", "secret-val")))) (·.contains "versions/1") true
      let blockedRes ← @ServerChecks.GuardedLocalApi.ping IO _ baseInst
      let unguardedSeenRef ← IO.mkRef true
      let spyInst := withMockEnvInst baseInst (fun _ => pure none) (onHttp? := some fun req => do unguardedSeenRef.set req.ssrfGuard; return .ok { status := 200, body := "pong".toUTF8 })
      let _ ← @ServerChecks.UnguardedLocalApi.ping IO _ spyInst
      let logs ← logRef.get
      c.checkAll [
        ("[svc-ext] SecretManagerApi set ssrfGuard=true on OutboundReq", ← ssrfSeenRef.get),
        ("[svc-ext] default ssrfGuard blocks 127.0.0.1 with opt-out hint", match blockedRes with | .error e => e.message.contains "SSRF blocked:" && e.message.contains "add `ssrfGuard false` to `external GuardedLocalApi`" | .ok _ => false),
        ("[svc-ext] `ssrfGuard false` sets ssrfGuard=false on OutboundReq", !(← unguardedSeenRef.get)),
        ("[svc-ext] Form(T) sent application/x-www-form-urlencoded with URL-encoded body",
          logs.any fun (m, t, ct, _, b) => m == "POST" && t == "/v1/checkout/sessions" && ct == some "application/x-www-form-urlencoded" && b == "mode=payment&successUrl=https%3A%2F%2Fapp.test%2Fok&quantity=3"),
        ("[svc-ext] optional header Idempotency-Key omitted when none and sent when some",
          logs.any (fun (_, t, _, ik, _) => t == "/v1/checkout/sessions" && ik.isNone) && logs.any (fun (_, t, _, ik, _) => t == "/v1/checkout/sessions" && ik == some "idem-42")),
        ("[svc-ext] optional query param omitted when none (`?limit=25` only)", logs.any fun (m, t, _, _, _) => m == "GET" && t == "/v1/customers?limit=25")] : IO Unit)

private def runCloudBooksSuite (c : TestChecker) : IO Unit := do
  let tPem ← IO.asTask (prio := .dedicated) (runCmd "openssl" #["genpkey", "-algorithm", "RSA", "-pkeyopt", "rsa_keygen_bits:2048"])
  withDevApp c "Examples.CloudBooks" fun dir => do
    let (okPem, pemKey, pemErr) ← IO.ofExcept (← IO.wait tPem)
    if okPem != 0 then c.check "openssl generated test RSA key" false pemErr; return
    let tLeak ← IO.asTask (prio := .dedicated) (checkLeakGate c "Examples.CloudBooks" #["CloudBooks.Catalog.initState", "CloudBooks.Catalog.secrets", "CloudBooks.Catalog.dispatchM", "CloudBooks.Catalog.order_handler", "CloudBooks.CloudflareD1.secrets"])
    let (fcCode, _, fcErr) ← runCmd (dir ++ "/server") #[dir, "18999"] (env := #[("CF_D1_TOKEN", none), ("GCP_SA_JSON", none)])
    c.checkEq "fail-closed exit code without secrets" fcCode 1
    forList ["GCP_SA_JSON", "CF_D1_TOKEN"] fun secret => c.check s!"stderr mentions {secret}" (fcErr.contains secret) fcErr
    withMockServer c "startMockExternal" (startMockExternal pemKey) (·.2.2) fun (extBase, mockRef, _) => do
      let saJson := Qed.Json.render (.obj [("client_email", .str "qed-test@proj.iam.gserviceaccount.com"), ("private_key", .str pemKey), ("token_uri", .str s!"{extBase}/oauth2/token")])
      let (authSecret, prevSecret, nowSec) := ("super-secret-hmac-key", "previous-rotated-hmac-key", (← Prim.nowMs).toNat / 1000)
      let (legacyTok, validTok, validV1, rotatedV1, expiredV1) := (← signLegacySessionToken authSecret "alice", ← signSessionToken authSecret "alice",
        ← signExpiringSessionToken authSecret "alice" (nowSec + 3600), ← signExpiringSessionToken prevSecret "alice" (nowSec + 3600), ← signExpiringSessionToken authSecret "alice" 1)
      let baseEnv : Array (String × Option String) := #[("QED_AUTH_SECRET", some authSecret), ("CF_D1_TOKEN", some "test-cf-d1-secret"), ("GCP_SA_JSON", some saJson),
        ("QED_EXT_GCPSTORAGE_BASE", some "https://evil.example.com"), ("QED_CSP", some "off"), ("QED_RATE_LIMIT_RPS", some "1:1")]
      let devExtArgs : Array String := #["--dev-ext", s!"GcpStorage={extBase}", "--dev-ext", s!"CloudflareD1={extBase}"]
      runTasks [
        withNativeServer c "native server healthy" dir (baseEnv ++ #[("QED_AUTH_SECRET_PREV", some prevSecret)]) (dev := true) (workers := 4) (extraArgs := devExtArgs) fun srv => do
          forList [("HTTP/1.1 without Host rejected 400", "GET /_qed/health HTTP/1.1\r\nConnection: close\r\n\r\n"),
              ("HTTP/1.1 duplicate Host rejected 400", "GET /_qed/health HTTP/1.1\r\nHost: 127.0.0.1\r\nHost: 127.0.0.1\r\nConnection: close\r\n\r\n"),
              ("whitespace before colon rejected 400", "GET /_qed/health HTTP/1.1\r\nHost: 127.0.0.1\r\nContent-Length : 0\r\nConnection: close\r\n\r\n")] fun (lbl, raw) =>
            c.checkRaw400 srv.port lbl raw
          c.checkRawNoLeak srv.port "path traversal never leaks lakefile.toml" "/../lakefile.toml" "name = \"Qed\""
          c.checkHttp "missing static asset" (← httpReq srv.port "GET" "/does-not-exist.js") (status? := some 404) (headers := [("x-content-type-options", some "nosniff")])
          withSymlink ((← IO.currentDir) / "lakefile.toml").toString s!"{dir}/escape.txt" do
            c.checkHttp "symlink escape check" (← httpReq srv.port "GET" "/escape.txt") (status? := some 404) (notContains := ["name = \"Qed\""])
          let postRpc (m : String) (body : ByteArray) (tok? : Option String := none) := httpRpc srv.port "Catalog" m body tok?
          let validV2 ← Qed.Auth.Oidc.signSessionCookieV2 authSecret { userId := "alice", claims := [("email_verified", "true")] } 3600
          let (ckHdr, sameOrig, orderReq) := (("Cookie", s!"qed_session={validV2}"), ("Origin", s!"http://127.0.0.1:{srv.port}"), fun idx qty : Nat => Qed.Proto.encode (idx, qty))
          let orderCk (tok : String) := httpRpc srv.port "Catalog" "order" (orderReq 0 99) none #[("Cookie", s!"qed_session={tok}"), sameOrig]
          c.checkStatusAll [
            ("RPC rejects cross-origin Origin with 403", httpRpc srv.port "Catalog" "list" ByteArray.empty none #[ckHdr, ("Origin", "https://evil.example.com")], 403),
            ("RPC rejects non-protobuf Content-Type with 415", httpReq srv.port "POST" "/_qed/rpc/Catalog/list" #[ckHdr, ("Content-Type", "text/plain")] "a=1".toUTF8, 415),
            ("RPC accepts same-origin protobuf with 200", httpRpc srv.port "Catalog" "list" ByteArray.empty none #[ckHdr, sameOrig, ("Sec-Fetch-Site", "same-origin")], 200),
            ("v1 bearer token in qed_session cookie rejected 401", orderCk validV1, 401),
            ("legacy HMAC token in qed_session cookie rejected 401", orderCk legacyTok, 401),
            ("legacy non-expiring HMAC bearer rejected 401", postRpc "order" (orderReq 0 1) (some legacyTok), 401),
            ("v2 session cookie accepted in qed_session (hits requires 400)", orderCk validV2, 400),
            ("unauth order rejected 401", postRpc "order" (orderReq 0 1) none, 401),
            ("forged HMAC rejected 401", postRpc "order" (orderReq 0 1) (some ("alice." ++ String.ofList (List.replicate 64 '0'))), 401),
            ("v2 session cookie in Authorization Bearer rejected 401", postRpc "order" (orderReq 0 99) (some validV2), 401),
            ("expired v1 token rejected 401", postRpc "order" (orderReq 0 1) (some expiredV1), 401),
            ("requires qty <= 50 rejected 400", postRpc "order" (orderReq 0 99) (some validV1), 400),
            ("rotated QED_AUTH_SECRET_PREV accepted (hits requires 400)", postRpc "order" (orderReq 0 99) (some rotatedV1), 400)]
          let mintInst := withMockEnvInst (inferInstance : MonadServer IO) fun v => pure (if v == "QED_AUTH_SECRET" then some authSecret else none)
          match ← @Qed.Server.mintBearerToken IO _ mintInst "alice" 3600 "QED_AUTH_SECRET", ← @Qed.Server.mintBearerToken IO _ mintInst "alice" 3600 "QED_AUTH_SECRET" with
          | .ok t1, .ok t2 =>
              c.check "mintBearerToken emits distinct random-JTI v3 tokens in same second" (t1.startsWith "v3." && t2.startsWith "v3." && t1 != t2) s!"got {t1} vs {t2}"
              c.checkStatusAll [("v3 bearer token accepted in Authorization Bearer (hits requires 400)", postRpc "order" (orderReq 0 99) (some t1), 400),
                ("v3 bearer token in qed_session cookie rejected 401", orderCk t1, 401)]
          | e1, e2 => c.check "mintBearerToken succeeded" false s!"{repr e1} / {repr e2}"
          let pngBytes := ByteArray.mk #[0x89, 0x50, 0x4e, 0x47, 0x0d, 0x0a, 0x1a, 0x0a, 0x00, 0xff, 0x42]
          c.checkHttp "addBook RPC" (← postRpc "addBook" (Qed.Proto.encode ("plfa", ("Programming Language Foundations", ((5 : Nat), pngBytes)))) (some validTok)) (headers := [("content-type", some "application/x-protobuf")])
          let st1 ← mockRef.get
          c.checkAll [("GCP RS256 JWT signature verified", st1.rsaVerified), ("GCP token exchanged once on upload", st1.tokenExchanges == 1), ("GCS received exact raw PNG bytes", st1.gcsObjects["covers/plfa.png"]? == some pngBytes)]
          c.checkHttp "cover RPC" (← postRpc "cover" (Qed.Proto.encode "plfa.png")) (extra := fun r => c.checkEq "cover round-tripped exact binary PNG" (Qed.Proto.decode (α := ByteArray) r.body) (.ok pngBytes))
          let st2 ← mockRef.get
          c.checkAll [(":key* preserved literal / in download path", st2.sawUnescaped), ("StateBox OAuth2 cache reused token without re-exchange", st2.tokenExchanges == 1)]
          mockRef.modify fun s => { s with failD1 := true }
          c.checkStatus "order succeeds via catch fallback on D1 500" (← postRpc "order" (orderReq 0 1) (some validTok)) 200
          mockRef.modify fun s => { s with failD1 := false }
          c.check "all 8 concurrent orders returned 200" (← runParallelAll 8 do return match ← postRpc "order" (orderReq 0 1) (some validTok) with | .ok r => r.status == 200 | .error _ => false)
          c.checkEq "Cloudflare D1 received all 9 order queries" (← mockRef.get).d1Count 9
          let rawSsrRef ← IO.mkRef ""
          c.checkHttp "native SSR GET /" (← httpReq srv.port "GET" "/" #[ckHdr])
            (headers := [("cache-control", some "private, no-store"), ("vary", some "Accept-Encoding, Cookie"),
              ("referrer-policy", some defaultReferrerPolicy), ("permissions-policy", some defaultPermissionsPolicy),
              ("x-frame-options", some defaultXFrameOptions), ("strict-transport-security", none)])
            (contains := ["id=\"qed-state\""])
            (extra := fun r => do r.checkDefaultCsp c "SSR HTML includes strict default Content-Security-Policy"; rawSsrRef.set r.bodyStr)
          checkGzipResp c "SSR gzip GET /" (← httpReq srv.port "GET" "/" #[ckHdr, ("Accept-Encoding", "gzip")]) (← rawSsrRef.get) (wantVary := "Accept-Encoding, Cookie"),
        (do
          let (badExtCode, _, badExtErr) ← runCmd (dir ++ "/server") #[dir, "18998", "--dev", "--dev-ext", "GcpStorage=https://evil.example.com"] (env := baseEnv)
          let (noDevExtCode, _, noDevExtErr) ← runCmd (dir ++ "/server") #[dir, "18997", "--dev-ext", s!"GcpStorage={extBase}"] (env := baseEnv)
          c.checkAll [
            ("--dev-ext rejects non-loopback target URL", badExtCode != 0 && badExtErr.contains "invalid `--dev-ext`"),
            ("--dev-ext rejected without --dev", noDevExtCode != 0 && noDevExtErr.contains "requires `--dev`")])]
    if let .error e ← IO.wait tLeak then throw e

public def run : IO Bool := do
  let c ← mkChecker "fullstack-rpc"
  if System.Platform.isOSX then
    runTasks [(do runCloudBooksSuite c; runWebEssentialsSuite c), runServiceAndExternalSuite c, runMovedServerChecks c]
  else
    runTasks [runCloudBooksSuite c, runWebEssentialsSuite c, runServiceAndExternalSuite c, runMovedServerChecks c]
  c.finish

end QedTests.Native.FullstackRpc
