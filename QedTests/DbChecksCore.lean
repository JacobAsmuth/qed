module
prelude
public import Qed
import QedTests.CheckHelper

@[expose] public section
open Qed

namespace DbChecks
database VaultDb:
  url secret("QED_TEST_DB_URL")
  dev local "vault_checks"
  table books:
    id    : String primaryKey where 1 <= id.length <= 64
    title : String             where 1 <= title.length <= 200
    stock : Nat                where stock <= 10000
    policy read requires true
    policy write requires ctx.userId != none
  table notes:
    id      : Nat    primaryKey
    ownerId : String immutable where 1 <= ownerId.length <= 64
    body    : String           where 1 <= body.length <= 2000
    version : Nat
    status  : String
    policy read, write requires some(row.ownerId) == ctx.userId
    invariant versionMonotonic: row.version >= old(row.version)
    invariant statusFlow: transition row.status: "draft" -> "published" -> "archived"
    index (ownerId, version)

def sameCompiledSql (q1 q2 : Qed.Server.Db.SqlQuery) : Bool := q1.compile.1 == q2.compile.1
server VaultApi:
  use db : VaultDb
  rpc listBooks() -> VaultDb.books[]!: return await db.books.orderBy("id").select()?
  rpc listMyNotes() -> VaultDb.notes[]!:
    requires auth(uid)
    return await db.notes.where(r => r.ownerId == uid).orderBy("-version").limit(50).select()?
  -- Keep one explicit legacy `ctx.userId != none` RPC to verify backwards compatibility.
  rpc getNote(noteId: Nat) -> VaultDb.notes?!:
    requires ctx.userId != none
    ensures result.id == noteId
    if let some(uid) = ctx.userId: return await db.notes.where(r => r.id == noteId).where(r => r.ownerId == uid).findOne()?
    return none
  rpc countMyNotes() -> Nat!:
    requires auth(uid)
    return await db.notes.where(r => r.ownerId == uid).count()?
  rpc createNote(noteId: Nat, body: String) -> VaultDb.notes!:
    requires auth(uid), 1 <= body.length <= 2000
    ensures result.id == noteId, result.body == body, 1 <= result.body.length <= 2000
    if not (1 <= uid.length <= 64): return fail(.invalidUser)
    return await db.notes.insert(id = noteId, ownerId = uid, body = body, version = 0, status = "draft")?
  rpc editNote(noteId: Nat, body: String) -> VaultDb.notes?!:
    requires auth(uid), 1 <= body.length <= 2000
    ensures result.id == noteId, result.body == body
    return await db.notes.where(r => r.id == noteId and r.ownerId == uid).updateOne(r => { body = body, version = r.version + 1 })?
  rpc publishNote(noteId: Nat) -> VaultDb.notes?!:
    requires auth(uid)
    ensures result.id == noteId, result.status == "published"
    return await db.notes
      .where(r => r.id == noteId and r.ownerId == uid)
      .where(r => r.status == "draft")
      .updateOne(r => { status = "published", version = r.version + 1 })?
  rpc deleteNote(noteId: Nat) -> Nat!:
    requires auth(uid)
    return await db.notes.where(r => r.id == noteId and r.ownerId == uid).delete()?
  rpc seedBook(bookId: String, title: String, stock: Nat) -> VaultDb.books!:
    requires auth, 1 <= bookId.length <= 64, 1 <= title.length <= 200, stock <= 10000
    return await db.books.insert(id = bookId, title = title, stock = stock)?
  rpc orderBook(bookId: String, qty: Nat) -> VaultDb.books?!:
    requires auth, 1 <= qty <= 50
    ensures result.id == bookId, result.stock <= 10000
    return await db.books.where(r => r.id == bookId and r.stock >= qty).updateOne(r => { stock = r.stock - qty })?
  rpc restockBook(bookId: String, qty: Nat) -> VaultDb.books?!:
    requires auth, 1 <= qty <= 50
    return await db.books.where(r => r.id == bookId and r.stock + qty <= 10000).updateOne({ stock += qty })?
  rpc atomicOrderBook(bookId: String, qty: Nat) -> VaultDb.books?!:
    requires auth, 1 <= qty <= 50
    return await db.books.where(r => r.id == bookId and r.stock >= qty).updateOne({ stock -= qty })?
component VaultClient:
  session user
  query myNotes = VaultApi.listMyNotes() if user.isSome
  state lastNoteId : Nat = 0
  state lastBody   : String = "init"
  state statusMsg  : String = ""
  invariant bodyNonEmpty: 1 <= lastBody.length <= 2000
  action saveNew(noteId: Nat, text: String):
    if user.isSome and 1 <= text.length <= 2000:
      let created = await VaultApi.createNote(noteId, text) catch:
        case .invalidUser: statusMsg = "Invalid user"; return
        case .failed(e):   statusMsg = e; return
      lastNoteId = created.id
      lastBody = created.body
      statusMsg = "Saved"
  view: <div><p>{statusMsg}</p><p>{lastBody}</p></div>

fullstack VaultApp:
  server VaultApi
  client VaultClient
  title "Vault"

/-! ## Negative Compile-Time Verification Tests -/
bad_db1 "Database read policy `VaultDb.notes.read` failed in `leakNote → VaultDb.notes.findOne`:\n  • must prove: some ownerId = ctx.userId" VaultDb leakNote(noteId: Nat) -> VaultDb.notes?! : return await db.notes.where(r => r.id == noteId).findOne()?
bad_db "Database read policy `VaultDb.notes.read` failed in `dumpAll → VaultDb.notes.select`:\n  • must prove: some ownerId = ctx.userId" VaultDb : rpc dumpAll() -> VaultDb.notes[]!: return await db.notes.select()?
bad_db1 "Database delete policy `VaultDb.notes.delete` failed in `nukeNote → VaultDb.notes.delete`:\n  • must prove: some ownerId = ctx.userId" VaultDb nukeNote(noteId: Nat) -> Nat! : return await db.notes.where(r => r.id == noteId).delete()?
bad_db_auth "Database update policy `VaultDb.notes.update` failed in `hijackEdit → VaultDb.notes.updateOne`:\n  • must prove: some ownerId = ctx.userId\n\nHint: Ensure `.where(r => ...)` implies `some(row.ownerId) == ctx.userId`.\n---\nerror: Database post-update policy `VaultDb.notes.update` (anti-hijack) failed in `hijackEdit → VaultDb.notes.updateOne`:\n  • must prove: some ownerId = ctx.userId" VaultDb hijackEdit(noteId: Nat, body: String) -> VaultDb.notes?! || 1 <= body.length <= 2000 : return await db.notes.where(r => r.id == noteId).updateOne(r => { body = body, version = r.version + 1 })?
bad_db_auth "Database insert policy `VaultDb.notes.insert` failed in `spoofInsert → VaultDb.notes.insert`:\n  • must prove: some \"victim\" = ctx.userId" VaultDb spoofInsert(noteId: Nat, body: String) -> VaultDb.notes! || 1 <= body.length <= 2000 : return await db.notes.insert(id = noteId, ownerId = "victim", body = body, version = 0, status = "draft")?
bad_db1 "cannot update `immutable` column `VaultDb.notes.ownerId` in `stealOwner`" VaultDb stealOwner(noteId: Nat) -> VaultDb.notes?! : return await db.notes.where(r => r.id == noteId and r.ownerId == ctx.userId.getD("")).updateOne(r => { ownerId = "attacker" })?
bad_db_auth "Database table constraint `VaultDb.notes.RowInv` failed in `emptyNote → VaultDb.notes.insert`" VaultDb emptyNote(noteId: Nat) -> VaultDb.notes! : if not (1 <= uid.length <= 64): return fail(.badUser) || return await db.notes.insert(id = noteId, ownerId = uid, body = "", version = 0, status = "draft")?
bad_db1 "Database transition/monotonicity invariant `VaultDb.notes.TransInv` failed in `downgradeVersion → VaultDb.notes.updateOne`:\n  • must prove: version - 1 >= version" VaultDb downgradeVersion(noteId: Nat) -> VaultDb.notes?! : return await db.notes.where(r => r.id == noteId and r.ownerId == ctx.userId.getD("") and r.version >= 1).updateOne(r => { version = r.version - 1 })?
bad_db1 "Database transition/monotonicity invariant `VaultDb.notes.TransInv` failed in `skipPublish → VaultDb.notes.updateOne`:\n  • must prove: version >= version and ((\"archived\" = \"draft\" or \"archived\" = \"published\") or \"draft\" = \"published\")" VaultDb skipPublish(noteId: Nat) -> VaultDb.notes?! : return await db.notes.where(r => r.id == noteId and r.ownerId == ctx.userId.getD("") and r.status == "draft").updateOne(r => { status = "archived" })?
bad_db1 "Database table constraint `VaultDb.books.RowInv` failed in `restockOverflow → VaultDb.books.updateOne`:\n  • must prove: stock + 5 <= 10000" VaultDb restockOverflow(bookId: String) -> VaultDb.books?! : return await db.books.where(r => r.id == bookId).updateOne(r => { stock = r.stock + 5 })?
bad_comp_sess "RPC `VaultApi.createNote` precondition `1 <= body.length <= 2000` could not be proved here:\n  • must satisfy:  1 <= \"\".length and \"\".length <= 2000" BadClientParam : if user.isSome: let _ = await VaultApi.createNote(1, "") catch: case _: return
bad_comp_query "reactive `query bad` cannot call mutating server RPC `VaultApi.deleteNote`" BadClientQueryMut bad = VaultApi.deleteNote(1) if user.isSome

/-! ## Extended Verified Database Layer: Richer SQL, FK Joins, Transactions & Migrations -/
database ShopDb:
  url secret("QED_TEST_SHOP_URL")
  dev local
  table authors:
    id   : String primaryKey where 1 <= id.length <= 64
    name : String             where 1 <= name.length <= 120
    policy read requires true
    policy write requires ctx.userId != none
  table items:
    id       : String primaryKey where 1 <= id.length <= 64
    authorId : String references authors(id)
    ownerId  : String immutable   where 1 <= ownerId.length <= 64
    title    : String             where 1 <= title.length <= 200
    price    : Nat                where price <= 100000
    policy read, write requires some(row.ownerId) == ctx.userId
    index (ownerId, price)
  table privateProfiles:
    id      : String primaryKey where 1 <= id.length <= 64
    ownerId : String immutable   where 1 <= ownerId.length <= 64
    bio     : String             where 1 <= bio.length <= 500
    policy read, write requires some(row.ownerId) == ctx.userId
  table secretLogs:
    id        : String primaryKey where 1 <= id.length <= 64
    profileId : String references privateProfiles(id)
    ownerId   : String immutable   where 1 <= ownerId.length <= 64
    msg       : String             where 1 <= msg.length <= 200
    policy read, write requires some(row.ownerId) == ctx.userId

def mkMigrationFixture (tblName : Qed.Server.Db.SqlIdent) (extraV1Cols : List Qed.Server.Db.ColumnSchema := []) (unsafeColName : Qed.Server.Db.SqlIdent := ⟨"code", by decide⟩) :
    Qed.Server.Db.TableSchema × Qed.Server.Db.TableSchema × Qed.Server.Db.ColumnSchema :=
  let baseCols := { name := ⟨"id", by decide⟩, colType := .text, isPrimaryKey := true : Qed.Server.Db.ColumnSchema } :: extraV1Cols
  ({ name := tblName, columns := baseCols, indexes := [] },
   { name := tblName, indexes := [Qed.Server.Db.IndexSchema.ofCols [⟨"views", by decide⟩]], columns := baseCols ++ [{ name := ⟨"notes", by decide⟩, colType := .text, nullable := true }, { name := ⟨"views", by decide⟩, colType := .int, nullable := false, checkSql? := some "\"views\" >= 0" }] },
   { name := unsafeColName, colType := .text, nullable := false, checkSql? := some s!"LENGTH(\"{unsafeColName.raw}\") >= 4" })
server ShopApi:
  use db : ShopDb
  state txOps : Nat = 0
  invariant txOpsNonNeg: txOps >= 0
  rpc searchItems(pfx: String, sub: String, pageOffset: Nat) -> ShopDb.items[]!:
    requires auth(uid)
    return await db.items
      .where(r => r.ownerId == uid and r.title.startsWith(pfx) and r.title.contains(sub))
      .orderBy("-price").limit(20).offset(pageOffset)
      .select()?
  rpc filterByIds(ids: String[]) -> ShopDb.items[]!:
    requires auth(uid)
    return await db.items.where(r => r.ownerId == uid and ids.contains(r.id)).orderBy("id").limit(50).offset(0).select()?
  rpc totalInventoryValue() -> Nat!:
    requires auth(uid)
    return await db.items.where(r => r.ownerId == uid).sum("price")?
  rpc cheapestPrice() -> Nat?!:
    requires auth(uid)
    return await db.items.where(r => r.ownerId == uid).min("price")?
  rpc highestPrice() -> Nat?!:
    requires auth(uid)
    return await db.items.where(r => r.ownerId == uid).max("price")?
  rpc itemsWithAuthors() -> (ShopDb.items, ShopDb.authors)[]!:
    requires auth(uid)
    return await db.items.where(r => r.ownerId == uid).join(authors).orderBy("-price").limit(25).offset(0).select()?
  rpc topItemWithAuthor() -> (ShopDb.items, ShopDb.authors)?!:
    requires auth(uid)
    return await db.items.where(r => r.ownerId == uid).join(authors).orderBy("-price").findOne()?
  rpc countItemsByAuthor() -> (String, Nat)[]!:
    requires auth(uid)
    return await db.items.where(r => r.ownerId == uid).groupBy("authorId").orderBy("-count").limit(10).count()?
  rpc sumPriceByAuthor() -> (String, Nat)[]!:
    requires auth(uid)
    return await db.items.where(r => r.ownerId == uid).groupBy("authorId").orderBy("-sum").sum("price")?
  rpc minPriceByAuthor() -> (String, Nat)[]!:
    requires auth(uid)
    return await db.items.where(r => r.ownerId == uid).groupBy("authorId").orderBy("authorId").min("price")?
  rpc maxPriceByAuthor() -> (String, Nat)[]!:
    requires auth(uid)
    return await db.items.where(r => r.ownerId == uid).groupBy("authorId").orderBy("authorId").max("price")?
  rpc countByOwnerAndAuthor() -> (String, String, Nat)[]!:
    requires auth(uid)
    return await db.items.where(r => r.ownerId == uid).groupBy(["ownerId", "authorId"]).orderBy("authorId").count()?
  rpc logsWithProfiles() -> (ShopDb.secretLogs, ShopDb.privateProfiles)[]!:
    requires auth(uid)
    return await db.secretLogs.where(r => r.ownerId == uid).join(privateProfiles, p => p.ownerId == uid).select()?
  rpc addItem(iid: String, aid: String, title: String, price: Nat) -> ShopDb.items!:
    requires auth(uid), 1 <= iid.length <= 64, 1 <= aid.length <= 64, 1 <= title.length <= 200, price <= 100000
    if not (1 <= uid.length <= 64): return fail(.badUser)
    return await db.items.insert(id = iid, authorId = aid, ownerId = uid, title = title, price = price)?
  rpc createAuthorAndItem(aid: String, aname: String, iid: String, title: String, price: Nat) -> ShopDb.items!:
    requires auth(uid), 1 <= aid.length <= 64, 1 <= aname.length <= 120, 1 <= iid.length <= 64, 1 <= title.length <= 200, price <= 100000
    ensures result.id == iid, result.price == price
    if not (1 <= uid.length <= 64): return fail(.badUser)
    db.transaction: let _a = await db.authors.insert(id = aid, name = aname)?; let created = await db.items.insert(id = iid, authorId = aid, ownerId = uid, title = title, price = price)?; atomic: txOps += 1; return created
  rpc createPairDotSyntax(aid: String, aname: String, iid: String, title: String, price: Nat) -> ShopDb.items!:
    requires auth(uid), 1 <= aid.length <= 64, 1 <= aname.length <= 120, 1 <= iid.length <= 64, 1 <= title.length <= 200, price <= 100000
    ensures result.id == iid
    if not (1 <= uid.length <= 64): return fail(.badUser)
    db.transaction:
      let _a = await db.authors.insert(id = aid, name = aname)?
      if price == 99999: return fail(.aborted)
      let created = await db.items.insert(id = iid, authorId = aid, ownerId = uid, title = title, price = price)?
      return created
  rpc insertAuthorOrIgnore(aid: String, aname: String) -> ShopDb.authors?!:
    requires auth, 1 <= aid.length <= 64, 1 <= aname.length <= 120
    return await db.authors.insertOrIgnore(id = aid, name = aname)?
  rpc abortedDupAuthorTx(aid: String) -> Bool!:
    requires auth, 1 <= aid.length <= 64
    db.transaction:
      let _ = await db.authors.insert(id = aid, name = "dup-pk-error")
        catch _e: ShopDb.authors.mk(aid, "fallback")
      return true
  rpc txInsertAuthorOrIgnore(aid: String, aname: String) -> ShopDb.authors?!:
    requires auth, 1 <= aid.length <= 64, 1 <= aname.length <= 120
    db.transaction:
      return await db.authors.insertOrIgnore(id = aid, name = aname)?
bad_db "Database read policy `ShopDb.items.read` failed in `leakSum → ShopDb.items.sum`:\n  • must prove: some ownerId = ctx.userId" ShopDb : rpc leakSum() -> Nat!: return await db.items.sum("price")?
bad_db_auth "Database read policy `ShopDb.privateProfiles.read` (joined table) failed in `leakProfileJoin → ShopDb.secretLogs.select`:\n  • must prove: some ownerId = ctx.userId" ShopDb leakProfileJoin() -> (ShopDb.secretLogs, ShopDb.privateProfiles)[]! : return await db.secretLogs.where(r => r.ownerId == uid).join(privateProfiles).select()?
bad_db_auth "Database insert policy `ShopDb.items.insert` failed in `badTxInsert → ShopDb.items.insert`:\n  • must prove: some \"victim\" = ctx.userId" ShopDb badTxInsert(aid: String, iid: String) -> ShopDb.items! || 1 <= aid.length <= 64, 1 <= iid.length <= 64 : db.transaction: return await db.items.insert(id = iid, authorId = aid, ownerId = "victim", title = "oops", price = 10)?
bad_db_auth "`.join(...)` is a chain modifier; follow it with `.select()` or `.findOne()`" ShopDb rejectTerminalJoin() -> (ShopDb.items, ShopDb.authors)[]! : return await db.items.where(r => r.ownerId == uid).join(authors)?

/-! ## Verified Pure Codecs (`field` + `fn` + `invariant`) & `Field`/`Ensured` DB Fact Harvesting -/
schema SecretNoteInput:
  body : String where 1 <= body.utf8ByteSize <= 200
schema PlainNoteInput:
  body : String where 1 <= body.length <= 2000
database CipherDb:
  url secret("QED_TEST_CIPHER_URL")
  dev local
  table sealedNotes:
    id         : Nat    primaryKey
    ownerId    : String immutable where 1 <= ownerId.length <= 64
    ciphertext : String           where 40 <= ciphertext.length <= 304
    policy read, write requires some(row.ownerId) == ctx.userId

field SealedBytes  : Bytes  where bs => 29 <= bs.size <= 228
field SealedCipher : String where s  => 40 <= s.length <= 304
field WiderCipher  : String where s  => 40 <= s.length <= 368
field SmallCipher  : String where s  => 40 <= s.length <= 100

fn encodeBase64Bounds(bs: SealedBytes) -> SealedCipher:
  return Qed.Base64.encode(bs)

fn decodeBase64Bounds(s: String) -> Except String SealedBytes:
  example roundtrip(bs: SealedBytes): decodeBase64Bounds(encodeBase64Bounds(bs)) == .ok(bs)
  return SealedBytes.parse(Qed.Base64.decode(s)?)

invariant base64BoundsRoundtrip:
  all bs : SealedBytes: decodeBase64Bounds(encodeBase64Bounds(bs)) == .ok(bs)

fn sealPrefixBytes(input: SecretNoteInput) -> SealedBytes:
  return SealedBytes.make(ByteArray.mk(Array.replicate(28, 0) ++ input.body.toUTF8.data), qedRaw%(by
    have hpt : 1 ≤ input.body.val.utf8ByteSize ∧ input.body.val.utf8ByteSize ≤ 200 := input.body.ok
    have hsz := Qed.toUTF8_size input.body.val
    show 29 ≤ (Array.replicate 28 (0 : UInt8) ++ input.body.val.toUTF8.data).size ∧ (Array.replicate 28 (0 : UInt8) ++ input.body.val.toUTF8.data).size ≤ 228
    rw [Array.size_append, Array.size_replicate]; simp only [ByteArray.size] at hsz; omega))

fn unsealPrefixBytes(ct: ByteArray) -> Except String SecretNoteInput:
  if ct.size < 28: return .error("short")
  let pt = ByteArray.mk(ct.data.extract(28, ct.data.size))
  let s = String.fromUTF8?(pt)?
  let body = SecretNoteInput.parse({ body = s })?
  return .ok(body)

fn encodeSealedNote(input: SecretNoteInput) -> SealedCipher:
  return encodeBase64Bounds(sealPrefixBytes(input))

fn decodeSealedNote(ct: String) -> Except String SecretNoteInput:
  let raw = decodeBase64Bounds(ct)?
  return unsealPrefixBytes(raw)

fn encodeWiderCipher(input: SecretNoteInput) -> WiderCipher:
  return encodeSealedNote(input).val

invariant sealedNoteRoundtrip:
  all input : SecretNoteInput: decodeSealedNote(encodeSealedNote(input)) == .ok(input)
  prove:
    intro input
    simp only [decodeSealedNote, encodeSealedNote, base64BoundsRoundtrip, Qed.Lang.qedUnwrapExc_ok,
      unsealPrefixBytes, sealPrefixBytes, Qed.Field.toUTF8]
    have hlt : ¬ (Array.replicate 28 (0 : UInt8) ++ input.body.val.toUTF8.data).size < 28 := by
      rw [Array.size_append, Array.size_replicate]; omega
    have hExt : ByteArray.mk ((Array.replicate 28 (0 : UInt8) ++ input.body.val.toUTF8.data).extract 28
        (Array.replicate 28 (0 : UInt8) ++ input.body.val.toUTF8.data).size) = input.body.val.toUTF8 := by
      cases input.body.val.toUTF8 with | mk data =>
      congr 1; apply Array.ext
      · simp [Array.size_append, Array.size_replicate]
      · intro i _ _; rw [Array.getElem_extract, Array.getElem_append_right]
        · simp [Array.size_replicate]
        · rw [Array.size_replicate]; omega
    simp only [ByteArray.size, Qed.Lang.QedVal.val_id, hlt, hExt, Qed.fromUTF8?_toUTF8,
      Qed.Lang.qedUnwrapExc_some, SecretNoteInput.parse, Qed.Codec.run_refine_text]
    cases input; rfl

server CipherApi:
  use db : CipherDb
  use vdb : VaultDb
  rpc saveSealed(noteId: Nat, input: SecretNoteInput) -> CipherDb.sealedNotes!:
    requires auth(uid)
    if not (1 <= uid.length <= 64): return fail(.invalidUser)
    return await db.sealedNotes.insert(id = noteId, ownerId = uid, ciphertext = encodeSealedNote(input))?
  rpc editSealed(noteId: Nat, input: SecretNoteInput) -> CipherDb.sealedNotes?!:
    requires auth(uid)
    return await db.sealedNotes.where(r => r.id == noteId and r.ownerId == uid).updateOne(r => { ciphertext = encodeSealedNote(input) })?
  rpc savePlainFromSchema(noteId: Nat, input: PlainNoteInput) -> VaultDb.notes!:
    requires auth(uid)
    if not (1 <= uid.length <= 64): return fail(.invalidUser)
    return await vdb.notes.insert(id = noteId, ownerId = uid, body = input.body, version = 0, status = "draft")?

bad_db_auth "Database table constraint `CipherDb.sealedNotes.RowInv` failed in `driftInsert → CipherDb.sealedNotes.insert`" CipherDb driftInsert(noteId: Nat, input: SecretNoteInput) -> CipherDb.sealedNotes! : if not (1 <= uid.length <= 64): return fail(.invalidUser) || return await db.sealedNotes.insert(id = noteId, ownerId = uid, ciphertext = encodeWiderCipher(input))?

/-! ## Pure `field`/`fn` Codecs, Built-in `encrypted(...)` DB Columns & `{field}` View Rendering -/
field BoundedDollars : Nat where dollars => dollars <= 10000
field BoundedCents   : Nat where cents   => cents <= 1000000

fn dollarsToCents(d: BoundedDollars) -> BoundedCents:
  return d * 100

fn centsToDollars(c: Nat) -> Except String BoundedDollars:
  example roundtrip(d: BoundedDollars): centsToDollars(dollarsToCents(d)) == .ok(d)
  if c % 100 == 0: return BoundedDollars.parse(c / 100)
  return .error("must be whole dollars")

invariant dollarsCentsRoundtrip:
  all d : BoundedDollars: centsToDollars(dollarsToCents(d)) == .ok(d)

structure TestAeadSpec where
  sealBytes   : (pt : ByteArray) → Ensured ByteArray (fun ct => ct.size = pt.size + 28)
  unsealBytes : ByteArray → Except String ByteArray
  roundtrip   : ∀ pt, unsealBytes (sealBytes pt).val = .ok pt

fn sealNoteWith(cipher: TestAeadSpec, input: SecretNoteInput) -> SealedCipher:
  return Qed.Base64.encode(cipher.sealBytes(input.body.toUTF8))

fn unsealNoteWith(cipher: TestAeadSpec, ct: String) -> Except String SecretNoteInput:
  let raw = Qed.Base64.decode(ct)?
  let pt  = cipher.unsealBytes(raw)?
  return .ok(SecretNoteInput.parse({ body = String.fromUTF8?(pt)? })?)

invariant noteCipherRoundtrip:
  all cipher : TestAeadSpec, input : SecretNoteInput:
    unsealNoteWith(cipher, sealNoteWith(cipher, input)) == .ok(input)
  prove:
    intro cipher input
    simp only [unsealNoteWith, sealNoteWith, Qed.Base64.decode_encode, Qed.Lang.qedUnwrapExc_ok,
      cipher.roundtrip, Qed.Field.toUTF8, Qed.fromUTF8?_toUTF8, Qed.Lang.qedUnwrapExc_some,
      SecretNoteInput.parse, Qed.Codec.run_refine_text]
    cases input; rfl

set_option linter.unusedVariables false in
expect_err "Field constraint `40 <= (Base64.encode bs).length and (Base64.encode bs).length <= 100` failed" in
fn driftBase64Encode(bs: SealedBytes) -> SmallCipher:
  return Qed.Base64.encode(bs)

database EncVaultDb:
  url secret("QED_TEST_ENC_VAULT_URL")
  dev local
  table entries:
    id      : Nat    primaryKey
    ownerId : String immutable where 1 <= ownerId.length <= 64
    body    : encrypted(String, key = env("QED_TEST_ENC_KEY", "qed-test-enc-key")) where 1 <= body.utf8ByteSize <= 200
    note    : encrypted(String, key = env("QED_TEST_ENC_KEY", "qed-test-enc-key")) where 1 <= note.length <= 200
    raw     : encrypted(Bytes,  key = env("QED_TEST_ENC_KEY", "qed-test-enc-key"))?
    policy read, write requires some(row.ownerId) == ctx.userId

server EncVaultApi:
  use db : EncVaultDb
  rpc save(noteId: Nat, input: SecretNoteInput, rawOpt: Bytes?) -> EncVaultDb.entries!:
    requires auth(uid)
    ensures result.id == noteId
    if not (1 <= uid.length <= 64): return fail(.invalidUser)
    return await db.entries.insert(id = noteId, ownerId = uid, body = input.body, note = "ok", raw = rawOpt)?
  rpc edit(noteId: Nat, input: SecretNoteInput) -> EncVaultDb.entries?!:
    requires auth(uid)
    ensures result.id == noteId
    return await db.entries.where(r => r.id == noteId and r.ownerId == uid).updateOne(r => { body = input.body })?
  rpc scaleId(noteId: Nat) -> EncVaultDb.entries?!:
    requires auth(uid)
    return await db.entries.where(r => r.id == noteId and r.ownerId == uid).updateOne({ note = "scaled", })?
  rpc get(noteId: Nat) -> EncVaultDb.entries?!:
    requires auth(uid)
    ensures result.id == noteId
    return await db.entries.where(r => r.id == noteId and r.ownerId == uid).findOne()?
  rpc list() -> EncVaultDb.entries[]!:
    requires auth(uid)
    return await db.entries.where(r => r.ownerId == uid).orderBy("id").select()?
  rpc listFiltered(exactId: Nat?, minId: Nat?) -> EncVaultDb.entries[]!:
    requires auth(uid)
    return await db.entries.where(r => r.ownerId == uid and (if let some(id) = exactId: r.id == id elif let some(lo) = minId: r.id >= lo else: true)).orderBy("id").select()?

component FieldRenderCheck:
  state items : SecretNoteInput[] = []
  view: <ul>{for item in items: <li key={item.body}><span>{item.body}</span></li>}</ul>

bad_db1 "cannot reference encrypted column `entries.body` inside SQL `where`" EncVaultDb badWhere(q: String) -> EncVaultDb.entries[]! : return await db.entries.where(r => r.ownerId == ctx.userId.getD("") and r.body == q).select()?
bad_db1 "cannot `orderBy` encrypted column `entries.body`" EncVaultDb badOrder(x: Nat) -> EncVaultDb.entries[]! : return await db.entries.where(r => r.ownerId == ctx.userId.getD("")).orderBy("body").select()?
bad_db1 "cannot compute SQL aggregate on encrypted column `entries.body`" EncVaultDb badAgg(x: Nat) -> String?! : return await db.entries.where(r => r.ownerId == ctx.userId.getD("")).min("body")?
bad_db1 "cannot update encrypted column `EncVaultDb.entries.body` using a row-dependent SQL expression" EncVaultDb badSet(x: Nat) -> EncVaultDb.entries?! : return await db.entries.where(r => r.id == x and r.ownerId == ctx.userId.getD("")).updateOne(r => { body = r.body })?
bad_db_tbl "cannot index encrypted column `bad.body`" BadEncIndexDb bad : id : Nat primaryKey || body : encrypted(String, key = secret("K")) || index (body)
bad_db_tbl "encrypted column `bad.body` cannot be `unique`" BadEncUniqueDb bad : id : Nat primaryKey || body : encrypted(String, key = secret("K")) unique

/-! ## Track 3 & 4: Unit `enum`, `onDelete`, `backfill`, `upsert`, Table Invariants & `Str.*` Bounds -/
enum DeployStage:
  queued
  building   = "in-progress"
  live
  failed

field ServiceSlug : String where s => 1 <= s.length <= 32
field ServicePort : Nat where p => 1 <= p <= 65535

database RoadmapDb:
  local
  table orgs:
    id   : String primaryKey where 1 <= id.length <= 64
    name : String where 1 <= name.length <= 120
    policy read, write requires true
  table projects:
    id      : String primaryKey where 1 <= id.length <= 64
    orgId   : String references orgs(id) onDelete cascade
    ownerId : String where 1 <= ownerId.length <= 128
    stage   : DeployStage
    note    : String?
    policy read, write requires some(row.ownerId) == ctx.userId
    invariant stageOrder: transition row.stage: .queued -> .building -> .live, .building -> .failed
  table audits:
    id        : String primaryKey where 1 <= id.length <= 64
    projectId : String? references projects(id) onDelete setNull
    orgId     : String references orgs(id) onDelete restrict
    day       : Date?
    policy read, write requires true
  table services:
    slug    : ServiceSlug primaryKey
    port    : ServicePort
    altPort : ServicePort?
    policy read, write requires true
  table scaling:
    id           : String primaryKey where 1 <= id.length <= 64
    plan         : String
    minInstances : Nat
    maxInstances : Nat
    policy read, write requires true
    invariant freeScaling:
      minInstances <= maxInstances,
      (plan == "pro" or plan == "enterprise") or (minInstances == 0 and maxInstances <= 1)
  table slots:
    id      : String primaryKey where 1 <= id.length <= 64
    ownerId : String immutable   where 1 <= ownerId.length <= 64
    label   : String             where 1 <= label.length <= 64
    tag     : String             where tag.length <= 16
    code    : String             where code.length <= 32
    policy read, write requires some(ownerId) == ctx.userId
  backfill projects set { note = "migrated" } where r => r.note == none

server RoadmapApi:
  use db : RoadmapDb
  rpc createAndUpsert(orgId: String, projId: String, stg: DeployStage) -> RoadmapDb.projects!:
    requires auth(uid), 1 <= orgId.length <= 64, 1 <= projId.length <= 64, stg == .queued
    let _o = await db.orgs.upsert(on = "id", id = orgId, name = "Acme")?
    return await db.projects.where(r => r.ownerId == uid and r.stage == .queued).upsert(on = ["id"], id = projId, orgId = orgId, ownerId = uid, stage = .queued, note = some("ok"))?
  rpc listLive() -> RoadmapDb.projects[]!:
    requires auth(uid)
    return await db.projects.where(r => r.ownerId == uid and r.stage == .live).select()?
  rpc advanceToBuilding(projId: String) -> RoadmapDb.projects?!:
    requires auth(uid)
    return await db.projects.where(r => r.id == projId and r.ownerId == uid and r.stage == .queued).updateOne({ stage = .building })?
  rpc registerService(rawSlug: String, rawPort: Nat) -> RoadmapDb.services!:
    let s = ServiceSlug.parse(rawSlug)?
    let p = ServicePort.parse(rawPort)?
    return await db.services.insert(slug = s, port = p, altPort = some(ServicePort.make(8443)))?
  rpc registerDefaultService() -> RoadmapDb.services!:
    return await db.services.insert(slug = "api", port = 8080)?
  rpc idempotentOrg(orgId: String, name: String) -> RoadmapDb.orgs?!:
    requires 1 <= orgId.length <= 64, 1 <= name.length <= 64
    return await db.orgs.insertOrIgnore(id = orgId, name = name)?
  rpc insertOrg(orgId: String, name: String) -> RoadmapDb.orgs!:
    requires 1 <= orgId.length <= 64, 1 <= name.length <= 120
    return await db.orgs.insert(id = orgId, name = name)?
  rpc getOrg(orgId: String) -> RoadmapDb.orgs?!:
    return await db.orgs.where(r => r.id == orgId).findOne()?
  rpc abortTxInsertOrg(orgId: String, name: String) -> Bool!:
    requires 1 <= orgId.length <= 64, 1 <= name.length <= 120
    db.transaction:
      let _ = await db.orgs.insert(id = orgId, name = name)?
      return fail(.aborted)
  rpc insertProject(projId: String, orgId: String) -> RoadmapDb.projects!:
    requires auth(uid), 1 <= projId.length <= 64, 1 <= orgId.length <= 64, 1 <= uid.length <= 128
    return await db.projects.insert(id = projId, orgId = orgId, ownerId = uid, stage = .queued, note = none)?
  rpc getProject(projId: String) -> RoadmapDb.projects?!:
    requires auth(uid)
    return await db.projects.where(r => r.id == projId and r.ownerId == uid).findOne()?
  rpc upsertBuilding(projId: String, orgId: String, note: String?) -> RoadmapDb.projects!:
    requires auth(uid), 1 <= projId.length <= 64, 1 <= orgId.length <= 64, 1 <= uid.length <= 128
    return await db.projects.where(r => r.ownerId == uid and r.stage == .queued).upsert(on = ["id"], id = projId, orgId = orgId, ownerId = uid, stage = .building, note = note)?
  rpc promoteToLive(projId: String) -> RoadmapDb.projects?!:
    requires auth(uid)
    return await db.projects.where(r => r.id == projId and r.ownerId == uid and r.stage == .building).updateOne({ stage = .live })?
  rpc countLive() -> Nat!:
    requires auth(uid)
    return await db.projects.where(r => r.ownerId == uid and r.stage == .live).count()?
  rpc deleteProject(projId: String) -> Nat!:
    requires auth(uid)
    return await db.projects.where(r => r.id == projId and r.ownerId == uid).delete()?
  rpc insertScaling(id: String, minI: Nat, maxI: Nat) -> RoadmapDb.scaling!:
    requires 1 <= id.length <= 64, minI <= maxI
    return await db.scaling.insert(id = id, plan = "pro", minInstances = minI, maxInstances = maxI)?
  rpc bumpScalingMax(id: String, delta: Nat) -> RoadmapDb.scaling?!:
    return await db.scaling.where(r => r.id == id and r.plan == "pro").updateOne({ maxInstances += delta })?
  rpc decScalingMax(id: String, delta: Nat) -> RoadmapDb.scaling?!:
    return await db.scaling.where(r => r.id == id and r.plan == "pro" and r.maxInstances >= r.minInstances + delta).updateOne({ maxInstances -= delta })?
  rpc findByTrimmedOwner(rawOwner: String) -> RoadmapDb.projects[]!:
    let clean = Qed.Str.truncate(Qed.Str.toLower(Qed.Str.trim(rawOwner)), 64)
    if some(clean) != ctx.userId: return fail(.forbidden)
    return await db.projects.where(r => r.ownerId == clean).select()?
  fn allocSlot(rawId: String, rawLabel: String, rawTag: String, rawCode: String) -> RoadmapDb.slots!:
    requires auth(uid), 1 <= uid.length <= 64, 1 <= rawId.length, 1 <= rawLabel.length, rawCode.length <= 32
    return await db.slots.insert(id = Qed.Str.truncate(rawId, 64), ownerId = uid, label = Qed.Str.truncate(rawLabel, 64), tag = Qed.Str.take(rawTag, 16), code = Qed.Str.toLower(Qed.Str.trim(rawCode)))?
  fn relabelSlot(slotId: String, rawLabel: String, rawTag: String) -> RoadmapDb.slots?!:
    requires auth(uid), 1 <= rawLabel.length
    return await db.slots.where(r => r.id == slotId and r.ownerId == uid).updateOne({ label = Qed.Str.truncate(rawLabel, 64), tag = Qed.Str.take(rawTag, 16) })?

bad_db "Database table constraint `RoadmapDb.scaling.RowInv` failed in `badFreeWarm → RoadmapDb.scaling.insert`" RoadmapDb :
  rpc badFreeWarm(appId: String) -> RoadmapDb.scaling!:
    requires 1 <= appId.length <= 64
    return await db.scaling.insert(id = appId, plan = "free", minInstances = 1, maxInstances = 1)?
bad_db_auth "Nat non-underflow for `books.stock -= ...`" VaultDb badAtomicDec(bookId: String, qty: Nat) -> VaultDb.books?! || 1 <= qty <= 50 : return await db.books.where(r => r.id == bookId).updateOne({ stock -= qty })?
bad_db_auth "Database upsert conflict update policy `RoadmapDb.projects.update` failed in `badUpsert → RoadmapDb.projects.upsert`" RoadmapDb badUpsert(orgId: String, projId: String) -> RoadmapDb.projects! || 1 <= orgId.length <= 64, 1 <= projId.length <= 64 : return await db.projects.upsert(on = "id", id = projId, orgId = orgId, ownerId = uid, stage = .queued, note = none)?
bad_db_def "`onDelete setNull` on `bad.orgId` requires a nullable column (`T?`)" BadSetNullDb :
  table orgs:
    id : String primaryKey
  || table bad:
      id    : String primaryKey
      orgId : String references orgs(id) onDelete setNull

/-! ## Item 6: Encrypted Column Projections (`Meta`, `selectMeta`, `.columns(...)`) & `prevKeys` Rotation -/
database RotatingVaultDb:
  local
  table entries:
    id      : Nat primaryKey immutable
    ownerId : String immutable where 1 <= ownerId.length <= 128
    label   : String where 1 <= label.length <= 120
    secret  : encrypted(String, key = secret("VAULT_PRIMARY_KEY"), prevKeys = [secret("VAULT_PREV_KEY"), secret("VAULT_LEGACY_KEY")]) where 1 <= secret.length <= 512
    policy read, write requires some(row.ownerId) == ctx.userId
server RotatingVaultApi:
  use db : RotatingVaultDb
  rpc save(id: Nat, label: String, secret: String) -> RotatingVaultDb.entries!:
    requires auth(uid), 1 <= uid.length <= 128, 1 <= label.length <= 120, 1 <= secret.length <= 512
    return await db.entries.insert(id = id, ownerId = uid, label = label, secret = secret)?
  rpc get(id: Nat) -> RotatingVaultDb.entries?!:
    requires auth(uid)
    return await db.entries.where(r => r.id == id and r.ownerId == uid).findOne()?
  rpc rotateValue(id: Nat, secret: String) -> RotatingVaultDb.entries?!:
    requires auth(uid), 1 <= secret.length <= 512
    return await db.entries.where(r => r.id == id and r.ownerId == uid).updateOne({ secret = secret })?
  rpc listMeta() -> RotatingVaultDb.entries.Meta[]!:
    requires auth(uid)
    return await db.entries.where(r => r.ownerId == uid).orderBy("id").selectMeta()?
  rpc getMeta(id: Nat) -> RotatingVaultDb.entries.Meta?!:
    requires auth(uid)
    return await db.entries.where(r => r.id == id and r.ownerId == uid).findOneMeta()?
  rpc listLabels() -> (Nat, String)[]!:
    requires auth(uid)
    return await db.entries.where(r => r.ownerId == uid).orderBy("id").columns(["id", "label"]).select()?
  rpc getLabel(id: Nat) -> String?!:
    requires auth(uid)
    return await db.entries.where(r => r.id == id and r.ownerId == uid).columns("label").findOne()?
bad_db_auth "read policy `RotatingVaultDb.entries.read`" RotatingVaultDb leakMeta() -> RotatingVaultDb.entries.Meta[]! : return await db.entries.selectMeta()?
bad_db_auth "unknown column `nope` on table `entries`" RotatingVaultDb badProjCol() -> String[]! : return await db.entries.where(r => r.ownerId == uid).columns(["nope"]).select()?

/-! ## Item 4: Cross-Table `any m in tbl:` RLS Policies & Queries -/
database MultiTenantDb:
  local
  table apps:
    id      : String primaryKey immutable where 1 <= id.length <= 64
    ownerId : String immutable where 1 <= ownerId.length <= 128
    orgId   : String?
    name    : String where 1 <= name.length <= 120
    policy read requires
      some(row.ownerId) == ctx.userId or
      (any m in app_members: m.appId == row.id and some(m.userId) == ctx.userId and m.status == "accepted") or
      (any om in org_members: some(om.orgId) == row.orgId and some(om.userId) == ctx.userId)
    policy insert requires some(row.ownerId) == ctx.userId
    policy update requires
      some(row.ownerId) == ctx.userId or
      (any m in app_members: m.appId == row.id and some(m.userId) == ctx.userId and m.status == "accepted" and m.role in ["owner", "admin"])
    policy delete requires some(row.ownerId) == ctx.userId
  table app_members:
    id     : String primaryKey immutable where 1 <= id.length <= 64
    appId  : String immutable references apps(id) onDelete cascade
    userId : String immutable where 1 <= userId.length <= 128
    role   : String where 1 <= role.length <= 32
    status : String where 1 <= status.length <= 32
    policy read, write requires ctx.userId != none
  table org_members:
    id     : String primaryKey immutable where 1 <= id.length <= 64
    orgId  : String immutable where 1 <= orgId.length <= 64
    userId : String immutable where 1 <= userId.length <= 128
    policy read, write requires ctx.userId != none
  table deployments:
    id      : String primaryKey immutable where 1 <= id.length <= 64
    appId   : String immutable references apps(id) onDelete cascade
    ownerId : String immutable where 1 <= ownerId.length <= 128
    label   : String where 1 <= label.length <= 120
    active  : Bool
    policy read requires
      some(row.ownerId) == ctx.userId or
      (any m in app_members: m.appId == row.appId and some(m.userId) == ctx.userId and m.status == "accepted") or
      (any a in apps: a.id == row.appId and (any om in org_members: some(om.orgId) == a.orgId and some(om.userId) == ctx.userId))
    policy insert requires
      some(row.ownerId) == ctx.userId or
      (any m in app_members: m.appId == row.appId and some(m.userId) == ctx.userId and m.status == "accepted" and m.role in ["owner", "admin"]) or
      (any a in apps: a.id == row.appId and (any om in org_members: some(om.orgId) == a.orgId and some(om.userId) == ctx.userId))
    policy update, delete requires
      some(row.ownerId) == ctx.userId or
      (any m in app_members: m.appId == row.appId and some(m.userId) == ctx.userId and m.status == "accepted" and m.role in ["owner", "admin"])
    example dep1: id = "d1", appId = "app1", ownerId = "alice", label = "v1", active = true
    example insert ownerCanInsertDep: user = "alice", row = dep1
    example insert adminCanInsertDep:
      user = "charlie"
      row = dep1
      db app_members = [{ id = "m1", appId = "app1", userId = "charlie", role = "admin", status = "accepted" }]
    rejects insert viewerCannotInsertDep:
      user = "dave"
      row = dep1
      db app_members = [MultiTenantDb.app_members.mk("m2", "app1", "dave", "viewer", "accepted")]
  table app_secrets:
    id      : String primaryKey immutable where 1 <= id.length <= 64
    appId   : String immutable references apps(id) onDelete cascade
    ownerId : String immutable where 1 <= ownerId.length <= 128
    secret  : encrypted(String, key = env("MT_SECRET_KEY", "mt-dev-secret-key-32")) where 1 <= secret.length <= 200
    policy read, insert, update, delete requires
      some(row.ownerId) == ctx.userId or
      (any m in app_members: m.appId == row.appId and some(m.userId) == ctx.userId and m.status == "accepted" and m.role in ["owner", "admin"])

server MultiTenantApi:
  use db : MultiTenantDb
  rpc createApp(id: String, name: String, orgId: String?) -> MultiTenantDb.apps!:
    requires auth(uid), 1 <= id.length <= 64, 1 <= name.length <= 120, 1 <= uid.length <= 128
    return await db.apps.insert(id = id, ownerId = uid, orgId = orgId, name = name)?
  rpc addMember(id: String, appId: String, userId: String, role: String, status: String) -> MultiTenantDb.app_members!:
    requires auth, 1 <= id.length <= 64, 1 <= userId.length <= 128, 1 <= role.length <= 32, 1 <= status.length <= 32
    return await db.app_members.insert(id = id, appId = appId, userId = userId, role = role, status = status)?
  rpc addOrgMember(id: String, orgId: String, userId: String) -> MultiTenantDb.org_members!:
    requires auth, 1 <= id.length <= 64, 1 <= orgId.length <= 64, 1 <= userId.length <= 128
    return await db.org_members.insert(id = id, orgId = orgId, userId = userId)?
  rpc listOwnedApps() -> MultiTenantDb.apps[]!:
    requires auth(uid)
    return await db.apps.where(r => r.ownerId == uid).orderBy("id").select()?
  rpc listAccessibleApps() -> MultiTenantDb.apps[]!:
    requires auth
    return await db.apps
      .where(r =>
        some(r.ownerId) == ctx.userId or
        (any m in app_members: m.appId == r.id and some(m.userId) == ctx.userId and m.status == "accepted") or
        (any om in org_members: some(om.orgId) == r.orgId and some(om.userId) == ctx.userId))
      .orderBy("id").select()?
  rpc listSharedApps() -> MultiTenantDb.apps[]!:
    requires auth
    return await db.apps.where(r => any m in app_members: m.appId == r.id and some(m.userId) == ctx.userId and m.status == "accepted").orderBy("id").select()?
  rpc renameAppAsAdmin(appId: String, newName: String) -> MultiTenantDb.apps?!:
    requires auth, 1 <= newName.length <= 120
    return await db.apps
      .where(r => r.id == appId and (any m in app_members: m.appId == r.id and some(m.userId) == ctx.userId and m.status == "accepted" and m.role in ["owner", "admin"]))
      .updateOne(r => { name = newName })?
  rpc renameAppAsSpecificAdmin(appId: String, newName: String) -> MultiTenantDb.apps?!:
    requires auth, 1 <= newName.length <= 120
    return await db.apps
      .where(r => r.id == appId and (any m in app_members: m.appId == r.id and some(m.userId) == ctx.userId and m.status == "accepted" and m.role == "admin"))
      .updateOne(r => { name = newName })?
  rpc deployAsOwner(depId: String, appId: String, label: String) -> MultiTenantDb.deployments!:
    requires auth(uid), 1 <= depId.length <= 64, 1 <= label.length <= 120, 1 <= uid.length <= 128
    return await db.deployments.insert(id = depId, appId = appId, ownerId = uid, label = label, active = true)?
  rpc deployAsAdmin(depId: String, appId: String, appOwnerId: String, label: String) -> MultiTenantDb.deployments!:
    requires auth, 1 <= depId.length <= 64, 1 <= appOwnerId.length <= 128, 1 <= label.length <= 120
    return await db.deployments
      .where(r => any m in app_members: m.appId == r.appId and some(m.userId) == ctx.userId and m.status == "accepted" and m.role == "admin")
      .insert(id = depId, appId = appId, ownerId = appOwnerId, label = label, active = true)?
  rpc deployAsAdminBareWhere(depId: String, appId: String, appOwnerId: String, label: String) -> MultiTenantDb.deployments!:
    requires auth, 1 <= depId.length <= 64, 1 <= appOwnerId.length <= 128, 1 <= label.length <= 120
    return await db.deployments
      .where(_ => any m in app_members: m.appId == appId and some(m.userId) == ctx.userId and m.status == "accepted" and m.role in ["owner", "admin"])
      .insert(id = depId, appId = appId, ownerId = appOwnerId, label = label, active = true)?
  rpc deployAsOrgMember(depId: String, appId: String, appOwnerId: String, label: String) -> MultiTenantDb.deployments!:
    requires auth, 1 <= depId.length <= 64, 1 <= appOwnerId.length <= 128, 1 <= label.length <= 120
    return await db.deployments
      .where(r => any a in apps: a.id == r.appId and (any om in org_members: some(om.orgId) == a.orgId and some(om.userId) == ctx.userId))
      .insert(id = depId, appId = appId, ownerId = appOwnerId, label = label, active = true)?
  rpc deployRowAsAdmin(row: MultiTenantDb.deployments) -> MultiTenantDb.deployments!:
    requires auth, 1 <= row.id.length <= 64, 1 <= row.ownerId.length <= 128, 1 <= row.label.length <= 120
    return await db.deployments
      .where(r => any m in app_members: m.appId == r.appId and some(m.userId) == ctx.userId and m.status == "accepted" and m.role == "admin")
      .insert(row)?
  rpc deployIdempotentAsAdmin(depId: String, appId: String, appOwnerId: String, label: String) -> MultiTenantDb.deployments?!:
    requires auth, 1 <= depId.length <= 64, 1 <= appOwnerId.length <= 128, 1 <= label.length <= 120
    return await db.deployments
      .where(r => any m in app_members: m.appId == r.appId and some(m.userId) == ctx.userId and m.status == "accepted" and m.role in ["owner", "admin"])
      .insertOrIgnore(on = "id", id = depId, appId = appId, ownerId = appOwnerId, label = label, active = true)?
  rpc createSecretAsAdmin(secId: String, appId: String, appOwnerId: String, secretVal: String) -> MultiTenantDb.app_secrets!:
    requires auth, 1 <= secId.length <= 64, 1 <= appOwnerId.length <= 128, 1 <= secretVal.length <= 200
    return await db.app_secrets
      .where(r => some(r.ownerId) == ctx.userId or (any m in app_members: m.appId == r.appId and some(m.userId) == ctx.userId and m.status == "accepted" and m.role in ["owner", "admin"]))
      .insert(id = secId, appId = appId, ownerId = appOwnerId, secret = secretVal)?
  rpc listDeployments(appId: String) -> MultiTenantDb.deployments[]!:
    requires auth
    return await db.deployments
      .where(r => r.appId == appId and (
        some(r.ownerId) == ctx.userId or
        (any m in app_members: m.appId == r.appId and some(m.userId) == ctx.userId and m.status == "accepted") or
        (any a in apps: a.id == r.appId and (any om in org_members: some(om.orgId) == a.orgId and some(om.userId) == ctx.userId))))
      .orderBy("id").select()?
  rpc listSecrets(appId: String) -> MultiTenantDb.app_secrets[]!:
    requires auth
    return await db.app_secrets
      .where(r => r.appId == appId and (
        some(r.ownerId) == ctx.userId or
        (any m in app_members: m.appId == r.appId and some(m.userId) == ctx.userId and m.status == "accepted" and m.role in ["owner", "admin"])))
      .orderBy("id").select()?
  example adminCanDeployAndViewerRejected:
    with user = "charlie"
    with db db.apps = [{ id = "app1", ownerId = "alice", orgId = none, name = "Alpha" }]
    with db db.app_members = [{ id = "m1", appId = "app1", userId = "charlie", role = "admin", status = "accepted" }]
    call deployAsAdmin("d1", "app1", "alice", "v1")
    expect ok
    expect dbCount("deployments") == 1
  example viewerDeployRejectedAtRuntime:
    with user = "dave"
    with db db.apps = [{ id = "app1", ownerId = "alice", orgId = none, name = "Alpha" }]
    with db db.app_members = [{ id = "m2", appId = "app1", userId = "dave", role = "viewer", status = "accepted" }]
    call deployAsAdmin("d1", "app1", "alice", "v1")
    expect error(403)
    expect dbCount("deployments") == 0
  example orgMemberCanDeployNested:
    with user = "frank"
    with db db.apps = [{ id = "app2", ownerId = "alice", orgId = some("org1"), name = "Beta" }]
    with db db.org_members = [{ id = "om1", orgId = "org1", userId = "frank" }]
    call deployAsOrgMember("d2", "app2", "alice", "org-rel")
    expect ok
    expect dbCount("deployments") == 1
  example outsiderOrgDeployRejected:
    with user = "mallory"
    with db db.apps = [{ id = "app2", ownerId = "alice", orgId = some("org1"), name = "Beta" }]
    with db db.org_members = [{ id = "om1", orgId = "org1", userId = "frank" }]
    call deployAsOrgMember("d2", "app2", "alice", "org-rel")
    expect error(403)
    expect dbCount("deployments") == 0
  example unauthorizedInsertOrIgnoreReturnsNone:
    with user = "dave"
    with db db.apps = [{ id = "app1", ownerId = "alice", orgId = none, name = "Alpha" }]
    with db db.app_members = [{ id = "m2", appId = "app1", userId = "dave", role = "viewer", status = "accepted" }]
    call deployIdempotentAsAdmin("d1", "app1", "alice", "v1")
    expect ok(none)
    expect dbCount("deployments") == 0

bad_db_auth "read policy `MultiTenantDb.apps.read`" MultiTenantDb leakAllApps() -> MultiTenantDb.apps[]! : return await db.apps.select()?
bad_db_auth "read policy `MultiTenantDb.apps.read`" MultiTenantDb leakPendingApps() -> MultiTenantDb.apps[]! : return await db.apps.where(r => any m in app_members: m.appId == r.id and some(m.userId) == ctx.userId and m.status == "pending").select()?
bad_db_auth "update policy `MultiTenantDb.apps.update`" MultiTenantDb viewerCannotRename(appId: String, newName: String) -> MultiTenantDb.apps?! || 1 <= newName.length <= 120 : return await db.apps.where(r => r.id == appId and (any m in app_members: m.appId == r.id and some(m.userId) == ctx.userId and m.status == "accepted" and m.role == "viewer")).updateOne(r => { name = newName })?
bad_db_auth "For cross-table insert policies, chain `.where(r => any ... in ...:)`" MultiTenantDb unguardedCrossInsert(depId: String, appId: String, appOwnerId: String) -> MultiTenantDb.deployments! || 1 <= depId.length <= 64, 1 <= appOwnerId.length <= 128 : return await db.deployments.insert(id = depId, appId = appId, ownerId = appOwnerId, label = "v1", active = true)?
bad_db_auth "insert policy `MultiTenantDb.deployments.insert`" MultiTenantDb viewerCannotDeploy(depId: String, appId: String, appOwnerId: String) -> MultiTenantDb.deployments! || 1 <= depId.length <= 64, 1 <= appOwnerId.length <= 128 : return await db.deployments.where(r => any m in app_members: m.appId == r.appId and some(m.userId) == ctx.userId and m.status == "accepted" and m.role == "viewer").insert(id = depId, appId = appId, ownerId = appOwnerId, label = "v1", active = true)?
bad_db_auth "insert policy `MultiTenantDb.deployments.insert`" MultiTenantDb pendingCannotDeploy(depId: String, appId: String, appOwnerId: String) -> MultiTenantDb.deployments! || 1 <= depId.length <= 64, 1 <= appOwnerId.length <= 128 : return await db.deployments.where(r => any m in app_members: m.appId == r.appId and some(m.userId) == ctx.userId and m.status == "pending" and m.role == "admin").insert(id = depId, appId = appId, ownerId = appOwnerId, label = "v1", active = true)?
bad_db_auth "shadows an outer row/table variable" MultiTenantDb shadowedAliasInsert(depId: String, appId: String, appOwnerId: String) -> MultiTenantDb.deployments! || 1 <= depId.length <= 64, 1 <= appOwnerId.length <= 128 : return await db.deployments.where(r => any r in app_members: r.appId == appId and some(r.userId) == ctx.userId and r.status == "accepted" and r.role == "admin").insert(id = depId, appId = appId, ownerId = appOwnerId, label = "v1", active = true)?
bad_db_tbl "unknown table `ghosts` in cross-table `any m in ghosts:`" BadCrossTableRefDb apps : id : String primaryKey || policy read requires any m in ghosts: m.appId == row.id
bad_db_def "cannot reference encrypted column `secrets.val` inside cross-table `any s in secrets:`" BadCrossEncDb :
  table apps:
    id : String primaryKey
    policy read requires any s in secrets: s.val == row.id
  || table secrets:
      id  : String primaryKey
      val : encrypted(String, key = secret("K"))

/-! ## Item 5: Database `example` / `rejects` (rows, transitions, and policies) -/
database VerifiedExamplesDb:
  local
  table orders:
    id       : String primaryKey immutable where 1 <= id.length <= 64
    ownerId  : String immutable where 1 <= ownerId.length <= 64
    status   : String where status in ["draft", "paid", "shipped", "cancelled"]
    amount   : Nat where amount <= 100000
    invariant paidPositive: status != "paid" or amount > 0
    invariant lifecycle: transition status: "draft" -> "paid" -> "shipped", "draft" -> "cancelled"
    policy read requires some(ownerId) == ctx.userId or ctx.claim("role") == some("admin") or (any s in shares: s.orderId == row.id and some(s.userId) == ctx.userId)
    policy write requires some(ownerId) == ctx.userId
    example draftOrder: id = "ord-1", ownerId = "u1", status = "draft", amount = 0
    example paidOrder from draftOrder: status = "paid", amount = 2500
    rejects zeroPaid from draftOrder: status = "paid", amount = 0
    rejects badStatus from draftOrder: status = "refunded"
    rejects overLimit from draftOrder: amount = 200000
    example transition draftToPaid: draftOrder -> status = "paid", amount = 100
    example transition draftToCancelled: draftOrder -> status = "cancelled"
    rejects transition paidBackToDraft: paidOrder -> status = "draft"
    rejects transition draftSkipToShipped: draftOrder -> status = "shipped"
    example read ownerCanRead: user = "u1", row = draftOrder
    example read adminCanRead:
      user = "u2"
      role = "admin"
      row = draftOrder
    example read sharedCanRead: user = "u3", row = draftOrder, db shares = [{ id = "s1", orderId = "ord-1", userId = "u3" }]
    rejects read strangerDenied: user = "u9", row = draftOrder
    rejects write nonOwnerDenied:
      user = "u2"
      role = "admin"
      row = draftOrder
  table shares:
    id      : String primaryKey immutable where 1 <= id.length <= 64
    orderId : String immutable references orders(id) onDelete cascade
    userId  : String immutable where 1 <= userId.length <= 64
    policy read, write requires ctx.userId != none

bad_db_tbl "Database `example badRow`" BadDbExample items : id : String primaryKey where 1 <= id.length <= 16 || example badRow: id = ""
bad_db_tbl "Database `rejects badReject`" BadDbRejects items : id : String primaryKey where 1 <= id.length <= 16 || rejects badReject: id = "ok"
bad_db_tbl "Database `example transition badStep`" BadDbTransEx jobs :
  id : String primaryKey where 1 <= id.length <= 16 || status : String where status in ["queued", "done"] || invariant flow: transition status: "queued" -> "done" || example doneJob: id = "j1", status = "done" || example transition badStep: doneJob -> status = "queued"
bad_db_tbl "Database `rejects transition badRejStep`" BadDbTransRej jobs :
  id : String primaryKey where 1 <= id.length <= 16 || status : String where status in ["queued", "done"] || invariant flow: transition status: "queued" -> "done" || example queuedJob: id = "j1", status = "queued" || rejects transition badRejStep: queuedJob -> status = "done"
bad_db_tbl "Database `example read badAllow`" BadDbPolAllow docs :
  id : String primaryKey where 1 <= id.length <= 16 || ownerId : String where 1 <= ownerId.length <= 16 || policy read requires some(ownerId) == ctx.userId || example d1: id = "d1", ownerId = "alice" ||
  example read badAllow:
    user = "bob"
    row = d1
bad_db_tbl "Database `rejects read badDeny`" BadDbPolDeny docs :
  id : String primaryKey where 1 <= id.length <= 16 || ownerId : String where 1 <= ownerId.length <= 16 || policy read requires some(ownerId) == ctx.userId || example d1: id = "d1", ownerId = "alice" ||
  rejects read badDeny:
    user = "alice"
    row = d1

/-! ## Transactional and Conditional-Where DB Upgrades -/
database TxLeaseDb:
  local
  table leases:
    id      : String primaryKey where 1 <= id.length <= 32
    ownerId : String immutable   where 1 <= ownerId.length <= 32
    status  : String             where status in ["open", "claimed", "done"]
    retries : Nat                where retries <= 10
    policy read, write requires some(row.ownerId) == ctx.userId
    invariant leaseFlow: transition row.status: "open" -> "claimed" -> "done"
    invariant retriesMono: row.retries >= old(row.retries)
    example openLease: id = "l1", ownerId = "alice", status = "open", retries = 0
    example read ownerCanRead:
      user = "alice"
      row = openLease
    rejects read otherCannotRead:
      user = "bob"
      row = openLease
    rejects write anonCannotWrite:
      row = openLease

server stateless TxLeaseSrv:
  use db : TxLeaseDb
  fn claimInsideTx(tx: db.Tx, leaseId: String, uid: String) -> TxLeaseDb.leases?!:
    requires some(uid) == ctx.userId
    return await tx.leases.where(r => r.id == leaseId and r.ownerId == uid and r.status == "open" and r.retries < 10).updateOne(r => { status = "claimed", retries = r.retries + 1 })?
  rpc claimMyLease(leaseId: String) -> TxLeaseDb.leases?!:
    requires auth(uid)
    db.transaction as tx:
      return await claimInsideTx(tx, leaseId, uid)?
  rpc bulkClaimMyOpen(onlyId: String?) -> TxLeaseDb.leases[]!:
    requires auth(uid)
    return await db.leases
      .where(r => if let some(lid) = onlyId: r.id == lid and r.ownerId == uid and r.status == "open" and r.retries < 10 else: r.ownerId == uid and r.status == "open" and r.retries < 10)
      .update(r => { status = "claimed", retries = r.retries + 1 })?
  readOnly rpc listMyLeases(onlyOpen: Bool, filterId: String?) -> TxLeaseDb.leases[]!:
    requires auth(uid)
    return await db.leases.where(r => if onlyOpen: (r.id == filterId.getD("") if filterId != none else true) and r.ownerId == uid and r.status == "open" else: r.ownerId == uid).select()?
  readOnly fn countMyLeases(onlyOpen: Bool) -> Nat!:
    requires auth(uid)
    return await db.leases.where(r => r.ownerId == uid and (r.status == "open" if onlyOpen else true)).count()?
  readOnly fn countLeasesByStatus() -> (String, Nat)[]!:
    requires auth(uid)
    return await db.leases.where(r => r.ownerId == uid).groupBy("status").orderBy("-count").count()?
  readOnly fn maxRetriesByStatus() -> (String, Nat)[]!:
    requires auth(uid)
    return await db.leases.where(r => r.ownerId == uid).groupBy("status").orderBy("status").max("retries")?
  example ownerCanCount:
    with user = "alice"
    with db db.leases = [{ id = "l1", ownerId = "alice", status = "open", retries = 0 }, { id = "l2", ownerId = "alice", status = "done", retries = 1 }, { id = "l3", ownerId = "bob", status = "open", retries = 0 }]
    call countMyLeases(true)
    expect ok(1)
  example ownerCanGroupByInEval:
    with user = "alice"
    with db db.leases = [{ id = "l1", ownerId = "alice", status = "open", retries = 2 }, { id = "l2", ownerId = "alice", status = "open", retries = 5 }, { id = "l3", ownerId = "alice", status = "done", retries = 1 }, { id = "l4", ownerId = "bob", status = "open", retries = 9 }]
    call countLeasesByStatus()
    expect ok([("open", 2), ("done", 1)])
    call maxRetriesByStatus()
    expect ok([("done", 1), ("open", 5)])
  example ownerConditionalSelect:
    with user = "alice"
    with db db.leases = [{ id = "l1", ownerId = "alice", status = "open", retries = 0 }, { id = "l2", ownerId = "alice", status = "done", retries = 1 }]
    call listMyLeases(true, none)
    expect ok([{ id = "l1", ownerId = "alice", status = "open", retries = 0 }])

bad_db "Database read policy `TxLeaseDb.leases.read` failed in `sneakyReadAll → TxLeaseDb.leases.select`" TxLeaseDb : rpc sneakyReadAll() -> TxLeaseDb.leases[]!: return await db.leases.select()?
bad_db_auth "Database read policy `TxLeaseDb.leases.read` failed in `leakySelect → TxLeaseDb.leases.select`" TxLeaseDb [ro] leakySelect(onlyOpen: Bool) -> TxLeaseDb.leases[]! : return await db.leases.where(r => if onlyOpen: r.ownerId == uid and r.status == "open" else: r.status == "done").select()?
bad_svc "Database update policy `TxLeaseDb.leases.update` failed in `badTxUpdate → TxLeaseDb.leases.updateOne`" BadTxPolicyHelper : use db : TxLeaseDb || fn badTxUpdate(tx: db.Tx, leaseId: String) -> TxLeaseDb.leases?!: return await tx.leases.where(r => r.id == leaseId and r.status == "open" and r.retries < 10).updateOne(r => { status = "claimed" })?
bad_svc "Database transition/monotonicity invariant `TxLeaseDb.leases.TransInv` failed in `invalidReopen → TxLeaseDb.leases.updateOne`" BadTxTransInv : use db : TxLeaseDb ||
  fn invalidReopen(leaseId: String) -> TxLeaseDb.leases?!:
    requires auth(uid)
    return await db.leases.where(r => r.id == leaseId and r.ownerId == uid and r.status == "done").updateOne(r => { status = "open" })?

-- Compile-time verification of Issue #25 Section 2 theorems (userId NULL equivalence, search_path lockdown, narrow views/fns)
section
open Qed.Server Qed.Server.Db

example (ctx : RequestCtx) (colVal : String) (gucInit : Bool) (h : ∀ id, ctx.auth.principal = .user id → id ≠ "") :
    pgSqlEqNonNull colVal (pgEvalNullIfEmpty (pgSessionUserIdSetting (rlsWireUserId ctx.auth) gucInit)) = (some colVal == ctx.userId) :=
  pgUserId_eq_equiv ctx colVal gucInit h

example (ctx : RequestCtx) (colVal : String) (gucInit : Bool) (h : ∀ id, ctx.auth.principal = .user id → id ≠ "") :
    pgSqlIsDistinctNonNull colVal (pgEvalNullIfEmpty (pgSessionUserIdSetting (rlsWireUserId ctx.auth) gucInit)) = (some colVal != ctx.userId) :=
  pgUserId_ne_equiv ctx colVal gucInit h

example (gucInit : Bool) (sysName : String) :
    pgSqlEqNonNull "" (pgEvalNullIfEmpty (pgSessionUserIdSetting (rlsWireUserId AuthToken.anonymous) gucInit)) = false ∧
    (some "" == (RequestCtx.forPrincipal .anonymous).userId) = false ∧
    pgSqlEqNonNull "" (pgEvalNullIfEmpty (pgSessionUserIdSetting (rlsWireUserId (AuthToken.ofPrincipal (.system sysName))) gucInit)) = false ∧
    (some "" == (RequestCtx.forPrincipal (.system sysName)).userId) = false :=
  pgUserId_empty_col_denied_for_nonUser gucInit sysName

example (t : TableSchema) (pred : String) (h : t.rlsUpdateTrigger? = some pred) (ex : List String) (f : Bool) (g? : Option String) :=
  tableSchema_renderPostgresRlsSync_trigger_pinned t pred h ex f g?

example (tbl : SqlIdent) (n : RlsNarrowSchema) (g? : Option String) :=
  rlsNarrowSchema_renderCreateSql_locked_down tbl n g?

end

end DbChecks
