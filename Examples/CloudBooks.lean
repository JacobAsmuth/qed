module
prelude
public import Qed
public import Qed.Ui
open Qed

namespace CloudBooks

router R:
  catalog = "/"
  detail(idx: Nat) = "/books/:idx"

schema D1Result:
  success : Bool

schema D1Query:
  sql    : String where sql.length <= 512
  params : String[]

external CloudflareD1:
  base "https://api.cloudflare.com/client/v4"
  auth bearer(secret("CF_D1_TOKEN"))

  post "/accounts/:accountId/d1/database/:dbId/query"
    query(accountId: String, dbId: String, body: D1Query) -> D1Result

external GcpStorage:
  base "https://storage.googleapis.com"
  auth gcpServiceAccount(secret("GCP_SA_JSON"), "https://www.googleapis.com/auth/devstorage.read_write")

  post "/upload/storage/v1/b/:bucket/o?uploadType=media&name=:name"
    upload(bucket: String, name: String, data: Bytes) -> Json

  get "/storage/v1/b/:bucket/o/:key*?alt=media"
    download(bucket: String, key: String) -> Bytes

schema Book:
  slot  : Nat    where slot <= 1000
  id    : String where 1 <= id.length <= 64
  title : String where 1 <= title.length <= 200
  stock : Nat    where stock <= 10000

server Catalog:
  let cfAccount = env("CF_ACCOUNT_ID", "demo-account")
  let d1Db      = env("CF_D1_DB_ID",   "demo-db")
  let gcsBucket = env("GCS_BUCKET",    "qed-covers")

  state books: Book[] = [
    Book(slot=0, id="tpil4", title="Theorem Proving in Lean 4", stock=12),
    Book(slot=1, id="fpil",  title="Functional Programming in Lean", stock=8)
  ]
  state totalOrders: Nat = 0

  invariant booksBounded: all b in books: b.stock <= 10000
  invariant ordersMonotonic: totalOrders >= old(totalOrders)
  invariant authBooks: mutating books requires ctx.userId != none

  rpc list() -> Book[]:
    return books

  rpc findAt(idx: Nat) -> Book?:
    ensures result.slot == idx
    if idx < books.length and books[idx].slot == idx:
      return books[idx]
    return none

  rpc cover(key: String) -> Bytes!:
    return await GcpStorage.download(gcsBucket, f"covers/{key}")

  rpc order(idx: Nat, qty: Nat) -> Book!:
    requires ctx.userId != none
    requires 1 <= qty <= 50
    ensures result.slot == idx, result.stock < 10000
    atomic:
      if idx >= books.length: return fail(.notFound)
      if books[idx].slot != idx: return fail(.notFound)
      if books[idx].stock < qty: return fail(.outOfStock)
      let bookId = books[idx].id
    let _ = await CloudflareD1.query(cfAccount, d1Db, D1Query(
      sql="INSERT INTO orders (book_id, qty) VALUES (?, ?)",
      params=[bookId, toString(qty)])) catch _:
      D1Result(success=false)
    atomic:
      if idx >= books.length: return fail(.notFound)
      if books[idx].slot != idx: return fail(.notFound)
      if books[idx].stock < qty: return fail(.outOfStock)
      books[idx].stock -= qty
      totalOrders += 1
      return books[idx]

  rpc addBook(id: String, title: String, stock: Nat, coverPng: Bytes) -> Book!:
    requires ctx.userId != none
    requires 1 <= id.length <= 64, 1 <= title.length <= 200, stock <= 10000
    ensures result.id == id, result.stock == stock
    await GcpStorage.upload(gcsBucket, f"covers/{id}.png", coverPng)?
    if books.length >= 1000: return fail(.catalogFull)
    let nb = Book(slot=books.length, id=id, title=title, stock=stock)
    books.push(nb)
    return nb

style shell:
  max-width: 44rem
  margin: 2rem auto
  padding: 0 Ui.Theme.spaceLg

style topnav:
  display: flex
  align-items: center
  justify-content: space-between
  gap: Ui.Theme.spaceMd
  margin-bottom: Ui.Theme.spaceLg

style statusWrap:
  margin-bottom: Ui.Theme.spaceMd

style bookList:
  list-style: none
  margin: 0
  padding: 0
  display: flex
  flex-direction: column
  gap: Ui.Theme.spaceSm

style rowStyle:
  display: flex
  align-items: center
  justify-content: space-between
  gap: Ui.Theme.spaceMd
  padding: 0.65rem 0.85rem
  border: 1px solid Ui.Theme.border
  border-radius: Ui.Theme.radius
  background-color: Ui.Theme.surface

style rowActions:
  display: flex
  align-items: center
  gap: Ui.Theme.spaceSm

style loadingRow:
  display: flex
  align-items: center
  gap: Ui.Theme.spaceSm
  color: Ui.Theme.muted
  padding: Ui.Theme.spaceMd 0
  invariant contrast >= 4.5 on Ui.Theme.surface

component BookRow:
  prop book : Book
  event onOrder
  view:
    <li style={rowStyle} class="book-row">
      <Ui.LinkButton href={R.detail(book.slot)} variant={.ghost} size={.sm}>{book.title}</Ui.LinkButton>
      <div style={rowActions}>
        <Ui.Badge tone={.success if book.stock > 0 else .danger}>Stock: {book.stock}</Ui.Badge>
        <Ui.Button variant={.primary} size={.sm} disabled={book.stock == 0} onClick={onOrder}>Order copy</Ui.Button>
      </div>
    </li>

component BookDetail:
  prop book : Book
  view:
    <Ui.Card title={book.title}
      headerAction={<Ui.Badge tone={.success if book.stock > 0 else .danger}>In stock: {book.stock}</Ui.Badge>}
      footer={<Ui.LinkButton href={R.catalog} variant={.secondary} size={.sm}>Back to catalog</Ui.LinkButton>}>
      <p>Catalog ID: <code>{book.id}</code></p>
    </Ui.Card>

component Storefront:
  session user
  route : R = .catalog:
    case .catalog:
      books = await Catalog.list()
    case .detail(_):
      pass
  query current = Catalog.findAt(idx) if let .detail(idx) = route
  state books       : Resource Book[]
  state lastSlot    : Nat?
  state lastOrdered : Book?
  state statusMsg   = ""

  invariant orderedMatchesSlot:
    all b, idx: (lastOrdered == some(b) and lastSlot == some(idx)) -> b.slot == idx

  action orderOne(idx: Nat):
    if user.isSome:
      statusMsg = "Ordering..."
      let updated = await Catalog.order(idx, 1) catch:
        case .outOfStock:
          statusMsg = "Order failed: out of stock"
          return
        case .notFound:
          statusMsg = "Order failed: book not found"
          return
        case .failed(err):
          statusMsg = f"Order failed: {err}"
          return
      books = books.map(arr => arr.set(idx, updated) if idx < arr.length else arr)
      lastSlot = some(idx)
      lastOrdered = some(updated)
      statusMsg = f"Ordered {updated.title}"

  view:
    <main style={[Ui.Theme, shell]} class="cloudbooks">
      <nav style={topnav} class="topnav">
        <Ui.LinkButton href={R.catalog} variant={.ghost} size={.sm}>CloudBooks</Ui.LinkButton>
        {match user:
          case some(u): <Ui.Badge tone={.success}>{u}</Ui.Badge>
          case none:    <Ui.Badge tone={.neutral}>Guest</Ui.Badge>}
      </nav>
      {if statusMsg != "":
        <Ui.Alert tone={.danger if statusMsg.startsWith("Order failed") else .info} style={statusWrap}>
          {statusMsg}
        </Ui.Alert>}
      {match route:
        case .catalog:
          <section class="catalog">
            <Ui.Card title="Verified Cloud Bookstore" subtitle="Transactional RPC catalog with verified stock bounds">
              <Await of={books} as={arr} err={e}
                loading={<div style={loadingRow}><Ui.Spinner size={.sm} label="Loading catalog"/><span>Loading catalog...</span></div>}
                failed={<Ui.Alert tone={.danger} title="Catalog error">{e}</Ui.Alert>}>
                {if arr.isEmpty:
                  <Ui.EmptyState title="Catalog is empty" description="No books are currently listed."/>
                else:
                  <ul style={bookList} class="books">{for b in arr:
                    <BookRow key={b.id} book={b} onOrder={.orderOne(b.slot)}/>}</ul>}
              </Await>
            </Ui.Card>
          </section>
        case .detail(_):
          <section class="detail">
            <Await of={current} as={b} err={e}
              loading={<div style={loadingRow}><Ui.Spinner size={.sm} label="Loading book"/><span>Loading book...</span></div>}
              failed={<Ui.Alert tone={.danger} title="Book error">{e}</Ui.Alert>}>
              <BookDetail book={b}/>
            </Await>
          </section>}
    </main>

fullstack Main:
  server Catalog
  client Storefront
  title "CloudBooks"

end CloudBooks
