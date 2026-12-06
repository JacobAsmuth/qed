module
prelude
public import Qed
public import Qed.Ui
open Qed

namespace Bookshelf

router R:
  catalog = "/"
  detail  = "/books/:id"
  newBook = "/new"

schema Book:
  id      : hidden(String)
  title   : String where title.length >= 1
  author  : String where author.length >= 1
  year    : Nat    where 1 <= year <= 2026
  genre   : select([("fiction", "Fiction"), ("nonfiction", "Non-fiction"), ("poetry", "Poetry")])
  inPrint : Bool

style shell:
  max-width: 42rem
  margin: 2rem auto
  padding: 0 Ui.Theme.spaceLg
  @media (max-width: 600px):
    margin: 1rem auto

style topnav:
  display: flex
  align-items: center
  justify-content: space-between
  gap: Ui.Theme.spaceMd
  margin-bottom: Ui.Theme.spaceLg

style navActions:
  display: flex
  align-items: center
  gap: Ui.Theme.spaceSm

style bookList:
  list-style: none
  margin: 0
  padding: 0
  display: flex
  flex-direction: column
  gap: Ui.Theme.spaceSm

style bookRow:
  display: flex
  align-items: center
  justify-content: space-between
  gap: Ui.Theme.spaceMd
  padding: 0.65rem 0.85rem
  border: 1px solid Ui.Theme.border
  border-radius: Ui.Theme.radius
  background-color: Ui.Theme.surface

style byline:
  color: Ui.Theme.muted
  font-size: 0.8125rem
  invariant contrast >= 4.5 on Ui.Theme.surface

style loadingRow:
  display: flex
  align-items: center
  gap: Ui.Theme.spaceSm
  color: Ui.Theme.muted
  padding: Ui.Theme.spaceMd 0
  invariant contrast >= 4.5 on Ui.Theme.bg

component BookItem:
  prop book : Book
  view:
    <li style={bookRow}>
      <div>
        <Ui.LinkButton href={R.detail(book.id)} variant={.ghost} size={.sm}>{book.title}</Ui.LinkButton>
        <span style={byline}> by {book.author}</span>
      </div>
      <Ui.Badge tone={.success if book.inPrint else .neutral}>
        {"In print" if book.inPrint else "Out of print"}
      </Ui.Badge>
    </li>

component BookCard:
  prop book : Book
  view:
    <Ui.Card title={book.title} subtitle={f"by {book.author} ({book.year})"}
      headerAction={<Ui.Badge tone={.success if book.inPrint else .neutral}>
        {"In print" if book.inPrint else "Out of print"}
      </Ui.Badge>}
      footer={<Ui.LinkButton href={R.catalog} variant={.secondary} size={.sm}>Back to catalog</Ui.LinkButton>}>
      <Ui.Badge tone={.info}>{book.genre}</Ui.Badge>
    </Ui.Card>

end Bookshelf

component Bookshelf:
  route : R = .catalog:
    case .catalog:
      catalog = .loading
      Resource.fetch("/api/books", (catalog = _))
    case .detail(id):
      if let .ok(b) = current:
        if b.id == id: return
      current = .loading
      Resource.fetch(f"/api/books/{id}", (current = _))
    case .newBook:
      pass
  state catalog : Resource Book[] = .idle
  state current : Resource Book = .idle
  state draft   = Book.Draft.empty

  action submit(book: Book):
    Resource.post("/api/books", book, .created)

  action created(r: Resource Book):
    match r:
      case .ok(b):
        current = .ok(b)
        draft = Book.Draft.empty
        Cmd.pushUrl(R.detail(b.id))
      case .failed(e):
        current = .failed(e)
      case _:
        pass

  view:
    <main style={[Ui.Theme, Bookshelf.shell]}>
      <nav style={Bookshelf.topnav}>
        <h1>Bookshelf</h1>
        <div style={Bookshelf.navActions}>
          <Ui.LinkButton href={R.catalog} variant={.ghost} size={.sm}>Catalog</Ui.LinkButton>
          <Ui.LinkButton href={R.newBook} variant={.primary} size={.sm}>Add a book</Ui.LinkButton>
        </div>
      </nav>
      {match route:
        case .catalog:
          <Await of={catalog} as={books} err={e}
            loading={<div style={Bookshelf.loadingRow}><Ui.Spinner size={.sm} label="Loading catalog"/><span>Loading catalog...</span></div>}
            failed={<Ui.Alert tone={.danger} title="Failed to load catalog">{e}</Ui.Alert>}>
            {if books.isEmpty:
              <Ui.EmptyState title="No books yet" description="Add your first book to populate the catalog."
                action={<Ui.LinkButton href={R.newBook} variant={.primary} size={.sm}>Add a book</Ui.LinkButton>}/>
            else:
              <ul style={Bookshelf.bookList}>{for b in books: <BookItem key={b.id} book={b}/>}</ul>}
          </Await>
        case .detail(_):
          <Await of={current} as={b} err={e}
            loading={<div style={Bookshelf.loadingRow}><Ui.Spinner size={.sm} label="Loading book"/><span>Loading book...</span></div>}
            failed={<Ui.Alert tone={.danger} title="Failed to load book">{e}</Ui.Alert>}>
            <BookCard book={b}/>
          </Await>
        case .newBook:
          <Ui.Card title="Add a book" subtitle="Validated against the Book schema">
            <Book.Form bind={draft} onSubmit={.submit}/>
          </Ui.Card>}
    </main>
