import Qed.Server.Db.Core
import Qed.Json.Basic
import Qed.Cloud.Env

/-! ## Pure Verified Database Migration Planner, Schema Snapshot & SQL Renderer (`Qed.Server.Db.Migrate`) -/

namespace Qed.Server.Db.Migrate

open Qed Qed.Cloud Qed.Server.Db

/-! ### 1. PostgreSQL Type Parsing & Schema Helpers -/

private def matchPrefixChars : List Char → List Char → Option (List Char)
  | [], rest => some rest
  | p :: ps, c :: cs => if p == c then matchPrefixChars ps cs else none
  | _ :: _, [] => none

private def stripArraySuffixRev : List Char → Nat × List Char
  | ' ' :: rest | '\t' :: rest | '\n' :: rest | '\r' :: rest => stripArraySuffixRev rest
  | ']' :: '[' :: rest => let (d, r) := stripArraySuffixRev rest; (d + 1, r)
  | cs => (0, cs)

private def stripSchemaPrefix (s : String) : String :=
  match s.splitOn "." with | [_, rest] => rest.replace "\"" "" | _ => s

private def parseVectorDimChars (cs : List Char) : Option Nat :=
  match (matchPrefixChars ['V', 'E', 'C', 'T', 'O', 'R', '('] cs).orElse fun _ =>
        matchPrefixChars ['v', 'e', 'c', 't', 'o', 'r', '('] cs with
  | some rest => match rest.reverse with | ')' :: digitsRev => Qed.Str.parseNat? (String.ofList digitsRev.reverse) | _ => none
  | none => none

private def parseVectorDim? (s : String) : Option Nat := parseVectorDimChars s.toList

private def parsePgLower? : String → Option SqlColType
  | "text" => some .text | "bigint" | "int8" => some .int | "boolean" | "bool" => some .bool
  | "bytea" => some .bytes | "double precision" | "float8" => some .float
  | "timestamptz" | "timestamp with time zone" => some .timestamptz
  | "uuid" => some .uuid | "jsonb" => some .jsonb | lo => (parseVectorDim? lo).map .vector

private def parsePgScalar? (s : String) : Option SqlColType :=
  match parseVectorDim? s with
  | some n => some (.vector n)
  | none => match s with
      | "TEXT" => some .text | "BIGINT" => some .int | "BOOLEAN" => some .bool | "BYTEA" => some .bytes
      | "DOUBLE PRECISION" => some .float | "TIMESTAMPTZ" => some .timestamptz | "UUID" => some .uuid | "JSONB" => some .jsonb
      | _ => parsePgLower? (stripSchemaPrefix (Qed.Str.toLower (Qed.Str.trim s)))

private def wrapArrayDepth : Nat → SqlColType → SqlColType
  | 0, t => t | d + 1, t => .array (wrapArrayDepth d t)

/-- Parse either a Qed `SqlColType.render` string or a PostgreSQL `format_type(atttypid, atttypmod)` string. -/
def parsePgType (raw : String) : Option SqlColType :=
  let (depth, baseRev) := stripArraySuffixRev raw.toList.reverse
  (parsePgScalar? (String.ofList baseRev.reverse)).map (wrapArrayDepth depth)

def _root_.Qed.Server.Db.SqlColType.isSameAsPg (want : SqlColType) (livePgType : String) : Bool :=
  parsePgType livePgType == some want

def _root_.Qed.Server.Db.TableSchema.effectivePk (t : TableSchema) : List String :=
  if !t.primaryKey.isEmpty then t.primaryKey.map (·.raw)
  else t.columns.filterMap fun c => if c.isPrimaryKey then some c.name.raw else none

def _root_.Qed.Server.Db.TableSchema.expectedRlsPolicies (t : TableSchema) : List String :=
  let add (tag : String) (o : Option String) := o.elim [] fun _ => [t.rlsPolicyName tag]
  add "read" t.rlsRead? ++ add "insert" t.rlsInsert? ++ add "update" t.rlsUpdate? ++ add "delete" t.rlsDelete?

def _root_.Qed.Server.Db.TableSchema.hasAnyRls (t : TableSchema) : Bool :=
  !t.expectedRlsPolicies.isEmpty || t.rlsUpdateTrigger?.isSome

def fkConName (tbl col : String) : String := fitPgIdent ("qed_fk_" ++ tbl ++ "_" ++ col)
def uqConName (tbl col : String) : String := fitPgIdent ("qed_uq_" ++ tbl ++ "_" ++ col)
def nnConName (tbl col : String) : String := fitPgIdent ("qed_nn_" ++ tbl ++ "_" ++ col)
def colChkConName (tbl col : String) : String := fitPgIdent ("qed_colchk_" ++ tbl ++ "_" ++ col)
def autoColChkName (tbl col : String) : String := String.ofList ((tbl ++ "_" ++ col ++ "_check").toList.take 63)

def isColCheckName (tbl col conName : String) : Bool :=
  conName == colChkConName tbl col || conName == autoColChkName tbl col

def isQedPolicyName (tblName pName : String) : Bool :=
  ["read", "insert", "update", "delete"].any fun tag =>
    pName == fitPgIdent ("qed_" ++ tag ++ "_" ++ tblName) || pName.startsWith s!"qed_{tag}_"

/-! ### 2. Canonical Schema Snapshot Types, Per-Table State Hashes & JSON Codecs -/

structure EncColMeta where
  colName   : String
  keyEnv    : String
  fallback? : Option String := none
  prevKeys  : List (String × Option String) := []
deriving Inhabited
json_obj_codec% EncColMeta [colName, keyEnv, fallback? := none, prevKeys := []]

def EncColMeta.redacted (e : EncColMeta) : EncColMeta :=
  { e with fallback? := none, prevKeys := e.prevKeys.map fun (k, _) => (k, none) }

structure BackfillSpec where
  table    : String
  sql      : String
  setSql   : String := ""
  whereSql : String := ""
  params   : List SqlVal := []
deriving Inhabited
json_obj_codec% BackfillSpec [table, sql, setSql := "", whereSql := "", params := []]

private def optF {α : Type} [FromJson α] (j : Json) (k : String) (d : α) : Except String α :=
  (·.getD d) <$> fromField (α := Option α) j k

instance : ToJson SqlColType := ⟨fun t => .str t.render⟩
instance : FromJson SqlColType := ⟨fun j =>
  match j.str? with | some s => (parsePgType s).elim (.error s!"invalid SQL column type `{s}`") .ok | none => .error "expected SQL column type string"⟩

instance : ToJson OnDeleteAction := ⟨fun | .noAction => .str "noAction" | .cascade => .str "cascade" | .setNull => .str "setNull" | .restrict => .str "restrict"⟩
instance : FromJson OnDeleteAction := ⟨fun j => match j.str? with
  | some "noAction" => .ok .noAction | some "cascade" => .ok .cascade | some "setNull" => .ok .setNull | some "restrict" => .ok .restrict
  | _ => .error "invalid onDelete action"⟩

instance : ToJson ColumnSchema := ⟨fun c => .obj [
  ("name", toJson c.name), ("colType", toJson c.colType), ("nullable", toJson c.nullable),
  ("isPrimaryKey", toJson c.isPrimaryKey), ("isUnique", toJson c.isUnique), ("isImmutable", toJson c.isImmutable),
  ("references", toJson c.references?), ("onDelete", toJson c.onDelete), ("checkSql", toJson c.checkSql?)]⟩
instance : FromJson ColumnSchema := ⟨fun j => do
  return {
    name := (← fromField j "name"), colType := (← fromField j "colType"),
    nullable := (← optF j "nullable" false), isPrimaryKey := (← optF j "isPrimaryKey" false),
    isUnique := (← optF j "isUnique" false), isImmutable := (← optF j "isImmutable" false),
    references? := (← fromField j "references"), onDelete := (← optF j "onDelete" .noAction),
    checkSql? := (← fromField j "checkSql") }⟩

instance : ToJson IndexMethod := ⟨fun
  | .btree => .obj [("kind", .str "btree")] | .gin => .obj [("kind", .str "gin")] | .trgm => .obj [("kind", .str "trgm")]
  | .search lang => .obj [("kind", .str "search"), ("arg", .str lang)]
  | .hnsw op => .obj [("kind", .str "hnsw"), ("arg", .str op)]
  | .ivfflat op => .obj [("kind", .str "ivfflat"), ("arg", .str op)]⟩
instance : FromJson IndexMethod := ⟨fun j => do
  match (← fromField (α := String) j "kind") with
  | "btree" => return .btree | "gin" => return .gin | "trgm" => return .trgm
  | "search" => return .search (← optF j "arg" "english")
  | "hnsw" => return .hnsw (← optF j "arg" "vector_cosine_ops")
  | "ivfflat" => return .ivfflat (← optF j "arg" "vector_cosine_ops")
  | k => .error s!"unknown index method `{k}`"⟩

instance : ToJson IndexSchema := ⟨fun idx => .obj [
  ("exprs", toJson idx.exprs), ("isUnique", toJson idx.isUnique), ("method", toJson idx.method),
  ("whereSql", toJson idx.whereSql?), ("pureCols", toJson idx.pureCols)]⟩
instance : FromJson IndexSchema := ⟨fun j => do
  return {
    exprs := (← fromField j "exprs"), isUnique := (← optF j "isUnique" false),
    method := (← optF j "method" .btree), whereSql? := (← fromField j "whereSql"), pureCols := (← optF j "pureCols" []) }⟩

instance : ToJson TableSchema := ⟨fun t => .obj [
  ("name", toJson t.name), ("columns", toJson t.columns), ("primaryKey", toJson t.primaryKey),
  ("indexes", toJson t.indexes), ("checks", toJson t.checks), ("rlsRead", toJson t.rlsRead?),
  ("rlsInsert", toJson t.rlsInsert?), ("rlsUpdate", toJson t.rlsUpdate?),
  ("rlsDelete", toJson t.rlsDelete?), ("rlsUpdateTrigger", toJson t.rlsUpdateTrigger?)]⟩
instance : FromJson TableSchema := ⟨fun j => do
  return {
    name := (← fromField j "name"), columns := (← fromField j "columns"),
    primaryKey := (← optF j "primaryKey" []), indexes := (← optF j "indexes" []), checks := (← optF j "checks" []),
    rlsRead? := (← fromField j "rlsRead"), rlsInsert? := (← fromField j "rlsInsert"),
    rlsUpdate? := (← fromField j "rlsUpdate"), rlsDelete? := (← fromField j "rlsDelete"),
    rlsUpdateTrigger? := (← fromField j "rlsUpdateTrigger") }⟩

instance : ToJson DeployEnv := ⟨fun e => .str e.toString⟩
instance : FromJson DeployEnv := ⟨fun j =>
  (j.str?.bind DeployEnv.parse?).elim (.error "expected deploy env (dev, preview, staging, or prod)") .ok⟩

instance : ToJson DbEndpoint := ⟨fun
  | .urlEnv v => .obj [("kind", .str "urlEnv"), ("envVar", .str v)]
  | .postgresEnv v => .obj [("kind", .str "postgresEnv"), ("envVar", .str v)]
  | .postgresUrl u g => .obj [("kind", .str "postgresUrl"), ("url", .str u), ("ssrfGuard", .bool g)]
  | .localPostgres nm => .obj [("kind", .str "localPostgres"), ("dbName", .str nm)]
  | .managedPostgres nm env => .obj [("kind", .str "managedPostgres"), ("dbName", .str nm), ("env", toJson env)]⟩
instance : FromJson DbEndpoint := ⟨fun j => do
  match (← fromField (α := String) j "kind") with
  | "urlEnv" => return .urlEnv (← fromField j "envVar")
  | "postgresEnv" => return .postgresEnv (← fromField j "envVar")
  | "postgresUrl" => return .postgresUrl (← fromField j "url") (← optF j "ssrfGuard" true)
  | "localPostgres" => return .localPostgres (← fromField j "dbName")
  | "managedPostgres" => return .managedPostgres (← fromField j "dbName") (← fromField j "env")
  | k => .error s!"unknown DbEndpoint kind `{k}`"⟩

instance [ToJson α] : ToJson (EnvMap α) := ⟨fun m => .obj [("dev", toJson m.dev), ("preview", toJson m.preview), ("staging", toJson m.staging), ("prod", toJson m.prod)]⟩
instance [FromJson α] : FromJson (EnvMap α) := ⟨fun j => do
  return { dev := (← fromField j "dev"), preview := (← fromField j "preview"), staging := (← fromField j "staging"), prod := (← fromField j "prod") }⟩

private def fnv1aHex (bytes : ByteArray) : String := fnv1aHexN 16 bytes
def BackfillSpec.hash (b : BackfillSpec) : String := fnv1aHex (toJson b).render.toUTF8
def _root_.Qed.Server.Db.IndexSchema.specHash (idx : IndexSchema) : String := fnv1aHex (toJson idx).render.toUTF8
def _root_.Qed.Server.Db.TableSchema.rlsHash (t : TableSchema) : String :=
  fnv1aHex (Json.obj [("r", toJson t.rlsRead?), ("i", toJson t.rlsInsert?), ("u", toJson t.rlsUpdate?),
    ("d", toJson t.rlsDelete?), ("t", toJson t.rlsUpdateTrigger?)]).render.toUTF8

/-- Per-table applied schema metadata stored in `_qed_migrations.meta_json`. -/
structure AppliedTableMeta where
  table    : String
  rlsHash  : String := ""
  checks   : List (String × String) := []
  colChks  : List (String × String) := []
  idxSpecs : List (String × String) := []
deriving Inhabited
json_obj_codec% AppliedTableMeta [table, rlsHash := "", checks := [], colChks := [], idxSpecs := []]

structure AppliedDbMeta where
  backfills : List String := []
  tables    : List AppliedTableMeta := []
deriving Inhabited
json_obj_codec% AppliedDbMeta [backfills := [], tables := []]

def _root_.Qed.Server.Db.TableSchema.toAppliedMeta (t : TableSchema) : AppliedTableMeta :=
  { table := t.name.raw, rlsHash := t.rlsHash,
    checks := t.checks.zipIdx.map fun (expr, i) => (t.chkName i, expr),
    colChks := t.columns.filterMap fun c => c.checkSql?.map fun e => (c.name.raw, e),
    idxSpecs := t.indexes.zipIdx.map fun (idx, i) => (t.idxName i, idx.specHash) }

structure DbSchemaSnap where
  name          : String
  isManaged     : Bool := false
  hasAuthUsers  : Bool := false
  endpoint      : DbEndpoint := .localPostgres ""
  devFallback?  : Option DbEndpoint := none
  envEndpoints? : Option (EnvMap DbEndpoint) := none
  extensions    : List String := []
  tables        : List TableSchema := []
  backfills     : List BackfillSpec := []
  encCols       : List (String × List EncColMeta) := []
deriving Inhabited
json_obj_codec% DbSchemaSnap [name, isManaged := false, hasAuthUsers := false, endpoint := .localPostgres "", devFallback? := none, envEndpoints? := none, extensions := [], tables := [], backfills := [], encCols := []]

structure SchemaBaseline where
  version    : Nat := 1
  rootModule : String := ""
  schemaHash : String := ""
  databases  : List DbSchemaSnap := []
deriving Inhabited
json_obj_codec% SchemaBaseline [version := 1, rootModule := "", schemaHash := "", databases := []]

def DbSchemaSnap.toDbConfig (s : DbSchemaSnap) : DbConfig :=
  { name := s.name, endpoint := s.endpoint, devFallback? := s.devFallback?,
    envEndpoints? := s.envEndpoints?, isManaged := s.isManaged, tables := s.tables, extensions := s.extensions }

def compileBackfillSpec (q : SqlQuery) : Option BackfillSpec :=
  q.compileUpdateParts?.map fun (tbl, setSql, whereSql, params) =>
    { table := tbl.raw, sql := q.compile.1, setSql, whereSql, params := params.toList }

def DbSchemaSnap.ofDbConfig (cfg : DbConfig) (encCols : List (String × List EncColMeta) := [])
    (hasAuthUsers : Bool := false) : DbSchemaSnap :=
  { name := cfg.name, isManaged := cfg.isManaged, hasAuthUsers, endpoint := cfg.endpoint,
    devFallback? := cfg.devFallback?, envEndpoints? := cfg.envEndpoints?,
    extensions := cfg.extensions, tables := cfg.tables,
    backfills := cfg.backfills.filterMap compileBackfillSpec, encCols }

def DbSchemaSnap.toAppliedMeta (s : DbSchemaSnap) (prevBackfills : List String := []) : AppliedDbMeta :=
  { backfills := (prevBackfills ++ s.backfills.map BackfillSpec.hash).eraseDups, tables := s.tables.map TableSchema.toAppliedMeta }

private def redactEndpoint : DbEndpoint → DbEndpoint
  | .postgresUrl _ g => .postgresUrl "<redacted>" g | other => other

/-- Strip literal Postgres URLs and plaintext encryption fallbacks before persisting to `qed_schema.json`. -/
def DbSchemaSnap.redactedForBaseline (s : DbSchemaSnap) : DbSchemaSnap :=
  { s with
    endpoint := redactEndpoint s.endpoint, devFallback? := s.devFallback?.map redactEndpoint,
    envEndpoints? := s.envEndpoints?.map fun m =>
      { dev := redactEndpoint m.dev, preview := redactEndpoint m.preview, staging := redactEndpoint m.staging, prod := redactEndpoint m.prod },
    encCols := s.encCols.map fun (t, cs) => (t, cs.map EncColMeta.redacted) }

/-- Canonical SQL schema hash excluding connection endpoints and encryption key fallback metadata. -/
def DbSchemaSnap.schemaHash (s : DbSchemaSnap) : String :=
  fnv1aHex (Json.obj [("name", .str s.name), ("hasAuthUsers", toJson s.hasAuthUsers),
    ("extensions", toJson s.extensions), ("tables", toJson s.tables)]).render.toUTF8

def canonicalBaselineHash (dbs : List DbSchemaSnap) : String :=
  let sorted := (dbs.toArray.qsort fun a b => a.name < b.name).toList
  fnv1aHex (Json.arr (sorted.map fun d => .obj [("name", .str d.name), ("hash", .str d.schemaHash)])).render.toUTF8

def SchemaBaseline.mkChecked (rootModule : String) (dbs : List DbSchemaSnap) : SchemaBaseline :=
  let sorted := (dbs.toArray.qsort fun a b => a.name < b.name).toList
  { version := 1, rootModule, schemaHash := canonicalBaselineHash sorted, databases := sorted }

/-- Merge updated database snapshots (redacted) into an existing baseline without wiping untouched DBs. -/
def SchemaBaseline.mergeUpdate (existing? : Option SchemaBaseline) (rootModule : String) (updated : List DbSchemaSnap) : SchemaBaseline :=
  let cleanUpdated := updated.map DbSchemaSnap.redactedForBaseline
  let keptOld := existing?.elim [] fun ex =>
    (ex.databases.filter fun old => !cleanUpdated.any (·.name == old.name)).map DbSchemaSnap.redactedForBaseline
  let effRoot := if !rootModule.isEmpty then rootModule else existing?.elim rootModule (·.rootModule)
  SchemaBaseline.mkChecked effRoot (keptOld ++ cleanUpdated)

/-! ### 3. Live PostgreSQL Catalog Model -/

def internalTableNames : List String := ["_qed_migrations", "_qed_migration_state", "_qed_auth_users"]

structure LiveColumn where
  name       : String
  pgType     : String
  colType?   : Option SqlColType := none
  nullable   : Bool := false
  hasDefault : Bool := false
deriving Inhabited

structure LiveUnique where
  name : String
  cols : List String
deriving Inhabited

structure LiveFk where
  name      : String
  col       : String
  refTable  : String
  refCol    : String
  onDelete  : OnDeleteAction := .noAction
  validated : Bool := true
deriving Inhabited

structure LiveCheck where
  name      : String
  expr      : String
  validated : Bool := true
  cols      : List String := []
deriving Inhabited

structure LiveIndex where
  name     : String
  defSql   : String := ""
  isUnique : Bool := false
  isValid  : Bool := true
deriving Inhabited

structure LiveTable where
  name             : String
  columns          : List LiveColumn := []
  primaryKey       : List String := []
  uniques          : List LiveUnique := []
  foreignKeys      : List LiveFk := []
  checks           : List LiveCheck := []
  indexes          : List LiveIndex := []
  rlsEnabled       : Bool := false
  rlsForced        : Bool := false
  policyNames      : List String := []
  hasUpdateTrigger : Bool := false
  appliedMeta?     : Option AppliedTableMeta := none
deriving Inhabited

structure LiveDbCatalog where
  extensions       : List String := []
  tables           : List LiveTable := []
  appliedHash?     : Option String := none
  appliedCopyHash? : Option String := none
  appliedBackfills : List String := []
  hasAuthUsers     : Bool := false
deriving Inhabited

def LiveTable.ofTableSchema (t : TableSchema) : LiveTable :=
  { name := t.name.raw,
    columns := t.columns.map fun c => { name := c.name.raw, pgType := c.colType.render, colType? := some c.colType, nullable := c.nullable, hasDefault := false },
    primaryKey := t.effectivePk,
    uniques := t.columns.filterMap fun c => if c.isUnique && !c.isPrimaryKey then some { name := uqConName t.name.raw c.name.raw, cols := [c.name.raw] } else none,
    foreignKeys := t.columns.filterMap fun c => c.references?.map fun (rt, rc) =>
      { name := fkConName t.name.raw c.name.raw, col := c.name.raw, refTable := rt.raw, refCol := rc.raw, onDelete := c.onDelete, validated := true },
    checks := (t.checks.zipIdx.map fun (expr, i) => { name := t.chkName i, expr, validated := true, cols := [] }) ++
      (t.columns.filterMap fun c => c.checkSql?.map fun expr => { name := colChkConName t.name.raw c.name.raw, expr, validated := true, cols := [c.name.raw] }),
    indexes := t.indexes.zipIdx.map fun (idx, i) => { name := t.idxName i, isUnique := idx.isUnique, isValid := true },
    rlsEnabled := t.hasAnyRls, rlsForced := t.hasAnyRls,
    policyNames := t.expectedRlsPolicies, hasUpdateTrigger := t.rlsUpdateTrigger?.isSome,
    appliedMeta? := some t.toAppliedMeta }

def LiveDbCatalog.ofSchemaSnap (snap : DbSchemaSnap) : LiveDbCatalog :=
  { extensions := snap.extensions, tables := snap.tables.map LiveTable.ofTableSchema,
    appliedHash? := some snap.schemaHash, appliedCopyHash? := some snap.schemaHash,
    appliedBackfills := snap.backfills.map BackfillSpec.hash, hasAuthUsers := snap.hasAuthUsers }

/-! ### 4. Rename Specs, Validation & FK Topological Sort -/

structure RenameSpec where
  table  : String
  oldCol : String
  newCol : String
deriving Inhabited

/-- Parse `table.old_col=new_col` while enforcing SQL-safe identifiers on all 3 parts. -/
def parseRenameSpec (raw : String) : Except String RenameSpec := do
  let [lhs, rhs] := raw.splitOn "=" | throw s!"invalid `--rename` spec `{raw}` (expected `table.old_col=new_col`)"
  let [tbl, oldCol] := lhs.splitOn "." | throw s!"invalid `--rename` spec `{raw}` (expected `table.old_col=new_col`)"
  let (t, o, n) := (Qed.Str.trim tbl, Qed.Str.trim oldCol, Qed.Str.trim rhs)
  if !isSafeSqlIdent t then throw s!"invalid table identifier `{t}` in `--rename`"
  if !isSafeSqlIdent o then throw s!"invalid old column identifier `{o}` in `--rename`"
  if !isSafeSqlIdent n then throw s!"invalid new column identifier `{n}` in `--rename`"
  if o == n then throw s!"rename source and target column are identical (`{t}.{o}`)"
  return { table := t, oldCol := o, newCol := n }

private def validateOneRename (live : LiveDbCatalog) (target : DbSchemaSnap) (r : RenameSpec) : Except String Unit := do
  let pfx := s!"`--rename {r.table}.{r.oldCol}={r.newCol}`"
  let some tgtTbl := target.tables.find? (·.name.raw == r.table) | throw s!"{pfx}: unknown table `{r.table}` in compiled schema of `{target.name}`"
  if !tgtTbl.columns.any (·.name.raw == r.newCol) then throw s!"{pfx}: target column `{r.table}.{r.newCol}` does not exist in compiled schema"
  let some liveTbl := live.tables.find? (·.name == r.table) | throw s!"{pfx}: table `{r.table}` does not exist in live/source database"
  if !liveTbl.columns.any (·.name == r.oldCol) then
    let hint := if liveTbl.columns.any (·.name == r.newCol) then s!" (column `{r.newCol}` already exists; omit `--rename` if already applied)" else ""
    throw s!"{pfx}: source column `{r.table}.{r.oldCol}` not found in live/source database{hint}"
  if liveTbl.columns.any (·.name == r.newCol) then throw s!"{pfx}: destination column `{r.table}.{r.newCol}` already exists in live/source database"

private def validateRenameList (live : LiveDbCatalog) (target : DbSchemaSnap) : List RenameSpec → Except String Unit
  | [] => .ok () | r :: rs => do validateOneRename live target r; validateRenameList live target rs

/-- Validate every `--rename` spec against both live and target schemas fail-fast. -/
def validateRenames (live : LiveDbCatalog) (target : DbSchemaSnap) (renames : List RenameSpec) : Except String Unit := do
  let rec checkDup (seenOld seenNew : List (String × String)) : List RenameSpec → Except String Unit
    | [] => .ok ()
    | r :: rs => do
        if seenOld.contains (r.table, r.oldCol) then throw s!"duplicate `--rename` source column `{r.table}.{r.oldCol}`"
        if seenNew.contains (r.table, r.newCol) then throw s!"duplicate `--rename` target column `{r.table}.{r.newCol}`"
        checkDup ((r.table, r.oldCol) :: seenOld) ((r.table, r.newCol) :: seenNew) rs
  checkDup [] [] renames
  validateRenameList live target renames

def tableRefsTable (t : TableSchema) (parentName : String) : Bool :=
  t.name.raw != parentName && t.columns.any fun c => match c.references? with | some (rt, _) => rt.raw == parentName | none => false

private def tableExternalDeps (remNames : List String) (t : TableSchema) : List String :=
  t.columns.filterMap fun c => match c.references? with
    | some (rt, _) => if rt.raw != t.name.raw && remNames.contains rt.raw then some rt.raw else none
    | none => none

private def topoSortAux : Nat → List TableSchema → List TableSchema → List TableSchema × Bool
  | 0, rem, acc => (acc ++ rem, !rem.isEmpty)
  | _, [], acc => (acc, false)
  | fuel + 1, rem, acc =>
      let remNames := rem.map (·.name.raw)
      let (ready, blocked) := rem.partition fun t => (tableExternalDeps remNames t).isEmpty
      if ready.isEmpty then (acc ++ blocked, true) else topoSortAux fuel blocked (acc ++ ready)

/-- Topologically sort tables so FK parents precede children. Returns `(ordered, hasCycle)`. -/
def topoSortTables (tables : List TableSchema) : List TableSchema × Bool := topoSortAux (tables.length + 1) tables []

/-! ### 5. Deep Schema Diff, Hazard Classification & Pre-Flight Checks -/

inductive HazardKind where | safeOnline | tableLock | dataValidation | rollingDeployBreak | destructive | encryptedAadChange deriving Inhabited

def HazardKind.label : HazardKind → String
  | .safeOnline => "safe-online" | .tableLock => "table-lock" | .dataValidation => "data-validation"
  | .rollingDeployBreak => "rolling-deploy-break" | .destructive => "destructive" | .encryptedAadChange => "encrypted-aad"

inductive MigrationMode where | online | atomic deriving Inhabited, BEq
def MigrationMode.toString : MigrationMode → String | .online => "online" | .atomic => "atomic"

inductive SchemaOp where
  | createExtension    (ext : String)
  | ensureAuthUsers
  | createTable        (table : TableSchema) (deferFks : Bool := false)
  | dropTable          (table : String)
  | renameColumn       (table oldName newName : String) (isEncrypted : Bool := false)
  | addColumn          (table : SqlIdent) (col : ColumnSchema) (defaultSql? : Option String := none)
  | dropColumn         (table col : String)
  | alterColumnType    (table col fromType : String) (toType : SqlColType)
                       (rlsDropPols : List String := []) (rlsRestore? : Option TableSchema := none)
  | setColumnNotNull   (table col : String)
  | dropColumnNotNull  (table col : String)
  | changePrimaryKey   (table : String) (oldPk newPk : List String)
  | addUnique          (table col : String) (dropInvalidFirst : Bool := false)
  | addForeignKey      (table col refTable refCol : String) (onDelete : OnDeleteAction := .noAction)
  | addCheck           (table chkName expr : String)
  | dropConstraint     (table conName : String)
  | validateConstraint (table conName : String)
  | createIndex        (table : SqlIdent) (idxName : String) (index : IndexSchema)
  | rebuildInvalidIdx  (table : SqlIdent) (idxName : String) (index : IndexSchema)
  | replaceIndex       (table : SqlIdent) (idxName : String) (index : IndexSchema)
  | dropIndex          (table idxName : String)
  | runBackfill        (spec : BackfillSpec)
  | syncRls            (table : TableSchema) (extraDropPolicies : List String := [])
deriving Inhabited

def SchemaOp.hazards : SchemaOp → List HazardKind
  | .createExtension _ | .ensureAuthUsers | .createTable _ _ | .dropColumnNotNull _ _
  | .createIndex _ _ _ | .rebuildInvalidIdx _ _ _ | .replaceIndex _ _ _ => [.safeOnline]
  | .addColumn _ col def? => if col.nullable || def?.isSome || col.safeDefaultSql.isSome then [.safeOnline] else [.tableLock, .dataValidation, .rollingDeployBreak]
  | .dropTable _ | .dropColumn _ _ => [.destructive, .rollingDeployBreak, .tableLock]
  | .dropIndex _ _ => [.destructive]
  | .renameColumn _ _ _ isEnc => if isEnc then [.tableLock, .rollingDeployBreak, .encryptedAadChange] else [.tableLock, .rollingDeployBreak]
  | .alterColumnType _ _ _ _ _ _ | .changePrimaryKey _ _ _ => [.tableLock, .dataValidation, .rollingDeployBreak]
  | .setColumnNotNull _ _ => [.dataValidation, .rollingDeployBreak]
  | .addUnique _ _ _ | .addForeignKey _ _ _ _ _ | .addCheck _ _ _ | .validateConstraint _ _ | .runBackfill _ => [.dataValidation]
  | .dropConstraint _ _ | .syncRls _ _ => [.tableLock]

def SchemaOp.isDestructive : SchemaOp → Bool | .dropTable _ | .dropColumn _ _ | .dropIndex _ _ => true | _ => false

def SchemaOp.isBreaking : SchemaOp → Bool
  | .dropTable _ | .dropColumn _ _ | .renameColumn _ _ _ _ | .alterColumnType _ _ _ _ _ _
  | .setColumnNotNull _ _ | .changePrimaryKey _ _ _ => true
  | .addColumn _ col def? => !(col.isAdditiveSafe || (def?.isSome && col.nullable == false && !col.isPrimaryKey && !col.isUnique && col.references?.isNone && col.checkSql?.isNone))
  | _ => false

def SchemaOp.phase : SchemaOp → Nat
  | .createExtension _ | .ensureAuthUsers => 0 | .createTable _ _ => 1 | .renameColumn _ _ _ _ => 2
  | .addColumn _ _ _ => 3 | .runBackfill _ => 4 | .dropConstraint _ _ | .dropColumnNotNull _ _ => 5
  | .alterColumnType _ _ _ _ _ _ => 6
  | .setColumnNotNull _ _ | .addUnique _ _ _ | .addForeignKey _ _ _ _ _ | .addCheck _ _ _ | .validateConstraint _ _ | .changePrimaryKey _ _ _ => 7
  | .rebuildInvalidIdx _ _ _ | .replaceIndex _ _ _ | .createIndex _ _ _ => 8 | .syncRls _ _ => 9
  | .dropIndex _ _ | .dropColumn _ _ | .dropTable _ => 10

def SchemaOp.summary : SchemaOp → String
  | .createExtension e => s!"CREATE EXTENSION \"{e}\""
  | .ensureAuthUsers => "CREATE TABLE \"_qed_auth_users\""
  | .createTable t deferFks => s!"CREATE TABLE \"{t.name.raw}\" ({t.columns.length} columns{if deferFks then ", FKs deferred" else ""})"
  | .dropTable t => s!"DROP TABLE \"{t}\""
  | .renameColumn t o n enc => s!"RENAME COLUMN \"{t}\".\"{o}\" -> \"{n}\"{if enc then " (re-encrypts AEAD)" else ""}"
  | .addColumn t c _ => s!"ADD COLUMN \"{t.raw}\".\"{c.name.raw}\" {c.colType.render}{if c.nullable then "" else " NOT NULL"}"
  | .dropColumn t c => s!"DROP COLUMN \"{t}\".\"{c}\""
  | .alterColumnType t c f toT _ _ => s!"ALTER COLUMN \"{t}\".\"{c}\" TYPE {f} -> {toT.render}"
  | .setColumnNotNull t c => s!"SET NOT NULL \"{t}\".\"{c}\""
  | .dropColumnNotNull t c => s!"DROP NOT NULL \"{t}\".\"{c}\""
  | .changePrimaryKey t oldPk newPk => s!"CHANGE PRIMARY KEY \"{t}\" ({", ".intercalate oldPk}) -> ({", ".intercalate newPk})"
  | .addUnique t c _ => s!"ADD UNIQUE \"{t}\".\"{c}\""
  | .addForeignKey t c rt rc _ => s!"ADD FOREIGN KEY \"{t}\".\"{c}\" -> \"{rt}\"(\"{rc}\")"
  | .addCheck t cn _ => s!"ADD CHECK \"{t}\".\"{cn}\" (NOT VALID + VALIDATE)"
  | .dropConstraint t cn => s!"DROP CONSTRAINT \"{t}\".\"{cn}\""
  | .validateConstraint t cn => s!"VALIDATE CONSTRAINT \"{t}\".\"{cn}\""
  | .createIndex t n _ => s!"CREATE INDEX \"{n}\" ON \"{t.raw}\""
  | .rebuildInvalidIdx t n _ => s!"REBUILD INVALID INDEX \"{n}\" ON \"{t.raw}\""
  | .replaceIndex t n _ => s!"REPLACE INDEX \"{n}\" ON \"{t.raw}\""
  | .dropIndex t n => s!"DROP INDEX \"{n}\" (on \"{t}\")"
  | .runBackfill b => s!"BACKFILL \"{b.table}\""
  | .syncRls t _ => s!"SYNC RLS & TRIGGERS on \"{t.name.raw}\""

structure PreFlightCheck where
  label           : String
  table           : String
  sql             : String
  dryRunSql?      : Option String := none
  deferredReason? : Option String := none
deriving Inhabited

structure MigrationPlan where
  dbName             : String
  targetHash         : String
  ops                : List SchemaOp := []
  preFlightChecks    : List PreFlightCheck := []
  warnings           : List String := []
  hasDestructive     : Bool := false
  hasBreaking        : Bool := false
  hasPkRewrite       : Bool := false
  hasEncryptedRename : Bool := false
deriving Inhabited

def MigrationPlan.isEmpty (p : MigrationPlan) : Bool := p.ops.isEmpty

private def indexDefMatchesMethod (defSql : String) (m : IndexMethod) : Bool :=
  let lo := defSql.toLower
  match m with
  | .btree => lo.contains "using btree"
  | .gin | .trgm | .search _ => lo.contains "using gin"
  | .hnsw _ => lo.contains "using hnsw"
  | .ivfflat _ => lo.contains "using ivfflat"

private def extraQedPolicies (liveTbl : LiveTable) (target : TableSchema) : List String :=
  let wantPols := target.expectedRlsPolicies
  liveTbl.policyNames.filter fun pn => isQedPolicyName target.name.raw pn && !wantPols.contains pn

private def needsRlsSync (liveTbl : LiveTable) (target : TableSchema) (hashChanged : Bool) : Bool :=
  let extraPols := extraQedPolicies liveTbl target
  if target.hasAnyRls then
    let rlsChanged := liveTbl.appliedMeta?.elim hashChanged (·.rlsHash != target.rlsHash)
    !liveTbl.rlsEnabled || !liveTbl.rlsForced || target.expectedRlsPolicies.any (!liveTbl.policyNames.contains ·) ||
      !extraPols.isEmpty || liveTbl.hasUpdateTrigger != target.rlsUpdateTrigger?.isSome || rlsChanged
  else
    liveTbl.rlsEnabled || liveTbl.rlsForced || liveTbl.hasUpdateTrigger || !extraPols.isEmpty

private def diffCheckConstraint (tbl : TableSchema) (targetCon expr : String) (liveChk? : Option LiveCheck)
    (prevExpr? : Option String) (deferred? : Option String) (lblAdd lblRep lblVal : String) :
    List SchemaOp × List PreFlightCheck :=
  let mkPre (label : String) : PreFlightCheck :=
    { label, table := tbl.name.raw, sql := s!"SELECT COUNT(*) FROM {tbl.name.quoteIdent} WHERE NOT ({expr})", deferredReason? := deferred? }
  match liveChk? with
  | none => ([.addCheck tbl.name.raw targetCon expr], [mkPre lblAdd])
  | some lc =>
      if prevExpr?.any (· != expr) then ([.dropConstraint tbl.name.raw lc.name, .addCheck tbl.name.raw targetCon expr], [mkPre lblRep])
      else if !lc.validated then ([.validateConstraint tbl.name.raw lc.name], [mkPre lblVal])
      else ([], [])

private def diffOneTable (liveTbl : LiveTable) (target : TableSchema) (renames : List RenameSpec)
    (encCols : List EncColMeta) (hashChanged hasTblBackfill : Bool) : List SchemaOp × List PreFlightCheck × List String :=
  let tName := target.name.raw
  let renameOps := (renames.filter (·.table == tName)).filterMap fun r =>
    if liveTbl.columns.any (·.name == r.oldCol) && target.columns.any (·.name.raw == r.newCol) && !liveTbl.columns.any (·.name == r.newCol) then
      some (SchemaOp.renameColumn tName r.oldCol r.newCol (encCols.any (·.colName == r.newCol)))
    else none
  let renamedPairs : List (String × String) := renameOps.filterMap fun | .renameColumn _ o n _ => some (o, n) | _ => none
  let renamedOlds := renamedPairs.map Prod.fst
  let findLiveCol (cn : String) : Option LiveColumn := match renamedPairs.find? (·.2 == cn) with
    | some (o, _) => liveTbl.columns.find? fun c => c.name == o
    | none => liveTbl.columns.find? fun c => c.name == cn
  let bfReason? := if hasTblBackfill then some s!"table `{tName}` has a pending backfill in this migration" else none
  let appChecks := (liveTbl.appliedMeta?.map (·.checks)).getD []
  let appColChks := (liveTbl.appliedMeta?.map (·.colChks)).getD []
  let appIdxSpecs := (liveTbl.appliedMeta?.map (·.idxSpecs)).getD []
  let wantChkNames := target.checks.zipIdx.map fun (_, i) => target.chkName i
  let isTblCheckCon (cn : String) := cn.startsWith "qed_chk_" || wantChkNames.contains cn || appChecks.any (·.1 == cn)
  let (colOps, colChecks, addedCols) := target.columns.foldl (init := (([] : List SchemaOp), ([] : List PreFlightCheck), ([] : List String))) fun (ops, chks, added) col =>
    let cn := col.name.raw
    match findLiveCol cn with
    | none =>
        let fkOps : List SchemaOp := col.references?.elim [] fun (rt, rc) => [.addForeignKey tName cn rt.raw rc.raw col.onDelete]
        let uqOps : List SchemaOp := if col.isUnique && !col.isPrimaryKey then [.addUnique tName cn] else []
        (ops ++ [SchemaOp.addColumn target.name col col.safeDefaultSql] ++ fkOps ++ uqOps, chks, added ++ [cn])
    | some lc =>
        let liveCol := lc.name; let isRenamed := liveCol != cn
        let typeMatched := lc.colType?.elim (col.colType.isSameAsPg lc.pgType) (· == col.colType)
        let tyOps : List SchemaOp := if typeMatched then [] else if !liveTbl.policyNames.isEmpty then
          [.alterColumnType tName cn lc.pgType col.colType liveTbl.policyNames (some target)]
          else [.alterColumnType tName cn lc.pgType col.colType]
        let mkColPre (label : String) (mkSql : String → String) : PreFlightCheck :=
          { label, table := tName, sql := mkSql col.name.quoteIdent,
            dryRunSql? := if isRenamed then some (mkSql (quotePgIdent liveCol)) else none, deferredReason? := bfReason? }
        let (nnOps, nnChks) : List SchemaOp × List PreFlightCheck :=
          if lc.nullable && !col.nullable then
            ([.setColumnNotNull tName cn], [mkColPre s!"non-null check on {tName}.{cn}" fun q => s!"SELECT COUNT(*) FROM {target.name.quoteIdent} WHERE {q} IS NULL"])
          else if !lc.nullable && col.nullable then ([.dropColumnNotNull tName cn], []) else ([], [])
        let liveColUqs := liveTbl.uniques.filter fun u => u.cols == [liveCol]
        let uqName := uqConName tName cn
        let hasInvalidUq := liveTbl.indexes.any fun li => (li.name == uqName || li.name == uqConName tName liveCol) && !li.isValid
        let (uqOps, uqChks) : List SchemaOp × List PreFlightCheck :=
          if col.isUnique && !col.isPrimaryKey then
            if liveColUqs.isEmpty then
              ([.addUnique tName cn hasInvalidUq], [mkColPre s!"uniqueness check on {tName}.{cn}" fun q =>
                s!"SELECT COUNT(*) FROM (SELECT 1 FROM {target.name.quoteIdent} WHERE {q} IS NOT NULL GROUP BY {q} HAVING COUNT(*) > 1) AS _qed_dup"])
            else ([], [])
          else if !col.isUnique && !col.isPrimaryKey then (liveColUqs.map fun u => .dropConstraint tName u.name, []) else ([], [])
        let liveColFks := liveTbl.foreignKeys.filter fun fk => fk.col == liveCol
        let (fkOps, fkChks) : List SchemaOp × List PreFlightCheck := match col.references? with
          | none => (liveColFks.map fun fk => .dropConstraint tName fk.name, [])
          | some (rt, rc) =>
              let (matching, mismatched) := liveColFks.partition fun fk => fk.refTable == rt.raw && fk.refCol == rc.raw && fk.onDelete == col.onDelete
              let dropMis := mismatched.map fun fk => SchemaOp.dropConstraint tName fk.name
              let fkPre := mkColPre s!"foreign key check on {tName}.{cn} -> {rt.raw}({rc.raw})" fun q =>
                s!"SELECT COUNT(*) FROM {target.name.quoteIdent} AS _c WHERE _c.{q} IS NOT NULL AND NOT EXISTS (SELECT 1 FROM {rt.quoteIdent} AS _p WHERE _p.{rc.quoteIdent} = _c.{q})"
              match matching with
              | [] => (dropMis ++ [.addForeignKey tName cn rt.raw rc.raw col.onDelete], [fkPre])
              | fk :: _ => if fk.validated then (dropMis, []) else (dropMis ++ [.validateConstraint tName fk.name], [fkPre])
        let matchColChks := liveTbl.checks.filter fun c =>
          isColCheckName tName liveCol c.name || isColCheckName tName cn c.name || (!isTblCheckCon c.name && (c.cols == [liveCol] || c.cols == [cn]))
        let prevColChk? := (appColChks.lookup liveCol).orElse fun _ => appColChks.lookup cn
        let (cChkOps, cChkPre) : List SchemaOp × List PreFlightCheck := match col.checkSql? with
          | none => (matchColChks.map fun c => .dropConstraint tName c.name, [])
          | some expr =>
              let tCon := colChkConName tName cn
              let def? := if !typeMatched || isRenamed || hasTblBackfill then some s!"column `{tName}.{cn}` has pending type/rename/backfill change" else none
              let lbl := s!"column check `{tCon}` on {tName}.{cn}"
              diffCheckConstraint target tCon expr matchColChks.head? prevColChk? def? lbl lbl lbl
        (ops ++ tyOps ++ nnOps ++ uqOps ++ fkOps ++ cChkOps, chks ++ nnChks ++ uqChks ++ fkChks ++ cChkPre, added)
  let dropColOps : List SchemaOp := liveTbl.columns.filterMap fun lc =>
    if renamedOlds.contains lc.name || target.columns.any (·.name.raw == lc.name) then none else some (.dropColumn tName lc.name)
  let effectiveLivePk := liveTbl.primaryKey.map fun c => (renamedPairs.find? (·.1 == c)).elim c Prod.snd
  let pkOps : List SchemaOp := if effectiveLivePk == target.effectivePk then [] else [.changePrimaryKey tName liveTbl.primaryKey target.effectivePk]
  let anyTypeChanged := colOps.any fun | .alterColumnType _ _ _ _ _ _ => true | _ => false
  let tblChkDeferred? := if !addedCols.isEmpty || !renameOps.isEmpty || hasTblBackfill || anyTypeChanged then
    some s!"table `{tName}` has pending column/type/backfill changes in this migration" else none
  let (chkOps, chkPre) := target.checks.zipIdx.foldl (init := (([] : List SchemaOp), ([] : List PreFlightCheck))) fun (ops, pre) (expr, i) =>
    let cn := target.chkName i
    let (o, p) := diffCheckConstraint target cn expr (liveTbl.checks.find? (·.name == cn)) (appChecks.lookup cn) tblChkDeferred?
      s!"check constraint `{cn}` on {tName}" s!"replace CHECK `{cn}` on {tName}" s!"validate CHECK `{cn}` on {tName}"
    (ops ++ o, pre ++ p)
  let dropChkOps : List SchemaOp := liveTbl.checks.filterMap fun lc =>
    if (lc.name.startsWith s!"qed_chk_{tName}_" || appChecks.any (·.1 == lc.name)) && !wantChkNames.contains lc.name then some (.dropConstraint tName lc.name) else none
  let idxOps : List SchemaOp := target.indexes.zipIdx.filterMap fun (idx, i) =>
    let iname := target.idxName i
    match liveTbl.indexes.find? (·.name == iname) with
    | none => some (.createIndex target.name iname idx)
    | some li =>
        if !li.isValid then some (.rebuildInvalidIdx target.name iname idx)
        else
          let specChanged := (appIdxSpecs.lookup iname).elim (!li.defSql.isEmpty && !indexDefMatchesMethod li.defSql idx.method) (· != idx.specHash)
          if li.isUnique != idx.isUnique || specChanged then some (.replaceIndex target.name iname idx) else none
  let dropIdxOps : List SchemaOp := liveTbl.indexes.filterMap fun li =>
    if (li.name.startsWith s!"idx_{tName}_" || appIdxSpecs.any (·.1 == li.name)) && !target.indexNames.contains li.name then some (.dropIndex tName li.name) else none
  let rlsAlreadySynced := colOps.any fun | .alterColumnType _ _ _ _ _ (some _) => true | _ => false
  let rlsOps : List SchemaOp := if !rlsAlreadySynced && needsRlsSync liveTbl target hashChanged then [.syncRls target (extraQedPolicies liveTbl target)] else []
  let warns := if !dropColOps.isEmpty && renameOps.isEmpty && !addedCols.isEmpty then
    let dropped := dropColOps.filterMap fun | .dropColumn _ c => some c | _ => none
    [s!"table `{tName}` drops ({", ".intercalate dropped}) and adds ({", ".intercalate addedCols}); if this is a rename, pass `--rename {tName}.<old>=<new>`"]
  else []
  (renameOps ++ colOps ++ pkOps ++ chkOps ++ dropChkOps ++ idxOps ++ dropIdxOps ++ dropColOps ++ rlsOps, colChecks ++ chkPre, warns)

private def sortOpsByPhase (ops : List SchemaOp) : List SchemaOp :=
  (List.range 11).flatMap fun ph => ops.filter (·.phase == ph)

/-- Compute a complete migration plan from a live catalog (or baseline snapshot) to a target `DbSchemaSnap`. -/
def planMigration (live : LiveDbCatalog) (target : DbSchemaSnap) (renames : List RenameSpec := []) : MigrationPlan :=
  let targetHash := target.schemaHash
  let hashChanged := live.appliedHash? != some targetHash
  let extOps : List SchemaOp := target.extensions.filterMap fun e => if isSafeExtName e && !live.extensions.contains e then some (.createExtension e) else none
  let authOps : List SchemaOp := if target.hasAuthUsers && !live.hasAuthUsers then [.ensureAuthUsers] else []
  let pendingBackfills := target.backfills.filter fun bf => !live.appliedBackfills.contains bf.hash
  let (orderedTables, hasCycle) := topoSortTables target.tables
  let (tblOps, preChecks, tblWarns) := orderedTables.foldl (init := (([] : List SchemaOp), ([] : List PreFlightCheck), ([] : List String))) fun (ops, pre, ws) t =>
    match live.tables.find? (·.name == t.name.raw) with
    | none =>
        let deferredFkOps : List SchemaOp := if !hasCycle then [] else t.columns.filterMap fun c => c.references?.map fun (rt, rc) => .addForeignKey t.name.raw c.name.raw rt.raw rc.raw c.onDelete
        let idxs : List SchemaOp := t.indexes.zipIdx.map fun (idx, i) => .createIndex t.name (t.idxName i) idx
        let rls : List SchemaOp := if t.hasAnyRls then [.syncRls t []] else []
        (ops ++ [.createTable t hasCycle] ++ deferredFkOps ++ idxs ++ rls, pre, ws)
    | some lt =>
        let (o, p, w) := diffOneTable lt t renames ((target.encCols.lookup t.name.raw).getD []) hashChanged (pendingBackfills.any (·.table == t.name.raw))
        (ops ++ o, pre ++ p, ws ++ w)
  let dropCandidates := live.tables.filter fun lt => !(internalTableNames.contains lt.name || target.tables.any (·.name.raw == lt.name))
  let rec orderDrops : Nat → List LiveTable → List LiveTable → List LiveTable
    | 0, rem, acc => acc ++ rem | _, [], acc => acc
    | fuel + 1, rem, acc =>
        let (leaves, parents) := rem.partition fun t => !rem.any fun other => other.name != t.name && other.foreignKeys.any (·.refTable == t.name)
        if leaves.isEmpty then acc ++ parents else orderDrops fuel parents (acc ++ leaves)
  let dropTblOps : List SchemaOp := (orderDrops (dropCandidates.length + 1) dropCandidates []).map fun lt => .dropTable lt.name
  let allOps := sortOpsByPhase (extOps ++ authOps ++ tblOps ++ (pendingBackfills.map .runBackfill) ++ dropTblOps)
  { dbName := target.name, targetHash, ops := allOps, preFlightChecks := preChecks,
    warnings := (if hasCycle then ["foreign key cycle detected among tables; circular FKs are deferred after table creation"] else []) ++ tblWarns,
    hasDestructive := allOps.any SchemaOp.isDestructive, hasBreaking := allOps.any SchemaOp.isBreaking,
    hasPkRewrite := allOps.any fun | .changePrimaryKey _ _ _ => true | _ => false,
    hasEncryptedRename := allOps.any fun | .renameColumn _ _ _ true => true | _ => false }

/-- Validate all `--rename` specs fail-fast before computing the migration plan. -/
def planMigrationChecked (live : LiveDbCatalog) (target : DbSchemaSnap) (renames : List RenameSpec := []) : Except String MigrationPlan := do
  validateRenames live target renames
  return planMigration live target renames

/-- Fast read-only startup compatibility check for prod containers. -/
def verifyRuntimeCompat (live : LiveDbCatalog) (cfg : DbConfig) (requireAuthUsers : Bool := false) : List String :=
  let extErrs := cfg.extensions.filterMap fun e => if !live.extensions.contains e then some s!"missing required extension `{e}`" else none
  let authErrs := if requireAuthUsers && !live.hasAuthUsers then ["missing required table `_qed_auth_users`"] else []
  let tblErrs := cfg.tables.flatMap fun t =>
    match live.tables.find? (·.name == t.name.raw) with
    | none => [s!"missing required table `{t.name.raw}`"]
    | some lt =>
        let colErrs := t.columns.flatMap fun c =>
          match lt.columns.find? (·.name == c.name.raw) with
          | none => [s!"missing required column `{t.name.raw}.{c.name.raw}`"]
          | some lc =>
              let tyOk := lc.colType?.elim (c.colType.isSameAsPg lc.pgType) (· == c.colType)
              (if tyOk then [] else [s!"column `{t.name.raw}.{c.name.raw}` has type `{lc.pgType}`, expected `{c.colType.render}`"]) ++
              (if !c.nullable && lc.nullable then [s!"column `{t.name.raw}.{c.name.raw}` is nullable in DB, expected NOT NULL"]
               else if c.nullable && !lc.nullable then [s!"column `{t.name.raw}.{c.name.raw}` is NOT NULL in DB, expected nullable"] else [])
        let extraNotNullErrs := lt.columns.filterMap fun lc =>
          if !t.columns.any (·.name.raw == lc.name) && !lc.nullable && !lc.hasDefault then
            some s!"extra column `{t.name.raw}.{lc.name}` is NOT NULL without DEFAULT (inserts from this binary will fail)" else none
        let extraPols := extraQedPolicies lt t
        let rlsErrs :=
          if t.hasAnyRls then
            (if !lt.rlsEnabled || !lt.rlsForced then [s!"table `{t.name.raw}` does not have FORCE ROW LEVEL SECURITY enabled"] else []) ++
            (if t.expectedRlsPolicies.any (!lt.policyNames.contains ·) then [s!"table `{t.name.raw}` is missing required RLS policies"] else []) ++
            (if !extraPols.isEmpty then [s!"table `{t.name.raw}` has stale Qed RLS policies ({", ".intercalate extraPols})"] else []) ++
            (if t.rlsUpdateTrigger?.isSome && !lt.hasUpdateTrigger then [s!"table `{t.name.raw}` is missing required RLS update trigger"] else [])
          else if lt.rlsEnabled || lt.rlsForced then [s!"table `{t.name.raw}` has ROW LEVEL SECURITY enabled in DB, but schema declares no RLS policies"] else []
        colErrs ++ extraNotNullErrs ++ rlsErrs
  extErrs ++ authErrs ++ tblErrs

/-! ### 6. PostgreSQL DDL / SQL Plan Rendering (`online` vs `atomic`) & SQL Splitter -/

private def renderAddColSql (tbl : SqlIdent) (col : ColumnSchema) (def? : Option String) : String :=
  let defClause := (def?.orElse fun _ => col.safeDefaultSql).elim "" (" DEFAULT " ++ ·)
  let checkClause := col.checkSql?.elim "" (" CHECK (" ++ · ++ ")")
  "ALTER TABLE " ++ tbl.quoteIdent ++ " ADD COLUMN IF NOT EXISTS " ++ col.name.quoteIdent ++ " " ++
    col.colType.render ++ (if col.nullable then "" else " NOT NULL") ++ defClause ++ checkClause

private def wrapDoIfNoConstraint (pfx tbl conName stmt : String) : String :=
  let body := s!"BEGIN IF NOT EXISTS (SELECT 1 FROM pg_constraint WHERE conname = '{escapeSqlLit conName}' AND conrelid = '{escapeSqlLit (quotePgIdent tbl)}'::regclass) THEN {stmt}; END IF; END"
  let tag := mkDollarTag pfx body
  s!"DO {tag} {body} {tag}"

/-- Individual executable SQL step: `outsideTx = true` for `CONCURRENTLY` / `VALIDATE CONSTRAINT`. -/
structure SqlExecStep where
  label     : String
  sql       : String
  outsideTx : Bool := false
  useLockTo : Bool := true
deriving Inhabited

def SchemaOp.toSqlSteps (mode : MigrationMode) (op : SchemaOp) : List SqlExecStep :=
  let q := quotePgIdent; let online := mode == .online
  let st (label sql : String) (outsideTx := false) (useLockTo := true) : SqlExecStep := { label, sql, outsideTx, useLockTo }
  let dropIdx (lbl n : String) := st lbl s!"DROP INDEX {if online then "CONCURRENTLY " else ""}IF EXISTS {q n}" online false
  let addCon (pfx t cn kind clause : String) : List SqlExecStep :=
    let base := wrapDoIfNoConstraint pfx t cn s!"ALTER TABLE {q t} ADD CONSTRAINT {q cn} {clause}{if online then " NOT VALID" else ""}"
    if online then [st s!"add {kind} {cn} (NOT VALID)" base, st s!"validate {kind} {cn}" s!"ALTER TABLE {q t} VALIDATE CONSTRAINT {q cn}" true false]
    else [st s!"add {kind} {cn}" base]
  match op with
  | .createExtension e => [st s!"create extension {e}" s!"CREATE EXTENSION IF NOT EXISTS {q e}" online false]
  | .ensureAuthUsers => [st "create table _qed_auth_users" "CREATE TABLE IF NOT EXISTS \"_qed_auth_users\" (\"sub\" TEXT PRIMARY KEY, \"created_at\" BIGINT NOT NULL)"]
  | .createTable t deferFks => [st s!"create table {t.name.raw}" (t.renderCreateTableWith deferFks)]
  | .dropTable t => [st s!"drop table {t}" s!"DROP TABLE IF EXISTS {q t}"]
  | .renameColumn t o n _ => [st s!"rename column {t}.{o} -> {n}" s!"ALTER TABLE {q t} RENAME COLUMN {q o} TO {q n}"]
  | .addColumn t c def? => [st s!"add column {t.raw}.{c.name.raw}" (renderAddColSql t c def?)]
  | .dropColumn t c => [st s!"drop column {t}.{c}" s!"ALTER TABLE {q t} DROP COLUMN IF EXISTS {q c}"]
  | .alterColumnType t c _ toT rlsDropPols rlsRestore? =>
      let stmts := (rlsDropPols.map fun pn => s!"DROP POLICY IF EXISTS {q pn} ON {q t}") ++
        [s!"ALTER TABLE {q t} ALTER COLUMN {q c} TYPE {toT.render} USING ({q c}::{toT.render})"] ++
        (rlsRestore?.elim [] fun tgt => tgt.renderPostgresRlsSync [])
      [st s!"alter type {t}.{c}" (";\n".intercalate stmts)]
  | .setColumnNotNull t c =>
      let setNn := st s!"set not null {t}.{c}" s!"ALTER TABLE {q t} ALTER COLUMN {q c} SET NOT NULL"
      if !online then [setNn]
      else
        let cn := nnConName t c
        [st s!"add not-null check {t}.{c} (NOT VALID)" (wrapDoIfNoConstraint "qed_nn" t cn s!"ALTER TABLE {q t} ADD CONSTRAINT {q cn} CHECK ({q c} IS NOT NULL) NOT VALID"),
         st s!"validate not-null check {t}.{c}" s!"ALTER TABLE {q t} VALIDATE CONSTRAINT {q cn}" true false,
         setNn, st s!"drop helper check {cn}" s!"ALTER TABLE {q t} DROP CONSTRAINT IF EXISTS {q cn}"]
  | .dropColumnNotNull t c => [st s!"drop not null {t}.{c}" s!"ALTER TABLE {q t} ALTER COLUMN {q c} DROP NOT NULL"]
  | .changePrimaryKey t oldPk newPk =>
      let pkCon := fitPgIdent (t ++ "_pkey")
      [st s!"change primary key on {t}" s!"-- Primary key change on {q t} ({", ".intercalate oldPk} -> {", ".intercalate newPk}); review before applying:\nALTER TABLE {q t} DROP CONSTRAINT IF EXISTS {q pkCon}, ADD PRIMARY KEY ({", ".intercalate (newPk.map q)})"]
  | .addUnique t c dropInvalidFirst =>
      let cn := uqConName t c
      let dropInv := if dropInvalidFirst then [dropIdx s!"drop invalid unique index {cn}" cn] else []
      if !online then dropInv ++ [st s!"add unique {t}.{c}" (wrapDoIfNoConstraint "qed_uq" t cn s!"ALTER TABLE {q t} ADD CONSTRAINT {q cn} UNIQUE ({q c})")]
      else dropInv ++ [st s!"create unique index {cn} CONCURRENTLY" s!"CREATE UNIQUE INDEX CONCURRENTLY IF NOT EXISTS {q cn} ON {q t} ({q c})" true false,
        st s!"attach unique constraint {cn}" (wrapDoIfNoConstraint "qed_uq" t cn s!"ALTER TABLE {q t} ADD CONSTRAINT {q cn} UNIQUE USING INDEX {q cn}")]
  | .addForeignKey t c rt rc onDel => addCon "qed_fk" t (fkConName t c) "FK" s!"FOREIGN KEY ({q c}) REFERENCES {q rt}({q rc}){onDel.render}"
  | .addCheck t cn expr => addCon "qed_chk" t cn "CHECK" s!"CHECK ({expr})"
  | .dropConstraint t cn => [st s!"drop constraint {t}.{cn}" s!"ALTER TABLE {q t} DROP CONSTRAINT IF EXISTS {q cn}"]
  | .validateConstraint t cn => [st s!"validate constraint {cn}" s!"ALTER TABLE {q t} VALIDATE CONSTRAINT {q cn}" online false]
  | .createIndex t n idx => [st s!"create index {n}" (renderCreateIndex t n idx online) online false]
  | .rebuildInvalidIdx t n idx => [dropIdx s!"drop invalid index {n}" n, st s!"recreate index {n}" (renderCreateIndex t n idx online) online false]
  | .replaceIndex t n idx =>
      if !online then [st s!"drop old index {n}" s!"DROP INDEX IF EXISTS {q n}", st s!"recreate index {n}" (renderCreateIndex t n idx false)]
      else
        let tmp := fitPgIdent (n ++ "_qed_new")
        [st s!"clean temp index {tmp}" s!"DROP INDEX CONCURRENTLY IF EXISTS {q tmp}" true false,
         st s!"build replacement index {tmp} CONCURRENTLY" (renderCreateIndex t tmp idx true) true false,
         st s!"drop old index {n} CONCURRENTLY" s!"DROP INDEX CONCURRENTLY IF EXISTS {q n}" true false,
         st s!"rename index {tmp} -> {n}" s!"ALTER INDEX {q tmp} RENAME TO {q n}"]
  | .dropIndex _ n => [dropIdx s!"drop index {n}" n]
  | .runBackfill b => [st s!"backfill {b.table}" s!"-- WARNING: parameterized backfill on {q b.table} cannot execute as static SQL; run `qed migrate` to execute:\n-- {b.sql}" false false]
  | .syncRls t extraDrops =>
      let stmts := t.renderPostgresRlsSync extraDrops
      if stmts.isEmpty then [] else [st s!"sync RLS {t.name.raw}" (";\n".intercalate stmts)]

def MigrationPlan.renderSql (plan : MigrationPlan) (mode : MigrationMode)
    (lockTimeoutMs : Nat := 5000) (stmtTimeoutMs : Nat := 0) : String :=
  if plan.ops.isEmpty then s!"-- Database `{plan.dbName}` is up to date (hash {plan.targetHash}). No SQL to execute.\n"
  else
    let hdr := [
      s!"-- Qed Migration Plan for `{plan.dbName}` (mode: {mode.toString}, target hash: {plan.targetHash})",
      s!"-- Operations: {plan.ops.length}, destructive: {plan.hasDestructive}, breaking: {plan.hasBreaking}"] ++
      (if plan.hasEncryptedRename then ["-- WARNING: This plan includes encrypted column rename(s) requiring AEAD re-encryption; run `qed migrate` instead of raw SQL."] else [])
    let steps := plan.ops.flatMap (·.toSqlSteps mode)
    let body := match mode with
      | .atomic =>
          ["BEGIN;"] ++ (if lockTimeoutMs > 0 then [s!"SET LOCAL lock_timeout = '{lockTimeoutMs}ms';"] else []) ++
            (if stmtTimeoutMs > 0 then [s!"SET LOCAL statement_timeout = '{stmtTimeoutMs}ms';"] else []) ++
            (steps.map fun st => if st.sql.startsWith "-- WARNING:" then s!"-- {st.label}\n{st.sql}" else s!"-- {st.label}\n{st.sql};") ++ ["COMMIT;"]
      | .online =>
          (if stmtTimeoutMs > 0 then [s!"SET statement_timeout = '{stmtTimeoutMs}ms';"] else []) ++
          (steps.map fun st =>
            if st.sql.startsWith "-- WARNING:" then s!"-- {st.label}\n{st.sql}"
            else if st.outsideTx then s!"-- {st.label} [outside tx]\n{st.sql};"
            else if st.useLockTo && lockTimeoutMs > 0 then s!"-- {st.label}\nBEGIN;\nSET LOCAL lock_timeout = '{lockTimeoutMs}ms';\n{st.sql};\nCOMMIT;"
            else s!"-- {st.label}\n{st.sql};") ++
          (if stmtTimeoutMs > 0 then ["RESET statement_timeout;"] else [])
    "\n".intercalate (hdr ++ [""] ++ body) ++ "\n"

def MigrationPlan.formatReport (plan : MigrationPlan) (mode : MigrationMode) : String :=
  if plan.ops.isEmpty then s!"Database `{plan.dbName}`: up to date (hash {plan.targetHash}, 0 steps)"
  else
    "\n".intercalate (
      [s!"Database `{plan.dbName}` ({mode.toString} mode, {plan.ops.length} step(s), hash {plan.targetHash}):"] ++
      (plan.ops.map fun op => s!"  - {op.summary}  [{", ".intercalate (op.hazards.map HazardKind.label)}]") ++
      (if plan.preFlightChecks.isEmpty then [] else [s!"  Pre-flight data checks: {plan.preFlightChecks.length}"]) ++
      (plan.warnings.map fun w => s!"  ! warning: {w}"))

/-! ### 7. Pure PostgreSQL SQL Script Statement Splitter -/

private def isDollarTagChar (c : Char) : Bool :=
  let n := c.toNat; (65 ≤ n && n ≤ 90) || (97 ≤ n && n ≤ 122) || (48 ≤ n && n ≤ 57) || n == 95

private def scanDollarTag : List Char → List Char → Option (List Char × List Char)
  | '$' :: rest, acc => some (('$' :: acc).reverse.cons '$', rest)
  | c :: rest, acc => if isDollarTagChar c then scanDollarTag rest (c :: acc) else none
  | [], _ => none

private inductive SqlLexMode where
  | normal | quote (q : Char) | lineComment | blockComment (depth : Nat) | dollar (tag : List Char)

private def pushStmtIfNonEmpty (hasCode : Bool) (curRev : List Char) (acc : List String) : List String :=
  if !hasCode then acc
  else let s := (String.ofList curRev.reverse).trimAscii.toString; if s.isEmpty then acc else s :: acc

private def splitSqlLoop : SqlLexMode → Bool → List Char → List String → List Char → Nat → List String
  | _, hasCode, curRev, acc, [], _ => (pushStmtIfNonEmpty hasCode curRev acc).reverse
  | _, hasCode, curRev, acc, _, 0 => (pushStmtIfNonEmpty hasCode curRev acc).reverse
  | .normal, hasCode, curRev, acc, c :: rest, fuel + 1 =>
      if c == ';' then splitSqlLoop .normal false [] (pushStmtIfNonEmpty hasCode curRev acc) rest fuel
      else if c == '\'' || c == '"' then splitSqlLoop (.quote c) true (c :: curRev) acc rest fuel
      else if c == '-' then match rest with
        | '-' :: rest2 => splitSqlLoop .lineComment hasCode (if hasCode then '-' :: '-' :: curRev else curRev) acc rest2 fuel
        | _ => splitSqlLoop .normal true (c :: curRev) acc rest fuel
      else if c == '/' then match rest with
        | '*' :: rest2 => splitSqlLoop (.blockComment 1) hasCode (if hasCode then '*' :: '/' :: curRev else curRev) acc rest2 fuel
        | _ => splitSqlLoop .normal true (c :: curRev) acc rest fuel
      else if c == '$' then match scanDollarTag rest [] with
        | some (tag, afterTag) => splitSqlLoop (.dollar tag) true (tag.reverse ++ curRev) acc afterTag fuel
        | none => splitSqlLoop .normal true (c :: curRev) acc rest fuel
      else
        let hc := hasCode || !c.isWhitespace
        splitSqlLoop .normal hc (if hc then c :: curRev else curRev) acc rest fuel
  | .quote q, _, curRev, acc, c :: rest, fuel + 1 =>
      if c == q then match rest with
        | c2 :: rest2 => if c2 == q then splitSqlLoop (.quote q) true (q :: q :: curRev) acc rest2 fuel
                         else splitSqlLoop .normal true (c :: curRev) acc rest fuel
        | [] => splitSqlLoop .normal true (c :: curRev) acc rest fuel
      else splitSqlLoop (.quote q) true (c :: curRev) acc rest fuel
  | .lineComment, hasCode, curRev, acc, c :: rest, fuel + 1 =>
      splitSqlLoop (if c == '\n' then .normal else .lineComment) hasCode (if hasCode then c :: curRev else curRev) acc rest fuel
  | .blockComment depth, hasCode, curRev, acc, c :: rest, fuel + 1 =>
      if c == '/' then match rest with
        | '*' :: rest2 => splitSqlLoop (.blockComment (depth + 1)) hasCode (if hasCode then '*' :: '/' :: curRev else curRev) acc rest2 fuel
        | _ => splitSqlLoop (.blockComment depth) hasCode (if hasCode then c :: curRev else curRev) acc rest fuel
      else if c == '*' then match rest with
        | '/' :: rest2 => splitSqlLoop (if depth ≤ 1 then .normal else .blockComment (depth - 1)) hasCode (if hasCode then '/' :: '*' :: curRev else curRev) acc rest2 fuel
        | _ => splitSqlLoop (.blockComment depth) hasCode (if hasCode then c :: curRev else curRev) acc rest fuel
      else splitSqlLoop (.blockComment depth) hasCode (if hasCode then c :: curRev else curRev) acc rest fuel
  | .dollar tag, _, curRev, acc, cs@(c :: rest), fuel + 1 =>
      if c == '$' then match matchPrefixChars tag cs with
        | some afterTag => splitSqlLoop .normal true (tag.reverse ++ curRev) acc afterTag fuel
        | none => splitSqlLoop (.dollar tag) true (c :: curRev) acc rest fuel
      else splitSqlLoop (.dollar tag) true (c :: curRev) acc rest fuel

/-- Split a PostgreSQL SQL script into individual non-empty statements. -/
def splitSqlStatements (sql : String) : List String :=
  let cs := sql.toList; splitSqlLoop .normal false [] [] cs (cs.length + 1)

/-! ### 8. Pure Verified Proofs -/

private theorem stripArraySuffixRev_append_brackets (cs : List Char) :
    stripArraySuffixRev ((cs ++ ['[', ']']).reverse) = let (d, r) := stripArraySuffixRev cs.reverse; (d + 1, r) := by
  simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append, stripArraySuffixRev]

private theorem parseVectorDim_render (n : Nat) : parseVectorDim? ("VECTOR(" ++ toString n ++ ")") = some n := by
  have hrep : toString n = Nat.repr n := rfl
  unfold parseVectorDim? parseVectorDimChars; rw [hrep]
  simp only [String.toList_append, List.cons_append, List.nil_append,
    show "VECTOR(".toList = ['V', 'E', 'C', 'T', 'O', 'R', '('] from rfl, show ")".toList = [')'] from rfl,
    matchPrefixChars, beq_self_eq_true, ↓reduceIte, Option.orElse_some,
    List.reverse_append, List.reverse_cons, List.reverse_nil, List.reverse_reverse, String.ofList_toList]
  exact Qed.Str.parseNat?_repr n

theorem parsePgType_render : ∀ t : SqlColType, parsePgType t.render = some t
  | .text | .int | .bool | .bytes | .float | .timestamptz | .uuid | .jsonb => rfl
  | .vector n => by
      unfold parsePgType SqlColType.render
      have hrev : ("VECTOR(" ++ toString n ++ ")").toList.reverse = ')' :: ("VECTOR(" ++ toString n).toList.reverse := by
        simp only [String.toList_append, show ")".toList = [')'] from rfl, List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append, List.singleton_append]
      have hstrip : stripArraySuffixRev ("VECTOR(" ++ toString n ++ ")").toList.reverse = (0, ("VECTOR(" ++ toString n ++ ")").toList.reverse) := by rw [hrev]; rfl
      rw [hstrip]
      simp only [List.reverse_reverse, String.ofList_toList, parsePgScalar?, parseVectorDim_render, Option.map_some, wrapArrayDepth]
  | .array e => by
      have ih := parsePgType_render e
      unfold parsePgType at ih ⊢; unfold SqlColType.render
      rw [String.toList_append, show "[]".toList = ['[', ']'] from rfl, stripArraySuffixRev_append_brackets]
      dsimp only at ih ⊢
      cases hs : stripArraySuffixRev e.render.toList.reverse with
      | mk d r =>
          rw [hs] at ih; dsimp only at ih ⊢
          cases hp : parsePgScalar? (String.ofList r.reverse) with
          | none => rw [hp] at ih; cases ih
          | some base => rw [hp] at ih; simp only [Option.map_some, Option.some.injEq] at ih ⊢; simp [wrapArrayDepth, ih]

theorem parseRenameSpec_safe {raw : String} {r : RenameSpec} (h : parseRenameSpec raw = .ok r) :
    isSafeSqlIdent r.table = true ∧ isSafeSqlIdent r.oldCol = true ∧ isSafeSqlIdent r.newCol = true ∧ r.oldCol ≠ r.newCol := by
  unfold parseRenameSpec at h
  rcases h1 : raw.splitOn "=" with _ | ⟨lhs, _ | ⟨rhs, _ | _⟩⟩ <;> simp only [h1] at h <;> try cases h
  rcases h2 : lhs.splitOn "." with _ | ⟨tbl, _ | ⟨oldCol, _ | _⟩⟩ <;> simp only [h2] at h <;> try cases h
  dsimp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
  split at h; · cases h
  split at h; · cases h
  split at h; · cases h
  split at h; · cases h
  cases h; rename_i ht ho hn hne
  refine ⟨by cases h' : isSafeSqlIdent (Str.trim tbl) <;> simp_all,
          by cases h' : isSafeSqlIdent (Str.trim oldCol) <;> simp_all,
          by cases h' : isSafeSqlIdent (Str.trim rhs) <;> simp_all,
          fun heq => by dsimp only at heq; rw [heq, beq_self_eq_true] at hne; exact hne rfl⟩

private theorem takeUtf8Bytes_length_le : ∀ (cs : List Char) (rem : Nat), (takeUtf8Bytes cs rem).length ≤ rem
  | [], _ => Nat.zero_le _
  | c :: cs, rem => by
      unfold takeUtf8Bytes; dsimp only
      have hpos : 0 < c.utf8Size := by unfold Char.utf8Size; dsimp only; split <;> (try split) <;> (try split) <;> omega
      split
      · have ih := takeUtf8Bytes_length_le cs (rem - c.utf8Size); simp only [List.length_cons]; omega
      · exact Nat.zero_le _

theorem fitPgIdent_len_le (s : String) : (fitPgIdent s).length ≤ 63 := by
  unfold fitPgIdent; split
  · rename_i h; exact decide_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1
  · have h8 : (fnv1aHex8 s.toUTF8).length = 8 := by unfold fnv1aHex8 fnv1aHexN; simp [String.length_ofList, List.length_map, List.length_range]
    have h1 := takeUtf8Bytes_length_le s.toList 54
    simp only [String.length_append, String.length_ofList, show "_".length = 1 from rfl, h8]; omega

private theorem pushStmtIfNonEmpty_all {hasCode : Bool} {curRev : List Char} {acc : List String}
    (hacc : ∀ s ∈ acc, s.isEmpty = false) : ∀ s ∈ pushStmtIfNonEmpty hasCode curRev acc, s.isEmpty = false := by
  unfold pushStmtIfNonEmpty; split
  · exact hacc
  · dsimp only; split
    · exact hacc
    · intro s hs; rcases List.mem_cons.1 hs with rfl | hm
      · rename_i hne; exact Bool.eq_false_iff.2 hne
      · exact hacc s hm

private theorem splitSqlLoop_all_nonempty :
    ∀ (fuel : Nat) (mode : SqlLexMode) (hasCode : Bool) (curRev : List Char) (acc : List String) (cs : List Char),
      (∀ s ∈ acc, s.isEmpty = false) → ∀ s ∈ splitSqlLoop mode hasCode curRev acc cs fuel, s.isEmpty = false
  | 0, _, _, _, _, cs, hacc => by cases cs <;> (unfold splitSqlLoop; exact fun s hs => pushStmtIfNonEmpty_all hacc s (List.mem_reverse.1 hs))
  | _ + 1, _, _, _, _, [], hacc => by unfold splitSqlLoop; exact fun s hs => pushStmtIfNonEmpty_all hacc s (List.mem_reverse.1 hs)
  | fuel + 1, mode, hasCode, curRev, acc, c :: rest, hacc => by
      cases mode <;> (unfold splitSqlLoop; repeat (first
        | exact splitSqlLoop_all_nonempty fuel _ _ _ _ _ (pushStmtIfNonEmpty_all hacc)
        | exact splitSqlLoop_all_nonempty fuel _ _ _ _ _ hacc
        | split | dsimp only))

theorem splitSqlStatements_all_nonempty (sql : String) : ∀ s ∈ splitSqlStatements sql, s.isEmpty = false :=
  splitSqlLoop_all_nonempty (sql.toList.length + 1) .normal false [] [] sql.toList (fun _ h => nomatch h)

private theorem topoSortAux_cons (fuel : Nat) (r : TableSchema) (rs acc : List TableSchema) :
    let p : TableSchema → Bool := fun x => (tableExternalDeps ((r :: rs).map (·.name.raw)) x).isEmpty
    topoSortAux (fuel + 1) (r :: rs) acc =
      if ((r :: rs).filter p).isEmpty then (acc ++ (r :: rs).filter (not ∘ p), true)
      else topoSortAux fuel ((r :: rs).filter (not ∘ p)) (acc ++ (r :: rs).filter p) := by
  simp only [topoSortAux, List.partition_eq_filter_filter]

private theorem topoSortAux_mem_iff : ∀ (fuel : Nat) (rem acc : List TableSchema) (t : TableSchema),
    t ∈ (topoSortAux fuel rem acc).1 ↔ t ∈ acc ∨ t ∈ rem
  | 0, _, _, _ => by simp [topoSortAux]
  | _ + 1, [], _, _ => by simp [topoSortAux]
  | fuel + 1, r :: rs, acc, t => by
      rw [topoSortAux_cons]; split
      · rename_i hempty
        have hnil := List.isEmpty_iff.mp hempty
        let p : TableSchema → Bool := fun x => (tableExternalDeps ((r :: rs).map (·.name.raw)) x).isEmpty
        have hfilt : (r :: rs).filter (not ∘ p) = r :: rs :=
          List.filter_eq_self.2 fun x hx => by
            cases hpx : p x
            · simp [Function.comp, hpx]
            · have hm : x ∈ (r :: rs).filter p := List.mem_filter.2 ⟨hx, hpx⟩; rw [hnil] at hm; cases hm
        rw [hfilt]; simp [List.mem_append]
      · rw [topoSortAux_mem_iff fuel]
        simp only [List.mem_append, List.mem_filter, Function.comp, Bool.not_eq_true']
        refine ⟨fun | .inl (.inl ha) => .inl ha | .inl (.inr ⟨hm, _⟩) | .inr ⟨hm, _⟩ => .inr hm, fun
          | .inl ha => .inl (.inl ha)
          | .inr hm => by
              cases hpx : (tableExternalDeps ((r :: rs).map (·.name.raw)) t).isEmpty
              · exact .inr ⟨hm, rfl⟩
              · exact .inl (.inr ⟨hm, rfl⟩)⟩

theorem topoSortTables_mem_iff (tables : List TableSchema) (t : TableSchema) :
    t ∈ (topoSortTables tables).1 ↔ t ∈ tables := by
  simpa [topoSortTables] using topoSortAux_mem_iff (tables.length + 1) tables [] t

private theorem length_filter_add_not {α : Type} (p : α → Bool) :
    ∀ xs : List α, (xs.filter p).length + (xs.filter (not ∘ p)).length = xs.length
  | [] => rfl
  | x :: xs => by have ih := length_filter_add_not p xs; cases h : p x <;> simp [Function.comp, h] <;> omega

private theorem topoSortAux_length : ∀ (fuel : Nat) (rem acc : List TableSchema),
    (topoSortAux fuel rem acc).1.length = acc.length + rem.length
  | 0, _, _ => by simp [topoSortAux]
  | _ + 1, [], _ => by simp [topoSortAux]
  | fuel + 1, r :: rs, acc => by
      rw [topoSortAux_cons]
      have hsum := length_filter_add_not (fun x => (tableExternalDeps ((r :: rs).map (·.name.raw)) x).isEmpty) (r :: rs)
      split
      · rename_i hempty; rw [List.isEmpty_iff.mp hempty] at hsum; simp only [List.length_nil, Nat.zero_add] at hsum; rw [List.length_append, hsum]
      · rw [topoSortAux_length fuel, List.length_append, Nat.add_assoc, hsum]

theorem topoSortTables_length (tables : List TableSchema) : (topoSortTables tables).1.length = tables.length := by
  simpa [topoSortTables] using topoSortAux_length (tables.length + 1) tables []

/-- Ordering property: no earlier table has an external FK reference to a later table. -/
def NoForwardFkDeps (xs : List TableSchema) : Prop :=
  ∀ (i j : Nat) (hi : i < xs.length) (hj : j < xs.length), i < j → tableRefsTable (xs[i]'hi) (xs[j]'hj).name.raw = false

private theorem tableExternalDeps_empty_implies_no_ref {rem : List TableSchema} {t u : TableSchema}
    (hEmpty : (tableExternalDeps (rem.map (·.name.raw)) t).isEmpty = true) (hu : u ∈ rem) :
    tableRefsTable t u.name.raw = false := by
  have hnil := List.isEmpty_iff.mp hEmpty
  cases h : tableRefsTable t u.name.raw
  · rfl
  · exfalso; unfold tableRefsTable at h
    rcases Bool.and_eq_true_iff.mp h with ⟨hne, hany⟩
    rcases List.any_eq_true.mp hany with ⟨c, hcm, href⟩
    cases hrc : c.references? with
    | none => rw [hrc] at href; cases href
    | some p =>
        rcases p with ⟨rt, rc⟩; rw [hrc] at href
        have hrtEq : rt.raw = u.name.raw := beq_iff_eq.mp href
        have hcont : (rem.map (·.name.raw)).contains rt.raw = true := List.contains_iff_mem.2 (hrtEq ▸ List.mem_map.2 ⟨u, hu, rfl⟩)
        have hne' : (rt.raw != t.name.raw) = true := by simp only [bne_iff_ne, ne_eq] at hne ⊢; exact fun heq => hne (hrtEq ▸ heq.symm)
        have hin : rt.raw ∈ tableExternalDeps (rem.map (·.name.raw)) t :=
          List.mem_filterMap.2 ⟨c, hcm, by simp only [hrc, hne', hcont, Bool.and_self, ↓reduceIte]⟩
        rw [hnil] at hin; cases hin

private theorem noForwardFkDeps_append {xs ys : List TableSchema}
    (hxs : NoForwardFkDeps xs) (hys : NoForwardFkDeps ys) (hcross : ∀ x ∈ xs, ∀ y ∈ ys, tableRefsTable x y.name.raw = false) :
    NoForwardFkDeps (xs ++ ys) := by
  intro i j hi hj hij
  by_cases hi1 : i < xs.length
  · by_cases hj1 : j < xs.length
    · simpa [List.getElem_append_left hi1, List.getElem_append_left hj1] using hxs i j hi1 hj1 hij
    · have hj2 : j - xs.length < ys.length := by simp [List.length_append] at hj; omega
      simp only [List.getElem_append_left hi1, List.getElem_append_right (Nat.not_lt.mp hj1)]
      exact hcross _ (List.getElem_mem hi1) _ (List.getElem_mem hj2)
  · have hj1 : ¬ j < xs.length := by omega
    have hi2 : i - xs.length < ys.length := by simp [List.length_append] at hi; omega
    have hj2 : j - xs.length < ys.length := by simp [List.length_append] at hj; omega
    simp only [List.getElem_append_right (Nat.not_lt.mp hi1), List.getElem_append_right (Nat.not_lt.mp hj1)]
    exact hys (i - xs.length) (j - xs.length) hi2 hj2 (by omega)

private theorem topoSortAux_acyclic_order : ∀ (fuel : Nat) (rem acc : List TableSchema),
    NoForwardFkDeps acc → (∀ a ∈ acc, ∀ r ∈ rem, tableRefsTable a r.name.raw = false) →
    (topoSortAux fuel rem acc).2 = false → NoForwardFkDeps (topoSortAux fuel rem acc).1
  | 0, rem, acc, hacc, _, hcyc => by
      unfold topoSortAux at hcyc ⊢
      cases rem with | nil => simpa using hacc | cons _ _ => simp at hcyc
  | _ + 1, [], acc, hacc, _, _ => by simpa [topoSortAux] using hacc
  | fuel + 1, r :: rs, acc, hacc, hcross, hcyc => by
      rw [topoSortAux_cons] at hcyc ⊢; split at hcyc
      · cases hcyc
      · rename_i hne; simp only [hne]
        refine topoSortAux_acyclic_order fuel _ _
          (noForwardFkDeps_append hacc (fun i j hi hj _ => tableExternalDeps_empty_implies_no_ref (List.mem_filter.1 (List.getElem_mem hi)).2 (List.mem_filter.1 (List.getElem_mem hj)).1)
            fun a ha y hy => hcross a ha y (List.mem_filter.1 hy).1)
          (fun a ha b hb => (List.mem_append.1 ha).elim (fun h1 => hcross a h1 b (List.mem_filter.1 hb).1)
            (fun h2 => tableExternalDeps_empty_implies_no_ref (List.mem_filter.1 h2).2 (List.mem_filter.1 hb).1)) hcyc

/-- Whenever `topoSortTables` reports no FK cycle, every table's external FK parent precedes it. -/
theorem topoSortTables_acyclic_order (tables : List TableSchema) (h : (topoSortTables tables).2 = false) :
    NoForwardFkDeps (topoSortTables tables).1 :=
  topoSortAux_acyclic_order (tables.length + 1) tables [] (fun _ _ hi => nomatch hi) (fun _ ha => nomatch ha) h

private theorem find?_map_nodup_key {α β γ : Type} [DecidableEq β]
    (f : α → β) (g : α → γ) (k : γ → β) (hk : ∀ x, k (g x) = f x) :
    ∀ {xs : List α}, (xs.map f).Nodup → ∀ {x : α}, x ∈ xs → (xs.map g).find? (fun y => k y == f x) = some (g x)
  | [], _, _, hx => nomatch hx
  | a :: _, hnd, x, hx => by
      simp only [List.map_cons, List.nodup_cons] at hnd
      rcases List.mem_cons.1 hx with rfl | hmem
      · simp [hk]
      · have hbeq : (k (g a) == f x) = false := by rw [hk]; exact beq_false_of_ne fun heq => hnd.1 (heq ▸ List.mem_map.2 ⟨x, hmem, rfl⟩)
        simp only [List.map_cons, List.find?_cons, hbeq]; exact find?_map_nodup_key f g k hk hnd.2 hmem

private theorem filterMap_self_eq_nil {α β : Type} {xs : List α} {f : α → Option β} (h : ∀ x ∈ xs, f x = none) :
    xs.filterMap f = [] := by
  induction xs with | nil => rfl | cons a _ ih => simp only [List.filterMap_cons, h a (List.mem_cons_self ..)]; exact ih fun x hx => h x (List.mem_cons_of_mem _ hx)

/-- `verifyRuntimeCompat` reports zero errors when checked against a catalog matching `cfg`. -/
theorem verifyRuntimeCompat_self_empty (cfg : DbConfig) (requireAuthUsers : Bool)
    (hTbls : (cfg.tables.map (·.name.raw)).Nodup) (hCols : ∀ t ∈ cfg.tables, (t.columns.map (·.name.raw)).Nodup) :
    verifyRuntimeCompat (LiveDbCatalog.ofSchemaSnap (DbSchemaSnap.ofDbConfig cfg [] requireAuthUsers)) cfg requireAuthUsers = [] := by
  unfold verifyRuntimeCompat
  have hExt : (cfg.extensions.filterMap fun e =>
      if !(LiveDbCatalog.ofSchemaSnap (DbSchemaSnap.ofDbConfig cfg [] requireAuthUsers)).extensions.contains e
      then some s!"missing required extension `{e}`" else none) = [] :=
    filterMap_self_eq_nil fun e he => by simp only [LiveDbCatalog.ofSchemaSnap, DbSchemaSnap.ofDbConfig, List.contains_iff_mem.2 he, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  have hAuth : (if requireAuthUsers && !(LiveDbCatalog.ofSchemaSnap (DbSchemaSnap.ofDbConfig cfg [] requireAuthUsers)).hasAuthUsers
      then ["missing required table `_qed_auth_users`"] else []) = [] := by cases requireAuthUsers <;> rfl
  dsimp only; rw [hExt, hAuth, List.nil_append, List.nil_append, List.flatMap_eq_nil_iff]
  intro t ht
  simp only [LiveDbCatalog.ofSchemaSnap, DbSchemaSnap.ofDbConfig]
  rw [find?_map_nodup_key (·.name.raw) LiveTable.ofTableSchema LiveTable.name (fun _ => rfl) hTbls ht]
  have hCE : (t.columns.flatMap fun c => match (LiveTable.ofTableSchema t).columns.find? (·.name == c.name.raw) with
      | none => [s!"missing required column `{t.name.raw}.{c.name.raw}`"]
      | some lc =>
          (if lc.colType?.elim (c.colType.isSameAsPg lc.pgType) (· == c.colType) then []
           else [s!"column `{t.name.raw}.{c.name.raw}` has type `{lc.pgType}`, expected `{c.colType.render}`"]) ++
          (if !c.nullable && lc.nullable then [s!"column `{t.name.raw}.{c.name.raw}` is nullable in DB, expected NOT NULL"]
           else if c.nullable && !lc.nullable then [s!"column `{t.name.raw}.{c.name.raw}` is NOT NULL in DB, expected nullable"] else [])) = [] := by
    rw [List.flatMap_eq_nil_iff]; intro c hc
    rw [LiveTable.ofTableSchema]; dsimp only
    rw [find?_map_nodup_key (·.name.raw)
      (fun c : ColumnSchema => { name := c.name.raw, pgType := c.colType.render, colType? := some c.colType, nullable := c.nullable, hasDefault := false : LiveColumn })
      LiveColumn.name (fun _ => rfl) (hCols t ht) hc]
    simp only [Option.elim, beq_self_eq_true, ↓reduceIte, List.nil_append]; cases c.nullable <;> rfl
  have hEX : ((LiveTable.ofTableSchema t).columns.filterMap fun lc =>
      if !t.columns.any (·.name.raw == lc.name) && !lc.nullable && !lc.hasDefault then
        some s!"extra column `{t.name.raw}.{lc.name}` is NOT NULL without DEFAULT (inserts from this binary will fail)" else none) = [] :=
    filterMap_self_eq_nil fun lc hlc => by
      rcases List.mem_map.1 hlc with ⟨c, hcm, rfl⟩
      have hany : t.columns.any (·.name.raw == c.name.raw) = true := List.any_eq_true.2 ⟨c, hcm, beq_self_eq_true _⟩
      simp [hany]
  have hExtraPol : extraQedPolicies (LiveTable.ofTableSchema t) t = [] := by
    unfold extraQedPolicies LiveTable.ofTableSchema; simp only [List.filter_eq_nil_iff]
    intro pn hpn; simp only [List.contains_iff_mem.2 hpn, Bool.not_true, Bool.and_false, Bool.false_eq_true, not_false_eq_true]
  have hMissPol : t.expectedRlsPolicies.any (!t.expectedRlsPolicies.contains ·) = false :=
    List.any_eq_false.2 fun pn hpn => by simp only [List.contains_iff_mem.2 hpn, Bool.not_true, Bool.false_eq_true, not_false_eq_true]
  dsimp only at hCE ⊢; rw [hCE, hEX, hExtraPol]
  simp only [LiveTable.ofTableSchema, hMissPol, List.isEmpty_nil, Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.append_nil, List.nil_append]
  by_cases hHas : t.hasAnyRls = true <;> by_cases hTrg : t.rlsUpdateTrigger?.isSome = true <;> simp_all

theorem planMigration_self_noop_empty_tables (snap : DbSchemaSnap) (ht : snap.tables = []) :
    (planMigration (LiveDbCatalog.ofSchemaSnap snap) snap []).ops = [] := by
  unfold planMigration
  simp only [LiveDbCatalog.ofSchemaSnap, ht, topoSortTables, topoSortAux, List.map_nil, List.foldl_nil, List.append_nil]
  have hExt : (snap.extensions.filterMap fun e => if isSafeExtName e && !snap.extensions.contains e then some (SchemaOp.createExtension e) else none) = [] :=
    filterMap_self_eq_nil fun e he => by simp only [List.contains_iff_mem.2 he, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
  have hAuth : (if snap.hasAuthUsers && !snap.hasAuthUsers then [SchemaOp.ensureAuthUsers] else []) = [] := by cases snap.hasAuthUsers <;> rfl
  have hBf : (snap.backfills.filter fun bf => !(snap.backfills.map BackfillSpec.hash).contains bf.hash) = [] :=
    List.filter_eq_nil_iff.2 fun bf hbf => by simp only [List.contains_iff_mem.2 (List.mem_map.2 ⟨bf, hbf, rfl⟩), Bool.not_true, Bool.false_eq_true, not_false_eq_true]
  rw [hExt, hAuth, hBf]; rfl

private theorem validateOneRename_sound {live : LiveDbCatalog} {target : DbSchemaSnap} {r : RenameSpec}
    (h : validateOneRename live target r = .ok ()) :
    ∃ lt ∈ live.tables, lt.name = r.table ∧ lt.columns.any (·.name == r.oldCol) = true ∧ lt.columns.any (·.name == r.newCol) = false := by
  unfold validateOneRename at h
  dsimp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
  cases hft : target.tables.find? (·.name.raw == r.table) with
  | none => rw [hft] at h; cases h
  | some tgtTbl =>
      rw [hft] at h; cases htc : tgtTbl.columns.any (·.name.raw == r.newCol) with
      | false => simp [htc] at h
      | true =>
          simp only [htc, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
          cases hfl : live.tables.find? (·.name == r.table) with
          | none => rw [hfl] at h; cases h
          | some liveTbl =>
              rw [hfl] at h; cases hOld : liveTbl.columns.any (·.name == r.oldCol) with
              | false => simp [hOld] at h
              | true =>
                  simp only [hOld, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
                  cases hNew : liveTbl.columns.any (·.name == r.newCol) with
                  | true => simp [hNew] at h
                  | false => exact ⟨liveTbl, List.mem_of_find?_eq_some hfl, beq_iff_eq.mp (List.find?_some (p := fun x : LiveTable => x.name == r.table) hfl), hOld, hNew⟩

private theorem validateRenameList_sound {live : LiveDbCatalog} {target : DbSchemaSnap} :
    ∀ {rs : List RenameSpec}, validateRenameList live target rs = .ok () →
      ∀ r ∈ rs, ∃ lt ∈ live.tables, lt.name = r.table ∧ lt.columns.any (·.name == r.oldCol) = true ∧ lt.columns.any (·.name == r.newCol) = false
  | [], _, _, hr => nomatch hr
  | a :: _, h, _, hr => by
      unfold validateRenameList at h; dsimp only [bind, Except.bind] at h
      cases ha : validateOneRename live target a with
      | error _ => rw [ha] at h; cases h
      | ok _ =>
          rw [ha] at h
          rcases List.mem_cons.1 hr with rfl | hm
          · exact validateOneRename_sound ha
          · exact validateRenameList_sound h _ hm

/-- Applying `validateRenames` succeeds only when every rename refers to an existing live column and non-existent target column. -/
theorem validateRenames_sound {live : LiveDbCatalog} {target : DbSchemaSnap} {renames : List RenameSpec}
    (h : validateRenames live target renames = .ok ()) :
    ∀ r ∈ renames, ∃ lt ∈ live.tables, lt.name = r.table ∧ lt.columns.any (·.name == r.oldCol) = true ∧ lt.columns.any (·.name == r.newCol) = false := by
  unfold validateRenames at h; dsimp only [bind, Except.bind] at h; split at h
  · cases h
  · exact validateRenameList_sound h

end Qed.Server.Db.Migrate
