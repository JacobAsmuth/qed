import Qed.Server.Db.Core
import Qed.Json.Basic
import Qed.Cloud.Env

/-! ## Pure Verified Database Migration Planner, Schema Snapshot & SQL Renderer (`Qed.Server.Db.Migrate`) -/

namespace Qed.Server.Db.Migrate

open Qed Qed.Cloud Qed.Server.Db

/-! ### 1. PostgreSQL Type Parsing & Schema Helpers -/

private def stripArraySuffixRev : List Char → Nat × List Char
  | ' ' :: rest | '\t' :: rest | '\n' :: rest | '\r' :: rest => stripArraySuffixRev rest
  | ']' :: '[' :: rest => let (d, r) := stripArraySuffixRev rest; (d + 1, r)
  | cs => (0, cs)

private def stripSchemaPrefix (s : String) : String :=
  match s.splitOn "." with
  | [_, rest] => rest.replace "\"" ""
  | _ => s

private def parseVectorDimChars : List Char → Option Nat
  | 'V' :: 'E' :: 'C' :: 'T' :: 'O' :: 'R' :: '(' :: rest
  | 'v' :: 'e' :: 'c' :: 't' :: 'o' :: 'r' :: '(' :: rest =>
      match rest.reverse with
      | ')' :: digitsRev => Qed.Str.parseNat? (String.ofList digitsRev.reverse)
      | _ => none
  | _ => none

private def parseVectorDim? (s : String) : Option Nat := parseVectorDimChars s.toList

private def parsePgLower? : String → Option SqlColType
  | "text" => some .text
  | "bigint" | "int8" => some .int
  | "boolean" | "bool" => some .bool
  | "bytea" => some .bytes
  | "double precision" | "float8" => some .float
  | "timestamptz" | "timestamp with time zone" => some .timestamptz
  | "uuid" => some .uuid
  | "jsonb" => some .jsonb
  | lo => (parseVectorDim? lo).map .vector

private def parsePgScalar? (s : String) : Option SqlColType :=
  match parseVectorDim? s with
  | some n => some (.vector n)
  | none =>
      match s with
      | "TEXT" => some .text | "BIGINT" => some .int | "BOOLEAN" => some .bool
      | "BYTEA" => some .bytes | "DOUBLE PRECISION" => some .float
      | "TIMESTAMPTZ" => some .timestamptz | "UUID" => some .uuid | "JSONB" => some .jsonb
      | _ => parsePgLower? (stripSchemaPrefix (Qed.Str.toLower (Qed.Str.trim s)))

private def wrapArrayDepth : Nat → SqlColType → SqlColType
  | 0, t => t
  | d + 1, t => .array (wrapArrayDepth d t)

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
deriving Inhabited, DecidableEq
json_obj_codec% EncColMeta [colName, keyEnv, fallback? := none, prevKeys := []]

def EncColMeta.redacted (e : EncColMeta) : EncColMeta :=
  { e with fallback? := none, prevKeys := e.prevKeys.map fun (k, _) => (k, none) }

structure BackfillSpec where
  table    : String
  sql      : String
  setSql   : String := ""
  whereSql : String := ""
  params   : List SqlVal := []
deriving Inhabited, DecidableEq
json_obj_codec% BackfillSpec [table, sql, setSql := "", whereSql := "", params := []]

instance : ToJson SqlColType := ⟨fun t => .str t.render⟩
instance : FromJson SqlColType := ⟨fun j =>
  match j.str? with
  | some s => (parsePgType s).elim (.error s!"invalid SQL column type `{s}`") .ok
  | none => .error "expected SQL column type string"⟩

instance : ToJson OnDeleteAction := ⟨fun
  | .noAction => .str "noAction" | .cascade => .str "cascade"
  | .setNull => .str "setNull" | .restrict => .str "restrict"⟩
instance : FromJson OnDeleteAction := ⟨fun j =>
  match j.str? with
  | some "noAction" => .ok .noAction | some "cascade" => .ok .cascade
  | some "setNull" => .ok .setNull | some "restrict" => .ok .restrict
  | _ => .error "invalid onDelete action"⟩

instance : ToJson ColumnSchema := ⟨fun c =>
  .obj [
    ("name", toJson c.name), ("colType", toJson c.colType), ("nullable", toJson c.nullable),
    ("isPrimaryKey", toJson c.isPrimaryKey), ("isUnique", toJson c.isUnique), ("isImmutable", toJson c.isImmutable),
    ("references", toJson c.references?), ("onDelete", toJson c.onDelete), ("checkSql", toJson c.checkSql?)]⟩
instance : FromJson ColumnSchema := ⟨fun j => do
  return {
    name := ← fromField j "name"
    colType := ← fromField j "colType"
    nullable := (← fromField (α := Option Bool) j "nullable").getD false
    isPrimaryKey := (← fromField (α := Option Bool) j "isPrimaryKey").getD false
    isUnique := (← fromField (α := Option Bool) j "isUnique").getD false
    isImmutable := (← fromField (α := Option Bool) j "isImmutable").getD false
    references? := ← fromField j "references"
    onDelete := (← fromField (α := Option OnDeleteAction) j "onDelete").getD .noAction
    checkSql? := ← fromField j "checkSql" }⟩

instance : ToJson IndexMethod := ⟨fun
  | .btree => .obj [("kind", .str "btree")]
  | .gin => .obj [("kind", .str "gin")]
  | .trgm => .obj [("kind", .str "trgm")]
  | .search lang => .obj [("kind", .str "search"), ("arg", .str lang)]
  | .hnsw op => .obj [("kind", .str "hnsw"), ("arg", .str op)]
  | .ivfflat op => .obj [("kind", .str "ivfflat"), ("arg", .str op)]⟩
instance : FromJson IndexMethod := ⟨fun j => do
  match (← fromField (α := String) j "kind") with
  | "btree" => return .btree
  | "gin" => return .gin
  | "trgm" => return .trgm
  | "search" => return .search ((← fromField (α := Option String) j "arg").getD "english")
  | "hnsw" => return .hnsw ((← fromField (α := Option String) j "arg").getD "vector_cosine_ops")
  | "ivfflat" => return .ivfflat ((← fromField (α := Option String) j "arg").getD "vector_cosine_ops")
  | k => .error s!"unknown index method `{k}`"⟩

instance : ToJson IndexSchema := ⟨fun idx =>
  .obj [
    ("exprs", toJson idx.exprs), ("isUnique", toJson idx.isUnique),
    ("method", toJson idx.method), ("whereSql", toJson idx.whereSql?), ("pureCols", toJson idx.pureCols)]⟩
instance : FromJson IndexSchema := ⟨fun j => do
  return {
    exprs := ← fromField j "exprs"
    isUnique := (← fromField (α := Option Bool) j "isUnique").getD false
    method := (← fromField (α := Option IndexMethod) j "method").getD .btree
    whereSql? := ← fromField j "whereSql"
    pureCols := (← fromField (α := Option (List SqlIdent)) j "pureCols").getD [] }⟩

instance : ToJson TableSchema := ⟨fun t =>
  .obj [
    ("name", toJson t.name), ("columns", toJson t.columns), ("primaryKey", toJson t.primaryKey),
    ("indexes", toJson t.indexes), ("checks", toJson t.checks),
    ("rlsRead", toJson t.rlsRead?), ("rlsInsert", toJson t.rlsInsert?),
    ("rlsUpdate", toJson t.rlsUpdate?), ("rlsDelete", toJson t.rlsDelete?),
    ("rlsUpdateTrigger", toJson t.rlsUpdateTrigger?)]⟩
instance : FromJson TableSchema := ⟨fun j => do
  return {
    name := ← fromField j "name"
    columns := ← fromField j "columns"
    primaryKey := (← fromField (α := Option (List SqlIdent)) j "primaryKey").getD []
    indexes := (← fromField (α := Option (List IndexSchema)) j "indexes").getD []
    checks := (← fromField (α := Option (List String)) j "checks").getD []
    rlsRead? := ← fromField j "rlsRead"
    rlsInsert? := ← fromField j "rlsInsert"
    rlsUpdate? := ← fromField j "rlsUpdate"
    rlsDelete? := ← fromField j "rlsDelete"
    rlsUpdateTrigger? := ← fromField j "rlsUpdateTrigger" }⟩

instance : ToJson DeployEnv := ⟨fun e => .str e.toString⟩
instance : FromJson DeployEnv := ⟨fun j =>
  match j.str?.bind DeployEnv.parse? with
  | some e => .ok e
  | none => .error "expected deploy env (dev, preview, staging, or prod)"⟩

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
  | "postgresUrl" => return .postgresUrl (← fromField j "url") ((← fromField (α := Option Bool) j "ssrfGuard").getD true)
  | "localPostgres" => return .localPostgres (← fromField j "dbName")
  | "managedPostgres" => return .managedPostgres (← fromField j "dbName") (← fromField j "env")
  | k => .error s!"unknown DbEndpoint kind `{k}`"⟩

instance [ToJson α] : ToJson (EnvMap α) := ⟨fun m =>
  .obj [("dev", toJson m.dev), ("preview", toJson m.preview), ("staging", toJson m.staging), ("prod", toJson m.prod)]⟩
instance [FromJson α] : FromJson (EnvMap α) := ⟨fun j => do
  return { dev := ← fromField j "dev", preview := ← fromField j "preview", staging := ← fromField j "staging", prod := ← fromField j "prod" }⟩

private def fnv1aHex (bytes : ByteArray) : String := fnv1aHexN 16 bytes

def BackfillSpec.hash (b : BackfillSpec) : String :=
  fnv1aHex (toJson b).render.toUTF8

def _root_.Qed.Server.Db.IndexSchema.specHash (idx : IndexSchema) : String :=
  fnv1aHex (toJson idx).render.toUTF8

def _root_.Qed.Server.Db.TableSchema.rlsHash (t : TableSchema) : String :=
  let j : Json := .obj [
    ("r", toJson t.rlsRead?), ("i", toJson t.rlsInsert?),
    ("u", toJson t.rlsUpdate?), ("d", toJson t.rlsDelete?),
    ("t", toJson t.rlsUpdateTrigger?)]
  fnv1aHex j.render.toUTF8

/-- Per-table applied schema metadata stored in `_qed_migrations.meta_json` so edits to
    CHECK expressions, index definitions, or RLS policies are tracked per-table without
    spurious locks on untouched tables or false positives from PG expression pretty-printing. -/
structure AppliedTableMeta where
  table    : String
  rlsHash  : String := ""
  checks   : List (String × String) := []
  colChks  : List (String × String) := []
  idxSpecs : List (String × String) := []
deriving Inhabited, DecidableEq
json_obj_codec% AppliedTableMeta [table, rlsHash := "", checks := [], colChks := [], idxSpecs := []]

structure AppliedDbMeta where
  backfills : List String := []
  tables    : List AppliedTableMeta := []
deriving Inhabited, DecidableEq
json_obj_codec% AppliedDbMeta [backfills := [], tables := []]

def _root_.Qed.Server.Db.TableSchema.toAppliedMeta (t : TableSchema) : AppliedTableMeta :=
  { table := t.name.raw
    rlsHash := t.rlsHash
    checks := t.checks.zipIdx.map fun (expr, i) => (t.chkName i, expr)
    colChks := t.columns.filterMap fun c => c.checkSql?.map fun e => (c.name.raw, e)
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
    envEndpoints? := s.envEndpoints?, isManaged := s.isManaged,
    tables := s.tables, extensions := s.extensions }

def compileBackfillSpec (q : SqlQuery) : Option BackfillSpec :=
  match q.compileUpdateParts? with
  | some (tbl, setSql, whereSql, params) =>
      let (sql, _) := q.compile
      some { table := tbl.raw, sql, setSql, whereSql, params := params.toList }
  | none => none

def DbSchemaSnap.ofDbConfig (cfg : DbConfig) (encCols : List (String × List EncColMeta) := [])
    (hasAuthUsers : Bool := false) : DbSchemaSnap :=
  { name := cfg.name, isManaged := cfg.isManaged, hasAuthUsers, endpoint := cfg.endpoint,
    devFallback? := cfg.devFallback?, envEndpoints? := cfg.envEndpoints?,
    extensions := cfg.extensions, tables := cfg.tables,
    backfills := cfg.backfills.filterMap compileBackfillSpec, encCols }

def DbSchemaSnap.toAppliedMeta (s : DbSchemaSnap) (prevBackfills : List String := []) : AppliedDbMeta :=
  { backfills := (prevBackfills ++ s.backfills.map BackfillSpec.hash).eraseDups
    tables := s.tables.map TableSchema.toAppliedMeta }

private def redactEndpoint : DbEndpoint → DbEndpoint
  | .postgresUrl _ g => .postgresUrl "<redacted>" g
  | other => other

/-- Strip literal Postgres URLs and plaintext encryption fallbacks before persisting to `qed_schema.json`. -/
def DbSchemaSnap.redactedForBaseline (s : DbSchemaSnap) : DbSchemaSnap :=
  { s with
    endpoint := redactEndpoint s.endpoint
    devFallback? := s.devFallback?.map redactEndpoint
    envEndpoints? := s.envEndpoints?.map fun m =>
      { dev := redactEndpoint m.dev, preview := redactEndpoint m.preview,
        staging := redactEndpoint m.staging, prod := redactEndpoint m.prod }
    encCols := s.encCols.map fun (t, cs) => (t, cs.map EncColMeta.redacted) }

/-- Canonical SQL schema hash excluding connection endpoints and encryption key fallback metadata
    so dev/staging/prod and key rotations share one deterministic fingerprint. -/
def DbSchemaSnap.schemaHash (s : DbSchemaSnap) : String :=
  let coreJson : Json := .obj [
    ("name", .str s.name), ("hasAuthUsers", toJson s.hasAuthUsers),
    ("extensions", toJson s.extensions), ("tables", toJson s.tables)]
  fnv1aHex coreJson.render.toUTF8

def canonicalBaselineHash (dbs : List DbSchemaSnap) : String :=
  let sorted := (dbs.toArray.qsort fun a b => a.name < b.name).toList
  let j : Json := .arr (sorted.map fun d => .obj [("name", .str d.name), ("hash", .str d.schemaHash)])
  fnv1aHex j.render.toUTF8

def SchemaBaseline.mkChecked (rootModule : String) (dbs : List DbSchemaSnap) : SchemaBaseline :=
  let sorted := (dbs.toArray.qsort fun a b => a.name < b.name).toList
  { version := 1, rootModule, schemaHash := canonicalBaselineHash sorted, databases := sorted }

/-- Merge updated database snapshots (redacted) into an existing baseline without wiping untouched DBs. -/
def SchemaBaseline.mergeUpdate (existing? : Option SchemaBaseline) (rootModule : String)
    (updated : List DbSchemaSnap) : SchemaBaseline :=
  let cleanUpdated := updated.map DbSchemaSnap.redactedForBaseline
  let keptOld := match existing? with
    | none => []
    | some ex => (ex.databases.filter fun old => !cleanUpdated.any (·.name == old.name)).map DbSchemaSnap.redactedForBaseline
  let effRoot := match existing? with
    | some ex => if !rootModule.isEmpty then rootModule else ex.rootModule
    | none => rootModule
  SchemaBaseline.mkChecked effRoot (keptOld ++ cleanUpdated)

/-! ### 3. Live PostgreSQL Catalog Model -/

def internalTableNames : List String :=
  ["_qed_migrations", "_qed_migration_state", "_qed_auth_users"]

structure LiveColumn where
  name       : String
  pgType     : String
  colType?   : Option SqlColType := none
  nullable   : Bool := false
  hasDefault : Bool := false
deriving Inhabited, DecidableEq

structure LiveUnique where
  name : String
  cols : List String
deriving Inhabited, DecidableEq

structure LiveFk where
  name      : String
  col       : String
  refTable  : String
  refCol    : String
  onDelete  : OnDeleteAction := .noAction
  validated : Bool := true
deriving Inhabited, DecidableEq

structure LiveCheck where
  name      : String
  expr      : String
  validated : Bool := true
  cols      : List String := []
deriving Inhabited, DecidableEq

structure LiveIndex where
  name     : String
  defSql   : String := ""
  isUnique : Bool := false
  isValid  : Bool := true
deriving Inhabited, DecidableEq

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
deriving Inhabited, DecidableEq

structure LiveDbCatalog where
  extensions       : List String := []
  tables           : List LiveTable := []
  appliedHash?     : Option String := none
  appliedCopyHash? : Option String := none
  appliedBackfills : List String := []
  hasAuthUsers     : Bool := false
deriving Inhabited, DecidableEq

def LiveTable.ofTableSchema (t : TableSchema) : LiveTable :=
  let cols := t.columns.map fun c =>
    { name := c.name.raw, pgType := c.colType.render, colType? := some c.colType,
      nullable := c.nullable, hasDefault := false : LiveColumn }
  let uqs := t.columns.filterMap fun c =>
    if c.isUnique && !c.isPrimaryKey then some { name := uqConName t.name.raw c.name.raw, cols := [c.name.raw] : LiveUnique } else none
  let fks := t.columns.filterMap fun c =>
    c.references?.map fun (rt, rc) =>
      { name := fkConName t.name.raw c.name.raw, col := c.name.raw, refTable := rt.raw, refCol := rc.raw,
        onDelete := c.onDelete, validated := true : LiveFk }
  let tblChks := t.checks.zipIdx.map fun (expr, i) => { name := t.chkName i, expr, validated := true, cols := [] : LiveCheck }
  let colChks := t.columns.filterMap fun c =>
    c.checkSql?.map fun expr => { name := colChkConName t.name.raw c.name.raw, expr, validated := true, cols := [c.name.raw] : LiveCheck }
  let idxs := t.indexes.zipIdx.map fun (idx, i) => { name := t.idxName i, isUnique := idx.isUnique, isValid := true : LiveIndex }
  { name := t.name.raw, columns := cols, primaryKey := t.effectivePk, uniques := uqs,
    foreignKeys := fks, checks := tblChks ++ colChks, indexes := idxs,
    rlsEnabled := t.hasAnyRls, rlsForced := t.hasAnyRls,
    policyNames := t.expectedRlsPolicies, hasUpdateTrigger := t.rlsUpdateTrigger?.isSome,
    appliedMeta? := some t.toAppliedMeta }

def LiveDbCatalog.ofSchemaSnap (snap : DbSchemaSnap) : LiveDbCatalog :=
  { extensions := snap.extensions,
    tables := snap.tables.map LiveTable.ofTableSchema,
    appliedHash? := some snap.schemaHash,
    appliedCopyHash? := some snap.schemaHash,
    appliedBackfills := snap.backfills.map BackfillSpec.hash,
    hasAuthUsers := snap.hasAuthUsers }

/-! ### 4. Rename Specs, Validation & FK Topological Sort -/

structure RenameSpec where
  table  : String
  oldCol : String
  newCol : String
deriving Inhabited, DecidableEq

/-- Parse `table.old_col=new_col` while enforcing SQL-safe identifiers on all 3 parts. -/
def parseRenameSpec (raw : String) : Except String RenameSpec := do
  let parts := raw.splitOn "="
  let [lhs, rhs] := parts | throw s!"invalid `--rename` spec `{raw}` (expected `table.old_col=new_col`)"
  let lhsParts := lhs.splitOn "."
  let [tbl, oldCol] := lhsParts | throw s!"invalid `--rename` spec `{raw}` (expected `table.old_col=new_col`)"
  let (t, o, n) := (Qed.Str.trim tbl, Qed.Str.trim oldCol, Qed.Str.trim rhs)
  if !isSafeSqlIdent t then throw s!"invalid table identifier `{t}` in `--rename`"
  if !isSafeSqlIdent o then throw s!"invalid old column identifier `{o}` in `--rename`"
  if !isSafeSqlIdent n then throw s!"invalid new column identifier `{n}` in `--rename`"
  if o == n then throw s!"rename source and target column are identical (`{t}.{o}`)"
  return { table := t, oldCol := o, newCol := n }

private def validateOneRename (live : LiveDbCatalog) (target : DbSchemaSnap) (r : RenameSpec) : Except String Unit := do
  let some tgtTbl := target.tables.find? (·.name.raw == r.table)
    | throw s!"`--rename {r.table}.{r.oldCol}={r.newCol}`: unknown table `{r.table}` in compiled schema of `{target.name}`"
  if !tgtTbl.columns.any (·.name.raw == r.newCol) then
    throw s!"`--rename {r.table}.{r.oldCol}={r.newCol}`: target column `{r.table}.{r.newCol}` does not exist in compiled schema"
  let some liveTbl := live.tables.find? (·.name == r.table)
    | throw s!"`--rename {r.table}.{r.oldCol}={r.newCol}`: table `{r.table}` does not exist in live/source database"
  if !liveTbl.columns.any (·.name == r.oldCol) then
    let hint := if liveTbl.columns.any (·.name == r.newCol) then s!" (column `{r.newCol}` already exists; omit `--rename` if already applied)" else ""
    throw s!"`--rename {r.table}.{r.oldCol}={r.newCol}`: source column `{r.table}.{r.oldCol}` not found in live/source database{hint}"
  if liveTbl.columns.any (·.name == r.newCol) then
    throw s!"`--rename {r.table}.{r.oldCol}={r.newCol}`: destination column `{r.table}.{r.newCol}` already exists in live/source database"

private def validateRenameList (live : LiveDbCatalog) (target : DbSchemaSnap) : List RenameSpec → Except String Unit
  | [] => .ok ()
  | r :: rs => do validateOneRename live target r; validateRenameList live target rs

/-- Validate every `--rename` spec against both live and target schemas so typos fail fast
    instead of silently dropping/recreating columns. -/
def validateRenames (live : LiveDbCatalog) (target : DbSchemaSnap) (renames : List RenameSpec) : Except String Unit := do
  let rec checkDup (seenOld seenNew : List (String × String)) : List RenameSpec → Except String Unit
    | [] => .ok ()
    | r :: rs => do
        if seenOld.contains (r.table, r.oldCol) then
          throw s!"duplicate `--rename` source column `{r.table}.{r.oldCol}`"
        if seenNew.contains (r.table, r.newCol) then
          throw s!"duplicate `--rename` target column `{r.table}.{r.newCol}`"
        checkDup ((r.table, r.oldCol) :: seenOld) ((r.table, r.newCol) :: seenNew) rs
  checkDup [] [] renames
  validateRenameList live target renames

def tableRefsTable (t : TableSchema) (parentName : String) : Bool :=
  t.name.raw != parentName && t.columns.any fun c =>
    match c.references? with
    | some (rt, _) => rt.raw == parentName
    | none => false

private def tableExternalDeps (remNames : List String) (t : TableSchema) : List String :=
  t.columns.filterMap fun c =>
    match c.references? with
    | some (rt, _) => if rt.raw != t.name.raw && remNames.contains rt.raw then some rt.raw else none
    | none => none

private def topoSortAux : Nat → List TableSchema → List TableSchema → List TableSchema × Bool
  | 0, rem, acc => (acc ++ rem, !rem.isEmpty)
  | _, [], acc => (acc, false)
  | fuel + 1, rem, acc =>
      let remNames := rem.map (·.name.raw)
      let (ready, blocked) := rem.partition fun t => (tableExternalDeps remNames t).isEmpty
      if ready.isEmpty then (acc ++ blocked, true)
      else topoSortAux fuel blocked (acc ++ ready)

/-- Topologically sort tables so FK parents precede children. Returns `(ordered, hasCycle)`. -/
def topoSortTables (tables : List TableSchema) : List TableSchema × Bool :=
  topoSortAux (tables.length + 1) tables []

/-! ### 5. Deep Schema Diff, Hazard Classification & Pre-Flight Checks -/

inductive HazardKind where
  | safeOnline | tableLock | dataValidation | rollingDeployBreak | destructive | encryptedAadChange
deriving Inhabited, DecidableEq

def HazardKind.label : HazardKind → String
  | .safeOnline => "safe-online"
  | .tableLock => "table-lock"
  | .dataValidation => "data-validation"
  | .rollingDeployBreak => "rolling-deploy-break"
  | .destructive => "destructive"
  | .encryptedAadChange => "encrypted-aad"

inductive MigrationMode where | online | atomic
deriving Inhabited, DecidableEq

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
  | .addColumn _ col def? =>
      if col.nullable || def?.isSome || col.safeDefaultSql.isSome then [.safeOnline]
      else [.tableLock, .dataValidation, .rollingDeployBreak]
  | .dropTable _ | .dropColumn _ _ => [.destructive, .rollingDeployBreak, .tableLock]
  | .dropIndex _ _ => [.destructive]
  | .renameColumn _ _ _ isEnc =>
      if isEnc then [.tableLock, .rollingDeployBreak, .encryptedAadChange] else [.tableLock, .rollingDeployBreak]
  | .alterColumnType _ _ _ _ _ _ => [.tableLock, .dataValidation, .rollingDeployBreak]
  | .setColumnNotNull _ _ => [.dataValidation, .rollingDeployBreak]
  | .changePrimaryKey _ _ _ => [.tableLock, .dataValidation, .rollingDeployBreak]
  | .addUnique _ _ _ | .addForeignKey _ _ _ _ _ | .addCheck _ _ _ | .validateConstraint _ _ => [.dataValidation]
  | .dropConstraint _ _ | .syncRls _ _ => [.tableLock]
  | .runBackfill _ => [.dataValidation]

def SchemaOp.isDestructive : SchemaOp → Bool
  | .dropTable _ | .dropColumn _ _ | .dropIndex _ _ => true
  | _ => false

def SchemaOp.isBreaking : SchemaOp → Bool
  | .dropTable _ | .dropColumn _ _ | .renameColumn _ _ _ _ | .alterColumnType _ _ _ _ _ _
  | .setColumnNotNull _ _ | .changePrimaryKey _ _ _ => true
  | .addColumn _ col def? => !(col.isAdditiveSafe || (def?.isSome && col.nullable == false && !col.isPrimaryKey && !col.isUnique && col.references?.isNone && col.checkSql?.isNone))
  | _ => false

def SchemaOp.phase : SchemaOp → Nat
  | .createExtension _ | .ensureAuthUsers => 0
  | .createTable _ _ => 1
  | .renameColumn _ _ _ _ => 2
  | .addColumn _ _ _ => 3
  | .runBackfill _ => 4
  | .dropConstraint _ _ | .dropColumnNotNull _ _ => 5
  | .alterColumnType _ _ _ _ _ _ => 6
  | .setColumnNotNull _ _ | .addUnique _ _ _ | .addForeignKey _ _ _ _ _
  | .addCheck _ _ _ | .validateConstraint _ _ | .changePrimaryKey _ _ _ => 7
  | .rebuildInvalidIdx _ _ _ | .replaceIndex _ _ _ | .createIndex _ _ _ => 8
  | .syncRls _ _ => 9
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
deriving Inhabited, DecidableEq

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
    let wantPols := target.expectedRlsPolicies
    let missingPol := wantPols.any (!liveTbl.policyNames.contains ·)
    let rlsChanged := match liveTbl.appliedMeta? with
      | some m => m.rlsHash != target.rlsHash
      | none => hashChanged
    !liveTbl.rlsEnabled || !liveTbl.rlsForced || missingPol || !extraPols.isEmpty ||
      liveTbl.hasUpdateTrigger != target.rlsUpdateTrigger?.isSome || rlsChanged
  else
    liveTbl.rlsEnabled || liveTbl.rlsForced || liveTbl.hasUpdateTrigger || !extraPols.isEmpty

private def diffOneTable (liveTbl : LiveTable) (target : TableSchema) (renames : List RenameSpec)
    (encCols : List EncColMeta) (hashChanged hasTblBackfill : Bool) : List SchemaOp × List PreFlightCheck × List String :=
  let tblRenames := renames.filter (·.table == target.name.raw)
  let isEncCol (cName : String) := encCols.any (·.colName == cName)
  -- 1. Renames (oldCol exists in live, newCol exists in target and not already in live)
  let renameOps := tblRenames.filterMap fun r =>
    if liveTbl.columns.any (·.name == r.oldCol) && target.columns.any (·.name.raw == r.newCol) && !liveTbl.columns.any (·.name == r.newCol) then
      some (SchemaOp.renameColumn target.name.raw r.oldCol r.newCol (isEncCol r.newCol))
    else none
  let renamedPairs : List (String × String) := renameOps.filterMap fun | .renameColumn _ o n _ => some (o, n) | _ => none
  let renamedOlds := renamedPairs.map Prod.fst
  let findLiveCol (targetColName : String) : Option LiveColumn :=
    match renamedPairs.find? fun (_, n) => n == targetColName with
    | some (o, _) => liveTbl.columns.find? (·.name == o)
    | none => liveTbl.columns.find? (·.name == targetColName)
  let bfReason? : Option String :=
    if hasTblBackfill then some s!"table `{target.name.raw}` has a pending backfill in this migration" else none
  let tblLiveChecks := liveTbl.checks
  let appChecks := (liveTbl.appliedMeta?.map (·.checks)).getD []
  let appColChks := (liveTbl.appliedMeta?.map (·.colChks)).getD []
  let appIdxSpecs := (liveTbl.appliedMeta?.map (·.idxSpecs)).getD []
  -- 2. Column adds, type changes, nullability changes, unique/FK/column-CHECK diffs
  let (colOps, colChecks, addedCols) := target.columns.foldl
    (init := (([] : List SchemaOp), ([] : List PreFlightCheck), ([] : List String))) fun (ops, chks, added) col =>
    match findLiveCol col.name.raw with
    | none =>
        let def? := col.safeDefaultSql
        let baseOps := ops ++ [.addColumn target.name col def?]
        let fkOps := match col.references? with
          | some (rt, rc) => [.addForeignKey target.name.raw col.name.raw rt.raw rc.raw col.onDelete]
          | none => []
        let uqOps := if col.isUnique && !col.isPrimaryKey then [.addUnique target.name.raw col.name.raw] else []
        (baseOps ++ fkOps ++ uqOps, chks, added ++ [col.name.raw])
    | some lc =>
        let liveCol := lc.name
        let isRenamed := liveCol != col.name.raw
        let typeMatched := match lc.colType? with
          | some lt => lt == col.colType
          | none => col.colType.isSameAsPg lc.pgType
        let tyOps : List SchemaOp :=
          if typeMatched then []
          else if !liveTbl.policyNames.isEmpty then
            [.alterColumnType target.name.raw col.name.raw lc.pgType col.colType liveTbl.policyNames (some target)]
          else
            [.alterColumnType target.name.raw col.name.raw lc.pgType col.colType]
        let mkColPre (label : String) (mkSql : String → String) : PreFlightCheck :=
          { label, table := target.name.raw, sql := mkSql col.name.quoteIdent,
            dryRunSql? := if isRenamed then some (mkSql (quotePgIdent liveCol)) else none,
            deferredReason? := bfReason? }
        let (nnOps, nnChks) : List SchemaOp × List PreFlightCheck :=
          if lc.nullable && !col.nullable then
            ([.setColumnNotNull target.name.raw col.name.raw],
             [mkColPre s!"non-null check on {target.name.raw}.{col.name.raw}" fun qCol =>
                s!"SELECT COUNT(*) FROM {target.name.quoteIdent} WHERE {qCol} IS NULL"])
          else if !lc.nullable && col.nullable then
            ([.dropColumnNotNull target.name.raw col.name.raw], [])
          else ([], [])
        let liveColUqs := liveTbl.uniques.filter fun u => u.cols == [liveCol]
        let uqName := uqConName target.name.raw col.name.raw
        let hasInvalidUq := liveTbl.indexes.any fun li =>
          (li.name == uqName || li.name == uqConName target.name.raw liveCol) && !li.isValid
        let (uqOps, uqChks) : List SchemaOp × List PreFlightCheck :=
          if col.isUnique && !col.isPrimaryKey then
            if liveColUqs.isEmpty then
              ([.addUnique target.name.raw col.name.raw hasInvalidUq],
               [mkColPre s!"uniqueness check on {target.name.raw}.{col.name.raw}" fun qCol =>
                  s!"SELECT COUNT(*) FROM (SELECT 1 FROM {target.name.quoteIdent} WHERE {qCol} IS NOT NULL GROUP BY {qCol} HAVING COUNT(*) > 1) AS _qed_dup"])
            else ([], [])
          else if !col.isUnique && !col.isPrimaryKey then
            (liveColUqs.map fun u => SchemaOp.dropConstraint target.name.raw u.name, [])
          else ([], [])
        let liveColFks := liveTbl.foreignKeys.filter fun fk => fk.col == liveCol
        let (fkOps, fkChks) : List SchemaOp × List PreFlightCheck := match col.references? with
          | none => (liveColFks.map fun fk => SchemaOp.dropConstraint target.name.raw fk.name, [])
          | some (rt, rc) =>
              let (matching, mismatched) := liveColFks.partition fun fk =>
                fk.refTable == rt.raw && fk.refCol == rc.raw && fk.onDelete == col.onDelete
              let dropMis := mismatched.map fun fk => SchemaOp.dropConstraint target.name.raw fk.name
              let fkPre := mkColPre s!"foreign key check on {target.name.raw}.{col.name.raw} -> {rt.raw}({rc.raw})" fun qCol =>
                s!"SELECT COUNT(*) FROM {target.name.quoteIdent} AS _c WHERE _c.{qCol} IS NOT NULL AND NOT EXISTS (SELECT 1 FROM {rt.quoteIdent} AS _p WHERE _p.{rc.quoteIdent} = _c.{qCol})"
              match matching with
              | [] => (dropMis ++ [.addForeignKey target.name.raw col.name.raw rt.raw rc.raw col.onDelete], [fkPre])
              | fk :: _ =>
                  if fk.validated then (dropMis, [])
                  else (dropMis ++ [.validateConstraint target.name.raw fk.name], [fkPre])
        -- Column-level CHECK constraints (enums, Nat >= 0, Field bounds; handles PG truncated makeObjectName too!)
        let wantTblChkNames := target.checks.zipIdx.map fun (_, i) => target.chkName i
        let isTblCheckCon (conName : String) : Bool :=
          conName.startsWith "qed_chk_" || wantTblChkNames.contains conName || appChecks.any (·.1 == conName)
        let matchColChks := tblLiveChecks.filter fun c =>
          isColCheckName target.name.raw liveCol c.name ||
          isColCheckName target.name.raw col.name.raw c.name ||
          (!isTblCheckCon c.name && (c.cols == [liveCol] || c.cols == [col.name.raw]))
        let prevColChk? := (appColChks.lookup liveCol).orElse fun _ => appColChks.lookup col.name.raw
        let (cChkOps, cChkPre) : List SchemaOp × List PreFlightCheck := match col.checkSql? with
          | none => (matchColChks.map fun c => SchemaOp.dropConstraint target.name.raw c.name, [])
          | some expr =>
              let targetCon := colChkConName target.name.raw col.name.raw
              let chkDeferred? :=
                if !typeMatched || isRenamed || hasTblBackfill then
                  some s!"column `{target.name.raw}.{col.name.raw}` has pending type/rename/backfill change"
                else none
              let preOne : PreFlightCheck :=
                { label := s!"column check `{targetCon}` on {target.name.raw}.{col.name.raw}",
                  table := target.name.raw,
                  sql := s!"SELECT COUNT(*) FROM {target.name.quoteIdent} WHERE NOT ({expr})",
                  deferredReason? := chkDeferred? }
              match matchColChks with
              | [] => ([.addCheck target.name.raw targetCon expr], [preOne])
              | lc :: _ =>
                  if prevColChk?.any (· != expr) then
                    ([.dropConstraint target.name.raw lc.name, .addCheck target.name.raw targetCon expr], [preOne])
                  else if !lc.validated then
                    ([.validateConstraint target.name.raw lc.name], [preOne])
                  else ([], [])
        (ops ++ tyOps ++ nnOps ++ uqOps ++ fkOps ++ cChkOps, chks ++ nnChks ++ uqChks ++ fkChks ++ cChkPre, added)
  -- 3. Dropped columns
  let dropColOps := liveTbl.columns.filterMap fun lc =>
    if renamedOlds.contains lc.name || target.columns.any (·.name.raw == lc.name) then none
    else some (SchemaOp.dropColumn target.name.raw lc.name)
  -- 4. Primary key change (compare post-rename live PK against desired PK)
  let effectiveLivePk := liveTbl.primaryKey.map fun c =>
    (renamedPairs.find? fun (o, _) => o == c).elim c Prod.snd
  let wantPk := target.effectivePk
  let pkOps := if effectiveLivePk == wantPk then [] else [.changePrimaryKey target.name.raw liveTbl.primaryKey wantPk]
  -- 5. Table CHECK constraints (add, replace edited, validate unvalidated, drop removed)
  let anyTypeChanged := colOps.any fun | .alterColumnType _ _ _ _ _ _ => true | _ => false
  let tblChkDeferred? : Option String :=
    if !addedCols.isEmpty || !renameOps.isEmpty || hasTblBackfill || anyTypeChanged then
      some s!"table `{target.name.raw}` has pending column/type/backfill changes in this migration"
    else none
  let (chkOps, chkPre) := target.checks.zipIdx.foldl (init := (([] : List SchemaOp), ([] : List PreFlightCheck))) fun (ops, pre) (expr, i) =>
    let cn := target.chkName i
    let prevExpr? := appChecks.lookup cn
    let mkPre (lbl : String) : PreFlightCheck :=
      { label := lbl, table := target.name.raw,
        sql := s!"SELECT COUNT(*) FROM {target.name.quoteIdent} WHERE NOT ({expr})",
        deferredReason? := tblChkDeferred? }
    match tblLiveChecks.find? (·.name == cn) with
    | some lc =>
        if prevExpr?.any (· != expr) then
          (ops ++ [.dropConstraint target.name.raw cn, .addCheck target.name.raw cn expr], pre ++ [mkPre s!"replace CHECK `{cn}` on {target.name.raw}"])
        else if lc.validated then (ops, pre)
        else
          (ops ++ [.validateConstraint target.name.raw cn], pre ++ [mkPre s!"validate CHECK `{cn}` on {target.name.raw}"])
    | none =>
        (ops ++ [.addCheck target.name.raw cn expr], pre ++ [mkPre s!"check constraint `{cn}` on {target.name.raw}"])
  let wantChkNames := target.checks.zipIdx.map fun (_, i) => target.chkName i
  let qedChkPfx := s!"qed_chk_{target.name.raw}_"
  let dropChkOps := tblLiveChecks.filterMap fun lc =>
    if (lc.name.startsWith qedChkPfx || appChecks.any (·.1 == lc.name)) && !wantChkNames.contains lc.name then
      some (SchemaOp.dropConstraint target.name.raw lc.name)
    else none
  -- 6. Indexes (create missing, rebuild INVALID, replace edited, drop obsolete Qed-owned idx_<table>_*)
  let idxOps := target.indexes.zipIdx.filterMap fun (idx, i) =>
    let iname := target.idxName i
    match liveTbl.indexes.find? (·.name == iname) with
    | none => some (SchemaOp.createIndex target.name iname idx)
    | some li =>
        if !li.isValid then some (SchemaOp.rebuildInvalidIdx target.name iname idx)
        else
          let prevSpec? := appIdxSpecs.lookup iname
          let specChanged := match prevSpec? with
            | some h => h != idx.specHash
            | none => !li.defSql.isEmpty && !indexDefMatchesMethod li.defSql idx.method
          if li.isUnique != idx.isUnique || specChanged then some (SchemaOp.replaceIndex target.name iname idx)
          else none
  let wantIdxNames := target.indexNames
  let qedIdxPfx := s!"idx_{target.name.raw}_"
  let dropIdxOps := liveTbl.indexes.filterMap fun li =>
    if (li.name.startsWith qedIdxPfx || appIdxSpecs.any (·.1 == li.name)) && !wantIdxNames.contains li.name then
      some (SchemaOp.dropIndex target.name.raw li.name)
    else none
  -- 7. Per-table RLS sync (skip if an alterColumnType on this table already restored RLS atomically)
  let rlsAlreadySynced := colOps.any fun | .alterColumnType _ _ _ _ _ (some _) => true | _ => false
  let rlsOps :=
    if !rlsAlreadySynced && needsRlsSync liveTbl target hashChanged then
      [.syncRls target (extraQedPolicies liveTbl target)]
    else []
  let warns := if !dropColOps.isEmpty && renameOps.isEmpty then
      let dropped := dropColOps.filterMap fun | .dropColumn _ c => some c | _ => none
      if !addedCols.isEmpty then
        [s!"table `{target.name.raw}` drops ({", ".intercalate dropped}) and adds ({", ".intercalate addedCols}); if this is a rename, pass `--rename {target.name.raw}.<old>=<new>`"]
      else []
    else []
  (renameOps ++ colOps ++ pkOps ++ chkOps ++ dropChkOps ++ idxOps ++ dropIdxOps ++ dropColOps ++ rlsOps, colChecks ++ chkPre, warns)

private def sortOpsByPhase (ops : List SchemaOp) : List SchemaOp :=
  (List.range 11).flatMap fun ph => ops.filter fun op => op.phase == ph

/-- Compute a complete migration plan from a live catalog (or baseline snapshot) to a target `DbSchemaSnap`.
    Operations are ordered cleanly by phase: extensions -> tables -> renames -> add columns ->
    backfills -> constraint drops/tightening -> indexes -> atomic RLS sync -> drops. -/
def planMigration (live : LiveDbCatalog) (target : DbSchemaSnap) (renames : List RenameSpec := []) : MigrationPlan :=
  let targetHash := target.schemaHash
  let hashChanged := live.appliedHash? != some targetHash
  let extOps := target.extensions.filterMap fun e =>
    if isSafeExtName e && !live.extensions.contains e then some (SchemaOp.createExtension e) else none
  let authOps := if target.hasAuthUsers && !live.hasAuthUsers then [SchemaOp.ensureAuthUsers] else []
  let pendingBackfills := target.backfills.filter fun bf => !live.appliedBackfills.contains bf.hash
  let (orderedTables, hasCycle) := topoSortTables target.tables
  let (tblOps, preChecks, tblWarns) := orderedTables.foldl
    (init := (([] : List SchemaOp), ([] : List PreFlightCheck), ([] : List String))) fun (ops, pre, ws) t =>
    match live.tables.find? (·.name == t.name.raw) with
    | none =>
        let deferFks := hasCycle
        let deferredFkOps :=
          if !deferFks then []
          else t.columns.filterMap fun c =>
            c.references?.map fun (rt, rc) => SchemaOp.addForeignKey t.name.raw c.name.raw rt.raw rc.raw c.onDelete
        let idxs := t.indexes.zipIdx.map fun (idx, i) => SchemaOp.createIndex t.name (t.idxName i) idx
        let rls := if t.hasAnyRls then [SchemaOp.syncRls t []] else []
        (ops ++ [.createTable t deferFks] ++ deferredFkOps ++ idxs ++ rls, pre, ws)
    | some lt =>
        let encs := (target.encCols.lookup t.name.raw).getD []
        let hasTblBf := pendingBackfills.any (·.table == t.name.raw)
        let (o, p, w) := diffOneTable lt t renames encs hashChanged hasTblBf
        (ops ++ o, pre ++ p, ws ++ w)
  let dropCandidates := live.tables.filter fun lt =>
    !(internalTableNames.contains lt.name || target.tables.any (·.name.raw == lt.name))
  -- Order dropped tables children-before-parents so live FK references do not block DROP TABLE
  let rec orderDrops : Nat → List LiveTable → List LiveTable → List LiveTable
    | 0, rem, acc => acc ++ rem
    | _, [], acc => acc
    | fuel + 1, rem, acc =>
        let (leaves, parents) := rem.partition fun t =>
          !rem.any fun other => other.name != t.name && other.foreignKeys.any (·.refTable == t.name)
        if leaves.isEmpty then acc ++ parents
        else orderDrops fuel parents (acc ++ leaves)
  let dropTblOps := (orderDrops (dropCandidates.length + 1) dropCandidates []).map fun lt => SchemaOp.dropTable lt.name
  let bfOps := pendingBackfills.map SchemaOp.runBackfill
  let allOps := sortOpsByPhase (extOps ++ authOps ++ tblOps ++ bfOps ++ dropTblOps)
  let cycleWarn := if hasCycle then ["foreign key cycle detected among tables; circular FKs are deferred after table creation"] else []
  { dbName := target.name, targetHash, ops := allOps, preFlightChecks := preChecks,
    warnings := cycleWarn ++ tblWarns,
    hasDestructive := allOps.any SchemaOp.isDestructive,
    hasBreaking := allOps.any SchemaOp.isBreaking,
    hasPkRewrite := allOps.any fun | .changePrimaryKey _ _ _ => true | _ => false,
    hasEncryptedRename := allOps.any fun | .renameColumn _ _ _ true => true | _ => false }

/-- Validate all `--rename` specs fail-fast before computing the migration plan. -/
def planMigrationChecked (live : LiveDbCatalog) (target : DbSchemaSnap) (renames : List RenameSpec := []) :
    Except String MigrationPlan := do
  validateRenames live target renames
  return planMigration live target renames

/-- Fast read-only startup compatibility check for prod containers.
    Allows additive extra tables/nullable-or-defaulted columns (rolling-deploy friendly),
    but fails closed on missing extensions/tables/columns, type mismatches, nullability
    mismatches in either direction, extra NOT NULL columns without DEFAULT, or RLS drift. -/
def verifyRuntimeCompat (live : LiveDbCatalog) (cfg : DbConfig) (requireAuthUsers : Bool := false) : List String :=
  let extErrs := cfg.extensions.filterMap fun e =>
    if !live.extensions.contains e then some s!"missing required extension `{e}`" else none
  let authErrs := if requireAuthUsers && !live.hasAuthUsers then ["missing required table `_qed_auth_users`"] else []
  let tblErrs := cfg.tables.flatMap fun t =>
    match live.tables.find? (·.name == t.name.raw) with
    | none => [s!"missing required table `{t.name.raw}`"]
    | some lt =>
        let colErrs := t.columns.flatMap fun c =>
          match lt.columns.find? (·.name == c.name.raw) with
          | none => [s!"missing required column `{t.name.raw}.{c.name.raw}`"]
          | some lc =>
              let tyOk := match lc.colType? with
                | some tLive => tLive == c.colType
                | none => c.colType.isSameAsPg lc.pgType
              let tyErr := if tyOk then [] else [s!"column `{t.name.raw}.{c.name.raw}` has type `{lc.pgType}`, expected `{c.colType.render}`"]
              let nnErr :=
                if !c.nullable && lc.nullable then [s!"column `{t.name.raw}.{c.name.raw}` is nullable in DB, expected NOT NULL"]
                else if c.nullable && !lc.nullable then [s!"column `{t.name.raw}.{c.name.raw}` is NOT NULL in DB, expected nullable"]
                else []
              tyErr ++ nnErr
        let extraNotNullErrs := lt.columns.filterMap fun lc =>
          if !t.columns.any (·.name.raw == lc.name) && !lc.nullable && !lc.hasDefault then
            some s!"extra column `{t.name.raw}.{lc.name}` is NOT NULL without DEFAULT (inserts from this binary will fail)"
          else none
        let rlsErrs :=
          if t.hasAnyRls then
            (if !lt.rlsEnabled || !lt.rlsForced then [s!"table `{t.name.raw}` does not have FORCE ROW LEVEL SECURITY enabled"] else []) ++
            (if t.expectedRlsPolicies.any (!lt.policyNames.contains ·) then [s!"table `{t.name.raw}` is missing required RLS policies"] else []) ++
            (if !(extraQedPolicies lt t).isEmpty then [s!"table `{t.name.raw}` has stale Qed RLS policies ({", ".intercalate (extraQedPolicies lt t)})"] else []) ++
            (if t.rlsUpdateTrigger?.isSome && !lt.hasUpdateTrigger then [s!"table `{t.name.raw}` is missing required RLS update trigger"] else [])
          else
            if lt.rlsEnabled || lt.rlsForced then [s!"table `{t.name.raw}` has ROW LEVEL SECURITY enabled in DB, but schema declares no RLS policies"] else []
        colErrs ++ extraNotNullErrs ++ rlsErrs
  extErrs ++ authErrs ++ tblErrs

/-! ### 6. PostgreSQL DDL / SQL Plan Rendering (`online` vs `atomic`) & SQL Splitter -/

private def renderAddColSql (tbl : SqlIdent) (col : ColumnSchema) (def? : Option String) : String :=
  let effDef := def?.orElse fun _ => col.safeDefaultSql
  let defClause := effDef.elim "" (" DEFAULT " ++ ·)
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

private def renderAddCheckSteps (mode : MigrationMode) (t cn expr : String) : List SqlExecStep :=
  let stmt := s!"ALTER TABLE {quotePgIdent t} ADD CONSTRAINT {quotePgIdent cn} CHECK ({expr}){if mode == .online then " NOT VALID" else ""}"
  let base := wrapDoIfNoConstraint "qed_chk" t cn stmt
  if mode == .online then
    [{ label := s!"add CHECK {cn} (NOT VALID)", sql := base },
     { label := s!"validate CHECK {cn}", sql := s!"ALTER TABLE {quotePgIdent t} VALIDATE CONSTRAINT {quotePgIdent cn}", outsideTx := true, useLockTo := false }]
  else [{ label := s!"add CHECK {cn}", sql := base }]

def SchemaOp.toSqlSteps (mode : MigrationMode) : SchemaOp → List SqlExecStep
  | .createExtension e =>
      [{ label := s!"create extension {e}", sql := s!"CREATE EXTENSION IF NOT EXISTS {quotePgIdent e}", outsideTx := mode == .online, useLockTo := false }]
  | .ensureAuthUsers =>
      [{ label := "create table _qed_auth_users", sql := "CREATE TABLE IF NOT EXISTS \"_qed_auth_users\" (\"sub\" TEXT PRIMARY KEY, \"created_at\" BIGINT NOT NULL)" }]
  | .createTable t deferFks =>
      [{ label := s!"create table {t.name.raw}", sql := t.renderCreateTableWith deferFks }]
  | .dropTable t =>
      [{ label := s!"drop table {t}", sql := s!"DROP TABLE IF EXISTS {quotePgIdent t}" }]
  | .renameColumn t o n _ =>
      [{ label := s!"rename column {t}.{o} -> {n}", sql := s!"ALTER TABLE {quotePgIdent t} RENAME COLUMN {quotePgIdent o} TO {quotePgIdent n}" }]
  | .addColumn t c def? =>
      [{ label := s!"add column {t.raw}.{c.name.raw}", sql := renderAddColSql t c def? }]
  | .dropColumn t c =>
      [{ label := s!"drop column {t}.{c}", sql := s!"ALTER TABLE {quotePgIdent t} DROP COLUMN IF EXISTS {quotePgIdent c}" }]
  | .alterColumnType t c _ toT rlsDropPols rlsRestore? =>
      let alterStmt := s!"ALTER TABLE {quotePgIdent t} ALTER COLUMN {quotePgIdent c} TYPE {toT.render} USING ({quotePgIdent c}::{toT.render})"
      let stmts :=
        (rlsDropPols.map fun pn => s!"DROP POLICY IF EXISTS {quotePgIdent pn} ON {quotePgIdent t}") ++
        [alterStmt] ++
        (rlsRestore?.elim [] fun tgt => tgt.renderPostgresRlsSync [])
      [{ label := s!"alter type {t}.{c}", sql := ";\n".intercalate stmts }]
  | .setColumnNotNull t c =>
      match mode with
      | .atomic =>
          [{ label := s!"set not null {t}.{c}", sql := s!"ALTER TABLE {quotePgIdent t} ALTER COLUMN {quotePgIdent c} SET NOT NULL" }]
      | .online =>
          let cn := nnConName t c
          [{ label := s!"add not-null check {t}.{c} (NOT VALID)",
             sql := wrapDoIfNoConstraint "qed_nn" t cn s!"ALTER TABLE {quotePgIdent t} ADD CONSTRAINT {quotePgIdent cn} CHECK ({quotePgIdent c} IS NOT NULL) NOT VALID" },
           { label := s!"validate not-null check {t}.{c}",
             sql := s!"ALTER TABLE {quotePgIdent t} VALIDATE CONSTRAINT {quotePgIdent cn}", outsideTx := true, useLockTo := false },
           { label := s!"set not null {t}.{c}",
             sql := s!"ALTER TABLE {quotePgIdent t} ALTER COLUMN {quotePgIdent c} SET NOT NULL" },
           { label := s!"drop helper check {cn}",
             sql := s!"ALTER TABLE {quotePgIdent t} DROP CONSTRAINT IF EXISTS {quotePgIdent cn}" }]
  | .dropColumnNotNull t c =>
      [{ label := s!"drop not null {t}.{c}", sql := s!"ALTER TABLE {quotePgIdent t} ALTER COLUMN {quotePgIdent c} DROP NOT NULL" }]
  | .changePrimaryKey t oldPk newPk =>
      let newList := ", ".intercalate (newPk.map quotePgIdent)
      let pkCon := fitPgIdent (t ++ "_pkey")
      [{ label := s!"change primary key on {t}",
         sql := s!"-- Primary key change on {quotePgIdent t} ({", ".intercalate oldPk} -> {", ".intercalate newPk}); review before applying:\nALTER TABLE {quotePgIdent t} DROP CONSTRAINT IF EXISTS {quotePgIdent pkCon}, ADD PRIMARY KEY ({newList})" }]
  | .addUnique t c dropInvalidFirst =>
      let cn := uqConName t c
      let dropInv := if dropInvalidFirst then
          [{ label := s!"drop invalid unique index {cn}",
             sql := s!"DROP INDEX {if mode == .online then "CONCURRENTLY " else ""}IF EXISTS {quotePgIdent cn}",
             outsideTx := mode == .online, useLockTo := false }]
        else []
      match mode with
      | .atomic =>
          dropInv ++ [
            { label := s!"add unique {t}.{c}",
              sql := wrapDoIfNoConstraint "qed_uq" t cn s!"ALTER TABLE {quotePgIdent t} ADD CONSTRAINT {quotePgIdent cn} UNIQUE ({quotePgIdent c})" }]
      | .online =>
          dropInv ++ [
           { label := s!"create unique index {cn} CONCURRENTLY",
             sql := s!"CREATE UNIQUE INDEX CONCURRENTLY IF NOT EXISTS {quotePgIdent cn} ON {quotePgIdent t} ({quotePgIdent c})", outsideTx := true, useLockTo := false },
           { label := s!"attach unique constraint {cn}",
             sql := wrapDoIfNoConstraint "qed_uq" t cn s!"ALTER TABLE {quotePgIdent t} ADD CONSTRAINT {quotePgIdent cn} UNIQUE USING INDEX {quotePgIdent cn}" }]
  | .addForeignKey t c rt rc onDel =>
      let cn := fkConName t c
      let stmt := s!"ALTER TABLE {quotePgIdent t} ADD CONSTRAINT {quotePgIdent cn} FOREIGN KEY ({quotePgIdent c}) REFERENCES {quotePgIdent rt}({quotePgIdent rc}){onDel.render}{if mode == .online then " NOT VALID" else ""}"
      let base := wrapDoIfNoConstraint "qed_fk" t cn stmt
      if mode == .online then
        [{ label := s!"add FK {cn} (NOT VALID)", sql := base },
         { label := s!"validate FK {cn}", sql := s!"ALTER TABLE {quotePgIdent t} VALIDATE CONSTRAINT {quotePgIdent cn}", outsideTx := true, useLockTo := false }]
      else [{ label := s!"add FK {cn}", sql := base }]
  | .addCheck t cn expr => renderAddCheckSteps mode t cn expr
  | .dropConstraint t cn =>
      [{ label := s!"drop constraint {t}.{cn}", sql := s!"ALTER TABLE {quotePgIdent t} DROP CONSTRAINT IF EXISTS {quotePgIdent cn}" }]
  | .validateConstraint t cn =>
      [{ label := s!"validate constraint {cn}", sql := s!"ALTER TABLE {quotePgIdent t} VALIDATE CONSTRAINT {quotePgIdent cn}", outsideTx := mode == .online, useLockTo := false }]
  | .createIndex t n idx =>
      [{ label := s!"create index {n}", sql := renderCreateIndex t n idx (mode == .online), outsideTx := mode == .online, useLockTo := false }]
  | .rebuildInvalidIdx t n idx =>
      [{ label := s!"drop invalid index {n}",
         sql := s!"DROP INDEX {if mode == .online then "CONCURRENTLY " else ""}IF EXISTS {quotePgIdent n}", outsideTx := mode == .online, useLockTo := false },
       { label := s!"recreate index {n}",
         sql := renderCreateIndex t n idx (mode == .online), outsideTx := mode == .online, useLockTo := false }]
  | .replaceIndex t n idx =>
      match mode with
      | .atomic =>
          [{ label := s!"drop old index {n}", sql := s!"DROP INDEX IF EXISTS {quotePgIdent n}" },
           { label := s!"recreate index {n}", sql := renderCreateIndex t n idx false }]
      | .online =>
          let tmp := fitPgIdent (n ++ "_qed_new")
          [{ label := s!"clean temp index {tmp}", sql := s!"DROP INDEX CONCURRENTLY IF EXISTS {quotePgIdent tmp}", outsideTx := true, useLockTo := false },
           { label := s!"build replacement index {tmp} CONCURRENTLY", sql := renderCreateIndex t tmp idx true, outsideTx := true, useLockTo := false },
           { label := s!"drop old index {n} CONCURRENTLY", sql := s!"DROP INDEX CONCURRENTLY IF EXISTS {quotePgIdent n}", outsideTx := true, useLockTo := false },
           { label := s!"rename index {tmp} -> {n}", sql := s!"ALTER INDEX {quotePgIdent tmp} RENAME TO {quotePgIdent n}" }]
  | .dropIndex _ n =>
      [{ label := s!"drop index {n}",
         sql := s!"DROP INDEX {if mode == .online then "CONCURRENTLY " else ""}IF EXISTS {quotePgIdent n}", outsideTx := mode == .online, useLockTo := false }]
  | .runBackfill b =>
      [{ label := s!"backfill {b.table}",
         sql := s!"-- WARNING: parameterized backfill on {quotePgIdent b.table} cannot execute as static SQL; run `qed migrate` to execute:\n-- {b.sql}",
         outsideTx := false, useLockTo := false }]
  | .syncRls t extraDrops =>
      let stmts := t.renderPostgresRlsSync extraDrops
      if stmts.isEmpty then []
      else [{ label := s!"sync RLS {t.name.raw}", sql := ";\n".intercalate stmts }]

def MigrationPlan.renderSql (plan : MigrationPlan) (mode : MigrationMode)
    (lockTimeoutMs : Nat := 5000) (stmtTimeoutMs : Nat := 0) : String :=
  if plan.ops.isEmpty then s!"-- Database `{plan.dbName}` is up to date (hash {plan.targetHash}). No SQL to execute.\n"
  else
    let hdr := [
      s!"-- Qed Migration Plan for `{plan.dbName}` (mode: {mode.toString}, target hash: {plan.targetHash})",
      s!"-- Operations: {plan.ops.length}, destructive: {plan.hasDestructive}, breaking: {plan.hasBreaking}"] ++
      (if plan.hasEncryptedRename then
        ["-- WARNING: This plan includes encrypted column rename(s) requiring AEAD re-encryption; run `qed migrate` instead of raw SQL."]
       else [])
    let steps := plan.ops.flatMap (·.toSqlSteps mode)
    let body := match mode with
      | .atomic =>
          let toLines :=
            (if lockTimeoutMs > 0 then [s!"SET LOCAL lock_timeout = '{lockTimeoutMs}ms';"] else []) ++
            (if stmtTimeoutMs > 0 then [s!"SET LOCAL statement_timeout = '{stmtTimeoutMs}ms';"] else [])
          ["BEGIN;"] ++ toLines ++ (steps.map fun st =>
            if st.sql.startsWith "-- WARNING:" then s!"-- {st.label}\n{st.sql}"
            else s!"-- {st.label}\n{st.sql};") ++ ["COMMIT;"]
      | .online =>
          let topStmt := if stmtTimeoutMs > 0 then [s!"SET statement_timeout = '{stmtTimeoutMs}ms';"] else []
          let botStmt := if stmtTimeoutMs > 0 then ["RESET statement_timeout;"] else []
          let renderedSteps := steps.map fun st =>
            if st.sql.startsWith "-- WARNING:" then s!"-- {st.label}\n{st.sql}"
            else if st.outsideTx then s!"-- {st.label} [outside tx]\n{st.sql};"
            else if st.useLockTo && lockTimeoutMs > 0 then
              s!"-- {st.label}\nBEGIN;\nSET LOCAL lock_timeout = '{lockTimeoutMs}ms';\n{st.sql};\nCOMMIT;"
            else s!"-- {st.label}\n{st.sql};"
          topStmt ++ renderedSteps ++ botStmt
    "\n".intercalate (hdr ++ [""] ++ body) ++ "\n"

def MigrationPlan.formatReport (plan : MigrationPlan) (mode : MigrationMode) : String :=
  if plan.ops.isEmpty then s!"Database `{plan.dbName}`: up to date (hash {plan.targetHash}, 0 steps)"
  else
    let opLines := plan.ops.map fun op =>
      let hz := ", ".intercalate (op.hazards.map HazardKind.label)
      s!"  - {op.summary}  [{hz}]"
    let warnLines := plan.warnings.map fun w => s!"  ! warning: {w}"
    let preLines := if plan.preFlightChecks.isEmpty then [] else [s!"  Pre-flight data checks: {plan.preFlightChecks.length}"]
    "\n".intercalate (
      [s!"Database `{plan.dbName}` ({mode.toString} mode, {plan.ops.length} step(s), hash {plan.targetHash}):"] ++
      opLines ++ preLines ++ warnLines)

/-! ### 7. Pure PostgreSQL SQL Script Statement Splitter -/

private def isDollarTagChar (c : Char) : Bool :=
  let n := c.toNat
  (65 ≤ n && n ≤ 90) || (97 ≤ n && n ≤ 122) || (48 ≤ n && n ≤ 57) || n == 95

private def scanDollarTag : List Char → List Char → Option (List Char × List Char)
  | '$' :: rest, acc => some (('$' :: acc).reverse.cons '$', rest)
  | c :: rest, acc => if isDollarTagChar c then scanDollarTag rest (c :: acc) else none
  | [], _ => none

private def matchPrefixChars : List Char → List Char → Option (List Char)
  | [], rest => some rest
  | p :: ps, c :: cs => if p == c then matchPrefixChars ps cs else none
  | _ :: _, [] => none

private inductive SqlLexMode where
  | normal | sQuote | dQuote | lineComment | blockComment (depth : Nat) | dollar (tag : List Char)

private def pushStmtIfNonEmpty (hasCode : Bool) (curRev : List Char) (acc : List String) : List String :=
  if !hasCode then acc
  else
    let s := (String.ofList curRev.reverse).trimAscii.toString
    if s.isEmpty then acc else s :: acc

private def splitSqlLoop : SqlLexMode → Bool → List Char → List String → List Char → Nat → List String
  | _, hasCode, curRev, acc, [], _ => (pushStmtIfNonEmpty hasCode curRev acc).reverse
  | _, hasCode, curRev, acc, _, 0 => (pushStmtIfNonEmpty hasCode curRev acc).reverse
  | .normal, hasCode, curRev, acc, c :: rest, fuel + 1 =>
      if c == ';' then
        splitSqlLoop .normal false [] (pushStmtIfNonEmpty hasCode curRev acc) rest fuel
      else if c == '\'' then
        splitSqlLoop .sQuote true (c :: curRev) acc rest fuel
      else if c == '"' then
        splitSqlLoop .dQuote true (c :: curRev) acc rest fuel
      else if c == '-' then
        match rest with
        | '-' :: rest2 =>
            let cur' := if hasCode then '-' :: '-' :: curRev else curRev
            splitSqlLoop .lineComment hasCode cur' acc rest2 fuel
        | _ => splitSqlLoop .normal true (c :: curRev) acc rest fuel
      else if c == '/' then
        match rest with
        | '*' :: rest2 =>
            let cur' := if hasCode then '*' :: '/' :: curRev else curRev
            splitSqlLoop (.blockComment 1) hasCode cur' acc rest2 fuel
        | _ => splitSqlLoop .normal true (c :: curRev) acc rest fuel
      else if c == '$' then
        match scanDollarTag rest [] with
        | some (tag, afterTag) =>
            splitSqlLoop (.dollar tag) true (tag.reverse ++ curRev) acc afterTag fuel
        | none => splitSqlLoop .normal true (c :: curRev) acc rest fuel
      else
        let hc := hasCode || !c.isWhitespace
        let cur' := if hc then c :: curRev else curRev
        splitSqlLoop .normal hc cur' acc rest fuel
  | .sQuote, _, curRev, acc, c :: rest, fuel + 1 =>
      if c == '\'' then
        match rest with
        | '\'' :: rest2 => splitSqlLoop .sQuote true ('\'' :: '\'' :: curRev) acc rest2 fuel
        | _ => splitSqlLoop .normal true (c :: curRev) acc rest fuel
      else splitSqlLoop .sQuote true (c :: curRev) acc rest fuel
  | .dQuote, _, curRev, acc, c :: rest, fuel + 1 =>
      if c == '"' then
        match rest with
        | '"' :: rest2 => splitSqlLoop .dQuote true ('"' :: '"' :: curRev) acc rest2 fuel
        | _ => splitSqlLoop .normal true (c :: curRev) acc rest fuel
      else splitSqlLoop .dQuote true (c :: curRev) acc rest fuel
  | .lineComment, hasCode, curRev, acc, c :: rest, fuel + 1 =>
      let cur' := if hasCode then c :: curRev else curRev
      if c == '\n' then splitSqlLoop .normal hasCode cur' acc rest fuel
      else splitSqlLoop .lineComment hasCode cur' acc rest fuel
  | .blockComment depth, hasCode, curRev, acc, c :: rest, fuel + 1 =>
      if c == '/' then
        match rest with
        | '*' :: rest2 =>
            let cur' := if hasCode then '*' :: '/' :: curRev else curRev
            splitSqlLoop (.blockComment (depth + 1)) hasCode cur' acc rest2 fuel
        | _ => splitSqlLoop (.blockComment depth) hasCode (if hasCode then c :: curRev else curRev) acc rest fuel
      else if c == '*' then
        match rest with
        | '/' :: rest2 =>
            let nextMode := if depth ≤ 1 then .normal else .blockComment (depth - 1)
            let cur' := if hasCode then '/' :: '*' :: curRev else curRev
            splitSqlLoop nextMode hasCode cur' acc rest2 fuel
        | _ => splitSqlLoop (.blockComment depth) hasCode (if hasCode then c :: curRev else curRev) acc rest fuel
      else splitSqlLoop (.blockComment depth) hasCode (if hasCode then c :: curRev else curRev) acc rest fuel
  | .dollar tag, _, curRev, acc, cs@(c :: rest), fuel + 1 =>
      if c == '$' then
        match matchPrefixChars tag cs with
        | some afterTag => splitSqlLoop .normal true (tag.reverse ++ curRev) acc afterTag fuel
        | none => splitSqlLoop (.dollar tag) true (c :: curRev) acc rest fuel
      else splitSqlLoop (.dollar tag) true (c :: curRev) acc rest fuel

/-- Split a PostgreSQL SQL script into individual non-empty statements, respecting
    single/double quotes, `--` and nested `/* ... */` comments, and `$tag$...$tag$` blocks. -/
def splitSqlStatements (sql : String) : List String :=
  let cs := sql.toList
  splitSqlLoop .normal false [] [] cs (cs.length + 1)

/-! ### 8. Pure Verified Proofs -/

private theorem stripArraySuffixRev_append_brackets (cs : List Char) :
    stripArraySuffixRev ((cs ++ ['[', ']']).reverse) =
      let (d, r) := stripArraySuffixRev cs.reverse; (d + 1, r) := by
  simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append, stripArraySuffixRev]

private theorem parseVectorDim_render (n : Nat) :
    parseVectorDim? ("VECTOR(" ++ toString n ++ ")") = some n := by
  unfold parseVectorDim?
  have hrep : toString n = Nat.repr n := rfl
  rw [hrep]
  simp only [String.toList_append, List.cons_append, List.nil_append,
    show "VECTOR(".toList = ['V', 'E', 'C', 'T', 'O', 'R', '('] from rfl,
    show ")".toList = [')'] from rfl, parseVectorDimChars, List.reverse_append,
    List.reverse_cons, List.reverse_nil, List.reverse_reverse, String.ofList_toList]
  exact Qed.Str.parseNat?_repr n

private theorem parsePgScalar_vector_render (n : Nat) :
    parsePgScalar? ("VECTOR(" ++ toString n ++ ")") = some (.vector n) := by
  unfold parsePgScalar?; rw [parseVectorDim_render]

theorem parsePgType_render : ∀ t : SqlColType, parsePgType t.render = some t
  | .text | .int | .bool | .bytes | .float | .timestamptz | .uuid | .jsonb => rfl
  | .vector n => by
      unfold parsePgType SqlColType.render
      have hrev : ("VECTOR(" ++ toString n ++ ")").toList.reverse = ')' :: ("VECTOR(" ++ toString n).toList.reverse := by
        simp only [String.toList_append, show ")".toList = [')'] from rfl, List.reverse_append,
          List.reverse_cons, List.reverse_nil, List.nil_append, List.singleton_append]
      have hstrip : stripArraySuffixRev ("VECTOR(" ++ toString n ++ ")").toList.reverse = (0, ("VECTOR(" ++ toString n ++ ")").toList.reverse) := by
        rw [hrev]; rfl
      rw [hstrip]
      simp only [List.reverse_reverse, String.ofList_toList, parsePgScalar_vector_render, Option.map_some, wrapArrayDepth]
  | .array e => by
      have ih := parsePgType_render e
      unfold parsePgType at ih ⊢
      unfold SqlColType.render
      rw [String.toList_append, show "[]".toList = ['[', ']'] from rfl, stripArraySuffixRev_append_brackets]
      dsimp only at ih ⊢
      cases hs : stripArraySuffixRev e.render.toList.reverse with
      | mk d r =>
          rw [hs] at ih
          dsimp only at ih ⊢
          cases hp : parsePgScalar? (String.ofList r.reverse) with
          | none => rw [hp] at ih; cases ih
          | some base =>
              rw [hp] at ih; simp only [Option.map_some, Option.some.injEq] at ih ⊢
              simp [wrapArrayDepth, ih]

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
  cases h
  rename_i ht ho hn hne
  simp only [Bool.not_eq_true'] at ht ho hn
  refine ⟨?_, ?_, ?_, ?_⟩
  · cases h' : isSafeSqlIdent (Str.trim tbl) <;> simp_all
  · cases h' : isSafeSqlIdent (Str.trim oldCol) <;> simp_all
  · cases h' : isSafeSqlIdent (Str.trim rhs) <;> simp_all
  · intro heq; dsimp only at heq; rw [heq, beq_self_eq_true] at hne; exact hne rfl

private theorem takeUtf8Bytes_length_le : ∀ (cs : List Char) (rem : Nat), (takeUtf8Bytes cs rem).length ≤ rem
  | [], _ => Nat.zero_le _
  | c :: cs, rem => by
      unfold takeUtf8Bytes; dsimp only
      have hpos : 0 < c.utf8Size := by
        unfold Char.utf8Size; dsimp only; split <;> (try split) <;> (try split) <;> omega
      split
      · have ih := takeUtf8Bytes_length_le cs (rem - c.utf8Size)
        simp only [List.length_cons]; omega
      · exact Nat.zero_le _

private theorem fnv1aHex8_length (bytes : ByteArray) : (fnv1aHex8 bytes).length = 8 := by
  unfold fnv1aHex8 fnv1aHexN
  simp [String.length_ofList, List.length_map, List.length_range]

theorem fitPgIdent_len_le (s : String) : (fitPgIdent s).length ≤ 63 := by
  unfold fitPgIdent
  split
  · rename_i h; exact (decide_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1)
  · simp only [String.length_append, String.length_ofList, show "_".length = 1 from rfl, fnv1aHex8_length]
    have h1 := takeUtf8Bytes_length_le s.toList 54
    omega

private theorem pushStmtIfNonEmpty_all {hasCode : Bool} {curRev : List Char} {acc : List String}
    (hacc : ∀ s ∈ acc, s.isEmpty = false) : ∀ s ∈ pushStmtIfNonEmpty hasCode curRev acc, s.isEmpty = false := by
  unfold pushStmtIfNonEmpty
  split
  · exact hacc
  · dsimp only
    split
    · exact hacc
    · intro s hs
      rcases List.mem_cons.1 hs with rfl | hm
      · rename_i hne; exact Bool.eq_false_iff.2 hne
      · exact hacc s hm

private theorem splitSqlLoop_all_nonempty :
    ∀ (fuel : Nat) (mode : SqlLexMode) (hasCode : Bool) (curRev : List Char) (acc : List String) (cs : List Char),
      (∀ s ∈ acc, s.isEmpty = false) → ∀ s ∈ splitSqlLoop mode hasCode curRev acc cs fuel, s.isEmpty = false
  | 0, mode, hasCode, curRev, acc, cs, hacc => by
      cases cs <;> (unfold splitSqlLoop; intro s hs; exact pushStmtIfNonEmpty_all hacc s (List.mem_reverse.1 hs))
  | fuel + 1, mode, hasCode, curRev, acc, [], hacc => by
      unfold splitSqlLoop; intro s hs; exact pushStmtIfNonEmpty_all hacc s (List.mem_reverse.1 hs)
  | fuel + 1, mode, hasCode, curRev, acc, c :: rest, hacc => by
      cases mode <;> (
        unfold splitSqlLoop
        repeat (first
          | exact splitSqlLoop_all_nonempty fuel _ _ _ _ _ (pushStmtIfNonEmpty_all hacc)
          | exact splitSqlLoop_all_nonempty fuel _ _ _ _ _ hacc
          | split
          | dsimp only))

theorem splitSqlStatements_all_nonempty (sql : String) :
    ∀ s ∈ splitSqlStatements sql, s.isEmpty = false :=
  splitSqlLoop_all_nonempty (sql.toList.length + 1) .normal false [] [] sql.toList (by intro s h; cases h)

private theorem length_filter_add_not {α : Type} (p : α → Bool) :
    ∀ xs : List α, (xs.filter p).length + (xs.filter (not ∘ p)).length = xs.length
  | [] => rfl
  | x :: xs => by
      have ih := length_filter_add_not p xs
      cases h : p x <;> simp [Function.comp, h] <;> omega

private theorem topoSortAux_mem_iff : ∀ (fuel : Nat) (rem acc : List TableSchema) (t : TableSchema),
    t ∈ (topoSortAux fuel rem acc).1 ↔ t ∈ acc ∨ t ∈ rem
  | 0, rem, acc, t => by simp [topoSortAux]
  | _ + 1, [], acc, t => by simp [topoSortAux]
  | fuel + 1, r :: rs, acc, t => by
      unfold topoSortAux
      dsimp only
      let p : TableSchema → Bool := fun x => (tableExternalDeps ((r :: rs).map (·.name.raw)) x).isEmpty
      have hpart : (r :: rs).partition p = ((r :: rs).filter p, (r :: rs).filter (not ∘ p)) :=
        List.partition_eq_filter_filter
      change t ∈ (if ((r :: rs).partition p).1.isEmpty then (acc ++ ((r :: rs).partition p).2, true)
        else topoSortAux fuel ((r :: rs).partition p).2 (acc ++ ((r :: rs).partition p).1)).1 ↔ _
      rw [hpart]
      dsimp only
      split
      · rename_i hempty
        have hnil : (r :: rs).filter p = [] := List.isEmpty_iff.mp hempty
        have hfilt : (r :: rs).filter (not ∘ p) = r :: rs := by
          apply List.filter_eq_self.2
          intro x hx
          cases hpx : p x
          · simp [Function.comp, hpx]
          · have hm : x ∈ (r :: rs).filter p := List.mem_filter.2 ⟨hx, hpx⟩
            rw [hnil] at hm; cases hm
        rw [hfilt]; simp [List.mem_append]
      · rw [topoSortAux_mem_iff fuel]
        simp only [List.mem_append, List.mem_filter, Function.comp, Bool.not_eq_true']
        constructor
        · rintro ((ha | ⟨hm, _⟩) | ⟨hm, _⟩)
          · exact Or.inl ha
          · exact Or.inr hm
          · exact Or.inr hm
        · rintro (ha | hm)
          · exact Or.inl (Or.inl ha)
          · cases hpx : p t
            · exact Or.inr ⟨hm, rfl⟩
            · exact Or.inl (Or.inr ⟨hm, rfl⟩)

theorem topoSortTables_mem_iff (tables : List TableSchema) (t : TableSchema) :
    t ∈ (topoSortTables tables).1 ↔ t ∈ tables := by
  simpa [topoSortTables] using topoSortAux_mem_iff (tables.length + 1) tables [] t

private theorem topoSortAux_length : ∀ (fuel : Nat) (rem acc : List TableSchema),
    (topoSortAux fuel rem acc).1.length = acc.length + rem.length
  | 0, rem, acc => by simp [topoSortAux]
  | _ + 1, [], acc => by simp [topoSortAux]
  | fuel + 1, r :: rs, acc => by
      unfold topoSortAux
      dsimp only
      let p : TableSchema → Bool := fun x => (tableExternalDeps ((r :: rs).map (·.name.raw)) x).isEmpty
      have hpart : (r :: rs).partition p = ((r :: rs).filter p, (r :: rs).filter (not ∘ p)) :=
        List.partition_eq_filter_filter
      change (if ((r :: rs).partition p).1.isEmpty then (acc ++ ((r :: rs).partition p).2, true)
        else topoSortAux fuel ((r :: rs).partition p).2 (acc ++ ((r :: rs).partition p).1)).1.length = _
      rw [hpart]
      dsimp only
      have hsum : ((r :: rs).filter p).length + ((r :: rs).filter (not ∘ p)).length = (r :: rs).length :=
        length_filter_add_not p (r :: rs)
      split
      · rename_i hempty
        have hnil : (r :: rs).filter p = [] := List.isEmpty_iff.mp hempty
        rw [hnil] at hsum; simp only [List.length_nil, Nat.zero_add] at hsum
        rw [List.length_append, hsum]
      · rw [topoSortAux_length fuel, List.length_append, Nat.add_assoc, hsum]

theorem topoSortTables_length (tables : List TableSchema) :
    (topoSortTables tables).1.length = tables.length := by
  simpa [topoSortTables] using topoSortAux_length (tables.length + 1) tables []

/-- Ordering property: no earlier table has an external FK reference to a later table. -/
def NoForwardFkDeps (xs : List TableSchema) : Prop :=
  ∀ (i j : Nat) (hi : i < xs.length) (hj : j < xs.length), i < j →
    tableRefsTable (xs[i]'hi) (xs[j]'hj).name.raw = false

private theorem tableExternalDeps_empty_implies_no_ref {rem : List TableSchema} {t u : TableSchema}
    (hEmpty : (tableExternalDeps (rem.map (·.name.raw)) t).isEmpty = true) (hu : u ∈ rem) :
    tableRefsTable t u.name.raw = false := by
  have hnil : tableExternalDeps (rem.map (·.name.raw)) t = [] := List.isEmpty_iff.mp hEmpty
  cases h : tableRefsTable t u.name.raw
  · rfl
  · exfalso
    unfold tableRefsTable at h
    rcases Bool.and_eq_true_iff.mp h with ⟨hne, hany⟩
    rcases List.any_eq_true.mp hany with ⟨c, hcm, href⟩
    cases hrc : c.references? with
    | none => rw [hrc] at href; cases href
    | some p =>
        rcases p with ⟨rt, rc⟩
        rw [hrc] at href
        have hrtEq : rt.raw = u.name.raw := beq_iff_eq.mp href
        have hmem : rt.raw ∈ rem.map (·.name.raw) := hrtEq ▸ List.mem_map.2 ⟨u, hu, rfl⟩
        have hcont : (rem.map (·.name.raw)).contains rt.raw = true := List.contains_iff_mem.2 hmem
        have hne' : (rt.raw != t.name.raw) = true := by
          simp only [bne_iff_ne, ne_eq] at hne ⊢; intro heq; exact hne (hrtEq ▸ heq.symm)
        have hin : rt.raw ∈ tableExternalDeps (rem.map (·.name.raw)) t := by
          unfold tableExternalDeps
          refine List.mem_filterMap.2 ⟨c, hcm, ?_⟩
          simp only [hrc, hne', hcont, Bool.and_self, ↓reduceIte]
        rw [hnil] at hin; cases hin

private theorem noForwardFkDeps_append {xs ys : List TableSchema}
    (hxs : NoForwardFkDeps xs) (hys : NoForwardFkDeps ys)
    (hcross : ∀ x ∈ xs, ∀ y ∈ ys, tableRefsTable x y.name.raw = false) :
    NoForwardFkDeps (xs ++ ys) := by
  intro i j hi hj hij
  by_cases hi1 : i < xs.length
  · by_cases hj1 : j < xs.length
    · simpa [List.getElem_append_left hi1, List.getElem_append_left hj1] using hxs i j hi1 hj1 hij
    · have hj2 : j - xs.length < ys.length := by simp [List.length_append] at hj; omega
      simp only [List.getElem_append_left hi1, List.getElem_append_right (Nat.not_lt.mp hj1)]
      exact hcross (xs[i]'hi1) (List.getElem_mem hi1) (ys[j - xs.length]'hj2) (List.getElem_mem hj2)
  · have hj1 : ¬ j < xs.length := by omega
    have hi2 : i - xs.length < ys.length := by simp [List.length_append] at hi; omega
    have hj2 : j - xs.length < ys.length := by simp [List.length_append] at hj; omega
    simp only [List.getElem_append_right (Nat.not_lt.mp hi1), List.getElem_append_right (Nat.not_lt.mp hj1)]
    exact hys (i - xs.length) (j - xs.length) hi2 hj2 (by omega)

private theorem topoSortAux_acyclic_order : ∀ (fuel : Nat) (rem acc : List TableSchema),
    NoForwardFkDeps acc →
    (∀ a ∈ acc, ∀ r ∈ rem, tableRefsTable a r.name.raw = false) →
    (topoSortAux fuel rem acc).2 = false →
    NoForwardFkDeps (topoSortAux fuel rem acc).1
  | 0, rem, acc, hacc, _, hcyc => by
      unfold topoSortAux at hcyc ⊢
      have hempty : rem = [] := by
        cases rem with | nil => rfl | cons _ _ => simp at hcyc
      subst hempty; simpa using hacc
  | _ + 1, [], acc, hacc, _, _ => by simpa [topoSortAux] using hacc
  | fuel + 1, r :: rs, acc, hacc, hcross, hcyc => by
      unfold topoSortAux at hcyc ⊢
      dsimp only at hcyc ⊢
      let p : TableSchema → Bool := fun x => (tableExternalDeps ((r :: rs).map (·.name.raw)) x).isEmpty
      have hpart : (r :: rs).partition p = ((r :: rs).filter p, (r :: rs).filter (not ∘ p)) :=
        List.partition_eq_filter_filter
      change (if ((r :: rs).partition p).1.isEmpty then (acc ++ ((r :: rs).partition p).2, true)
        else topoSortAux fuel ((r :: rs).partition p).2 (acc ++ ((r :: rs).partition p).1)).2 = false at hcyc
      change NoForwardFkDeps (if ((r :: rs).partition p).1.isEmpty then (acc ++ ((r :: rs).partition p).2, true)
        else topoSortAux fuel ((r :: rs).partition p).2 (acc ++ ((r :: rs).partition p).1)).1
      rw [hpart] at hcyc ⊢
      dsimp only at hcyc ⊢
      split at hcyc
      · cases hcyc
      · rename_i hne
        simp only [hne]
        have hreadySelf : NoForwardFkDeps ((r :: rs).filter p) := by
          intro i j hi hj _
          have hmi : ((r :: rs).filter p)[i]'hi ∈ (r :: rs).filter p := List.getElem_mem hi
          have hmj : ((r :: rs).filter p)[j]'hj ∈ (r :: rs).filter p := List.getElem_mem hj
          exact tableExternalDeps_empty_implies_no_ref (List.mem_filter.1 hmi).2 (List.mem_filter.1 hmj).1
        have haccNext : NoForwardFkDeps (acc ++ (r :: rs).filter p) :=
          noForwardFkDeps_append hacc hreadySelf fun a ha y hy => hcross a ha y (List.mem_filter.1 hy).1
        have hcrossNext : ∀ a ∈ acc ++ (r :: rs).filter p, ∀ b ∈ (r :: rs).filter (not ∘ p),
            tableRefsTable a b.name.raw = false := by
          intro a ha b hb
          rcases List.mem_append.1 ha with ha1 | ha2
          · exact hcross a ha1 b (List.mem_filter.1 hb).1
          · exact tableExternalDeps_empty_implies_no_ref (List.mem_filter.1 ha2).2 (List.mem_filter.1 hb).1
        exact topoSortAux_acyclic_order fuel _ _ haccNext hcrossNext hcyc

/-- Whenever `topoSortTables` reports no FK cycle (`hasCycle = false`), every table's external FK
    parent precedes it in the output order. -/
theorem topoSortTables_acyclic_order (tables : List TableSchema)
    (h : (topoSortTables tables).2 = false) :
    NoForwardFkDeps (topoSortTables tables).1 :=
  topoSortAux_acyclic_order (tables.length + 1) tables []
    (fun _ _ hi => by cases hi) (fun _ ha => by cases ha) h

/-! ### Self-Idempotency of `diffOneTable` & `planMigration` -/

private theorem find?_map_nodup_key {α β : Type} [DecidableEq β]
    (f : α → β) (g : α → γ) (k : γ → β) (hk : ∀ x, k (g x) = f x) :
    ∀ {xs : List α}, (xs.map f).Nodup → ∀ {x : α}, x ∈ xs →
      (xs.map g).find? (fun y => k y == f x) = some (g x)
  | [], _, _, hx => by cases hx
  | a :: as, hnd, x, hx => by
      simp only [List.map_cons, List.nodup_cons] at hnd
      rcases List.mem_cons.1 hx with rfl | hmem
      · simp [hk]
      · have hne : f a ≠ f x := fun heq => hnd.1 (heq ▸ List.mem_map.2 ⟨x, hmem, rfl⟩)
        have hbeq : (k (g a) == f x) = false := by rw [hk]; exact beq_false_of_ne hne
        simp only [List.map_cons, List.find?_cons, hbeq]
        exact find?_map_nodup_key f g k hk hnd.2 hmem

private theorem filterMap_self_eq_nil {α β : Type} {xs : List α} {f : α → Option β}
    (h : ∀ x ∈ xs, f x = none) : xs.filterMap f = [] := by
  induction xs with
  | nil => rfl
  | cons a as ih =>
      simp only [List.filterMap_cons, h a (List.mem_cons_self ..)]
      exact ih fun x hx => h x (List.mem_cons_of_mem _ hx)

private theorem verifyRuntimeCompat_self_table (t : TableSchema)
    (hCols : (t.columns.map (·.name.raw)).Nodup) :
    let lt := LiveTable.ofTableSchema t
    (t.columns.flatMap fun c =>
      match lt.columns.find? (·.name == c.name.raw) with
      | none => [s!"missing required column `{t.name.raw}.{c.name.raw}`"]
      | some lc =>
          let tyOk := match lc.colType? with
            | some tLive => tLive == c.colType
            | none => c.colType.isSameAsPg lc.pgType
          let tyErr := if tyOk then [] else [s!"column `{t.name.raw}.{c.name.raw}` has type `{lc.pgType}`, expected `{c.colType.render}`"]
          let nnErr :=
            if !c.nullable && lc.nullable then [s!"column `{t.name.raw}.{c.name.raw}` is nullable in DB, expected NOT NULL"]
            else if c.nullable && !lc.nullable then [s!"column `{t.name.raw}.{c.name.raw}` is NOT NULL in DB, expected nullable"]
            else []
          tyErr ++ nnErr) = [] := by
  dsimp only
  rw [List.flatMap_eq_nil_iff]
  intro c hc
  have hfind := find?_map_nodup_key (·.name.raw)
    (fun c : ColumnSchema => { name := c.name.raw, pgType := c.colType.render, colType? := some c.colType, nullable := c.nullable, hasDefault := false : LiveColumn })
    LiveColumn.name (fun _ => rfl) hCols hc
  simp only [LiveTable.ofTableSchema, hfind, beq_self_eq_true, ↓reduceIte]
  cases c.nullable <;> rfl

/-- `verifyRuntimeCompat` reports zero errors when checked against a catalog matching `cfg`. -/
theorem verifyRuntimeCompat_self_empty (cfg : DbConfig) (requireAuthUsers : Bool)
    (hTbls : (cfg.tables.map (·.name.raw)).Nodup)
    (hCols : ∀ t ∈ cfg.tables, (t.columns.map (·.name.raw)).Nodup) :
    verifyRuntimeCompat (LiveDbCatalog.ofSchemaSnap (DbSchemaSnap.ofDbConfig cfg [] requireAuthUsers)) cfg requireAuthUsers = [] := by
  unfold verifyRuntimeCompat
  have hExt : (cfg.extensions.filterMap fun e =>
      if !(LiveDbCatalog.ofSchemaSnap (DbSchemaSnap.ofDbConfig cfg [] requireAuthUsers)).extensions.contains e
      then some s!"missing required extension `{e}`" else none) = [] := by
    apply filterMap_self_eq_nil
    intro e he
    have hc : cfg.extensions.contains e = true := List.contains_iff_mem.2 he
    simp only [LiveDbCatalog.ofSchemaSnap, DbSchemaSnap.ofDbConfig, hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  have hAuth : (if requireAuthUsers && !(LiveDbCatalog.ofSchemaSnap (DbSchemaSnap.ofDbConfig cfg [] requireAuthUsers)).hasAuthUsers
      then ["missing required table `_qed_auth_users`"] else []) = [] := by
    cases requireAuthUsers <;> rfl
  dsimp only
  rw [hExt, hAuth, List.nil_append, List.nil_append, List.flatMap_eq_nil_iff]
  intro t ht
  have hfind := find?_map_nodup_key (·.name.raw) LiveTable.ofTableSchema LiveTable.name (fun _ => rfl) hTbls ht
  simp only [LiveDbCatalog.ofSchemaSnap, DbSchemaSnap.ofDbConfig, hfind]
  have hCE := verifyRuntimeCompat_self_table t (hCols t ht)
  have hEX : ((LiveTable.ofTableSchema t).columns.filterMap fun lc =>
      if !t.columns.any (·.name.raw == lc.name) && !lc.nullable && !lc.hasDefault then
        some s!"extra column `{t.name.raw}.{lc.name}` is NOT NULL without DEFAULT (inserts from this binary will fail)"
      else none) = [] := by
    apply filterMap_self_eq_nil
    intro lc hlc
    rcases List.mem_map.1 hlc with ⟨c, hcm, rfl⟩
    have hany : t.columns.any (·.name.raw == c.name.raw) = true := List.any_eq_true.2 ⟨c, hcm, beq_self_eq_true _⟩
    simp [hany]
  have hExtraPol : extraQedPolicies (LiveTable.ofTableSchema t) t = [] := by
    unfold extraQedPolicies LiveTable.ofTableSchema
    simp only [List.filter_eq_nil_iff]
    intro pn hpn
    have hc : t.expectedRlsPolicies.contains pn = true := List.contains_iff_mem.2 hpn
    simp only [hc, Bool.not_true, Bool.and_false, Bool.false_eq_true, not_false_eq_true]
  have hMissPol : t.expectedRlsPolicies.any (!t.expectedRlsPolicies.contains ·) = false := by
    rw [List.any_eq_false]
    intro pn hpn
    have hc : t.expectedRlsPolicies.contains pn = true := List.contains_iff_mem.2 hpn
    simp only [hc, Bool.not_true, Bool.false_eq_true, not_false_eq_true]
  dsimp only at hCE ⊢
  rw [hCE, hEX, hExtraPol]
  simp only [LiveTable.ofTableSchema, hMissPol, List.isEmpty_nil, Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.append_nil, List.nil_append]
  by_cases hHas : t.hasAnyRls = true <;> by_cases hTrg : t.rlsUpdateTrigger?.isSome = true <;> simp_all

theorem planMigration_self_noop_empty_tables (snap : DbSchemaSnap) (ht : snap.tables = []) :
    (planMigration (LiveDbCatalog.ofSchemaSnap snap) snap []).ops = [] := by
  unfold planMigration
  simp only [LiveDbCatalog.ofSchemaSnap, ht, topoSortTables, topoSortAux, List.map_nil, List.foldl_nil,
    List.append_nil]
  have hExt : (snap.extensions.filterMap fun e =>
      if isSafeExtName e && !snap.extensions.contains e then some (SchemaOp.createExtension e) else none) = [] := by
    apply filterMap_self_eq_nil
    intro e he
    have hc : snap.extensions.contains e = true := List.contains_iff_mem.2 he
    simp only [hc, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
  have hAuth : (if snap.hasAuthUsers && !snap.hasAuthUsers then [SchemaOp.ensureAuthUsers] else []) = [] := by
    cases snap.hasAuthUsers <;> rfl
  have hBf : (snap.backfills.filter fun bf => !(snap.backfills.map BackfillSpec.hash).contains bf.hash) = [] := by
    rw [List.filter_eq_nil_iff]
    intro bf hbf
    have hc : (snap.backfills.map BackfillSpec.hash).contains bf.hash = true :=
      List.contains_iff_mem.2 (List.mem_map.2 ⟨bf, hbf, rfl⟩)
    simp only [hc, Bool.not_true, Bool.false_eq_true, not_false_eq_true]
  rw [hExt, hAuth, hBf]
  rfl

private theorem validateOneRename_sound {live : LiveDbCatalog} {target : DbSchemaSnap} {r : RenameSpec}
    (h : validateOneRename live target r = .ok ()) :
    ∃ lt ∈ live.tables, lt.name = r.table ∧ lt.columns.any (·.name == r.oldCol) = true ∧
      lt.columns.any (·.name == r.newCol) = false := by
  unfold validateOneRename at h
  dsimp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
  cases hft : target.tables.find? (·.name.raw == r.table) with
  | none => rw [hft] at h; cases h
  | some tgtTbl =>
      rw [hft] at h
      cases htc : tgtTbl.columns.any (·.name.raw == r.newCol) with
      | false => simp [htc] at h
      | true =>
          simp only [htc, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
          cases hfl : live.tables.find? (·.name == r.table) with
          | none => rw [hfl] at h; cases h
          | some liveTbl =>
              rw [hfl] at h
              cases hOld : liveTbl.columns.any (·.name == r.oldCol) with
              | false => simp [hOld] at h
              | true =>
                  simp only [hOld, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
                  cases hNew : liveTbl.columns.any (·.name == r.newCol) with
                  | true => simp [hNew] at h
                  | false =>
                      have hEq : liveTbl.name = r.table := beq_iff_eq.mp (List.find?_some (p := fun x : LiveTable => x.name == r.table) hfl)
                      exact ⟨liveTbl, List.mem_of_find?_eq_some hfl, hEq, hOld, hNew⟩

private theorem validateRenameList_sound {live : LiveDbCatalog} {target : DbSchemaSnap} :
    ∀ {rs : List RenameSpec}, validateRenameList live target rs = .ok () →
      ∀ r ∈ rs, ∃ lt ∈ live.tables, lt.name = r.table ∧ lt.columns.any (·.name == r.oldCol) = true ∧
        lt.columns.any (·.name == r.newCol) = false
  | [], _, _, hr => by cases hr
  | a :: as, h, r, hr => by
      unfold validateRenameList at h
      dsimp only [bind, Except.bind] at h
      cases ha : validateOneRename live target a with
      | error e => rw [ha] at h; cases h
      | ok u =>
          rw [ha] at h
          rcases List.mem_cons.1 hr with rfl | hm
          · exact validateOneRename_sound ha
          · exact validateRenameList_sound h r hm

/-- Applying `validateRenames` succeeds only when every rename refers to an existing live column
    and an existing target column that is not yet in the live table. -/
theorem validateRenames_sound {live : LiveDbCatalog} {target : DbSchemaSnap} {renames : List RenameSpec}
    (h : validateRenames live target renames = .ok ()) :
    ∀ r ∈ renames, ∃ lt ∈ live.tables, lt.name = r.table ∧ lt.columns.any (·.name == r.oldCol) = true ∧
      lt.columns.any (·.name == r.newCol) = false := by
  unfold validateRenames at h
  dsimp only [bind, Except.bind] at h
  split at h
  · cases h
  · exact validateRenameList_sound h

end Qed.Server.Db.Migrate
