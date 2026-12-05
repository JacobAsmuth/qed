module
prelude
public import Qed.Prelude
public import Qed.Server.Db.Core
public import Qed.Json.Basic
public import Qed.Cloud.Env
import Init.Data.Array.QSort.Basic

public section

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

private def parseVectorDim? (s : String) : Option Nat := parseVectorDimChars (Qed.Str.toChars s)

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

def parsePgType (raw : String) : Option SqlColType :=
  let (depth, baseRev) := stripArraySuffixRev (Qed.Str.toChars raw).reverse
  (parsePgScalar? (String.ofList baseRev.reverse)).map (wrapArrayDepth depth)

def _root_.Qed.Server.Db.SqlColType.isSameAsPg (want : SqlColType) (livePgType : String) : Bool := parsePgType livePgType == some want

def _root_.Qed.Server.Db.TableSchema.effectivePk (t : TableSchema) : List String :=
  if !t.primaryKey.isEmpty then t.primaryKey.map (·.raw) else t.columns.filterMap fun c => if c.isPrimaryKey then some c.name.raw else none

def _root_.Qed.Server.Db.TableSchema.expectedRlsPolicies (t : TableSchema) : List String :=
  [("read", t.rlsRead?), ("insert", t.rlsInsert?), ("update", t.rlsUpdate?), ("delete", t.rlsDelete?)].filterMap fun (tag, o) =>
    o.map fun _ => t.rlsPolicyName tag

def fkConName (tbl col : String) : String := fitPgIdent ("qed_fk_" ++ tbl ++ "_" ++ col)
def uqConName (tbl col : String) : String := fitPgIdent ("qed_uq_" ++ tbl ++ "_" ++ col)
def nnConName (tbl col : String) : String := fitPgIdent ("qed_nn_" ++ tbl ++ "_" ++ col)
def colChkConName (tbl col : String) : String := fitPgIdent ("qed_colchk_" ++ tbl ++ "_" ++ col)
def autoColChkName (tbl col : String) : String := String.ofList ((Qed.Str.toChars (tbl ++ "_" ++ col ++ "_check")).take 63)
def isColCheckName (tbl col conName : String) : Bool := conName == colChkConName tbl col || conName == autoColChkName tbl col
def isQedPolicyName (tblName pName : String) : Bool :=
  ["read", "insert", "update", "delete"].any fun tag => pName == fitPgIdent ("qed_" ++ tag ++ "_" ++ tblName) || pName.startsWith s!"qed_{tag}_"

/-! ### 2. Canonical Schema Snapshot Types, Per-Table State Hashes & JSON Codecs -/

structure EncColMeta where (colName keyEnv : String) (fallback? : Option String := none) (prevKeys : List (String × Option String) := []) deriving Inhabited
json_obj_codec% EncColMeta [colName, keyEnv, fallback? := none, prevKeys := []]
def EncColMeta.redacted (e : EncColMeta) : EncColMeta := { e with fallback? := none, prevKeys := e.prevKeys.map fun (k, _) => (k, none) }

structure BackfillSpec where (table sql : String) (setSql whereSql : String := "") (params : List SqlVal := []) deriving Inhabited
json_obj_codec% BackfillSpec [table, sql, setSql := "", whereSql := "", params := []]

def optF {α : Type} [FromJson α] (j : Json) (k : String) (d : α) : Except String α := (·.getD d) <$> fromField (α := Option α) j k

instance : ToJson SqlColType := ⟨fun t => .str t.render⟩
instance : FromJson SqlColType := ⟨fun j => (j.str?.elim (.error "expected SQL column type string") fun s => (parsePgType s).elim (.error s!"invalid SQL column type `{s}`") .ok)⟩

instance : ToJson OnDeleteAction := ⟨fun | .noAction => .str "noAction" | .cascade => .str "cascade" | .setNull => .str "setNull" | .restrict => .str "restrict"⟩
instance : FromJson OnDeleteAction := ⟨fun j => match j.str? with
  | some "noAction" => .ok .noAction | some "cascade" => .ok .cascade | some "setNull" => .ok .setNull | some "restrict" => .ok .restrict
  | _ => .error "invalid onDelete action"⟩

instance : ToJson ColumnSchema := ⟨fun c => .obj [
  ("name", toJson c.name), ("colType", toJson c.colType), ("nullable", toJson c.nullable),
  ("isPrimaryKey", toJson c.isPrimaryKey), ("isUnique", toJson c.isUnique), ("isImmutable", toJson c.isImmutable),
  ("references", toJson c.references?), ("onDelete", toJson c.onDelete), ("checkSql", toJson c.checkSql?)]⟩
instance : FromJson ColumnSchema := ⟨fun j => do
  return { name := (← fromField j "name"), colType := (← fromField j "colType"), nullable := (← optF j "nullable" false),
           isPrimaryKey := (← optF j "isPrimaryKey" false), isUnique := (← optF j "isUnique" false), isImmutable := (← optF j "isImmutable" false),
           references? := (← fromField j "references"), onDelete := (← optF j "onDelete" .noAction), checkSql? := (← fromField j "checkSql") }⟩

instance : ToJson IndexMethod := ⟨fun
  | .btree => .obj [("kind", .str "btree")] | .gin => .obj [("kind", .str "gin")] | .trgm => .obj [("kind", .str "trgm")]
  | .search lang => .obj [("kind", .str "search"), ("arg", .str lang)]
  | .hnsw op => .obj [("kind", .str "hnsw"), ("arg", .str op)] | .ivfflat op => .obj [("kind", .str "ivfflat"), ("arg", .str op)]⟩
instance : FromJson IndexMethod := ⟨fun j => do match ← fromField (α := String) j "kind" with
  | "btree" => return .btree | "gin" => return .gin | "trgm" => return .trgm
  | "search" => return .search (← optF j "arg" "english")
  | "hnsw" => return .hnsw (← optF j "arg" "vector_cosine_ops") | "ivfflat" => return .ivfflat (← optF j "arg" "vector_cosine_ops")
  | k => .error s!"unknown index method `{k}`"⟩

instance : ToJson IndexSchema := ⟨fun idx => .obj [("exprs", toJson idx.exprs), ("isUnique", toJson idx.isUnique), ("method", toJson idx.method), ("whereSql", toJson idx.whereSql?), ("pureCols", toJson idx.pureCols)]⟩
instance : FromJson IndexSchema := ⟨fun j => do
  return { exprs := (← fromField j "exprs"), isUnique := (← optF j "isUnique" false), method := (← optF j "method" .btree), whereSql? := (← fromField j "whereSql"), pureCols := (← optF j "pureCols" []) }⟩

instance : ToJson RlsNarrowKind := ⟨fun
  | .readMeta => .obj [("kind", .str "readMeta")] | .count => .obj [("kind", .str "count")]
  | .colRead bs => .obj [("kind", .str "colRead"), ("byCols", toJson bs)]⟩
instance : FromJson RlsNarrowKind := ⟨fun j => do match ← fromField (α := String) j "kind" with
  | "readMeta" => return .readMeta | "count" => return .count
  | "colRead" => return .colRead (← optF j "byCols" []) | k => .error s!"unknown RlsNarrowKind `{k}`"⟩
json_obj_codec% RlsNarrowSchema [kind, sqlName, cols := [], whereSql]

instance : ToJson TableSchema := ⟨fun t => .obj [
  ("name", toJson t.name), ("columns", toJson t.columns), ("primaryKey", toJson t.primaryKey), ("indexes", toJson t.indexes), ("checks", toJson t.checks),
  ("rlsRead", toJson t.rlsRead?), ("rlsInsert", toJson t.rlsInsert?), ("rlsUpdate", toJson t.rlsUpdate?), ("rlsDelete", toJson t.rlsDelete?),
  ("rlsUpdateTrigger", toJson t.rlsUpdateTrigger?), ("rlsNarrows", toJson t.rlsNarrows)]⟩
instance : FromJson TableSchema := ⟨fun j => do
  return { name := (← fromField j "name"), columns := (← fromField j "columns"), primaryKey := (← optF j "primaryKey" []), indexes := (← optF j "indexes" []), checks := (← optF j "checks" []),
           rlsRead? := (← fromField j "rlsRead"), rlsInsert? := (← fromField j "rlsInsert"), rlsUpdate? := (← fromField j "rlsUpdate"), rlsDelete? := (← fromField j "rlsDelete"),
           rlsUpdateTrigger? := (← fromField j "rlsUpdateTrigger"), rlsNarrows := (← optF j "rlsNarrows" []) }⟩

instance : ToJson DeployEnv := ⟨fun e => .str e.toString⟩
instance : FromJson DeployEnv := ⟨fun j => (j.str?.bind DeployEnv.parse?).elim (.error "expected deploy env (dev, preview, staging, or prod)") .ok⟩

instance : ToJson DbEndpoint := ⟨fun
  | .urlEnv v => .obj [("kind", .str "urlEnv"), ("envVar", .str v)]
  | .postgresEnv v => .obj [("kind", .str "postgresEnv"), ("envVar", .str v)]
  | .postgresUrl u g => .obj [("kind", .str "postgresUrl"), ("url", .str u), ("ssrfGuard", .bool g)]
  | .localPostgres nm => .obj [("kind", .str "localPostgres"), ("dbName", .str nm)]
  | .managedPostgres nm env => .obj [("kind", .str "managedPostgres"), ("dbName", .str nm), ("env", toJson env)]⟩
instance : FromJson DbEndpoint := ⟨fun j => do match ← fromField (α := String) j "kind" with
  | "urlEnv" => return .urlEnv (← fromField j "envVar") | "postgresEnv" => return .postgresEnv (← fromField j "envVar")
  | "postgresUrl" => return .postgresUrl (← fromField j "url") (← optF j "ssrfGuard" true)
  | "localPostgres" => return .localPostgres (← fromField j "dbName")
  | "managedPostgres" => return .managedPostgres (← fromField j "dbName") (← fromField j "env")
  | k => .error s!"unknown DbEndpoint kind `{k}`"⟩

instance [ToJson α] : ToJson (EnvMap α) := ⟨fun m => .obj [("dev", toJson m.dev), ("preview", toJson m.preview), ("staging", toJson m.staging), ("prod", toJson m.prod)]⟩
instance [FromJson α] : FromJson (EnvMap α) := ⟨fun j => do return { dev := (← fromField j "dev"), preview := (← fromField j "preview"), staging := (← fromField j "staging"), prod := (← fromField j "prod") }⟩

json_obj_codec% RlsFnSchema [name, sqlName, paramTypes := [], bodySql]

private def fnv1aHex (bytes : ByteArray) : String := fnv1aHexN 16 bytes
def BackfillSpec.hash (b : BackfillSpec) : String := fnv1aHex (toJson b).render.toUTF8
def _root_.Qed.Server.Db.IndexSchema.specHash (idx : IndexSchema) : String := fnv1aHex (toJson idx).render.toUTF8
def _root_.Qed.Server.Db.RlsFnSchema.specHash (f : RlsFnSchema) : String := fnv1aHex (toJson f).render.toUTF8
def _root_.Qed.Server.Db.TableSchema.rlsHash (t : TableSchema) : String :=
  fnv1aHex (Json.obj [("r", toJson t.rlsRead?), ("i", toJson t.rlsInsert?), ("u", toJson t.rlsUpdate?), ("d", toJson t.rlsDelete?), ("t", toJson t.rlsUpdateTrigger?), ("n", toJson t.rlsNarrows)]).render.toUTF8

structure AppliedTableMeta where (table : String) (rlsHash : String := "") (checks colChks idxSpecs : List (String × String) := []) deriving Inhabited
json_obj_codec% AppliedTableMeta [table, rlsHash := "", checks := [], colChks := [], idxSpecs := []]

structure AppliedDbMeta where (backfills : List String := []) (tables : List AppliedTableMeta := []) (rlsFns : List (String × String) := []) deriving Inhabited
json_obj_codec% AppliedDbMeta [backfills := [], tables := [], rlsFns := []]

def _root_.Qed.Server.Db.TableSchema.toAppliedMeta (t : TableSchema) : AppliedTableMeta :=
  { table := t.name.raw, rlsHash := t.rlsHash,
    checks := t.checks.zipIdx.map fun (expr, i) => (t.chkName i, expr),
    colChks := t.columns.filterMap fun c => c.checkSql?.map fun e => (c.name.raw, e),
    idxSpecs := t.indexes.zipIdx.map fun (idx, i) => (t.idxName i, idx.specHash) }

structure DbSchemaSnap where
  (name : String) (isManaged hasAuthUsers : Bool := false)
  (endpoint : DbEndpoint := .localPostgres "") (devFallback? : Option DbEndpoint := none) (envEndpoints? : Option (EnvMap DbEndpoint) := none)
  (extensions : List String := []) (tables : List TableSchema := []) (backfills : List BackfillSpec := []) (encCols : List (String × List EncColMeta) := [])
  (migrationEndpoint? : Option DbEndpoint := none) (migrationEnvEndpoints? : Option (EnvMap DbEndpoint) := none) (rlsFns : List RlsFnSchema := [])
deriving Inhabited
json_obj_codec% DbSchemaSnap [name, isManaged := false, hasAuthUsers := false, endpoint := .localPostgres "", devFallback? := none, envEndpoints? := none, extensions := [], tables := [], backfills := [], encCols := [], migrationEndpoint? := none, migrationEnvEndpoints? := none, rlsFns := []]

def DbSchemaSnap.usesTwoRoleRls (s : DbSchemaSnap) : Bool := s.migrationEndpoint?.isSome || s.migrationEnvEndpoints?.isSome

structure SchemaBaseline where (version : Nat := 1) (rootModule schemaHash : String := "") (databases : List DbSchemaSnap := []) deriving Inhabited
json_obj_codec% SchemaBaseline [version := 1, rootModule := "", schemaHash := "", databases := []]

def DbSchemaSnap.toDbConfig (s : DbSchemaSnap) : DbConfig :=
  { name := s.name, endpoint := s.endpoint, devFallback? := s.devFallback?, envEndpoints? := s.envEndpoints?, isManaged := s.isManaged, tables := s.tables, extensions := s.extensions,
    migrationEndpoint? := s.migrationEndpoint?, migrationEnvEndpoints? := s.migrationEnvEndpoints?, rlsFns := s.rlsFns }

def compileBackfillSpec (q : SqlQuery) : Option BackfillSpec :=
  q.compileUpdateParts?.map fun (tbl, setSql, whereSql, params) => { table := tbl.raw, sql := q.compile.1, setSql, whereSql, params := params.toList }

def DbSchemaSnap.ofDbConfig (cfg : DbConfig) (encCols : List (String × List EncColMeta) := []) (hasAuthUsers : Bool := false) : DbSchemaSnap :=
  { name := cfg.name, isManaged := cfg.isManaged, hasAuthUsers, endpoint := cfg.endpoint, devFallback? := cfg.devFallback?,
    envEndpoints? := cfg.envEndpoints?, extensions := cfg.extensions, tables := cfg.tables, backfills := cfg.backfills.filterMap compileBackfillSpec, encCols,
    migrationEndpoint? := cfg.migrationEndpoint?, migrationEnvEndpoints? := cfg.migrationEnvEndpoints?, rlsFns := cfg.rlsFns }

def DbSchemaSnap.toAppliedMeta (s : DbSchemaSnap) (prevBackfills : List String := []) : AppliedDbMeta :=
  { backfills := (prevBackfills ++ s.backfills.map BackfillSpec.hash).eraseDups, tables := s.tables.map TableSchema.toAppliedMeta,
    rlsFns := s.rlsFns.map fun f => (f.sqlName, f.specHash) }

private def redactEndpoint : DbEndpoint → DbEndpoint | .postgresUrl _ g => .postgresUrl "<redacted>" g | other => other
private def redactEnvMap (m : EnvMap DbEndpoint) : EnvMap DbEndpoint :=
  { dev := redactEndpoint m.dev, preview := redactEndpoint m.preview, staging := redactEndpoint m.staging, prod := redactEndpoint m.prod }

def DbSchemaSnap.redactedForBaseline (s : DbSchemaSnap) : DbSchemaSnap :=
  { s with endpoint := redactEndpoint s.endpoint, devFallback? := s.devFallback?.map redactEndpoint,
           envEndpoints? := s.envEndpoints?.map redactEnvMap,
           migrationEndpoint? := s.migrationEndpoint?.map redactEndpoint,
           migrationEnvEndpoints? := s.migrationEnvEndpoints?.map redactEnvMap,
           encCols := s.encCols.map fun (t, cs) => (t, cs.map EncColMeta.redacted) }

def DbSchemaSnap.schemaHash (s : DbSchemaSnap) : String :=
  fnv1aHex (Json.obj [("name", .str s.name), ("hasAuthUsers", toJson s.hasAuthUsers), ("twoRole", toJson s.usesTwoRoleRls),
    ("extensions", toJson s.extensions), ("rlsFns", toJson s.rlsFns), ("tables", toJson s.tables)]).render.toUTF8

def canonicalBaselineHash (dbs : List DbSchemaSnap) : String :=
  let sorted := (dbs.toArray.qsort fun a b => a.name < b.name).toList
  fnv1aHex (Json.arr (sorted.map fun d => .obj [("name", .str d.name), ("hash", .str d.schemaHash)])).render.toUTF8

def SchemaBaseline.mkChecked (rootModule : String) (dbs : List DbSchemaSnap) : SchemaBaseline :=
  let sorted := (dbs.toArray.qsort fun a b => a.name < b.name).toList
  { version := 1, rootModule, schemaHash := canonicalBaselineHash sorted, databases := sorted }

def SchemaBaseline.mergeUpdate (existing? : Option SchemaBaseline) (rootModule : String) (updated : List DbSchemaSnap) : SchemaBaseline :=
  let cleanUpdated := updated.map DbSchemaSnap.redactedForBaseline
  let keptOld := existing?.elim [] fun ex => (ex.databases.filter fun old => !cleanUpdated.any (·.name == old.name)).map DbSchemaSnap.redactedForBaseline
  SchemaBaseline.mkChecked (if !rootModule.isEmpty then rootModule else existing?.elim rootModule (·.rootModule)) (keptOld ++ cleanUpdated)

/-! ### 3. Live PostgreSQL Catalog Model -/

def internalTableNames : List String := ["_qed_migrations", "_qed_migration_state", "_qed_auth_users"]

structure LiveColumn where (name pgType : String) (colType? : Option SqlColType := none) (nullable hasDefault : Bool := false) deriving Inhabited
structure LiveUnique where (name : String) (cols : List String) deriving Inhabited
structure LiveFk where (name col refTable refCol : String) (onDelete : OnDeleteAction := .noAction) (validated : Bool := true) deriving Inhabited
structure LiveCheck where (name expr : String) (validated : Bool := true) (cols : List String := []) deriving Inhabited
structure LiveIndex where (name : String) (defSql : String := "") (isUnique : Bool := false) (isValid : Bool := true) deriving Inhabited
structure LiveRlsFn where
  (name : String) (argSig : String := "") (argTypes? : Option (List SqlColType) := none)
  (isSecDef searchPathPinned publicExecutable runtimeExecutable ownedByRuntime : Bool := false)
deriving Inhabited
structure LiveRlsView where
  (name : String) (securityBarrier publicSelectable runtimeSelectable ownedByRuntime : Bool := false)
deriving Inhabited

structure LiveTable where
  (name : String) (columns : List LiveColumn := []) (primaryKey : List String := []) (uniques : List LiveUnique := [])
  (foreignKeys : List LiveFk := []) (checks : List LiveCheck := []) (indexes : List LiveIndex := [])
  (rlsEnabled rlsForced runtimeIsOwner : Bool := false) (policyNames : List String := [])
  (hasUpdateTrigger : Bool := false) (updateTriggerPinned : Bool := true) (appliedMeta? : Option AppliedTableMeta := none)
deriving Inhabited
structure LiveDbCatalog where
  (extensions : List String := []) (tables : List LiveTable := [])
  (appliedHash? appliedCopyHash? : Option String := none)
  (appliedBackfills : List String := []) (hasAuthUsers : Bool := false)
  (runtimeRoleBypass : Bool := false) (rlsFns : List LiveRlsFn := []) (rlsViews : List LiveRlsView := [])
  (appliedRlsFns : List (String × String) := [])
deriving Inhabited

def LiveTable.ofTableSchema (t : TableSchema) (forceRls : Bool := true) : LiveTable :=
  { name := t.name.raw,
    columns := t.columns.map fun c => { name := c.name.raw, pgType := c.colType.render, colType? := some c.colType, nullable := c.nullable, hasDefault := false },
    primaryKey := t.effectivePk,
    uniques := t.columns.filterMap fun c => if c.isUnique && !c.isPrimaryKey then some { name := uqConName t.name.raw c.name.raw, cols := [c.name.raw] } else none,
    foreignKeys := t.columns.filterMap fun c => c.references?.map fun (rt, rc) =>
      { name := fkConName t.name.raw c.name.raw, col := c.name.raw, refTable := rt.raw, refCol := rc.raw, onDelete := c.onDelete, validated := true },
    checks := (t.checks.zipIdx.map fun (expr, i) => { name := t.chkName i, expr, validated := true, cols := [] }) ++
      (t.columns.filterMap fun c => c.checkSql?.map fun expr => { name := colChkConName t.name.raw c.name.raw, expr, validated := true, cols := [c.name.raw] }),
    indexes := t.indexes.zipIdx.map fun (idx, i) => { name := t.idxName i, isUnique := idx.isUnique, isValid := true },
    rlsEnabled := t.hasAnyRls, rlsForced := t.hasAnyRls && forceRls, runtimeIsOwner := false, policyNames := t.expectedRlsPolicies,
    hasUpdateTrigger := t.rlsUpdateTrigger?.isSome, updateTriggerPinned := true, appliedMeta? := some t.toAppliedMeta }

def LiveRlsFn.ofSchema (f : RlsFnSchema) : LiveRlsFn :=
  { name := f.sqlName, argSig := f.paramSig, argTypes? := some f.paramTypes,
    isSecDef := true, searchPathPinned := true, publicExecutable := false, runtimeExecutable := true, ownedByRuntime := false }

def LiveRlsFn.ofNarrow? (n : RlsNarrowSchema) : Option LiveRlsFn :=
  match n.kind with
  | .colRead (b :: bs) => some { name := n.sqlName.raw, argSig := n.paramSig, argTypes? := some ((b :: bs).map Prod.snd), isSecDef := true, searchPathPinned := true, publicExecutable := false, runtimeExecutable := true, ownedByRuntime := false }
  | .count => some { name := n.sqlName.raw, argSig := "JSONB", argTypes? := some [.jsonb], isSecDef := true, searchPathPinned := true, publicExecutable := false, runtimeExecutable := true, ownedByRuntime := false }
  | _ => none

def LiveRlsView.ofNarrow? (n : RlsNarrowSchema) : Option LiveRlsView :=
  if n.isView then some { name := n.sqlName.raw, securityBarrier := true, publicSelectable := false, runtimeSelectable := true, ownedByRuntime := false } else none

def LiveDbCatalog.ofSchemaSnap (snap : DbSchemaSnap) : LiveDbCatalog :=
  let forceRls := !snap.usesTwoRoleRls
  { extensions := snap.extensions, tables := snap.tables.map (LiveTable.ofTableSchema · forceRls),
    appliedHash? := some snap.schemaHash, appliedCopyHash? := some snap.schemaHash,
    appliedBackfills := snap.backfills.map BackfillSpec.hash, hasAuthUsers := snap.hasAuthUsers,
    runtimeRoleBypass := false,
    rlsFns := snap.rlsFns.map LiveRlsFn.ofSchema ++ snap.tables.flatMap fun t => t.rlsNarrows.filterMap LiveRlsFn.ofNarrow?,
    rlsViews := snap.tables.flatMap fun t => t.rlsNarrows.filterMap LiveRlsView.ofNarrow?,
    appliedRlsFns := snap.rlsFns.map fun f => (f.sqlName, f.specHash) }

/-! ### 4. Rename Specs, Validation & Unified FK Topological Sort -/

structure RenameSpec where (table oldCol newCol : String) deriving Inhabited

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

def validateRenames (live : LiveDbCatalog) (target : DbSchemaSnap) (renames : List RenameSpec) : Except String Unit := do
  let rec checkDup (seenOld seenNew : List (String × String)) : List RenameSpec → Except String Unit
    | [] => .ok ()
    | r :: rs => do
        if seenOld.contains (r.table, r.oldCol) then throw s!"duplicate `--rename` source column `{r.table}.{r.oldCol}`"
        if seenNew.contains (r.table, r.newCol) then throw s!"duplicate `--rename` target column `{r.table}.{r.newCol}`"
        checkDup ((r.table, r.oldCol) :: seenOld) ((r.table, r.newCol) :: seenNew) rs
  checkDup [] [] renames; validateRenameList live target renames

def tableRefsTable (t : TableSchema) (parentName : String) : Bool :=
  t.name.raw != parentName && t.columns.any fun c => match c.references? with | some (rt, _) => rt.raw == parentName | none => false

private def tableExternalDeps (remNames : List String) (t : TableSchema) : List String :=
  t.columns.filterMap fun c => match c.references? with
    | some (rt, _) => if rt.raw != t.name.raw && remNames.contains rt.raw then some rt.raw else none
    | none => none

/-- Unified Kahn-style topological orderer shared by table creation (`topoSortTables`) and table drops. -/
private def topoOrderAux {α : Type} (isReady : List α → α → Bool) : Nat → List α → List α → List α × Bool
  | 0, rem, acc => (acc ++ rem, !rem.isEmpty)
  | _, [], acc => (acc, false)
  | fuel + 1, rem, acc =>
      let (ready, blocked) := rem.partition (isReady rem)
      if ready.isEmpty then (acc ++ blocked, true) else topoOrderAux isReady fuel blocked (acc ++ ready)

private def isTableReady (rem : List TableSchema) (t : TableSchema) : Bool :=
  (tableExternalDeps (rem.map (·.name.raw)) t).isEmpty

def topoSortTables (tables : List TableSchema) : List TableSchema × Bool :=
  topoOrderAux isTableReady (tables.length + 1) tables []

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
  | alterColumnType    (table col fromType : String) (toType : SqlColType) (rlsDropPols : List String := []) (rlsRestore? : Option TableSchema := none) (forceRls : Bool := true)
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
  | syncRlsFn          (fn : RlsFnSchema)
  | syncRls            (table : TableSchema) (extraDropPolicies : List String := []) (forceRls : Bool := true)
  | dropRlsFn          (sqlName argSig : String)
  | dropRlsView        (viewName : String)
deriving Inhabited

def SchemaOp.hazards : SchemaOp → List HazardKind
  | .createExtension _ | .ensureAuthUsers | .createTable _ _ | .dropColumnNotNull _ _
  | .createIndex _ _ _ | .rebuildInvalidIdx _ _ _ | .replaceIndex _ _ _ | .syncRlsFn _ | .dropRlsFn _ _ | .dropRlsView _ => [.safeOnline]
  | .addColumn _ col def? => if col.nullable || def?.isSome || col.safeDefaultSql.isSome then [.safeOnline] else [.tableLock, .dataValidation, .rollingDeployBreak]
  | .dropTable _ | .dropColumn _ _ => [.destructive, .rollingDeployBreak, .tableLock]
  | .dropIndex _ _ => [.destructive]
  | .renameColumn _ _ _ isEnc => if isEnc then [.tableLock, .rollingDeployBreak, .encryptedAadChange] else [.tableLock, .rollingDeployBreak]
  | .alterColumnType _ _ _ _ _ _ _ | .changePrimaryKey _ _ _ => [.tableLock, .dataValidation, .rollingDeployBreak]
  | .setColumnNotNull _ _ => [.dataValidation, .rollingDeployBreak]
  | .addUnique _ _ _ | .addForeignKey _ _ _ _ _ | .addCheck _ _ _ | .validateConstraint _ _ | .runBackfill _ => [.dataValidation]
  | .dropConstraint _ _ | .syncRls _ _ _ => [.tableLock]

def SchemaOp.isDestructive : SchemaOp → Bool | .dropTable _ | .dropColumn _ _ | .dropIndex _ _ => true | _ => false

def SchemaOp.isBreaking : SchemaOp → Bool
  | .dropTable _ | .dropColumn _ _ | .renameColumn _ _ _ _ | .alterColumnType _ _ _ _ _ _ _
  | .setColumnNotNull _ _ | .changePrimaryKey _ _ _ => true
  | .addColumn _ col def? => !(col.isAdditiveSafe || (def?.isSome && col.nullable == false && !col.isPrimaryKey && !col.isUnique && col.references?.isNone && col.checkSql?.isNone))
  | _ => false

def SchemaOp.phase : SchemaOp → Nat
  | .createExtension _ | .ensureAuthUsers => 0 | .createTable _ _ => 1 | .renameColumn _ _ _ _ => 2
  | .addColumn _ _ _ => 3 | .runBackfill _ => 4 | .dropConstraint _ _ | .dropColumnNotNull _ _ | .dropRlsView _ => 5
  | .alterColumnType _ _ _ _ _ _ _ => 6
  | .setColumnNotNull _ _ | .addUnique _ _ _ | .addForeignKey _ _ _ _ _ | .addCheck _ _ _ | .validateConstraint _ _ | .changePrimaryKey _ _ _ => 7
  | .rebuildInvalidIdx _ _ _ | .replaceIndex _ _ _ | .createIndex _ _ _ | .syncRlsFn _ => 8 | .syncRls _ _ _ => 9
  | .dropIndex _ _ | .dropColumn _ _ | .dropTable _ | .dropRlsFn _ _ => 10

def SchemaOp.summary : SchemaOp → String
  | .createExtension e => s!"CREATE EXTENSION \"{e}\"" | .ensureAuthUsers => "CREATE TABLE \"_qed_auth_users\""
  | .createTable t deferFks => s!"CREATE TABLE \"{t.name.raw}\" ({t.columns.length} columns{if deferFks then ", FKs deferred" else ""})"
  | .dropTable t => s!"DROP TABLE \"{t}\"" | .dropColumn t c => s!"DROP COLUMN \"{t}\".\"{c}\""
  | .renameColumn t o n enc => s!"RENAME COLUMN \"{t}\".\"{o}\" -> \"{n}\"{if enc then " (re-encrypts AEAD)" else ""}"
  | .addColumn t c _ => s!"ADD COLUMN \"{t.raw}\".\"{c.name.raw}\" {c.colType.render}{if c.nullable then "" else " NOT NULL"}"
  | .alterColumnType t c f toT _ _ _ => s!"ALTER COLUMN \"{t}\".\"{c}\" TYPE {f} -> {toT.render}"
  | .setColumnNotNull t c => s!"SET NOT NULL \"{t}\".\"{c}\"" | .dropColumnNotNull t c => s!"DROP NOT NULL \"{t}\".\"{c}\""
  | .changePrimaryKey t oldPk newPk => s!"CHANGE PRIMARY KEY \"{t}\" ({", ".intercalate oldPk}) -> ({", ".intercalate newPk})"
  | .addUnique t c _ => s!"ADD UNIQUE \"{t}\".\"{c}\"" | .addForeignKey t c rt rc _ => s!"ADD FOREIGN KEY \"{t}\".\"{c}\" -> \"{rt}\"(\"{rc}\")"
  | .addCheck t cn _ => s!"ADD CHECK \"{t}\".\"{cn}\" (NOT VALID + VALIDATE)"
  | .dropConstraint t cn => s!"DROP CONSTRAINT \"{t}\".\"{cn}\"" | .validateConstraint t cn => s!"VALIDATE CONSTRAINT \"{t}\".\"{cn}\""
  | .createIndex t n _ => s!"CREATE INDEX \"{n}\" ON \"{t.raw}\"" | .rebuildInvalidIdx t n _ => s!"REBUILD INVALID INDEX \"{n}\" ON \"{t.raw}\""
  | .replaceIndex t n _ => s!"REPLACE INDEX \"{n}\" ON \"{t.raw}\"" | .dropIndex t n => s!"DROP INDEX \"{n}\" (on \"{t}\")"
  | .runBackfill b => s!"BACKFILL \"{b.table}\"" | .syncRlsFn fn => s!"SYNC SECURITY DEFINER FN \"{fn.sqlName}\"({fn.paramSig})"
  | .syncRls t _ force => s!"SYNC RLS & TRIGGERS on \"{t.name.raw}\"{if force then "" else " (two-role)"}"
  | .dropRlsFn n sig => s!"DROP FUNCTION \"public\".\"{n}\"({sig})"
  | .dropRlsView v => s!"DROP VIEW \"public\".\"{v}\""

structure PreFlightCheck where (label table sql : String) (dryRunSql? deferredReason? : Option String := none) deriving Inhabited
structure MigrationPlan where
  (dbName targetHash : String) (ops : List SchemaOp := []) (preFlightChecks : List PreFlightCheck := []) (warnings : List String := [])
  (hasDestructive hasBreaking hasPkRewrite hasEncryptedRename : Bool := false)
deriving Inhabited
def MigrationPlan.isEmpty (p : MigrationPlan) : Bool := p.ops.isEmpty

private def indexDefMatchesMethod (defSql : String) (m : IndexMethod) : Bool :=
  let lo := defSql.toLower
  match m with | .btree => lo.contains "using btree" | .gin | .trgm | .search _ => lo.contains "using gin" | .hnsw _ => lo.contains "using hnsw" | .ivfflat _ => lo.contains "using ivfflat"

private def extraQedPolicies (liveTbl : LiveTable) (target : TableSchema) : List String :=
  let wantPols := target.expectedRlsPolicies
  liveTbl.policyNames.filter fun pn => isQedPolicyName target.name.raw pn && !wantPols.contains pn

def liveNarrowFnMatches (lf : LiveRlsFn) (n : RlsNarrowSchema) : Bool :=
  match n.kind with
  | .colRead (b :: bs) => lf.name == n.sqlName.raw && lf.argTypes? == some ((b :: bs).map Prod.snd)
  | .count => lf.name == n.sqlName.raw && lf.argTypes? == some [.jsonb]
  | _ => false

def liveNarrowFnValid (lf : LiveRlsFn) (n : RlsNarrowSchema) : Bool :=
  liveNarrowFnMatches lf n && lf.isSecDef && lf.searchPathPinned && !lf.publicExecutable && lf.runtimeExecutable && !lf.ownedByRuntime

def liveNarrowViewValid (lv : LiveRlsView) (n : RlsNarrowSchema) : Bool :=
  n.isView && lv.name == n.sqlName.raw && lv.securityBarrier && !lv.publicSelectable && lv.runtimeSelectable && !lv.ownedByRuntime

private def needsRlsSync (liveTbl : LiveTable) (target : TableSchema) (hashChanged : Bool) (forceRls : Bool := true) (narrowStale : Bool := false) : Bool :=
  let extraPols := extraQedPolicies liveTbl target
  if target.hasAnyRls then
    !liveTbl.rlsEnabled || liveTbl.rlsForced != forceRls || target.expectedRlsPolicies.any (!liveTbl.policyNames.contains ·) ||
      !extraPols.isEmpty || liveTbl.hasUpdateTrigger != target.rlsUpdateTrigger?.isSome ||
      (target.rlsUpdateTrigger?.isSome && !liveTbl.updateTriggerPinned) || narrowStale ||
      liveTbl.appliedMeta?.elim hashChanged (·.rlsHash != target.rlsHash)
  else liveTbl.rlsEnabled || liveTbl.rlsForced || liveTbl.hasUpdateTrigger || !extraPols.isEmpty

private def diffCheckConstraint (tbl : TableSchema) (targetCon expr : String) (liveChk? : Option LiveCheck)
    (prevExpr? : Option String) (deferred? : Option String) (lblAdd lblRep lblVal : String) : List SchemaOp × List PreFlightCheck :=
  let mkPre (label : String) : PreFlightCheck := { label, table := tbl.name.raw, sql := s!"SELECT COUNT(*) FROM {tbl.name.quoteIdent} WHERE NOT ({expr})", deferredReason? := deferred? }
  match liveChk? with
  | none => ([.addCheck tbl.name.raw targetCon expr], [mkPre lblAdd])
  | some lc =>
      if prevExpr?.any (· != expr) then ([.dropConstraint tbl.name.raw lc.name, .addCheck tbl.name.raw targetCon expr], [mkPre lblRep])
      else if !lc.validated then ([.validateConstraint tbl.name.raw lc.name], [mkPre lblVal])
      else ([], [])

private def diffOneTable (liveTbl : LiveTable) (target : TableSchema) (renames : List RenameSpec)
    (encCols : List EncColMeta) (hashChanged hasTblBackfill : Bool) (forceRls : Bool := true) (narrowStale : Bool := false) : List SchemaOp × List PreFlightCheck × List String :=
  let tName := target.name.raw
  let renameOps := (renames.filter (·.table == tName)).filterMap fun r =>
    if liveTbl.columns.any (·.name == r.oldCol) && target.columns.any (·.name.raw == r.newCol) && !liveTbl.columns.any (·.name == r.newCol) then
      some (SchemaOp.renameColumn tName r.oldCol r.newCol (encCols.any (·.colName == r.newCol))) else none
  let renamedPairs : List (String × String) := renameOps.filterMap fun | .renameColumn _ o n _ => some (o, n) | _ => none
  let renamedOlds := renamedPairs.map Prod.fst
  let findLiveCol (cn : String) : Option LiveColumn :=
    let key := (renamedPairs.find? (·.2 == cn)).elim cn Prod.fst
    liveTbl.columns.find? (·.name == key)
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
        let tyOps : List SchemaOp := if typeMatched then [] else if !liveTbl.policyNames.isEmpty || !target.rlsNarrows.isEmpty then
          [.alterColumnType tName cn lc.pgType col.colType liveTbl.policyNames (some target) forceRls] else [.alterColumnType tName cn lc.pgType col.colType [] none forceRls]
        let mkColPre (label : String) (mkSql : String → String) : PreFlightCheck :=
          { label, table := tName, sql := mkSql col.name.quoteIdent, dryRunSql? := if isRenamed then some (mkSql (quotePgIdent liveCol)) else none, deferredReason? := bfReason? }
        let (nnOps, nnChks) : List SchemaOp × List PreFlightCheck :=
          if lc.nullable && !col.nullable then ([.setColumnNotNull tName cn], [mkColPre s!"non-null check on {tName}.{cn}" fun q => s!"SELECT COUNT(*) FROM {target.name.quoteIdent} WHERE {q} IS NULL"])
          else if !lc.nullable && col.nullable then ([.dropColumnNotNull tName cn], []) else ([], [])
        let liveColUqs := liveTbl.uniques.filter (·.cols == [liveCol])
        let hasInvalidUq := liveTbl.indexes.any fun li => (li.name == uqConName tName cn || li.name == uqConName tName liveCol) && !li.isValid
        let (uqOps, uqChks) : List SchemaOp × List PreFlightCheck :=
          if col.isUnique && !col.isPrimaryKey then
            if liveColUqs.isEmpty then ([.addUnique tName cn hasInvalidUq], [mkColPre s!"uniqueness check on {tName}.{cn}" fun q =>
              s!"SELECT COUNT(*) FROM (SELECT 1 FROM {target.name.quoteIdent} WHERE {q} IS NOT NULL GROUP BY {q} HAVING COUNT(*) > 1) AS _qed_dup"]) else ([], [])
          else if !col.isUnique && !col.isPrimaryKey then (liveColUqs.map fun u => .dropConstraint tName u.name, []) else ([], [])
        let liveColFks := liveTbl.foreignKeys.filter (·.col == liveCol)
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
              let tCon := colChkConName tName cn; let lbl := s!"column check `{tCon}` on {tName}.{cn}"
              let def? := if !typeMatched || isRenamed || hasTblBackfill then some s!"column `{tName}.{cn}` has pending type/rename/backfill change" else none
              diffCheckConstraint target tCon expr matchColChks.head? prevColChk? def? lbl lbl lbl
        (ops ++ tyOps ++ nnOps ++ uqOps ++ fkOps ++ cChkOps, chks ++ nnChks ++ uqChks ++ fkChks ++ cChkPre, added)
  let dropColOps : List SchemaOp := liveTbl.columns.filterMap fun lc =>
    if renamedOlds.contains lc.name || target.columns.any (·.name.raw == lc.name) then none else some (.dropColumn tName lc.name)
  let effectiveLivePk := liveTbl.primaryKey.map fun c => (renamedPairs.find? (·.1 == c)).elim c Prod.snd
  let pkOps : List SchemaOp := if effectiveLivePk == target.effectivePk then [] else [.changePrimaryKey tName liveTbl.primaryKey target.effectivePk]
  let anyTypeChanged := colOps.any fun | .alterColumnType _ _ _ _ _ _ _ => true | _ => false
  let tblChkDeferred? := if !addedCols.isEmpty || !renameOps.isEmpty || hasTblBackfill || anyTypeChanged then some s!"table `{tName}` has pending column/type/backfill changes in this migration" else none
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
  let rlsAlreadySynced := colOps.any fun | .alterColumnType _ _ _ _ _ (some _) _ => true | _ => false
  let rlsOps : List SchemaOp := if !rlsAlreadySynced && needsRlsSync liveTbl target hashChanged forceRls narrowStale then [.syncRls target (extraQedPolicies liveTbl target) forceRls] else []
  let warns := if !dropColOps.isEmpty && renameOps.isEmpty && !addedCols.isEmpty then
    [s!"table `{tName}` drops ({", ".intercalate (dropColOps.filterMap fun | .dropColumn _ c => some c | _ => none)}) and adds ({", ".intercalate addedCols}); if this is a rename, pass `--rename {tName}.<old>=<new>`"] else []
  (renameOps ++ colOps ++ pkOps ++ chkOps ++ dropChkOps ++ idxOps ++ dropIdxOps ++ dropColOps ++ rlsOps, colChecks ++ chkPre, warns)

private def sortOpsByPhase (ops : List SchemaOp) : List SchemaOp := (List.range 11).flatMap fun ph => ops.filter (·.phase == ph)

def liveRlsFnMatches (lf : LiveRlsFn) (fn : RlsFnSchema) : Bool :=
  lf.name == fn.sqlName && lf.argTypes? == some fn.paramTypes

def liveRlsFnValidForRuntime (lf : LiveRlsFn) (fn : RlsFnSchema) : Bool :=
  liveRlsFnMatches lf fn && lf.isSecDef && lf.searchPathPinned && !lf.publicExecutable && lf.runtimeExecutable && !lf.ownedByRuntime

def planMigration (live : LiveDbCatalog) (target : DbSchemaSnap) (renames : List RenameSpec := []) : MigrationPlan :=
  let targetHash := target.schemaHash; let hashChanged := live.appliedHash? != some targetHash
  let forceRls := !target.usesTwoRoleRls
  let extOps : List SchemaOp := target.extensions.filterMap fun e => if isSafeExtName e && !live.extensions.contains e then some (.createExtension e) else none
  let authOps : List SchemaOp := if target.hasAuthUsers && !live.hasAuthUsers then [.ensureAuthUsers] else []
  let syncFnOps : List SchemaOp := target.rlsFns.filterMap fun fn =>
    let hasValid := live.rlsFns.any fun lf => liveRlsFnMatches lf fn && lf.isSecDef && lf.searchPathPinned && !lf.publicExecutable
    let hashOk := live.appliedRlsFns.any (· == (fn.sqlName, fn.specHash)) || (live.appliedRlsFns.isEmpty && !hashChanged)
    if hasValid && hashOk then none else some (.syncRlsFn fn)
  let dropFnOps : List SchemaOp := live.rlsFns.filterMap fun lf =>
    if target.rlsFns.any (liveRlsFnMatches lf ·) || target.tables.any fun t => t.rlsNarrows.any (liveNarrowFnMatches lf ·) then none
    else some (.dropRlsFn lf.name lf.argSig)
  let dropViewOps : List SchemaOp := live.rlsViews.filterMap fun lv =>
    if target.tables.any fun t => t.rlsNarrows.any fun n => n.isView && n.sqlName.raw == lv.name then none
    else some (.dropRlsView lv.name)
  let pendingBackfills := target.backfills.filter fun bf => !live.appliedBackfills.contains bf.hash
  let (orderedTables, hasCycle) := topoSortTables target.tables
  let (tblOps, preChecks, tblWarns) := orderedTables.foldl (init := (([] : List SchemaOp), ([] : List PreFlightCheck), ([] : List String))) fun (ops, pre, ws) t =>
    match live.tables.find? (·.name == t.name.raw) with
    | none =>
        let deferredFkOps : List SchemaOp := if !hasCycle then [] else t.columns.filterMap fun c => c.references?.map fun (rt, rc) => .addForeignKey t.name.raw c.name.raw rt.raw rc.raw c.onDelete
        let idxs : List SchemaOp := t.indexes.zipIdx.map fun (idx, i) => .createIndex t.name (t.idxName i) idx
        let rls : List SchemaOp := if t.hasAnyRls then [.syncRls t [] forceRls] else []
        (ops ++ [.createTable t hasCycle] ++ deferredFkOps ++ idxs ++ rls, pre, ws)
    | some lt =>
        let narrowStale := t.rlsNarrows.any fun n => if n.isView then !live.rlsViews.any fun lv => lv.name == n.sqlName.raw && lv.securityBarrier && !lv.publicSelectable else !live.rlsFns.any fun lf => liveNarrowFnMatches lf n && lf.isSecDef && lf.searchPathPinned && !lf.publicExecutable
        let (o, p, w) := diffOneTable lt t renames ((target.encCols.lookup t.name.raw).getD []) hashChanged (pendingBackfills.any (·.table == t.name.raw)) forceRls narrowStale
        (ops ++ o, pre ++ p, ws ++ w)
  let dropCandidates := live.tables.filter fun lt => !(internalTableNames.contains lt.name || target.tables.any (·.name.raw == lt.name))
  let orderedDrops := (topoOrderAux (fun rem t => !rem.any fun o => o.name != t.name && o.foreignKeys.any (·.refTable == t.name)) (dropCandidates.length + 1) dropCandidates []).1
  let allOps := sortOpsByPhase (extOps ++ authOps ++ syncFnOps ++ tblOps ++ (pendingBackfills.map .runBackfill) ++ (orderedDrops.map fun lt => .dropTable lt.name) ++ dropViewOps ++ dropFnOps)
  { dbName := target.name, targetHash, ops := allOps, preFlightChecks := preChecks,
    warnings := (if hasCycle then ["foreign key cycle detected among tables; circular FKs are deferred after table creation"] else []) ++ tblWarns,
    hasDestructive := allOps.any SchemaOp.isDestructive, hasBreaking := allOps.any SchemaOp.isBreaking,
    hasPkRewrite := allOps.any fun | .changePrimaryKey _ _ _ => true | _ => false,
    hasEncryptedRename := allOps.any fun | .renameColumn _ _ _ true => true | _ => false }

def planMigrationChecked (live : LiveDbCatalog) (target : DbSchemaSnap) (renames : List RenameSpec := []) : Except String MigrationPlan := do
  validateRenames live target renames; return planMigration live target renames

private def verifyLiveRlsFnFlags (label name : String) (lf : LiveRlsFn) : List String :=
  (if !lf.isSecDef then [s!"{label} `{name}` is not SECURITY DEFINER"] else []) ++
  (if !lf.searchPathPinned then [s!"{label} `{name}` does not pin `search_path = pg_catalog, public, pg_temp`"] else []) ++
  (if lf.publicExecutable then [s!"security violation: {label} `{name}` is executable by PUBLIC"] else []) ++
  (if !lf.runtimeExecutable then [s!"runtime role lacks EXECUTE privilege on {label} `{name}`"] else []) ++
  (if lf.ownedByRuntime then [s!"security violation: {label} `{name}` is owned by the runtime role"] else [])

private def verifyRlsFnOne (live : LiveDbCatalog) (fn : RlsFnSchema) : List String :=
  if live.rlsFns.any (liveRlsFnValidForRuntime · fn) then []
  else match live.rlsFns.find? (liveRlsFnMatches · fn) with
    | none => [s!"missing required SECURITY DEFINER RLS helper `{fn.sqlName}({fn.paramSig})`"]
    | some lf => verifyLiveRlsFnFlags "RLS helper" fn.sqlName lf

private def verifyNarrowOne (live : LiveDbCatalog) (n : RlsNarrowSchema) : List String :=
  if n.isView then
    if live.rlsViews.any (liveNarrowViewValid · n) then []
    else match live.rlsViews.find? (·.name == n.sqlName.raw) with
      | none => [s!"missing required security_barrier RLS view `{n.sqlName.raw}`"]
      | some lv => (if !lv.securityBarrier then [s!"RLS view `{n.sqlName.raw}` lacks `security_barrier = true`"] else []) ++ (if lv.publicSelectable then [s!"security violation: RLS view `{n.sqlName.raw}` is selectable by PUBLIC"] else []) ++ (if !lv.runtimeSelectable then [s!"runtime role lacks SELECT privilege on RLS view `{n.sqlName.raw}`"] else []) ++ (if lv.ownedByRuntime then [s!"security violation: RLS view `{n.sqlName.raw}` is owned by the runtime role"] else [])
  else
    if live.rlsFns.any (liveNarrowFnValid · n) then []
    else match live.rlsFns.find? (liveNarrowFnMatches · n) with
      | none => [s!"missing required SECURITY DEFINER narrow RLS helper `{n.sqlName.raw}({n.paramSig})`"]
      | some lf => verifyLiveRlsFnFlags "narrow RLS helper" n.sqlName.raw lf

def verifyRuntimeCompat (live : LiveDbCatalog) (cfg : DbConfig) (requireAuthUsers : Bool := false) : List String :=
  let twoRole := cfg.usesTwoRoleRls
  let extErrs := cfg.extensions.filterMap fun e => if !live.extensions.contains e then some s!"missing required extension `{e}`" else none
  let authErrs := if requireAuthUsers && !live.hasAuthUsers then ["missing required table `_qed_auth_users`"] else []
  let roleErrs := if twoRole && live.runtimeRoleBypass then
    ["security violation: runtime database role has SUPERUSER or BYPASSRLS, which would bypass two-role RLS"] else []
  let fnErrs := if !twoRole then [] else cfg.rlsFns.flatMap (verifyRlsFnOne live)
  let tblErrs := cfg.tables.flatMap fun t => match live.tables.find? (·.name == t.name.raw) with
    | none => [s!"missing required table `{t.name.raw}`"]
    | some lt =>
        let colErrs := t.columns.flatMap fun c => match lt.columns.find? (·.name == c.name.raw) with
          | none => [s!"missing required column `{t.name.raw}.{c.name.raw}`"]
          | some lc =>
              (if lc.colType?.elim (c.colType.isSameAsPg lc.pgType) (· == c.colType) then []
               else [s!"column `{t.name.raw}.{c.name.raw}` has type `{lc.pgType}`, expected `{c.colType.render}`"]) ++
              (if !c.nullable && lc.nullable then [s!"column `{t.name.raw}.{c.name.raw}` is nullable in DB, expected NOT NULL"]
               else if c.nullable && !lc.nullable then [s!"column `{t.name.raw}.{c.name.raw}` is NOT NULL in DB, expected nullable"] else [])
        let extraNotNullErrs := lt.columns.filterMap fun lc =>
          if !t.columns.any (·.name.raw == lc.name) && !lc.nullable && !lc.hasDefault then
            some s!"extra column `{t.name.raw}.{lc.name}` is NOT NULL without DEFAULT (inserts from this binary will fail)" else none
        let extraPols := extraQedPolicies lt t
        let narrowErrs := if !twoRole then [] else t.rlsNarrows.flatMap (verifyNarrowOne live)
        let rlsErrs := if t.hasAnyRls then
            (if twoRole then
              (if !lt.rlsEnabled then [s!"table `{t.name.raw}` does not have ROW LEVEL SECURITY enabled"] else []) ++
              (if !lt.rlsForced && lt.runtimeIsOwner then [s!"security violation: runtime role is owner/member of table `{t.name.raw}` without FORCE ROW LEVEL SECURITY"] else [])
             else if !lt.rlsEnabled || !lt.rlsForced then [s!"table `{t.name.raw}` does not have FORCE ROW LEVEL SECURITY enabled"] else []) ++
            (if t.expectedRlsPolicies.any (!lt.policyNames.contains ·) then [s!"table `{t.name.raw}` is missing required RLS policies"] else []) ++
            (if !extraPols.isEmpty then [s!"table `{t.name.raw}` has stale Qed RLS policies ({", ".intercalate extraPols})"] else []) ++
            (if t.rlsUpdateTrigger?.isSome && !lt.hasUpdateTrigger then [s!"table `{t.name.raw}` is missing required RLS update trigger"]
             else if t.rlsUpdateTrigger?.isSome && !lt.updateTriggerPinned then [s!"table `{t.name.raw}` RLS update trigger does not pin `search_path = pg_catalog, public, pg_temp`"] else [])
          else if lt.rlsEnabled || lt.rlsForced then [s!"table `{t.name.raw}` has ROW LEVEL SECURITY enabled in DB, but schema declares no RLS policies"] else []
        colErrs ++ extraNotNullErrs ++ narrowErrs ++ rlsErrs
  extErrs ++ authErrs ++ roleErrs ++ fnErrs ++ tblErrs

/-! ### 6. PostgreSQL DDL / SQL Plan Rendering (`online` vs `atomic`) & SQL Splitter -/

private def renderAddColSql (tbl : SqlIdent) (col : ColumnSchema) (def? : Option String) : String :=
  "ALTER TABLE " ++ tbl.quoteIdent ++ " ADD COLUMN IF NOT EXISTS " ++ col.name.quoteIdent ++ " " ++
    col.colType.render ++ (if col.nullable then "" else " NOT NULL") ++
    (def?.orElse fun _ => col.safeDefaultSql).elim "" (" DEFAULT " ++ ·) ++ col.checkSql?.elim "" (" CHECK (" ++ · ++ ")")

private def wrapDoIfNoConstraint (pfx tbl conName stmt : String) : String :=
  let body := s!"BEGIN IF NOT EXISTS (SELECT 1 FROM pg_catalog.pg_constraint WHERE conname = '{escapeSqlLit conName}' AND conrelid = '{escapeSqlLit (quotePgIdent tbl)}'::regclass) THEN {stmt}; END IF; END"
  let tag := mkDollarTag pfx body; s!"DO {tag} {body} {tag}"

structure SqlExecStep where (label sql : String) (outsideTx : Bool := false) (useLockTo : Bool := true) deriving Inhabited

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
  | .alterColumnType t c _ toT rlsDropPols rlsRestore? forceRls =>
      let stmts := (rlsDropPols.map fun pn => s!"DROP POLICY IF EXISTS {q pn} ON {q t}") ++
        (rlsRestore?.elim [] fun tgt => tgt.rlsNarrows.map (·.renderDropSql)) ++
        [s!"ALTER TABLE {q t} ALTER COLUMN {q c} TYPE {toT.render} USING ({q c}::{toT.render})"] ++
        (rlsRestore?.elim [] fun tgt => tgt.renderPostgresRlsSync [] forceRls)
      [st s!"alter type {t}.{c}" (";\n".intercalate stmts)]
  | .setColumnNotNull t c =>
      let setNn := st s!"set not null {t}.{c}" s!"ALTER TABLE {q t} ALTER COLUMN {q c} SET NOT NULL"
      if !online then [setNn]
      else let cn := nnConName t c
        [st s!"add not-null check {t}.{c} (NOT VALID)" (wrapDoIfNoConstraint "qed_nn" t cn s!"ALTER TABLE {q t} ADD CONSTRAINT {q cn} CHECK ({q c} IS NOT NULL) NOT VALID"),
         st s!"validate not-null check {t}.{c}" s!"ALTER TABLE {q t} VALIDATE CONSTRAINT {q cn}" true false,
         setNn, st s!"drop helper check {cn}" s!"ALTER TABLE {q t} DROP CONSTRAINT IF EXISTS {q cn}"]
  | .dropColumnNotNull t c => [st s!"drop not null {t}.{c}" s!"ALTER TABLE {q t} ALTER COLUMN {q c} DROP NOT NULL"]
  | .changePrimaryKey t oldPk newPk =>
      [st s!"change primary key on {t}" s!"-- Primary key change on {q t} ({", ".intercalate oldPk} -> {", ".intercalate newPk}); review before applying:\nALTER TABLE {q t} DROP CONSTRAINT IF EXISTS {q (fitPgIdent (t ++ "_pkey"))}, ADD PRIMARY KEY ({", ".intercalate (newPk.map q)})"]
  | .addUnique t c dropInvalidFirst =>
      let cn := uqConName t c; let dropInv := if dropInvalidFirst then [dropIdx s!"drop invalid unique index {cn}" cn] else []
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
      else let tmp := fitPgIdent (n ++ "_qed_new")
        [dropIdx s!"clean temp index {tmp}" tmp, st s!"build replacement index {tmp} CONCURRENTLY" (renderCreateIndex t tmp idx true) true false,
         dropIdx s!"drop old index {n} CONCURRENTLY" n, st s!"rename index {tmp} -> {n}" s!"ALTER INDEX {q tmp} RENAME TO {q n}"]
  | .dropIndex _ n => [dropIdx s!"drop index {n}" n]
  | .runBackfill b => [st s!"backfill {b.table}" s!"-- WARNING: parameterized backfill on {q b.table} cannot execute as static SQL; run `qed migrate` to execute:\n-- {b.sql}" false false]
  | .syncRlsFn fn => [st s!"sync SECURITY DEFINER fn {fn.sqlName}" (";\n".intercalate (fn.renderCreateSql none))]
  | .syncRls t extraDrops forceRls => let stmts := t.renderPostgresRlsSync extraDrops forceRls; if stmts.isEmpty then [] else [st s!"sync RLS {t.name.raw}" (";\n".intercalate stmts)]
  | .dropRlsFn n sig => [st s!"drop RLS fn {n}" s!"DROP FUNCTION IF EXISTS \"public\".{q n}({sig})"]
  | .dropRlsView v => [st s!"drop RLS view {v}" s!"DROP VIEW IF EXISTS \"public\".{q v}"]

def MigrationPlan.renderSql (plan : MigrationPlan) (mode : MigrationMode) (lockTimeoutMs : Nat := 5000) (stmtTimeoutMs : Nat := 0) : String :=
  if plan.ops.isEmpty then s!"-- Database `{plan.dbName}` is up to date (hash {plan.targetHash}). No SQL to execute.\n"
  else
    let hdr := [s!"-- Qed Migration Plan for `{plan.dbName}` (mode: {mode.toString}, target hash: {plan.targetHash})",
      s!"-- Operations: {plan.ops.length}, destructive: {plan.hasDestructive}, breaking: {plan.hasBreaking}"] ++
      (if plan.hasEncryptedRename then ["-- WARNING: This plan includes encrypted column rename(s) requiring AEAD re-encryption; run `qed migrate` instead of raw SQL."] else [])
    let steps := plan.ops.flatMap (·.toSqlSteps mode)
    let fmtStep (online : Bool) (st : SqlExecStep) : String :=
      if st.sql.startsWith "-- WARNING:" then s!"-- {st.label}\n{st.sql}"
      else if online && st.outsideTx then s!"-- {st.label} [outside tx]\n{st.sql};"
      else if online && st.useLockTo && lockTimeoutMs > 0 then s!"-- {st.label}\nBEGIN;\nSET LOCAL lock_timeout = '{lockTimeoutMs}ms';\n{st.sql};\nCOMMIT;"
      else s!"-- {st.label}\n{st.sql};"
    let body := match mode with
      | .atomic => ["BEGIN;"] ++ (if lockTimeoutMs > 0 then [s!"SET LOCAL lock_timeout = '{lockTimeoutMs}ms';"] else []) ++
          (if stmtTimeoutMs > 0 then [s!"SET LOCAL statement_timeout = '{stmtTimeoutMs}ms';"] else []) ++ steps.map (fmtStep false) ++ ["COMMIT;"]
      | .online => (if stmtTimeoutMs > 0 then [s!"SET statement_timeout = '{stmtTimeoutMs}ms';"] else []) ++
          steps.map (fmtStep true) ++ (if stmtTimeoutMs > 0 then ["RESET statement_timeout;"] else [])
    "\n".intercalate (hdr ++ [""] ++ body) ++ "\n"

def MigrationPlan.formatReport (plan : MigrationPlan) (mode : MigrationMode) : String :=
  if plan.ops.isEmpty then s!"Database `{plan.dbName}`: up to date (hash {plan.targetHash}, 0 steps)"
  else "\n".intercalate ([s!"Database `{plan.dbName}` ({mode.toString} mode, {plan.ops.length} step(s), hash {plan.targetHash}):"] ++
    (plan.ops.map fun op => s!"  - {op.summary}  [{", ".intercalate (op.hazards.map HazardKind.label)}]") ++
    (if plan.preFlightChecks.isEmpty then [] else [s!"  Pre-flight data checks: {plan.preFlightChecks.length}"]) ++
    (plan.warnings.map fun w => s!"  ! warning: {w}"))

/-! ### 7. Pure PostgreSQL SQL Script Statement Splitter -/

private def scanDollarTag : List Char → List Char → Option (List Char × List Char)
  | '$' :: rest, acc => some (('$' :: acc).reverse.cons '$', rest)
  | c :: rest, acc => if isSqlIdentBodyChar c then scanDollarTag rest (c :: acc) else none
  | [], _ => none

private inductive SqlLexMode where | normal | quote (q : Char) | lineComment | blockComment (depth : Nat) | dollar (tag : List Char)

private def pushStmtIfNonEmpty (hasCode : Bool) (curRev : List Char) (acc : List String) : List String :=
  if !hasCode then acc else let s := (String.ofList curRev.reverse).trimAscii.toString; if s.isEmpty then acc else s :: acc

private def splitSqlLoop : SqlLexMode → Bool → List Char → List String → List Char → Nat → List String
  | _, hasCode, curRev, acc, [], _ | _, hasCode, curRev, acc, _, 0 => (pushStmtIfNonEmpty hasCode curRev acc).reverse
  | .normal, hasCode, curRev, acc, c :: rest, fuel + 1 =>
      let keep (xs : List Char) := if hasCode then xs ++ curRev else curRev
      if c == ';' then splitSqlLoop .normal false [] (pushStmtIfNonEmpty hasCode curRev acc) rest fuel
      else if c == '\'' || c == '"' then splitSqlLoop (.quote c) true (c :: curRev) acc rest fuel
      else if c == '-' then match rest with
        | '-' :: r2 => splitSqlLoop .lineComment hasCode (keep ['-', '-']) acc r2 fuel
        | _ => splitSqlLoop .normal true (c :: curRev) acc rest fuel
      else if c == '/' then match rest with
        | '*' :: r2 => splitSqlLoop (.blockComment 1) hasCode (keep ['*', '/']) acc r2 fuel
        | _ => splitSqlLoop .normal true (c :: curRev) acc rest fuel
      else if c == '$' then match scanDollarTag rest [] with
        | some (tag, afterTag) => splitSqlLoop (.dollar tag) true (tag.reverse ++ curRev) acc afterTag fuel
        | none => splitSqlLoop .normal true (c :: curRev) acc rest fuel
      else let hc := hasCode || !c.isWhitespace; splitSqlLoop .normal hc (if hc then c :: curRev else curRev) acc rest fuel
  | .quote q, _, curRev, acc, c :: rest, fuel + 1 =>
      if c == q then match rest with
        | c2 :: r2 => if c2 == q then splitSqlLoop (.quote q) true (q :: q :: curRev) acc r2 fuel else splitSqlLoop .normal true (c :: curRev) acc rest fuel
        | [] => splitSqlLoop .normal true (c :: curRev) acc rest fuel
      else splitSqlLoop (.quote q) true (c :: curRev) acc rest fuel
  | .lineComment, hasCode, curRev, acc, c :: rest, fuel + 1 =>
      splitSqlLoop (if c == '\n' then .normal else .lineComment) hasCode (if hasCode then c :: curRev else curRev) acc rest fuel
  | .blockComment depth, hasCode, curRev, acc, c :: rest, fuel + 1 =>
      let keep (xs : List Char) := if hasCode then xs ++ curRev else curRev
      if c == '/' then match rest with | '*' :: r2 => splitSqlLoop (.blockComment (depth + 1)) hasCode (keep ['*', '/']) acc r2 fuel | _ => splitSqlLoop (.blockComment depth) hasCode (keep [c]) acc rest fuel
      else if c == '*' then match rest with | '/' :: r2 => splitSqlLoop (if depth ≤ 1 then .normal else .blockComment (depth - 1)) hasCode (keep ['/', '*']) acc r2 fuel | _ => splitSqlLoop (.blockComment depth) hasCode (keep [c]) acc rest fuel
      else splitSqlLoop (.blockComment depth) hasCode (keep [c]) acc rest fuel
  | .dollar tag, _, curRev, acc, cs@(c :: rest), fuel + 1 =>
      if c == '$' then match matchPrefixChars tag cs with
        | some afterTag => splitSqlLoop .normal true (tag.reverse ++ curRev) acc afterTag fuel
        | none => splitSqlLoop (.dollar tag) true (c :: curRev) acc rest fuel
      else splitSqlLoop (.dollar tag) true (c :: curRev) acc rest fuel

def splitSqlStatements (sql : String) : List String := let cs := Qed.Str.toChars sql; splitSqlLoop .normal false [] [] cs (cs.length + 1)

/-! ### 8. Pure Verified Proofs -/

private theorem stripArraySuffixRev_append_brackets (cs : List Char) :
    stripArraySuffixRev ((cs ++ ['[', ']']).reverse) = let (d, r) := stripArraySuffixRev cs.reverse; (d + 1, r) := by
  simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append, stripArraySuffixRev]

private theorem parseVectorDim_render (n : Nat) : parseVectorDim? ("VECTOR(" ++ toString n ++ ")") = some n := by
  have hrep : toString n = Nat.repr n := rfl
  unfold parseVectorDim? parseVectorDimChars; rw [Qed.Str.toChars_eq_toList, hrep]
  simp only [String.toList_append, List.cons_append, List.nil_append,
    show "VECTOR(".toList = ['V', 'E', 'C', 'T', 'O', 'R', '('] from rfl, show ")".toList = [')'] from rfl,
    matchPrefixChars, beq_self_eq_true, ↓reduceIte, Option.orElse_some,
    List.reverse_append, List.reverse_cons, List.reverse_nil, List.reverse_reverse, String.ofList_toList]
  exact Qed.Str.parseNat?_repr n

theorem parsePgType_render : ∀ t : SqlColType, parsePgType t.render = some t
  | .text | .int | .bool | .bytes | .float | .timestamptz | .uuid | .jsonb => rfl
  | .vector n => by
      unfold parsePgType SqlColType.render; rw [Qed.Str.toChars_eq_toList]
      have hrev : ("VECTOR(" ++ toString n ++ ")").toList.reverse = ')' :: ("VECTOR(" ++ toString n).toList.reverse := by
        simp only [String.toList_append, show ")".toList = [')'] from rfl, List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append, List.singleton_append]
      have hstrip : stripArraySuffixRev ("VECTOR(" ++ toString n ++ ")").toList.reverse = (0, ("VECTOR(" ++ toString n ++ ")").toList.reverse) := by rw [hrev]; rfl
      rw [hstrip]; simp only [List.reverse_reverse, String.ofList_toList, parsePgScalar?, parseVectorDim_render, Option.map_some, wrapArrayDepth]
  | .array e => by
      have ih := parsePgType_render e; unfold parsePgType at ih ⊢; unfold SqlColType.render; rw [Qed.Str.toChars_eq_toList] at ih ⊢
      rw [String.toList_append, show "[]".toList = ['[', ']'] from rfl, stripArraySuffixRev_append_brackets]; dsimp only at ih ⊢
      cases hs : stripArraySuffixRev e.render.toList.reverse with | mk d r =>
        rw [hs] at ih; dsimp only at ih ⊢
        cases hp : parsePgScalar? (String.ofList r.reverse) with
        | none => rw [hp] at ih; cases ih
        | some base => rw [hp] at ih; simp only [Option.map_some, Option.some.injEq] at ih ⊢; simp only [wrapArrayDepth, ih]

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
  refine ⟨by cases h' : isSafeSqlIdent (Str.trim tbl) with | true => rfl | false => exact absurd (by rw [h']; rfl) ht,
          by cases h' : isSafeSqlIdent (Str.trim oldCol) with | true => rfl | false => exact absurd (by rw [h']; rfl) ho,
          by cases h' : isSafeSqlIdent (Str.trim rhs) with | true => rfl | false => exact absurd (by rw [h']; rfl) hn,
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
  · rename_i h; rw [← Qed.Str.charLen_eq_length]; exact decide_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1
  · have h8 : (fnv1aHex8 s.toUTF8).length = 8 := by unfold fnv1aHex8 fnv1aHexN; simp only [String.length_ofList, List.length_map, List.length_range]
    have h1 := takeUtf8Bytes_length_le (Qed.Str.toChars s) 54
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
        | exact splitSqlLoop_all_nonempty fuel _ _ _ _ _ hacc | split | dsimp only))

theorem splitSqlStatements_all_nonempty (sql : String) : ∀ s ∈ splitSqlStatements sql, s.isEmpty = false :=
  splitSqlLoop_all_nonempty ((Qed.Str.toChars sql).length + 1) .normal false [] [] (Qed.Str.toChars sql) (fun _ h => nomatch h)

private theorem topoOrderAux_cons {α : Type} (isReady : List α → α → Bool) (fuel : Nat) (r : α) (rs acc : List α) :
    let p := isReady (r :: rs)
    topoOrderAux isReady (fuel + 1) (r :: rs) acc =
      if ((r :: rs).filter p).isEmpty then (acc ++ (r :: rs).filter (not ∘ p), true)
      else topoOrderAux isReady fuel ((r :: rs).filter (not ∘ p)) (acc ++ (r :: rs).filter p) := by
  simp only [topoOrderAux, List.partition_eq_filter_filter]

private theorem topoOrderAux_mem_iff {α : Type} (isReady : List α → α → Bool) : ∀ (fuel : Nat) (rem acc : List α) (t : α),
    t ∈ (topoOrderAux isReady fuel rem acc).1 ↔ t ∈ acc ∨ t ∈ rem
  | 0, _, _, _ => by simp only [topoOrderAux, List.mem_append]
  | _ + 1, [], _, _ => by simp only [topoOrderAux, List.not_mem_nil, or_false]
  | fuel + 1, r :: rs, acc, t => by
      rw [topoOrderAux_cons]; split
      · rename_i hempty; have hnil := List.isEmpty_iff.mp hempty
        have hfilt : (r :: rs).filter (not ∘ isReady (r :: rs)) = r :: rs :=
          List.filter_eq_self.2 fun x hx => by
            cases hpx : isReady (r :: rs) x
            · simp only [Function.comp, hpx, Bool.not_false]
            · have hm : x ∈ (r :: rs).filter (isReady (r :: rs)) := List.mem_filter.2 ⟨hx, hpx⟩; rw [hnil] at hm; cases hm
        rw [hfilt]; simp only [List.mem_append]
      · rw [topoOrderAux_mem_iff isReady fuel]
        simp only [List.mem_append, List.mem_filter, Function.comp, Bool.not_eq_true']
        refine ⟨fun | .inl (.inl ha) => .inl ha | .inl (.inr ⟨hm, _⟩) | .inr ⟨hm, _⟩ => .inr hm, fun
          | .inl ha => .inl (.inl ha)
          | .inr hm => by cases hpx : isReady (r :: rs) t
                          · exact .inr ⟨hm, rfl⟩
                          · exact .inl (.inr ⟨hm, rfl⟩)⟩

theorem topoSortTables_mem_iff (tables : List TableSchema) (t : TableSchema) : t ∈ (topoSortTables tables).1 ↔ t ∈ tables := by
  simpa only [topoSortTables, List.not_mem_nil, false_or] using topoOrderAux_mem_iff isTableReady (tables.length + 1) tables [] t

private theorem length_filter_add_not {α : Type} (p : α → Bool) : ∀ xs : List α, (xs.filter p).length + (xs.filter (not ∘ p)).length = xs.length
  | [] => rfl | x :: xs => by have ih := length_filter_add_not p xs; cases h : p x <;> simp [Function.comp, h] <;> omega

private theorem topoOrderAux_length {α : Type} (isReady : List α → α → Bool) : ∀ (fuel : Nat) (rem acc : List α),
    (topoOrderAux isReady fuel rem acc).1.length = acc.length + rem.length
  | 0, _, _ => by simp only [topoOrderAux, List.length_append]
  | _ + 1, [], _ => by simp only [topoOrderAux, List.length_nil, Nat.add_zero]
  | fuel + 1, r :: rs, acc => by
      rw [topoOrderAux_cons]; have hsum := length_filter_add_not (isReady (r :: rs)) (r :: rs); split
      · rename_i hempty; rw [List.isEmpty_iff.mp hempty] at hsum; simp only [List.length_nil, Nat.zero_add] at hsum; rw [List.length_append, hsum]
      · rw [topoOrderAux_length isReady fuel, List.length_append, Nat.add_assoc, hsum]

theorem topoSortTables_length (tables : List TableSchema) : (topoSortTables tables).1.length = tables.length := by
  simpa only [topoSortTables, List.length_nil, Nat.zero_add] using topoOrderAux_length isTableReady (tables.length + 1) tables []

def NoForwardFkDeps (xs : List TableSchema) : Prop :=
  ∀ (i j : Nat) (hi : i < xs.length) (hj : j < xs.length), i < j → tableRefsTable (xs[i]'hi) (xs[j]'hj).name.raw = false

private theorem tableExternalDeps_empty_implies_no_ref {rem : List TableSchema} {t u : TableSchema}
    (hEmpty : isTableReady rem t = true) (hu : u ∈ rem) : tableRefsTable t u.name.raw = false := by
  have hnil := List.isEmpty_iff.mp hEmpty
  cases h : tableRefsTable t u.name.raw
  · rfl
  · exfalso; unfold tableRefsTable at h
    rcases Bool.and_eq_true_iff.mp h with ⟨hne, hany⟩; rcases List.any_eq_true.mp hany with ⟨c, hcm, href⟩
    cases hrc : c.references? with
    | none => rw [hrc] at href; cases href
    | some p =>
        rcases p with ⟨rt, rc⟩; rw [hrc] at href; have hrtEq : rt.raw = u.name.raw := beq_iff_eq.mp href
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
    · simpa only [List.getElem_append_left hi1, List.getElem_append_left hj1] using hxs i j hi1 hj1 hij
    · have hj2 : j - xs.length < ys.length := by simp only [List.length_append] at hj; omega
      simp only [List.getElem_append_left hi1, List.getElem_append_right (Nat.not_lt.mp hj1)]
      exact hcross _ (List.getElem_mem hi1) _ (List.getElem_mem hj2)
  · have hj1 : ¬ j < xs.length := by omega
    have hi2 : i - xs.length < ys.length := by simp only [List.length_append] at hi; omega
    have hj2 : j - xs.length < ys.length := by simp only [List.length_append] at hj; omega
    simp only [List.getElem_append_right (Nat.not_lt.mp hi1), List.getElem_append_right (Nat.not_lt.mp hj1)]
    exact hys (i - xs.length) (j - xs.length) hi2 hj2 (by omega)

private theorem topoSortAux_acyclic_order : ∀ (fuel : Nat) (rem acc : List TableSchema),
    NoForwardFkDeps acc → (∀ a ∈ acc, ∀ r ∈ rem, tableRefsTable a r.name.raw = false) →
    (topoOrderAux isTableReady fuel rem acc).2 = false → NoForwardFkDeps (topoOrderAux isTableReady fuel rem acc).1
  | 0, rem, acc, hacc, _, hcyc => by unfold topoOrderAux at hcyc ⊢; cases rem with | nil => simpa only [List.append_nil] using hacc | cons _ _ => cases hcyc
  | _ + 1, [], acc, hacc, _, _ => hacc
  | fuel + 1, r :: rs, acc, hacc, hcross, hcyc => by
      rw [topoOrderAux_cons] at hcyc ⊢; split at hcyc
      · cases hcyc
      · rename_i hne; simp only [hne]
        refine topoSortAux_acyclic_order fuel _ _
          (noForwardFkDeps_append hacc (fun i j hi hj _ => tableExternalDeps_empty_implies_no_ref (List.mem_filter.1 (List.getElem_mem hi)).2 (List.mem_filter.1 (List.getElem_mem hj)).1)
            fun a ha y hy => hcross a ha y (List.mem_filter.1 hy).1)
          (fun a ha b hb => (List.mem_append.1 ha).elim (fun h1 => hcross a h1 b (List.mem_filter.1 hb).1)
            (fun h2 => tableExternalDeps_empty_implies_no_ref (List.mem_filter.1 h2).2 (List.mem_filter.1 hb).1)) hcyc

theorem topoSortTables_acyclic_order (tables : List TableSchema) (h : (topoSortTables tables).2 = false) :
    NoForwardFkDeps (topoSortTables tables).1 :=
  topoSortAux_acyclic_order (tables.length + 1) tables [] (fun _ _ hi => nomatch hi) (fun _ ha => nomatch ha) h

private theorem find?_map_nodup_key {α β γ : Type} [DecidableEq β] (f : α → β) (g : α → γ) (k : γ → β) (hk : ∀ x, k (g x) = f x) :
    ∀ {xs : List α}, (xs.map f).Nodup → ∀ {x : α}, x ∈ xs → (xs.map g).find? (fun y => k y == f x) = some (g x)
  | [], _, _, hx => nomatch hx
  | a :: _, hnd, x, hx => by
      simp only [List.map_cons, List.nodup_cons] at hnd
      rcases List.mem_cons.1 hx with rfl | hmem
      · simp only [List.map_cons, List.find?_cons, hk, beq_self_eq_true]
      · have hbeq : (k (g a) == f x) = false := by rw [hk]; exact beq_false_of_ne fun heq => hnd.1 (heq ▸ List.mem_map.2 ⟨x, hmem, rfl⟩)
        simp only [List.map_cons, List.find?_cons, hbeq]; exact find?_map_nodup_key f g k hk hnd.2 hmem

private theorem filterMap_self_eq_nil {α β : Type} {xs : List α} {f : α → Option β} (h : ∀ x ∈ xs, f x = none) : xs.filterMap f = [] := by
  induction xs with | nil => rfl | cons a _ ih => simp only [List.filterMap_cons, h a (List.mem_cons_self ..)]; exact ih fun x hx => h x (List.mem_cons_of_mem _ hx)

theorem verifyRuntimeCompat_self_empty (cfg : DbConfig) (requireAuthUsers : Bool)
    (hTbls : (cfg.tables.map (·.name.raw)).Nodup) (hCols : ∀ t ∈ cfg.tables, (t.columns.map (·.name.raw)).Nodup) :
    verifyRuntimeCompat (LiveDbCatalog.ofSchemaSnap (DbSchemaSnap.ofDbConfig cfg [] requireAuthUsers)) cfg requireAuthUsers = [] := by
  unfold verifyRuntimeCompat
  have hExt : (cfg.extensions.filterMap fun e => if !(LiveDbCatalog.ofSchemaSnap (DbSchemaSnap.ofDbConfig cfg [] requireAuthUsers)).extensions.contains e then some s!"missing required extension `{e}`" else none) = [] :=
    filterMap_self_eq_nil fun e he => by simp only [LiveDbCatalog.ofSchemaSnap, DbSchemaSnap.ofDbConfig, List.contains_iff_mem.2 he, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  have hAuth : (if requireAuthUsers && !(LiveDbCatalog.ofSchemaSnap (DbSchemaSnap.ofDbConfig cfg [] requireAuthUsers)).hasAuthUsers then ["missing required table `_qed_auth_users`"] else []) = [] := by cases requireAuthUsers <;> rfl
  have hRole : (if cfg.usesTwoRoleRls && (LiveDbCatalog.ofSchemaSnap (DbSchemaSnap.ofDbConfig cfg [] requireAuthUsers)).runtimeRoleBypass then ["security violation: runtime database role has SUPERUSER or BYPASSRLS, which would bypass two-role RLS"] else []) = [] := by
    simp only [LiveDbCatalog.ofSchemaSnap, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
  have hFn : (if !cfg.usesTwoRoleRls then [] else cfg.rlsFns.flatMap (verifyRlsFnOne (LiveDbCatalog.ofSchemaSnap (DbSchemaSnap.ofDbConfig cfg [] requireAuthUsers)))) = [] := by
    cases cfg.usesTwoRoleRls; · rfl
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.flatMap_eq_nil_iff]
    intro fn hfn; unfold verifyRlsFnOne
    have hany : (LiveDbCatalog.ofSchemaSnap (DbSchemaSnap.ofDbConfig cfg [] requireAuthUsers)).rlsFns.any (liveRlsFnValidForRuntime · fn) = true :=
      List.any_eq_true.2 ⟨LiveRlsFn.ofSchema fn, List.mem_append.2 (Or.inl (List.mem_map.2 ⟨fn, hfn, rfl⟩)), by simp [liveRlsFnValidForRuntime, liveRlsFnMatches, LiveRlsFn.ofSchema]⟩
    simp only [hany, ↓reduceIte]
  dsimp only; rw [hExt, hAuth, hRole, hFn, List.nil_append, List.nil_append, List.nil_append, List.nil_append, List.flatMap_eq_nil_iff]
  intro t ht
  let live := LiveDbCatalog.ofSchemaSnap (DbSchemaSnap.ofDbConfig cfg [] requireAuthUsers)
  let force := !cfg.usesTwoRoleRls
  have hFind : live.tables.find? (·.name == t.name.raw) = some (LiveTable.ofTableSchema t force) :=
    find?_map_nodup_key (·.name.raw) (LiveTable.ofTableSchema · force) LiveTable.name (fun _ => rfl) hTbls ht
  have hNar : (if !cfg.usesTwoRoleRls then [] else t.rlsNarrows.flatMap (verifyNarrowOne live)) = [] := by
    cases cfg.usesTwoRoleRls; · rfl
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.flatMap_eq_nil_iff]
    intro n hn; unfold verifyNarrowOne
    cases hv : n.isView
    · rcases n with ⟨kind, nm, cols, wSql⟩
      have hf : live.rlsFns.any (liveNarrowFnValid · ⟨kind, nm, cols, wSql⟩) = true := by
        cases kind with
        | readMeta => simp [RlsNarrowSchema.isView] at hv
        | colRead bs => cases bs with
          | nil => simp [RlsNarrowSchema.isView] at hv
          | cons b bs =>
              let lf : LiveRlsFn := { name := nm.raw, argSig := (⟨.colRead (b :: bs), nm, cols, wSql⟩ : RlsNarrowSchema).paramSig, argTypes? := some ((b :: bs).map Prod.snd), isSecDef := true, searchPathPinned := true, publicExecutable := false, runtimeExecutable := true, ownedByRuntime := false }
              exact List.any_eq_true.2 ⟨lf, List.mem_append.2 (Or.inr (List.mem_flatMap.2 ⟨t, ht, List.mem_filterMap.2 ⟨_, hn, rfl⟩⟩)), by simp [lf, liveNarrowFnValid, liveNarrowFnMatches]⟩
        | count =>
            let lf : LiveRlsFn := { name := nm.raw, argSig := "JSONB", argTypes? := some [.jsonb], isSecDef := true, searchPathPinned := true, publicExecutable := false, runtimeExecutable := true, ownedByRuntime := false }
            exact List.any_eq_true.2 ⟨lf, List.mem_append.2 (Or.inr (List.mem_flatMap.2 ⟨t, ht, List.mem_filterMap.2 ⟨_, hn, rfl⟩⟩)), by simp [lf, liveNarrowFnValid, liveNarrowFnMatches]⟩
      simp only [Bool.false_eq_true, hf, ↓reduceIte]
    · let lv : LiveRlsView := { name := n.sqlName.raw, securityBarrier := true, publicSelectable := false, runtimeSelectable := true, ownedByRuntime := false }
      have hok : live.rlsViews.any (liveNarrowViewValid · n) = true :=
        List.any_eq_true.2 ⟨lv, List.mem_flatMap.2 ⟨t, ht, List.mem_filterMap.2 ⟨n, hn, by simp [lv, LiveRlsView.ofNarrow?, hv]⟩⟩, by simp [lv, liveNarrowViewValid, hv]⟩
      simp only [hok, ↓reduceIte]
  rw [show (LiveDbCatalog.ofSchemaSnap (DbSchemaSnap.ofDbConfig cfg [] requireAuthUsers)).tables.find? (·.name == t.name.raw) = some (LiveTable.ofTableSchema t force) from hFind]
  have hCE : (t.columns.flatMap fun c => match (LiveTable.ofTableSchema t force).columns.find? (·.name == c.name.raw) with
      | none => [s!"missing required column `{t.name.raw}.{c.name.raw}`"]
      | some lc =>
          (if lc.colType?.elim (c.colType.isSameAsPg lc.pgType) (· == c.colType) then []
           else [s!"column `{t.name.raw}.{c.name.raw}` has type `{lc.pgType}`, expected `{c.colType.render}`"]) ++
          (if !c.nullable && lc.nullable then [s!"column `{t.name.raw}.{c.name.raw}` is nullable in DB, expected NOT NULL"]
           else if c.nullable && !lc.nullable then [s!"column `{t.name.raw}.{c.name.raw}` is NOT NULL in DB, expected nullable"] else [])) = [] := by
    rw [List.flatMap_eq_nil_iff]; intro c hc; rw [LiveTable.ofTableSchema]; dsimp only
    rw [find?_map_nodup_key (·.name.raw) (fun c : ColumnSchema => { name := c.name.raw, pgType := c.colType.render, colType? := some c.colType, nullable := c.nullable, hasDefault := false : LiveColumn }) LiveColumn.name (fun _ => rfl) (hCols t ht) hc]
    simp only [Option.elim, beq_self_eq_true, ↓reduceIte, List.nil_append]; cases c.nullable <;> rfl
  have hEX : ((LiveTable.ofTableSchema t force).columns.filterMap fun lc =>
      if !t.columns.any (·.name.raw == lc.name) && !lc.nullable && !lc.hasDefault then
        some s!"extra column `{t.name.raw}.{lc.name}` is NOT NULL without DEFAULT (inserts from this binary will fail)" else none) = [] :=
    filterMap_self_eq_nil fun lc hlc => by
      rcases List.mem_map.1 hlc with ⟨c, hcm, rfl⟩
      have hany : t.columns.any (·.name.raw == c.name.raw) = true := List.any_eq_true.2 ⟨c, hcm, beq_self_eq_true c.name.raw⟩
      simp only [hany, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  have hExtraPol : extraQedPolicies (LiveTable.ofTableSchema t force) t = [] := by
    unfold extraQedPolicies LiveTable.ofTableSchema; simp only [List.filter_eq_nil_iff]
    intro pn hpn; simp only [List.contains_iff_mem.2 hpn, Bool.not_true, Bool.and_false, Bool.false_eq_true, not_false_eq_true]
  have hMissPol : t.expectedRlsPolicies.any (!t.expectedRlsPolicies.contains ·) = false :=
    List.any_eq_false.2 fun pn hpn => by simp only [List.contains_iff_mem.2 hpn, Bool.not_true, Bool.false_eq_true, not_false_eq_true]
  dsimp only at hCE hNar ⊢; rw [hCE, hEX, hNar, hExtraPol]
  simp only [LiveTable.ofTableSchema, hMissPol, List.isEmpty_nil, Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.append_nil, List.nil_append, force]
  rcases Bool.eq_false_or_eq_true cfg.usesTwoRoleRls with hTwo | hTwo <;>
    rcases Bool.eq_false_or_eq_true t.hasAnyRls with hHas | hHas <;>
    rcases Bool.eq_false_or_eq_true t.rlsUpdateTrigger?.isSome with hTrg | hTrg <;>
    simp only [hTwo, hHas, hTrg, Bool.not_true, Bool.not_false, Bool.or_self, Bool.and_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte, List.append_nil]

theorem verifyRuntimeCompat_twoRole_rejects_bypass (live : LiveDbCatalog) (cfg : DbConfig) (req : Bool)
    (hTwo : cfg.usesTwoRoleRls = true) (hBypass : live.runtimeRoleBypass = true) :
    verifyRuntimeCompat live cfg req ≠ [] := by
  unfold verifyRuntimeCompat; simp only [hTwo, hBypass, Bool.and_self, ↓reduceIte]
  intro h; cases (List.append_eq_nil_iff.1 (List.append_eq_nil_iff.1 (List.append_eq_nil_iff.1 h).1).1).2

theorem verifyRuntimeCompat_twoRole_rejects_owner (live : LiveDbCatalog) (cfg : DbConfig) (req : Bool)
    {t : TableSchema} {lt : LiveTable} (ht : t ∈ cfg.tables) (hTwo : cfg.usesTwoRoleRls = true)
    (hRls : t.hasAnyRls = true) (hFind : live.tables.find? (·.name == t.name.raw) = some lt)
    (hNoForce : lt.rlsForced = false) (hOwner : lt.runtimeIsOwner = true) :
    verifyRuntimeCompat live cfg req ≠ [] := by
  unfold verifyRuntimeCompat; intro h
  have htNil := (List.flatMap_eq_nil_iff.1 (List.append_eq_nil_iff.1 h).2) t ht
  simp only [hFind, hTwo, hRls, hNoForce, hOwner, Bool.not_false, Bool.and_self, ↓reduceIte] at htNil
  cases (List.append_eq_nil_iff.1 (List.append_eq_nil_iff.1 (List.append_eq_nil_iff.1 (List.append_eq_nil_iff.1 (List.append_eq_nil_iff.1 htNil).2).1).1).1).2

theorem planMigration_self_noop_empty_tables (snap : DbSchemaSnap) (ht : snap.tables = []) :
    (planMigration (LiveDbCatalog.ofSchemaSnap snap) snap []).ops = [] := by
  unfold planMigration
  simp only [LiveDbCatalog.ofSchemaSnap, ht, topoSortTables, topoOrderAux, List.map_nil, List.flatMap_nil, List.filterMap_nil, List.any_nil, Bool.or_false, List.foldl_nil, List.append_nil]
  have hExt : (snap.extensions.filterMap fun e => if isSafeExtName e && !snap.extensions.contains e then some (SchemaOp.createExtension e) else none) = [] :=
    filterMap_self_eq_nil fun e he => by simp only [List.contains_iff_mem.2 he, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
  have hAuth : (if snap.hasAuthUsers && !snap.hasAuthUsers then [SchemaOp.ensureAuthUsers] else []) = [] := by cases snap.hasAuthUsers <;> rfl
  have hSyncFns : (snap.rlsFns.filterMap fun fn =>
      let hasValid := (snap.rlsFns.map LiveRlsFn.ofSchema).any fun lf => liveRlsFnMatches lf fn && lf.isSecDef && lf.searchPathPinned && !lf.publicExecutable
      let hashOk := (snap.rlsFns.map fun f => (f.sqlName, f.specHash)).any (· == (fn.sqlName, fn.specHash)) || ((snap.rlsFns.map fun f => (f.sqlName, f.specHash)).isEmpty && !(some snap.schemaHash != some snap.schemaHash))
      if hasValid && hashOk then none else some (SchemaOp.syncRlsFn fn)) = [] :=
    filterMap_self_eq_nil fun fn hfn => by
      have hv : ((snap.rlsFns.map LiveRlsFn.ofSchema).any fun lf => liveRlsFnMatches lf fn && lf.isSecDef && lf.searchPathPinned && !lf.publicExecutable) = true :=
        List.any_eq_true.2 ⟨LiveRlsFn.ofSchema fn, List.mem_map.2 ⟨fn, hfn, rfl⟩, by simp [liveRlsFnMatches, LiveRlsFn.ofSchema]⟩
      have hh : (snap.rlsFns.map fun f => (f.sqlName, f.specHash)).any (· == (fn.sqlName, fn.specHash)) = true :=
        List.any_eq_true.2 ⟨(fn.sqlName, fn.specHash), List.mem_map.2 ⟨fn, hfn, rfl⟩, beq_self_eq_true _⟩
      simp only [hv, hh, Bool.true_or, Bool.and_self, ↓reduceIte]
  have hDropFns : ((snap.rlsFns.map LiveRlsFn.ofSchema).filterMap fun lf =>
      if snap.rlsFns.any (liveRlsFnMatches lf ·) then none else some (SchemaOp.dropRlsFn lf.name lf.argSig)) = [] :=
    filterMap_self_eq_nil fun lf hlf => by
      rcases List.mem_map.1 hlf with ⟨fn, hfn, rfl⟩
      have ha : snap.rlsFns.any (liveRlsFnMatches (LiveRlsFn.ofSchema fn) ·) = true :=
        List.any_eq_true.2 ⟨fn, hfn, by simp [liveRlsFnMatches, LiveRlsFn.ofSchema]⟩
      simp only [ha, ↓reduceIte]
  have hBf : (snap.backfills.filter fun bf => !(snap.backfills.map BackfillSpec.hash).contains bf.hash) = [] :=
    List.filter_eq_nil_iff.2 fun bf hbf => by simp only [List.contains_iff_mem.2 (List.mem_map.2 ⟨bf, hbf, rfl⟩), Bool.not_true, Bool.false_eq_true, not_false_eq_true]
  rw [hExt, hAuth, hSyncFns, hDropFns, hBf]; rfl

private theorem validateOneRename_sound {live : LiveDbCatalog} {target : DbSchemaSnap} {r : RenameSpec}
    (h : validateOneRename live target r = .ok ()) :
    ∃ lt ∈ live.tables, lt.name = r.table ∧ lt.columns.any (·.name == r.oldCol) = true ∧ lt.columns.any (·.name == r.newCol) = false := by
  unfold validateOneRename at h; dsimp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
  cases hft : target.tables.find? (·.name.raw == r.table) with
  | none => rw [hft] at h; cases h
  | some tgtTbl =>
      rw [hft] at h; cases htc : tgtTbl.columns.any (·.name.raw == r.newCol) with
      | false => simp only [htc, Bool.not_false, ↓reduceIte] at h; cases h
      | true =>
          simp only [htc, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
          cases hfl : live.tables.find? (·.name == r.table) with
          | none => rw [hfl] at h; cases h
          | some liveTbl =>
              rw [hfl] at h; cases hOld : liveTbl.columns.any (·.name == r.oldCol) with
              | false => simp only [hOld, Bool.not_false, ↓reduceIte] at h; cases h
              | true =>
                  simp only [hOld, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
                  cases hNew : liveTbl.columns.any (·.name == r.newCol) with
                  | true => simp only [hNew, ↓reduceIte] at h; cases h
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

theorem validateRenames_sound {live : LiveDbCatalog} {target : DbSchemaSnap} {renames : List RenameSpec}
    (h : validateRenames live target renames = .ok ()) :
    ∀ r ∈ renames, ∃ lt ∈ live.tables, lt.name = r.table ∧ lt.columns.any (·.name == r.oldCol) = true ∧ lt.columns.any (·.name == r.newCol) = false := by
  unfold validateRenames at h; dsimp only [bind, Except.bind] at h; split at h
  · cases h
  · exact validateRenameList_sound h

end Qed.Server.Db.Migrate

end
