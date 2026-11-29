import Qed.Server.Db.Core
import Qed.Json.Basic
import Qed.Cloud.Env

/-! ## Pure Verified Database Migration Planner, Schema Snapshot & SQL Renderer (`Qed.Server.Db.Migrate`) -/

namespace Qed.Server.Db.Migrate

open Qed Qed.Cloud Qed.Server.Db

/-! ### 1. PostgreSQL Type Parsing & Schema Helpers -/

private def stripArraySuffixRev : List Char → Nat × List Char
  | ']' :: '[' :: rest => let (d, r) := stripArraySuffixRev rest; (d + 1, r)
  | cs => (0, cs)

private def stripPublicPrefix (s : String) : String :=
  if s.startsWith "public." then (s.drop 7).toString
  else if s.startsWith "PUBLIC." then (s.drop 7).toString
  else s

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
      | _ => parsePgLower? (stripPublicPrefix (Qed.Str.toLower (Qed.Str.trim s)))

private def wrapArrayDepth : Nat → SqlColType → SqlColType
  | 0, t => t
  | d + 1, t => .array (wrapArrayDepth d t)

/-- Parse either a Qed `SqlColType.render` string or a PostgreSQL `format_type(atttypid, atttypmod)` string. -/
def parsePgType (raw : String) : Option SqlColType :=
  let (depth, baseRev) := stripArraySuffixRev raw.toList.reverse
  (parsePgScalar? (String.ofList baseRev.reverse)).map (wrapArrayDepth depth)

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

def _root_.Qed.Server.Db.SqlColType.isSameAsPg (want : SqlColType) (livePgType : String) : Bool :=
  parsePgType livePgType == some want

def _root_.Qed.Server.Db.TableSchema.effectivePk (t : TableSchema) : List String :=
  if !t.primaryKey.isEmpty then t.primaryKey.map (·.raw)
  else t.columns.filterMap fun c => if c.isPrimaryKey then some c.name.raw else none

def _root_.Qed.Server.Db.TableSchema.expectedRlsPolicies (t : TableSchema) : List String :=
  let add (tag : String) (o : Option String) := o.elim [] fun _ => [s!"qed_{tag}_{t.name.raw}"]
  add "read" t.rlsRead? ++ add "insert" t.rlsInsert? ++ add "update" t.rlsUpdate? ++ add "delete" t.rlsDelete?

def _root_.Qed.Server.Db.TableSchema.hasAnyRls (t : TableSchema) : Bool :=
  !t.expectedRlsPolicies.isEmpty || t.rlsUpdateTrigger?.isSome

/-! ### 2. Canonical Schema Snapshot Types & JSON Codecs -/

structure EncColMeta where
  colName   : String
  keyEnv    : String
  fallback? : Option String := none
  isBytes   : Bool := false
  prevKeys  : List (String × Option String) := []
deriving Inhabited, DecidableEq
json_obj_codec% EncColMeta [colName, keyEnv, fallback? := none, isBytes := false, prevKeys := []]

structure BackfillSpec where
  table  : String
  sql    : String
  params : List SqlVal := []
deriving Inhabited, DecidableEq
json_obj_codec% BackfillSpec [table, sql, params := []]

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

structure DbSchemaSnap where
  name          : String
  isManaged     : Bool := false
  endpoint      : DbEndpoint := .localPostgres ""
  devFallback?  : Option DbEndpoint := none
  envEndpoints? : Option (EnvMap DbEndpoint) := none
  extensions    : List String := []
  tables        : List TableSchema := []
  backfills     : List BackfillSpec := []
  encCols       : List (String × List EncColMeta) := []
deriving Inhabited
json_obj_codec% DbSchemaSnap [name, isManaged := false, endpoint := .localPostgres "", devFallback? := none, envEndpoints? := none, extensions := [], tables := [], backfills := [], encCols := []]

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
  match q with
  | .update tbl _ _ _ =>
      let (sql, params) := q.compile
      some { table := tbl.raw, sql, params := params.toList }
  | _ => none

def DbSchemaSnap.ofDbConfig (cfg : DbConfig) (encCols : List (String × List EncColMeta) := []) : DbSchemaSnap :=
  { name := cfg.name, isManaged := cfg.isManaged, endpoint := cfg.endpoint,
    devFallback? := cfg.devFallback?, envEndpoints? := cfg.envEndpoints?,
    extensions := cfg.extensions, tables := cfg.tables,
    backfills := cfg.backfills.filterMap compileBackfillSpec, encCols }

private def fnv1aHex (bytes : ByteArray) : String :=
  let h : UInt64 := bytes.data.foldl (init := 14695981039346656037) fun acc b => (acc ^^^ b.toUInt64) * 1099511628211
  let hex : Array Char := #['0','1','2','3','4','5','6','7','8','9','a','b','c','d','e','f']
  String.ofList <| (List.range 16).map fun i => hex[((h >>> UInt64.ofNat ((15 - i) * 4)) &&& 0xF).toNat]!

/-- Canonical schema hash excluding connection endpoints so dev/staging/prod share one fingerprint. -/
def DbSchemaSnap.schemaHash (s : DbSchemaSnap) : String :=
  let coreJson : Json := .obj [
    ("name", .str s.name), ("extensions", toJson s.extensions),
    ("tables", toJson s.tables), ("encCols", toJson s.encCols)]
  fnv1aHex coreJson.render.toUTF8

def canonicalBaselineHash (dbs : List DbSchemaSnap) : String :=
  let j : Json := .arr (dbs.map fun d => .obj [("name", .str d.name), ("hash", .str d.schemaHash)])
  fnv1aHex j.render.toUTF8

def SchemaBaseline.mkChecked (rootModule : String) (dbs : List DbSchemaSnap) : SchemaBaseline :=
  { version := 1, rootModule, schemaHash := canonicalBaselineHash dbs, databases := dbs }

/-! ### 3. Live PostgreSQL Catalog Model -/

def internalTableNames : List String :=
  ["_qed_migrations", "_qed_migration_state", "_qed_auth_users"]

structure LiveColumn where
  name     : String
  pgType   : String
  colType? : Option SqlColType := none
  nullable : Bool := false
deriving Inhabited, DecidableEq

structure LiveFk where
  name     : String
  col      : String
  refTable : String
  refCol   : String
  onDelete : OnDeleteAction := .noAction
deriving Inhabited, DecidableEq

structure LiveCheck where
  name      : String
  expr      : String
  validated : Bool := true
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
  uniques          : List (List String) := []
  foreignKeys      : List LiveFk := []
  checks           : List LiveCheck := []
  indexes          : List LiveIndex := []
  rlsEnabled       : Bool := false
  rlsForced        : Bool := false
  policyNames      : List String := []
  hasUpdateTrigger : Bool := false
deriving Inhabited, DecidableEq

structure LiveDbCatalog where
  extensions   : List String := []
  tables       : List LiveTable := []
  appliedHash? : Option String := none
deriving Inhabited, DecidableEq

def LiveTable.ofTableSchema (t : TableSchema) : LiveTable :=
  let cols := t.columns.map fun c =>
    { name := c.name.raw, pgType := c.colType.render, colType? := some c.colType, nullable := c.nullable : LiveColumn }
  let uqs := t.columns.filterMap fun c => if c.isUnique && !c.isPrimaryKey then some [c.name.raw] else none
  let fks := t.columns.filterMap fun c =>
    c.references?.map fun (rt, rc) =>
      { name := s!"{t.name.raw}_{c.name.raw}_fkey", col := c.name.raw, refTable := rt.raw, refCol := rc.raw, onDelete := c.onDelete : LiveFk }
  let chks := t.checks.zipIdx.map fun (expr, i) => { name := t.chkName i, expr, validated := true : LiveCheck }
  let idxs := t.indexes.zipIdx.map fun (idx, i) => { name := t.idxName i, isUnique := idx.isUnique, isValid := true : LiveIndex }
  { name := t.name.raw, columns := cols, primaryKey := t.effectivePk, uniques := uqs,
    foreignKeys := fks, checks := chks, indexes := idxs,
    rlsEnabled := t.hasAnyRls, rlsForced := t.hasAnyRls,
    policyNames := t.expectedRlsPolicies, hasUpdateTrigger := t.rlsUpdateTrigger?.isSome }

def LiveDbCatalog.ofSchemaSnap (snap : DbSchemaSnap) : LiveDbCatalog :=
  { extensions := snap.extensions,
    tables := snap.tables.map LiveTable.ofTableSchema,
    appliedHash? := some snap.schemaHash }

/-! ### 4. Rename Specs & FK Topological Sort -/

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
  | createTable        (table : TableSchema)
  | dropTable          (table : String)
  | renameColumn       (table oldName newName : String) (isEncrypted : Bool := false)
  | addColumn          (table : SqlIdent) (col : ColumnSchema) (defaultSql? : Option String := none)
  | dropColumn         (table col : String)
  | alterColumnType    (table col fromType : String) (toType : SqlColType)
  | setColumnNotNull   (table col : String)
  | dropColumnNotNull  (table col : String)
  | changePrimaryKey   (table : String) (oldPk newPk : List String)
  | addUnique          (table col : String)
  | addForeignKey      (table col refTable refCol : String) (onDelete : OnDeleteAction := .noAction)
  | addCheck           (table chkName expr : String)
  | validateConstraint (table conName : String)
  | createIndex        (table : SqlIdent) (idxName : String) (index : IndexSchema)
  | rebuildInvalidIdx  (table : SqlIdent) (idxName : String) (index : IndexSchema)
  | dropIndex          (table idxName : String)
  | runBackfill        (spec : BackfillSpec)
  | syncRls            (table : TableSchema)
deriving Inhabited

def SchemaOp.hazards : SchemaOp → List HazardKind
  | .createExtension _ | .createTable _ | .dropColumnNotNull _ _ | .createIndex _ _ _ | .rebuildInvalidIdx _ _ _ => [.safeOnline]
  | .addColumn _ col def? =>
      if col.nullable || def?.isSome || col.safeDefaultSql.isSome then [.safeOnline]
      else [.tableLock, .dataValidation, .rollingDeployBreak]
  | .dropTable _ | .dropColumn _ _ => [.destructive, .rollingDeployBreak, .tableLock]
  | .dropIndex _ _ => [.destructive]
  | .renameColumn _ _ _ isEnc =>
      if isEnc then [.tableLock, .rollingDeployBreak, .encryptedAadChange] else [.tableLock, .rollingDeployBreak]
  | .alterColumnType _ _ _ _ => [.tableLock, .dataValidation, .rollingDeployBreak]
  | .setColumnNotNull _ _ => [.dataValidation, .rollingDeployBreak]
  | .changePrimaryKey _ _ _ => [.tableLock, .dataValidation, .rollingDeployBreak]
  | .addUnique _ _ | .addForeignKey _ _ _ _ _ | .addCheck _ _ _ | .validateConstraint _ _ => [.dataValidation]
  | .runBackfill _ => [.dataValidation]
  | .syncRls _ => [.tableLock]

def SchemaOp.isDestructive : SchemaOp → Bool
  | .dropTable _ | .dropColumn _ _ | .dropIndex _ _ => true
  | _ => false

def SchemaOp.isBreaking : SchemaOp → Bool
  | .dropTable _ | .dropColumn _ _ | .renameColumn _ _ _ _ | .alterColumnType _ _ _ _
  | .setColumnNotNull _ _ | .changePrimaryKey _ _ _ => true
  | .addColumn _ col def? => !(col.isAdditiveSafe || (def?.isSome && col.nullable == false && !col.isPrimaryKey && !col.isUnique && col.references?.isNone && col.checkSql?.isNone))
  | _ => false

def SchemaOp.summary : SchemaOp → String
  | .createExtension e => s!"CREATE EXTENSION \"{e}\""
  | .createTable t => s!"CREATE TABLE \"{t.name.raw}\" ({t.columns.length} columns)"
  | .dropTable t => s!"DROP TABLE \"{t}\""
  | .renameColumn t o n enc => s!"RENAME COLUMN \"{t}\".\"{o}\" -> \"{n}\"{if enc then " (re-encrypts AEAD)" else ""}"
  | .addColumn t c _ => s!"ADD COLUMN \"{t.raw}\".\"{c.name.raw}\" {c.colType.render}{if c.nullable then "" else " NOT NULL"}"
  | .dropColumn t c => s!"DROP COLUMN \"{t}\".\"{c}\""
  | .alterColumnType t c f toT => s!"ALTER COLUMN \"{t}\".\"{c}\" TYPE {f} -> {toT.render}"
  | .setColumnNotNull t c => s!"SET NOT NULL \"{t}\".\"{c}\""
  | .dropColumnNotNull t c => s!"DROP NOT NULL \"{t}\".\"{c}\""
  | .changePrimaryKey t oldPk newPk => s!"CHANGE PRIMARY KEY \"{t}\" ({", ".intercalate oldPk}) -> ({", ".intercalate newPk})"
  | .addUnique t c => s!"ADD UNIQUE \"{t}\".\"{c}\""
  | .addForeignKey t c rt rc _ => s!"ADD FOREIGN KEY \"{t}\".\"{c}\" -> \"{rt}\"(\"{rc}\")"
  | .addCheck t cn _ => s!"ADD CHECK \"{t}\".\"{cn}\" (NOT VALID + VALIDATE)"
  | .validateConstraint t cn => s!"VALIDATE CONSTRAINT \"{t}\".\"{cn}\""
  | .createIndex t n _ => s!"CREATE INDEX \"{n}\" ON \"{t.raw}\""
  | .rebuildInvalidIdx t n _ => s!"REBUILD INVALID INDEX \"{n}\" ON \"{t.raw}\""
  | .dropIndex t n => s!"DROP INDEX \"{n}\" (on \"{t}\")"
  | .runBackfill b => s!"BACKFILL \"{b.table}\""
  | .syncRls t => s!"SYNC RLS & TRIGGERS on \"{t.name.raw}\""

structure PreFlightCheck where
  label : String
  table : String
  sql   : String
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

def quoteRawIdent (s : String) : String := "\"" ++ s ++ "\""

private def needsRlsSync (liveTbl : LiveTable) (target : TableSchema) (hashChanged : Bool) : Bool :=
  if target.hasAnyRls then
    let wantPols := target.expectedRlsPolicies
    let missingPol := wantPols.any (!liveTbl.policyNames.contains ·)
    let extraQedPol := liveTbl.policyNames.any fun pn =>
      (["qed_read_", "qed_insert_", "qed_update_", "qed_delete_"].any (pn.startsWith ·)) && !wantPols.contains pn
    !liveTbl.rlsEnabled || !liveTbl.rlsForced || missingPol || extraQedPol ||
      liveTbl.hasUpdateTrigger != target.rlsUpdateTrigger?.isSome || hashChanged
  else
    liveTbl.hasUpdateTrigger

private def diffOneTable (liveTbl : LiveTable) (target : TableSchema) (renames : List RenameSpec)
    (encCols : List EncColMeta) (hashChanged : Bool) : List SchemaOp × List PreFlightCheck × List String :=
  let tblRenames := renames.filter (·.table == target.name.raw)
  let isEncCol (cName : String) := encCols.any (·.colName == cName)
  -- 1. Renames (oldCol exists in live, newCol exists in target and not already in live)
  let renameOps := tblRenames.filterMap fun r =>
    if liveTbl.columns.any (·.name == r.oldCol) && target.columns.any (·.name.raw == r.newCol) && !liveTbl.columns.any (·.name == r.newCol) then
      some (SchemaOp.renameColumn target.name.raw r.oldCol r.newCol (isEncCol r.newCol))
    else none
  let renamedOlds := renameOps.filterMap fun | .renameColumn _ o _ _ => some o | _ => none
  let findLiveCol (targetColName : String) : Option LiveColumn :=
    match tblRenames.find? fun r => r.newCol == targetColName && renamedOlds.contains r.oldCol with
    | some r => liveTbl.columns.find? (·.name == r.oldCol)
    | none => liveTbl.columns.find? (·.name == targetColName)
  -- 2. Column adds, type changes, nullability changes, unique/FK additions
  let (colOps, colChecks) := target.columns.foldl (init := (([] : List SchemaOp), ([] : List PreFlightCheck))) fun (ops, chks) col =>
    match findLiveCol col.name.raw with
    | none =>
        let def? := col.safeDefaultSql
        let baseOps := ops ++ [.addColumn target.name col def?]
        let fkOps := match col.references? with
          | some (rt, rc) => [.addForeignKey target.name.raw col.name.raw rt.raw rc.raw col.onDelete]
          | none => []
        let uqOps := if col.isUnique && !col.isPrimaryKey then [.addUnique target.name.raw col.name.raw] else []
        (baseOps ++ fkOps ++ uqOps, chks)
    | some lc =>
        let typeMatched := match lc.colType? with
          | some lt => lt == col.colType
          | none => col.colType.isSameAsPg lc.pgType
        let tyOps : List SchemaOp := if typeMatched then [] else [.alterColumnType target.name.raw col.name.raw lc.pgType col.colType]
        let (nnOps, nnChks) : List SchemaOp × List PreFlightCheck :=
          if lc.nullable && !col.nullable then
            ([.setColumnNotNull target.name.raw col.name.raw],
             [{ label := s!"non-null check on {target.name.raw}.{col.name.raw}", table := target.name.raw,
                sql := s!"SELECT COUNT(*) FROM {target.name.quoteIdent} WHERE {col.name.quoteIdent} IS NULL" }])
          else if !lc.nullable && col.nullable then
            ([.dropColumnNotNull target.name.raw col.name.raw], [])
          else ([], [])
        let (uqOps, uqChks) : List SchemaOp × List PreFlightCheck :=
          if col.isUnique && !col.isPrimaryKey && !liveTbl.uniques.contains [col.name.raw] then
            ([.addUnique target.name.raw col.name.raw],
             [{ label := s!"uniqueness check on {target.name.raw}.{col.name.raw}", table := target.name.raw,
                sql := s!"SELECT COUNT(*) FROM (SELECT 1 FROM {target.name.quoteIdent} WHERE {col.name.quoteIdent} IS NOT NULL GROUP BY {col.name.quoteIdent} HAVING COUNT(*) > 1) AS _qed_dup" }])
          else ([], [])
        let (fkOps, fkChks) : List SchemaOp × List PreFlightCheck := match col.references? with
          | none => ([], [])
          | some (rt, rc) =>
              let hasFk := liveTbl.foreignKeys.any fun fk =>
                fk.col == col.name.raw && fk.refTable == rt.raw && fk.refCol == rc.raw && fk.onDelete == col.onDelete
              if hasFk then ([], [])
              else
                ([.addForeignKey target.name.raw col.name.raw rt.raw rc.raw col.onDelete],
                 [{ label := s!"foreign key check on {target.name.raw}.{col.name.raw} -> {rt.raw}({rc.raw})", table := target.name.raw,
                    sql := s!"SELECT COUNT(*) FROM {target.name.quoteIdent} AS _c WHERE _c.{col.name.quoteIdent} IS NOT NULL AND NOT EXISTS (SELECT 1 FROM {rt.quoteIdent} AS _p WHERE _p.{rc.quoteIdent} = _c.{col.name.quoteIdent})" }])
        (ops ++ tyOps ++ nnOps ++ uqOps ++ fkOps, chks ++ nnChks ++ uqChks ++ fkChks)
  -- 3. Dropped columns
  let dropColOps := liveTbl.columns.filterMap fun lc =>
    if renamedOlds.contains lc.name || target.columns.any (·.name.raw == lc.name) then none
    else some (SchemaOp.dropColumn target.name.raw lc.name)
  -- 4. Primary key change
  let wantPk := target.effectivePk
  let pkOps := if liveTbl.primaryKey == wantPk then [] else [.changePrimaryKey target.name.raw liveTbl.primaryKey wantPk]
  -- 5. Table CHECK constraints
  let (chkOps, chkPre) := target.checks.zipIdx.foldl (init := (([] : List SchemaOp), ([] : List PreFlightCheck))) fun (ops, pre) (expr, i) =>
    let cn := target.chkName i
    match liveTbl.checks.find? (·.name == cn) with
    | some lc =>
        if lc.validated then (ops, pre)
        else
          (ops ++ [.validateConstraint target.name.raw cn],
           pre ++ [{ label := s!"validate CHECK `{cn}` on {target.name.raw}", table := target.name.raw,
                     sql := s!"SELECT COUNT(*) FROM {target.name.quoteIdent} WHERE NOT ({expr})" }])
    | none =>
        (ops ++ [.addCheck target.name.raw cn expr],
         pre ++ [{ label := s!"check constraint `{cn}` on {target.name.raw}", table := target.name.raw,
                   sql := s!"SELECT COUNT(*) FROM {target.name.quoteIdent} WHERE NOT ({expr})" }])
  -- 6. Indexes (create missing, rebuild INVALID from interrupted CONCURRENTLY, drop obsolete Qed-owned idx_<table>_*)
  let idxOps := target.indexes.zipIdx.filterMap fun (idx, i) =>
    let iname := target.idxName i
    match liveTbl.indexes.find? (·.name == iname) with
    | none => some (SchemaOp.createIndex target.name iname idx)
    | some li => if li.isValid then none else some (SchemaOp.rebuildInvalidIdx target.name iname idx)
  let wantIdxNames := target.indexNames
  let qedIdxPfx := s!"idx_{target.name.raw}_"
  let dropIdxOps := liveTbl.indexes.filterMap fun li =>
    if li.name.startsWith qedIdxPfx && !wantIdxNames.contains li.name then some (SchemaOp.dropIndex target.name.raw li.name) else none
  -- 7. RLS sync
  let rlsOps := if needsRlsSync liveTbl target hashChanged then [.syncRls target] else []
  let warns := if !dropColOps.isEmpty && renameOps.isEmpty then
      let dropped := dropColOps.filterMap fun | .dropColumn _ c => some c | _ => none
      let added := colOps.filterMap fun | .addColumn _ c _ => some c.name.raw | _ => none
      if !added.isEmpty then
        [s!"table `{target.name.raw}` drops ({", ".intercalate dropped}) and adds ({", ".intercalate added}); if this is a rename, pass `--rename {target.name.raw}.<old>=<new>`"]
      else []
    else []
  (renameOps ++ colOps ++ pkOps ++ chkOps ++ idxOps ++ dropIdxOps ++ dropColOps ++ rlsOps, colChecks ++ chkPre, warns)

/-- Compute a complete migration plan from a live catalog (or baseline snapshot) to a target `DbSchemaSnap`. -/
def planMigration (live : LiveDbCatalog) (target : DbSchemaSnap) (renames : List RenameSpec := []) : MigrationPlan :=
  let targetHash := target.schemaHash
  let hashChanged := live.appliedHash? != some targetHash
  let extOps := target.extensions.filterMap fun e =>
    if isSafeSqlIdent e && !live.extensions.contains e then some (SchemaOp.createExtension e) else none
  let (orderedTables, hasCycle) := topoSortTables target.tables
  let (tblOps, preChecks, tblWarns) := orderedTables.foldl (init := (([] : List SchemaOp), ([] : List PreFlightCheck), ([] : List String))) fun (ops, pre, ws) t =>
    match live.tables.find? (·.name == t.name.raw) with
    | none =>
        let idxs := t.indexes.zipIdx.map fun (idx, i) => SchemaOp.createIndex t.name (t.idxName i) idx
        let rls := if t.hasAnyRls then [SchemaOp.syncRls t] else []
        (ops ++ [.createTable t] ++ idxs ++ rls, pre, ws)
    | some lt =>
        let encs := (target.encCols.lookup t.name.raw).getD []
        let (o, p, w) := diffOneTable lt t renames encs hashChanged
        (ops ++ o, pre ++ p, ws ++ w)
  let dropTblOps := live.tables.filterMap fun lt =>
    if internalTableNames.contains lt.name || target.tables.any (·.name.raw == lt.name) then none
    else some (SchemaOp.dropTable lt.name)
  let bfOps := target.backfills.map SchemaOp.runBackfill
  let allOps := extOps ++ tblOps ++ bfOps ++ dropTblOps
  let cycleWarn := if hasCycle then ["foreign key cycle detected among tables; circular FKs will be applied after table creation"] else []
  { dbName := target.name, targetHash, ops := allOps, preFlightChecks := preChecks,
    warnings := cycleWarn ++ tblWarns,
    hasDestructive := allOps.any SchemaOp.isDestructive,
    hasBreaking := allOps.any SchemaOp.isBreaking,
    hasPkRewrite := allOps.any fun | .changePrimaryKey _ _ _ => true | _ => false,
    hasEncryptedRename := allOps.any fun | .renameColumn _ _ _ true => true | _ => false }

/-- Fast read-only startup compatibility check for prod containers.
    Allows extra tables/columns (rolling-deploy expand friendly), but fails closed on
    missing extensions/tables/columns, incompatible types, unexpected nullability, or missing RLS. -/
def verifyRuntimeCompat (live : LiveDbCatalog) (cfg : DbConfig) : List String :=
  let extErrs := cfg.extensions.filterMap fun e =>
    if !live.extensions.contains e then some s!"missing required extension `{e}`" else none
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
              let nnErr := if !c.nullable && lc.nullable then [s!"column `{t.name.raw}.{c.name.raw}` is nullable in DB, expected NOT NULL"] else []
              tyErr ++ nnErr
        let rlsErr :=
          if t.hasAnyRls && (!lt.rlsEnabled || !lt.rlsForced) then
            [s!"table `{t.name.raw}` does not have FORCE ROW LEVEL SECURITY enabled"]
          else if t.hasAnyRls && t.expectedRlsPolicies.any (!lt.policyNames.contains ·) then
            [s!"table `{t.name.raw}` is missing required RLS policies"]
          else if t.rlsUpdateTrigger?.isSome && !lt.hasUpdateTrigger then
            [s!"table `{t.name.raw}` is missing required RLS update trigger"]
          else []
        colErrs ++ rlsErr
  extErrs ++ tblErrs

/-! ### 6. PostgreSQL DDL / SQL Plan Rendering (`online` vs `atomic`) -/

private def renderAddColSql (tbl : SqlIdent) (col : ColumnSchema) (def? : Option String) : String :=
  let effDef := def?.orElse fun _ => col.safeDefaultSql
  let defClause := effDef.elim "" (" DEFAULT " ++ ·)
  let checkClause := col.checkSql?.elim "" (" CHECK (" ++ · ++ ")")
  "ALTER TABLE " ++ tbl.quoteIdent ++ " ADD COLUMN IF NOT EXISTS " ++ col.name.quoteIdent ++ " " ++
    col.colType.render ++ (if col.nullable then "" else " NOT NULL") ++ defClause ++ checkClause

private def renderCreateIdxSql (tbl : SqlIdent) (idxName : String) (idx : IndexSchema) (concurrently : Bool) : String :=
  let base := (TableSchema.mk tbl [] [] [idx] [] none none none none none).renderIndexes.headD ""
  -- Replace `idx_<table>_0` with the target idxName and inject CONCURRENTLY if requested
  let named := base.replace s!"\"idx_{tbl.raw}_0\"" s!"\"{idxName}\""
  if !concurrently then named
  else if named.startsWith "CREATE UNIQUE INDEX " then "CREATE UNIQUE INDEX CONCURRENTLY " ++ (named.drop 20).toString
  else if named.startsWith "CREATE INDEX " then "CREATE INDEX CONCURRENTLY " ++ (named.drop 13).toString
  else named

private def fkConName (tbl col : String) : String := s!"qed_fk_{tbl}_{col}"
private def uqConName (tbl col : String) : String := s!"qed_uq_{tbl}_{col}"
private def nnConName (tbl col : String) : String := s!"qed_nn_{tbl}_{col}"

/-- Individual executable SQL step: `outsideTx = true` for `CONCURRENTLY` / `VALIDATE CONSTRAINT`. -/
structure SqlExecStep where
  label     : String
  sql       : String
  outsideTx : Bool := false
  useLockTo : Bool := true
deriving Inhabited

def SchemaOp.toSqlSteps (mode : MigrationMode) : SchemaOp → List SqlExecStep
  | .createExtension e =>
      [{ label := s!"create extension {e}", sql := s!"CREATE EXTENSION IF NOT EXISTS \"{e}\"", outsideTx := mode == .online, useLockTo := false }]
  | .createTable t =>
      [{ label := s!"create table {t.name.raw}", sql := t.renderCreateTable }]
  | .dropTable t =>
      [{ label := s!"drop table {t}", sql := s!"DROP TABLE IF EXISTS {quoteRawIdent t}" }]
  | .renameColumn t o n _ =>
      [{ label := s!"rename column {t}.{o} -> {n}", sql := s!"ALTER TABLE {quoteRawIdent t} RENAME COLUMN {quoteRawIdent o} TO {quoteRawIdent n}" }]
  | .addColumn t c def? =>
      [{ label := s!"add column {t.raw}.{c.name.raw}", sql := renderAddColSql t c def? }]
  | .dropColumn t c =>
      [{ label := s!"drop column {t}.{c}", sql := s!"ALTER TABLE {quoteRawIdent t} DROP COLUMN IF EXISTS {quoteRawIdent c}" }]
  | .alterColumnType t c _ toT =>
      [{ label := s!"alter type {t}.{c}", sql := s!"ALTER TABLE {quoteRawIdent t} ALTER COLUMN {quoteRawIdent c} TYPE {toT.render} USING ({quoteRawIdent c}::{toT.render})" }]
  | .setColumnNotNull t c =>
      match mode with
      | .atomic =>
          [{ label := s!"set not null {t}.{c}", sql := s!"ALTER TABLE {quoteRawIdent t} ALTER COLUMN {quoteRawIdent c} SET NOT NULL" }]
      | .online =>
          let cn := nnConName t c
          [{ label := s!"add not-null check {t}.{c} (NOT VALID)",
             sql := s!"DO $qed_nn$ BEGIN IF NOT EXISTS (SELECT 1 FROM pg_constraint WHERE conname = '{cn}' AND conrelid = '{quoteRawIdent t}'::regclass) THEN ALTER TABLE {quoteRawIdent t} ADD CONSTRAINT \"{cn}\" CHECK ({quoteRawIdent c} IS NOT NULL) NOT VALID; END IF; END $qed_nn$" },
           { label := s!"validate not-null check {t}.{c}",
             sql := s!"ALTER TABLE {quoteRawIdent t} VALIDATE CONSTRAINT \"{cn}\"", outsideTx := true, useLockTo := false },
           { label := s!"set not null {t}.{c}",
             sql := s!"ALTER TABLE {quoteRawIdent t} ALTER COLUMN {quoteRawIdent c} SET NOT NULL" },
           { label := s!"drop helper check {cn}",
             sql := s!"ALTER TABLE {quoteRawIdent t} DROP CONSTRAINT IF EXISTS \"{cn}\"" }]
  | .dropColumnNotNull t c =>
      [{ label := s!"drop not null {t}.{c}", sql := s!"ALTER TABLE {quoteRawIdent t} ALTER COLUMN {quoteRawIdent c} DROP NOT NULL" }]
  | .changePrimaryKey t oldPk newPk =>
      let newList := ", ".intercalate (newPk.map quoteRawIdent)
      [{ label := s!"change primary key on {t}",
         sql := s!"-- Primary key change on {quoteRawIdent t} ({", ".intercalate oldPk} -> {", ".intercalate newPk}); review before applying:\nALTER TABLE {quoteRawIdent t} DROP CONSTRAINT IF EXISTS \"{t}_pkey\", ADD PRIMARY KEY ({newList})" }]
  | .addUnique t c =>
      let cn := uqConName t c
      match mode with
      | .atomic =>
          [{ label := s!"add unique {t}.{c}",
             sql := s!"DO $qed_uq$ BEGIN IF NOT EXISTS (SELECT 1 FROM pg_constraint WHERE conname = '{cn}' AND conrelid = '{quoteRawIdent t}'::regclass) THEN ALTER TABLE {quoteRawIdent t} ADD CONSTRAINT \"{cn}\" UNIQUE ({quoteRawIdent c}); END IF; END $qed_uq$" }]
      | .online =>
          [{ label := s!"create unique index {cn} CONCURRENTLY",
             sql := s!"CREATE UNIQUE INDEX CONCURRENTLY IF NOT EXISTS \"{cn}\" ON {quoteRawIdent t} ({quoteRawIdent c})", outsideTx := true, useLockTo := false },
           { label := s!"attach unique constraint {cn}",
             sql := s!"DO $qed_uq$ BEGIN IF NOT EXISTS (SELECT 1 FROM pg_constraint WHERE conname = '{cn}' AND conrelid = '{quoteRawIdent t}'::regclass) THEN ALTER TABLE {quoteRawIdent t} ADD CONSTRAINT \"{cn}\" UNIQUE USING INDEX \"{cn}\"; END IF; END $qed_uq$" }]
  | .addForeignKey t c rt rc onDel =>
      let cn := fkConName t c
      let base := s!"DO $qed_fk$ BEGIN IF NOT EXISTS (SELECT 1 FROM pg_constraint WHERE conname = '{cn}' AND conrelid = '{quoteRawIdent t}'::regclass) THEN ALTER TABLE {quoteRawIdent t} ADD CONSTRAINT \"{cn}\" FOREIGN KEY ({quoteRawIdent c}) REFERENCES {quoteRawIdent rt}({quoteRawIdent rc}){onDel.render}{if mode == .online then " NOT VALID" else ""}; END IF; END $qed_fk$"
      if mode == .online then
        [{ label := s!"add FK {cn} (NOT VALID)", sql := base },
         { label := s!"validate FK {cn}", sql := s!"ALTER TABLE {quoteRawIdent t} VALIDATE CONSTRAINT \"{cn}\"", outsideTx := true, useLockTo := false }]
      else [{ label := s!"add FK {cn}", sql := base }]
  | .addCheck t cn expr =>
      let base := s!"DO $qed_chk$ BEGIN IF NOT EXISTS (SELECT 1 FROM pg_constraint WHERE conname = '{cn}' AND conrelid = '{quoteRawIdent t}'::regclass) THEN ALTER TABLE {quoteRawIdent t} ADD CONSTRAINT \"{cn}\" CHECK ({expr}){if mode == .online then " NOT VALID" else ""}; END IF; END $qed_chk$"
      if mode == .online then
        [{ label := s!"add CHECK {cn} (NOT VALID)", sql := base },
         { label := s!"validate CHECK {cn}", sql := s!"ALTER TABLE {quoteRawIdent t} VALIDATE CONSTRAINT \"{cn}\"", outsideTx := true, useLockTo := false }]
      else [{ label := s!"add CHECK {cn}", sql := base }]
  | .validateConstraint t cn =>
      [{ label := s!"validate constraint {cn}", sql := s!"ALTER TABLE {quoteRawIdent t} VALIDATE CONSTRAINT \"{cn}\"", outsideTx := mode == .online, useLockTo := false }]
  | .createIndex t n idx =>
      [{ label := s!"create index {n}", sql := renderCreateIdxSql t n idx (mode == .online), outsideTx := mode == .online, useLockTo := false }]
  | .rebuildInvalidIdx t n idx =>
      [{ label := s!"drop invalid index {n}",
         sql := s!"DROP INDEX {if mode == .online then "CONCURRENTLY " else ""}IF EXISTS \"{n}\"", outsideTx := mode == .online, useLockTo := false },
       { label := s!"recreate index {n}",
         sql := renderCreateIdxSql t n idx (mode == .online), outsideTx := mode == .online, useLockTo := false }]
  | .dropIndex _ n =>
      [{ label := s!"drop index {n}",
         sql := s!"DROP INDEX {if mode == .online then "CONCURRENTLY " else ""}IF EXISTS \"{n}\"", outsideTx := mode == .online, useLockTo := false }]
  | .runBackfill b =>
      [{ label := s!"backfill {b.table}", sql := s!"-- parameterized backfill on {quoteRawIdent b.table}: {b.sql}" }]
  | .syncRls t =>
      t.renderPostgresRls.map fun s => { label := s!"sync RLS {t.name.raw}", sql := s }

def MigrationPlan.renderSql (plan : MigrationPlan) (mode : MigrationMode)
    (lockTimeoutMs : Nat := 5000) (stmtTimeoutMs : Nat := 0) : String :=
  if plan.ops.isEmpty then s!"-- Database `{plan.dbName}` is up to date (hash {plan.targetHash}). No SQL to execute.\n"
  else
    let hdr := [
      s!"-- Qed Migration Plan for `{plan.dbName}` (mode: {mode.toString}, target hash: {plan.targetHash})",
      s!"-- Operations: {plan.ops.length}, destructive: {plan.hasDestructive}, breaking: {plan.hasBreaking}"]
    let timeoutLines :=
      (if lockTimeoutMs > 0 then [s!"SET lock_timeout = '{lockTimeoutMs}ms';"] else []) ++
      (if stmtTimeoutMs > 0 then [s!"SET statement_timeout = '{stmtTimeoutMs}ms';"] else [])
    let steps := plan.ops.flatMap (·.toSqlSteps mode)
    let body := match mode with
      | .atomic =>
          ["BEGIN;"] ++ timeoutLines ++ (steps.map fun st => s!"-- {st.label}\n{st.sql};") ++ ["COMMIT;"]
      | .online =>
          timeoutLines ++ (steps.map fun st =>
            let tag := if st.outsideTx then " [outside tx]" else ""
            s!"-- {st.label}{tag}\n{st.sql};")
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

/-! ### 7. Pure Verified Proofs -/

theorem parseRenameSpec_safe {raw : String} {r : RenameSpec} (h : parseRenameSpec raw = .ok r) :
    isSafeSqlIdent r.table = true ∧ isSafeSqlIdent r.oldCol = true ∧ isSafeSqlIdent r.newCol = true := by
  unfold parseRenameSpec at h
  rcases h1 : raw.splitOn "=" with _ | ⟨lhs, _ | ⟨rhs, _ | _⟩⟩ <;> simp only [h1] at h <;> try cases h
  rcases h2 : lhs.splitOn "." with _ | ⟨tbl, _ | ⟨oldCol, _ | _⟩⟩ <;> simp only [h2] at h <;> try cases h
  dsimp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
  split at h; · cases h
  split at h; · cases h
  split at h; · cases h
  split at h; · cases h
  cases h
  refine ⟨?_, ?_, ?_⟩ <;> (rename_i h1 h2 h3 _; simp only [Bool.not_eq_true'] at h1 h2 h3; first | (cases h : isSafeSqlIdent (Str.trim tbl) <;> simp_all) | (cases h : isSafeSqlIdent (Str.trim oldCol) <;> simp_all) | (cases h : isSafeSqlIdent (Str.trim rhs) <;> simp_all))

theorem planMigration_no_destructive_implies (live : LiveDbCatalog) (target : DbSchemaSnap) (renames : List RenameSpec)
    (h : (planMigration live target renames).hasDestructive = false) :
    ∀ op ∈ (planMigration live target renames).ops, op.isDestructive = false := fun op hop =>
  Bool.eq_false_iff.2 (List.any_eq_false.mp h op hop)

theorem planMigration_no_breaking_implies (live : LiveDbCatalog) (target : DbSchemaSnap) (renames : List RenameSpec)
    (h : (planMigration live target renames).hasBreaking = false) :
    ∀ op ∈ (planMigration live target renames).ops, op.isBreaking = false := fun op hop =>
  Bool.eq_false_iff.2 (List.any_eq_false.mp h op hop)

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

end Qed.Server.Db.Migrate
