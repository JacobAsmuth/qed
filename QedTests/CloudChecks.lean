module
prelude
public import Qed
public import Qed.Cloud.Protocol
public import Qed.Cloud.Proofs
import QedTests.CheckHelper

@[expose] public section
open Qed Qed.Cloud

namespace CloudChecks
auth ManagedAuth:
  managed [google, github, email]
  session ttl 2h
  claims:
    email : String = ""
    role  : String = "member"
database NotesDb:
  managed postgres
  table notes:
    id      : Nat    primary_key
    ownerId : String immutable where 1 <= ownerId.length <= 64
    body    : String           where 1 <= body.length <= 500
    policy read, write requires some(row.ownerId) == ctx.userId
database EphemeralPreviewDb:
  managed postgres:
    preview ephemeral
    dev local "custom_dev"
  table items:
    id   : Nat    primary_key
    name : String where 1 <= name.length <= 100
database SplitPreviewDb:
  postgres secret("DATABASE_URL")
  preview  postgres secret("PREVIEW_DB_URL")
  table t:
    id : Nat primary_key
server NotesApi:
  use auth : ManagedAuth
  use db   : NotesDb
  rpc ok() -> Bool: return true
server SplitPreviewSrv:
  use db : SplitPreviewDb
  rpc ok() -> Bool: return true
component NotesShell:
  session user
  state status = "ready"
  view: <main><h1>Notes</h1><p>{status}</p></main>
fullstack NotesApp:
  server NotesApi
  client NotesShell
  title "Notes App"
/-- Documented Cloud Run deployment specification. -/
deploy NotesDeploy:
  app     NotesApp
  regions [us_central1, europe_west1]
  domain  "notes.example.com"
  compute performance
  timeout 5m
  preview:
    on_pr      true
    subdomain  "preview"
    protection team_only
    ttl        7d
  invariant privatePreview:  preview.protection == team_only and preview.protection != .pub
  invariant hasProdDomain:   domain.isSome and preview.subdomain.isSome
  invariant includesCentral: us_central1 in regions
  invariant perfTier:        compute == performance
  invariant timeoutFiveMin:  timeout == some(5m)
  invariant ttlAtMostWeek:   preview.ttl <= 7d
    prove:
      decide
deploy MinimalDeploy:
  app     NotesApp
  regions [europe_west1, europe_west4]
  domain  "eu.notes.example.com"
  invariant euResidency: all r in regions: r.inEu
deploy StaticShellDeploy:
  app     NotesShell
  regions [us_central1]
  domain  "static.notes.example.com"
server StatefulApi:
  state count : Nat = 0
  invariant nonNeg: count >= 0
  rpc inc() -> Nat: count += 1; return count
deploy StatefulDeploy:
  app     StatefulApi
  regions [us_central1]
server CronApi:
  every 60 s cleanup: pass
  rpc ok() -> Bool: return true
deploy CronDeploy:
  app CronApi
def multiEnvManifest : Qed.Deploy.DeployManifest := {
  version := 1, auth? := some ManagedAuth.config, databases := [{
    shortName := "ByoDb", secrets := ["PROD_DB_URL", "STAGING_DB_URL", "PREVIEW_DB_URL"],
    envSpecs := { dev := .localPostgres "byodb_dev", preview := .byoPostgres { envVar := "PREVIEW_DB_URL", scope := .pinned .preview },
                  staging := .byoPostgres { envVar := "STAGING_DB_URL", scope := .pinned .staging }, prod := .byoPostgres { envVar := "PROD_DB_URL", scope := .pinned .prod } } }] }

/-! ## 3. Negative Elaborator Guard Tests -/
bad_deploy "`deploy BadStatefulMultiRegion`: server `StatefulApi` uses in-memory `state`, which can only run in a single region" BadStatefulMultiRegion StatefulApi : regions [us_central1, europe_west1]
bad_deploy "`deploy BadTimeout`: `timeout` (7201s) must be between 1s and 3600s" BadTimeout NotesApp : timeout 7201s
bad_deploy "`deploy BadDomain`: invalid RFC 1123 production `domain` `https://notes.example.com`" BadDomain NotesApp : domain "https://notes.example.com"
bad_deploy "`deploy BadOverlap`: preview host `*.example.com` overlaps production domain `notes.example.com`" BadOverlap NotesApp : domain "notes.example.com" ||
  preview:
    domain "*.example.com"
bad_deploy "`deploy BadPublicPreview`: `auth ManagedAuth` uses `managed` auth" BadPublicPreview NotesApp :
  preview:
    protection public
database BadLocalDb:
  local "prod_ephemeral"
  table t:
    id : Nat primary_key
server BadLocalSrv:
  use db : BadLocalDb
  rpc ping() -> Bool: return true
bad_deploy "`deploy BadLocal`: database `BadLocalDb` uses ephemeral local PostgreSQL in `prod`" BadLocal BadLocalSrv
server LoopbackEnvSrv:
  let apiUrl = env("API_URL", "http://localhost:9000")
  rpc ping() -> String: return apiUrl
bad_deploy "`deploy BadLoopbackEnv`: server `LoopbackEnvSrv` `env apiUrl` (`API_URL`) has a loopback default (`http://localhost:9000`)" BadLoopbackEnv LoopbackEnvSrv
expect_err "cannot combine `managed [...]` with explicit OIDC clauses in `auth BadMixedAuth`" in
auth BadMixedAuth:
  managed [google]
  issuer env("X", "http://127.0.0.1:8001")
bad_db_raw "cannot combine a default endpoint with `prod` in `database BadDefaultProdDb`" BadDefaultProdDb : postgres secret("DEFAULT_URL") || prod postgres secret("PROD_URL") ||
  table t:
    id : Nat primary_key
bad_db_raw "cannot override `prod` inside `managed postgres:` in `database BadManagedProdDb`" BadManagedProdDb :
  managed postgres:
    prod local "bad_prod"
  || table t:
      id : Nat primary_key
bad_deploy "Invariant `BadInv.wrongTier` failed" BadInv NotesApp : compute standard || invariant wrongTier: compute == xlarge
bad_deploy "Unknown identifier `bogus_field`" BadInvField NotesApp : invariant badField: bogus_field == none
bad_deploy "`timeout` requires whole seconds (got `500ms`)" BadSubSecTimeout NotesApp : timeout 500ms
schema CloudLogBundle:
  metaJson: Json
  logs: Qed.Cloud.Protocol.RuntimeLogView[]
example : Repr Qed.Cloud.Protocol.RuntimeLogView := inferInstance
example : Repr (Array Qed.Cloud.Protocol.RuntimeLogView) := inferInstance
example : Repr CloudLogBundle := inferInstance

deploy SpacedUnitDeploy:
  app NotesApp
  timeout 5 m
  preview:
    on_pr true
    ttl 7 d
check_decls [SpacedUnitDeploy.spec_valid]
end CloudChecks

end
