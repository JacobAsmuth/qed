import Qed.Base64
import Qed.Server.Core
import Qed.Server.Db.Core

namespace Qed.Server.Db

/-! ## Generic Zero-Trust Proof-Checked Database Operations -/

private def decodeRowErr {Row : Type} (decode : DbRow → Except String Row) (r : DbRow) : Except ApiError Row :=
  (decode r).mapError fun e => ApiError.internal s!"database row decode failed: {e}"

def decodeOptJoinSlice {Row : Type} (decode : DbRow → Except String Row) (slice : DbRow) : Except String (Option Row) :=
  if slice.all (· == .null) then .ok none else (decode slice).map some

private def decodeCheckedArrLoop {Row : Type} (decode : DbRow → Except String Row) (check : Row → Bool)
    (errMsg : String) (rows : Array DbRow) (idx : Nat) (acc : Array Row) : Nat → Except ApiError (Array Row)
  | 0 => .ok acc
  | rem + 1 =>
      if h : idx < rows.size then
        match decode rows[idx] with
        | .error e => .error (ApiError.internal s!"database row decode failed: {e}")
        | .ok row =>
            if check row then decodeCheckedArrLoop decode check errMsg rows (idx + 1) (acc.push row) rem
            else .error (ApiError.internal errMsg)
      else .ok acc

private theorem decodeCheckedArrLoop_sound {Row : Type} (decode : DbRow → Except String Row)
    (check : Row → Bool) (errMsg : String) (rows : Array DbRow) :
    ∀ (rem idx : Nat) (acc out : Array Row),
      (∀ r ∈ acc.toList, check r = true) →
      decodeCheckedArrLoop decode check errMsg rows idx acc rem = .ok out →
      ∀ r ∈ out.toList, check r = true
  | 0, _, _, _, hacc, h => by cases h; exact hacc
  | rem + 1, idx, acc, out, hacc, h => by
      unfold decodeCheckedArrLoop at h
      split at h
      · cases hd : decode rows[idx] with
        | error _ => rw [hd] at h; cases h
        | ok row =>
            rw [hd] at h
            cases hc : check row with
            | false => simp only [hc, Bool.false_eq_true, ↓reduceIte] at h; cases h
            | true =>
                simp only [hc, ↓reduceIte] at h
                exact decodeCheckedArrLoop_sound decode check errMsg rows rem (idx + 1) (acc.push row) out
                  (fun r hr => by
                    rw [Array.toList_push, List.mem_append, List.mem_singleton] at hr
                    exact hr.elim (hacc r) (· ▸ hc)) h
      · cases h; exact hacc

private def decodeFirstCell {α β : Type} [FromSql α] (wrap : α → β) (nullAs : Option β) (emptyVal : β) (label : String) (dbRes : DbResult) : Except ApiError β :=
  match dbRes.rows[0]?.bind (·[0]?) with
  | none => .ok emptyVal
  | some v => match nullAs, v with
      | some d, .null => .ok d
      | _, _ => ((FromSql.fromSql (α := α) v).map wrap).mapError fun e => ApiError.internal s!"database {label} decode failed: {e}"

@[inline, specialize]
def execDbMaybeTx {m : Type → Type} [MonadServer m] (cfg : DbConfig) (q : SqlQuery) (txId? : Option UInt64 := none)
    (auth : AuthToken := AuthToken.anonymous) : m (Except ApiError DbResult) :=
  match txId? with | some tid => MonadServer.dbTxExec cfg tid q | none => MonadServer.dbExec cfg q auth

/-! ## Transparent AES-256-GCM Encryption & Decryption for `encrypted(...)` Columns -/

section DbEnc
variable {m : Type → Type} [Monad m] [MonadServer m]

@[noinline, nospecialize]
private def dbEncryptVal (spec : EncColSpec) : SqlVal → m (Except ApiError SqlVal)
  | .null => pure (.ok .null)
  | .text s => (·.map fun ct => .text (Qed.Base64.encode ct)) <$> MonadServer.aeadEncrypt spec.keyEnv spec.fallback? spec.aad s.toUTF8
  | .bytes bs => (·.map fun ct => .text (Qed.Base64.encode ct)) <$> MonadServer.aeadEncrypt spec.keyEnv spec.fallback? spec.aad bs
  | _ => pure (.error (ApiError.internal "encrypted database column expects TEXT, BLOB, or NULL"))

@[noinline, nospecialize]
private def dbDecryptTryPrev (aad : ByteArray) (raw : ByteArray) (origErr : ApiError) :
    List (String × Option String) → m (Except ApiError ByteArray)
  | [] => pure (.error origErr)
  | (kEnv, fb?) :: rest =>
      MonadServer.readEnv kEnv >>= fun envOpt =>
        let hasKey := envOpt.any (!·.isEmpty) || fb?.any (!·.isEmpty)
        if !hasKey then dbDecryptTryPrev aad raw origErr rest
        else MonadServer.aeadDecrypt kEnv fb? aad raw >>= fun
          | .ok pt => pure (.ok pt)
          | .error _ => dbDecryptTryPrev aad raw origErr rest

private def finishDecryptVal (isBytes : Bool) (res : Except ApiError ByteArray) : Except ApiError SqlVal :=
  res.bind fun pt =>
    if isBytes then .ok (.bytes pt)
    else match String.fromUTF8? pt with
      | some s => .ok (.text s)
      | none => .error (ApiError.internal "decrypted database column is not valid UTF-8")

@[noinline, nospecialize]
private def dbDecryptVal (spec : EncColSpec) : SqlVal → m (Except ApiError SqlVal)
  | .null => pure (.ok .null)
  | .text b64 =>
      match Qed.Base64.decode b64 with
      | .error e => pure (.error (ApiError.internal s!"encrypted column base64 decode failed: {e}"))
      | .ok raw =>
          MonadServer.aeadDecrypt spec.keyEnv spec.fallback? spec.aad raw >>= fun
            | .ok pt => pure (finishDecryptVal spec.isBytes (.ok pt))
            | .error err =>
                if spec.prevKeys.isEmpty || Qed.Str.containsBytes err.message "missing required encryption key" then
                  pure (.error err)
                else finishDecryptVal spec.isBytes <$> dbDecryptTryPrev spec.aad raw err spec.prevKeys
  | _ => pure (.error (ApiError.internal "encrypted database column stored value must be TEXT or NULL"))

@[noinline, nospecialize]
private def mapExceptList {α β : Type} (f : α → m (Except ApiError β)) : List α → m (Except ApiError (List β))
  | [] => pure (.ok [])
  | x :: xs => f x >>= fun | .error e => pure (.error e) | .ok y => (·.map (y :: ·)) <$> mapExceptList f xs

@[noinline, nospecialize]
private def dbEncryptRowVals : List (Option EncColSpec) → List SqlVal → m (Except ApiError (List SqlVal))
  | [], vs => pure (.ok vs)
  | _, [] => pure (.ok [])
  | none :: ss, v :: vs => (·.map (v :: ·)) <$> dbEncryptRowVals ss vs
  | some spec :: ss, v :: vs =>
      dbEncryptVal spec v >>= fun
      | .error e => pure (.error e)
      | .ok ev => (·.map (ev :: ·)) <$> dbEncryptRowVals ss vs

@[noinline, nospecialize]
def dbEncryptQuery (encWrite : List (String × EncColSpec)) (q : SqlQuery) : m (Except ApiError SqlQuery) :=
  let encCols (cols : List (SqlIdent × SqlVal)) := mapExceptList (fun (c, v) =>
    match encWrite.lookup c.raw with | some spec => (·.map (c, ·)) <$> dbEncryptVal spec v | none => pure (.ok (c, v))) cols
  if encWrite.isEmpty then pure (.ok q)
  else match q with
    | .insert tbl cols ret g? tys => (·.map fun cs => .insert tbl cs ret g? tys) <$> encCols cols
    | .insertOrIgnore tbl cols cc ret g? tys => (·.map fun cs => .insertOrIgnore tbl cs cc ret g? tys) <$> encCols cols
    | .insertMany tbl colNames rows cc ign ret g? tys =>
        let specs := colNames.map fun c => encWrite.lookup c.raw
        (·.map fun rs => .insertMany tbl colNames rs cc ign ret g? tys) <$> mapExceptList (dbEncryptRowVals specs) rows
    | .upsert tbl cols cc uc cw ret => (·.map fun cs => .upsert tbl cs cc uc cw ret) <$> encCols cols
    | .update tbl sets w ret =>
        (·.map fun ss => .update tbl ss w ret) <$> mapExceptList (fun (c, e) =>
          match encWrite.lookup c.raw, e with
          | some spec, .param v => (·.map fun ev => (c, .param ev)) <$> dbEncryptVal spec v
          | some _, _ => pure (.error (ApiError.internal s!"cannot encrypt non-parameter SQL expression for column `{c.raw}`"))
          | none, _ => pure (.ok (c, e))) sets
    | _ => pure (.ok q)

@[noinline, nospecialize]
private def dbDecryptRow : List (Nat × EncColSpec) → DbRow → m (Except ApiError DbRow)
  | [], row => pure (.ok row)
  | (idx, spec) :: rest, row =>
      if h : idx < row.size then
        dbDecryptVal spec row[idx] >>= fun | .error e => pure (.error e) | .ok dv => dbDecryptRow rest (row.set idx dv h)
      else pure (.error (ApiError.internal s!"encrypted column index {idx} out of bounds"))

@[noinline, nospecialize]
def dbDecryptResult (encRead : List (Nat × EncColSpec)) (res : DbResult) : m (Except ApiError DbResult) :=
  if encRead.isEmpty then pure (.ok res)
  else (·.map fun rs => { res with rows := rs.toArray }) <$> mapExceptList (dbDecryptRow encRead) res.rows.toList

end DbEnc

private abbrev dbArrPost {Row : Type} (P : Row → Prop) : Except ApiError (Array Row) → Prop
  | .ok rows => ∀ r ∈ rows.toList, P r | .error _ => True

private def decodeCheckedArr {Row : Type} (decode : DbRow → Except String Row) (check : Row → Bool) (errMsg : String) (dbRes : DbResult) : Except ApiError (Array Row) :=
  decodeCheckedArrLoop decode check errMsg dbRes.rows 0 (Array.mkEmpty dbRes.rows.size) dbRes.rows.size

def decodeRowsArr {Row : Type} (decode : DbRow → Except String Row) (dbRes : DbResult) : Except ApiError (Array Row) :=
  decodeCheckedArr decode (fun _ => true) "" dbRes

private def decodeCheckedOne {Row : Type} (decode : DbRow → Except String Row) (check : Row → Bool) (errMsg : String) (dbRes : DbResult) : Except ApiError (Option Row) :=
  match dbRes.rows[0]? with
  | none => .ok none
  | some raw =>
      match decodeRowErr decode raw with
      | .error e => .error e
      | .ok row => if check row then .ok (some row) else .error (ApiError.internal errMsg)

private theorem decodeCheckedArr_post {Row : Type} (decode : DbRow → Except String Row) (check : Row → Bool) (errMsg : String)
    {P : Row → Prop} (hP : ∀ r, check r = true → P r) (dbRes : DbResult) : dbArrPost P (decodeCheckedArr decode check errMsg dbRes) := by
  unfold dbArrPost decodeCheckedArr
  cases hd : decodeCheckedArrLoop decode check errMsg dbRes.rows 0 (Array.mkEmpty dbRes.rows.size) dbRes.rows.size with
  | error _ => trivial
  | ok out =>
      exact fun r hr => hP r (decodeCheckedArrLoop_sound decode check errMsg dbRes.rows dbRes.rows.size 0 _ out (fun _ hm => by simp at hm) hd r hr)

private theorem decodeCheckedOne_post {Row : Type} (decode : DbRow → Except String Row) (check : Row → Bool) (errMsg : String)
    {P : Row → Prop} (hP : ∀ r, check r = true → P r) (dbRes : DbResult) :
    srvEnsPostOpt P (decodeCheckedOne decode check errMsg dbRes) := by
  unfold srvEnsPostOpt decodeCheckedOne
  cases dbRes.rows[0]? with
  | none => trivial
  | some raw =>
      dsimp only
      cases decodeRowErr decode raw with
      | error _ => trivial
      | ok row =>
          dsimp only
          cases hc : check row with
          | false => simp only [Bool.false_eq_true, ↓reduceIte]
          | true => simp only [↓reduceIte]; exact hP row hc

@[noinline, nospecialize]
def dbRunChecked {α : Type} {P : Prop} {Q : Except ApiError α → Prop} {m : Type → Type} [Monad m] [MonadServer m]
    (cfg : DbConfig) (q : SqlQuery) (txId? : Option UInt64) (post : DbResult → Except ApiError α)
    (_hPost : ∀ r, Q (post r)) (_hErr : ∀ e, Q (.error e)) (_pf : P)
    (encWrite : List (String × EncColSpec) := []) (encRead : List (Nat × EncColSpec) := [])
    (auth : AuthToken := AuthToken.anonymous) : m (Except ApiError α) :=
  let runExec (q' : SqlQuery) : m (Except ApiError α) :=
    execDbMaybeTx cfg q' txId? auth >>= fun
    | .error e => pure (.error e)
    | .ok rawRes =>
        if encRead.isEmpty then pure (post rawRes)
        else dbDecryptResult encRead rawRes >>= fun
          | .error e => pure (.error e)
          | .ok decRes => pure (post decRes)
  if encWrite.isEmpty then runExec q
  else dbEncryptQuery encWrite q >>= fun
    | .error e => pure (.error e)
    | .ok q' => runExec q'

abbrev dbRun {α : Type} {P : Prop} {m : Type → Type} [Monad m] [MonadServer m]
    (cfg : DbConfig) (q : SqlQuery) (txId? : Option UInt64) (post : DbResult → Except ApiError α) (pf : P)
    (auth : AuthToken := AuthToken.anonymous) : m (Except ApiError α) :=
  dbRunChecked (Q := fun _ => True) cfg q txId? post (fun _ => trivial) (fun _ => trivial) pf [] [] auth

private def chunkListAux {α : Type} (n : Nat) : List α → Nat → List (List α)
  | [], _ => []
  | _, 0 => []
  | xs, fuel + 1 => xs.take n :: chunkListAux n (xs.drop n) fuel

private def chunkList {α : Type} (n : Nat) (xs : List α) : List (List α) :=
  chunkListAux (max 1 n) xs xs.length

private theorem mem_chunkListAux {α : Type} (n : Nat) :
    ∀ (xs : List α) (fuel : Nat) (ch : List α), ch ∈ chunkListAux n xs fuel → ∀ r ∈ ch, r ∈ xs
  | [], _, _, h => by simp [chunkListAux] at h
  | _ :: _, 0, _, h => by simp [chunkListAux] at h
  | x :: xs, fuel + 1, ch, h => by
      simp only [chunkListAux, List.mem_cons] at h
      rcases h with rfl | htl
      · exact fun r hr => List.mem_of_mem_take hr
      · exact fun r hr => List.mem_of_mem_drop (mem_chunkListAux n ((x :: xs).drop n) fuel ch htl r hr)

private theorem mem_chunkList {α : Type} (n : Nat) (xs : List α) {ch : List α} (hch : ch ∈ chunkList n xs)
    {r : α} (hr : r ∈ ch) : r ∈ xs :=
  mem_chunkListAux _ xs xs.length ch hch r hr

private def dbInsertManyChunkPost {Row : Type} (ch : List Row) (ignoreConflicts hasGuard : Bool)
    (decode : DbRow → Except String Row) (rowInvBool : Row → Bool) (dbRes : DbResult) : Except ApiError (List Row) :=
  if ignoreConflicts then
    (decodeCheckedArr decode rowInvBool "inserted database row violated verified table invariant" dbRes).map Array.toList
  else if hasGuard && dbRes.rows.size != ch.length then
    .error (ApiError.forbidden "insertMany rejected by policy")
  else
    .ok ch

private theorem dbInsertManyChunkPost_spec {Row : Type} {RowInv : Row → Prop} (ch : List Row)
    (ignoreConflicts hasGuard : Bool) (decode : DbRow → Except String Row) (rowInvBool : Row → Bool)
    (hInvSound : ∀ r, rowInvBool r = true → RowInv r) (hCh : ∀ r ∈ ch, RowInv r) (dbRes : DbResult) :
    ∀ out, dbInsertManyChunkPost ch ignoreConflicts hasGuard decode rowInvBool dbRes = .ok out → ∀ r ∈ out, RowInv r := by
  unfold dbInsertManyChunkPost
  split
  · intro out h
    have hp := decodeCheckedArr_post decode rowInvBool "inserted database row violated verified table invariant" hInvSound dbRes
    dsimp only [Except.map] at h
    cases hd : decodeCheckedArr decode rowInvBool "inserted database row violated verified table invariant" dbRes with
    | error _ => rw [hd] at h; cases h
    | ok arr => rw [hd] at h hp; cases h; exact hp
  · split
    · intro _ h; cases h
    · intro out h r hr; cases h; exact hCh r hr

@[noinline, nospecialize]
private def dbInsertManyChunks {Row : Type} {m : Type → Type} [Monad m] [MonadServer m]
    (cfg : DbConfig) (tbl : SqlIdent) (colNames : List SqlIdent) (encodeRow : Row → List SqlVal)
    (conflictCols : List SqlIdent) (ignoreConflicts : Bool) (guard? : Option SqlExpr) (colTypes : List SqlColType)
    (decode : DbRow → Except String Row) (rowInvBool : Row → Bool)
    (txId? : Option UInt64) (encWrite : List (String × EncColSpec)) (encRead : List (Nat × EncColSpec))
    (auth : AuthToken) : List (List Row) → m (Except ApiError (List Row))
  | [] => pure (.ok [])
  | ch :: rest =>
      let ret := if ignoreConflicts then colNames else if guard?.isSome then colNames.take 1 else []
      let q := SqlQuery.insertMany tbl colNames (ch.map encodeRow) conflictCols ignoreConflicts ret guard? colTypes
      let decRead := if ignoreConflicts then encRead else []
      dbEncryptQuery encWrite q >>= fun
      | .error e => pure (.error e)
      | .ok q' =>
          execDbMaybeTx cfg q' txId? auth >>= fun
          | .error e => pure (.error e)
          | .ok rawRes =>
              dbDecryptResult decRead rawRes >>= fun
              | .error e => pure (.error e)
              | .ok decRes =>
                  match dbInsertManyChunkPost ch ignoreConflicts guard?.isSome decode rowInvBool decRes with
                  | .error e => pure (.error e)
                  | .ok outCh =>
                      dbInsertManyChunks cfg tbl colNames encodeRow conflictCols ignoreConflicts guard? colTypes
                        decode rowInvBool txId? encWrite encRead auth rest >>= fun
                      | .error e => pure (.error e)
                      | .ok outRest => pure (.ok (outCh ++ outRest))

@[noinline, nospecialize]
def dbInsertMany {Row : Type} {P : Prop} {m : Type → Type} [Monad m] [MonadServer m]
    (cfg : DbConfig) (tbl : SqlIdent) (colNames : List SqlIdent) (encodeRow : Row → List SqlVal)
    (conflictCols : List SqlIdent) (ignoreConflicts : Bool) (guard? : Option SqlExpr) (colTypes : List SqlColType)
    (rows : Array Row) (decode : DbRow → Except String Row)
    (RowInv : Row → Prop) (rowInvBool : Row → Bool) (_hInvSound : ∀ r, rowInvBool r = true → RowInv r)
    (_hInv : ∀ r ∈ rows, RowInv r) (_hPolicy : P)
    (txId? : Option UInt64 := none) (encWrite : List (String × EncColSpec) := [])
    (encRead : List (Nat × EncColSpec) := []) (auth : AuthToken := AuthToken.anonymous) :
    m (Except ApiError (Array Row)) :=
  if rows.isEmpty then pure (.ok #[])
  else
    let chunkSize := max 1 (32000 / max 1 colNames.length)
    let chunks := chunkList chunkSize rows.toList
    let runChunks (tid? : Option UInt64) :=
      (·.map List.toArray) <$> dbInsertManyChunks cfg tbl colNames encodeRow conflictCols ignoreConflicts guard? colTypes
        decode rowInvBool tid? encWrite encRead auth chunks
    let needsTx := txId?.isNone && (chunks.length > 1 || (guard?.isSome && !ignoreConflicts))
    if !needsTx then runChunks txId?
    else MonadServer.dbTxBegin cfg auth >>= fun
      | .error e => pure (.error e)
      | .ok tid =>
          runChunks (some tid) >>= fun
          | .error e => MonadServer.dbTxRollback cfg tid >>= fun _ => pure (.error e)
          | .ok out =>
              MonadServer.dbTxCommit cfg tid >>= fun
              | .ok () => pure (.ok out)
              | .error e => MonadServer.dbTxRollback cfg tid >>= fun _ => pure (.error e)

@[reducible] def dbExecEff (cfg : DbConfig) (q : SqlQuery) (txId? : Option UInt64)
    (auth : AuthToken := AuthToken.anonymous) : ServerEffect :=
  match txId? with | some tid => .dbTxExec cfg tid q | none => .dbExec cfg q auth

section ProgEff
variable {σ : Type} {Inv : σ → Prop} {A : Prop} {Step : σ → σ → Prop} {EffOk : ServerEffect → Prop}

private theorem progEffSpec_map {α β : Type} {Q : α → Prop} {Post : β → Prop} {p : ThreadProg σ α}
    (f : α → β) (hp : ProgEffSpec Inv A Step EffOk Q p) (hf : ∀ a, Q a → Post (f a)) : ProgEffSpec Inv A Step EffOk Post (f <$> p) :=
  hp.bind fun a ha => .pure (f a) (hf a ha)
private theorem progEffSpec_map_triv {α β : Type} (f : α → β) {p : ThreadProg σ α} (hp : ProgEffSpec Inv A Step EffOk (fun _ => True) p) :
    ProgEffSpec Inv A Step EffOk (fun _ => True) (f <$> p) := progEffSpec_map f hp fun _ _ => trivial
private theorem progEffSpec_bind_triv {α β : Type} {p : ThreadProg σ α} {k : α → ThreadProg σ β}
    (hp : ProgEffSpec Inv A Step EffOk (fun _ => True) p) (hk : ∀ a, ProgEffSpec Inv A Step EffOk (fun _ => True) (k a)) :
    ProgEffSpec Inv A Step EffOk (fun _ => True) (p >>= k) := hp.bind fun a _ => hk a

private theorem progEffSpec_mapExceptList {α β : Type} (f : α → ThreadProg σ (Except ApiError β))
    (hf : ∀ x, ProgEffSpec Inv A Step EffOk (fun _ => True) (f x)) : ∀ xs : List α, ProgEffSpec Inv A Step EffOk (fun _ => True) (mapExceptList f xs)
  | [] => .pure _ trivial
  | x :: xs => progEffSpec_bind_triv (hf x) fun | .error _ => .pure _ trivial | .ok _ => progEffSpec_map_triv _ (progEffSpec_mapExceptList f hf xs)

private theorem progEffSpec_dbEncryptVal (hEnc : ∀ k f a p, EffOk (.aeadEncrypt k f a p)) (spec : EncColSpec) (v : SqlVal) :
    ProgEffSpec Inv A Step EffOk (fun _ => True) (dbEncryptVal (m := ThreadProg σ) spec v) := by
  cases v with
  | text s => exact progEffSpec_map_triv _ (.io (.aeadEncrypt spec.keyEnv spec.fallback? spec.aad s.toUTF8) _ (hEnc _ _ _ _) fun _ => .pure _ trivial)
  | bytes bs => exact progEffSpec_map_triv _ (.io (.aeadEncrypt spec.keyEnv spec.fallback? spec.aad bs) _ (hEnc _ _ _ _) fun _ => .pure _ trivial)
  | _ => exact .pure _ trivial

private theorem progEffSpec_dbEncryptRowVals (hEnc : ∀ k f a p, EffOk (.aeadEncrypt k f a p)) :
    ∀ (ss : List (Option EncColSpec)) (vs : List SqlVal),
      ProgEffSpec Inv A Step EffOk (fun _ => True) (dbEncryptRowVals (m := ThreadProg σ) ss vs)
  | [], _ => .pure _ trivial
  | _ :: _, [] => .pure _ trivial
  | none :: ss, _ :: vs => progEffSpec_map_triv _ (progEffSpec_dbEncryptRowVals hEnc ss vs)
  | some spec :: ss, v :: vs =>
      progEffSpec_bind_triv (progEffSpec_dbEncryptVal hEnc spec v) fun
        | .error _ => .pure _ trivial
        | .ok _ => progEffSpec_map_triv _ (progEffSpec_dbEncryptRowVals hEnc ss vs)

private theorem progEffSpec_dbEncryptQuery (encWrite : List (String × EncColSpec)) (q : SqlQuery)
    (hEnc : encWrite = [] ∨ q.isWrite = false ∨ ∀ k f a p, EffOk (.aeadEncrypt k f a p)) :
    ProgEffSpec Inv A Step EffOk (fun r => ∀ q', r = .ok q' → q'.isWrite = q.isWrite) (dbEncryptQuery (m := ThreadProg σ) encWrite q) := by
  unfold dbEncryptQuery; split
  · exact .pure _ fun q' h => by cases h; rfl
  · rename_i hne
    have getE (hw : q.isWrite = true) : ∀ k f a p, EffOk (.aeadEncrypt k f a p) :=
      hEnc.elim (fun he => absurd (he ▸ rfl) hne) fun h => h.elim (fun hf => by rw [hw] at hf; cases hf) id
    cases q with
    | insert _ cols _ _ _ | insertOrIgnore _ cols _ _ _ _ | upsert _ cols _ _ _ _ =>
        exact progEffSpec_map _ (progEffSpec_mapExceptList _ (fun (c, v) => by
          dsimp only; cases encWrite.lookup c.raw with
          | none => exact .pure _ trivial | some spec => exact progEffSpec_map_triv _ (progEffSpec_dbEncryptVal (getE rfl) spec v)) cols)
          (fun r _ q' hq => by cases r <;> cases hq <;> rfl)
    | insertMany _ colNames rows _ _ _ _ _ =>
        exact progEffSpec_map _ (progEffSpec_mapExceptList _ (progEffSpec_dbEncryptRowVals (getE rfl) _) rows)
          (fun r _ q' hq => by cases r <;> cases hq <;> rfl)
    | update _ sets _ _ =>
        exact progEffSpec_map _ (progEffSpec_mapExceptList _ (fun (c, e) => by
          dsimp only; cases encWrite.lookup c.raw with
          | none => exact .pure _ trivial
          | some spec => cases e <;> first | exact .pure _ trivial | exact progEffSpec_map_triv _ (progEffSpec_dbEncryptVal (getE rfl) spec _)) sets)
          (fun r _ q' hq => by cases r <;> cases hq <;> rfl)
    | _ => exact .pure _ fun q' h => by cases h; rfl

private theorem progEffSpec_dbDecryptTryPrev (hEnv : ∀ v, EffOk (.readEnv v)) (hDec : ∀ k f a c, EffOk (.aeadDecrypt k f a c))
    (aad raw : ByteArray) (origErr : ApiError) :
    ∀ ks : List (String × Option String), ProgEffSpec Inv A Step EffOk (fun _ => True) (dbDecryptTryPrev (m := ThreadProg σ) aad raw origErr ks)
  | [] => .pure _ trivial
  | (kEnv, fb?) :: rest =>
      progEffSpec_bind_triv (ProgEffSpec.exec (.readEnv kEnv) (hEnv kEnv) fun _ => trivial) fun _ => by
        dsimp only; split
        · exact progEffSpec_dbDecryptTryPrev hEnv hDec aad raw origErr rest
        · exact progEffSpec_bind_triv (ProgEffSpec.exec (.aeadDecrypt kEnv fb? aad raw) (hDec kEnv fb? aad raw) fun _ => trivial) fun
            | .ok _ => .pure _ trivial | .error _ => progEffSpec_dbDecryptTryPrev hEnv hDec aad raw origErr rest

private theorem progEffSpec_dbDecryptVal (hEnv : ∀ v, EffOk (.readEnv v)) (hDec : ∀ k f a c, EffOk (.aeadDecrypt k f a c))
    (spec : EncColSpec) (v : SqlVal) : ProgEffSpec Inv A Step EffOk (fun _ => True) (dbDecryptVal (m := ThreadProg σ) spec v) := by
  cases v with
  | text s =>
      dsimp only [dbDecryptVal]; cases Qed.Base64.decode s with
      | error _ => exact .pure _ trivial
      | ok raw =>
          exact progEffSpec_bind_triv (ProgEffSpec.exec (.aeadDecrypt spec.keyEnv spec.fallback? spec.aad raw) (hDec _ _ _ _) fun _ => trivial) fun
            | .ok _ => .pure _ trivial
            | .error err => by
                dsimp only; split
                · exact .pure _ trivial
                · exact progEffSpec_map_triv _ (progEffSpec_dbDecryptTryPrev hEnv hDec spec.aad raw err spec.prevKeys)
  | _ => exact .pure _ trivial

private theorem progEffSpec_dbDecryptRow (hEnv : ∀ v, EffOk (.readEnv v)) (hDec : ∀ k f a c, EffOk (.aeadDecrypt k f a c)) :
    ∀ (encRead : List (Nat × EncColSpec)) (row : DbRow), ProgEffSpec Inv A Step EffOk (fun _ => True) (dbDecryptRow (m := ThreadProg σ) encRead row)
  | [], _ => .pure _ trivial
  | (_, spec) :: rest, _ => by
      dsimp only [dbDecryptRow]; split
      · exact progEffSpec_bind_triv (progEffSpec_dbDecryptVal hEnv hDec spec _) fun | .error _ => .pure _ trivial | .ok _ => progEffSpec_dbDecryptRow hEnv hDec rest _
      · exact .pure _ trivial

private theorem progEffSpec_dbDecryptResult (encRead : List (Nat × EncColSpec)) (res : DbResult)
    (hDec : encRead = [] ∨ ((∀ v, EffOk (.readEnv v)) ∧ (∀ k f a c, EffOk (.aeadDecrypt k f a c)))) :
    ProgEffSpec Inv A Step EffOk (fun _ => True) (dbDecryptResult (m := ThreadProg σ) encRead res) := by
  unfold dbDecryptResult; split
  · exact .pure _ trivial
  · rename_i hne; rcases hDec with rfl | ⟨hEnv, hD⟩
    · exact absurd rfl hne
    · exact progEffSpec_map_triv _ (progEffSpec_mapExceptList _ (progEffSpec_dbDecryptRow hEnv hD encRead) _)

private theorem progEffSpec_execDbMaybeTx {β : Type} {Post : β → Prop} (cfg : DbConfig) (q : SqlQuery) (txId? : Option UInt64)
    (auth : AuthToken) (heff : EffOk (dbExecEff cfg q txId? auth)) (k : Except ApiError DbResult → ThreadProg σ β) (hk : ∀ r, ProgEffSpec Inv A Step EffOk Post (k r)) :
    ProgEffSpec Inv A Step EffOk Post (execDbMaybeTx (m := ThreadProg σ) cfg q txId? auth >>= k) := by
  cases txId? with | none => exact .io (.dbExec cfg q auth) k heff hk | some tid => exact .io (.dbTxExec cfg tid q) k heff hk

theorem progEffSpec_dbRunChecked {α : Type} {P : Prop} {Q Post : Except ApiError α → Prop}
    (cfg : DbConfig) (q : SqlQuery) (txId? : Option UInt64)
    (post : DbResult → Except ApiError α) (hQPost : ∀ r, Q (post r)) (hQErr : ∀ e, Q (.error e)) (pf : P)
    (encWrite : List (String × EncColSpec)) (encRead : List (Nat × EncColSpec)) (auth : AuthToken)
    (hEnc : encWrite = [] ∨ q.isWrite = false ∨ ∀ k' f a p, EffOk (.aeadEncrypt k' f a p))
    (hDb : ∀ q', q'.isWrite = q.isWrite → EffOk (dbExecEff cfg q' txId? auth))
    (hDec : encRead = [] ∨ ((∀ v, EffOk (.readEnv v)) ∧ (∀ k' f a c, EffOk (.aeadDecrypt k' f a c))))
    (hPost : ∀ a, Q a → Post a) :
    ProgEffSpec Inv A Step EffOk Post (dbRunChecked (Q := Q) (m := ThreadProg σ) cfg q txId? post hQPost hQErr pf encWrite encRead auth) := by
  unfold dbRunChecked
  have hExec (q' : SqlQuery) (hq : q'.isWrite = q.isWrite) :
      ProgEffSpec Inv A Step EffOk Post
        (execDbMaybeTx (m := ThreadProg σ) cfg q' txId? auth >>= fun
          | .error e => pure (.error e)
          | .ok rawRes =>
              if encRead.isEmpty then pure (post rawRes)
              else dbDecryptResult encRead rawRes >>= fun
                | .error e => pure (.error e)
                | .ok decRes => pure (post decRes)) :=
    progEffSpec_execDbMaybeTx cfg q' txId? auth (hDb q' hq) _ fun
      | .error e => .pure _ (hPost _ (hQErr e))
      | .ok raw => by
          dsimp only; split
          · exact .pure _ (hPost _ (hQPost raw))
          · exact (progEffSpec_dbDecryptResult encRead raw hDec).bind fun
              | .error e, _ => .pure _ (hPost _ (hQErr e))
              | .ok dec, _ => .pure _ (hPost _ (hQPost dec))
  dsimp only; split
  · exact hExec q rfl
  · exact (progEffSpec_dbEncryptQuery encWrite q hEnc).bind fun
      | .error e, _ => .pure _ (hPost _ (hQErr e))
      | .ok q', hq => hExec q' (hq q' rfl)

theorem progEffSpec_dbRunChecked_bind {α β : Type} {P : Prop} {Q : Except ApiError α → Prop} {Post : β → Prop}
    (cfg : DbConfig) (q : SqlQuery) (txId? : Option UInt64)
    (post : DbResult → Except ApiError α) (hQPost : ∀ r, Q (post r)) (hQErr : ∀ e, Q (.error e)) (pf : P)
    (encWrite : List (String × EncColSpec)) (encRead : List (Nat × EncColSpec)) (auth : AuthToken)
    {k : Except ApiError α → ThreadProg σ β}
    (hEnc : encWrite = [] ∨ q.isWrite = false ∨ ∀ k' f a p, EffOk (.aeadEncrypt k' f a p))
    (hDb : ∀ q', q'.isWrite = q.isWrite → EffOk (dbExecEff cfg q' txId? auth))
    (hDec : encRead = [] ∨ ((∀ v, EffOk (.readEnv v)) ∧ (∀ k' f a c, EffOk (.aeadDecrypt k' f a c))))
    (hk : ∀ a, Q a → ProgEffSpec Inv A Step EffOk Post (k a)) :
    ProgEffSpec Inv A Step EffOk Post (dbRunChecked (Q := Q) (m := ThreadProg σ) cfg q txId? post hQPost hQErr pf encWrite encRead auth >>= k) :=
  (progEffSpec_dbRunChecked cfg q txId? post hQPost hQErr pf encWrite encRead auth hEnc hDb hDec fun _ h => h).bind hk

private theorem progEffSpec_dbInsertManyChunks {Row : Type} {RowInv : Row → Prop}
    (cfg : DbConfig) (tbl : SqlIdent) (colNames : List SqlIdent) (encodeRow : Row → List SqlVal)
    (conflictCols : List SqlIdent) (ignoreConflicts : Bool) (guard? : Option SqlExpr) (colTypes : List SqlColType)
    (decode : DbRow → Except String Row) (rowInvBool : Row → Bool)
    (hInvSound : ∀ r, rowInvBool r = true → RowInv r)
    (txId? : Option UInt64) (encWrite : List (String × EncColSpec)) (encRead : List (Nat × EncColSpec)) (auth : AuthToken)
    (hEnc : encWrite = [] ∨ ∀ k' f a p, EffOk (.aeadEncrypt k' f a p))
    (hDb : ∀ q', q'.isWrite = true → EffOk (dbExecEff cfg q' txId? auth))
    (hDec : (if ignoreConflicts then encRead else []) = [] ∨ ((∀ v, EffOk (.readEnv v)) ∧ (∀ k' f a c, EffOk (.aeadDecrypt k' f a c)))) :
    ∀ chunks : List (List Row), (∀ ch ∈ chunks, ∀ r ∈ ch, RowInv r) →
      ProgEffSpec Inv A Step EffOk (fun res => match res with | .ok out => ∀ r ∈ out, RowInv r | .error _ => True)
        (dbInsertManyChunks (m := ThreadProg σ) cfg tbl colNames encodeRow conflictCols ignoreConflicts guard? colTypes
          decode rowInvBool txId? encWrite encRead auth chunks)
  | [], _ => .pure _ fun _ hm => nomatch hm
  | ch :: rest, hChunks => by
      dsimp only [dbInsertManyChunks]
      have hCh : ∀ r ∈ ch, RowInv r := hChunks ch (List.mem_cons_self ..)
      have hRest : ∀ c ∈ rest, ∀ r ∈ c, RowInv r := fun c hc => hChunks c (List.mem_cons_of_mem _ hc)
      refine (progEffSpec_dbEncryptQuery encWrite _ (hEnc.elim .inl (fun h => .inr (.inr h)))).bind fun
        | .error _, _ => .pure _ trivial
        | .ok q', hq =>
            progEffSpec_execDbMaybeTx cfg q' txId? auth (hDb q' (hq q' rfl)) _ fun
              | .error _ => .pure _ trivial
              | .ok raw => (progEffSpec_dbDecryptResult _ raw hDec).bind fun
                  | .error _, _ => .pure _ trivial
                  | .ok dec, _ => ?_
      dsimp only
      cases hp : dbInsertManyChunkPost ch ignoreConflicts guard?.isSome decode rowInvBool dec with
      | error e => exact ProgEffSpec.pure (Except.error e) trivial
      | ok outCh =>
          have hOutCh := dbInsertManyChunkPost_spec ch ignoreConflicts guard?.isSome decode rowInvBool hInvSound hCh dec outCh hp
          exact (progEffSpec_dbInsertManyChunks cfg tbl colNames encodeRow conflictCols ignoreConflicts guard? colTypes
            decode rowInvBool hInvSound txId? encWrite encRead auth hEnc hDb hDec rest hRest).bind fun
            | .error e, _ => ProgEffSpec.pure (Except.error e) trivial
            | .ok outRest, hOutRest => ProgEffSpec.pure (Except.ok (outCh ++ outRest)) fun r hr => (List.mem_append.1 hr).elim (hOutCh r) (hOutRest r)

theorem progEffSpec_dbInsertMany {Row : Type} {P : Prop} {Post : Except ApiError (Array Row) → Prop}
    (cfg : DbConfig) (tbl : SqlIdent) (colNames : List SqlIdent) (encodeRow : Row → List SqlVal)
    (conflictCols : List SqlIdent) (ignoreConflicts : Bool) (guard? : Option SqlExpr) (colTypes : List SqlColType)
    (rows : Array Row) (decode : DbRow → Except String Row)
    (RowInv : Row → Prop) (rowInvBool : Row → Bool) (hInvSound : ∀ r, rowInvBool r = true → RowInv r)
    (hInv : ∀ r ∈ rows, RowInv r) (hPolicy : P)
    (txId? : Option UInt64) (encWrite : List (String × EncColSpec)) (encRead : List (Nat × EncColSpec)) (auth : AuthToken)
    (hEnc : encWrite = [] ∨ ∀ k' f a p, EffOk (.aeadEncrypt k' f a p))
    (hDbExec : ∀ q', q'.isWrite = true → EffOk (.dbExec cfg q' auth))
    (hDbTxExec : ∀ tid q', q'.isWrite = true → EffOk (.dbTxExec cfg tid q'))
    (hBegin : EffOk (.dbTxBegin cfg auth))
    (hCommit : ∀ tid, EffOk (.dbTxCommit cfg tid))
    (hRollback : ∀ tid, EffOk (.dbTxRollback cfg tid))
    (hDec : (if ignoreConflicts then encRead else []) = [] ∨ ((∀ v, EffOk (.readEnv v)) ∧ (∀ k' f a c, EffOk (.aeadDecrypt k' f a c))))
    (hPost : ∀ a, dbArrPost RowInv a → Post a) :
    ProgEffSpec Inv A Step EffOk Post
      (dbInsertMany (m := ThreadProg σ) cfg tbl colNames encodeRow conflictCols ignoreConflicts guard? colTypes
        rows decode RowInv rowInvBool hInvSound hInv hPolicy txId? encWrite encRead auth) := by
  unfold dbInsertMany
  split
  · exact .pure _ (hPost _ fun _ hm => nomatch hm)
  · have hChunks : ∀ ch ∈ chunkList (max 1 (32000 / max 1 colNames.length)) rows.toList, ∀ r ∈ ch, RowInv r :=
      fun ch hch r hr => hInv r (Array.mem_def.2 (mem_chunkList _ rows.toList hch hr))
    have hDbFor (tid? : Option UInt64) : ∀ q', q'.isWrite = true → EffOk (dbExecEff cfg q' tid? auth) := by
      cases tid? with | none => exact hDbExec | some tid => exact hDbTxExec tid
    have hRun (tid? : Option UInt64) :
        ProgEffSpec Inv A Step EffOk (dbArrPost RowInv)
          ((·.map List.toArray) <$> dbInsertManyChunks (m := ThreadProg σ) cfg tbl colNames encodeRow conflictCols
            ignoreConflicts guard? colTypes decode rowInvBool tid? encWrite encRead auth
            (chunkList (max 1 (32000 / max 1 colNames.length)) rows.toList)) :=
      progEffSpec_map _ (progEffSpec_dbInsertManyChunks cfg tbl colNames encodeRow conflictCols ignoreConflicts guard?
        colTypes decode rowInvBool hInvSound tid? encWrite encRead auth hEnc (hDbFor tid?) hDec _ hChunks)
        fun | .error _, _ => trivial | .ok xs, hxs => fun r hr => hxs r (by simpa using hr)
    dsimp only; split
    · exact (hRun txId?).mono id (fun _ h => h) (fun _ _ _ _ h => h) (fun _ h => h) hPost
    · exact .io (.dbTxBegin cfg auth) _ hBegin fun
        | .error _ => .pure _ (hPost _ trivial)
        | .ok tid => (hRun (some tid)).bind fun
            | .error _, _ => .io (.dbTxRollback cfg tid) _ (hRollback tid) fun _ => .pure _ (hPost _ trivial)
            | .ok out, hout => .io (.dbTxCommit cfg tid) _ (hCommit tid) fun
                | .ok () => .pure _ (hPost _ hout)
                | .error _ => .io (.dbTxRollback cfg tid) _ (hRollback tid) fun _ => .pure _ (hPost _ trivial)

theorem progEffSpec_dbInsertMany_bind {Row β : Type} {P : Prop} {Post : β → Prop}
    (cfg : DbConfig) (tbl : SqlIdent) (colNames : List SqlIdent) (encodeRow : Row → List SqlVal)
    (conflictCols : List SqlIdent) (ignoreConflicts : Bool) (guard? : Option SqlExpr) (colTypes : List SqlColType)
    (rows : Array Row) (decode : DbRow → Except String Row)
    (RowInv : Row → Prop) (rowInvBool : Row → Bool) (hInvSound : ∀ r, rowInvBool r = true → RowInv r)
    (hInv : ∀ r ∈ rows, RowInv r) (hPolicy : P)
    (txId? : Option UInt64) (encWrite : List (String × EncColSpec)) (encRead : List (Nat × EncColSpec)) (auth : AuthToken)
    {k : Except ApiError (Array Row) → ThreadProg σ β}
    (hEnc : encWrite = [] ∨ ∀ k' f a p, EffOk (.aeadEncrypt k' f a p))
    (hDbExec : ∀ q', q'.isWrite = true → EffOk (.dbExec cfg q' auth))
    (hDbTxExec : ∀ tid q', q'.isWrite = true → EffOk (.dbTxExec cfg tid q'))
    (hBegin : EffOk (.dbTxBegin cfg auth))
    (hCommit : ∀ tid, EffOk (.dbTxCommit cfg tid))
    (hRollback : ∀ tid, EffOk (.dbTxRollback cfg tid))
    (hDec : (if ignoreConflicts then encRead else []) = [] ∨ ((∀ v, EffOk (.readEnv v)) ∧ (∀ k' f a c, EffOk (.aeadDecrypt k' f a c))))
    (hk : ∀ a, dbArrPost RowInv a → ProgEffSpec Inv A Step EffOk Post (k a)) :
    ProgEffSpec Inv A Step EffOk Post
      (dbInsertMany (m := ThreadProg σ) cfg tbl colNames encodeRow conflictCols ignoreConflicts guard? colTypes
        rows decode RowInv rowInvBool hInvSound hInv hPolicy txId? encWrite encRead auth >>= k) :=
  (progEffSpec_dbInsertMany cfg tbl colNames encodeRow conflictCols ignoreConflicts guard? colTypes
    rows decode RowInv rowInvBool hInvSound hInv hPolicy txId? encWrite encRead auth
    hEnc hDbExec hDbTxExec hBegin hCommit hRollback hDec fun _ h => h).bind hk
end ProgEff

instance {σ Row : Type} {P : Prop}
    (cfg : DbConfig) (tbl : SqlIdent) (colNames : List SqlIdent) (encodeRow : Row → List SqlVal)
    (conflictCols : List SqlIdent) (ignoreConflicts : Bool) (guard? : Option SqlExpr) (colTypes : List SqlColType)
    (rows : Array Row) (decode : DbRow → Except String Row)
    (RowInv : Row → Prop) (rowInvBool : Row → Bool) (hInvSound : ∀ r, rowInvBool r = true → RowInv r)
    (hInv : ∀ r ∈ rows, RowInv r) (hPolicy : P)
    (txId? : Option UInt64) (encWrite : List (String × EncColSpec)) (encRead : List (Nat × EncColSpec)) (auth : AuthToken) :
    SafeIOEnsures (dbInsertMany (m := ThreadProg σ) cfg tbl colNames encodeRow conflictCols ignoreConflicts guard? colTypes
      rows decode RowInv rowInvBool hInvSound hInv hPolicy txId? encWrite encRead auth) (dbArrPost RowInv) where
  noAtomic := progEffSpec_dbInsertMany cfg tbl colNames encodeRow conflictCols ignoreConflicts guard? colTypes
    rows decode RowInv rowInvBool hInvSound hInv hPolicy txId? encWrite encRead auth
    (.inr fun _ _ _ _ => trivial) (fun _ _ => trivial) (fun _ _ _ => trivial) trivial (fun _ => trivial) (fun _ => trivial)
    (.inr ⟨fun _ => trivial, fun _ _ _ _ => trivial⟩) (fun _ _ => trivial)
  ensures := progEffSpec_dbInsertMany cfg tbl colNames encodeRow conflictCols ignoreConflicts guard? colTypes
    rows decode RowInv rowInvBool hInvSound hInv hPolicy txId? encWrite encRead auth
    (.inr fun _ _ _ _ => trivial) (fun _ _ => trivial) (fun _ _ _ => trivial) trivial (fun _ => trivial) (fun _ => trivial)
    (.inr ⟨fun _ => trivial, fun _ _ _ _ => trivial⟩) (fun _ h => h)

instance {σ α : Type} {P : Prop} {Q : Except ApiError α → Prop}
    (cfg : DbConfig) (q : SqlQuery) (txId? : Option UInt64)
    (post : DbResult → Except ApiError α) (hPost : ∀ r, Q (post r)) (hErr : ∀ e, Q (.error e)) (pf : P)
    (encWrite : List (String × EncColSpec)) (encRead : List (Nat × EncColSpec)) (auth : AuthToken) :
    SafeIOEnsures (dbRunChecked (Q := Q) (m := ThreadProg σ) cfg q txId? post hPost hErr pf encWrite encRead auth) Q where
  noAtomic := progEffSpec_dbRunChecked cfg q txId? post hPost hErr pf encWrite encRead auth
    (.inr (.inr fun _ _ _ _ => trivial)) (fun _ _ => trivial) (.inr ⟨fun _ => trivial, fun _ _ _ _ => trivial⟩) (fun _ _ => trivial)
  ensures := progEffSpec_dbRunChecked cfg q txId? post hPost hErr pf encWrite encRead auth
    (.inr (.inr fun _ _ _ _ => trivial)) (fun _ _ => trivial) (.inr ⟨fun _ => trivial, fun _ _ _ _ => trivial⟩) (fun _ h => h)

theorem and_inv_pred {Row : Type} {RowInv : Row → Prop} {rowInvBool pred : Row → Bool}
    (hInvSound : ∀ r, rowInvBool r = true → RowInv r) (r : Row) (h : (rowInvBool r && pred r) = true) :
    RowInv r ∧ pred r = true := by simp only [Bool.and_eq_true] at h; exact ⟨hInvSound r h.1, h.2⟩

theorem joinAnd_sound {P Q : Prop} {a b : Bool} (ha : a = true → P) (hb : b = true → Q)
    (h : (a && b) = true) : P ∧ Q := by
  simp only [Bool.and_eq_true] at h; exact ⟨ha h.1, hb h.2⟩

theorem joinBaseCheck_sound {Row : Type} {RowInv : Row → Prop} {rowInvBool : Row → Bool}
    (pred : Row → Bool) (hInvSound : ∀ r, rowInvBool r = true → RowInv r) (r : Row)
    (h : (rowInvBool r && pred r) = true) : RowInv r ∧ pred r = true :=
  and_inv_pred hInvSound r h

theorem joinStepCheck_sound {Row : Type} {RowInv : Row → Prop} {rowInvBool : Row → Bool}
    (pred : Row → Bool) (hInvSound : ∀ r, rowInvBool r = true → RowInv r) (fkOk : Bool) (r : Row)
    (h : (rowInvBool r && pred r && fkOk) = true) : RowInv r ∧ pred r = true := by
  simp only [Bool.and_eq_true] at h; exact ⟨hInvSound r h.1.1, h.1.2⟩

@[inline] def leftJoinStepCheck {Row : Type} (rowInvBool pred fkOk : Row → Bool) : Option Row → Bool
  | none => true | some r => rowInvBool r && pred r && fkOk r

@[reducible] def leftJoinStepPost {Row : Type} (RowInv : Row → Prop) (pred : Row → Bool) : Option Row → Prop
  | none => True | some r => RowInv r ∧ pred r = true

theorem leftJoinStepCheck_sound {Row : Type} {RowInv : Row → Prop} {rowInvBool : Row → Bool}
    (pred : Row → Bool) (hInvSound : ∀ r, rowInvBool r = true → RowInv r) (fkOk : Row → Bool) :
    ∀ (o : Option Row), leftJoinStepCheck rowInvBool pred fkOk o = true → leftJoinStepPost RowInv pred o
  | none, _ => trivial
  | some r, h => joinStepCheck_sound pred hInvSound (fkOk r) r h

private theorem srvEnsPost_err_pf {α : Type} {P : α → Prop} (e : ApiError) : srvEnsPost P (.error e) := trivial
private theorem srvEnsPostOpt_err_pf {α : Type} {P : α → Prop} (e : ApiError) : srvEnsPostOpt P (.error e) := trivial

section DbOps
variable {Row : Type} {m : Type → Type} [Monad m] [MonadServer m]

abbrev dbRunRows {P : Prop} (cfg : DbConfig) (q : SqlQuery) (decode : DbRow → Except String Row)
    (RowInv : Row → Prop) (rowInvBool : Row → Bool) (hInvSound : ∀ r, rowInvBool r = true → RowInv r)
    (pf : P) (pred : Row → Bool := fun _ => true)
    (errMsg : String := "database row violated verified table invariant or query predicate")
    (txId? : Option UInt64 := none) (encWrite : List (String × EncColSpec) := []) (encRead : List (Nat × EncColSpec) := [])
    (auth : AuthToken := AuthToken.anonymous) :
    m (Except ApiError (Array Row)) :=
  dbRunChecked (Q := dbArrPost fun r => RowInv r ∧ pred r = true) cfg q txId?
    (decodeCheckedArr decode (fun r => rowInvBool r && pred r) errMsg)
    (decodeCheckedArr_post _ _ _ (and_inv_pred hInvSound)) (fun _ => trivial) pf encWrite encRead auth

abbrev dbRunOneRow {P : Prop} (cfg : DbConfig) (q : SqlQuery) (decode : DbRow → Except String Row)
    (RowInv : Row → Prop) (rowInvBool : Row → Bool) (hInvSound : ∀ r, rowInvBool r = true → RowInv r)
    (pf : P) (pred : Row → Bool := fun _ => true)
    (errMsg : String := "database row violated verified table invariant or query predicate")
    (txId? : Option UInt64 := none) (encWrite : List (String × EncColSpec) := []) (encRead : List (Nat × EncColSpec) := [])
    (auth : AuthToken := AuthToken.anonymous) :
    m (Except ApiError (Option Row)) :=
  dbRunChecked (Q := srvEnsPostOpt fun r => RowInv r ∧ pred r = true) cfg q txId?
    (decodeCheckedOne decode (fun r => rowInvBool r && pred r) errMsg)
    (decodeCheckedOne_post _ _ _ (and_inv_pred hInvSound)) srvEnsPostOpt_err_pf pf encWrite encRead auth

abbrev dbSelectProj {Proj : Type} {P : Prop} (cfg : DbConfig) (q : SqlQuery) (decode : DbRow → Except String Proj)
    (pf : P) (txId? : Option UInt64 := none) (encRead : List (Nat × EncColSpec) := [])
    (auth : AuthToken := AuthToken.anonymous) : m (Except ApiError (Array Proj)) :=
  dbRunChecked (Q := fun _ => True) cfg q txId?
    (fun dbRes => decodeRowsArr decode dbRes)
    (fun _ => trivial) (fun _ => trivial) pf [] encRead auth

abbrev dbFindOneProj {Proj : Type} {P : Prop} (cfg : DbConfig) (q : SqlQuery) (decode : DbRow → Except String Proj)
    (pf : P) (txId? : Option UInt64 := none) (encRead : List (Nat × EncColSpec) := [])
    (auth : AuthToken := AuthToken.anonymous) : m (Except ApiError (Option Proj)) :=
  dbRunChecked (Q := fun _ => True) cfg q txId?
    (fun dbRes => match dbRes.rows[0]? with | none => .ok none | some r => (decodeRowErr decode r).map some)
    (fun _ => trivial) (fun _ => trivial) pf [] encRead auth

abbrev dbCount {P : Prop} (cfg : DbConfig) (q : SqlQuery) (pf : P) (txId? : Option UInt64 := none)
    (auth : AuthToken := AuthToken.anonymous) : m (Except ApiError Nat) :=
  dbRun cfg q txId? (decodeFirstCell (α := Nat) id none 0 "COUNT") pf auth
abbrev dbSumNat {P : Prop} (cfg : DbConfig) (q : SqlQuery) (pf : P) (txId? : Option UInt64 := none)
    (auth : AuthToken := AuthToken.anonymous) : m (Except ApiError Nat) :=
  dbRun cfg q txId? (decodeFirstCell (α := Nat) id (some 0) 0 "SUM") pf auth
abbrev dbSumInt {P : Prop} (cfg : DbConfig) (q : SqlQuery) (pf : P) (txId? : Option UInt64 := none)
    (auth : AuthToken := AuthToken.anonymous) : m (Except ApiError Int) :=
  dbRun cfg q txId? (decodeFirstCell (α := Int) id (some 0) 0 "SUM") pf auth
abbrev dbAggOpt {Val : Type} [FromSql Val] {P : Prop} (cfg : DbConfig) (q : SqlQuery) (_proj : Row → Val) (pf : P) (txId? : Option UInt64 := none)
    (auth : AuthToken := AuthToken.anonymous) : m (Except ApiError (Option Val)) :=
  dbRun cfg q txId? (decodeFirstCell (α := Val) some (some none) none "aggregate") pf auth
abbrev dbDelete {P : Prop} (cfg : DbConfig) (q : SqlQuery) (pf : P) (txId? : Option UInt64 := none)
    (auth : AuthToken := AuthToken.anonymous) : m (Except ApiError Nat) :=
  dbRun cfg q txId? (fun dbRes => .ok dbRes.affected) pf auth

@[inline] def fromSqlOfField {R α : Type} [FromSql α] (_ : R → α) (v : SqlVal) : Except String α := FromSql.fromSql v
@[inline] def fromSqlOptOfField {R α : Type} [FromSql α] (_ : R → α) : SqlVal → Except String (Option α)
  | .null => .ok none | v => (FromSql.fromSql v).map some
@[inline] def fromSqlArrOfField {R α : Type} [FromSql α] (_ : R → α) : SqlVal → Except String (Array α)
  | .null => .ok #[] | v => FromSql.fromSql v
@[inline] def fromSqlGroupSumNat : SqlVal → Except String Nat | .null => .ok 0 | v => FromSql.fromSql v
@[inline] def fromSqlGroupSumInt : SqlVal → Except String Int | .null => .ok 0 | v => FromSql.fromSql v
@[inline] def fromSqlGroupSumFloat : SqlVal → Except String Float | .null => .ok 0.0 | v => FromSql.fromSql v
@[inline] def fromSqlOptFloat : SqlVal → Except String (Option Float) | .null => .ok none | v => (FromSql.fromSql v).map some
@[inline] def fromSqlOptStr : SqlVal → Except String (Option String) | .null => .ok none | v => (FromSql.fromSql v).map some

private def dbInsertPost {Row : Type} (newRow : Row) (requireReturning : Bool) (dbRes : DbResult) : Except ApiError Row :=
  if requireReturning && dbRes.rows.isEmpty then .error (ApiError.forbidden "insert rejected by policy") else .ok newRow

private theorem dbInsertPost_spec {Row : Type} {RowInv : Row → Prop} (newRow : Row) (requireReturning : Bool)
    (hInv : RowInv newRow) (dbRes : DbResult) :
    srvEnsPost (fun r => r = newRow ∧ RowInv r) (dbInsertPost newRow requireReturning dbRes) := by
  unfold dbInsertPost; split
  · exact trivial
  · exact ⟨rfl, hInv⟩

private def dbInsertOrIgnorePost {Row : Type} (newRow : Row) (dbRes : DbResult) : Except ApiError (Option Row) :=
  .ok (if dbRes.rows.isEmpty then none else some newRow)

private theorem dbInsertOrIgnorePost_spec {Row : Type} {RowInv : Row → Prop} (newRow : Row)
    (hInv : RowInv newRow) (dbRes : DbResult) :
    srvEnsPostOpt (fun r => r = newRow ∧ RowInv r) (dbInsertOrIgnorePost newRow dbRes) := by
  unfold dbInsertOrIgnorePost; cases hE : dbRes.rows.isEmpty <;> simp [srvEnsPostOpt, hInv]

abbrev dbInsert {P : Prop} (cfg : DbConfig) (q : SqlQuery) (newRow : Row) (RowInv : Row → Prop)
    (hInv : RowInv newRow) (hPolicy : P) (txId? : Option UInt64 := none)
    (encWrite : List (String × EncColSpec) := []) (requireReturning : Bool := false)
    (auth : AuthToken := AuthToken.anonymous) : m (Except ApiError Row) :=
  dbRunChecked (Q := srvEnsPost fun r => r = newRow ∧ RowInv r)
    cfg q txId? (dbInsertPost newRow requireReturning) (dbInsertPost_spec newRow requireReturning hInv)
    srvEnsPost_err_pf hPolicy encWrite [] auth

abbrev dbInsertOrIgnore {P : Prop} (cfg : DbConfig) (q : SqlQuery) (newRow : Row) (RowInv : Row → Prop)
    (hInv : RowInv newRow) (hPolicy : P) (txId? : Option UInt64 := none)
    (encWrite : List (String × EncColSpec) := [])
    (auth : AuthToken := AuthToken.anonymous) : m (Except ApiError (Option Row)) :=
  dbRunChecked (Q := srvEnsPostOpt fun r => r = newRow ∧ RowInv r)
    cfg q txId? (dbInsertOrIgnorePost newRow) (dbInsertOrIgnorePost_spec newRow hInv)
    srvEnsPostOpt_err_pf hPolicy encWrite [] auth

abbrev dbUpsert (cfg : DbConfig) (q : SqlQuery) (newRow : Row) (decode : DbRow → Except String Row)
    (RowInv : Row → Prop) (rowInvBool : Row → Bool) (hInvSound : ∀ r, rowInvBool r = true → RowInv r)
    (TransInv : Row → Row → Prop) (conflictPred : Row → Bool)
    (InsertPolicy UpdatePolicy : RequestCtx → Row → Prop) (ctx : RequestCtx)
    (hInv : RowInv newRow) (hInsPol : InsertPolicy ctx newRow) (hUpdPolNew : UpdatePolicy ctx newRow)
    (hUpdPolOld : ∀ r, RowInv r → conflictPred r = true → UpdatePolicy ctx r)
    (hTrans : ∀ r, RowInv r → conflictPred r = true → TransInv r newRow)
    (txId? : Option UInt64 := none)
    (encWrite : List (String × EncColSpec) := []) (encRead : List (Nat × EncColSpec) := []) : m (Except ApiError Row) :=
  dbRunChecked (Q := srvEnsPost RowInv)
    cfg q txId?
    (fun dbRes =>
      match decodeCheckedOne decode rowInvBool "upserted database row violated verified table invariant" dbRes with
      | .error e => .error e
      | .ok (some r) => .ok r
      | .ok none => .error (ApiError.forbidden "upsert conflict rejected by policy"))
    (fun dbRes => by
      have h := decodeCheckedOne_post decode rowInvBool "upserted database row violated verified table invariant" hInvSound dbRes
      cases hd : decodeCheckedOne decode rowInvBool "upserted database row violated verified table invariant" dbRes with
      | error _ => trivial
      | ok opt => cases opt with | none => trivial | some _ => rw [hd] at h; exact h)
    srvEnsPost_err_pf (And.intro hInv (And.intro hInsPol (And.intro hUpdPolNew (And.intro hUpdPolOld hTrans)))) encWrite encRead ctx.auth

end DbOps

abbrev dbGroupAgg {RowOut : Type} {m : Type → Type} [Monad m] [MonadServer m] {P : Prop}
    (cfg : DbConfig) (q : SqlQuery) (decode : DbRow → Except String RowOut)
    (pf : P) (txId? : Option UInt64 := none) (auth : AuthToken := AuthToken.anonymous) :
    m (Except ApiError (Array RowOut)) :=
  dbRunChecked (Q := fun _ => True) cfg q txId?
    (fun dbRes => decodeRowsArr decode dbRes)
    (fun _ => trivial) (fun _ => trivial) pf [] [] auth

abbrev dbMultiAgg {RowOut : Type} {m : Type → Type} [Monad m] [MonadServer m] {P : Prop}
    (cfg : DbConfig) (q : SqlQuery) (decode : DbRow → Except String RowOut)
    (pf : P) (txId? : Option UInt64 := none) (auth : AuthToken := AuthToken.anonymous) :
    m (Except ApiError (Array RowOut)) :=
  dbRunChecked (Q := fun _ => True) cfg q txId?
    (fun dbRes => decodeRowsArr decode dbRes)
    (fun _ => trivial) (fun _ => trivial) pf [] [] auth

abbrev dbMultiAggOne {Val : Type} {m : Type → Type} [Monad m] [MonadServer m] {P : Prop}
    (cfg : DbConfig) (q : SqlQuery) (decodeCell : SqlVal → Except String Val) (emptyVal : Val)
    (pf : P) (txId? : Option UInt64 := none) (auth : AuthToken := AuthToken.anonymous) :
    m (Except ApiError Val) :=
  dbRun cfg q txId? (fun dbRes =>
    match dbRes.rows[0]?.bind (·[0]?) with
    | none => .ok emptyVal
    | some v => (decodeCell v).mapError fun e => ApiError.internal s!"database aggregate decode failed: {e}") pf auth

abbrev dbWindowSelect {Out : Type} {m : Type → Type} [Monad m] [MonadServer m] {P : Prop}
    (cfg : DbConfig) (q : SqlQuery) (decode : DbRow → Except String Out)
    (pf : P) (txId? : Option UInt64 := none) (encRead : List (Nat × EncColSpec) := [])
    (auth : AuthToken := AuthToken.anonymous) : m (Except ApiError (Array Out)) :=
  dbRunChecked (Q := fun _ => True) cfg q txId?
    (fun dbRes => decodeRowsArr decode dbRes)
    (fun _ => trivial) (fun _ => trivial) pf [] encRead auth

abbrev dbWindowFindOne {Out : Type} {m : Type → Type} [Monad m] [MonadServer m] {P : Prop}
    (cfg : DbConfig) (q : SqlQuery) (decode : DbRow → Except String Out)
    (pf : P) (txId? : Option UInt64 := none) (encRead : List (Nat × EncColSpec) := [])
    (auth : AuthToken := AuthToken.anonymous) : m (Except ApiError (Option Out)) :=
  dbRunChecked (Q := fun _ => True) cfg q txId?
    (fun dbRes => match dbRes.rows[0]? with | none => .ok none | some r => (decodeRowErr decode r).map some)
    (fun _ => trivial) (fun _ => trivial) pf [] encRead auth

abbrev dbSetOpSelect {Out : Type} {m : Type → Type} [Monad m] [MonadServer m] {P : Prop}
    (cfg : DbConfig) (q : SqlQuery) (decode : DbRow → Except String Out)
    (pf : P) (txId? : Option UInt64 := none) (encRead : List (Nat × EncColSpec) := [])
    (auth : AuthToken := AuthToken.anonymous) : m (Except ApiError (Array Out)) :=
  dbRunChecked (Q := fun _ => True) cfg q txId?
    (fun dbRes => decodeRowsArr decode dbRes)
    (fun _ => trivial) (fun _ => trivial) pf [] encRead auth

abbrev dbSetOpFindOne {Out : Type} {m : Type → Type} [Monad m] [MonadServer m] {P : Prop}
    (cfg : DbConfig) (q : SqlQuery) (decode : DbRow → Except String Out)
    (pf : P) (txId? : Option UInt64 := none) (encRead : List (Nat × EncColSpec) := [])
    (auth : AuthToken := AuthToken.anonymous) : m (Except ApiError (Option Out)) :=
  dbRunChecked (Q := fun _ => True) cfg q txId?
    (fun dbRes => match dbRes.rows[0]? with | none => .ok none | some r => (decodeRowErr decode r).map some)
    (fun _ => trivial) (fun _ => trivial) pf [] encRead auth

abbrev dbRecurseSelect {Out : Type} {m : Type → Type} [Monad m] [MonadServer m] {P : Prop}
    (cfg : DbConfig) (q : SqlQuery) (decode : DbRow → Except String Out)
    (pf : P) (txId? : Option UInt64 := none) (encRead : List (Nat × EncColSpec) := [])
    (auth : AuthToken := AuthToken.anonymous) : m (Except ApiError (Array Out)) :=
  dbRunChecked (Q := fun _ => True) cfg q txId?
    (fun dbRes => decodeRowsArr decode dbRes)
    (fun _ => trivial) (fun _ => trivial) pf [] encRead auth

abbrev dbRecurseFindOne {Out : Type} {m : Type → Type} [Monad m] [MonadServer m] {P : Prop}
    (cfg : DbConfig) (q : SqlQuery) (decode : DbRow → Except String Out)
    (pf : P) (txId? : Option UInt64 := none) (encRead : List (Nat × EncColSpec) := [])
    (auth : AuthToken := AuthToken.anonymous) : m (Except ApiError (Option Out)) :=
  dbRunChecked (Q := fun _ => True) cfg q txId?
    (fun dbRes => match dbRes.rows[0]? with | none => .ok none | some r => (decodeRowErr decode r).map some)
    (fun _ => trivial) (fun _ => trivial) pf [] encRead auth

theorem joinTriv_sound (_ : true = true) : True := trivial

abbrev dbJoinSelect {Out : Type} {P : Prop} {m : Type → Type} [Monad m] [MonadServer m]
    (cfg : DbConfig) (q : SqlQuery)
    (decode : DbRow → Except String Out) (check : Out → Bool)
    (RowPost : Out → Prop) (hCheckSound : ∀ r, check r = true → RowPost r) (pf : P)
    (txId? : Option UInt64 := none) (encRead : List (Nat × EncColSpec) := [])
    (auth : AuthToken := AuthToken.anonymous) : m (Except ApiError (Array Out)) :=
  dbRunChecked (Q := dbArrPost RowPost) cfg q txId?
    (decodeCheckedArr decode check "database joined row violated verified table invariant or query predicate")
    (decodeCheckedArr_post _ _ _ hCheckSound) (fun _ => trivial) pf [] encRead auth

abbrev dbJoinFindOne {Out : Type} {P : Prop} {m : Type → Type} [Monad m] [MonadServer m]
    (cfg : DbConfig) (q : SqlQuery)
    (decode : DbRow → Except String Out) (check : Out → Bool)
    (RowPost : Out → Prop) (hCheckSound : ∀ r, check r = true → RowPost r) (pf : P)
    (txId? : Option UInt64 := none) (encRead : List (Nat × EncColSpec) := [])
    (auth : AuthToken := AuthToken.anonymous) : m (Except ApiError (Option Out)) :=
  dbRunChecked (Q := srvEnsPostOpt RowPost) cfg q txId?
    (decodeCheckedOne decode check "database joined row violated verified table invariant or query predicate")
    (decodeCheckedOne_post _ _ _ hCheckSound) srvEnsPostOpt_err_pf pf [] encRead auth

theorem some_getD_eq_self_iff {α : Type} (o : Option α) (d : α) : some (o.getD d) = o ↔ o ≠ none := by cases o <;> simp

/-! ## Dynamic Read-Only PostgreSQL Connections & `pg_catalog` Introspection (`PgHandle`) -/

structure PgTableInfo where
  schemaName : String
  name       : String
  owner      : String
deriving Inhabited, DecidableEq, Repr

structure PgColumnInfo where
  name        : String
  dataType    : String
  nullable    : Bool
  defaultExpr : Option String := none
  ordinalPos  : Nat := 0
deriving Inhabited, DecidableEq, Repr

structure PgIndexInfo where
  name       : String
  definition : String
deriving Inhabited, DecidableEq, Repr

structure PgConstraintInfo where
  name       : String
  columnName : String
  ordinalPos : Nat := 0
deriving Inhabited, DecidableEq, Repr

structure PgTableStat where
  schemaName : String
  name       : String
  liveRows   : Int := 0
deriving Inhabited, DecidableEq, Repr

private def jField {α : Type} [FromJson α] (j : Json) (k : String) : Except String α :=
  j.field k >>= fromJson

instance : ToJson PgTableInfo := ⟨fun t => .obj [("schemaName", toJson t.schemaName), ("name", toJson t.name), ("owner", toJson t.owner)]⟩
instance : FromJson PgTableInfo := ⟨fun j => do return { schemaName := ← jField j "schemaName", name := ← jField j "name", owner := ← jField j "owner" }⟩
instance : ToJson PgColumnInfo := ⟨fun c => .obj [("name", toJson c.name), ("dataType", toJson c.dataType), ("nullable", toJson c.nullable), ("defaultExpr", toJson c.defaultExpr), ("ordinalPos", toJson c.ordinalPos)]⟩
instance : FromJson PgColumnInfo := ⟨fun j => do return { name := ← jField j "name", dataType := ← jField j "dataType", nullable := ← jField j "nullable", defaultExpr := (j.get? "defaultExpr").bind (·.str?), ordinalPos := ← jField j "ordinalPos" }⟩
instance : ToJson PgIndexInfo := ⟨fun x => .obj [("name", toJson x.name), ("definition", toJson x.definition)]⟩
instance : FromJson PgIndexInfo := ⟨fun j => do return { name := ← jField j "name", definition := ← jField j "definition" }⟩
instance : ToJson PgConstraintInfo := ⟨fun x => .obj [("name", toJson x.name), ("columnName", toJson x.columnName), ("ordinalPos", toJson x.ordinalPos)]⟩
instance : FromJson PgConstraintInfo := ⟨fun j => do return { name := ← jField j "name", columnName := ← jField j "columnName", ordinalPos := ← jField j "ordinalPos" }⟩
instance : ToJson PgTableStat := ⟨fun s => .obj [("schemaName", toJson s.schemaName), ("name", toJson s.name), ("liveRows", toJson s.liveRows)]⟩
instance : FromJson PgTableStat := ⟨fun j => do return { schemaName := ← jField j "schemaName", name := ← jField j "name", liveRows := ← jField j "liveRows" }⟩

qed_equiv_codec% proto [] (PgTableInfo,
  fun t => (t.schemaName, t.name, t.owner), fun p : String × String × String => ⟨p.1, p.2.1, p.2.2⟩, fun ⟨_, _, _⟩ => rfl)
qed_equiv_codec% proto [] (PgColumnInfo,
  fun c => (c.name, c.dataType, c.nullable, c.defaultExpr, c.ordinalPos),
  fun p : String × String × Bool × Option String × Nat => ⟨p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2⟩, fun ⟨_, _, _, _, _⟩ => rfl)
qed_equiv_codec% proto [] (PgIndexInfo,
  fun x => (x.name, x.definition), fun p : String × String => ⟨p.1, p.2⟩, fun ⟨_, _⟩ => rfl)
qed_equiv_codec% proto [] (PgConstraintInfo,
  fun x => (x.name, x.columnName, x.ordinalPos), fun p : String × String × Nat => ⟨p.1, p.2.1, p.2.2⟩, fun ⟨_, _, _⟩ => rfl)
qed_equiv_codec% proto [] (PgTableStat,
  fun s => (s.schemaName, s.name, s.liveRows), fun p : String × String × Int => ⟨p.1, p.2.1, p.2.2⟩, fun ⟨_, _, _⟩ => rfl)

/-! ### Verified Read-Only `pg_catalog` / `information_schema` `SqlQuery` Builders -/

def pgSchemasQuery : SqlQuery :=
  .selectSchema sql!"information_schema" sql!"schemata" [sql!"schema_name"] .litTrue [(sql!"schema_name", .asc)]

def pgTablesQuery (schema : String := "public") : SqlQuery :=
  .selectSchema sql!"pg_catalog" sql!"pg_tables"
    [sql!"schemaname", sql!"tablename", sql!"tableowner"]
    (.binOp .eq (.col sql!"schemaname") (.param (.text schema)))
    [(sql!"tablename", .asc)]

def pgColumnsQuery (tableName : String) (schema : String := "public") : SqlQuery :=
  .selectSchema sql!"information_schema" sql!"columns"
    [sql!"column_name", sql!"data_type", sql!"is_nullable", sql!"column_default", sql!"ordinal_position"]
    (.binOp .and (.binOp .eq (.col sql!"table_schema") (.param (.text schema)))
                 (.binOp .eq (.col sql!"table_name") (.param (.text tableName))))
    [(sql!"ordinal_position", .asc)]

def pgIndexesQuery (tableName : String) (schema : String := "public") : SqlQuery :=
  .selectSchema sql!"pg_catalog" sql!"pg_indexes"
    [sql!"indexname", sql!"indexdef"]
    (.binOp .and (.binOp .eq (.col sql!"schemaname") (.param (.text schema)))
                 (.binOp .eq (.col sql!"tablename") (.param (.text tableName))))
    [(sql!"indexname", .asc)]

def pgKeyColumnsQuery (tableName : String) (schema : String := "public") : SqlQuery :=
  .selectSchema sql!"information_schema" sql!"key_column_usage"
    [sql!"constraint_name", sql!"column_name", sql!"ordinal_position"]
    (.binOp .and (.binOp .eq (.col sql!"table_schema") (.param (.text schema)))
                 (.binOp .eq (.col sql!"table_name") (.param (.text tableName))))
    [(sql!"ordinal_position", .asc)]

def pgTableStatsQuery (schema : String := "public") : SqlQuery :=
  .selectSchema sql!"pg_catalog" sql!"pg_stat_user_tables"
    [sql!"schemaname", sql!"relname", sql!"n_live_tup"]
    (.binOp .eq (.col sql!"schemaname") (.param (.text schema)))
    [(sql!"relname", .asc)]

private def pgCell {α : Type} [FromSql α] (r : DbRow) (idx : Nat) (lbl : String) : Except String α :=
  match r[idx]? with
  | some v => FromSql.fromSql v
  | none => .error s!"missing column {idx} ({lbl})"

private def pgOptTextCell (r : DbRow) (idx : Nat) : Option String :=
  match r[idx]? with | some (.text s) => some s | _ => none

private def pgNullableCell (r : DbRow) (idx : Nat) : Except String Bool :=
  match r[idx]? with
  | some (.bool b) => .ok b
  | some (.text s) => .ok (s == "YES" || s == "yes" || s == "Yes" || s == "TRUE" || s == "true" || s == "True" || s == "T" || s == "t" || s == "1")
  | some (.int i) => .ok (i != 0)
  | some _ => .error "expected boolean or YES/NO text for is_nullable"
  | none => .error s!"missing column {idx} (is_nullable)"

private abbrev decodePgRows {α : Type} (dec : DbRow → Except String α) (res : DbResult) : Except ApiError (Array α) :=
  decodeRowsArr dec res

/-- Read-only handle for a dynamic runtime PostgreSQL connection URL (SSRF-guarded by default). -/
structure PgHandle where
  private mk ::
  config : DbConfig

namespace PgHandle

/-- Build a dynamic read-only PostgreSQL handle for a runtime connection URL. -/
@[noinline] def connect (url : String) (ssrfGuard : Bool := true) (name : String := "dynamic_pg") : PgHandle :=
  ⟨DbConfig.forPostgresUrl url ssrfGuard name⟩

instance : Inhabited PgHandle := ⟨connect ""⟩

@[noinline, nospecialize]
def runReadOnly {m : Type → Type} {α : Type} [Monad m] [MonadServer m]
    (pg : PgHandle) (q : SqlQuery) (_hRO : q.isWrite = false) (dec : DbResult → Except ApiError α) : m (Except ApiError α) :=
  (·.bind dec) <$> MonadServer.dbExec pg.config q

instance {σ α : Type} (pg : PgHandle) (q : SqlQuery) (hRO : q.isWrite = false) (dec : DbResult → Except ApiError α) :
    SafeIO (PgHandle.runReadOnly (m := ThreadProg σ) pg q hRO dec) :=
  ⟨noAtomic_exec_map _ _⟩

section ReadOnlyOps
variable {m : Type → Type} [Monad m] [MonadServer m]

def queryReadOnly (pg : PgHandle) (q : SqlQuery) (hRO : q.isWrite = false := by decide) : m (Except ApiError DbResult) :=
  pg.runReadOnly q hRO .ok

def listSchemas (pg : PgHandle) : m (Except ApiError (Array String)) :=
  pg.runReadOnly pgSchemasQuery rfl (decodePgRows fun r => pgCell r 0 "schema_name")

def listTables (pg : PgHandle) (schemaName : String := "public") : m (Except ApiError (Array PgTableInfo)) :=
  pg.runReadOnly (pgTablesQuery schemaName) rfl (decodePgRows fun r => do
    return { schemaName := ← pgCell r 0 "schemaname", name := ← pgCell r 1 "tablename", owner := ← pgCell r 2 "tableowner" })

def listColumns (pg : PgHandle) (table : SqlIdent) (schemaName : String := "public") : m (Except ApiError (Array PgColumnInfo)) :=
  pg.runReadOnly (pgColumnsQuery table.raw schemaName) rfl (decodePgRows fun r => do
    return { name := ← pgCell r 0 "column_name", dataType := ← pgCell r 1 "data_type",
             nullable := ← pgNullableCell r 2, defaultExpr := pgOptTextCell r 3,
             ordinalPos := Int.toNat (← pgCell (α := Int) r 4 "ordinal_position") })

def listIndexes (pg : PgHandle) (table : SqlIdent) (schemaName : String := "public") : m (Except ApiError (Array PgIndexInfo)) :=
  pg.runReadOnly (pgIndexesQuery table.raw schemaName) rfl (decodePgRows fun r => do
    return { name := ← pgCell r 0 "indexname", definition := ← pgCell r 1 "indexdef" })

def listKeyColumns (pg : PgHandle) (table : SqlIdent) (schemaName : String := "public") : m (Except ApiError (Array PgConstraintInfo)) :=
  pg.runReadOnly (pgKeyColumnsQuery table.raw schemaName) rfl (decodePgRows fun r => do
    return { name := ← pgCell r 0 "constraint_name", columnName := ← pgCell r 1 "column_name",
             ordinalPos := Int.toNat (← pgCell (α := Int) r 2 "ordinal_position") })

def listTableStats (pg : PgHandle) (schemaName : String := "public") : m (Except ApiError (Array PgTableStat)) :=
  pg.runReadOnly (pgTableStatsQuery schemaName) rfl (decodePgRows fun r => do
    return { schemaName := ← pgCell r 0 "schemaname", name := ← pgCell r 1 "relname", liveRows := ← pgCell r 2 "n_live_tup" })

def countRows (pg : PgHandle) (table : SqlIdent) : m (Except ApiError Nat) :=
  pg.runReadOnly (.count table .litTrue) rfl (decodeFirstCell (α := Int) Int.toNat none 0 "count")

def countRowsInSchema (pg : PgHandle) (schema table : SqlIdent) : m (Except ApiError Nat) :=
  pg.runReadOnly (.countSchema schema table .litTrue) rfl (decodeFirstCell (α := Int) Int.toNat none 0 "count")

def selectRows (pg : PgHandle) (table : SqlIdent) (limit : Nat := 100) (offset : Nat := 0)
    (orderBy? : Option (SqlIdent × SqlOrderDir) := none) : m (Except ApiError (Array DbRow)) :=
  pg.runReadOnly (.selectAll table .litTrue orderBy?.toList (some limit) (if offset == 0 then none else some offset)) rfl
    fun res => .ok res.rows

def selectCols (pg : PgHandle) (table : SqlIdent) (cols : List SqlIdent) (limit : Nat := 100) (offset : Nat := 0)
    (orderBy? : Option (SqlIdent × SqlOrderDir) := none) : m (Except ApiError (Array DbRow)) :=
  pg.runReadOnly (.select table cols .litTrue orderBy?.toList (some limit) (if offset == 0 then none else some offset)) rfl
    fun res => .ok res.rows

def selectSchema (pg : PgHandle) (schema table : SqlIdent) (cols : List SqlIdent := [])
    (whereExpr : SqlExpr := .litTrue) (orderBy? : Option (SqlIdent × SqlOrderDir) := none)
    (limit? : Option Nat := some 100) (offset? : Option Nat := none) : m (Except ApiError (Array DbRow)) :=
  pg.runReadOnly (.selectSchema schema table cols whereExpr orderBy?.toList limit? offset?) rfl
    fun res => .ok res.rows

end ReadOnlyOps

section SafeIOInstances
variable {σ : Type}
instance (pg : PgHandle) (q : SqlQuery) (hRO : q.isWrite = false) :
    SafeIO (pg.queryReadOnly (m := ThreadProg σ) q hRO) := ⟨noAtomic_exec_map _ _⟩
instance (pg : PgHandle) : SafeIO (pg.listSchemas (m := ThreadProg σ)) := ⟨noAtomic_exec_map _ _⟩
instance (pg : PgHandle) (sc : String) : SafeIO (pg.listTables (m := ThreadProg σ) sc) := ⟨noAtomic_exec_map _ _⟩
instance (pg : PgHandle) (t : SqlIdent) (sc : String) : SafeIO (pg.listColumns (m := ThreadProg σ) t sc) := ⟨noAtomic_exec_map _ _⟩
instance (pg : PgHandle) (t : SqlIdent) (sc : String) : SafeIO (pg.listIndexes (m := ThreadProg σ) t sc) := ⟨noAtomic_exec_map _ _⟩
instance (pg : PgHandle) (t : SqlIdent) (sc : String) : SafeIO (pg.listKeyColumns (m := ThreadProg σ) t sc) := ⟨noAtomic_exec_map _ _⟩
instance (pg : PgHandle) (sc : String) : SafeIO (pg.listTableStats (m := ThreadProg σ) sc) := ⟨noAtomic_exec_map _ _⟩
instance (pg : PgHandle) (t : SqlIdent) : SafeIO (pg.countRows (m := ThreadProg σ) t) := ⟨noAtomic_exec_map _ _⟩
instance (pg : PgHandle) (sc t : SqlIdent) : SafeIO (pg.countRowsInSchema (m := ThreadProg σ) sc t) := ⟨noAtomic_exec_map _ _⟩
instance (pg : PgHandle) (t : SqlIdent) (lim off : Nat) (ob? : Option (SqlIdent × SqlOrderDir)) :
    SafeIO (pg.selectRows (m := ThreadProg σ) t lim off ob?) := ⟨noAtomic_exec_map _ _⟩
instance (pg : PgHandle) (t : SqlIdent) (cols : List SqlIdent) (lim off : Nat) (ob? : Option (SqlIdent × SqlOrderDir)) :
    SafeIO (pg.selectCols (m := ThreadProg σ) t cols lim off ob?) := ⟨noAtomic_exec_map _ _⟩
instance (pg : PgHandle) (sc t : SqlIdent) (cols : List SqlIdent) (w : SqlExpr) (ob? : Option (SqlIdent × SqlOrderDir))
    (lim? off? : Option Nat) : SafeIO (pg.selectSchema (m := ThreadProg σ) sc t cols w ob? lim? off?) := ⟨noAtomic_exec_map _ _⟩
end SafeIOInstances
end PgHandle

/-- Shorthand constructor for a dynamic read-only PostgreSQL handle. -/
@[inline] def postgres (url : String) (ssrfGuard : Bool := true) (name : String := "dynamic_pg") : PgHandle :=
  PgHandle.connect url ssrfGuard name

end Qed.Server.Db
