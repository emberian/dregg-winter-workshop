-- SPDX-License-Identifier: Apache-2.0 OR MIT
import Dsig.Tactics.StdAxioms

/-!
# Court no-framing: stateful signing operator → EUF-CMA forgery ∨ hash collision

Audit B `C1`, `C2`, `H1`: the on-chain Ed448 court convicts on

* `Equivocation`: two verifying statements on one slot `(kind, sessionId, round)` with different
  payload digests;
* `DropletSignedResponse` fault: one verifying droplet statement whose payload digest is rebuilt by
  the court from a witness `(id, Q, S, V)` with `V ≠ f Q S`.

The court here accepts equivocation for every kind (it does not use the later
`FraudKind::allows_equivocation` filter), so the reduction does not lean on that filter.

**Honest operator** (`opStep` in `fixedMode`, matching the patched Rust):
* droplet query `(id, Q, S, clientCtx)`: ignores `clientCtx`, sets `ctx = H(ctx ‖ id ‖ Q)`,
  `sd = H(strip ‖ S)`, `sessionId = H(sess ‖ ctx ‖ sd ‖ wn)` with a fresh monotonic worker nonce
  `wn = seq` (`net_pool.rs` `WorkerNonceSource`: salt ‖ counter), and signs
  `(droplet, sessionId, (task, 0), H(pay ‖ task ‖ ctx ‖ sd ‖ f Q S))`;
* `connect(clientNonce)`: draws `shardNonce = rng i` for connection `i`;
* `round(conn, op, rnd, req)`: requires `rnd > lastRound(conn)` and signs
  `(quorum, H(sessQ ‖ clientNonce ‖ shardNonce), (op, rnd), H(reply ‖ op ‖ rnd ‖ req ‖ g op req))`.
  The wire slot `op << 32 | rnd` with `rnd : u32` is injective, modelled as the pair.

The operator touches its secret key only through `sign : Stmt → Sig`. So the real game (with
`sign = Sign sk`) and the reduction `bFrame A pk oracle` (with `sign = oracle`) are the same
function evaluated on the same arguments: the simulation is perfect by construction.

**Main theorem** `court_no_framing_reduction`: for every adaptive adversary `A`, every number of
queries `n`, every hash `H`, every verifier and every oracle, if the court accepts `A`'s witness
then `bFrame A pk oracle` outputs a valid break:
1. `forgery m σ`: `verify pk m σ` and `m` is not in the oracle's query log (EUF-CMA), or
2. `collision x x'`: `x ≠ x'` and `H x = H x'`, or
3. `nonceRepeat i j`: `i ≠ j` and `rng i = rng j`. This event is on the operator's own shard-nonce
   coins. It is impossible for an injective nonce source (`court_no_framing_reduction_of_injective_rng`).
   For a uniform 256-bit source and `q` connections its probability is at most `q²/2^257`; that
   birthday bound is not formalized here.

**Separations** (the operator variants the audit found):
* `client_chosen_ctx_breaks_no_framing_zero_forgery` (H1, C1): if the operator signs the
  client-supplied context, a 1-query adversary is convicted through the fault path for EVERY hash
  `H`, and a 2-query adversary through equivocation for every injective `H`. In both cases every
  witness message is in the oracle log, so there is no forgery and no collision.
* `client_chosen_session_nonce_breaks_no_framing_zero_forgery` (C1, C2): if the session id is
  unsalted, a 2-query droplet adversary and a 2-connection quorum adversary are convicted through
  equivocation for every injective `H`, again with every witness message in the log.
-/

namespace Dreggference.CourtNoFraming

set_option autoImplicit false

private theorem ite_pos {α : Sort _} {p : Prop} [Decidable p] (h : p) {a b : α} :
    (if p then a else b) = a := by
  split
  · rfl
  · next hnp => exact absurd h hnp

private theorem ite_neg {α : Sort _} {p : Prop} [Decidable p] (h : ¬p) {a b : α} :
    (if p then a else b) = b := by
  split
  · next hp => exact absurd hp h
  · rfl

/-! ## 1. Statements, hash inputs, queries -/

inductive Kind where
  | droplet
  | quorum
  deriving DecidableEq, Repr

/-- A signed fraud-statement body (`DRGSLSH1`, without epoch and operator, which are constant
    for one operator). -/
structure Stmt (Digest : Type) where
  kind : Kind
  sessionId : Digest
  round : Nat × Nat
  payload : Digest
  deriving DecidableEq

/-- Equivocation slot. -/
def Stmt.slot {Digest : Type} (m : Stmt Digest) : Kind × Digest × (Nat × Nat) :=
  (m.kind, m.sessionId, m.round)

/-- Domain-separated inputs of the one hash `H` (SHAKE256/BLAKE3 with distinct tags). -/
inductive HIn (QId Qry Strip Val Nonce Req Resp Digest : Type) where
  | ctx (id : QId) (q : Qry)
  | strip (s : Strip)
  | sess (ctx sd : Digest) (wn : Nat)
  | pay (task : Nat) (ctx sd : Digest) (v : Val)
  | sessQ (cn sn : Nonce)
  | legacySessQ (cn : Nonce)
  | reply (op rnd : Nat) (req : Req) (resp : Resp)
  deriving DecidableEq

/-- Adversary queries to the operator; connections may be interleaved arbitrarily. -/
inductive Query (QId Qry Strip Nonce Req Digest : Type) where
  | droplet (id : QId) (q : Qry) (s : Strip) (clientCtx : Digest)
  | connect (clientNonce : Nonce)
  | round (conn : Nat) (op rnd : Nat) (req : Req)

inductive Reply (Nonce Digest Sig : Type) where
  | signed (m : Stmt Digest) (σ : Sig)
  | hello (shardNonce : Nonce)
  | reject

/-- Operator variants. `fixedMode` is the patched operator. -/
structure OpMode where
  /-- `true`: `ctx = H(ctx ‖ id ‖ Q)`; `false`: sign the client-supplied context (H1). -/
  workerCtx : Bool
  /-- `true`: session ids mix a fresh operator nonce; `false`: legacy `session_id = ctx` /
      `H(clientNonce)` (C1, C2). -/
  saltedSession : Bool

def fixedMode : OpMode := ⟨true, true⟩

section Model

variable {QId Qry Strip Val Nonce Req Resp Digest Sig PK : Type}

local notation "HInT" => HIn QId Qry Strip Val Nonce Req Resp Digest

/-- Public environment: hash, droplet product, quorum compute, worker task, shard nonce source. -/
structure Env (QId Qry Strip Val Nonce Req Resp Digest : Type) where
  H : HIn QId Qry Strip Val Nonce Req Resp Digest → Digest
  f : Qry → Strip → Val
  g : Nat → Req → Resp
  task : Nat
  rng : Nat → Nonce

local notation "EnvT" => Env QId Qry Strip Val Nonce Req Resp Digest

/-- Context the operator binds. -/
def ctxOf (mode : OpMode) (E : EnvT) (id : QId) (q : Qry) (clientCtx : Digest) : Digest :=
  if mode.workerCtx then E.H (.ctx id q) else clientCtx

def dropletStmt (mode : OpMode) (E : EnvT) (id : QId) (q : Qry) (s : Strip) (clientCtx : Digest)
    (v : Val) (wn : Nat) : Stmt Digest :=
  let ctx := ctxOf mode E id q clientCtx
  let sd := E.H (.strip s)
  ⟨.droplet, if mode.saltedSession then E.H (.sess ctx sd wn) else ctx, (E.task, 0),
    E.H (.pay E.task ctx sd v)⟩

def quorumStmt (mode : OpMode) (E : EnvT) (cn sn : Nonce) (op rnd : Nat) (req : Req)
    (resp : Resp) : Stmt Digest :=
  ⟨.quorum, if mode.saltedSession then E.H (.sessQ cn sn) else E.H (.legacySessQ cn), (op, rnd),
    E.H (.reply op rnd req resp)⟩

/-- What the simulator records for each oracle call: the message and the inputs it came from. -/
inductive Prov (QId Qry Strip Val Nonce Req Resp Digest : Type) where
  | droplet (id : QId) (q : Qry) (s : Strip) (clientCtx : Digest) (v : Val) (wn : Nat)
  | quorum (conn : Nat) (cn sn : Nonce) (op rnd : Nat) (req : Req) (resp : Resp)

local notation "ProvT" => Prov QId Qry Strip Val Nonce Req Resp Digest

structure SignRec (QId Qry Strip Val Nonce Req Resp Digest : Type) where
  msg : Stmt Digest
  prov : Prov QId Qry Strip Val Nonce Req Resp Digest

local notation "RecT" => SignRec QId Qry Strip Val Nonce Req Resp Digest

/-- Stateful operator: worker sequence, connection table, oracle record. -/
structure OpState (QId Qry Strip Val Nonce Req Resp Digest : Type) where
  seq : Nat
  nConns : Nat
  conns : Nat → Option (Nonce × Nonce × Nat)
  recs : List (SignRec QId Qry Strip Val Nonce Req Resp Digest)

local notation "StT" => OpState QId Qry Strip Val Nonce Req Resp Digest

def OpState.init : StT := ⟨0, 0, fun _ => none, []⟩

local notation "QueryT" => Query QId Qry Strip Nonce Req Digest
local notation "ReplyT" => Reply Nonce Digest Sig

/-- One operator step. The secret key is used only through `sign`. -/
def opStep (mode : OpMode) (E : EnvT) (sign : Stmt Digest → Sig) (st : StT) :
    QueryT → StT × ReplyT
  | .droplet id q s cctx =>
    let v := E.f q s
    let m := dropletStmt mode E id q s cctx v st.seq
    ({ st with seq := st.seq + 1, recs := st.recs ++ [⟨m, .droplet id q s cctx v st.seq⟩] },
      .signed m (sign m))
  | .connect cn =>
    let sn := E.rng st.nConns
    ({ st with nConns := st.nConns + 1,
               conns := fun i => if i = st.nConns then some (cn, sn, 1) else st.conns i },
      .hello sn)
  | .round c op rnd req =>
    match st.conns c with
    | none => (st, .reject)
    | some (cn, sn, last) =>
      if last < rnd then
        let resp := E.g op req
        let m := quorumStmt mode E cn sn op rnd req resp
        ({ st with conns := fun i => if i = c then some (cn, sn, rnd) else st.conns i,
                   recs := st.recs ++ [⟨m, .quorum c cn sn op rnd req resp⟩] },
          .signed m (sign m))
      else (st, .reject)

/-! ## 2. The court -/

inductive Witness (QId Qry Strip Val Digest Sig : Type) where
  | equivocation (m₁ : Stmt Digest) (σ₁ : Sig) (m₂ : Stmt Digest) (σ₂ : Sig)
  | dropletFault (m : Stmt Digest) (σ : Sig) (id : QId) (q : Qry) (s : Strip) (v : Val)

local notation "WitT" => Witness QId Qry Strip Val Digest Sig

variable [DecidableEq Digest] [DecidableEq Val]

/-- `CourtVerify(pk, witness) = Slash`. -/
def courtVerify (E : EnvT) (verify : PK → Stmt Digest → Sig → Bool) (pk : PK) : WitT → Bool
  | .equivocation m₁ σ₁ m₂ σ₂ =>
    verify pk m₁ σ₁ && verify pk m₂ σ₂ && decide (m₁.slot = m₂.slot) &&
      decide (m₁.payload ≠ m₂.payload)
  | .dropletFault m σ id q s v =>
    verify pk m σ && decide (m.kind = .droplet) &&
      decide (m.payload = E.H (.pay m.round.1 (E.H (.ctx id q)) (E.H (.strip s)) v)) &&
      decide (v ≠ E.f q s)

/-! ## 3. Adversary, game, reduction -/

/-- An adaptive adversary: next query from the transcript, final witness from the transcript. -/
structure Adversary (QId Qry Strip Val Nonce Req Digest Sig : Type) where
  next : List (Query QId Qry Strip Nonce Req Digest × Reply Nonce Digest Sig) →
    Query QId Qry Strip Nonce Req Digest
  forge : List (Query QId Qry Strip Nonce Req Digest × Reply Nonce Digest Sig) →
    Witness QId Qry Strip Val Digest Sig

local notation "AdvT" => Adversary QId Qry Strip Val Nonce Req Digest Sig

/-- `n` rounds of `A` against the operator with signing function `sign`. -/
def runOp (mode : OpMode) (E : EnvT) (sign : Stmt Digest → Sig) (A : AdvT) :
    Nat → StT × List (QueryT × ReplyT)
  | 0 => (OpState.init, [])
  | n + 1 =>
    let prev := runOp mode E sign A n
    let q := A.next prev.2
    let out := opStep mode E sign prev.1 q
    (out.1, prev.2 ++ [(q, out.2)])

/-- The no-framing game: `A` wins if the court slashes on its witness. -/
def framingGameWins (mode : OpMode) (E : EnvT) (verify : PK → Stmt Digest → Sig → Bool)
    (pk : PK) (sign : Stmt Digest → Sig) (A : AdvT) (n : Nat) : Bool :=
  courtVerify E verify pk (A.forge (runOp mode E sign A n).2)

/-- The oracle's query log: every message `sign` was called on. -/
def oracleLog (mode : OpMode) (E : EnvT) (sign : Stmt Digest → Sig) (A : AdvT) (n : Nat) :
    List (Stmt Digest) :=
  (runOp mode E sign A n).1.recs.map (·.msg)

/-- What the reduction can output. -/
inductive Break (Digest Sig HInput : Type) where
  | forgery (m : Stmt Digest) (σ : Sig)
  | collision (x y : HInput)
  | nonceRepeat (i j : Nat)
  | none

local notation "BreakT" => Break Digest Sig HInT

/-- A valid break against EUF-CMA (log `log`), collision resistance of `H`, or the shard nonces. -/
def Break.Valid (E : EnvT) (verify : PK → Stmt Digest → Sig → Bool) (pk : PK)
    (log : List (Stmt Digest)) : BreakT → Prop
  | .forgery m σ => verify pk m σ = true ∧ m ∉ log
  | .collision x y => x ≠ y ∧ E.H x = E.H y
  | .nonceRepeat i j => i ≠ j ∧ E.rng i = E.rng j
  | .none => False

def findRec (m : Stmt Digest) : List RecT → Option RecT
  | [] => none
  | r :: rs => if r.msg = m then some r else findRec m rs

variable [DecidableEq QId] [DecidableEq Qry] [DecidableEq Strip] [DecidableEq Nonce]
  [DecidableEq Req] [DecidableEq Resp]

/-- Collision/nonce extractor for two honest records on one slot with different payloads. -/
def extractPair (E : EnvT) (r₁ r₂ : RecT) : BreakT :=
  match r₁.prov, r₂.prov with
  | .droplet id₁ q₁ s₁ _ _ wn₁, .droplet id₂ q₂ s₂ _ _ wn₂ =>
    let x₁ : HInT := .sess (E.H (.ctx id₁ q₁)) (E.H (.strip s₁)) wn₁
    let x₂ : HInT := .sess (E.H (.ctx id₂ q₂)) (E.H (.strip s₂)) wn₂
    if x₁ ≠ x₂ then .collision x₁ x₂ else .none
  | .quorum c₁ cn₁ sn₁ _ _ _ _, .quorum c₂ cn₂ sn₂ _ _ _ _ =>
    if (HIn.sessQ cn₁ sn₁ : HInT) ≠ HIn.sessQ cn₂ sn₂ then .collision (.sessQ cn₁ sn₁) (.sessQ cn₂ sn₂)
    else if c₁ ≠ c₂ then .nonceRepeat c₁ c₂ else .none
  | _, _ => .none

/-- Collision extractor for a fault witness against an honest droplet record. -/
def extractFault (E : EnvT) (r : RecT) (task : Nat) (id : QId) (q : Qry) (s : Strip) (v : Val) :
    BreakT :=
  match r.prov with
  | .droplet id₀ q₀ s₀ _ v₀ _ =>
    let x : HInT := .pay task (E.H (.ctx id q)) (E.H (.strip s)) v
    let x₀ : HInT := .pay E.task (E.H (.ctx id₀ q₀)) (E.H (.strip s₀)) v₀
    if x ≠ x₀ then .collision x x₀
    else if (HIn.ctx id q : HInT) ≠ HIn.ctx id₀ q₀ then .collision (.ctx id q) (.ctx id₀ q₀)
    else if (HIn.strip s : HInT) ≠ HIn.strip s₀ then .collision (.strip s) (.strip s₀)
    else .none
  | .quorum .. => .none

/-- Final extraction from the simulator's records and `A`'s witness. -/
def extract (E : EnvT) (recs : List RecT) : WitT → BreakT
  | .equivocation m₁ σ₁ m₂ σ₂ =>
    match findRec m₁ recs with
    | none => .forgery m₁ σ₁
    | some r₁ =>
      match findRec m₂ recs with
      | none => .forgery m₂ σ₂
      | some r₂ => extractPair E r₁ r₂
  | .dropletFault m σ id q s v =>
    match findRec m recs with
    | none => .forgery m σ
    | some r => extractFault E r m.round.1 id q s v

/-- **The reduction `B_frame(A)`.** Its inputs are the public key and a signing oracle; it never
    receives a secret key. It simulates the fixed operator to `A` by forwarding every signature
    request to the oracle, and extracts a break from `A`'s witness. -/
def bFrame (E : EnvT) (A : AdvT) (n : Nat) (_pk : PK) (oracle : Stmt Digest → Sig) : BreakT :=
  let run := runOp fixedMode E oracle A n
  extract E run.1.recs (A.forge run.2)

/-! ## 4. Invariants of the fixed operator -/

/-- The message a record must carry in the fixed mode. -/
def msgOfProv (E : EnvT) : ProvT → Stmt Digest
  | .droplet id q s cctx v wn => dropletStmt fixedMode E id q s cctx v wn
  | .quorum _ cn sn op rnd req resp => quorumStmt fixedMode E cn sn op rnd req resp

/-- Two distinct oracle calls never reuse a worker nonce, nor a round on one connection. -/
def Sep (r₁ r₂ : RecT) : Prop :=
  match r₁.prov, r₂.prov with
  | .droplet _ _ _ _ _ wn₁, .droplet _ _ _ _ _ wn₂ => wn₁ ≠ wn₂
  | .quorum c₁ _ _ _ rnd₁ _ _, .quorum c₂ _ _ _ rnd₂ _ _ => c₁ = c₂ → rnd₁ ≠ rnd₂
  | _, _ => True

omit [DecidableEq Digest] [DecidableEq Val] [DecidableEq QId] [DecidableEq Qry]
  [DecidableEq Strip] [DecidableEq Nonce] [DecidableEq Req] [DecidableEq Resp] in
theorem Sep.symm {r₁ r₂ : RecT} (h : Sep r₁ r₂) : Sep r₂ r₁ := by
  unfold Sep at *
  cases hp₁ : r₁.prov <;> cases hp₂ : r₂.prov <;> rw [hp₁, hp₂] at h <;> simp only at h ⊢
  · exact fun e => h e.symm
  · exact fun hc e => h hc.symm e.symm

/-- Invariant of the fixed operator after any run. -/
structure Inv (E : EnvT) (sign : Stmt Digest → Sig) (st : StT) (tr : List (QueryT × ReplyT)) :
    Prop where
  msg_ok : ∀ r, r ∈ st.recs → r.msg = msgOfProv E r.prov
  drop_ok : ∀ r, r ∈ st.recs → ∀ id q s cctx v wn, r.prov = .droplet id q s cctx v wn →
    v = E.f q s ∧ wn < st.seq
  quo_ok : ∀ r, r ∈ st.recs → ∀ c cn sn op rnd req resp, r.prov = .quorum c cn sn op rnd req resp →
    sn = E.rng c ∧ ∃ last, st.conns c = some (cn, sn, last) ∧ rnd ≤ last
  conn_ok : ∀ c cn sn last, st.conns c = some (cn, sn, last) → sn = E.rng c ∧ c < st.nConns
  sep : ∀ r₁, r₁ ∈ st.recs → ∀ r₂, r₂ ∈ st.recs → r₁.msg.payload ≠ r₂.msg.payload → Sep r₁ r₂
  view_ok : ∀ qr, qr ∈ tr → ∀ m σ, qr.2 = .signed m σ → σ = sign m ∧ m ∈ st.recs.map (·.msg)

omit [DecidableEq Digest] [DecidableEq Val] [DecidableEq QId] [DecidableEq Qry]
  [DecidableEq Strip] [DecidableEq Nonce] [DecidableEq Req] [DecidableEq Resp] in
theorem inv_init (E : EnvT) (sign : Stmt Digest → Sig) : Inv E sign OpState.init [] where
  msg_ok := fun _ h => by cases h
  drop_ok := fun _ h => by cases h
  quo_ok := fun _ h => by cases h
  conn_ok := fun _ _ _ _ h => by cases h
  sep := fun _ h => by cases h
  view_ok := fun _ h => by cases h

omit [DecidableEq Digest] [DecidableEq Val] [DecidableEq QId] [DecidableEq Qry]
  [DecidableEq Strip] [DecidableEq Nonce] [DecidableEq Req] [DecidableEq Resp] in
theorem mem_append_one {α : Type} {x a : α} {l : List α} : x ∈ l ++ [a] ↔ x ∈ l ∨ x = a := by
  simp

omit [DecidableEq Digest] [DecidableEq Val] [DecidableEq QId] [DecidableEq Qry]
  [DecidableEq Strip] [DecidableEq Nonce] [DecidableEq Req] [DecidableEq Resp] in
/-- Adding a record that is `Sep`-separated from every old record preserves `sep`. -/
theorem sep_append {recs : List RecT} (rNew : RecT)
    (hOld : ∀ r₁, r₁ ∈ recs → ∀ r₂, r₂ ∈ recs → r₁.msg.payload ≠ r₂.msg.payload → Sep r₁ r₂)
    (hNew : ∀ r, r ∈ recs → Sep rNew r) :
    ∀ r₁, r₁ ∈ recs ++ [rNew] → ∀ r₂, r₂ ∈ recs ++ [rNew] →
      r₁.msg.payload ≠ r₂.msg.payload → Sep r₁ r₂ := by
  intro r₁ h₁ r₂ h₂ hne
  rcases mem_append_one.mp h₁ with k₁ | e₁ <;> rcases mem_append_one.mp h₂ with k₂ | e₂
  · exact hOld r₁ k₁ r₂ k₂ hne
  · subst e₂; exact (hNew r₁ k₁).symm
  · subst e₁; exact hNew r₂ k₂
  · subst e₁; subst e₂; exact absurd rfl hne

omit [DecidableEq Digest] [DecidableEq Val] [DecidableEq QId] [DecidableEq Qry]
  [DecidableEq Strip] [DecidableEq Nonce] [DecidableEq Req] [DecidableEq Resp] in
theorem view_append {tr : List (QueryT × ReplyT)} {recs recs' : List RecT}
    {sign : Stmt Digest → Sig}
    (hOld : ∀ qr, qr ∈ tr → ∀ m σ, qr.2 = .signed m σ → σ = sign m ∧ m ∈ recs.map (·.msg))
    (hSub : ∀ r, r ∈ recs → r ∈ recs') (qr : QueryT × ReplyT)
    (hNew : ∀ m σ, qr.2 = .signed m σ → σ = sign m ∧ m ∈ recs'.map (·.msg)) :
    ∀ x, x ∈ tr ++ [qr] → ∀ m σ, x.2 = .signed m σ → σ = sign m ∧ m ∈ recs'.map (·.msg) := by
  intro x hx m σ hs
  rcases mem_append_one.mp hx with hx | rfl
  · rcases hOld x hx m σ hs with ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    rcases List.mem_map.mp h2 with ⟨r, hr, hrm⟩
    exact List.mem_map.mpr ⟨r, hSub r hr, hrm⟩
  · exact hNew m σ hs

omit [DecidableEq Digest] [DecidableEq Val] [DecidableEq QId] [DecidableEq Qry]
  [DecidableEq Strip] [DecidableEq Nonce] [DecidableEq Req] [DecidableEq Resp] in
/-- One operator step preserves the invariant. -/
theorem inv_step (E : EnvT) (sign : Stmt Digest → Sig) (st : StT) (tr : List (QueryT × ReplyT))
    (hI : Inv E sign st tr) (q : QueryT) :
    Inv E sign (opStep fixedMode E sign st q).1 (tr ++ [(q, (opStep fixedMode E sign st q).2)]) := by
  cases q with
  | droplet id q s cctx =>
    simp only [opStep]
    let rNew : RecT := ⟨dropletStmt fixedMode E id q s cctx (E.f q s) st.seq,
      .droplet id q s cctx (E.f q s) st.seq⟩
    have hSub : ∀ r, r ∈ st.recs → r ∈ st.recs ++ [rNew] := fun r h => List.mem_append_left _ h
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro r hr
      rcases mem_append_one.mp hr with hr | rfl
      · exact hI.msg_ok r hr
      · rfl
    · intro r hr id' q' s' c' v' wn' hp
      rcases mem_append_one.mp hr with hr | rfl
      · have := hI.drop_ok r hr id' q' s' c' v' wn' hp
        exact ⟨this.1, Nat.lt_succ_of_lt this.2⟩
      · simp only [Prov.droplet.injEq] at hp
        obtain ⟨-, rfl, rfl, -, rfl, rfl⟩ := hp
        exact ⟨rfl, Nat.lt_succ_self _⟩
    · intro r hr c cn sn op rnd req resp hp
      rcases mem_append_one.mp hr with hr | rfl
      · exact hI.quo_ok r hr c cn sn op rnd req resp hp
      · cases hp
    · exact hI.conn_ok
    · apply sep_append rNew hI.sep
      intro r hr
      show Sep ⟨dropletStmt fixedMode E id q s cctx (E.f q s) st.seq,
        .droplet id q s cctx (E.f q s) st.seq⟩ r
      cases hp : r.prov with
      | droplet id' q' s' c' v' wn' =>
        have := (hI.drop_ok r hr id' q' s' c' v' wn' hp).2
        simp only [Sep, hp]
        omega
      | quorum _ _ _ _ _ _ _ => simp only [Sep, hp]
    · apply view_append hI.view_ok hSub
      intro m σ hs
      simp only [Reply.signed.injEq] at hs
      obtain ⟨rfl, rfl⟩ := hs
      exact ⟨rfl, List.mem_map.mpr ⟨rNew, by simp, rfl⟩⟩
  | connect cn =>
    simp only [opStep]
    refine ⟨hI.msg_ok, hI.drop_ok, ?_, ?_, hI.sep, ?_⟩
    · intro r hr c cn' sn op rnd req resp hp
      rcases hI.quo_ok r hr c cn' sn op rnd req resp hp with ⟨hsn, last, hc, hle⟩
      have hlt := (hI.conn_ok c cn' sn last hc).2
      refine ⟨hsn, last, ?_, hle⟩
      simp only
      rw [ite_neg (by omega)]
      exact hc
    · intro c cn' sn last hc
      simp only at hc
      by_cases hcn : c = st.nConns
      · rw [ite_pos hcn] at hc
        simp only [Option.some.injEq, Prod.mk.injEq] at hc
        obtain ⟨-, rfl, -⟩ := hc
        exact ⟨by rw [hcn], by simp only; omega⟩
      · rw [ite_neg hcn] at hc
        have := hI.conn_ok c cn' sn last hc
        exact ⟨this.1, by simp only; omega⟩
    · apply view_append hI.view_ok (fun r h => h)
      intro m σ hs
      cases hs
  | round c op rnd req =>
    simp only [opStep]
    split
    · refine ⟨hI.msg_ok, hI.drop_ok, hI.quo_ok, hI.conn_ok, hI.sep, ?_⟩
      apply view_append hI.view_ok (fun r h => h)
      intro m σ hs
      cases hs
    · next cn sn last hc =>
      by_cases hlt : last < rnd
      · rw [ite_pos hlt]
        simp only
        let rNew : RecT := ⟨quorumStmt fixedMode E cn sn op rnd req (E.g op req),
          .quorum c cn sn op rnd req (E.g op req)⟩
        have hSub : ∀ r, r ∈ st.recs → r ∈ st.recs ++ [rNew] :=
          fun r h => List.mem_append_left _ h
        have hcOk := hI.conn_ok c cn sn last hc
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro r hr
          rcases mem_append_one.mp hr with hr | rfl
          · exact hI.msg_ok r hr
          · rfl
        · intro r hr id' q' s' c' v' wn' hp
          rcases mem_append_one.mp hr with hr | rfl
          · exact hI.drop_ok r hr id' q' s' c' v' wn' hp
          · cases hp
        · intro r hr c' cn' sn' op' rnd' req' resp' hp
          rcases mem_append_one.mp hr with hr | rfl
          · rcases hI.quo_ok r hr c' cn' sn' op' rnd' req' resp' hp with ⟨hsn, last', hc', hle⟩
            refine ⟨hsn, ?_⟩
            by_cases hcc : c' = c
            · subst hcc
              rw [hc] at hc'
              simp only [Option.some.injEq, Prod.mk.injEq] at hc'
              obtain ⟨rfl, rfl, rfl⟩ := hc'
              exact ⟨rnd, by simp, by omega⟩
            · exact ⟨last', by simp only; rw [ite_neg hcc]; exact hc', hle⟩
          · simp only [Prov.quorum.injEq] at hp
            obtain ⟨rfl, rfl, rfl, -, rfl, -, -⟩ := hp
            exact ⟨hcOk.1, rnd, by simp, Nat.le_refl _⟩
        · intro c' cn' sn' last' hc'
          simp only at hc'
          by_cases hcc : c' = c
          · rw [ite_pos hcc] at hc'
            simp only [Option.some.injEq, Prod.mk.injEq] at hc'
            obtain ⟨-, rfl, -⟩ := hc'
            subst hcc
            exact hcOk
          · rw [ite_neg hcc] at hc'
            exact hI.conn_ok c' cn' sn' last' hc'
        · apply sep_append rNew hI.sep
          intro r hr
          show Sep ⟨quorumStmt fixedMode E cn sn op rnd req (E.g op req),
            .quorum c cn sn op rnd req (E.g op req)⟩ r
          cases hp : r.prov with
          | droplet _ _ _ _ _ _ => simp only [Sep, hp]
          | quorum c' cn' sn' op' rnd' req' resp' =>
            simp only [Sep, hp]
            intro hcc
            subst hcc
            rcases hI.quo_ok r hr c cn' sn' op' rnd' req' resp' hp with ⟨-, last', hc', hle⟩
            rw [hc] at hc'
            simp only [Option.some.injEq, Prod.mk.injEq] at hc'
            obtain ⟨-, -, rfl⟩ := hc'
            omega
        · apply view_append hI.view_ok hSub
          intro m σ hs
          simp only [Reply.signed.injEq] at hs
          obtain ⟨rfl, rfl⟩ := hs
          exact ⟨rfl, List.mem_map.mpr ⟨rNew, by simp, rfl⟩⟩
      · rw [ite_neg hlt]
        refine ⟨hI.msg_ok, hI.drop_ok, hI.quo_ok, hI.conn_ok, hI.sep, ?_⟩
        apply view_append hI.view_ok (fun r h => h)
        intro m σ hs
        cases hs

omit [DecidableEq Digest] [DecidableEq Val] [DecidableEq QId] [DecidableEq Qry]
  [DecidableEq Strip] [DecidableEq Nonce] [DecidableEq Req] [DecidableEq Resp] in
theorem inv_run (E : EnvT) (sign : Stmt Digest → Sig) (A : AdvT) :
    ∀ n, Inv E sign (runOp fixedMode E sign A n).1 (runOp fixedMode E sign A n).2
  | 0 => inv_init E sign
  | n + 1 => by
    have ih := inv_run E sign A n
    exact inv_step E sign _ _ ih _

/-! ## 5. Extraction is sound -/

omit [DecidableEq Val] [DecidableEq QId] [DecidableEq Qry]
  [DecidableEq Strip] [DecidableEq Nonce] [DecidableEq Req] [DecidableEq Resp] in
theorem findRec_some {m : Stmt Digest} :
    ∀ {l : List RecT} {r : RecT}, findRec m l = some r → r ∈ l ∧ r.msg = m
  | [], _, h => by cases h
  | x :: xs, r, h => by
    simp only [findRec] at h
    by_cases hx : x.msg = m
    · rw [ite_pos hx] at h; cases h; exact ⟨by simp, hx⟩
    · rw [ite_neg hx] at h
      have := findRec_some h
      exact ⟨by simp [this.1], this.2⟩

omit [DecidableEq Val] [DecidableEq QId] [DecidableEq Qry]
  [DecidableEq Strip] [DecidableEq Nonce] [DecidableEq Req] [DecidableEq Resp] in
theorem findRec_none {m : Stmt Digest} :
    ∀ {l : List RecT}, findRec m l = none → m ∉ l.map (·.msg)
  | [], _ => by simp
  | x :: xs, h => by
    simp only [findRec] at h
    by_cases hx : x.msg = m
    · rw [ite_pos hx] at h; cases h
    · rw [ite_neg hx] at h
      have := findRec_none h
      simp only [List.map_cons, List.mem_cons, not_or]
      exact ⟨fun e => hx e.symm, this⟩

/-- Two honest records on one slot with different payloads give a valid collision or nonce repeat. -/
theorem extractPair_valid (E : EnvT) (verify : PK → Stmt Digest → Sig → Bool) (pk : PK)
    (log : List (Stmt Digest)) (sign : Stmt Digest → Sig) (st : StT)
    (tr : List (QueryT × ReplyT)) (hI : Inv E sign st tr) (r₁ r₂ : RecT)
    (h₁ : r₁ ∈ st.recs) (h₂ : r₂ ∈ st.recs) (hSlot : r₁.msg.slot = r₂.msg.slot)
    (hPay : r₁.msg.payload ≠ r₂.msg.payload) :
    (extractPair E r₁ r₂).Valid E verify pk log := by
  have hSep := hI.sep r₁ h₁ r₂ h₂ hPay
  have hm₁ := hI.msg_ok r₁ h₁
  have hm₂ := hI.msg_ok r₂ h₂
  unfold Sep at hSep
  unfold extractPair
  cases hp₁ : r₁.prov with
  | droplet id₁ q₁ s₁ c₁ v₁ wn₁ =>
    cases hp₂ : r₂.prov with
    | droplet id₂ q₂ s₂ c₂ v₂ wn₂ =>
      rw [hp₁, hp₂] at hSep
      simp only at hSep ⊢
      have hx : (HIn.sess (E.H (.ctx id₁ q₁)) (E.H (.strip s₁)) wn₁ : HInT) ≠
          HIn.sess (E.H (.ctx id₂ q₂)) (E.H (.strip s₂)) wn₂ := by
        intro h; simp only [HIn.sess.injEq] at h; exact hSep h.2.2
      rw [ite_pos hx]
      refine ⟨hx, ?_⟩
      rw [hm₁, hm₂, hp₁, hp₂] at hSlot
      simp only [Stmt.slot, msgOfProv, dropletStmt, fixedMode, ctxOf, ite_true,
        Prod.mk.injEq] at hSlot
      exact hSlot.2.1
    | quorum _ _ _ _ _ _ _ =>
      exfalso
      rw [hm₁, hm₂, hp₁, hp₂] at hSlot
      simp [Stmt.slot, msgOfProv, dropletStmt, quorumStmt] at hSlot
  | quorum c₁ cn₁ sn₁ op₁ rnd₁ req₁ resp₁ =>
    cases hp₂ : r₂.prov with
    | droplet _ _ _ _ _ _ =>
      exfalso
      rw [hm₁, hm₂, hp₁, hp₂] at hSlot
      simp [Stmt.slot, msgOfProv, dropletStmt, quorumStmt] at hSlot
    | quorum c₂ cn₂ sn₂ op₂ rnd₂ req₂ resp₂ =>
      rw [hp₁, hp₂] at hSep
      simp only at hSep ⊢
      have hSlot' := hSlot
      rw [hm₁, hm₂, hp₁, hp₂] at hSlot'
      simp only [Stmt.slot, msgOfProv, quorumStmt, fixedMode, ite_true, Prod.mk.injEq] at hSlot'
      obtain ⟨-, hSess, -, hRnd⟩ := hSlot'
      by_cases hx : (HIn.sessQ cn₁ sn₁ : HInT) ≠ HIn.sessQ cn₂ sn₂
      · rw [ite_pos hx]; exact ⟨hx, hSess⟩
      · rw [ite_neg hx]
        have hx' : cn₁ = cn₂ ∧ sn₁ = sn₂ := by
          by_cases h : (HIn.sessQ cn₁ sn₁ : HInT) = HIn.sessQ cn₂ sn₂
          · simpa using h
          · exact absurd h hx
        by_cases hc : c₁ ≠ c₂
        · rw [ite_pos hc]
          have hq₁ := (hI.quo_ok r₁ h₁ c₁ cn₁ sn₁ op₁ rnd₁ req₁ resp₁ hp₁).1
          have hq₂ := (hI.quo_ok r₂ h₂ c₂ cn₂ sn₂ op₂ rnd₂ req₂ resp₂ hp₂).1
          exact ⟨hc, by rw [← hq₁, ← hq₂, hx'.2]⟩
        · exfalso
          have hcc : c₁ = c₂ := by
            by_cases h : c₁ = c₂
            · exact h
            · exact absurd h hc
          exact hSep hcc hRnd

/-- A fault witness against an honest droplet record gives a valid collision. -/
theorem extractFault_valid (E : EnvT) (verify : PK → Stmt Digest → Sig → Bool) (pk : PK)
    (log : List (Stmt Digest)) (sign : Stmt Digest → Sig) (st : StT)
    (tr : List (QueryT × ReplyT)) (hI : Inv E sign st tr) (r : RecT) (hr : r ∈ st.recs)
    (m : Stmt Digest) (hrm : r.msg = m) (id : QId) (q : Qry) (s : Strip) (v : Val)
    (hKind : m.kind = .droplet)
    (hPay : m.payload = E.H (.pay m.round.1 (E.H (.ctx id q)) (E.H (.strip s)) v))
    (hFault : v ≠ E.f q s) :
    (extractFault E r m.round.1 id q s v).Valid E verify pk log := by
  have hm := hI.msg_ok r hr
  unfold extractFault
  cases hp : r.prov with
  | quorum _ _ _ _ _ _ _ =>
    exfalso
    rw [hp] at hm
    rw [← hrm, hm] at hKind
    simp [msgOfProv, quorumStmt] at hKind
  | droplet id₀ q₀ s₀ c₀ v₀ wn₀ =>
    simp only
    have hv₀ := (hI.drop_ok r hr id₀ q₀ s₀ c₀ v₀ wn₀ hp).1
    rw [hp] at hm
    have hm' : m = dropletStmt fixedMode E id₀ q₀ s₀ c₀ v₀ wn₀ := by rw [← hrm, hm]; rfl
    have hRound : m.round.1 = E.task := by rw [hm']; rfl
    have hPay₀ : m.payload = E.H (.pay E.task (E.H (.ctx id₀ q₀)) (E.H (.strip s₀)) v₀) := by
      rw [hm']; rfl
    rw [hRound] at hPay ⊢
    by_cases hx : (HIn.pay E.task (E.H (.ctx id q)) (E.H (.strip s)) v : HInT) ≠
        HIn.pay E.task (E.H (.ctx id₀ q₀)) (E.H (.strip s₀)) v₀
    · rw [ite_pos hx]; exact ⟨hx, by rw [← hPay, ← hPay₀]⟩
    · rw [ite_neg hx]
      have hxe : E.H (.ctx id q) = E.H (.ctx id₀ q₀) ∧ E.H (.strip s) = E.H (.strip s₀) ∧ v = v₀ := by
        by_cases h : (HIn.pay E.task (E.H (.ctx id q)) (E.H (.strip s)) v : HInT) =
            HIn.pay E.task (E.H (.ctx id₀ q₀)) (E.H (.strip s₀)) v₀
        · simp only [HIn.pay.injEq, true_and] at h; exact h
        · exact absurd h hx
      by_cases hc : (HIn.ctx id q : HInT) ≠ HIn.ctx id₀ q₀
      · rw [ite_pos hc]; exact ⟨hc, hxe.1⟩
      · rw [ite_neg hc]
        have hce : id = id₀ ∧ q = q₀ := by
          by_cases h : (HIn.ctx id q : HInT) = HIn.ctx id₀ q₀
          · simpa using h
          · exact absurd h hc
        by_cases hs : (HIn.strip s : HInT) ≠ HIn.strip s₀
        · rw [ite_pos hs]; exact ⟨hs, hxe.2.1⟩
        · exfalso
          have hse : s = s₀ := by
            by_cases h : (HIn.strip s : HInT) = HIn.strip s₀
            · simpa using h
            · exact absurd h hs
          apply hFault
          rw [hxe.2.2, hv₀, hce.2, hse]

/-! ## 6. Main reduction theorem -/

/-- **`court_no_framing_reduction`.** For every adaptive adversary `A`, number of queries `n`,
    public environment `E` (any hash `H`), verifier, public key and signing oracle: if the court
    slashes the fixed operator on `A`'s witness, then `bFrame E A n pk oracle`, which sees only
    `pk` and the oracle, outputs a valid EUF-CMA forgery against the oracle's query log, a valid
    collision of `H`, or a repeat of the operator's own shard-nonce coins. Every signature in
    `A`'s view is an oracle answer on a logged message. -/
theorem court_no_framing_reduction (E : EnvT) (verify : PK → Stmt Digest → Sig → Bool) (pk : PK)
    (oracle : Stmt Digest → Sig) (A : AdvT) (n : Nat)
    (hWin : framingGameWins fixedMode E verify pk oracle A n = true) :
    (bFrame E A n pk oracle).Valid E verify pk (oracleLog fixedMode E oracle A n) ∧
    (∀ qr, qr ∈ (runOp fixedMode E oracle A n).2 → ∀ m σ, qr.2 = .signed m σ →
      σ = oracle m ∧ m ∈ oracleLog fixedMode E oracle A n) := by
  have hI := inv_run E oracle A n
  refine ⟨?_, hI.view_ok⟩
  unfold framingGameWins at hWin
  dsimp only [bFrame, oracleLog]
  generalize hw : A.forge (runOp fixedMode E oracle A n).2 = w at hWin ⊢
  generalize hst : (runOp fixedMode E oracle A n).1 = st at hI ⊢
  generalize (runOp fixedMode E oracle A n).2 = tr at hI
  cases w with
  | equivocation m₁ σ₁ m₂ σ₂ =>
    simp only [courtVerify, Bool.and_eq_true, decide_eq_true_eq] at hWin
    obtain ⟨⟨⟨hv₁, hv₂⟩, hSlot⟩, hPay⟩ := hWin
    cases hf₁ : findRec m₁ st.recs with
    | none => simp only [extract, hf₁, Break.Valid]; exact ⟨hv₁, findRec_none hf₁⟩
    | some r₁ =>
      cases hf₂ : findRec m₂ st.recs with
      | none => simp only [extract, hf₁, hf₂, Break.Valid]; exact ⟨hv₂, findRec_none hf₂⟩
      | some r₂ =>
        simp only [extract, hf₁, hf₂]
        obtain ⟨hr₁, hm₁⟩ := findRec_some hf₁
        obtain ⟨hr₂, hm₂⟩ := findRec_some hf₂
        apply extractPair_valid E verify pk _ oracle st tr hI r₁ r₂ hr₁ hr₂
        · rw [hm₁, hm₂]; exact hSlot
        · rw [hm₁, hm₂]; exact hPay
  | dropletFault m σ id q s v =>
    simp only [courtVerify, Bool.and_eq_true, decide_eq_true_eq] at hWin
    obtain ⟨⟨⟨hv, hKind⟩, hPay⟩, hFault⟩ := hWin
    cases hf : findRec m st.recs with
    | none => simp only [extract, hf, Break.Valid]; exact ⟨hv, findRec_none hf⟩
    | some r =>
      simp only [extract, hf]
      obtain ⟨hr, hrm⟩ := findRec_some hf
      exact extractFault_valid E verify pk _ oracle st tr hI r hr m hrm id q s v hKind hPay hFault

/-- With an injective shard-nonce source (e.g. the droplet worker's salt ‖ counter), the
    reduction outputs only an EUF-CMA forgery or a hash collision. -/
theorem court_no_framing_reduction_of_injective_rng (E : EnvT)
    (hRng : ∀ i j, E.rng i = E.rng j → i = j)
    (verify : PK → Stmt Digest → Sig → Bool) (pk : PK) (oracle : Stmt Digest → Sig) (A : AdvT)
    (n : Nat) (hWin : framingGameWins fixedMode E verify pk oracle A n = true) :
    (∃ m σ, bFrame E A n pk oracle = .forgery m σ ∧ verify pk m σ = true ∧
        m ∉ oracleLog fixedMode E oracle A n) ∨
    (∃ x y, bFrame E A n pk oracle = .collision x y ∧ x ≠ y ∧ E.H x = E.H y) := by
  have h := (court_no_framing_reduction E verify pk oracle A n hWin).1
  generalize bFrame E A n pk oracle = b at h ⊢
  cases b with
  | forgery m σ => exact Or.inl ⟨m, σ, rfl, h⟩
  | collision x y => exact Or.inr ⟨x, y, rfl, h⟩
  | nonceRepeat i j => exact absurd (hRng i j h.2) h.1
  | none => exact h.elim

/-! ## 7. Separations: the unpatched operators are framed with zero forgeries, zero collisions -/

/-- H1: one query `(id, Q, S, ctx = H(ctx ‖ id ‖ Q'))`, then the fault witness `(id, Q', S, V)`. -/
def h1Adversary (E : EnvT) (id : QId) (q q' : Qry) (s : Strip) (σ₀ : Sig) : AdvT where
  next := fun _ => .droplet id q s (E.H (.ctx id q'))
  forge := fun tr =>
    match tr with
    | [(_, .signed m σ)] => .dropletFault m σ id q' s (E.f q s)
    | _ => .dropletFault ⟨.droplet, E.H (.ctx id q), (0, 0), E.H (.ctx id q)⟩ σ₀ id q' s (E.f q s)

/-- C1: two droplet queries on one client context, for different products. -/
def c1Adversary (id : QId) (q₁ q₂ : Qry) (s₁ s₂ : Strip) (ctx : Digest) (σ₀ : Sig) : AdvT where
  next := fun tr => if tr.length = 0 then .droplet id q₁ s₁ ctx else .droplet id q₂ s₂ ctx
  forge := fun tr =>
    match tr with
    | [(_, .signed m₁ σ₁), (_, .signed m₂ σ₂)] => .equivocation m₁ σ₁ m₂ σ₂
    | _ => .equivocation ⟨.droplet, ctx, (0, 0), ctx⟩ σ₀ ⟨.droplet, ctx, (0, 0), ctx⟩ σ₀

/-- C2: two connections with the same client nonce, then the same op and round on each. -/
def c2Adversary (cn : Nonce) (op : Nat) (req₁ req₂ : Req) (d : Digest) (σ₀ : Sig) : AdvT where
  next := fun tr =>
    if tr.length = 0 then .connect cn
    else if tr.length = 1 then .connect cn
    else if tr.length = 2 then .round 0 op 2 req₁
    else .round 1 op 2 req₂
  forge := fun tr =>
    match tr with
    | [_, _, (_, .signed m₁ σ₁), (_, .signed m₂ σ₂)] => .equivocation m₁ σ₁ m₂ σ₂
    | _ => .equivocation ⟨.quorum, d, (0, 0), d⟩ σ₀ ⟨.quorum, d, (0, 0), d⟩ σ₀

omit [DecidableEq QId] [DecidableEq Qry] [DecidableEq Strip] [DecidableEq Nonce]
  [DecidableEq Req] [DecidableEq Resp] in
/-- **`client_chosen_ctx_breaks_no_framing_zero_forgery`** (H1, C1). An operator that signs the
    client-supplied context:
    1. whatever its session salting, is convicted by the 1-query `h1Adversary` through the
       `DropletSignedResponse` fault path, for EVERY hash `H`, whenever `f Q S ≠ f Q' S`;
    2. with the legacy session id `= ctx`, is convicted by the 2-query `c1Adversary` through
       equivocation, for every injective `H` (no collision exists), whenever `f Q₁ S ≠ f Q₂ S`.
    In both, every witness message is in the oracle log and was signed by the oracle: zero
    forgeries, and zero collisions. -/
theorem client_chosen_ctx_breaks_no_framing_zero_forgery
    (E : EnvT) (verify : PK → Stmt Digest → Sig → Bool) (pk : PK) (oracle : Stmt Digest → Sig)
    (hCorrect : ∀ m, verify pk m (oracle m) = true) (σ₀ : Sig) :
    (∀ (salted : Bool) (id : QId) (q q' : Qry) (s : Strip), E.f q s ≠ E.f q' s →
      let mode : OpMode := ⟨false, salted⟩
      let A := h1Adversary E id q q' s σ₀
      framingGameWins mode E verify pk oracle A 1 = true ∧
      ∃ m σ, A.forge (runOp mode E oracle A 1).2 = .dropletFault m σ id q' s (E.f q s) ∧
        σ = oracle m ∧ m ∈ oracleLog mode E oracle A 1) ∧
    ((∀ x y : HInT, E.H x = E.H y → x = y) →
     ∀ (id : QId) (q₁ q₂ : Qry) (s : Strip) (ctx : Digest), E.f q₁ s ≠ E.f q₂ s →
      let mode : OpMode := ⟨false, false⟩
      let A := c1Adversary id q₁ q₂ s s ctx σ₀
      framingGameWins mode E verify pk oracle A 2 = true ∧
      ∃ m₁ σ₁ m₂ σ₂, A.forge (runOp mode E oracle A 2).2 = .equivocation m₁ σ₁ m₂ σ₂ ∧
        σ₁ = oracle m₁ ∧ σ₂ = oracle m₂ ∧
        m₁ ∈ oracleLog mode E oracle A 2 ∧ m₂ ∈ oracleLog mode E oracle A 2) := by
  refine ⟨?_, ?_⟩
  · intro salted id q q' s hne
    have hF : (h1Adversary E id q q' s σ₀).forge (runOp ⟨false, salted⟩ E oracle
        (h1Adversary E id q q' s σ₀) 1).2 =
        .dropletFault (dropletStmt ⟨false, salted⟩ E id q s (E.H (.ctx id q')) (E.f q s) 0)
          (oracle (dropletStmt ⟨false, salted⟩ E id q s (E.H (.ctx id q')) (E.f q s) 0))
          id q' s (E.f q s) := rfl
    refine ⟨?_, _, _, hF, rfl, ?_⟩
    · unfold framingGameWins
      rw [hF]
      have hk : (dropletStmt ⟨false, salted⟩ E id q s (E.H (.ctx id q')) (E.f q s) 0).kind =
          .droplet := rfl
      have hp : (dropletStmt ⟨false, salted⟩ E id q s (E.H (.ctx id q')) (E.f q s) 0).payload =
          E.H (.pay (dropletStmt ⟨false, salted⟩ E id q s (E.H (.ctx id q')) (E.f q s) 0).round.1
            (E.H (.ctx id q')) (E.H (.strip s)) (E.f q s)) := rfl
      simp only [courtVerify, hCorrect, hk, hp, hne, decide_true, ne_eq, not_false_eq_true,
        Bool.and_self]
    · exact List.mem_map.mpr ⟨_, List.mem_singleton.mpr rfl, rfl⟩
  · intro hInj id q₁ q₂ s ctx hne
    have hF : (c1Adversary (Val := Val) id q₁ q₂ s s ctx σ₀).forge (runOp ⟨false, false⟩ E oracle
        (c1Adversary id q₁ q₂ s s ctx σ₀) 2).2 =
        .equivocation (dropletStmt ⟨false, false⟩ E id q₁ s ctx (E.f q₁ s) 0)
          (oracle (dropletStmt ⟨false, false⟩ E id q₁ s ctx (E.f q₁ s) 0))
          (dropletStmt ⟨false, false⟩ E id q₂ s ctx (E.f q₂ s) 1)
          (oracle (dropletStmt ⟨false, false⟩ E id q₂ s ctx (E.f q₂ s) 1)) := rfl
    refine ⟨?_, _, _, _, _, hF, rfl, rfl, ?_, ?_⟩
    · unfold framingGameWins
      rw [hF]
      have hs : (dropletStmt ⟨false, false⟩ E id q₁ s ctx (E.f q₁ s) 0).slot =
          (dropletStmt ⟨false, false⟩ E id q₂ s ctx (E.f q₂ s) 1).slot := rfl
      have hp : (dropletStmt ⟨false, false⟩ E id q₁ s ctx (E.f q₁ s) 0).payload ≠
          (dropletStmt ⟨false, false⟩ E id q₂ s ctx (E.f q₂ s) 1).payload := by
        intro h
        have h' := hInj _ _ h
        injection h' with _ _ _ hv
        exact hne hv
      simp only [courtVerify, hCorrect, hs, hp, decide_true, ne_eq, not_false_eq_true,
        Bool.and_self]
    · exact List.mem_map.mpr ⟨⟨dropletStmt ⟨false, false⟩ E id q₁ s ctx (E.f q₁ s) 0,
        .droplet id q₁ s ctx (E.f q₁ s) 0⟩, by simp [runOp, opStep, c1Adversary, OpState.init], rfl⟩
    · exact List.mem_map.mpr ⟨⟨dropletStmt ⟨false, false⟩ E id q₂ s ctx (E.f q₂ s) 1,
        .droplet id q₂ s ctx (E.f q₂ s) 1⟩, by simp [runOp, opStep, c1Adversary, OpState.init], rfl⟩

omit [DecidableEq QId] [DecidableEq Qry] [DecidableEq Strip] [DecidableEq Nonce]
  [DecidableEq Req] [DecidableEq Resp] in
/-- **`client_chosen_session_nonce_breaks_no_framing_zero_forgery`** (C1, C2). An operator whose
    session id carries no operator randomness is convicted through equivocation, for every
    injective `H`:
    1. droplet, even with the worker-derived context: the 2-query `c1Adversary` on one
       `(id, Q)` with two strips `S₁, S₂` whose products differ;
    2. quorum: the `c2Adversary` with two connections sharing one client nonce and the same op and
       round with different requests.
    Every witness message is in the oracle log. -/
theorem client_chosen_session_nonce_breaks_no_framing_zero_forgery
    (E : EnvT) (verify : PK → Stmt Digest → Sig → Bool) (pk : PK) (oracle : Stmt Digest → Sig)
    (hCorrect : ∀ m, verify pk m (oracle m) = true) (σ₀ : Sig)
    (hInj : ∀ x y : HInT, E.H x = E.H y → x = y) :
    (∀ (id : QId) (q : Qry) (s₁ s₂ : Strip) (ctx : Digest), s₁ ≠ s₂ →
      let mode : OpMode := ⟨true, false⟩
      let A := c1Adversary id q q s₁ s₂ ctx σ₀
      framingGameWins mode E verify pk oracle A 2 = true ∧
      ∃ m₁ σ₁ m₂ σ₂, A.forge (runOp mode E oracle A 2).2 = .equivocation m₁ σ₁ m₂ σ₂ ∧
        σ₁ = oracle m₁ ∧ σ₂ = oracle m₂ ∧
        m₁ ∈ oracleLog mode E oracle A 2 ∧ m₂ ∈ oracleLog mode E oracle A 2) ∧
    (∀ (workerCtx : Bool) (cn : Nonce) (op : Nat) (req₁ req₂ : Req) (d : Digest), req₁ ≠ req₂ →
      let mode : OpMode := ⟨workerCtx, false⟩
      let A := c2Adversary cn op req₁ req₂ d σ₀
      framingGameWins mode E verify pk oracle A 4 = true ∧
      ∃ m₁ σ₁ m₂ σ₂, A.forge (runOp mode E oracle A 4).2 = .equivocation m₁ σ₁ m₂ σ₂ ∧
        σ₁ = oracle m₁ ∧ σ₂ = oracle m₂ ∧
        m₁ ∈ oracleLog mode E oracle A 4 ∧ m₂ ∈ oracleLog mode E oracle A 4) := by
  refine ⟨?_, ?_⟩
  · intro id q s₁ s₂ ctx hne
    have hF : (c1Adversary (Val := Val) id q q s₁ s₂ ctx σ₀).forge (runOp ⟨true, false⟩ E oracle
        (c1Adversary id q q s₁ s₂ ctx σ₀) 2).2 =
        .equivocation (dropletStmt ⟨true, false⟩ E id q s₁ ctx (E.f q s₁) 0)
          (oracle (dropletStmt ⟨true, false⟩ E id q s₁ ctx (E.f q s₁) 0))
          (dropletStmt ⟨true, false⟩ E id q s₂ ctx (E.f q s₂) 1)
          (oracle (dropletStmt ⟨true, false⟩ E id q s₂ ctx (E.f q s₂) 1)) := rfl
    refine ⟨?_, _, _, _, _, hF, rfl, rfl, ?_, ?_⟩
    · unfold framingGameWins
      rw [hF]
      have hs : (dropletStmt ⟨true, false⟩ E id q s₁ ctx (E.f q s₁) 0).slot =
          (dropletStmt ⟨true, false⟩ E id q s₂ ctx (E.f q s₂) 1).slot := rfl
      have hp : (dropletStmt ⟨true, false⟩ E id q s₁ ctx (E.f q s₁) 0).payload ≠
          (dropletStmt ⟨true, false⟩ E id q s₂ ctx (E.f q s₂) 1).payload := by
        intro h
        have h' := hInj _ _ h
        injection h' with _ _ hsd _
        have h'' := hInj _ _ hsd
        injection h'' with hss
        exact hne hss
      simp only [courtVerify, hCorrect, hs, hp, decide_true, ne_eq, not_false_eq_true,
        Bool.and_self]
    · exact List.mem_map.mpr ⟨⟨dropletStmt ⟨true, false⟩ E id q s₁ ctx (E.f q s₁) 0,
        .droplet id q s₁ ctx (E.f q s₁) 0⟩, by simp [runOp, opStep, c1Adversary, OpState.init], rfl⟩
    · exact List.mem_map.mpr ⟨⟨dropletStmt ⟨true, false⟩ E id q s₂ ctx (E.f q s₂) 1,
        .droplet id q s₂ ctx (E.f q s₂) 1⟩, by simp [runOp, opStep, c1Adversary, OpState.init], rfl⟩
  · intro workerCtx cn op req₁ req₂ d hne
    have hF : (c2Adversary (Val := Val) cn op req₁ req₂ d σ₀).forge (runOp ⟨workerCtx, false⟩ E oracle
        (c2Adversary cn op req₁ req₂ d σ₀) 4).2 =
        .equivocation (quorumStmt ⟨workerCtx, false⟩ E cn (E.rng 0) op 2 req₁ (E.g op req₁))
          (oracle (quorumStmt ⟨workerCtx, false⟩ E cn (E.rng 0) op 2 req₁ (E.g op req₁)))
          (quorumStmt ⟨workerCtx, false⟩ E cn (E.rng 1) op 2 req₂ (E.g op req₂))
          (oracle (quorumStmt ⟨workerCtx, false⟩ E cn (E.rng 1) op 2 req₂ (E.g op req₂))) := rfl
    refine ⟨?_, _, _, _, _, hF, rfl, rfl, ?_, ?_⟩
    · unfold framingGameWins
      rw [hF]
      have hs : (quorumStmt ⟨workerCtx, false⟩ E cn (E.rng 0) op 2 req₁ (E.g op req₁)).slot =
          (quorumStmt ⟨workerCtx, false⟩ E cn (E.rng 1) op 2 req₂ (E.g op req₂)).slot := rfl
      have hp : (quorumStmt ⟨workerCtx, false⟩ E cn (E.rng 0) op 2 req₁ (E.g op req₁)).payload ≠
          (quorumStmt ⟨workerCtx, false⟩ E cn (E.rng 1) op 2 req₂ (E.g op req₂)).payload := by
        intro h
        have h' := hInj _ _ h
        injection h' with _ _ hreq _
        exact hne hreq
      simp only [courtVerify, hCorrect, hs, hp, decide_true, ne_eq, not_false_eq_true,
        Bool.and_self]
    · exact List.mem_map.mpr ⟨⟨quorumStmt ⟨workerCtx, false⟩ E cn (E.rng 0) op 2 req₁ (E.g op req₁),
        .quorum 0 cn (E.rng 0) op 2 req₁ (E.g op req₁)⟩,
        by simp [runOp, opStep, c2Adversary, OpState.init], rfl⟩
    · exact List.mem_map.mpr ⟨⟨quorumStmt ⟨workerCtx, false⟩ E cn (E.rng 1) op 2 req₂ (E.g op req₂),
        .quorum 1 cn (E.rng 1) op 2 req₂ (E.g op req₂)⟩,
        by simp [runOp, opStep, c2Adversary, OpState.init], rfl⟩

end Model

/-! ## 8. Compile-Time Axiom Audit -/

#assert_std_axioms court_no_framing_reduction

#assert_std_axioms court_no_framing_reduction_of_injective_rng

#assert_std_axioms client_chosen_ctx_breaks_no_framing_zero_forgery

#assert_std_axioms client_chosen_session_nonce_breaks_no_framing_zero_forgery

end Dreggference.CourtNoFraming
