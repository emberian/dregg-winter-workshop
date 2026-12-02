-- SPDX-License-Identifier: Apache-2.0 OR MIT
/-!
# Stateful Chunked `Ring71 + OuterLab` Verifier Equivalence, Anti-TOCTOU & Replay Binding

Mechanizes the chunked proof upload and multi-transaction `Ring71 + OuterLab` verification
state machine of `dreggference-wire/src/outer_lab.rs` and `dreggference-program/src/processor.rs`
(`Uninit -> Uploading -> Frozen -> Stepping(0..k) -> Verified | Rejected`):

1. **Chunked-to-Monolithic Equivalence (`chunked_verify_iff_monolithic`)**:
   Any sequence of valid chunk writes (`≤ 960 B` per tx, up to `128 KiB`) followed by buffer freeze
   and bounded-budget `VerifyStep` transitions reaches `Verified` **if and only if** the reassembled
   monolithic byte buffer passes the full `OuterLab` verifier across all rounds and phases.
2. **Anti-TOCTOU Buffer Immutability (`verifyStep_anti_toctou_extract` & `rejects_post_freeze_buffer_mutation`)**:
   Once `Frozen` commits to `buffer_digest = H(encodeDomainTagged(job_id, epoch, proof_kind, buf))`,
   any post-freeze byte mutation either deterministically transitions to `Rejected` or yields an
   explicit `ConcreteHashCollision` in `Type` (via `encodeDomainTagged_injective`).
   Includes `unfrozen_t_reread_admits_toctou_forgery`, modeling the exact `outer_lab.rs:891,1280`
   Ajtai `t_off` re-read attack when `VerifyState` omits `buffer_digest` re-verification.
3. **No Cross-Job / Cross-Slot Replay (`monolithic_unique_job_context` & `rejects_cross_job_replay`)**:
   Domain-separated statement binding uniquely ties every `Verified` state to
   `(job_id, epoch, prompt_hash, response_hash)`.
-/

namespace Dreggference.OuterLabState

set_option autoImplicit false

/-! ## 1. Deployed Wire Constants & `OuterLab` Plan Geometry (`outer_lab.rs`, `protocol.rs`) -/

/-- The 61-bit Riesel prime `p = 2^61 - 2^54 + 1 = 127 * 2^54 + 1` (`dreggference-wire/src/fp.rs:9`). -/
def p61 : Nat := 2287828610704211969

theorem p61_riesel_form : p61 = 2 ^ 61 - 2 ^ 54 + 1 ∧ p61 = 127 * 2 ^ 54 + 1 := by decide

/-- Cyclotomic degree `deg(Phi_71) = 70` and canonical wire bytes `534` (`ring71.rs:12,23`). -/
def deg71 : Nat := 70
def ring71WireBytes : Nat := 534
def jlRows : Nat := 256
def jlCopies : Nat := 3

/-- Chunked PDA upload limits (`dreggference-wire/src/protocol.rs:39-40, 762, 814`). -/
def maxProofChunk : Nat := 960
def maxProofBuffer : Nat := 131072
def proofBufHeaderLen : Nat := 59
def verifyStateHeaderLen : Nat := 54

/-- Proof kinds accepted by `ProofBuffer` (`protocol.rs:143-146`). -/
inductive ProofKind where
  | ring71OuterLab
  | winningTileDispute
  deriving DecidableEq, Repr

def ProofKind.toTag : ProofKind → UInt8
  | .ring71OuterLab => 0
  | .winningTileDispute => 1

theorem ProofKind.toTag_injective {a b : ProofKind} (h : a.toTag = b.toTag) : a = b := by
  cases a <;> cases b <;> first | rfl | cases h

/-- Exact round folding plan from `dreggference-wire/src/outer_lab.rs:43-83`. -/
structure OuterRoundPlan where
  nIn : Nat
  arity : Nat
  bw : Nat
  rankA : Nat
  commitT : Bool
  commitH : Bool
  rankO : Nat
  digitBits : Nat
  digits : Nat
  inBoundSq : Nat
  outBoundSq : Nat
  betaASq : Nat
  betaOSq : Nat
  deriving DecidableEq, Repr

def OuterRoundPlan.numH (rp : OuterRoundPlan) : Nat :=
  rp.arity * (rp.arity + 1) / 2 - 1

def OuterRoundPlan.lenTDigits (rp : OuterRoundPlan) : Nat :=
  if rp.commitT then rp.arity * rp.rankA * rp.digits else 0

def OuterRoundPlan.lenHDigits (rp : OuterRoundPlan) : Nat :=
  if rp.commitH then rp.numH * rp.digits else 0

def OuterRoundPlan.nOut (rp : OuterRoundPlan) : Nat :=
  rp.bw + rp.lenTDigits + rp.lenHDigits

/-- The 8 phases of `OuterLabVerifyState` (`outer_lab.rs:774-783`). -/
inductive VerifyPhaseTag where
  | initLane
  | initAndJl
  | jlCombine
  | roundFoldInit
  | roundFoldCols
  | finalInit
  | finalCols
  | verified
  deriving DecidableEq, Repr

/-! ## 2. Collision-Resistant Hash Abstraction & Injective Domain Separation -/

/-- Abstract 32-byte digest (`[u8; 32]`). -/
abbrev Digest := List UInt8

/-- Concrete hash collision pair in `Type` (`fst ≠ snd` mapping to identical digest). -/
structure ConcreteHashCollision (H : List UInt8 → Digest) where
  fst : List UInt8
  snd : List UInt8
  ne : fst ≠ snd
  eqDigest : H fst = H snd

/-- Collision-resistance predicate (injectivity on concrete domain-tagged preimages). -/
def CollisionFree (H : List UInt8 → Digest) : Prop :=
  ∀ x y : List UInt8, H x = H y → x = y

/-- Canonical 8-byte little-endian encoding of a 64-bit word (`v < 2^64`). -/
def encodeU64LE (v : Nat) : List UInt8 :=
  [ UInt8.ofNat (v % 256),
    UInt8.ofNat ((v / 256) % 256),
    UInt8.ofNat ((v / 65536) % 256),
    UInt8.ofNat ((v / 16777216) % 256),
    UInt8.ofNat ((v / 4294967296) % 256),
    UInt8.ofNat ((v / 1099511627776) % 256),
    UInt8.ofNat ((v / 281474976710656) % 256),
    UInt8.ofNat ((v / 72057594037927936) % 256) ]

def decodeU64LE : List UInt8 → Option Nat
  | [b0, b1, b2, b3, b4, b5, b6, b7] =>
    some (b0.toNat
      + b1.toNat * 256
      + b2.toNat * 65536
      + b3.toNat * 16777216
      + b4.toNat * 4294967296
      + b5.toNat * 1099511627776
      + b6.toNat * 281474976710656
      + b7.toNat * 72057594037927936)
  | _ => none

theorem encodeU64LE_length (v : Nat) : (encodeU64LE v).length = 8 := rfl

theorem uint8_toNat_ofNat_lt {n : Nat} (h : n < 256) : (UInt8.ofNat n).toNat = n := by
  rw [UInt8.toNat_ofNat']
  exact Nat.mod_eq_of_lt h

theorem decodeU64LE_encodeU64LE {v : Nat} (hv : v < 2 ^ 64) :
    decodeU64LE (encodeU64LE v) = some v := by
  dsimp only [encodeU64LE, decodeU64LE]
  rw [uint8_toNat_ofNat_lt (by omega),
      uint8_toNat_ofNat_lt (by omega),
      uint8_toNat_ofNat_lt (by omega),
      uint8_toNat_ofNat_lt (by omega),
      uint8_toNat_ofNat_lt (by omega),
      uint8_toNat_ofNat_lt (by omega),
      uint8_toNat_ofNat_lt (by omega),
      uint8_toNat_ofNat_lt (by omega)]
  congr 1
  omega

theorem encodeU64LE_injective {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64)
    (h : encodeU64LE a = encodeU64LE b) : a = b := by
  have hd := congrArg decodeU64LE h
  rw [decodeU64LE_encodeU64LE ha, decodeU64LE_encodeU64LE hb] at hd
  injection hd

/-- Domain-separated preimage for `Frozen` proof buffer digest:
    `"DRGFBUF1" || u64_le(jobId) || u64_le(epoch) || proofKind || u64_le(buf.length) || buf`. -/
structure DomainTaggedBuffer where
  jobId : Nat
  epoch : Nat
  kind : ProofKind
  payload : List UInt8
  deriving DecidableEq, Repr

def DomainTaggedBuffer.WellFormed (d : DomainTaggedBuffer) : Prop :=
  d.jobId < 2 ^ 64 ∧ d.epoch < 2 ^ 64 ∧ d.payload.length < 2 ^ 64

def domainPrefixMagic : List UInt8 := [0x44, 0x52, 0x47, 0x46, 0x42, 0x55, 0x46, 0x31] -- "DRGFBUF1"

def encodeDomainTagged (d : DomainTaggedBuffer) : List UInt8 :=
  domainPrefixMagic
    ++ (encodeU64LE d.jobId
    ++ (encodeU64LE d.epoch
    ++ ([d.kind.toTag]
    ++ (encodeU64LE d.payload.length
    ++ d.payload))))

def hashDomainTagged (H : List UInt8 → Digest) (d : DomainTaggedBuffer) : Digest :=
  H (encodeDomainTagged d)

theorem append_eq_of_len_eq {α : Type} :
    ∀ {xs₁ xs₂ ys₁ ys₂ : List α},
      xs₁.length = xs₂.length → xs₁ ++ ys₁ = xs₂ ++ ys₂ → xs₁ = xs₂ ∧ ys₁ = ys₂
  | [], [], _, _, _, h => ⟨rfl, h⟩
  | _ :: _, [], _, _, hlen, _ => absurd hlen (by simp)
  | [], _ :: _, _, _, hlen, _ => absurd hlen (by simp)
  | x₁ :: xs₁, x₂ :: xs₂, ys₁, ys₂, hlen, h => by
    simp only [List.cons_append, List.cons.injEq] at h
    have hlen' : xs₁.length = xs₂.length := by simp at hlen; exact hlen
    have ih := append_eq_of_len_eq hlen' h.2
    exact ⟨by rw [h.1, ih.1], ih.2⟩

/-- **Injectivity of Concrete Domain-Separated Prefix Encoding**:
    Distinct `(jobId, epoch, kind, payload)` tuples NEVER collide prior to hashing. -/
theorem encodeDomainTagged_injective {a b : DomainTaggedBuffer}
    (ha : a.WellFormed) (hb : b.WellFormed)
    (h : encodeDomainTagged a = encodeDomainTagged b) : a = b := by
  unfold encodeDomainTagged at h
  have h0 := (append_eq_of_len_eq (rfl : domainPrefixMagic.length = domainPrefixMagic.length) h).2
  have h1 := append_eq_of_len_eq (by rw [encodeU64LE_length, encodeU64LE_length]) h0
  have hJob : a.jobId = b.jobId := encodeU64LE_injective ha.1 hb.1 h1.1
  have h2 := append_eq_of_len_eq (by rw [encodeU64LE_length, encodeU64LE_length]) h1.2
  have hEp : a.epoch = b.epoch := encodeU64LE_injective ha.2.1 hb.2.1 h2.1
  have hCons := h2.2
  simp only [List.singleton_append] at hCons
  injection hCons with hTag hTail
  have hKind : a.kind = b.kind := ProofKind.toTag_injective hTag
  have h4 := append_eq_of_len_eq (by rw [encodeU64LE_length, encodeU64LE_length]) hTail
  have hPay : a.payload = b.payload := h4.2
  cases a; cases b
  simp only at hJob hEp hKind hPay
  subst hJob; subst hEp; subst hKind; subst hPay
  rfl

/-! ## 3. Job Context Binding & Multi-Tx `OuterLab` Verifier State Machine -/

/-- Domain-separated job context binding `(job_id, epoch, prompt_hash, response_hash)`. -/
structure JobContext where
  jobId : Nat
  epoch : Nat
  promptHash : Digest
  responseHash : Digest
  deriving DecidableEq, Repr

/-- Parsed `OuterLabStatement` binding header at the start of `ProofBuffer` (`outer_lab.rs:442-462`). -/
structure StatementHeader where
  jobId : Nat
  epoch : Nat
  promptHash : Digest
  responseHash : Digest
  rounds : List OuterRoundPlan
  deriving DecidableEq, Repr

def StatementHeader.MatchesContext (stmt : StatementHeader) (ctx : JobContext) : Bool :=
  decide (stmt.jobId = ctx.jobId ∧ stmt.epoch = ctx.epoch ∧
          stmt.promptHash = ctx.promptHash ∧ stmt.responseHash = ctx.responseHash)

/-- Parameterization of `OuterLabVerifyState`'s per-unit checks over an immutable buffer:
    - `parseStmt`: extracts `StatementHeader` from `ProofBuffer` prefix (`OuterLabStatement::parse_prefix`)
    - `totalUnits`: positive count of deterministic verification work units across all rounds/phases
    - `checkUnit`: deterministic boolean verification predicate for unit `u < totalUnits` -/
structure OuterLabVerifierSpec where
  parseStmt : List UInt8 → Option StatementHeader
  totalUnits : StatementHeader → List UInt8 → Nat
  totalUnits_pos : ∀ stmt buf, 0 < totalUnits stmt buf
  checkUnit : StatementHeader → List UInt8 → Nat → Bool

/-- Contiguous range check `∀ u ∈ [start, start + count), f u = true`. -/
def checkRange (f : Nat → Bool) : Nat → Nat → Bool
  | _, 0 => true
  | start, count + 1 => f start && checkRange f (start + 1) count

theorem checkRange_add (f : Nat → Bool) (start a b : Nat) :
    checkRange f start (a + b) = (checkRange f start a && checkRange f (start + a) b) := by
  induction a generalizing start with
  | zero => simp [checkRange]
  | succ a ih =>
    rw [Nat.succ_add, checkRange, checkRange, ih (start + 1), Bool.and_assoc]
    have hshift : start + 1 + a = start + (a + 1) := by omega
    rw [hshift]

/-- **Monolithic `OuterLab` Verifier (`verify_all`)**:
    Checks buffer bounds (`0 < buf.length ≤ maxProofBuffer`), statement header binding to `ctx`,
    and all `totalUnits` verification steps from `0` to `totalUnits`. -/
def monolithicVerify (spec : OuterLabVerifierSpec) (ctx : JobContext) (buf : List UInt8) : Bool :=
  decide (0 < buf.length ∧ buf.length ≤ maxProofBuffer) &&
  match spec.parseStmt buf with
  | none => false
  | some stmt =>
    stmt.MatchesContext ctx &&
    checkRange (spec.checkUnit stmt buf) 0 (spec.totalUnits stmt buf)

/-- On-chain state of the chunked `ProofBuffer` + `VerifyState` PDA machine:
    `Uninit -> Uploading -> Frozen -> Stepping(cursor) -> Verified | Rejected`. -/
inductive VerifierMachineState where
  | uninit
  | uploading (jobId epoch : Nat) (kind : ProofKind) (uploader totalLen : Nat) (buf : List UInt8)
  | frozen (jobId epoch : Nat) (kind : ProofKind) (uploader totalLen : Nat)
      (buf : List UInt8) (bufferDigest : Digest)
  | stepping (jobId epoch : Nat) (kind : ProofKind) (uploader totalLen : Nat)
      (ctx : JobContext) (buf : List UInt8) (bufferDigest : Digest) (completedUnits : Nat)
  | verified (jobId epoch : Nat) (kind : ProofKind) (ctx : JobContext) (bufferDigest : Digest)
  | rejected
  deriving DecidableEq, Repr

/-- Instructions driving the chunked upload and multi-tx verification state machine. -/
inductive MachineIx where
  | initBuffer (jobId epoch : Nat) (kind : ProofKind) (uploader totalLen : Nat)
  | appendChunk (jobId uploader offset : Nat) (chunk : List UInt8)
  | freezeBuffer (jobId uploader : Nat)
  | verifyStep (ctx : JobContext) (uploader : Nat) (liveBuf : List UInt8) (workBudget : Nat)

/-- Single-instruction transition function enforcing contiguous chunked writes, explicit freeze
    with domain-separated `bufferDigest`, and per-step `bufferDigest` + `JobContext` re-verification. -/
def stepMachine (H : List UInt8 → Digest) (spec : OuterLabVerifierSpec)
    (st : VerifierMachineState) (ix : MachineIx) : VerifierMachineState :=
  match st, ix with
  | .uninit, .initBuffer jobId epoch kind uploader totalLen =>
    if 0 < totalLen ∧ totalLen ≤ maxProofBuffer ∧ jobId < 2 ^ 64 ∧ epoch < 2 ^ 64 then
      .uploading jobId epoch kind uploader totalLen []
    else
      .rejected
  | .uploading jobId epoch kind uploader totalLen buf, .appendChunk jId up offset chunk =>
    if jId = jobId ∧ up = uploader ∧ 0 < chunk.length ∧ chunk.length ≤ maxProofChunk ∧
       offset = buf.length ∧ buf.length + chunk.length ≤ totalLen then
      .uploading jobId epoch kind uploader totalLen (buf ++ chunk)
    else
      .rejected
  | .uploading jobId epoch kind uploader totalLen buf, .freezeBuffer jId up =>
    if jId = jobId ∧ up = uploader ∧ buf.length = totalLen then
      let dig := hashDomainTagged H ⟨jobId, epoch, kind, buf⟩
      .frozen jobId epoch kind uploader totalLen buf dig
    else
      .rejected
  | .frozen jobId epoch kind uploader totalLen buf dig, .verifyStep ctx up liveBuf workBudget =>
    if up = uploader ∧ kind = .ring71OuterLab ∧
       ctx.jobId = jobId ∧ ctx.epoch = epoch ∧
       hashDomainTagged H ⟨jobId, epoch, kind, liveBuf⟩ = dig then
      match spec.parseStmt liveBuf with
      | none => .rejected
      | some stmt =>
        if stmt.MatchesContext ctx then
          let tot := spec.totalUnits stmt liveBuf
          let stepCount := min tot (max 1 workBudget)
          if checkRange (spec.checkUnit stmt liveBuf) 0 stepCount then
            if stepCount = tot then
              .verified jobId epoch kind ctx dig
            else
              .stepping jobId epoch kind uploader totalLen ctx buf dig stepCount
          else
            .rejected
        else
          .rejected
    else
      .rejected
  | .stepping jobId epoch kind uploader totalLen ctx buf dig pos, .verifyStep ctx' up liveBuf workBudget =>
    if up = uploader ∧ kind = .ring71OuterLab ∧ ctx' = ctx ∧
       hashDomainTagged H ⟨jobId, epoch, kind, liveBuf⟩ = dig then
      match spec.parseStmt liveBuf with
      | none => .rejected
      | some stmt =>
        if stmt.MatchesContext ctx then
          let tot := spec.totalUnits stmt liveBuf
          if pos < tot then
            let run := min (tot - pos) (max 1 workBudget)
            if checkRange (spec.checkUnit stmt liveBuf) pos run then
              if pos + run = tot then
                .verified jobId epoch kind ctx dig
              else
                .stepping jobId epoch kind uploader totalLen ctx buf dig (pos + run)
            else
              .rejected
          else
            .rejected
        else
          .rejected
    else
      .rejected
  | _, _ => .rejected

def runMachine (H : List UInt8 → Digest) (spec : OuterLabVerifierSpec) :
    VerifierMachineState → List MachineIx → VerifierMachineState
  | st, [] => st
  | st, ix :: rest => runMachine H spec (stepMachine H spec st ix) rest

theorem runMachine_append (H : List UInt8 → Digest) (spec : OuterLabVerifierSpec)
    (st : VerifierMachineState) (xs ys : List MachineIx) :
    runMachine H spec st (xs ++ ys) = runMachine H spec (runMachine H spec st xs) ys := by
  induction xs generalizing st with
  | nil => rfl
  | cons x xs ih => exact ih (stepMachine H spec st x)

theorem rejected_absorbing (H : List UInt8 → Digest) (spec : OuterLabVerifierSpec)
    (ix : MachineIx) : stepMachine H spec .rejected ix = .rejected := by
  cases ix <;> rfl

theorem verified_terminal_to_rejected (H : List UInt8 → Digest) (spec : OuterLabVerifierSpec)
    (j e : Nat) (k : ProofKind) (c : JobContext) (d : Digest) (ix : MachineIx) :
    stepMachine H spec (.verified j e k c d) ix = .rejected := by
  cases ix <;> rfl

/-! ## 4. Anti-TOCTOU Buffer Immutability & Explicit Forgery Counterexample -/

/-- Outcome of feeding `liveBuf` into `verifyStep` against a `Frozen` state. -/
inductive PostFreezeStepOutcome (H : List UInt8 → Digest)
    (frozenBuf liveBuf : List UInt8) (nextState : VerifierMachineState) : Type where
  | intact (hEq : liveBuf = frozenBuf)
  | rejectedStep (hRej : nextState = .rejected)
  | hashCollision (col : ConcreteHashCollision H)

/-- **Anti-TOCTOU Buffer Immutability with Computable Collision Extraction**:
    Once `Frozen` commits to `dig = hashDomainTagged H ⟨jobId, epoch, kind, frozenBuf⟩`, ANY
    `verifyStep` with `liveBuf` (`liveBuf.length < 2^64`) either uses the exact unmodified
    `frozenBuf`, immediately transitions to `.rejected`, or yields a concrete `ConcreteHashCollision H`
    in `Type`! -/
def verifyStep_anti_toctou_extract (H : List UInt8 → Digest) (spec : OuterLabVerifierSpec)
    (uploader totalLen : Nat) {jobId epoch : Nat} {kind : ProofKind}
    {frozenBuf liveBuf : List UInt8} {dig : Digest}
    (hDig : dig = hashDomainTagged H ⟨jobId, epoch, kind, frozenBuf⟩)
    (hJ : jobId < 2 ^ 64) (hE : epoch < 2 ^ 64)
    (hFrozenLen : frozenBuf.length < 2 ^ 64)
    (hLiveLen : liveBuf.length < 2 ^ 64)
    (ctx : JobContext) (up : Nat) (workBudget : Nat) :
    PostFreezeStepOutcome H frozenBuf liveBuf
      (stepMachine H spec (.frozen jobId epoch kind uploader totalLen frozenBuf dig)
        (.verifyStep ctx up liveBuf workBudget)) :=
  if hEq : liveBuf = frozenBuf then
    .intact hEq
  else
    if hGuard : up = uploader ∧ kind = .ring71OuterLab ∧
        ctx.jobId = jobId ∧ ctx.epoch = epoch ∧
        hashDomainTagged H ⟨jobId, epoch, kind, liveBuf⟩ = dig then
      let preLive : DomainTaggedBuffer := ⟨jobId, epoch, kind, liveBuf⟩
      let preFrozen : DomainTaggedBuffer := ⟨jobId, epoch, kind, frozenBuf⟩
      have hPreNe : encodeDomainTagged preLive ≠ encodeDomainTagged preFrozen := by
        intro hEncEq
        have hStructEq := encodeDomainTagged_injective
          ⟨hJ, hE, hLiveLen⟩ ⟨hJ, hE, hFrozenLen⟩ hEncEq
        have hPayEq : liveBuf = frozenBuf := congrArg DomainTaggedBuffer.payload hStructEq
        exact hEq hPayEq
      have hHashEq : H (encodeDomainTagged preLive) = H (encodeDomainTagged preFrozen) :=
        hGuard.2.2.2.2.trans hDig
      .hashCollision ⟨encodeDomainTagged preLive, encodeDomainTagged preFrozen, hPreNe, hHashEq⟩
    else
      .rejectedStep (by
        dsimp only [stepMachine]
        split
        · rename_i hc; exact False.elim (hGuard hc)
        · rfl)

/-- **Ideal Anti-TOCTOU Corollary (`rejects_post_freeze_buffer_mutation`)**:
    Under a collision-free hash `H`, ANY post-freeze byte modification (`liveBuf ≠ frozenBuf`)
    deterministically transitions `stepMachine` to `.rejected`. -/
theorem rejects_post_freeze_buffer_mutation (H : List UInt8 → Digest) (hCF : CollisionFree H)
    (spec : OuterLabVerifierSpec)
    {jobId epoch uploader totalLen : Nat} {kind : ProofKind}
    {frozenBuf liveBuf : List UInt8} {dig : Digest}
    (hDig : dig = hashDomainTagged H ⟨jobId, epoch, kind, frozenBuf⟩)
    (hJ : jobId < 2 ^ 64) (hE : epoch < 2 ^ 64)
    (hFrozenLen : frozenBuf.length < 2 ^ 64)
    (hLiveLen : liveBuf.length < 2 ^ 64)
    (hMut : liveBuf ≠ frozenBuf)
    (ctx : JobContext) (up : Nat) (workBudget : Nat) :
    stepMachine H spec (.frozen jobId epoch kind uploader totalLen frozenBuf dig)
      (.verifyStep ctx up liveBuf workBudget) = .rejected := by
  let out := verifyStep_anti_toctou_extract H spec uploader totalLen hDig hJ hE hFrozenLen hLiveLen ctx up workBudget
  cases out with
  | intact hEq => exact False.elim (hMut hEq)
  | rejectedStep hRej => exact hRej
  | hashCollision col => exact False.elim (col.ne (hCF col.fst col.snd col.eqDigest))

/-- Same anti-TOCTOU guarantee on every intermediate `Stepping` transition! -/
theorem rejects_stepping_buffer_mutation (H : List UInt8 → Digest) (hCF : CollisionFree H)
    (spec : OuterLabVerifierSpec)
    {jobId epoch uploader totalLen pos : Nat} {kind : ProofKind}
    {ctx ctx' : JobContext} {frozenBuf liveBuf : List UInt8} {dig : Digest}
    (hDig : dig = hashDomainTagged H ⟨jobId, epoch, kind, frozenBuf⟩)
    (hJ : jobId < 2 ^ 64) (hE : epoch < 2 ^ 64)
    (hFrozenLen : frozenBuf.length < 2 ^ 64)
    (hLiveLen : liveBuf.length < 2 ^ 64)
    (hMut : liveBuf ≠ frozenBuf)
    (up : Nat) (workBudget : Nat) :
    stepMachine H spec (.stepping jobId epoch kind uploader totalLen ctx frozenBuf dig pos)
      (.verifyStep ctx' up liveBuf workBudget) = .rejected := by
  dsimp only [stepMachine]
  by_cases hGuard : up = uploader ∧ kind = .ring71OuterLab ∧ ctx' = ctx ∧
      hashDomainTagged H ⟨jobId, epoch, kind, liveBuf⟩ = dig
  · exfalso
    have hHashEq : H (encodeDomainTagged ⟨jobId, epoch, kind, liveBuf⟩) =
        H (encodeDomainTagged ⟨jobId, epoch, kind, frozenBuf⟩) :=
      hGuard.2.2.2.trans hDig
    have hEncEq := hCF _ _ hHashEq
    have hStructEq : (⟨jobId, epoch, kind, liveBuf⟩ : DomainTaggedBuffer) =
        ⟨jobId, epoch, kind, frozenBuf⟩ :=
      encodeDomainTagged_injective ⟨hJ, hE, hLiveLen⟩ ⟨hJ, hE, hFrozenLen⟩ hEncEq
    have hPayEq : liveBuf = frozenBuf := by injection hStructEq
    exact hMut hPayEq
  · simp [hGuard]

/-! ### Explicit Counterexample: Why Skipping Freeze / `buffer_digest` Permits Proof Forgery

Models the exact `outer_lab.rs:891,1280` + `processor.rs:1214` vulnerability:
In `step_init_and_jl`, the verifier checks the public commitment `(t0 = 0, t1 = 0)` and absorbs it
into the Fiat-Shamir transcript to squeeze challenge `chal = (t0 + t1 + 7) % p61` WITHOUT storing
`(t0, t1)` or `buffer_digest` in `VerifyState`. In `step_final_init`, the verifier re-reads
`(t0', t1', z')` from `ProofBuffer` and checks norm `z' ≤ 1`, linear lane `z' = 1` (false statement
under zero commitment!), `t1' = 0`, and Ajtai folding `(t0' + chal * t1') % p61 = (2 * z') % p61`. -/

structure FoldingToyBuffer where
  t0 : Nat
  t1 : Nat
  z : Nat
  deriving DecidableEq, Repr

def step1CheckAndSqueeze (buf : FoldingToyBuffer) : Option Nat :=
  if buf.t0 = 0 ∧ buf.t1 = 0 then
    some ((buf.t0 + buf.t1 + 7) % p61)
  else
    none

def step2RereadVerify (chal : Nat) (buf : FoldingToyBuffer) : Bool :=
  decide (buf.z ≤ 1 ∧ buf.z = 1 ∧ buf.t1 = 0 ∧ (buf.t0 + chal * buf.t1) % p61 = (2 * buf.z) % p61)

def monolithicToyVerify (buf : FoldingToyBuffer) : Bool :=
  match step1CheckAndSqueeze buf with
  | none => false
  | some chal => step2RereadVerify chal buf

def unfrozenTwoTxVerify (bufStep1 bufStep2 : FoldingToyBuffer) : Bool :=
  match step1CheckAndSqueeze bufStep1 with
  | none => false
  | some chal => step2RereadVerify chal bufStep2

/-- **Explicit Counterexample Theorem (`unfrozen_t_reread_admits_toctou_forgery`)**:
    1. No static monolithic buffer can ever pass verification (`∀ b, monolithicToyVerify b = false`);
    2. Yet skipping freeze / `buffer_digest` re-check allows an attacker who mutates `bufStep1 -> bufStep2`
       between Step 1 and Step 2 to forge a `Verified` outcome (`true`)! -/
theorem unfrozen_t_reread_admits_toctou_forgery :
    (∀ b : FoldingToyBuffer, monolithicToyVerify b = false) ∧
    (∃ b1 b2 : FoldingToyBuffer, unfrozenTwoTxVerify b1 b2 = true) := by
  constructor
  · intro b
    unfold monolithicToyVerify step1CheckAndSqueeze step2RereadVerify
    by_cases h1 : b.t0 = 0 ∧ b.t1 = 0
    · rcases h1 with ⟨ht0, ht1⟩
      simp only [ht0, ht1, and_self, ↓reduceIte, decide_eq_false_iff_not]
      rintro ⟨_, hz1, _, hEq⟩
      rw [hz1] at hEq
      have hp : (0 + (0 + 0 + 7) % p61 * 0) % p61 = 0 := by simp
      have hr : 2 * 1 % p61 = 2 := by decide
      rw [hp, hr] at hEq
      exact absurd hEq (by decide)
    · simp [h1]
  · refine ⟨⟨0, 0, 0⟩, ⟨2, 0, 1⟩, ?_⟩
    decide

/-! ## 5. Chunked-to-Monolithic Equivalence Proof (`chunked_verify_iff_monolithic`) -/

/-- Execute a list of contiguous chunk appends starting from `Uploading ... acc`. -/
def buildAppendIxs (jobId uploader : Nat) : Nat → List (List UInt8) → List MachineIx
  | _, [] => []
  | off, c :: cs => .appendChunk jobId uploader off c :: buildAppendIxs jobId uploader (off + c.length) cs

/-- Valid chunk decomposition of `fullBuf`: non-empty chunks each `≤ maxProofChunk`. -/
def ValidChunks (chunks : List (List UInt8)) : Prop :=
  ∀ c ∈ chunks, 0 < c.length ∧ c.length ≤ maxProofChunk

def flattenChunks : List (List UInt8) → List UInt8
  | [] => []
  | c :: cs => c ++ flattenChunks cs

/-- Running `buildAppendIxs` over `ValidChunks` reassembles `acc ++ flattenChunks chunks` cleanly. -/
theorem run_buildAppendIxs_exact (H : List UInt8 → Digest) (spec : OuterLabVerifierSpec)
    (jobId epoch uploader totalLen : Nat) (kind : ProofKind) :
    ∀ (chunks : List (List UInt8)) (acc : List UInt8),
      ValidChunks chunks →
      acc.length + (flattenChunks chunks).length ≤ totalLen →
      runMachine H spec (.uploading jobId epoch kind uploader totalLen acc)
        (buildAppendIxs jobId uploader acc.length chunks) =
      .uploading jobId epoch kind uploader totalLen (acc ++ flattenChunks chunks)
  | [], acc, _, _ => by simp [buildAppendIxs, flattenChunks, runMachine]
  | c :: cs, acc, hValid, hFit => by
    have hc := hValid c (List.mem_cons_self ..)
    have hcs : ValidChunks cs := fun x hx => hValid x (List.mem_cons_of_mem _ hx)
    simp only [flattenChunks, List.length_append] at hFit
    have hStepFit : acc.length + c.length ≤ totalLen := by omega
    dsimp only [buildAppendIxs, runMachine, stepMachine]
    have hCond : jobId = jobId ∧ uploader = uploader ∧ 0 < c.length ∧
        c.length ≤ maxProofChunk ∧ acc.length = acc.length ∧ acc.length + c.length ≤ totalLen :=
      ⟨rfl, rfl, hc.1, hc.2, rfl, hStepFit⟩
    simp only [hCond, and_self, ↓reduceIte]
    have hLen : (acc ++ c).length = acc.length + c.length := List.length_append ..
    rw [← hLen]
    have hRemFit : (acc ++ c).length + (flattenChunks cs).length ≤ totalLen := by
      rw [hLen]; omega
    rw [run_buildAppendIxs_exact H spec jobId epoch uploader totalLen kind cs (acc ++ c) hcs hRemFit]
    simp [flattenChunks, List.append_assoc]

/-- Pure structural fuel slicer splitting any `List UInt8` into `≤ chunkCap` chunks. -/
def sliceAux (chunkCap : Nat) : Nat → List UInt8 → List (List UInt8)
  | 0, _ => []
  | _ + 1, [] => []
  | fuel + 1, b :: bs =>
    (b :: bs).take chunkCap :: sliceAux chunkCap fuel ((b :: bs).drop chunkCap)

def sliceIntoChunks (chunkCap : Nat) (xs : List UInt8) : List (List UInt8) :=
  sliceAux chunkCap xs.length xs

theorem flatten_sliceAux {chunkCap : Nat} (hCap : 0 < chunkCap) :
    ∀ (fuel : Nat) (xs : List UInt8), xs.length ≤ fuel → flattenChunks (sliceAux chunkCap fuel xs) = xs
  | 0, [], _ => rfl
  | 0, _ :: _, hLen => absurd hLen (by simp)
  | _ + 1, [], _ => rfl
  | fuel + 1, b :: bs, hLen => by
    dsimp only [sliceAux, flattenChunks]
    have hDropLen : ((b :: bs).drop chunkCap).length ≤ fuel := by
      simp [List.length_drop] at hLen ⊢
      omega
    rw [flatten_sliceAux hCap fuel ((b :: bs).drop chunkCap) hDropLen]
    exact List.take_append_drop chunkCap (b :: bs)

theorem flatten_sliceIntoChunks {chunkCap : Nat} (hCap : 0 < chunkCap) (xs : List UInt8) :
    flattenChunks (sliceIntoChunks chunkCap xs) = xs :=
  flatten_sliceAux hCap xs.length xs (Nat.le_refl _)

theorem validChunks_sliceAux :
    ∀ (fuel : Nat) (xs : List UInt8), ValidChunks (sliceAux maxProofChunk fuel xs)
  | 0, _ => by intro c hc; cases hc
  | _ + 1, [] => by intro c hc; cases hc
  | fuel + 1, b :: bs => by
    dsimp only [sliceAux]
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hMem
    · constructor
      · simp [List.length_take]; unfold maxProofChunk; omega
      · simp [List.length_take]; exact Nat.min_le_left _ _
    · exact validChunks_sliceAux fuel ((b :: bs).drop maxProofChunk) c hMem

theorem validChunks_sliceIntoChunks (xs : List UInt8) :
    ValidChunks (sliceIntoChunks maxProofChunk xs) :=
  validChunks_sliceAux xs.length xs

/-- Stepping from `Stepping ... pos` with unit budget `1` `rem` times completes `checkRange` to `tot`. -/
theorem run_unit_steps_to_verified (H : List UInt8 → Digest) (spec : OuterLabVerifierSpec)
    (jobId epoch uploader totalLen : Nat) (ctx : JobContext) (buf : List UInt8) (dig : Digest)
    (stmt : StatementHeader)
    (hDig : hashDomainTagged H ⟨jobId, epoch, .ring71OuterLab, buf⟩ = dig)
    (hParse : spec.parseStmt buf = some stmt)
    (hCtx : stmt.MatchesContext ctx = true) :
    ∀ (rem pos : Nat),
      0 < rem →
      pos + rem = spec.totalUnits stmt buf →
      checkRange (spec.checkUnit stmt buf) pos rem = true →
      runMachine H spec
        (.stepping jobId epoch .ring71OuterLab uploader totalLen ctx buf dig pos)
        (List.replicate rem (.verifyStep ctx uploader buf 1)) =
      .verified jobId epoch .ring71OuterLab ctx dig
  | 0, _, hPos, _, _ => absurd hPos (by omega)
  | 1, pos, _, hTot, hChk => by
    have hLt : pos < spec.totalUnits stmt buf := by omega
    have hMin : min (spec.totalUnits stmt buf - pos) 1 = 1 := by omega
    dsimp only [List.replicate, runMachine, stepMachine]
    have hMax : max 1 1 = 1 := rfl
    rw [hMax]
    simp [hDig, hParse, hCtx, hLt, hMin, hChk, hTot]
  | rem + 2, pos, _, hTot, hChk => by
    have hSplit : rem + 2 = 1 + (rem + 1) := by omega
    rw [hSplit, checkRange_add] at hChk
    simp only [Bool.and_eq_true] at hChk
    have hLt : pos < spec.totalUnits stmt buf := by omega
    have hMin : min (spec.totalUnits stmt buf - pos) 1 = 1 := by omega
    have hNeTot : pos + 1 ≠ spec.totalUnits stmt buf := by omega
    have hStep :
        stepMachine H spec
          (.stepping jobId epoch .ring71OuterLab uploader totalLen ctx buf dig pos)
          (.verifyStep ctx uploader buf 1) =
        .stepping jobId epoch .ring71OuterLab uploader totalLen ctx buf dig (pos + 1) := by
      dsimp only [stepMachine]
      have hMax : max 1 1 = 1 := rfl
      rw [hMax]
      simp [hDig, hParse, hCtx, hLt, hMin, hChk.1, hNeTot]
    rw [List.replicate_succ, runMachine, hStep]
    exact run_unit_steps_to_verified H spec jobId epoch uploader totalLen ctx buf dig stmt
      hDig hParse hCtx (rem + 1) (pos + 1) (by omega) (by omega) hChk.2

/-- All live buffers passed in `ixs` have length `< 2^64` (true on Solana where accounts ≤ 10 MiB). -/
def IxWellBounded : MachineIx → Prop
  | .verifyStep _ _ liveBuf _ => liveBuf.length < 2 ^ 64
  | _ => True

theorem maxProofBuffer_lt_u64 : maxProofBuffer < 2 ^ 64 := by decide

theorem buildAppendIxs_wellBounded (jobId uploader : Nat) :
    ∀ (off : Nat) (cs : List (List UInt8)) (ix : MachineIx),
      ix ∈ buildAppendIxs jobId uploader off cs → IxWellBounded ix
  | _, [], _, hMem => by cases hMem
  | off, c :: cs, ix, hMem => by
    rcases List.mem_cons.mp hMem with rfl | hTail
    · trivial
    · exact buildAppendIxs_wellBounded jobId uploader (off + c.length) cs ix hTail

/-- **Completeness (`monolithic_valid_admits_chunked_trace`)**:
    Every buffer `fullBuf` passing `monolithicVerify spec ctx fullBuf = true` admits an explicit
    chunked upload (`≤ 960 B` per chunk) + `freezeBuffer` + multi-tx `verifyStep` trace reaching
    `.verified`! -/
theorem monolithic_valid_admits_chunked_trace (H : List UInt8 → Digest) (spec : OuterLabVerifierSpec)
    (ctx : JobContext) (uploader : Nat) (fullBuf : List UInt8)
    (hIds : ctx.jobId < 2 ^ 64 ∧ ctx.epoch < 2 ^ 64)
    (hBufLt : fullBuf.length < 2 ^ 64)
    (hMono : monolithicVerify spec ctx fullBuf = true) :
    let chunks := sliceIntoChunks maxProofChunk fullBuf
    let dig := hashDomainTagged H ⟨ctx.jobId, ctx.epoch, .ring71OuterLab, fullBuf⟩
    ∃ stepIxs : List MachineIx,
      let allIxs :=
        [.initBuffer ctx.jobId ctx.epoch .ring71OuterLab uploader fullBuf.length]
          ++ buildAppendIxs ctx.jobId uploader 0 chunks
          ++ [.freezeBuffer ctx.jobId uploader]
          ++ stepIxs
      ValidChunks chunks ∧
      flattenChunks chunks = fullBuf ∧
      (∀ ix ∈ allIxs, IxWellBounded ix) ∧
      runMachine H spec .uninit allIxs =
        .verified ctx.jobId ctx.epoch .ring71OuterLab ctx dig := by
  unfold monolithicVerify at hMono
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hMono
  rcases hMono with ⟨⟨hPosLen, hMaxLen⟩, hRest⟩
  cases hParse : spec.parseStmt fullBuf with
  | none => rw [hParse] at hRest; cases hRest
  | some stmt =>
    rw [hParse] at hRest
    simp only [Bool.and_eq_true] at hRest
    rcases hRest with ⟨hCtx, hAllUnits⟩
    let chunks := sliceIntoChunks maxProofChunk fullBuf
    let dig := hashDomainTagged H ⟨ctx.jobId, ctx.epoch, .ring71OuterLab, fullBuf⟩
    let tot := spec.totalUnits stmt fullBuf
    have hTotPos : 0 < tot := spec.totalUnits_pos stmt fullBuf
    refine ⟨List.replicate tot (.verifyStep ctx uploader fullBuf 1),
      validChunks_sliceIntoChunks fullBuf,
      flatten_sliceIntoChunks (by decide) fullBuf, ?_, ?_⟩
    · intro ix hMem
      simp only [List.mem_append, List.mem_singleton] at hMem
      rcases hMem with ((rfl | hApp) | rfl) | hStep
      · trivial
      · exact buildAppendIxs_wellBounded ctx.jobId uploader 0 chunks ix hApp
      · trivial
      · have hEq := List.eq_of_mem_replicate hStep
        subst hEq; exact hBufLt
    · rw [runMachine_append, runMachine_append, runMachine_append]
      have hInit : runMachine H spec .uninit
          [.initBuffer ctx.jobId ctx.epoch .ring71OuterLab uploader fullBuf.length] =
          .uploading ctx.jobId ctx.epoch .ring71OuterLab uploader fullBuf.length [] := by
        dsimp only [runMachine, stepMachine]
        simp [hPosLen, hMaxLen, hIds.1, hIds.2]
      rw [hInit]
      have hFlat : flattenChunks chunks = fullBuf :=
        flatten_sliceIntoChunks (by decide) fullBuf
      have hUp := run_buildAppendIxs_exact H spec ctx.jobId ctx.epoch uploader fullBuf.length
        .ring71OuterLab chunks [] (validChunks_sliceIntoChunks fullBuf) (by simp [hFlat])
      simp only [List.length_nil, List.nil_append, hFlat] at hUp
      rw [hUp]
      have hFrz : runMachine H spec
          (.uploading ctx.jobId ctx.epoch .ring71OuterLab uploader fullBuf.length fullBuf)
          [.freezeBuffer ctx.jobId uploader] =
          .frozen ctx.jobId ctx.epoch .ring71OuterLab uploader fullBuf.length fullBuf dig := by
        dsimp only [runMachine, stepMachine]
        simp [dig]
      rw [hFrz]
      cases hTotCases : tot with
      | zero => omega
      | succ rem =>
        rw [List.replicate_succ, runMachine]
        cases rem with
        | zero =>
          have hTotEq : spec.totalUnits stmt fullBuf = 1 := hTotCases
          have hChk1 : checkRange (spec.checkUnit stmt fullBuf) 0 1 = true := by
            simpa [tot, hTotCases] using hAllUnits
          have hFirst : stepMachine H spec
              (.frozen ctx.jobId ctx.epoch .ring71OuterLab uploader fullBuf.length fullBuf dig)
              (.verifyStep ctx uploader fullBuf 1) =
              .verified ctx.jobId ctx.epoch .ring71OuterLab ctx dig := by
            dsimp only [stepMachine]
            have hMax : max 1 1 = 1 := rfl
            rw [hMax]
            simp [dig, hParse, hCtx, hTotEq, hChk1]
          rw [hFirst]; rfl
        | succ rem' =>
          have hTotEq : spec.totalUnits stmt fullBuf = rem' + 2 := hTotCases
          have hSplit : rem' + 2 = 1 + (rem' + 1) := by omega
          have hAll' : checkRange (spec.checkUnit stmt fullBuf) 0 (1 + (rem' + 1)) = true := by
            rw [← hSplit]; simpa [tot, hTotCases] using hAllUnits
          rw [checkRange_add, Bool.and_eq_true] at hAll'
          have hMin1 : min (rem' + 2) 1 = 1 := by omega
          have hFirst : stepMachine H spec
              (.frozen ctx.jobId ctx.epoch .ring71OuterLab uploader fullBuf.length fullBuf dig)
              (.verifyStep ctx uploader fullBuf 1) =
              .stepping ctx.jobId ctx.epoch .ring71OuterLab uploader fullBuf.length ctx fullBuf dig 1 := by
            dsimp only [stepMachine]
            have hMax : max 1 1 = 1 := rfl
            rw [hMax]
            simp [dig, hParse, hCtx, hTotEq, hMin1, hAll'.1]
          rw [hFirst]
          exact run_unit_steps_to_verified H spec ctx.jobId ctx.epoch uploader fullBuf.length
            ctx fullBuf dig stmt rfl hParse hCtx (rem' + 1) 1 (by omega) (by omega) hAll'.2

/-- Machine invariant tracking the exact relation between any reachable state and `monolithicVerify`. -/
def MachineInvariant (H : List UInt8 → Digest) (spec : OuterLabVerifierSpec) :
    VerifierMachineState → Prop
  | .uninit => True
  | .rejected => True
  | .uploading jobId epoch _ _ totalLen buf =>
    0 < totalLen ∧ totalLen ≤ maxProofBuffer ∧ buf.length ≤ totalLen ∧
    jobId < 2 ^ 64 ∧ epoch < 2 ^ 64
  | .frozen jobId epoch kind _ totalLen buf dig =>
    0 < totalLen ∧ totalLen ≤ maxProofBuffer ∧ buf.length = totalLen ∧
    jobId < 2 ^ 64 ∧ epoch < 2 ^ 64 ∧
    dig = hashDomainTagged H ⟨jobId, epoch, kind, buf⟩
  | .stepping jobId epoch kind _ totalLen ctx buf dig pos =>
    0 < totalLen ∧ totalLen ≤ maxProofBuffer ∧ buf.length = totalLen ∧
    jobId < 2 ^ 64 ∧ epoch < 2 ^ 64 ∧
    kind = .ring71OuterLab ∧ ctx.jobId = jobId ∧ ctx.epoch = epoch ∧
    dig = hashDomainTagged H ⟨jobId, epoch, kind, buf⟩ ∧
    ∃ stmt, spec.parseStmt buf = some stmt ∧
      stmt.MatchesContext ctx = true ∧
      pos < spec.totalUnits stmt buf ∧
      checkRange (spec.checkUnit stmt buf) 0 pos = true
  | .verified jobId epoch kind ctx dig =>
    kind = .ring71OuterLab ∧ ctx.jobId = jobId ∧ ctx.epoch = epoch ∧
    jobId < 2 ^ 64 ∧ epoch < 2 ^ 64 ∧
    ∃ buf : List UInt8,
      dig = hashDomainTagged H ⟨jobId, epoch, kind, buf⟩ ∧
      monolithicVerify spec ctx buf = true

/-- Helper lemmas for `if` reduction without deprecated names. -/
private theorem ite_true_branch {α : Sort _} {c : Prop} [Decidable c] (hc : c) (t e : α) :
    (if c then t else e) = t := by
  split
  · rfl
  · rename_i hnc; exact False.elim (hnc hc)

private theorem ite_false_branch {α : Sort _} {c : Prop} [Decidable c] (hnc : ¬ c) (t e : α) :
    (if c then t else e) = e := by
  split
  · rename_i hc; exact False.elim (hnc hc)
  · rfl

/-- **Invariant Preservation Across Every Single Instruction**:
    Under collision-free `H`, every instruction preserves `MachineInvariant`. -/
theorem stepMachine_preserves_invariant (H : List UInt8 → Digest) (hCF : CollisionFree H)
    (spec : OuterLabVerifierSpec) (st : VerifierMachineState) (ix : MachineIx)
    (hInv : MachineInvariant H spec st) (hBound : IxWellBounded ix) :
    MachineInvariant H spec (stepMachine H spec st ix) := by
  cases st with
  | uninit =>
    cases ix with
    | initBuffer jobId epoch kind uploader totalLen =>
      dsimp only [stepMachine]
      by_cases hCond : 0 < totalLen ∧ totalLen ≤ maxProofBuffer ∧ jobId < 2 ^ 64 ∧ epoch < 2 ^ 64
      · rw [ite_true_branch hCond]
        exact ⟨hCond.1, hCond.2.1, Nat.zero_le _, hCond.2.2.1, hCond.2.2.2⟩
      · rw [ite_false_branch hCond]; trivial
    | _ => simp [stepMachine, MachineInvariant]
  | rejected =>
    rw [rejected_absorbing]; trivial
  | verified j e k c d =>
    rw [verified_terminal_to_rejected]; trivial
  | uploading jobId epoch kind uploader totalLen buf =>
    rcases hInv with ⟨hPos, hMax, hBufLe, hJ, hE⟩
    cases ix with
    | appendChunk jId up offset chunk =>
      dsimp only [stepMachine]
      by_cases hCond : jId = jobId ∧ up = uploader ∧ 0 < chunk.length ∧ chunk.length ≤ maxProofChunk ∧
          offset = buf.length ∧ buf.length + chunk.length ≤ totalLen
      · rw [ite_true_branch hCond]
        refine ⟨hPos, hMax, ?_, hJ, hE⟩
        rw [List.length_append]
        exact hCond.2.2.2.2.2
      · rw [ite_false_branch hCond]; trivial
    | freezeBuffer jId up =>
      dsimp only [stepMachine]
      by_cases hCond : jId = jobId ∧ up = uploader ∧ buf.length = totalLen
      · rw [ite_true_branch hCond]
        exact ⟨hPos, hMax, hCond.2.2, hJ, hE, rfl⟩
      · rw [ite_false_branch hCond]; trivial
    | _ => simp [stepMachine, MachineInvariant]
  | frozen jobId epoch kind uploader totalLen buf dig =>
    rcases hInv with ⟨hPos, hMax, hLenEq, hJ, hE, hDig⟩
    cases ix with
    | verifyStep ctx up liveBuf workBudget =>
      have hBufLt : buf.length < 2 ^ 64 := by
        have := maxProofBuffer_lt_u64; omega
      by_cases hSame : liveBuf = buf
      · subst hSame
        dsimp only [stepMachine]
        by_cases hGuard : up = uploader ∧ kind = .ring71OuterLab ∧
            ctx.jobId = jobId ∧ ctx.epoch = epoch ∧
            hashDomainTagged H ⟨jobId, epoch, kind, liveBuf⟩ = dig
        · rw [ite_true_branch hGuard]
          cases hParse : spec.parseStmt liveBuf with
          | none => trivial
          | some stmt =>
            dsimp only []
            by_cases hCtx : stmt.MatchesContext ctx = true
            · rw [ite_true_branch hCtx]
              by_cases hChk : checkRange (spec.checkUnit stmt liveBuf) 0
                  (min (spec.totalUnits stmt liveBuf) (max 1 workBudget)) = true
              · rw [ite_true_branch hChk]
                by_cases hDone : min (spec.totalUnits stmt liveBuf) (max 1 workBudget) =
                    spec.totalUnits stmt liveBuf
                · rw [ite_true_branch hDone]
                  refine ⟨hGuard.2.1, hGuard.2.2.1, hGuard.2.2.2.1, hJ, hE, liveBuf, hDig, ?_⟩
                  unfold monolithicVerify
                  have hPosL : 0 < liveBuf.length := by omega
                  have hMaxL : liveBuf.length ≤ maxProofBuffer := by omega
                  have hChkAll : checkRange (spec.checkUnit stmt liveBuf) 0
                      (spec.totalUnits stmt liveBuf) = true := by
                    rwa [hDone] at hChk
                  simp [hPosL, hMaxL, hParse, hCtx, hChkAll]
                · rw [ite_false_branch hDone]
                  have hStepLt : min (spec.totalUnits stmt liveBuf) (max 1 workBudget) <
                      spec.totalUnits stmt liveBuf := by
                    have hLe := Nat.min_le_left (spec.totalUnits stmt liveBuf) (max 1 workBudget)
                    omega
                  exact ⟨hPos, hMax, hLenEq, hJ, hE, hGuard.2.1, hGuard.2.2.1, hGuard.2.2.2.1,
                    hDig, stmt, hParse, hCtx, hStepLt, hChk⟩
              · rw [ite_false_branch hChk]; trivial
            · rw [ite_false_branch hCtx]; trivial
        · rw [ite_false_branch hGuard]; trivial
      · rw [rejects_post_freeze_buffer_mutation H hCF spec hDig hJ hE hBufLt hBound hSame]
        trivial
    | _ => simp [stepMachine, MachineInvariant]
  | stepping jobId epoch kind uploader totalLen ctx buf dig pos =>
    rcases hInv with ⟨hPos, hMax, hLenEq, hJ, hE, hKind, hCtxJ, hCtxE, hDig,
      stmt, hParse, hCtx, hPosLt, hChkPre⟩
    cases ix with
    | verifyStep ctx' up liveBuf workBudget =>
      have hBufLt : buf.length < 2 ^ 64 := by
        have := maxProofBuffer_lt_u64; omega
      by_cases hSame : liveBuf = buf
      · subst hSame
        dsimp only [stepMachine]
        by_cases hGuard : up = uploader ∧ kind = .ring71OuterLab ∧ ctx' = ctx ∧
            hashDomainTagged H ⟨jobId, epoch, kind, liveBuf⟩ = dig
        · rw [ite_true_branch hGuard, hParse]
          dsimp only []
          rw [ite_true_branch hCtx, ite_true_branch hPosLt]
          by_cases hChkRun : checkRange (spec.checkUnit stmt liveBuf) pos
              (min (spec.totalUnits stmt liveBuf - pos) (max 1 workBudget)) = true
          · rw [ite_true_branch hChkRun]
            have hCombined : checkRange (spec.checkUnit stmt liveBuf) 0
                (pos + min (spec.totalUnits stmt liveBuf - pos) (max 1 workBudget)) = true := by
              rw [checkRange_add, Nat.zero_add, hChkPre, hChkRun]; rfl
            by_cases hDone : pos + min (spec.totalUnits stmt liveBuf - pos) (max 1 workBudget) =
                spec.totalUnits stmt liveBuf
            · rw [ite_true_branch hDone]
              refine ⟨hKind, hCtxJ, hCtxE, hJ, hE, liveBuf, hDig, ?_⟩
              unfold monolithicVerify
              have hPosL : 0 < liveBuf.length := by omega
              have hMaxL : liveBuf.length ≤ maxProofBuffer := by omega
              have hChkAll : checkRange (spec.checkUnit stmt liveBuf) 0
                  (spec.totalUnits stmt liveBuf) = true := by
                rwa [hDone] at hCombined
              simp [hPosL, hMaxL, hParse, hCtx, hChkAll]
            · rw [ite_false_branch hDone]
              have hNextLt : pos + min (spec.totalUnits stmt liveBuf - pos) (max 1 workBudget) <
                  spec.totalUnits stmt liveBuf := by
                have hLe := Nat.min_le_left (spec.totalUnits stmt liveBuf - pos) (max 1 workBudget)
                omega
              exact ⟨hPos, hMax, hLenEq, hJ, hE, hKind, hCtxJ, hCtxE, hDig,
                stmt, hParse, hCtx, hNextLt, hCombined⟩
          · rw [ite_false_branch hChkRun]; trivial
        · rw [ite_false_branch hGuard]; trivial
      · rw [rejects_stepping_buffer_mutation H hCF spec hDig hJ hE hBufLt hBound hSame]
        trivial
    | _ => simp [stepMachine, MachineInvariant]

theorem runMachine_preserves_invariant (H : List UInt8 → Digest) (hCF : CollisionFree H)
    (spec : OuterLabVerifierSpec) :
    ∀ (ixs : List MachineIx) (st : VerifierMachineState),
      MachineInvariant H spec st →
      (∀ ix ∈ ixs, IxWellBounded ix) →
      MachineInvariant H spec (runMachine H spec st ixs)
  | [], _, hInv, _ => hInv
  | ix :: rest, st, hInv, hB =>
    runMachine_preserves_invariant H hCF spec rest (stepMachine H spec st ix)
      (stepMachine_preserves_invariant H hCF spec st ix hInv (hB ix (List.mem_cons_self ..)))
      (fun x hx => hB x (List.mem_cons_of_mem _ hx))

/-- **Soundness (`chunked_reaches_verified_implies_monolithic`)**:
    For ANY sequence of instructions `ixs` (with arbitrary chunk sizes, arbitrary step budgets,
    and even adversarial interleaving attempts!), if `runMachine H spec .uninit ixs` reaches
    `.verified jobId epoch kind ctx dig`, then there exists an underlying reassembled buffer `buf`
    committed by `dig` that passes the full `monolithicVerify spec ctx buf = true`! -/
theorem chunked_reaches_verified_implies_monolithic (H : List UInt8 → Digest) (hCF : CollisionFree H)
    (spec : OuterLabVerifierSpec) (ixs : List MachineIx)
    (hBound : ∀ ix ∈ ixs, IxWellBounded ix)
    {jobId epoch : Nat} {kind : ProofKind} {ctx : JobContext} {dig : Digest}
    (hVer : runMachine H spec .uninit ixs = .verified jobId epoch kind ctx dig) :
    kind = .ring71OuterLab ∧ ctx.jobId = jobId ∧ ctx.epoch = epoch ∧
    ∃ buf : List UInt8,
      dig = hashDomainTagged H ⟨jobId, epoch, kind, buf⟩ ∧
      monolithicVerify spec ctx buf = true := by
  have hInv := runMachine_preserves_invariant H hCF spec ixs .uninit trivial hBound
  rw [hVer] at hInv
  rcases hInv with ⟨hKind, hJ, hE, _, _, buf, hDig, hMono⟩
  exact ⟨hKind, hJ, hE, buf, hDig, hMono⟩

/-- **Apex Theorem 1A — Chunked-to-Monolithic Biconditional Equivalence (`chunked_verify_iff_monolithic`)**:
    For any well-bounded `ctx : JobContext` and `uploader : Nat`, there exists a valid multi-tx
    execution reaching `.verified` with digest `dig = hashDomainTagged H ⟨ctx.jobId, ctx.epoch, .ring71OuterLab, buf⟩`
    **if and only if** `monolithicVerify spec ctx buf = true`! -/
theorem chunked_verify_iff_monolithic (H : List UInt8 → Digest) (hCF : CollisionFree H)
    (spec : OuterLabVerifierSpec) (ctx : JobContext) (uploader : Nat) (buf : List UInt8)
    (hIds : ctx.jobId < 2 ^ 64 ∧ ctx.epoch < 2 ^ 64)
    (hBufLt : buf.length < 2 ^ 64) :
    (∃ ixs : List MachineIx,
      (∀ ix ∈ ixs, IxWellBounded ix) ∧
      runMachine H spec .uninit ixs =
        .verified ctx.jobId ctx.epoch .ring71OuterLab ctx
          (hashDomainTagged H ⟨ctx.jobId, ctx.epoch, .ring71OuterLab, buf⟩)) ↔
    monolithicVerify spec ctx buf = true := by
  constructor
  · rintro ⟨ixs, hBound, hRun⟩
    rcases chunked_reaches_verified_implies_monolithic H hCF spec ixs hBound hRun with
      ⟨_, _, _, buf', hDigEq, hMono'⟩
    have hMonoCopy := hMono'
    unfold monolithicVerify at hMonoCopy
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hMonoCopy
    have hBuf'Lt : buf'.length < 2 ^ 64 := by
      have := maxProofBuffer_lt_u64; omega
    have hEncEq := hCF _ _ hDigEq.symm
    have hTagEq := encodeDomainTagged_injective
      ⟨hIds.1, hIds.2, hBuf'Lt⟩ ⟨hIds.1, hIds.2, hBufLt⟩ hEncEq
    have hEqBuf : buf' = buf := congrArg DomainTaggedBuffer.payload hTagEq
    rwa [← hEqBuf]
  · intro hMono
    rcases monolithic_valid_admits_chunked_trace H spec ctx uploader buf hIds hBufLt hMono with
      ⟨stepIxs, _, _, hBound, hRun⟩
    exact ⟨_, hBound, hRun⟩

/-! ## 6. No Cross-Job / Cross-Slot / Cross-Payload Replay -/

/-- **No Cross-Job or Cross-Slot Replay (`monolithic_unique_job_context`)**:
    A proof buffer valid for `ctx₁ = (jobId₁, epoch₁, promptHash₁, responseHash₁)` NEVER passes
    monolithic verification for ANY distinct `ctx₂ ≠ ctx₁`! -/
theorem monolithic_unique_job_context (spec : OuterLabVerifierSpec)
    {ctx₁ ctx₂ : JobContext} {buf : List UInt8}
    (h₁ : monolithicVerify spec ctx₁ buf = true)
    (h₂ : monolithicVerify spec ctx₂ buf = true) :
    ctx₁ = ctx₂ := by
  unfold monolithicVerify at h₁ h₂
  simp only [Bool.and_eq_true] at h₁ h₂
  cases hParse : spec.parseStmt buf with
  | none => rw [hParse] at h₁; cases h₁.2
  | some stmt =>
    rw [hParse] at h₁ h₂
    simp only [Bool.and_eq_true, StatementHeader.MatchesContext, decide_eq_true_eq] at h₁ h₂
    rcases h₁.2.1 with ⟨hj1, he1, hp1, hr1⟩
    rcases h₂.2.1 with ⟨hj2, he2, hp2, hr2⟩
    cases ctx₁; cases ctx₂
    simp only at hj1 he1 hp1 hr1 hj2 he2 hp2 hr2
    subst hj1; subst he1; subst hp1; subst hr1
    subst hj2; subst he2; subst hp2; subst hr2
    rfl

/-- **Apex Theorem 1C — Cross-Job & Cross-Response Replay Rejection (`rejects_cross_job_replay`)**:
    Under collision-free `H`, if `buf` reaches `.verified` for `ctx₁` (`(jobId₁, epoch₁, promptHash₁, responseHash₁)`),
    then NO sequence of instructions over `buf` can ever reach `.verified` for ANY distinct
    `ctx₂ ≠ ctx₁` (e.g. a different `jobId`, different `epoch`/slot, or mutated `promptHash` / `responseHash`)! -/
theorem rejects_cross_job_replay (H : List UInt8 → Digest) (hCF : CollisionFree H)
    (spec : OuterLabVerifierSpec)
    {ctx₁ ctx₂ : JobContext} {uploader₁ uploader₂ : Nat} {buf : List UInt8}
    (hIds₁ : ctx₁.jobId < 2 ^ 64 ∧ ctx₁.epoch < 2 ^ 64)
    (hIds₂ : ctx₂.jobId < 2 ^ 64 ∧ ctx₂.epoch < 2 ^ 64)
    (hBufLt : buf.length < 2 ^ 64)
    (hNe : ctx₁ ≠ ctx₂)
    {ixs₁ : List MachineIx}
    (hB₁ : ∀ ix ∈ ixs₁, IxWellBounded ix)
    (hVer₁ : runMachine H spec .uninit ixs₁ =
      .verified ctx₁.jobId ctx₁.epoch .ring71OuterLab ctx₁
        (hashDomainTagged H ⟨ctx₁.jobId, ctx₁.epoch, .ring71OuterLab, buf⟩)) :
    ¬ ∃ ixs₂ : List MachineIx,
      (∀ ix ∈ ixs₂, IxWellBounded ix) ∧
      runMachine H spec .uninit ixs₂ =
        .verified ctx₂.jobId ctx₂.epoch .ring71OuterLab ctx₂
          (hashDomainTagged H ⟨ctx₂.jobId, ctx₂.epoch, .ring71OuterLab, buf⟩) := by
  have hMono₁ := (chunked_verify_iff_monolithic H hCF spec ctx₁ uploader₁ buf hIds₁ hBufLt).mp
    ⟨ixs₁, hB₁, hVer₁⟩
  intro hEx₂
  have hMono₂ := (chunked_verify_iff_monolithic H hCF spec ctx₂ uploader₂ buf hIds₂ hBufLt).mp hEx₂
  exact hNe (monolithic_unique_job_context spec hMono₁ hMono₂)

/-- info: 'Dreggference.OuterLabState.chunked_verify_iff_monolithic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms chunked_verify_iff_monolithic

/-- info: 'Dreggference.OuterLabState.rejects_post_freeze_buffer_mutation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms rejects_post_freeze_buffer_mutation

/-- info: 'Dreggference.OuterLabState.unfrozen_t_reread_admits_toctou_forgery' depends on axioms: [propext] -/
#guard_msgs in
#print axioms unfrozen_t_reread_admits_toctou_forgery

/-- info: 'Dreggference.OuterLabState.rejects_cross_job_replay' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rejects_cross_job_replay

end Dreggference.OuterLabState
