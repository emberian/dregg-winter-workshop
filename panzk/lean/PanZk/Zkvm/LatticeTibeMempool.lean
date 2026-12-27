-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.LockOpens
import PanZk.Zkvm.SignsOnce
import PanZk.Zkvm.SlotEncryption
import Dsig.Tooth
import Dsig.Tactics.StdAxioms

/-!
# Erasure-Free Adaptive Lattice Threshold IBE Mempool (`pqtr-c1`)

Formalizes the security, consensus-coupling, deterministic opening, and void-reserve conservation
invariants of `panzk_zkvm::solana_squared::lattice_tibe` and `solana_squared_node::tibe`:

1. **Unbounded injective identity space** (`TibeBatchId`, `tibeBatchId_toKey_inj`,
   `tibeBatchId_unbounded_past_256`). One master public key covers all `(instance, epoch, seq, batch_id)`
   batches with no 256-batch directory cap and zero `.reg` files.
2. **Post-lock single-syndrome share release (`Lock`-before-`ω`)** coupled to `SignsOnce` and
   `LockOpens` (`honest_emits_at_most_one_syndrome_per_slot`, `stake_lock_unique`,
   `post_lock_single_syndrome_invariant`, `tibe_opens_iff_locked_by_stake`,
   `public_stakes_tibe_opens_iff_locked`).
   - Every honest seat persists a WAL lock record keyed by `(epoch, seq)` before emitting its
     syndrome share `ω`, and releases only after verifying a `> 2/3`-stake batch lock.
   - Consequently, any two honest seats releasing at `(epoch, seq)` release for the **same**
     `batch_id`, blocking the forked-board two-syndrome `p₃` recovery attack (`lattice-tier.md` §3).
   - `#tooth tooth_forked_board_without_lock_leaks_p3` exhibits exact `p₃` recovery when two
     honest syndromes are emitted for distinct identities on one pool.
   - `#tooth tooth_wal_rollback_emits_two_syndromes` shows that disk rollback (`SignsOnce.Ev.back`)
     breaks the single-syndrome invariant.
3. **Deterministic subset-independent opening & void-reserve conservation**
   (`subset_independent_opening`, `honest_never_voided`, `malformed_never_opened`,
   `posted_key_bounded_once_per_batch`, `void_reserve_conservation`, `void_reserve_total_balance`).
   - Any two valid extracted identity keys (`KeyValid`) from distinct `> 2/3`-stake subsets yield
     identical opening/void verdicts for every ciphertext via FO re-encryption.
   - At most one `PostedKey` is carried per batch (iff any order is void); honest orders cannot
     be marked void and pay `0` of the key cost; void orders split the exact cost with strict
     per-order and total lamport conservation.
-/

namespace PanZk.Zkvm.LatticeTibeMempool

set_option autoImplicit false

open PanZk.Zkvm.LockOpens (OpensBy ReleaseRuleOf ReleaseDutyOf sealed_opens_iff_locked_by)
open PanZk.Zkvm.SignsOnce (Record One one_nil Ev run Kept signs_once agrees_with_before)
open PanZk.Zkvm.SlotEncryption (Cipher Entry KeyPart checkKeyPart voids Recovers Reads
  Settled settle)
open PanZk.Zkvm.Samasika.Finality (Table Votes Locked weight weight_mono weight_le_all
  weight_and_or weight_cons weight_nil)

/-! ## 1. Unbounded Injective Identity Space `(instance, epoch, seq, batch_id)` -/

/-- Canonical identity of one TIBE-sealed mempool batch (`lattice_tibe::TibeBatchId`). -/
structure TibeBatchId where
  instanceId : Nat
  epoch : Nat
  seq : Nat
  batchId : Nat
  deriving DecidableEq, Repr

/-- Canonical fixed-arity serialization matching `TibeBatchId::to_identity_bytes`. -/
def TibeBatchId.toKey (id : TibeBatchId) : List Nat :=
  [id.instanceId, id.epoch, id.seq, id.batchId]

/-- Distinct `(instance, epoch, seq, batch_id)` tuples never collide in the identity space. -/
theorem tibeBatchId_toKey_inj {a b : TibeBatchId} (h : a.toKey = b.toKey) : a = b := by
  cases a; cases b
  simp only [TibeBatchId.toKey, List.cons.injEq, and_true] at h
  obtain ⟨rfl, rfl, rfl, rfl⟩ := h
  rfl

/-- Sequence numbers are unbounded (`seq ≥ 256`, `seq ≥ 1024`, …) and distinct under one master key. -/
theorem tibeBatchId_unbounded_past_256 (inst ep bid : Nat) (s : Nat) :
    (TibeBatchId.mk inst ep s bid).toKey ≠ (TibeBatchId.mk inst ep (s + 256) bid).toKey ∧
    (TibeBatchId.mk inst ep s bid).toKey ≠ (TibeBatchId.mk inst ep (s + 1024) bid).toKey := by
  constructor <;> intro h <;> have heq := tibeBatchId_toKey_inj h <;> cases heq <;> omega

/-! ## 2. Post-Lock Single-Syndrome Release (`Lock`-before-`ω`) -/

/-- Durable WAL entry recorded by an honest seat before emitting its syndrome share `ω` (`LockGuard`). -/
structure SyndromeLock where
  epoch : Nat
  seq : Nat
  pool : Nat
  batchId : Nat
  deriving DecidableEq, Repr

/-- The WAL slot key `(epoch, seq)` at which an honest seat records at most one syndrome lock. -/
def SyndromeLock.slot (m : SyndromeLock) : Nat × Nat := (m.epoch, m.seq)

/-- **Single-syndrome release per honest seat (`SignsOnce` coupling).**
    Under any sequence of requests and crashes with durable WAL (`Kept es`), an honest seat emits
    at most one `(pool, batchId)` TIBE syndrome lock per `(epoch, seq)`, and every post-restart
    emission agrees with what was recorded before crash. -/
theorem honest_emits_at_most_one_syndrome_per_slot
    {r : Record (Nat × Nat) SyndromeLock} {es : List (Ev (Nat × Nat) SyndromeLock)}
    (o : One r) (k : Kept es) {m m' : SyndromeLock}
    (hm : m ∈ (run SyndromeLock.slot r es).2)
    (hm' : m' ∈ (run SyndromeLock.slot r es).2)
    (hslot : m.epoch = m'.epoch ∧ m.seq = m'.seq) :
    m.pool = m'.pool ∧ m.batchId = m'.batchId := by
  have hplace : SyndromeLock.slot m = SyndromeLock.slot m' := by
    simp [SyndromeLock.slot, hslot.1, hslot.2]
  have heq := signs_once SyndromeLock.slot o k hm hm' hplace
  cases heq
  exact ⟨rfl, rfl⟩

/-- Post-restart agreement: no honest seat emits a conflicting `(pool, batchId)` after recovery
    for a slot `(epoch, seq)` already persisted in its WAL. -/
theorem honest_syndrome_agrees_across_restart
    {r : Record (Nat × Nat) SyndromeLock} {es : List (Ev (Nat × Nat) SyndromeLock)}
    (o : One r) (k : Kept es) {m m' : SyndromeLock}
    (hbefore : (m.slot, m) ∈ r)
    (hafter : m' ∈ (run SyndromeLock.slot r es).2)
    (hslot : m.epoch = m'.epoch ∧ m.seq = m'.seq) :
    m.pool = m'.pool ∧ m.batchId = m'.batchId := by
  have hplace : SyndromeLock.slot m = SyndromeLock.slot m' := by
    simp [SyndromeLock.slot, hslot.1, hslot.2]
  have heq := agrees_with_before SyndromeLock.slot o k hbefore hafter hplace
  cases heq
  exact ⟨rfl, rfl⟩

/-- `> 2/3`-stake lock predicate at `(epoch, seq)` for `batchId`, encoded over voter precommits
    `lockVote (epoch, seq) batchId voter`. -/
def StakeLocked (T : Table Nat) (lockVote : (Nat × Nat) → Nat → Nat → Bool)
    (epoch seq batchId : Nat) : Prop :=
  T.Quorum (lockVote (epoch, seq) batchId)

/-- **Stake lock uniqueness (quorum intersection over weighted stake).**
    If at most a third of stake is off-rule (`T.Third off`) and every honest voter signs at most
    one `batchId` per `(epoch, seq)`, then at most one `batchId` achieves a `> 2/3`-stake lock
    at `(epoch, seq)`. -/
theorem stake_lock_unique {T : Table Nat} {off : Nat → Bool}
    {lockVote : (Nat × Nat) → Nat → Nat → Bool}
    (honestOnce : ∀ i, i ∈ T.voters → off i = false →
      ∀ es b b', lockVote es b i = true → lockVote es b' i = true → b = b')
    (hThird : T.Third off) {epoch seq b b' : Nat}
    (hb : StakeLocked T lockVote epoch seq b)
    (hb' : StakeLocked T lockVote epoch seq b') :
    b = b' := by
  refine Classical.byContradiction fun ne => ?_
  have both := weight_and_or T.stake T.voters (lockVote (epoch, seq) b) (lockVote (epoch, seq) b')
  have all := weight_le_all T.stake T.voters (fun i => lockVote (epoch, seq) b i || lockVote (epoch, seq) b' i)
  have part := weight_mono T.stake (l := T.voters)
    (a := fun i => lockVote (epoch, seq) b i && lockVote (epoch, seq) b' i) (b := off) fun i hi s => by
    simp only [Bool.and_eq_true] at s
    cases c : off i with
    | true => rfl
    | false => exact absurd (honestOnce i hi c (epoch, seq) b b' s.1 s.2) ne
  have total := T.total_ge
  unfold StakeLocked Table.Quorum Table.signed at hb hb'
  unfold Table.Third Table.signed at hThird
  omega

/-- **Post-Lock TIBE Release Rule (`Lock`-before-`ω`).**
    An honest seat `i` emits a TIBE extraction share (`ω` or `ζ`) for `(epoch, seq, pool, batchId)`
    ONLY IF:
    1. `(epoch, seq, batchId)` has a `> 2/3`-stake lock (`StakeLocked`);
    2. Seat `i` durably recorded `⟨epoch, seq, pool, batchId⟩` in its `SignsOnce` WAL trace `es i`
       starting from valid record `r0 i` (`One (r0 i)` and `Kept (es i)`). -/
structure PostLockTibeRule (T : Table Nat) (off : Nat → Bool)
    (lockVote : (Nat × Nat) → Nat → Nat → Bool)
    (r0 : Nat → Record (Nat × Nat) SyndromeLock)
    (es : Nat → List (Ev (Nat × Nat) SyndromeLock))
    (emitted : Nat → SyndromeLock → Prop) : Prop where
  wal_one : ∀ i, i ∈ T.voters → off i = false → One (r0 i)
  wal_kept : ∀ i, i ∈ T.voters → off i = false → Kept (es i)
  recorded : ∀ i m, i ∈ T.voters → off i = false → emitted i m →
    m ∈ (run SyndromeLock.slot (r0 i) (es i)).2
  lock_before_omega : ∀ i m, i ∈ T.voters → off i = false → emitted i m →
    StakeLocked T lockVote m.epoch m.seq m.batchId

/-- **Post-Lock Single-Syndrome Invariant (`lattice-tier.md` §3).**
    Under `PostLockTibeRule`, `T.Third off`, and honest single-voting:
    1. No honest seat emits a TIBE share for an unlocked batch (`Lock`-before-`ω`);
    2. Each honest seat emits at most one `(pool, batchId)` per `(epoch, seq)`;
    3. Any **two** honest seats `i, j` emitting TIBE shares for `(epoch, seq)` emit for the
       **exact same `batchId`** — eliminating the forked-board two-syndrome `p₃` solve attack. -/
theorem post_lock_single_syndrome_invariant
    {T : Table Nat} {off : Nat → Bool}
    {lockVote : (Nat × Nat) → Nat → Nat → Bool}
    {r0 : Nat → Record (Nat × Nat) SyndromeLock}
    {es : Nat → List (Ev (Nat × Nat) SyndromeLock)}
    {emitted : Nat → SyndromeLock → Prop}
    (honestOnce : ∀ i, i ∈ T.voters → off i = false →
      ∀ s b b', lockVote s b i = true → lockVote s b' i = true → b = b')
    (hThird : T.Third off)
    (hRule : PostLockTibeRule T off lockVote r0 es emitted) :
    (∀ i m, i ∈ T.voters → off i = false → emitted i m →
      StakeLocked T lockVote m.epoch m.seq m.batchId) ∧
    (∀ i m m', i ∈ T.voters → off i = false → emitted i m → emitted i m' →
      m.epoch = m'.epoch → m.seq = m'.seq → m.pool = m'.pool ∧ m.batchId = m'.batchId) ∧
    (∀ i j m m', i ∈ T.voters → j ∈ T.voters → off i = false → off j = false →
      emitted i m → emitted j m' → m.epoch = m'.epoch → m.seq = m'.seq →
      m.batchId = m'.batchId) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i m hi hc he
    exact hRule.lock_before_omega i m hi hc he
  · intro i m m' hi hc hm hm' he hs
    exact honest_emits_at_most_one_syndrome_per_slot
      (hRule.wal_one i hi hc) (hRule.wal_kept i hi hc)
      (hRule.recorded i m hi hc hm) (hRule.recorded i m' hi hc hm') ⟨he, hs⟩
  · intro i j m m' hi hj hci hcj hm hm' he hs
    have l1 := hRule.lock_before_omega i m hi hci hm
    have l2 := hRule.lock_before_omega j m' hj hcj hm'
    rw [← he, ← hs] at l2
    exact stake_lock_unique honestOnce hThird l1 l2

/-- **Stake-weighted TIBE opening iff locked (`Seating::by_stake`, `LockOpens.sealed_opens_iff_locked_by`).**
    For any stake-weighted seat allocation `w` where no third of stake reaches threshold `k` and
    all honest seats together reach `k`, a batch's TIBE extraction opens if and only if the batch
    was locked by `> 2/3` of the stake (so offline seats below `1/3` stake never block opening,
    and corrupt seats below `1/3` stake never open an unlocked batch). -/
theorem tibe_opens_iff_locked_by_stake
    {T : Table Nat} {off : Nat → Bool} {V : Votes Nat Nat}
    {w : Nat → Nat} {k : Nat} {holds : Nat → Nat → Nat → Bool}
    {S : BlindSequencing.Shares} {ρ j : Nat} {shown : Nat → Nat → Prop}
    (dealt : ∀ D, T.Third D →
      weight w T.voters D < k ∧
      k + weight w T.voters D ≤ weight w T.voters (fun _ => true))
    (ho : T.Third off)
    (hS : ReleaseRuleOf off (fun v => ∃ r, Locked T V r v) holds S)
    (duty : ReleaseDutyOf T.voters off shown holds S)
    (learns : ∀ r v, Locked T V r v → ∀ i, i ∈ T.voters → off i = false → shown i v) :
    OpensBy w T.voters k S ρ j ↔ ∃ v, (∃ r, Locked T V r v) ∧ holds v ρ j = true :=
  sealed_opens_iff_locked_by hS duty (fun v ⟨r, hv⟩ => learns r v hv)
    (F := weight w T.voters off) (Nat.le_refl _) (dealt off ho).1 (dealt off ho).2

/-- Public network stakes `[30, 25, 20, 15, 10]` (matching `LockOpens.publicStakes`). -/
def tibePublicStakes : Table Nat :=
  ⟨[0, 1, 2, 3, 4], fun i => [30, 25, 20, 15, 10].getD i 0, 100, by decide, by decide⟩

theorem tibePublicStakes_three_open (D : Nat → Bool) (h : tibePublicStakes.Third D) :
    weight (fun _ => 1) tibePublicStakes.voters D < 3 ∧
      3 + weight (fun _ => 1) tibePublicStakes.voters D ≤
        weight (fun _ => 1) tibePublicStakes.voters (fun _ => true) := by
  simp only [Table.Third, Table.signed, tibePublicStakes, weight_cons, weight_nil] at h ⊢
  revert h
  generalize D 0 = a, D 1 = b, D 2 = c, D 3 = d, D 4 = e
  revert a b c d e
  decide

/-- Concrete instantiation on the public network's stakes `[30, 25, 20, 15, 10]` (3 of 5 open,
    tolerating offline seat 4 or seats 3 & 4). -/
theorem public_stakes_tibe_opens_iff_locked
    {off : Nat → Bool} {V : Votes Nat Nat}
    {holds : Nat → Nat → Nat → Bool} {S : BlindSequencing.Shares}
    {ρ j : Nat} {shown : Nat → Nat → Prop}
    (ho : tibePublicStakes.Third off)
    (hS : ReleaseRuleOf off (fun v => ∃ r, Locked tibePublicStakes V r v) holds S)
    (duty : ReleaseDutyOf tibePublicStakes.voters off shown holds S)
    (learns : ∀ r v, Locked tibePublicStakes V r v →
      ∀ i, i ∈ tibePublicStakes.voters → off i = false → shown i v) :
    OpensBy (fun _ => 1) tibePublicStakes.voters 3 S ρ j ↔
      ∃ v, (∃ r, Locked tibePublicStakes V r v) ∧ holds v ρ j = true :=
  tibe_opens_iff_locked_by_stake tibePublicStakes_three_open ho hS duty learns

/-- **Forked-board attack tooth (`lattice-tier.md` §3).**
    Without `Lock`-before-`ω`, two honest seats shown different identities `h₁ ≠ h₂` on one pool
    `(w₀₁, p₃)` reveal `w₁ = w₀₁ + h₁ * p₃ (mod q)` and `w₂ = w₀₁ + h₂ * p₃ (mod q)`. Over
    `Z_97` with `w₀₁ = 41, p₃ = 19, h₁ = 3, h₂ = 10` (`(h₂ - h₁)⁻¹ = 14 mod 97`), the adversary
    recovers `p₃ = 19` and `w₀₁ = 41` exactly, breaking the unselected-challenge hint bound. -/
#tooth tooth_forked_board_without_lock_leaks_p3 :
    let q := 97
    let w01 := 41
    let p3 := 19
    let h1 := 3
    let h2 := 10
    let w1 := (w01 + h1 * p3) % q
    let w2 := (w01 + h2 * p3) % q
    let invH2SubH1 := 14
    let recoveredP3 := ((w2 + q - w1) * invH2SubH1) % q
    let recoveredW01 := (w1 + q - (h1 * recoveredP3) % q) % q
    ((h2 - h1) * invH2SubH1) % q = 1 ∧ recoveredP3 = p3 ∧ recoveredW01 = w01 := by
  decide

/-- **WAL rollback tooth (`SignsOnce.Ev.back`).**
    If an operator rolls back a seat's WAL to an earlier snapshot, the same seat emits two
    conflicting syndromes `(pool = 7, batchId = 1)` and `(pool = 7, batchId = 2)` for `(0, 7)`. -/
#tooth tooth_wal_rollback_emits_two_syndromes :
    let m1 : SyndromeLock := ⟨0, 7, 7, 1⟩
    let m2 : SyndromeLock := ⟨0, 7, 7, 2⟩
    let es : List (Ev (Nat × Nat) SyndromeLock) := [.ask m1, .back [], .ask m2]
    m1 ∈ (run SyndromeLock.slot ([] : Record (Nat × Nat) SyndromeLock) es).2 ∧
      m2 ∈ (run SyndromeLock.slot ([] : Record (Nat × Nat) SyndromeLock) es).2 ∧
      m1.batchId ≠ m2.batchId := by
  decide

/-! ## 3. Deterministic Subset-Independent Opening & Void-Reserve Accounting -/

/-- A TIBE Fujisaki-Okamoto cipher whose single `PostedKey` (`R := K`, `t := 1`) decapsulates any
    valid ciphertext's unique 32-byte KEM seed and checks deterministic FO re-encryption. -/
structure TibeFoCipher (T M C K : Type) [DecidableEq C] where
  encrypt : T → M → C
  read : T → C → Option M
  decaps : K → C → Option T
  keyValid : K → Bool

/-- Deterministic FO opening under a candidate identity key `k`: decapsulate `seed`, read
    plaintext `m`, and confirm `encrypt seed m = ct`. -/
def TibeFoCipher.openWithKey {T M C K : Type} [DecidableEq C]
    (S : TibeFoCipher T M C K) (k : K) (ct : C) : Option (T × M) :=
  match S.decaps k ct with
  | none => none
  | some seed =>
    match S.read seed ct with
    | none => none
    | some m => if S.encrypt seed m = ct then some (seed, m) else none

/-- Every valid extracted identity key recovers the seed of any honestly encrypted ciphertext. -/
def TibeFoCipher.Recovers {T M C K : Type} [DecidableEq C] (S : TibeFoCipher T M C K) : Prop :=
  ∀ k seed m, S.keyValid k = true → S.decaps k (S.encrypt seed m) = some seed

/-- A seed reads the plaintext it sealed. -/
def TibeFoCipher.Reads {T M C K : Type} [DecidableEq C] (S : TibeFoCipher T M C K) : Prop :=
  ∀ seed m, S.read seed (S.encrypt seed m) = some m

/-- FO ciphertext injectivity on `(seed, m)`: `encrypt` is a binding commitment to `(seed, m)`. -/
def TibeFoCipher.Binding {T M C K : Type} [DecidableEq C] (S : TibeFoCipher T M C K) : Prop :=
  ∀ s1 m1 s2 m2, S.encrypt s1 m1 = S.encrypt s2 m2 → s1 = s2 ∧ m1 = m2

/-- **Deterministic subset-independent opening (`subset_independent_opening`).**
    Any two valid identity keys `k₁, k₂` extracted by distinct `> 2/3`-stake seat subsets agree
    on EVERY ciphertext `ct`: either both open `ct` to the exact same `(seed, plaintext)`, or
    both mark `ct` void (`none`). -/
theorem subset_independent_opening {T M C K : Type} [DecidableEq C]
    {S : TibeFoCipher T M C K}
    (hrec : S.Recovers) (hread : S.Reads)
    {k1 k2 : K} (hv1 : S.keyValid k1 = true) (hv2 : S.keyValid k2 = true) (ct : C) :
    S.openWithKey k1 ct = S.openWithKey k2 ct := by
  have hsound : ∀ k, S.keyValid k = true →
      ∀ ct seed m, S.openWithKey k ct = some (seed, m) → S.encrypt seed m = ct := by
    intro k _ ct seed m ho
    unfold TibeFoCipher.openWithKey at ho
    cases hd : S.decaps k ct with
    | none => simp [hd] at ho
    | some s =>
      simp only [hd] at ho
      cases hr : S.read s ct with
      | none => simp [hr] at ho
      | some m' =>
        simp only [hr] at ho
        by_cases he : S.encrypt s m' = ct
        · simp [he] at ho
          obtain ⟨rfl, rfl⟩ := ho
          exact he
        · simp [he] at ho
  have hcomplete : ∀ k, S.keyValid k = true →
      ∀ seed m, S.openWithKey k (S.encrypt seed m) = some (seed, m) := by
    intro k hv seed m
    simp [TibeFoCipher.openWithKey, hrec k seed m hv, hread seed m]
  cases h1 : S.openWithKey k1 ct with
  | some sm1 =>
    obtain ⟨s1, m1⟩ := sm1
    have he1 := hsound k1 hv1 ct s1 m1 h1
    rw [← he1, hcomplete k2 hv2 s1 m1]
  | none =>
    cases h2 : S.openWithKey k2 ct with
    | none => rfl
    | some sm2 =>
      obtain ⟨s2, m2⟩ := sm2
      have he2 := hsound k2 hv2 ct s2 m2 h2
      have hc1 := hcomplete k1 hv1 s2 m2
      rw [he2, h1] at hc1
      cases hc1

/-- View a `TibeFoCipher` as a single-key (`t = 1`, `PostedKey`) `SlotEncryption.Cipher` so
    `honest_never_voided`, `malformed_never_opened`, and `keyset_bounded_once_per_slot` transfer
    with zero duplication. -/
def TibeFoCipher.toSlotCipher {T M C K : Type} [DecidableEq C]
    (S : TibeFoCipher T M C K) : Cipher T M C K where
  encrypt := S.encrypt
  read := S.read
  tapeOf ks ct := match ks with | [k] => S.decaps k ct | _ => none
  valid ks := match ks with | [k] => S.keyValid k | _ => false
  t := 1

theorem toSlotCipher_recovers {T M C K : Type} [DecidableEq C]
    {S : TibeFoCipher T M C K} (h : S.Recovers) : Recovers S.toSlotCipher := by
  intro ks seed m hlen hval
  cases ks with
  | nil => simp [TibeFoCipher.toSlotCipher] at hlen
  | cons k rest =>
    cases rest with
    | nil =>
      simp only [TibeFoCipher.toSlotCipher] at hval ⊢
      exact h k seed m hval
    | cons _ _ => simp [TibeFoCipher.toSlotCipher] at hlen

/-- **Honest orders are never marked void** in a checked `TibeKeyPart` (with at most one
    `PostedKey` per batch). -/
theorem honest_never_voided {T M C K : Type} [DecidableEq C]
    {S : TibeFoCipher T M C K} (hrec : S.Recovers) (hread : S.Reads)
    {cts : List (Nat × C)} {part : KeyPart T K}
    (hchk : checkKeyPart S.toSlotCipher cts part = true)
    {o : Nat × C} {e : Entry T} (hp : (o, e) ∈ cts.zip part.entries)
    {seed : T} {m : M} (ho : o.2 = S.encrypt seed m) :
    e.isVoid = false :=
  SlotEncryption.honest_never_voided (toSlotCipher_recovers hrec) hread hchk hp ho

/-- **Malformed ciphertexts are never opened** in a checked `TibeKeyPart`. -/
theorem malformed_never_opened {T M C K : Type} [DecidableEq C]
    {S : TibeFoCipher T M C K}
    {cts : List (Nat × C)} {part : KeyPart T K}
    (hchk : checkKeyPart S.toSlotCipher cts part = true)
    {o : Nat × C} {e : Entry T} (hp : (o, e) ∈ cts.zip part.entries)
    (hbad : ∀ seed m, S.encrypt seed m ≠ o.2) :
    e.isVoid = true :=
  SlotEncryption.malformed_never_opened hchk hp hbad

/-- **At most one `PostedKey` per batch**: `0` keys when all orders open, `1` key when any
    number of orders (1 or 64) are void. -/
theorem posted_key_bounded_once_per_batch {T M C K : Type} [DecidableEq C]
    {S : TibeFoCipher T M C K} {cts : List (Nat × C)} {part : KeyPart T K}
    (hchk : checkKeyPart S.toSlotCipher cts part = true) :
    part.keyCount = if voids part.entries = 0 then 0 else 1 :=
  SlotEncryption.keyset_bounded_once_per_slot hchk

private theorem settled_sum_balance : ∀ (l : List Settled) (reserved : Nat),
    (∀ s ∈ l, s.charged + s.refunded = reserved) →
    (l.map Settled.charged).sum + (l.map Settled.refunded).sum = l.length * reserved
  | [], _, _ => by simp
  | s :: ls, reserved, h => by
    have hs := h s List.mem_cons_self
    have ih := settled_sum_balance ls reserved fun x hx => h x (List.mem_cons_of_mem s hx)
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

private theorem settle_length {T : Type} (es : List (Entry T)) (reserved cost : Nat) :
    (settle es reserved cost).length = es.length := by
  unfold settle
  rw [List.length_map]
  suffices ∀ (each rest i : Nat) (l : List (Entry T)),
      (SlotEncryption.charges each rest i l).length = l.length by
    exact this _ _ 0 es
  intro each rest i l
  induction l generalizing i with
  | nil => rfl
  | cons e restL ih =>
    cases e <;> simp [SlotEncryption.charges, ih]

/-- **Void-reserve conservation (`void_reserve_conservation`).**
    For any checked batch entries `es` and `cost ≤ reserved`:
    1. Every opened order pays `0` and gets its full `reserved` back;
    2. Every order satisfies `charged ≤ cost` and `charged + refunded = reserved`;
    3. If `voids es > 0`, the void orders cover `cost` **exactly**;
    4. Total lamports across the batch are strictly conserved:
       `sum charged + sum refunded = es.length * reserved`. -/
theorem void_reserve_conservation {T : Type} (es : List (Entry T)) {reserved cost : Nat}
    (hc : cost ≤ reserved) :
    (∀ p ∈ es.zip (settle es reserved cost), p.1.isVoid = false →
      p.2.charged = 0 ∧ p.2.refunded = reserved) ∧
    (∀ s ∈ settle es reserved cost, s.charged ≤ cost ∧ s.charged + s.refunded = reserved) ∧
    (0 < voids es → ((settle es reserved cost).map Settled.charged).sum = cost) ∧
    ((settle es reserved cost).map Settled.charged).sum +
      ((settle es reserved cost).map Settled.refunded).sum = es.length * reserved := by
  obtain ⟨hfree, hbal, hsum⟩ :=
    SlotEncryption.void_settle_honest_free_and_spoilers_cover_exact_cost es hc
  refine ⟨hfree, hbal, hsum, ?_⟩
  have htot := settled_sum_balance (settle es reserved cost) reserved (fun s hs => (hbal s hs).2)
  rwa [settle_length] at htot

/-- Concrete void-reserve KAT matching `lattice_tibe::tests::full_p_r4096_n4_*`. -/
theorem tibe_void_reserve_kat :
    settle [Entry.opened 10 (), Entry.void 11] 50000 35000 =
      [⟨0, 50000⟩, ⟨35000, 15000⟩] ∧
    settle [Entry.opened 0 (), .void 1, .opened 2 (), .void 3, .void 4] 50000 35000 =
      [⟨0, 50000⟩, ⟨11667, 38333⟩, ⟨0, 50000⟩, ⟨11667, 38333⟩, ⟨11666, 38334⟩] := by
  decide

/-- **Single `PostedKey` per batch vs per-order keys (`#tooth`).**
    At `48,000 B` per `P_R4096` `PostedKey`, 64 spoiled orders still carry `48,000 B` once per
    batch, versus `3,072,000 B` if each void order carried its own key. -/
#tooth tooth_tibe_single_posted_key_vs_per_order_keys :
    let postedKeyBytes := 48000
    let batchCost (v : Nat) := if v = 0 then 0 else postedKeyBytes
    let perOrderCost (v : Nat) := v * postedKeyBytes
    batchCost 0 = 0 ∧ batchCost 1 = 48000 ∧ batchCost 64 = 48000 ∧ perOrderCost 64 = 3072000 := by
  decide

#assert_std_axioms
  tibeBatchId_toKey_inj
  tibeBatchId_unbounded_past_256
  honest_emits_at_most_one_syndrome_per_slot
  honest_syndrome_agrees_across_restart
  stake_lock_unique
  post_lock_single_syndrome_invariant
  tibe_opens_iff_locked_by_stake
  tibePublicStakes_three_open
  public_stakes_tibe_opens_iff_locked
  tooth_forked_board_without_lock_leaks_p3
  tooth_wal_rollback_emits_two_syndromes
  subset_independent_opening
  toSlotCipher_recovers
  honest_never_voided
  malformed_never_opened
  posted_key_bounded_once_per_batch
  void_reserve_conservation
  tibe_void_reserve_kat
  tooth_tibe_single_posted_key_vs_per_order_keys

end PanZk.Zkvm.LatticeTibeMempool
