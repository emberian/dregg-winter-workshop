import Spec.Prelude
import Spec.StreamReinsPire

/-!
# `Dispute58` Leaf-Pair & 2-Round On-Chain `(Coarse, Fine)` Prefix Court, Collision-Extracting Framing Immunity, `Ed448` Equivocation Soundness & Bond-Direct Unbond Safety

Formalizes:
1. **Positive Theorem 4a (`leaf_pair_telescoping_completeness`)**: Constructive completeness over
   `ℤ/Qℤ` (`0 < Q`, including canonical `Q = Q_STREAM`).
2. **Positive Theorem 4a' (`two_round_coarse_fine_no_withholding_completeness`)**: The 2-round
   explicit on-chain `(Coarse[0..M], Fine[0..K_fine])` prefix-sum protocol eliminating worker data
   withholding — proving the challenger **computably** extracts `(c*, j*)` from on-chain `coarse`/`fine`
   calldata + honest steps `h` alone!
3. **Positive Theorem 4b (`honest_worker_framing_immunity`)**: Non-vacuous constructive collision-extracting
   Merkle binding over **any** digest type (including finite 256-bit `SHA-256` — **never** assuming
   impossible global injectivity of `Digest × Digest → Digest`!): any Merkle step opening yields
   `Verdict = .exonerateWorker ∨ HasHashCollision H`!
3b. **Non-clairvoyant court (`bisect_court_false_claim_slashed_or_collision`,
   `bisect_court_honest_worker_exonerated`, §4b)**: the court state is only `(root, lo, hi)`, it judges
   Merkle openings and one executed `step`, and the challenger bisects from its own re-execution. On a
   false terminal claim every worker strategy is slashed, or `extractTranscriptCollision` computes an
   explicit Merkle collision from the public transcript. The §3 court above, by contrast, evaluates
   the full honest step vector `h` (audit `L8`).
4. **Negative Floor 5 (`channel_pda_deletion_slash_escape` & `unbond_eq_open_races_court`)** vs
   **Positive Theorem 4c (`bond_direct_unbond_extension_prevents_escape`)**.
5. **Negative Floor 6 (`single_sig_fraud_statement_slashes_honest_floor`)** vs
   **Positive Theorem 4d (`equivocation_or_fault_witness_never_slashes_honest`)**:
   Models `identity/crates/dregg-id/src/slash.rs` (`121 B` `DRGSLSH1` `FraudStatement`) and
   `dreggference/crates/dreggference-wire/src/ed448_slash.rs` (`purpose::COMPUTATIONAL_FAULT = 2`,
   `purpose::EQUIVOCATION = 3`). Proves BOTH that accepting a lone signed `FraudStatement` without a
   payload fault predicate convicts every honest operator's routine round commitment AND that requiring
   either a conflicting equivocation pair or a sound payload fault witness never slashes an honest
   deterministic signer (assuming Ed448 signature unforgeability, with collision extraction over finite digests)!
-/

namespace Spec.Dispute58

open Spec.Prelude
open Spec.StreamReinsPire

set_option autoImplicit false

/-! ## 1. Modular Ring `ℤ/Qℤ` Arithmetic & Prefix Sums -/

def zZero (Q : Nat) (hQ : 0 < Q) : Fin Q := ⟨0, hQ⟩

def zAdd (Q : Nat) (hQ : 0 < Q) (x y : Fin Q) : Fin Q :=
  ⟨(x.val + y.val) % Q, Nat.mod_lt _ hQ⟩

def zSub (Q : Nat) (hQ : 0 < Q) (x y : Fin Q) : Fin Q :=
  ⟨(x.val + Q - y.val) % Q, Nat.mod_lt _ hQ⟩

private theorem mod_add_sub_cancel_nat (Q a b : Nat) (ha : a < Q) (_hb : b < Q) :
    ((a + b) % Q + Q - b) % Q = a := by
  by_cases hlt : a + b < Q
  · rw [Nat.mod_eq_of_lt hlt]
    have h1 : a + b + Q - b = a + Q := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt ha]
  · have hlt2 : a + b - Q < Q := by omega
    have hmod : (a + b) % Q = a + b - Q := by
      have heq : a + b = (a + b - Q) + Q := by omega
      conv => lhs; rw [heq]
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt hlt2]
    rw [hmod]
    have h2 : a + b - Q + Q - b = a := by omega
    rw [h2, Nat.mod_eq_of_lt ha]

private theorem mod_sub_add_cancel_nat (Q a b : Nat) (ha : a < Q) (_hb : b < Q) :
    ((a + Q - b) % Q + b) % Q = a := by
  by_cases hle : b ≤ a
  · have hlt : a - b < Q := by omega
    have heq : a + Q - b = (a - b) + Q := by omega
    rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt hlt]
    have h2 : a - b + b = a := by omega
    rw [h2, Nat.mod_eq_of_lt ha]
  · have hlt : a + Q - b < Q := by omega
    rw [Nat.mod_eq_of_lt hlt]
    have heq : a + Q - b + b = a + Q := by omega
    rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt ha]

theorem zAdd_sub_cancel (Q : Nat) (hQ : 0 < Q) (a h : Fin Q) :
    zSub Q hQ (zAdd Q hQ a h) a = h := by
  apply Fin.ext
  simp only [zAdd, zSub]
  rw [Nat.add_comm a.val h.val]
  exact mod_add_sub_cancel_nat Q h.val a.val h.isLt a.isLt

theorem zSub_eq_imp_add (Q : Nat) (hQ : 0 < Q) (b a h : Fin Q)
    (hsub : zSub Q hQ b a = h) :
    b = zAdd Q hQ a h := by
  apply Fin.ext
  have hval : (b.val + Q - a.val) % Q = h.val := congrArg Fin.val hsub
  simp only [zAdd, ← hval]
  rw [Nat.add_comm a.val _]
  exact (mod_sub_add_cancel_nat Q b.val a.val b.isLt a.isLt).symm

theorem zAdd_assoc (Q : Nat) (hQ : 0 < Q) (x y z : Fin Q) :
    zAdd Q hQ (zAdd Q hQ x y) z = zAdd Q hQ x (zAdd Q hQ y z) := by
  apply Fin.ext
  simp only [zAdd, Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc]

theorem zAdd_zero_right (Q : Nat) (hQ : 0 < Q) (x : Fin Q) :
    zAdd Q hQ x (zZero Q hQ) = x := by
  apply Fin.ext
  simp [zAdd, zZero, Nat.mod_eq_of_lt x.isLt]

/-- Prefix sum `∑_{i=0}^{k-1} h_i (mod Q)`. -/
def prefixSumMod (Q : Nat) (hQ : 0 < Q) {L : Nat} (h : Fin L → Fin Q) : Nat → Fin Q
  | 0 => zZero Q hQ
  | k + 1 =>
    if hk : k < L then zAdd Q hQ (prefixSumMod Q hQ h k) (h ⟨k, hk⟩)
    else prefixSumMod Q hQ h k

/-- Full step sum `∑_{s=0}^{L-1} h_s (mod Q)`. -/
def totalSumMod (Q : Nat) (hQ : 0 < Q) {L : Nat} (h : Fin L → Fin Q) : Fin Q :=
  prefixSumMod Q hQ h L

/-! ## 2. Leaf-Pair Court Fault Predicates & Constructive Telescoping Completeness -/

/-- `(i)` Boundary fault: `a_0 ≠ 0 ∨ b_{L-1} ≠ target`. -/
def boundaryFault (Q : Nat) (hQ : 0 < Q) {L : Nat} (hL : 0 < L)
    (trace : Fin L → Fin Q × Fin Q) (target : Fin Q) : Prop :=
  (trace ⟨0, hL⟩).1 ≠ zZero Q hQ ∨ (trace ⟨L - 1, Nat.sub_lt hL (by decide)⟩).2 ≠ target

/-- `(ii)` Continuity fault: `∃ s < L - 1, b_s ≠ a_{s+1}`. -/
def continuityFault {Q L : Nat} (trace : Fin L → Fin Q × Fin Q) : Prop :=
  ∃ (s : Nat) (hs : s + 1 < L),
    (trace ⟨s, Nat.lt_of_succ_lt hs⟩).2 ≠ (trace ⟨s + 1, hs⟩).1

/-- `(iii)` Single-step arithmetic fault at step `s`: `b_s - a_s ≠ h_s (mod Q)`. -/
def stepFault (Q : Nat) (hQ : 0 < Q) {L : Nat}
    (trace : Fin L → Fin Q × Fin Q) (h : Fin L → Fin Q) (s : Fin L) : Prop :=
  zSub Q hQ (trace s).2 (trace s).1 ≠ h s

/-- Constructive bounded search over `0 .. k - 1` avoiding `Classical.choice`. -/
private theorem dec_forall_lt (k : Nat) (P : (i : Nat) → i < k → Prop)
    [∀ i (hi : i < k), Decidable (P i hi)] :
    (∃ i, ∃ hi : i < k, ¬ P i hi) ∨ (∀ i (hi : i < k), P i hi) := by
  induction k with
  | zero =>
    exact Or.inr (fun _ hi => absurd hi (Nat.not_lt_zero _))
  | succ k ih =>
    rcases ih (fun i hi => P i (Nat.lt_succ_of_lt hi)) with ⟨i, hi, hnot⟩ | hall
    · exact Or.inl ⟨i, Nat.lt_succ_of_lt hi, hnot⟩
    · by_cases hpk : P k (Nat.lt_succ_self k)
      · refine Or.inr (fun i hi => ?_)
        by_cases hik : i = k
        · subst hik; exact hpk
        · exact hall i (by omega)
      · exact Or.inl ⟨k, Nat.lt_succ_self k, hpk⟩

/-- **Positive Theorem 4a (`leaf_pair_telescoping_completeness`):**
    For any Leaf-Pair trace `trace = {(a_s, b_s)}_{s=0}^{L-1}` over `ℤ/Qℤ` (`0 < Q`, `1 ≤ L`),
    honest step values `h : Fin L → Fin Q`, and claimed `target : Fin Q`,
    if `target ≠ ∑_{s=0}^{L-1} h_s (mod Q)`, then **at least one** of:
    1. `boundaryFault Q hQ hL trace target` (`a_0 ≠ 0 ∨ b_{L-1} ≠ target`),
    2. `continuityFault trace` (`∃ s < L - 1, b_s ≠ a_{s+1}`), or
    3. `∃ s : Fin L, stepFault Q hQ trace h s` (`b_s - a_s ≠ h_s`)
    **must hold** (100% constructively)! -/
theorem leaf_pair_telescoping_completeness
    (Q : Nat) (hQ : 0 < Q) {L : Nat} (hL : 0 < L)
    (trace : Fin L → Fin Q × Fin Q)
    (h : Fin L → Fin Q)
    (target : Fin Q)
    (hTargetNe : target ≠ totalSumMod Q hQ h) :
    boundaryFault Q hQ hL trace target ∨
    continuityFault trace ∨
    (∃ s : Fin L, stepFault Q hQ trace h s) := by
  by_cases ha0 : (trace ⟨0, hL⟩).1 ≠ zZero Q hQ
  · exact Or.inl (Or.inl ha0)
  by_cases hbL : (trace ⟨L - 1, Nat.sub_lt hL (by decide)⟩).2 ≠ target
  · exact Or.inl (Or.inr hbL)
  have ha0_eq : (trace ⟨0, hL⟩).1 = zZero Q hQ := by
    by_cases h0 : (trace ⟨0, hL⟩).1 = zZero Q hQ; exact h0; exact False.elim (ha0 h0)
  have hbL_eq : (trace ⟨L - 1, Nat.sub_lt hL (by decide)⟩).2 = target := by
    by_cases h1 : (trace ⟨L - 1, Nat.sub_lt hL (by decide)⟩).2 = target; exact h1; exact False.elim (hbL h1)
  rcases dec_forall_lt (L - 1)
      (fun s hs => (trace ⟨s, by omega⟩).2 = (trace ⟨s + 1, by omega⟩).1) with
    ⟨s, hs, hne_cont⟩ | hContOk
  · exact Or.inr (Or.inl ⟨s, by omega, hne_cont⟩)
  rcases dec_forall_lt L
      (fun s hs => zSub Q hQ (trace ⟨s, hs⟩).2 (trace ⟨s, hs⟩).1 = h ⟨s, hs⟩) with
    ⟨s, hs, hne_step⟩ | hStepOk
  · exact Or.inr (Or.inr ⟨⟨s, hs⟩, hne_step⟩)
  have hTelescope : ∀ (s : Nat) (hs : s < L),
      (trace ⟨s, hs⟩).1 = prefixSumMod Q hQ h s ∧
      (trace ⟨s, hs⟩).2 = prefixSumMod Q hQ h (s + 1) := by
    intro s
    induction s with
    | zero =>
      intro hs
      have ha : (trace ⟨0, hs⟩).1 = prefixSumMod Q hQ h 0 := ha0_eq
      have hst := hStepOk 0 hs
      have hb := zSub_eq_imp_add Q hQ (trace ⟨0, hs⟩).2 (trace ⟨0, hs⟩).1 (h ⟨0, hs⟩) hst
      rw [ha] at hb
      refine ⟨ha, ?_⟩
      simp only [prefixSumMod, dite_pos hs]
      exact hb
    | succ s ih =>
      intro hs
      have hs_prev : s < L := Nat.lt_of_succ_lt hs
      have hs_sub : s < L - 1 := by omega
      have ih_prev := ih hs_prev
      have hcont_s := hContOk s hs_sub
      have ha_next : (trace ⟨s + 1, hs⟩).1 = prefixSumMod Q hQ h (s + 1) := by
        rw [← hcont_s]
        exact ih_prev.2
      have hst := hStepOk (s + 1) hs
      have hb_next := zSub_eq_imp_add Q hQ (trace ⟨s + 1, hs⟩).2 (trace ⟨s + 1, hs⟩).1 (h ⟨s + 1, hs⟩) hst
      rw [ha_next] at hb_next
      refine ⟨ha_next, ?_⟩
      simp only [prefixSumMod, dite_pos hs]
      exact hb_next
  have hLast := (hTelescope (L - 1) (Nat.sub_lt hL (by decide))).2
  have hL_sub_add : L - 1 + 1 = L := by omega
  rw [hL_sub_add] at hLast
  have hTargetEq : target = totalSumMod Q hQ h := by
    rw [← hbL_eq]
    exact hLast
  exact False.elim (hTargetNe hTargetEq)

/-- Specialization of `leaf_pair_telescoping_completeness` to canonical 58-bit `Q_STREAM`. -/
theorem leaf_pair_telescoping_completeness_q_stream
    {L : Nat} (hL : 0 < L)
    (trace : Fin L → Fin Q_STREAM × Fin Q_STREAM)
    (h : Fin L → Fin Q_STREAM)
    (target : Fin Q_STREAM)
    (hTargetNe : target ≠ totalSumMod Q_STREAM (by decide) h) :
    boundaryFault Q_STREAM (by decide) hL trace target ∨
    continuityFault trace ∨
    (∃ s : Fin L, stepFault Q_STREAM (by decide) trace h s) :=
  leaf_pair_telescoping_completeness Q_STREAM (by decide) hL trace h target hTargetNe

/-! ## 3. 2-Round Explicit On-Chain `(Coarse[0..M], Fine[0..K_fine])` Prefix Court (Zero Data Withholding!) -/

/-- Honest slice sum `∑_{j=0}^{K_fine-1} h(c * K_fine + j) (mod Q)` for coarse chunk `c : Fin M`. -/
def coarseChunkHonestSum (Q : Nat) (hQ : 0 < Q) {M K_fine : Nat}
    (h : Fin (M * K_fine) → Fin Q) (c : Fin M) : Fin Q :=
  totalSumMod Q hQ (fun j : Fin K_fine =>
    h ⟨c.val * K_fine + j.val, by
      have hc : c.val + 1 ≤ M := c.isLt
      have hmul : (c.val + 1) * K_fine ≤ M * K_fine := Nat.mul_le_mul_right K_fine hc
      have hexp : (c.val + 1) * K_fine = c.val * K_fine + K_fine := Nat.succ_mul c.val K_fine
      omega⟩)

private theorem prefixSumMod_split_chunk (Q : Nat) (hQ : 0 < Q) {M K_fine : Nat}
    (h : Fin (M * K_fine) → Fin Q) (c : Fin M) :
    prefixSumMod Q hQ h ((c.val + 1) * K_fine) =
      zAdd Q hQ (prefixSumMod Q hQ h (c.val * K_fine)) (coarseChunkHonestSum Q hQ h c) := by
  unfold coarseChunkHonestSum totalSumMod
  suffices ∀ j ≤ K_fine,
      prefixSumMod Q hQ h (c.val * K_fine + j) =
        zAdd Q hQ (prefixSumMod Q hQ h (c.val * K_fine))
          (prefixSumMod Q hQ (fun l : Fin K_fine =>
            h ⟨c.val * K_fine + l.val, by
              have hmul : (c.val + 1) * K_fine ≤ M * K_fine := Nat.mul_le_mul_right K_fine c.isLt
              have hexp : (c.val + 1) * K_fine = c.val * K_fine + K_fine := Nat.succ_mul c.val K_fine
              omega⟩) j) by
    have hK := this K_fine (Nat.le_refl K_fine)
    have hmul_eq : (c.val + 1) * K_fine = c.val * K_fine + K_fine := Nat.succ_mul c.val K_fine
    rwa [hmul_eq]
  intro j hjK
  induction j with
  | zero =>
    simp only [Nat.add_zero, prefixSumMod]
    exact (zAdd_zero_right Q hQ _).symm
  | succ j ih =>
    have hj_lt : j < K_fine := hjK
    have htot_lt : c.val * K_fine + j < M * K_fine := by
      have hmul : (c.val + 1) * K_fine ≤ M * K_fine := Nat.mul_le_mul_right K_fine c.isLt
      have hexp : (c.val + 1) * K_fine = c.val * K_fine + K_fine := Nat.succ_mul c.val K_fine
      omega
    have hadd_succ : c.val * K_fine + (j + 1) = (c.val * K_fine + j) + 1 := by omega
    rw [hadd_succ, prefixSumMod, dite_pos htot_lt, ih (Nat.le_of_lt hj_lt),
        prefixSumMod, dite_pos hj_lt, zAdd_assoc]

/-- Computable bounded search returning the first `i : Fin N` failing `pred i`, or `none` if all pass. -/
def findFirstMismatch {N : Nat} (pred : Fin N → Bool) : Option (Fin N) :=
  let rec go (k : Nat) : Option (Fin N) :=
    if hk : k < N then
      if pred ⟨k, hk⟩ then go (k + 1) else some ⟨k, hk⟩
    else
      none
  termination_by N - k
  go 0

private theorem findFirstMismatch_spec {N : Nat} (pred : Fin N → Bool) :
    (∃ idx : Fin N, findFirstMismatch pred = some idx ∧ pred idx = false) ∨
    (findFirstMismatch pred = none ∧ ∀ idx : Fin N, pred idx = true) := by
  unfold findFirstMismatch
  suffices ∀ k,
      (∀ i : Fin N, i.val < k → pred i = true) →
      (∃ idx : Fin N, findFirstMismatch.go pred k = some idx ∧ pred idx = false) ∨
      (findFirstMismatch.go pred k = none ∧ ∀ idx : Fin N, pred idx = true) by
    exact this 0 (fun _ hi => absurd hi (Nat.not_lt_zero _))
  intro k
  -- Induction on `N - k`:
  suffices ∀ rem k, N - k = rem →
      (∀ i : Fin N, i.val < k → pred i = true) →
      (∃ idx : Fin N, findFirstMismatch.go pred k = some idx ∧ pred idx = false) ∨
      (findFirstMismatch.go pred k = none ∧ ∀ idx : Fin N, pred idx = true) by
    exact this (N - k) k rfl
  intro rem
  induction rem with
  | zero =>
    intro k hrem hprev
    have hge : ¬ (k < N) := by omega
    unfold findFirstMismatch.go
    rw [dite_neg hge]
    exact Or.inr ⟨rfl, fun idx => hprev idx (by omega)⟩
  | succ rem ih =>
    intro k hrem hprev
    have hk : k < N := by omega
    unfold findFirstMismatch.go
    rw [dite_pos hk]
    cases hp : pred ⟨k, hk⟩ with
    | false =>
      rw [ite_neg (by decide)]
      exact Or.inl ⟨⟨k, hk⟩, rfl, hp⟩
    | true =>
      rw [ite_pos rfl]
      apply ih (k + 1) (by omega)
      intro i hi
      by_cases hik : i.val = k
      · have heq : i = ⟨k, hk⟩ := Fin.ext hik
        rwa [heq]
      · exact hprev i (by omega)

/-- **Challenger Round 1 Computable Selector:** Given only the worker's on-chain `coarse : Fin (M + 1) → Fin Q`
    calldata and the challenger's honest step values `h`, computably finds the faulty coarse chunk `c*`! -/
def challengerSelectCoarseChunk (Q : Nat) (hQ : 0 < Q) {M K_fine : Nat}
    (coarse : Fin (M + 1) → Fin Q) (h : Fin (M * K_fine) → Fin Q) : Option (Fin M) :=
  findFirstMismatch (fun c : Fin M =>
    decide (zSub Q hQ (coarse ⟨c.val + 1, Nat.succ_lt_succ c.isLt⟩)
                      (coarse ⟨c.val, Nat.lt_succ_of_lt c.isLt⟩) =
            coarseChunkHonestSum Q hQ h c))

/-- **Challenger Round 2 Computable Selector:** Given only the worker's on-chain `fine : Fin (K_fine + 1) → Fin Q`
    calldata for chunk `c*` and the challenger's honest step values `h`, computably finds the exact faulty step `j*`! -/
def challengerSelectFineStep (Q : Nat) (hQ : 0 < Q) {M K_fine : Nat}
    (c : Fin M) (fine : Fin (K_fine + 1) → Fin Q) (h : Fin (M * K_fine) → Fin Q) : Option (Fin K_fine) :=
  findFirstMismatch (fun j : Fin K_fine =>
    let globalIdx : Fin (M * K_fine) := ⟨c.val * K_fine + j.val, by
      have hmul : (c.val + 1) * K_fine ≤ M * K_fine := Nat.mul_le_mul_right K_fine c.isLt
      have hexp : (c.val + 1) * K_fine = c.val * K_fine + K_fine := Nat.succ_mul c.val K_fine
      omega⟩
    decide (zSub Q hQ (fine ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩)
                      (fine ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) =
            h globalIdx))

/-- **Positive Theorem 4a' (`two_round_coarse_fine_no_withholding_completeness`):**
    In the 2-round explicit on-chain `(Coarse[0..M], Fine[0..K_fine])` prefix-sum court (where
    non-response in either round slashes by timeout and posted arrays live directly on-chain,
    eliminating `P0-4` off-chain leaf withholding!):
    Whenever `target ≠ totalSumMod Q hQ h`:
    1. Either Round 1 on-chain boundary check immediately slashes (`coarse 0 ≠ 0 ∨ coarse M ≠ target`), OR
    2. `challengerSelectCoarseChunk` **computably outputs `some c*`** from `(coarse, h)` alone, and for
       **every** Round 2 `fine` array posted on-chain by the worker:
       - Either Round 2 on-chain boundary check immediately slashes (`fine 0 ≠ coarse c* ∨ fine K_fine ≠ coarse (c* + 1)`), OR
       - `challengerSelectFineStep` **computably outputs `some j*`** where `fine (j* + 1) - fine j* ≠ h (c* * K_fine + j*)`! -/
theorem two_round_coarse_fine_no_withholding_completeness
    (Q : Nat) (hQ : 0 < Q) {M K_fine : Nat} (_hM : 0 < M) (_hK : 0 < K_fine)
    (coarse : Fin (M + 1) → Fin Q)
    (h : Fin (M * K_fine) → Fin Q)
    (target : Fin Q)
    (hTargetNe : target ≠ totalSumMod Q hQ h) :
    (coarse ⟨0, Nat.zero_lt_succ M⟩ ≠ zZero Q hQ ∨
     coarse ⟨M, Nat.lt_succ_self M⟩ ≠ target) ∨
    (∃ cStar : Fin M,
      challengerSelectCoarseChunk Q hQ coarse h = some cStar ∧
      ∀ fine : Fin (K_fine + 1) → Fin Q,
        (fine ⟨0, Nat.zero_lt_succ K_fine⟩ ≠ coarse ⟨cStar.val, Nat.lt_succ_of_lt cStar.isLt⟩ ∨
         fine ⟨K_fine, Nat.lt_succ_self K_fine⟩ ≠ coarse ⟨cStar.val + 1, Nat.succ_lt_succ cStar.isLt⟩) ∨
        (∃ jStar : Fin K_fine,
          challengerSelectFineStep Q hQ cStar fine h = some jStar ∧
          zSub Q hQ (fine ⟨jStar.val + 1, Nat.succ_lt_succ jStar.isLt⟩)
                    (fine ⟨jStar.val, Nat.lt_succ_of_lt jStar.isLt⟩) ≠
            h ⟨cStar.val * K_fine + jStar.val, by
              have hmul : (cStar.val + 1) * K_fine ≤ M * K_fine := Nat.mul_le_mul_right K_fine cStar.isLt
              have hexp : (cStar.val + 1) * K_fine = cStar.val * K_fine + K_fine := Nat.succ_mul cStar.val K_fine
              omega⟩)) := by
  by_cases hc0 : coarse ⟨0, Nat.zero_lt_succ M⟩ ≠ zZero Q hQ
  · exact Or.inl (Or.inl hc0)
  by_cases hcM : coarse ⟨M, Nat.lt_succ_self M⟩ ≠ target
  · exact Or.inl (Or.inr hcM)
  have hc0_eq : coarse ⟨0, Nat.zero_lt_succ M⟩ = zZero Q hQ := by
    by_cases h0 : coarse ⟨0, Nat.zero_lt_succ M⟩ = zZero Q hQ; exact h0; exact False.elim (hc0 h0)
  have hcM_eq : coarse ⟨M, Nat.lt_succ_self M⟩ = target := by
    by_cases h1 : coarse ⟨M, Nat.lt_succ_self M⟩ = target; exact h1; exact False.elim (hcM h1)
  unfold challengerSelectCoarseChunk
  rcases findFirstMismatch_spec (fun c : Fin M =>
      decide (zSub Q hQ (coarse ⟨c.val + 1, Nat.succ_lt_succ c.isLt⟩)
                        (coarse ⟨c.val, Nat.lt_succ_of_lt c.isLt⟩) =
              coarseChunkHonestSum Q hQ h c)) with
    ⟨cStar, hFoundC, hFalseC⟩ | ⟨_, hAllCoarseOk⟩
  · refine Or.inr ⟨cStar, hFoundC, ?_⟩
    have hChunkNe : zSub Q hQ (coarse ⟨cStar.val + 1, Nat.succ_lt_succ cStar.isLt⟩)
                              (coarse ⟨cStar.val, Nat.lt_succ_of_lt cStar.isLt⟩) ≠
                    coarseChunkHonestSum Q hQ h cStar :=
      of_decide_eq_false hFalseC
    intro fine
    by_cases hf0 : fine ⟨0, Nat.zero_lt_succ K_fine⟩ ≠ coarse ⟨cStar.val, Nat.lt_succ_of_lt cStar.isLt⟩
    · exact Or.inl (Or.inl hf0)
    by_cases hfK : fine ⟨K_fine, Nat.lt_succ_self K_fine⟩ ≠ coarse ⟨cStar.val + 1, Nat.succ_lt_succ cStar.isLt⟩
    · exact Or.inl (Or.inr hfK)
    have hf0_eq : fine ⟨0, Nat.zero_lt_succ K_fine⟩ = coarse ⟨cStar.val, Nat.lt_succ_of_lt cStar.isLt⟩ := by
      by_cases h0 : fine ⟨0, Nat.zero_lt_succ K_fine⟩ = coarse ⟨cStar.val, Nat.lt_succ_of_lt cStar.isLt⟩
      · exact h0
      · exact False.elim (hf0 h0)
    have hfK_eq : fine ⟨K_fine, Nat.lt_succ_self K_fine⟩ = coarse ⟨cStar.val + 1, Nat.succ_lt_succ cStar.isLt⟩ := by
      by_cases h1 : fine ⟨K_fine, Nat.lt_succ_self K_fine⟩ = coarse ⟨cStar.val + 1, Nat.succ_lt_succ cStar.isLt⟩
      · exact h1
      · exact False.elim (hfK h1)
    unfold challengerSelectFineStep
    rcases findFirstMismatch_spec (fun j : Fin K_fine =>
        let globalIdx : Fin (M * K_fine) := ⟨cStar.val * K_fine + j.val, by
          have hmul : (cStar.val + 1) * K_fine ≤ M * K_fine := Nat.mul_le_mul_right K_fine cStar.isLt
          have hexp : (cStar.val + 1) * K_fine = cStar.val * K_fine + K_fine := Nat.succ_mul cStar.val K_fine
          omega⟩
        decide (zSub Q hQ (fine ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩)
                          (fine ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) =
                h globalIdx)) with
      ⟨jStar, hFoundJ, hFalseJ⟩ | ⟨_, hAllFineOk⟩
    · exact Or.inr ⟨jStar, hFoundJ, of_decide_eq_false hFalseJ⟩
    · -- All fine steps matched `h`: telescope `fine` from `0` to `K_fine` to contradict `hChunkNe`!
      let hLocal : Fin K_fine → Fin Q := fun j =>
        h ⟨cStar.val * K_fine + j.val, by
          have hmul : (cStar.val + 1) * K_fine ≤ M * K_fine := Nat.mul_le_mul_right K_fine cStar.isLt
          have hexp : (cStar.val + 1) * K_fine = cStar.val * K_fine + K_fine := Nat.succ_mul cStar.val K_fine
          omega⟩
      have hFineTel : ∀ k (hk : k ≤ K_fine),
          fine ⟨k, Nat.lt_succ_of_le hk⟩ =
            zAdd Q hQ (coarse ⟨cStar.val, Nat.lt_succ_of_lt cStar.isLt⟩) (prefixSumMod Q hQ hLocal k) := by
        intro k hk
        induction k with
        | zero =>
          simp only [prefixSumMod]
          rw [zAdd_zero_right]
          exact hf0_eq
        | succ k ih =>
          have hk_lt : k < K_fine := hk
          have hstep := of_decide_eq_true (hAllFineOk ⟨k, hk_lt⟩)
          have hadd := zSub_eq_imp_add Q hQ _ _ _ hstep
          rw [ih (Nat.le_of_lt hk_lt)] at hadd
          simp only [prefixSumMod, dite_pos hk_lt]
          rw [← zAdd_assoc]
          exact hadd
      have hTop := hFineTel K_fine (Nat.le_refl K_fine)
      rw [hfK_eq] at hTop
      have hSubEq : zSub Q hQ (coarse ⟨cStar.val + 1, Nat.succ_lt_succ cStar.isLt⟩)
                              (coarse ⟨cStar.val, Nat.lt_succ_of_lt cStar.isLt⟩) =
                    coarseChunkHonestSum Q hQ h cStar := by
        rw [hTop]
        exact zAdd_sub_cancel Q hQ _ _
      exact False.elim (hChunkNe hSubEq)
  · -- All coarse chunks matched `coarseChunkHonestSum`: telescope `coarse` to contradict `hTargetNe`!
    have hCoarseTel : ∀ c (hc : c ≤ M),
        coarse ⟨c, Nat.lt_succ_of_le hc⟩ = prefixSumMod Q hQ h (c * K_fine) := by
      intro c hc
      induction c with
      | zero =>
        simp only [Nat.zero_mul, prefixSumMod]
        exact hc0_eq
      | succ c ih =>
        have hc_lt : c < M := hc
        have hstep := of_decide_eq_true (hAllCoarseOk ⟨c, hc_lt⟩)
        have hadd := zSub_eq_imp_add Q hQ _ _ _ hstep
        rw [ih (Nat.le_of_lt hc_lt)] at hadd
        rw [prefixSumMod_split_chunk Q hQ h ⟨c, hc_lt⟩]
        exact hadd
    have hTop := hCoarseTel M (Nat.le_refl M)
    rw [hcM_eq] at hTop
    exact False.elim (hTargetNe hTop)

/-- Terminal court verdict in the 2-round explicit `(Coarse, Fine)` prefix-sum court. -/
inductive DisputeVerdict where
  | slashWorker
  | exonerateWorker
  deriving DecidableEq, Repr

/-- Worker's Round 1 (`WaitingCoarse`) action: post explicit `coarse : Fin (M + 1) → Fin Q`
    calldata on-chain before deadline, or miss the deadline (`timeout`). -/
inductive WorkerRound1Action (Q M : Nat) where
  | postCoarse (coarse : Fin (M + 1) → Fin Q)
  | timeout

/-- Worker's Round 2 (`WaitingFine`) action on challenged coarse chunk `c*`: post explicit
    `fine : Fin (K_fine + 1) → Fin Q` calldata on-chain before deadline, or miss the deadline (`timeout`). -/
inductive WorkerRound2Action (Q K_fine : Nat) where
  | postFine (fine : Fin (K_fine + 1) → Fin Q)
  | timeout

/-- Complete on-chain 2-round `(Coarse, Fine)` state machine with the **worker-timeout-slashes-worker**
    default rule in both `WaitingCoarse` and `WaitingFine` (eliminating off-chain leaf withholding!). -/
def adjudicateTwoRoundCoarseFine
    (Q : Nat) (hQ : 0 < Q) {M K_fine : Nat}
    (h : Fin (M * K_fine) → Fin Q)
    (target : Fin Q)
    (r1 : WorkerRound1Action Q M)
    (r2 : Fin M → WorkerRound2Action Q K_fine) : DisputeVerdict :=
  match r1 with
  | .timeout => .slashWorker
  | .postCoarse coarse =>
    if coarse ⟨0, Nat.zero_lt_succ M⟩ ≠ zZero Q hQ ∨
       coarse ⟨M, Nat.lt_succ_self M⟩ ≠ target then
      .slashWorker
    else
      match challengerSelectCoarseChunk Q hQ coarse h with
      | none => .exonerateWorker
      | some cStar =>
        match r2 cStar with
        | .timeout => .slashWorker
        | .postFine fine =>
          if fine ⟨0, Nat.zero_lt_succ K_fine⟩ ≠ coarse ⟨cStar.val, Nat.lt_succ_of_lt cStar.isLt⟩ ∨
             fine ⟨K_fine, Nat.lt_succ_self K_fine⟩ ≠ coarse ⟨cStar.val + 1, Nat.succ_lt_succ cStar.isLt⟩ then
            .slashWorker
          else
            match challengerSelectFineStep Q hQ cStar fine h with
            | some _ => .slashWorker
            | none => .exonerateWorker

/-- Honest worker's canonical Round 1 coarse prefix array `coarse c = ∑_{i < c * K_fine} h_i (mod Q)`. -/
def honestCoarseTrace (Q : Nat) (hQ : 0 < Q) {M K_fine : Nat}
    (h : Fin (M * K_fine) → Fin Q) : Fin (M + 1) → Fin Q :=
  fun c => prefixSumMod Q hQ h (c.val * K_fine)

/-- **Challenger-side completeness (`two_round_court_cheater_always_slashed`).** NOTE: this court
    evaluates the selectors and the final step against the full honest step vector `h`, i.e. it
    trusts the challenger's local recomputation as ground truth. The on-chain court that judges
    only Merkle openings and one executed `step` is `courtRun` in §4b, with
    `bisect_court_false_claim_slashed_or_collision`.
    Statement:
    Under the 2-round explicit `(Coarse, Fine)` protocol + worker-timeout-slashes-worker rule,
    whenever a worker claims `target ≠ totalSumMod Q hQ h`, **every** worker strategy `(r1, r2)` —
    including Round 1 timeout, Round 2 timeout, bad boundaries, or arbitrary on-chain prefix arrays —
    terminates deterministically in `DisputeVerdict.slashWorker`! -/
theorem two_round_court_cheater_always_slashed
    (Q : Nat) (hQ : 0 < Q) {M K_fine : Nat} (hM : 0 < M) (hK : 0 < K_fine)
    (h : Fin (M * K_fine) → Fin Q)
    (target : Fin Q)
    (hTargetNe : target ≠ totalSumMod Q hQ h)
    (r1 : WorkerRound1Action Q M)
    (r2 : Fin M → WorkerRound2Action Q K_fine) :
    adjudicateTwoRoundCoarseFine Q hQ h target r1 r2 = .slashWorker := by
  cases r1 with
  | timeout => rfl
  | postCoarse coarse =>
    unfold adjudicateTwoRoundCoarseFine
    dsimp only
    rcases two_round_coarse_fine_no_withholding_completeness Q hQ hM hK coarse h target hTargetNe with
      hBadBound | ⟨cStar, hSelC, hFineAll⟩
    · rw [ite_pos hBadBound]
    · by_cases hBound :
          coarse ⟨0, Nat.zero_lt_succ M⟩ ≠ zZero Q hQ ∨
          coarse ⟨M, Nat.lt_succ_self M⟩ ≠ target
      · rw [ite_pos hBound]
      · rw [ite_neg hBound, hSelC]
        dsimp only
        cases hr2 : r2 cStar with
        | timeout => rfl
        | postFine fine =>
          dsimp only
          rcases hFineAll fine with hBadFineBound | ⟨jStar, hSelJ, _⟩
          · rw [ite_pos hBadFineBound]
          · by_cases hFB :
                fine ⟨0, Nat.zero_lt_succ K_fine⟩ ≠ coarse ⟨cStar.val, Nat.lt_succ_of_lt cStar.isLt⟩ ∨
                fine ⟨K_fine, Nat.lt_succ_self K_fine⟩ ≠ coarse ⟨cStar.val + 1, Nat.succ_lt_succ cStar.isLt⟩
            · rw [ite_pos hFB]
            · rw [ite_neg hFB, hSelJ]

/-- **Honest-Worker Completeness of the 2-Round Court (`two_round_court_honest_worker_exonerated`):**
    An honest worker claiming `target = totalSumMod Q hQ h` who posts `honestCoarseTrace Q hQ h`
    before deadline is deterministically exonerated (`DisputeVerdict.exonerateWorker`)! -/
theorem two_round_court_honest_worker_exonerated
    (Q : Nat) (hQ : 0 < Q) {M K_fine : Nat}
    (h : Fin (M * K_fine) → Fin Q)
    (r2 : Fin M → WorkerRound2Action Q K_fine) :
    adjudicateTwoRoundCoarseFine Q hQ h (totalSumMod Q hQ h)
      (.postCoarse (honestCoarseTrace Q hQ h)) r2 = .exonerateWorker := by
  unfold adjudicateTwoRoundCoarseFine
  dsimp only
  have hBoundOk :
      ¬ (honestCoarseTrace Q hQ h ⟨0, Nat.zero_lt_succ M⟩ ≠ zZero Q hQ ∨
         honestCoarseTrace Q hQ h ⟨M, Nat.lt_succ_self M⟩ ≠ totalSumMod Q hQ h) := by
    intro hBad
    rcases hBad with h0 | hM
    · exact h0 (by simp [honestCoarseTrace, prefixSumMod])
    · exact hM (by rfl)
  rw [ite_neg hBoundOk]
  have hSelNone : challengerSelectCoarseChunk Q hQ (honestCoarseTrace Q hQ h) h = none := by
    unfold challengerSelectCoarseChunk
    rcases findFirstMismatch_spec (fun c : Fin M =>
        decide (zSub Q hQ (honestCoarseTrace Q hQ h ⟨c.val + 1, Nat.succ_lt_succ c.isLt⟩)
                          (honestCoarseTrace Q hQ h ⟨c.val, Nat.lt_succ_of_lt c.isLt⟩) =
                coarseChunkHonestSum Q hQ h c)) with
      ⟨cStar, _, hFalse⟩ | ⟨hNone, _⟩
    · exfalso
      have hNe := of_decide_eq_false hFalse
      apply hNe
      unfold honestCoarseTrace
      dsimp only
      rw [prefixSumMod_split_chunk Q hQ h cStar]
      exact zAdd_sub_cancel Q hQ _ _
    · exact hNone
  rw [hSelNone]

/-! ## 4. Non-Vacuous Collision-Extracting Merkle Commitments & `honest_worker_framing_immunity` -/

/-- Domain-separated leaf + internal-node Merkle hash family (instantiable by finite 256-bit `SHA-256`!). -/
structure MerkleHash (Leaf Digest : Type) where
  hashLeaf : Leaf → Digest
  hashNode : Digest → Digest → Digest

/-- Concrete hash collision witness (leaf-leaf, node-node, or leaf-node domain collision).
    Never assumed absent as an unrealizable global injectivity axiom; instead extracted constructively! -/
def HasHashCollision {Leaf Digest : Type} (H : MerkleHash Leaf Digest) : Prop :=
  (∃ x y : Leaf, x ≠ y ∧ H.hashLeaf x = H.hashLeaf y) ∨
  (∃ a₁ b₁ a₂ b₂ : Digest, (a₁ ≠ a₂ ∨ b₁ ≠ b₂) ∧ H.hashNode a₁ b₁ = H.hashNode a₂ b₂) ∨
  (∃ (x : Leaf) (a b : Digest), H.hashLeaf x = H.hashNode a b)

/-- Binary Merkle tree over `Leaf`. -/
inductive MerkleTree (Leaf : Type) where
  | leaf (val : Leaf) : MerkleTree Leaf
  | node (left right : MerkleTree Leaf) : MerkleTree Leaf

/-- Single step in a top-down Merkle authentication path. -/
inductive MerkleStep (Digest : Type) where
  | fromLeft (rightSibling : Digest) : MerkleStep Digest
  | fromRight (leftSibling : Digest) : MerkleStep Digest

def treeRoot {Leaf Digest : Type} (H : MerkleHash Leaf Digest) : MerkleTree Leaf → Digest
  | .leaf v => H.hashLeaf v
  | .node l r => H.hashNode (treeRoot H l) (treeRoot H r)

def verifyMerkleTD {Leaf Digest : Type} (H : MerkleHash Leaf Digest)
    (leafVal : Leaf) : List (MerkleStep Digest) → Digest → Prop
  | [], root => H.hashLeaf leafVal = root
  | .fromLeft rightSib :: rest, root =>
      ∃ leftDigest : Digest, H.hashNode leftDigest rightSib = root ∧ verifyMerkleTD H leafVal rest leftDigest
  | .fromRight leftSib :: rest, root =>
      ∃ rightDigest : Digest, H.hashNode leftSib rightDigest = root ∧ verifyMerkleTD H leafVal rest rightDigest

def pathDirections {Digest : Type} : List (MerkleStep Digest) → List Bool
  | [] => []
  | .fromLeft _ :: rest => false :: pathDirections rest
  | .fromRight _ :: rest => true :: pathDirections rest

def treeLookup {Leaf : Type} : MerkleTree Leaf → List Bool → Option Leaf
  | .leaf v, [] => some v
  | .leaf _, _ :: _ => none
  | .node _ _, [] => none
  | .node l _, false :: ds => treeLookup l ds
  | .node _ r, true :: ds => treeLookup r ds

/-- **Non-Vacuous Collision-Extracting Merkle Binding Lemma (`merkle_opening_binding_or_collision`):**
    Over **any** finite or infinite `Digest` type (e.g. `BitVec 256` / `Fin (2^256)` for SHA-256,
    with **zero** global injectivity assumptions!), any valid Merkle opening against `treeRoot H tree`
    either matches the exact committed leaf `treeLookup tree (pathDirections path) = some leafVal`
    OR constructively yields an explicit hash collision `HasHashCollision H`! -/
theorem merkle_opening_binding_or_collision
    {Leaf Digest : Type} [DecidableEq Leaf] [DecidableEq Digest]
    (H : MerkleHash Leaf Digest)
    (tree : MerkleTree Leaf) (leafVal : Leaf) (path : List (MerkleStep Digest))
    (hVer : verifyMerkleTD H leafVal path (treeRoot H tree)) :
    treeLookup tree (pathDirections path) = some leafVal ∨ HasHashCollision H := by
  induction path generalizing tree with
  | nil =>
    cases tree with
    | leaf v =>
      simp only [verifyMerkleTD, treeRoot] at hVer
      by_cases heq : leafVal = v
      · subst heq; exact Or.inl rfl
      · exact Or.inr (Or.inl ⟨leafVal, v, heq, hVer⟩)
    | node l r =>
      simp only [verifyMerkleTD, treeRoot] at hVer
      exact Or.inr (Or.inr (Or.inr ⟨leafVal, treeRoot H l, treeRoot H r, hVer⟩))
  | cons step rest ih =>
    cases step with
    | fromLeft rightSib =>
      rcases hVer with ⟨leftDigest, hNodeEq, hRest⟩
      cases tree with
      | leaf v =>
        simp only [treeRoot] at hNodeEq
        exact Or.inr (Or.inr (Or.inr ⟨v, leftDigest, rightSib, hNodeEq.symm⟩))
      | node l r =>
        simp only [treeRoot] at hNodeEq
        by_cases hl : leftDigest = treeRoot H l
        · by_cases hr : rightSib = treeRoot H r
          · subst hl
            simp only [pathDirections, treeLookup]
            exact ih l hRest
          · exact Or.inr (Or.inr (Or.inl ⟨leftDigest, rightSib, treeRoot H l, treeRoot H r, Or.inr hr, hNodeEq⟩))
        · exact Or.inr (Or.inr (Or.inl ⟨leftDigest, rightSib, treeRoot H l, treeRoot H r, Or.inl hl, hNodeEq⟩))
    | fromRight leftSib =>
      rcases hVer with ⟨rightDigest, hNodeEq, hRest⟩
      cases tree with
      | leaf v =>
        simp only [treeRoot] at hNodeEq
        exact Or.inr (Or.inr (Or.inr ⟨v, leftSib, rightDigest, hNodeEq.symm⟩))
      | node l r =>
        simp only [treeRoot] at hNodeEq
        by_cases hl : leftSib = treeRoot H l
        · by_cases hr : rightDigest = treeRoot H r
          · subst hr
            simp only [pathDirections, treeLookup]
            exact ih r hRest
          · exact Or.inr (Or.inr (Or.inl ⟨leftSib, rightDigest, treeRoot H l, treeRoot H r, Or.inr hr, hNodeEq⟩))
        · exact Or.inr (Or.inr (Or.inl ⟨leftSib, rightDigest, treeRoot H l, treeRoot H r, Or.inl hl, hNodeEq⟩))

/-- Honest worker's canonical Leaf-Pair trace `a_s = ∑_{i < s} h_i`, `b_s = ∑_{i ≤ s} h_i (mod Q)`. -/
def honestLeafPairTrace (Q : Nat) (hQ : 0 < Q) {L : Nat} (h : Fin L → Fin Q) :
    Fin L → Fin Q × Fin Q :=
  fun s => (prefixSumMod Q hQ h s.val, prefixSumMod Q hQ h (s.val + 1))

/-- Computable bottom-up/top-down Merkle root evaluator matching `verifyMerkleTD`. -/
def computeMerkleRootTD {Leaf Digest : Type} (H : MerkleHash Leaf Digest)
    (leafVal : Leaf) : List (MerkleStep Digest) → Digest
  | [] => H.hashLeaf leafVal
  | .fromLeft rightSib :: rest => H.hashNode (computeMerkleRootTD H leafVal rest) rightSib
  | .fromRight leftSib :: rest => H.hashNode leftSib (computeMerkleRootTD H leafVal rest)

theorem computeMerkleRootTD_imp_verify {Leaf Digest : Type} (H : MerkleHash Leaf Digest)
    (leafVal : Leaf) :
    ∀ (path : List (MerkleStep Digest)) (root : Digest),
      computeMerkleRootTD H leafVal path = root → verifyMerkleTD H leafVal path root
  | [], _, hEq => hEq
  | .fromLeft _ :: rest, _, hEq => ⟨computeMerkleRootTD H leafVal rest, hEq, computeMerkleRootTD_imp_verify H leafVal rest _ rfl⟩
  | .fromRight _ :: rest, _, hEq => ⟨computeMerkleRootTD H leafVal rest, hEq, computeMerkleRootTD_imp_verify H leafVal rest _ rfl⟩

/-- Computable court step verdict on an opened Merkle leaf pair `(a_s, b_s)`. -/
def adjudicateMerkleLeafStep {Digest : Type} [DecidableEq Digest]
    (Q : Nat) (hQ : 0 < Q)
    (H : MerkleHash (Fin Q × Fin Q) Digest)
    (root : Digest) (expectedDirs : List Bool) (expectedH : Fin Q)
    (openedPair : Fin Q × Fin Q) (path : List (MerkleStep Digest)) : DisputeVerdict :=
  if pathDirections path = expectedDirs ∧ computeMerkleRootTD H openedPair path = root then
    if zSub Q hQ openedPair.2 openedPair.1 = expectedH then .exonerateWorker else .slashWorker
  else
    .exonerateWorker

/-- Explicit hash collision witness alias matching our security specification. -/
abbrev ExplicitHashCollisionExtracted {Leaf Digest : Type} (H : MerkleHash Leaf Digest) : Prop :=
  HasHashCollision H

/-- **Positive Theorem 4b (`honest_worker_framing_immunity`):**
    Valid over **every** `Digest` type (including finite 256-bit SHA-256, **zero** vacuous assumptions!):
    1. An honest worker's Leaf-Pair trace `a_s = ∑_{i < s} h_i, b_s = ∑_{i ≤ s} h_i (mod Q)`
       with `target = ∑_{i < L} h_i (mod Q)` satisfies:
       `¬ boundaryFault ∧ ¬ continuityFault ∧ (∀ s, ¬ stepFault s)` unconditionally!
    2. For any Merkle tree `tree` committing to `honestLeafPairTrace Q hQ h` at addresses `stepDirs`,
       any valid Merkle opening against `treeRoot H tree` either agrees with the honest step/continuity
       equations (`openedPair.2 - openedPair.1 = h s`, `pair_s.2 = pair_next.1`, and court verdict
       `adjudicateMerkleLeafStep ... = .exonerateWorker`) OR constructively exhibits a concrete hash
       collision `ExplicitHashCollisionExtracted H` (`HasHashCollision H`)! -/
theorem honest_worker_framing_immunity
    {Digest : Type} [DecidableEq Digest]
    {Q : Nat} (hQ : 0 < Q) {L : Nat} (hL : 0 < L)
    (H : MerkleHash (Fin Q × Fin Q) Digest)
    (h : Fin L → Fin Q)
    (tree : MerkleTree (Fin Q × Fin Q))
    (stepDirs : Fin L → List Bool)
    (hTreeCommits : ∀ s : Fin L, treeLookup tree (stepDirs s) = some (honestLeafPairTrace Q hQ h s)) :
    let trace := honestLeafPairTrace Q hQ h
    let target := totalSumMod Q hQ h
    let root := treeRoot H tree
    ¬ boundaryFault Q hQ hL trace target ∧
    ¬ continuityFault trace ∧
    (∀ s : Fin L, ¬ stepFault Q hQ trace h s) ∧
    (∀ (s : Fin L) (openedPair : Fin Q × Fin Q) (path : List (MerkleStep Digest)),
      pathDirections path = stepDirs s →
      verifyMerkleTD H openedPair path root →
      zSub Q hQ openedPair.2 openedPair.1 = h s ∨ ExplicitHashCollisionExtracted H) ∧
    (∀ (s : Nat) (hs : s + 1 < L)
       (pair_s pair_next : Fin Q × Fin Q)
       (path_s path_next : List (MerkleStep Digest)),
      pathDirections path_s = stepDirs ⟨s, Nat.lt_of_succ_lt hs⟩ →
      pathDirections path_next = stepDirs ⟨s + 1, hs⟩ →
      verifyMerkleTD H pair_s path_s root →
      verifyMerkleTD H pair_next path_next root →
      pair_s.2 = pair_next.1 ∨ ExplicitHashCollisionExtracted H) ∧
    (∀ (s : Fin L) (openedPair : Fin Q × Fin Q) (path : List (MerkleStep Digest)),
      adjudicateMerkleLeafStep Q hQ H root (stepDirs s) (h s) openedPair path = .exonerateWorker ∨
      ExplicitHashCollisionExtracted H) := by
  intro trace target root
  have hNoBoundary : ¬ boundaryFault Q hQ hL trace target := by
    intro hbf
    rcases hbf with ha0 | hbL
    · exact ha0 rfl
    · apply hbL
      dsimp only [trace, target, honestLeafPairTrace, totalSumMod]
      have hsub : L - 1 + 1 = L := by omega
      rw [hsub]
  have hNoCont : ¬ continuityFault trace := by
    intro ⟨s, hs, hne⟩
    exact hne rfl
  have hNoStep : ∀ s : Fin L, ¬ stepFault Q hQ trace h s := by
    intro s hsf
    apply hsf
    dsimp only [trace, honestLeafPairTrace]
    simp only [prefixSumMod, dite_pos s.isLt]
    exact zAdd_sub_cancel Q hQ (prefixSumMod Q hQ h s.val) (h s)
  have hStepOpen : ∀ (s : Fin L) (openedPair : Fin Q × Fin Q) (path : List (MerkleStep Digest)),
      pathDirections path = stepDirs s →
      verifyMerkleTD H openedPair path root →
      zSub Q hQ openedPair.2 openedPair.1 = h s ∨ ExplicitHashCollisionExtracted H := by
    intro s openedPair path hdirs hVer
    rcases merkle_opening_binding_or_collision H tree openedPair path hVer with hBind | hColl
    · rw [hdirs, hTreeCommits s] at hBind
      injection hBind with hEq
      subst hEq
      left
      dsimp only [honestLeafPairTrace]
      simp only [prefixSumMod, dite_pos s.isLt]
      exact zAdd_sub_cancel Q hQ (prefixSumMod Q hQ h s.val) (h s)
    · exact Or.inr hColl
  refine ⟨hNoBoundary, hNoCont, hNoStep, hStepOpen, ?_, ?_⟩
  · intro s hs pair_s pair_next path_s path_next hdirs_s hdirs_next hVer_s hVer_next
    rcases merkle_opening_binding_or_collision H tree pair_s path_s hVer_s with hBind_s | hColl
    · rcases merkle_opening_binding_or_collision H tree pair_next path_next hVer_next with hBind_next | hColl2
      · rw [hdirs_s, hTreeCommits ⟨s, Nat.lt_of_succ_lt hs⟩] at hBind_s
        rw [hdirs_next, hTreeCommits ⟨s + 1, hs⟩] at hBind_next
        injection hBind_s with hEq_s
        injection hBind_next with hEq_next
        subst hEq_s; subst hEq_next
        exact Or.inl rfl
      · exact Or.inr hColl2
    · exact Or.inr hColl
  · intro s openedPair path
    unfold adjudicateMerkleLeafStep
    by_cases hValid : pathDirections path = stepDirs s ∧ computeMerkleRootTD H openedPair path = root
    · rw [ite_pos hValid]
      rcases hStepOpen s openedPair path hValid.1
          (computeMerkleRootTD_imp_verify H openedPair path root hValid.2) with hSubEq | hColl
      · rw [ite_pos hSubEq]; exact Or.inl rfl
      · exact Or.inr hColl
    · rw [ite_neg hValid]; exact Or.inl rfl

/-! ## 4b. Non-Clairvoyant Merkle-Composed Bisection Court (audit `L8`)

In §3 the selectors `challengerSelectCoarseChunk` / `challengerSelectFineStep` are evaluated by
`adjudicateTwoRoundCoarseFine` against the whole honest step vector `h`, so the verdict reads the
ground truth. The court below does not. Its on-chain state is `(root, claim, lo, hi)` and it
judges only:
* Merkle openings against the worker's posted `root` at the public leaf address `posDirs k`;
* ONE execution of the public transition `step` at the final interval `hi = lo + 1`;
* the public endpoints `init` (index `0`) and `claim` (index `L`).
The challenger is an arbitrary function of the on-chain transcript and the opened value; the
honest one compares against its OWN re-execution `runSteps step init`. Its choice is a bare bit.

`bisect_court_false_claim_slashed_or_collision`: on a false terminal claim, every worker strategy
is slashed, or the public transcript contains two valid openings of one leaf address with
different values, from which `extractTranscriptCollision` computes an explicit `MerkleCollision`
(`x ≠ x'`, `H x = H x'`). `bisect_court_honest_worker_exonerated` is the converse for an honest
worker who commits to the true trace, against every challenger. -/

section BisectCourt

/-- Explicit collision witness for the domain-separated Merkle hash. -/
inductive MerkleCollision (Leaf Digest : Type) where
  | leaf (x y : Leaf)
  | node (a₁ b₁ a₂ b₂ : Digest)

/-- The witness really is a collision: distinct inputs, equal outputs. -/
def MerkleCollision.Valid {Leaf Digest : Type} (H : MerkleHash Leaf Digest) :
    MerkleCollision Leaf Digest → Prop
  | .leaf x y => x ≠ y ∧ H.hashLeaf x = H.hashLeaf y
  | .node a₁ b₁ a₂ b₂ => (a₁ ≠ a₂ ∨ b₁ ≠ b₂) ∧ H.hashNode a₁ b₁ = H.hashNode a₂ b₂

theorem MerkleCollision.Valid.hasHashCollision {Leaf Digest : Type} {H : MerkleHash Leaf Digest}
    {c : MerkleCollision Leaf Digest} (hc : c.Valid H) : HasHashCollision H := by
  cases c with
  | leaf x y => exact Or.inl ⟨x, y, hc.1, hc.2⟩
  | node a₁ b₁ a₂ b₂ => exact Or.inr (Or.inl ⟨a₁, b₁, a₂, b₂, hc.1, hc.2⟩)

/-- Computable extractor: walk two openings with equal directions top-down and return the first
    hash call whose inputs differ while its outputs agree. -/
def extractTwoOpeningCollision {Leaf Digest : Type} [DecidableEq Leaf] [DecidableEq Digest]
    (H : MerkleHash Leaf Digest) (v₁ v₂ : Leaf) :
    List (MerkleStep Digest) → List (MerkleStep Digest) → Option (MerkleCollision Leaf Digest)
  | [], [] => if v₁ = v₂ then none else some (.leaf v₁ v₂)
  | .fromLeft s₁ :: r₁, .fromLeft s₂ :: r₂ =>
      if computeMerkleRootTD H v₁ r₁ = computeMerkleRootTD H v₂ r₂ ∧ s₁ = s₂ then
        extractTwoOpeningCollision H v₁ v₂ r₁ r₂
      else
        some (.node (computeMerkleRootTD H v₁ r₁) s₁ (computeMerkleRootTD H v₂ r₂) s₂)
  | .fromRight s₁ :: r₁, .fromRight s₂ :: r₂ =>
      if s₁ = s₂ ∧ computeMerkleRootTD H v₁ r₁ = computeMerkleRootTD H v₂ r₂ then
        extractTwoOpeningCollision H v₁ v₂ r₁ r₂
      else
        some (.node s₁ (computeMerkleRootTD H v₁ r₁) s₂ (computeMerkleRootTD H v₂ r₂))
  | _, _ => none

/-- Two openings of distinct leaves at the same address against the same root always yield a
    valid collision from `extractTwoOpeningCollision`. -/
theorem extractTwoOpeningCollision_sound {Leaf Digest : Type} [DecidableEq Leaf] [DecidableEq Digest]
    (H : MerkleHash Leaf Digest) (v₁ v₂ : Leaf) (hne : v₁ ≠ v₂) :
    ∀ (p₁ p₂ : List (MerkleStep Digest)),
      pathDirections p₁ = pathDirections p₂ →
      computeMerkleRootTD H v₁ p₁ = computeMerkleRootTD H v₂ p₂ →
      ∃ c, extractTwoOpeningCollision H v₁ v₂ p₁ p₂ = some c ∧ c.Valid H
  | [], [], _, hRoot => by
      refine ⟨.leaf v₁ v₂, ?_, hne, hRoot⟩
      simp only [extractTwoOpeningCollision]
      rw [ite_neg hne]
  | [], s :: _, hDir, _ => by cases s <;> simp [pathDirections] at hDir
  | s :: _, [], hDir, _ => by cases s <;> simp [pathDirections] at hDir
  | .fromLeft s₁ :: r₁, .fromRight s₂ :: r₂, hDir, _ => by simp [pathDirections] at hDir
  | .fromRight s₁ :: r₁, .fromLeft s₂ :: r₂, hDir, _ => by simp [pathDirections] at hDir
  | .fromLeft s₁ :: r₁, .fromLeft s₂ :: r₂, hDir, hRoot => by
      have hDir' : pathDirections r₁ = pathDirections r₂ := by
        simp only [pathDirections, List.cons.injEq, true_and] at hDir; exact hDir
      simp only [computeMerkleRootTD] at hRoot
      by_cases hc : computeMerkleRootTD H v₁ r₁ = computeMerkleRootTD H v₂ r₂ ∧ s₁ = s₂
      · have ih := extractTwoOpeningCollision_sound H v₁ v₂ hne r₁ r₂ hDir' hc.1
        simp only [extractTwoOpeningCollision]
        rw [ite_pos hc]
        exact ih
      · refine ⟨.node (computeMerkleRootTD H v₁ r₁) s₁ (computeMerkleRootTD H v₂ r₂) s₂, ?_, ?_⟩
        · simp only [extractTwoOpeningCollision]
          rw [ite_neg hc]
        · show (_ ∨ _) ∧ _
          refine And.intro ?_ hRoot
          by_cases ha : computeMerkleRootTD H v₁ r₁ = computeMerkleRootTD H v₂ r₂
          · exact Or.inr (fun hb => hc ⟨ha, hb⟩)
          · exact Or.inl ha
  | .fromRight s₁ :: r₁, .fromRight s₂ :: r₂, hDir, hRoot => by
      have hDir' : pathDirections r₁ = pathDirections r₂ := by
        simp only [pathDirections, List.cons.injEq, true_and] at hDir; exact hDir
      simp only [computeMerkleRootTD] at hRoot
      by_cases hc : s₁ = s₂ ∧ computeMerkleRootTD H v₁ r₁ = computeMerkleRootTD H v₂ r₂
      · have ih := extractTwoOpeningCollision_sound H v₁ v₂ hne r₁ r₂ hDir' hc.2
        simp only [extractTwoOpeningCollision]
        rw [ite_pos hc]
        exact ih
      · refine ⟨.node s₁ (computeMerkleRootTD H v₁ r₁) s₂ (computeMerkleRootTD H v₂ r₂), ?_, ?_⟩
        · simp only [extractTwoOpeningCollision]
          rw [ite_neg hc]
        · show (_ ∨ _) ∧ _
          refine And.intro ?_ hRoot
          by_cases ha : s₁ = s₂
          · exact Or.inr (fun hb => hc ⟨ha, hb⟩)
          · exact Or.inl ha

variable {S Digest : Type} [DecidableEq S] [DecidableEq Digest]

/-- The public computation: `runSteps step init k` is the state after `k` steps. The honest
    challenger computes this itself; the court only ever evaluates `step` once. -/
def runSteps (step : S → S) (init : S) : Nat → S
  | 0 => init
  | k + 1 => step (runSteps step init k)

/-- One Merkle opening posted on-chain by the worker for leaf index `idx`. -/
structure CourtOpening (S Digest : Type) where
  idx : Nat
  val : S
  path : List (MerkleStep Digest)

/-- The court's (on-chain) check of an opening: the path is at the public address of `idx` and
    hashes up to the posted `root`. -/
def openingOk (H : MerkleHash S Digest) (root : Digest) (posDirs : Nat → List Bool)
    (o : CourtOpening S Digest) : Bool :=
  decide (pathDirections o.path = posDirs o.idx) && decide (computeMerkleRootTD H o.val o.path = root)

/-- An adaptive worker: answers a queried index given the whole on-chain transcript so far
    (`none` = misses the deadline). -/
abbrev BisectWorker (S Digest : Type) :=
  List (CourtOpening S Digest) → Nat → Option (S × List (MerkleStep Digest))

/-- An arbitrary challenger: `true` = "agree at the midpoint", the court moves `lo` up. -/
abbrev BisectChallenger (S Digest : Type) := List (CourtOpening S Digest) → Nat → S → Bool

/-- The honest challenger decides from its own local re-execution only. -/
def honestChallenger (step : S → S) (init : S) : BisectChallenger S Digest :=
  fun _ k v => decide (v = runSteps step init k)

/-- Query the worker at index `k`; the court accepts only a valid opening. -/
def courtQuery (H : MerkleHash S Digest) (root : Digest) (posDirs : Nat → List Bool)
    (W : BisectWorker S Digest) (tr : List (CourtOpening S Digest)) (k : Nat) :
    Option (CourtOpening S Digest) :=
  match W tr k with
  | none => none
  | some (v, p) => if openingOk H root posDirs ⟨k, v, p⟩ then some ⟨k, v, p⟩ else none

/-- Final one-step proof at `hi = lo + 1`: both endpoints are re-opened against `root`, the
    public endpoints are enforced, and `step` is executed once on the opened `lo` state. -/
def courtOneStep (H : MerkleHash S Digest) (root : Digest) (posDirs : Nat → List Bool)
    (step : S → S) (init claim : S) (L : Nat) (W : BisectWorker S Digest)
    (tr : List (CourtOpening S Digest)) (lo hi : Nat) :
    DisputeVerdict × List (CourtOpening S Digest) :=
  match courtQuery H root posDirs W tr lo with
  | none => (.slashWorker, tr)
  | some oLo =>
    match courtQuery H root posDirs W (tr ++ [oLo]) hi with
    | none => (.slashWorker, tr ++ [oLo])
    | some oHi =>
      if (lo ≠ 0 ∨ oLo.val = init) ∧ (hi ≠ L ∨ oHi.val = claim) ∧ step oLo.val = oHi.val then
        (.exonerateWorker, tr ++ [oLo] ++ [oHi])
      else
        (.slashWorker, tr ++ [oLo] ++ [oHi])

/-- Bisection on `[lo, hi]`; the court state is only `(lo, hi)` and the transcript. -/
def courtBisect (H : MerkleHash S Digest) (root : Digest) (posDirs : Nat → List Bool)
    (step : S → S) (init claim : S) (L : Nat) (W : BisectWorker S Digest)
    (C : BisectChallenger S Digest) (lo hi : Nat) (tr : List (CourtOpening S Digest)) :
    DisputeVerdict × List (CourtOpening S Digest) :=
  if _hgap : lo + 1 < hi then
    match courtQuery H root posDirs W tr ((lo + hi) / 2) with
    | none => (.slashWorker, tr)
    | some o =>
      if C tr ((lo + hi) / 2) o.val then
        courtBisect H root posDirs step init claim L W C ((lo + hi) / 2) hi (tr ++ [o])
      else
        courtBisect H root posDirs step init claim L W C lo ((lo + hi) / 2) (tr ++ [o])
  else
    courtOneStep H root posDirs step init claim L W tr lo hi
termination_by hi - lo
decreasing_by all_goals omega

/-- The whole dispute on a claimed `L`-step result. -/
def courtRun (H : MerkleHash S Digest) (root : Digest) (posDirs : Nat → List Bool)
    (step : S → S) (init claim : S) (L : Nat) (W : BisectWorker S Digest)
    (C : BisectChallenger S Digest) : DisputeVerdict × List (CourtOpening S Digest) :=
  courtBisect H root posDirs step init claim L W C 0 L []

/-- `firstSome f l`: the first `some` among `f a`, `a ∈ l`. -/
def firstSome {α β : Type} (f : α → Option β) : List α → Option β
  | [] => none
  | a :: as => match f a with
    | some b => some b
    | none => firstSome f as

theorem firstSome_some {α β : Type} (f : α → Option β) :
    ∀ (l : List α) (b : β), firstSome f l = some b → ∃ a, a ∈ l ∧ f a = some b
  | [], b, h => by simp [firstSome] at h
  | a :: as, b, h => by
    simp only [firstSome] at h
    split at h
    · next b' hfa => cases h; exact ⟨a, by simp, hfa⟩
    · rcases firstSome_some f as b h with ⟨a', ha', hfa'⟩
      exact ⟨a', List.mem_cons_of_mem _ ha', hfa'⟩

theorem firstSome_isSome {α β : Type} (f : α → Option β) :
    ∀ (l : List α) (a : α) (b : β), a ∈ l → f a = some b → ∃ b', firstSome f l = some b'
  | [], a, _, ha, _ => by cases ha
  | x :: xs, a, b, ha, hfa => by
    simp only [firstSome]
    split
    · next b' _ => exact ⟨b', rfl⟩
    · next hx =>
      cases ha with
      | head => rw [hfa] at hx; cases hx
      | tail _ ha' => exact firstSome_isSome f xs a b ha' hfa

/-- Pairwise collision candidate between two transcript openings. -/
def pairCollision (H : MerkleHash S Digest) (o o' : CourtOpening S Digest) :
    Option (MerkleCollision S Digest) :=
  if o.idx = o'.idx ∧ o.val ≠ o'.val then extractTwoOpeningCollision H o.val o'.val o.path o'.path
  else none

/-- **The collision extractor `B`**: reads only the public on-chain transcript. -/
def extractTranscriptCollision (H : MerkleHash S Digest) (tr : List (CourtOpening S Digest)) :
    Option (MerkleCollision S Digest) :=
  firstSome (fun o => firstSome (pairCollision H o) tr) tr

/-- Every transcript entry passed the court's opening check. -/
def TranscriptOk (H : MerkleHash S Digest) (root : Digest) (posDirs : Nat → List Bool)
    (tr : List (CourtOpening S Digest)) : Prop :=
  ∀ o, o ∈ tr → openingOk H root posDirs o = true

omit [DecidableEq S] in
theorem openingOk_spec {H : MerkleHash S Digest} {root : Digest} {posDirs : Nat → List Bool}
    {o : CourtOpening S Digest} (h : openingOk H root posDirs o = true) :
    pathDirections o.path = posDirs o.idx ∧ computeMerkleRootTD H o.val o.path = root := by
  simp only [openingOk, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h

/-- Any extracted witness is a real collision, provided the transcript passed the court. -/
theorem pairCollision_valid (H : MerkleHash S Digest) (root : Digest) (posDirs : Nat → List Bool)
    (o o' : CourtOpening S Digest) (ho : openingOk H root posDirs o = true)
    (ho' : openingOk H root posDirs o' = true) (c : MerkleCollision S Digest)
    (hc : pairCollision H o o' = some c) : c.Valid H := by
  unfold pairCollision at hc
  by_cases hcond : o.idx = o'.idx ∧ o.val ≠ o'.val
  · rw [ite_pos hcond] at hc
    have h1 := openingOk_spec ho
    have h2 := openingOk_spec ho'
    have hDir : pathDirections o.path = pathDirections o'.path := by
      rw [h1.1, h2.1, hcond.1]
    have hRoot : computeMerkleRootTD H o.val o.path = computeMerkleRootTD H o'.val o'.path := by
      rw [h1.2, h2.2]
    rcases extractTwoOpeningCollision_sound H o.val o'.val hcond.2 o.path o'.path hDir hRoot with
      ⟨c', hc', hv⟩
    rw [hc] at hc'
    cases hc'
    exact hv
  · rw [ite_neg hcond] at hc; cases hc

/-- Two valid transcript openings of one address with different values make the extractor
    succeed with a valid collision. -/
theorem extractTranscriptCollision_of_conflict (H : MerkleHash S Digest) (root : Digest)
    (posDirs : Nat → List Bool) (tr : List (CourtOpening S Digest))
    (hOk : TranscriptOk H root posDirs tr) (o₁ o₂ : CourtOpening S Digest)
    (h₁ : o₁ ∈ tr) (h₂ : o₂ ∈ tr) (hIdx : o₁.idx = o₂.idx) (hVal : o₁.val ≠ o₂.val) :
    ∃ c, extractTranscriptCollision H tr = some c ∧ c.Valid H := by
  have hcond : o₁.idx = o₂.idx ∧ o₁.val ≠ o₂.val := ⟨hIdx, hVal⟩
  have hp1 := openingOk_spec (hOk o₁ h₁)
  have hp2 := openingOk_spec (hOk o₂ h₂)
  have hDir : pathDirections o₁.path = pathDirections o₂.path := by rw [hp1.1, hp2.1, hIdx]
  have hRoot : computeMerkleRootTD H o₁.val o₁.path = computeMerkleRootTD H o₂.val o₂.path := by
    rw [hp1.2, hp2.2]
  rcases extractTwoOpeningCollision_sound H o₁.val o₂.val hVal o₁.path o₂.path hDir hRoot with
    ⟨c, hc, _⟩
  have hpair : pairCollision H o₁ o₂ = some c := by
    unfold pairCollision; rw [ite_pos hcond]; exact hc
  rcases firstSome_isSome (pairCollision H o₁) tr o₂ c h₂ hpair with ⟨c₁, hc₁⟩
  rcases firstSome_isSome (fun o => firstSome (pairCollision H o) tr) tr o₁ c₁ h₁ hc₁ with
    ⟨c₂, hc₂⟩
  refine ⟨c₂, hc₂, ?_⟩
  rcases firstSome_some _ tr c₂ hc₂ with ⟨o, ho, hinner⟩
  rcases firstSome_some _ tr c₂ hinner with ⟨o', ho', hpc⟩
  exact pairCollision_valid H root posDirs o o' (hOk o ho) (hOk o' ho') c₂ hpc

omit [DecidableEq S] in
theorem courtQuery_spec {H : MerkleHash S Digest} {root : Digest} {posDirs : Nat → List Bool}
    {W : BisectWorker S Digest} {tr : List (CourtOpening S Digest)} {k : Nat}
    {o : CourtOpening S Digest} (h : courtQuery H root posDirs W tr k = some o) :
    o.idx = k ∧ openingOk H root posDirs o = true := by
  unfold courtQuery at h
  split at h
  · cases h
  · next v p _ =>
    by_cases hok : openingOk H root posDirs ⟨k, v, p⟩ = true
    · rw [ite_pos hok] at h; cases h; exact ⟨rfl, hok⟩
    · rw [ite_neg hok] at h; cases h

omit [DecidableEq S] in
theorem TranscriptOk.append {H : MerkleHash S Digest} {root : Digest} {posDirs : Nat → List Bool}
    {tr : List (CourtOpening S Digest)} {o : CourtOpening S Digest}
    (h : TranscriptOk H root posDirs tr) (ho : openingOk H root posDirs o = true) :
    TranscriptOk H root posDirs (tr ++ [o]) := by
  intro x hx
  rcases List.mem_append.mp hx with hx | hx
  · exact h x hx
  · simp only [List.mem_singleton] at hx; subst hx; exact ho

/-- Bisection invariant against a false claim: `lo` carries an opening that agrees with the
    honest re-execution (or is the public `init`), `hi` one that disagrees (or is `claim`). -/
def CheaterInv (step : S → S) (init : S) (L : Nat) (lo hi : Nat)
    (tr : List (CourtOpening S Digest)) : Prop :=
  lo < hi ∧ hi ≤ L ∧
  (lo = 0 ∨ ∃ o, o ∈ tr ∧ o.idx = lo ∧ o.val = runSteps step init lo) ∧
  (hi = L ∨ ∃ o, o ∈ tr ∧ o.idx = hi ∧ o.val ≠ runSteps step init hi)

/-- The court's possible outcomes against a false claim: slash, or a collision in the
    public transcript. -/
def SlashedOrCollision (H : MerkleHash S Digest)
    (r : DisputeVerdict × List (CourtOpening S Digest)) : Prop :=
  r.1 = .slashWorker ∨ ∃ c, extractTranscriptCollision H r.2 = some c ∧ c.Valid H

theorem courtOneStep_cheater (H : MerkleHash S Digest) (root : Digest) (posDirs : Nat → List Bool)
    (step : S → S) (init claim : S) (L : Nat) (hClaim : claim ≠ runSteps step init L)
    (W : BisectWorker S Digest) (lo hi : Nat) (tr : List (CourtOpening S Digest))
    (hOk : TranscriptOk H root posDirs tr) (hInv : CheaterInv step init L lo hi tr)
    (hgap : ¬ lo + 1 < hi) :
    SlashedOrCollision H (courtOneStep H root posDirs step init claim L W tr lo hi) := by
  rcases hInv with ⟨hlt, _, hLo, hHi⟩
  have hhi : hi = lo + 1 := by omega
  unfold courtOneStep
  split
  · exact Or.inl rfl
  · next oLo hqLo =>
    have ⟨hLoIdx, hLoOk⟩ := courtQuery_spec hqLo
    have hOk1 := hOk.append hLoOk
    split
    · exact Or.inl rfl
    · next oHi hqHi =>
      have ⟨hHiIdx, hHiOk⟩ := courtQuery_spec hqHi
      have hOk2 := hOk1.append hHiOk
      have hmem := fun (o : CourtOpening S Digest) (ho : o ∈ tr) =>
        List.mem_append_left [oHi] (List.mem_append_left [oLo] ho)
      have hLoMem : oLo ∈ tr ++ [oLo] ++ [oHi] :=
        List.mem_append_left [oHi] (List.mem_append_right tr (by simp))
      have hHiMem : oHi ∈ tr ++ [oLo] ++ [oHi] := List.mem_append_right _ (by simp)
      by_cases hcheck : (lo ≠ 0 ∨ oLo.val = init) ∧ (hi ≠ L ∨ oHi.val = claim) ∧ step oLo.val = oHi.val
      · rw [ite_pos hcheck]
        right
        -- Either the reopened `lo` value is the honest state, or it conflicts with an earlier opening.
        by_cases hLoTrue : oLo.val = runSteps step init lo
        · by_cases hHiTrue : oHi.val = runSteps step init hi
          · -- one honest step from the true `lo` state lands on the true `hi` state:
            -- impossible at `hi = L` (false claim), conflicting with the earlier opening otherwise
            rcases hHi with hHiL | ⟨o, ho, hoIdx, hoVal⟩
            · rcases hcheck.2.1 with hne | hEq
              · exact absurd hHiL hne
              · exact (hClaim (by rw [← hEq, hHiTrue, hHiL])).elim
            · exact extractTranscriptCollision_of_conflict H root posDirs _ hOk2 o oHi (hmem o ho) hHiMem
                (by rw [hoIdx, hHiIdx]) (by rw [hHiTrue]; exact hoVal)
          · exfalso
            apply hHiTrue
            rw [← hcheck.2.2, hLoTrue, hhi]
            rfl
        · rcases hLo with hLo0 | ⟨o, ho, hoIdx, hoVal⟩
          · rcases hcheck.1 with hne | hEq
            · exact absurd hLo0 hne
            · exfalso; apply hLoTrue; rw [hEq, hLo0]; rfl
          · exact extractTranscriptCollision_of_conflict H root posDirs _ hOk2 o oLo (hmem o ho) hLoMem
              (by rw [hoIdx, hLoIdx]) (by rw [hoVal]; exact fun h => hLoTrue h.symm)
      · rw [ite_neg hcheck]; exact Or.inl rfl

theorem courtBisect_cheater (H : MerkleHash S Digest) (root : Digest) (posDirs : Nat → List Bool)
    (step : S → S) (init claim : S) (L : Nat) (hClaim : claim ≠ runSteps step init L)
    (W : BisectWorker S Digest) (lo hi : Nat) (tr : List (CourtOpening S Digest))
    (hOk : TranscriptOk H root posDirs tr) (hInv : CheaterInv step init L lo hi tr) :
    SlashedOrCollision H
      (courtBisect H root posDirs step init claim L W (honestChallenger step init) lo hi tr) := by
  unfold courtBisect
  by_cases hgap : lo + 1 < hi
  · rw [dite_pos hgap]
    split
    · exact Or.inl rfl
    · next o hq =>
      have ⟨hIdx, hoOk⟩ := courtQuery_spec hq
      have hOk' := hOk.append hoOk
      have hoMem : o ∈ tr ++ [o] := List.mem_append_right tr (by simp)
      have hlift := fun (x : CourtOpening S Digest) (hx : x ∈ tr) => List.mem_append_left [o] hx
      rcases hInv with ⟨hlt, hle, hLo, hHi⟩
      by_cases hc : honestChallenger (Digest := Digest) step init tr ((lo + hi) / 2) o.val = true
      · rw [ite_pos hc]
        have hAgree : o.val = runSteps step init ((lo + hi) / 2) := by
          simpa [honestChallenger] using hc
        apply courtBisect_cheater H root posDirs step init claim L hClaim W
        · exact hOk'
        · refine ⟨by omega, hle, Or.inr ⟨o, hoMem, hIdx, hAgree⟩, ?_⟩
          rcases hHi with h | ⟨x, hx, hxi, hxv⟩
          · exact Or.inl h
          · exact Or.inr ⟨x, hlift x hx, hxi, hxv⟩
      · rw [ite_neg hc]
        have hDis : o.val ≠ runSteps step init ((lo + hi) / 2) := by
          intro h; apply hc; simp [honestChallenger, h]
        apply courtBisect_cheater H root posDirs step init claim L hClaim W
        · exact hOk'
        · refine ⟨by omega, by omega, ?_, Or.inr ⟨o, hoMem, hIdx, hDis⟩⟩
          rcases hLo with h | ⟨x, hx, hxi, hxv⟩
          · exact Or.inl h
          · exact Or.inr ⟨x, hlift x hx, hxi, hxv⟩
  · rw [dite_neg hgap]
    exact courtOneStep_cheater H root posDirs step init claim L hClaim W lo hi tr hOk hInv hgap
termination_by hi - lo
decreasing_by all_goals omega

/-- **Closes `L8` (`bisect_court_false_claim_slashed_or_collision`).** For a false terminal claim
    `claim ≠ runSteps step init L` (`L ≥ 1`), any Merkle hash `H`, any posted root, any leaf
    address map and EVERY adaptive worker strategy `W`, the non-clairvoyant court run with the
    honest re-executing challenger either slashes the worker, or the reduction
    `extractTranscriptCollision H` applied to the public on-chain transcript alone outputs an
    explicit Merkle collision (`x ≠ x'` with equal hash). -/
theorem bisect_court_false_claim_slashed_or_collision
    (H : MerkleHash S Digest) (root : Digest) (posDirs : Nat → List Bool)
    (step : S → S) (init claim : S) (L : Nat) (hL : 0 < L)
    (hClaim : claim ≠ runSteps step init L) (W : BisectWorker S Digest) :
    let r := courtRun H root posDirs step init claim L W (honestChallenger step init)
    r.1 = .slashWorker ∨ ∃ c, extractTranscriptCollision H r.2 = some c ∧ c.Valid H :=
  courtBisect_cheater H root posDirs step init claim L hClaim W 0 L []
    (fun _ h => by cases h) ⟨hL, Nat.le_refl L, Or.inl rfl, Or.inl rfl⟩

/-- Honest opening of a committed tree at address `ds`. -/
def treeOpen (H : MerkleHash S Digest) :
    MerkleTree S → List Bool → Option (S × List (MerkleStep Digest))
  | .leaf v, [] => some (v, [])
  | .node l r, false :: ds =>
      match treeOpen H l ds with
      | some (v, p) => some (v, .fromLeft (treeRoot H r) :: p)
      | none => none
  | .node l r, true :: ds =>
      match treeOpen H r ds with
      | some (v, p) => some (v, .fromRight (treeRoot H l) :: p)
      | none => none
  | _, _ => none

omit [DecidableEq S] [DecidableEq Digest] in
theorem treeOpen_spec (H : MerkleHash S Digest) :
    ∀ (t : MerkleTree S) (ds : List Bool) (v : S), treeLookup t ds = some v →
      ∃ p, treeOpen H t ds = some (v, p) ∧ pathDirections p = ds ∧
        computeMerkleRootTD H v p = treeRoot H t
  | .leaf w, [], v, h => by
      simp only [treeLookup, Option.some.injEq] at h; subst h
      exact ⟨[], rfl, rfl, rfl⟩
  | .leaf _, _ :: _, _, h => by simp [treeLookup] at h
  | .node _ _, [], _, h => by simp [treeLookup] at h
  | .node l r, false :: ds, v, h => by
      simp only [treeLookup] at h
      rcases treeOpen_spec H l ds v h with ⟨p, hp, hd, hr⟩
      refine ⟨.fromLeft (treeRoot H r) :: p, ?_, ?_, ?_⟩
      · simp only [treeOpen, hp]
      · simp only [pathDirections, hd]
      · simp only [computeMerkleRootTD, hr, treeRoot]
  | .node l r, true :: ds, v, h => by
      simp only [treeLookup] at h
      rcases treeOpen_spec H r ds v h with ⟨p, hp, hd, hr⟩
      refine ⟨.fromRight (treeRoot H l) :: p, ?_, ?_, ?_⟩
      · simp only [treeOpen, hp]
      · simp only [pathDirections, hd]
      · simp only [computeMerkleRootTD, hr, treeRoot]

/-- The honest worker answers every query from its committed tree. -/
def honestBisectWorker (H : MerkleHash S Digest) (tree : MerkleTree S) (posDirs : Nat → List Bool) :
    BisectWorker S Digest :=
  fun _ k => treeOpen H tree (posDirs k)

omit [DecidableEq S] in
theorem honest_courtQuery (H : MerkleHash S Digest) (tree : MerkleTree S) (posDirs : Nat → List Bool)
    (step : S → S) (init : S) (L : Nat)
    (hCommit : ∀ k, k ≤ L → treeLookup tree (posDirs k) = some (runSteps step init k))
    (tr : List (CourtOpening S Digest)) (k : Nat) (hk : k ≤ L) :
    ∃ o, courtQuery H (treeRoot H tree) posDirs (honestBisectWorker H tree posDirs) tr k = some o ∧
      o.val = runSteps step init k := by
  rcases treeOpen_spec H tree (posDirs k) _ (hCommit k hk) with ⟨p, hp, hd, hr⟩
  have hok : openingOk H (treeRoot H tree) posDirs ⟨k, runSteps step init k, p⟩ = true := by
    simp only [openingOk, Bool.and_eq_true, decide_eq_true_eq]; exact ⟨hd, hr⟩
  refine ⟨⟨k, runSteps step init k, p⟩, ?_, rfl⟩
  unfold courtQuery
  simp only [honestBisectWorker, hp]
  rw [ite_pos hok]

theorem honest_courtBisect (H : MerkleHash S Digest) (tree : MerkleTree S) (posDirs : Nat → List Bool)
    (step : S → S) (init : S) (L : Nat)
    (hCommit : ∀ k, k ≤ L → treeLookup tree (posDirs k) = some (runSteps step init k))
    (C : BisectChallenger S Digest) (lo hi : Nat) (tr : List (CourtOpening S Digest))
    (hlt : lo < hi) (hle : hi ≤ L) :
    (courtBisect H (treeRoot H tree) posDirs step init (runSteps step init L) L
      (honestBisectWorker H tree posDirs) C lo hi tr).1 = .exonerateWorker := by
  unfold courtBisect
  by_cases hgap : lo + 1 < hi
  · rw [dite_pos hgap]
    rcases honest_courtQuery H tree posDirs step init L hCommit tr ((lo + hi) / 2) (by omega) with
      ⟨o, hq, _⟩
    simp only [hq]
    split
    · exact honest_courtBisect H tree posDirs step init L hCommit C _ hi _ (by omega) hle
    · exact honest_courtBisect H tree posDirs step init L hCommit C lo _ _ (by omega) (by omega)
  · rw [dite_neg hgap]
    have hhi : hi = lo + 1 := by omega
    unfold courtOneStep
    rcases honest_courtQuery H tree posDirs step init L hCommit tr lo (by omega) with ⟨oLo, hqLo, hvLo⟩
    rcases honest_courtQuery H tree posDirs step init L hCommit (tr ++ [oLo]) hi hle with
      ⟨oHi, hqHi, hvHi⟩
    simp only [hqLo, hqHi]
    have hcheck : (lo ≠ 0 ∨ oLo.val = init) ∧ (hi ≠ L ∨ oHi.val = runSteps step init L) ∧
        step oLo.val = oHi.val := by
      refine ⟨?_, ?_, ?_⟩
      · by_cases h0 : lo = 0
        · exact Or.inr (by rw [hvLo, h0]; rfl)
        · exact Or.inl h0
      · by_cases hL : hi = L
        · exact Or.inr (by rw [hvHi, hL])
        · exact Or.inl hL
      · rw [hvLo, hvHi, hhi]; rfl
    rw [ite_pos hcheck]
termination_by hi - lo
decreasing_by all_goals omega

/-- **Honest-worker framing immunity of the non-clairvoyant court
    (`bisect_court_honest_worker_exonerated`).** A worker whose tree commits the true trace at
    every address `posDirs k`, `k ≤ L`, and who claims the true result, is exonerated against
    EVERY (possibly malicious) challenger. -/
theorem bisect_court_honest_worker_exonerated
    (H : MerkleHash S Digest) (tree : MerkleTree S) (posDirs : Nat → List Bool)
    (step : S → S) (init : S) (L : Nat) (hL : 0 < L)
    (hCommit : ∀ k, k ≤ L → treeLookup tree (posDirs k) = some (runSteps step init k))
    (C : BisectChallenger S Digest) :
    (courtRun H (treeRoot H tree) posDirs step init (runSteps step init L) L
      (honestBisectWorker H tree posDirs) C).1 = .exonerateWorker :=
  honest_courtBisect H tree posDirs step init L hCommit C 0 L [] hL (Nat.le_refl L)

/-- With an injective hash (e.g. the free "hash" `Digest = MerkleTree S`), collisions cannot
    exist, so every cheater is slashed: the collision disjunct is the only escape. -/
theorem bisect_court_false_claim_slashed_of_injective
    (H : MerkleHash S Digest)
    (hLeafInj : ∀ x y, H.hashLeaf x = H.hashLeaf y → x = y)
    (hNodeInj : ∀ a b a' b', H.hashNode a b = H.hashNode a' b' → a = a' ∧ b = b')
    (root : Digest) (posDirs : Nat → List Bool) (step : S → S) (init claim : S) (L : Nat)
    (hL : 0 < L) (hClaim : claim ≠ runSteps step init L) (W : BisectWorker S Digest) :
    (courtRun H root posDirs step init claim L W (honestChallenger step init)).1 = .slashWorker := by
  rcases bisect_court_false_claim_slashed_or_collision H root posDirs step init claim L hL hClaim W
    with h | ⟨c, _, hv⟩
  · exact h
  · exfalso
    cases c with
    | leaf x y => exact hv.1 (hLeafInj x y hv.2)
    | node a b a' b' =>
      have := hNodeInj a b a' b' hv.2
      rcases hv.1 with h | h
      · exact h this.1
      · exact h this.2

end BisectCourt

/-! ## 5. Negative Floor 5 & Positive Theorem 4c: Channel PDA Escape vs Bond-Direct Unbond Safety -/

/-- Ephemeral payment-channel PDA state in legacy channel-routed settlement. -/
structure ChannelPdaState where
  channelStake : Nat
  deriving DecidableEq, Repr

/-- Legacy channel-routed slash: requires `Channel` PDA to still exist on-chain (`some ch`). -/
def slashViaChannel (channelOpt : Option ChannelPdaState) (workerBond slashAmt : Nat) :
    Option Nat × Nat :=
  match channelOpt with
  | none => (none, workerBond)
  | some _ =>
      let slashed := if workerBond ≤ slashAmt then workerBond else slashAmt
      (some slashed, workerBond - slashed)

/-- Bond-direct slash (`Dispute58`): routes directly to `WorkerBond[worker_pubkey]` with zero
    dependency on whether any ephemeral `Channel` PDA has been closed/reclaimed! -/
def slashBondDirect (_channelOpt : Option ChannelPdaState) (workerBond slashAmt : Nat) :
    Nat × Nat :=
  let slashed := if workerBond ≤ slashAmt then workerBond else slashAmt
  (slashed, workerBond - slashed)

/-- Worker unbond withdrawal check (`clock_slot ≥ unbond_ready_slot ∧ active_disputes == 0`). -/
def canWithdrawUnbond (unbond_ready_slot clock_slot : Nat) : Bool :=
  decide (unbond_ready_slot ≤ clock_slot)

/-- Dynamic unbond horizon update upon receipt issuance / dispute open. -/
def extendUnbondReady (unbond_ready_slot anchor_slot unbond_slots : Nat) : Nat :=
  Nat.max unbond_ready_slot (anchor_slot + unbond_slots)

/-- On-chain dispute-open lock extension (`dreggference-program`: `withdraw_locked_until_slot`). -/
def lockOnDisputeOpen (withdraw_locked_until open_slot court_window safety : Nat) : Nat :=
  Nat.max withdraw_locked_until (open_slot + court_window + safety)

/-- **Negative Floor 5a (`channel_pda_deletion_slash_escape`):**
    If slashing routes through an ephemeral `Channel` PDA that can be closed/reclaimed once its
    payment balance settles (`channelOpt = none`), a corrupt worker escapes with `100%` of its
    `workerBond > 0` (`slashViaChannel none workerBond slashAmt = (none, workerBond)`)! -/
theorem channel_pda_deletion_slash_escape
    (workerBond slashAmt : Nat) (hBondPos : 0 < workerBond) :
    slashViaChannel none workerBond slashAmt = (none, workerBond) ∧
    0 < (slashViaChannel none workerBond slashAmt).2 := by
  exact ⟨rfl, hBondPos⟩

/-- **Negative Floor 5b (`unbond_eq_open_races_court`):**
    If `unbond_slots ≤ open_window` and the multi-transaction dispute court takes `court_window ≥ 1`
    slots, there exists a valid timely dispute `(open_slot, clock_at_verdict)` where
    `unbond_ready_slot < clock_at_verdict` and `canWithdrawUnbond unbond_ready_slot clock_at_verdict = true`! -/
theorem unbond_eq_open_races_court
    (issued_slot unbond_slots open_window court_window : Nat)
    (hUnbondShort : unbond_slots ≤ open_window)
    (hCourtPos : 1 ≤ court_window) :
    let unbond_ready_slot := issued_slot + unbond_slots
    ∃ (open_slot clock_at_verdict : Nat),
      issued_slot ≤ open_slot ∧
      open_slot ≤ issued_slot + open_window ∧
      clock_at_verdict = open_slot + court_window ∧
      unbond_ready_slot < clock_at_verdict ∧
      canWithdrawUnbond unbond_ready_slot clock_at_verdict = true := by
  intro unbond_ready_slot
  refine ⟨issued_slot + open_window, issued_slot + open_window + court_window, ?_, ?_, rfl, ?_, ?_⟩
  · omega
  · omega
  · dsimp [unbond_ready_slot]; omega
  · unfold canWithdrawUnbond
    rw [decide_eq_true_eq]
    dsimp [unbond_ready_slot]
    omega

/-- **Positive Theorem 4c (`bond_direct_unbond_extension_prevents_escape`):**
    When `unbond_slots ≥ open_window + court_window + safety` (`1 ≤ safety`), both:
    - receipt-horizon `ready' = max(unbond_ready_slot, issued_slot + unbond_slots)`, AND
    - dispute-open lock `locked' = max(unbond_ready_slot, open_slot + court_window + safety)`
    guarantee `clock_at_verdict < ready'` and `clock_at_verdict < locked'` across **every** timely
    dispute (`open_slot ≤ issued_slot + open_window`, `clock_at_verdict ≤ open_slot + court_window`),
    blocking `canWithdrawUnbond` at every `t ≤ clock_at_verdict` and slashing `WorkerBond` directly
    even when `channelOpt = none`! -/
theorem bond_direct_unbond_extension_prevents_escape
    (unbond_ready_slot issued_slot unbond_slots open_window court_window safety : Nat)
    (open_slot clock_at_verdict : Nat)
    (channelOpt : Option ChannelPdaState)
    (workerBond slashAmt : Nat)
    (hParam : open_window + court_window + safety ≤ unbond_slots)
    (hSafety : 1 ≤ safety)
    (hTimelyOpen : open_slot ≤ issued_slot + open_window)
    (hTimelyVerdict : clock_at_verdict ≤ open_slot + court_window)
    (hBondPos : 0 < workerBond)
    (hSlashPos : 0 < slashAmt) :
    let ready' := extendUnbondReady unbond_ready_slot issued_slot unbond_slots
    let locked' := lockOnDisputeOpen unbond_ready_slot open_slot court_window safety
    clock_at_verdict < ready' ∧
    clock_at_verdict < locked' ∧
    clock_at_verdict + safety ≤ ready' ∧
    (∀ t : Nat, t ≤ clock_at_verdict → canWithdrawUnbond ready' t = false ∧ canWithdrawUnbond locked' t = false) ∧
    0 < (slashBondDirect channelOpt workerBond slashAmt).1 := by
  intro ready' locked'
  have hge_ready : issued_slot + unbond_slots ≤ ready' :=
    Nat.le_max_right unbond_ready_slot (issued_slot + unbond_slots)
  have hge_lock : open_slot + court_window + safety ≤ locked' :=
    Nat.le_max_right unbond_ready_slot (open_slot + court_window + safety)
  refine ⟨by omega, by omega, by omega, ?_, ?_⟩
  · intro t ht
    unfold canWithdrawUnbond
    exact ⟨decide_eq_false (by omega), decide_eq_false (by omega)⟩
  · unfold slashBondDirect
    dsimp only
    split <;> omega

/-! ## 6. `Ed448` `DRGSLSH1` Equivocation & Computational-Fault Soundness vs Single-Sig Self-Slashing Floor -/

/-- Canonical `FraudKind` discriminant (`1..=7`) matching `identity/crates/dregg-id/src/slash.rs`. -/
inductive FraudKind where
  | offCodewordShare     -- 1
  | equivocation         -- 2
  | forgedKingRoot       -- 3
  | falseAccusation      -- 4
  | corruptDropletStrip  -- 5
  | corruptStreamColumn  -- 6
  | corruptQuorumShard   -- 7
  deriving DecidableEq, Repr

def FraudKind.toU8 : FraudKind → UInt8
  | .offCodewordShare    => 1
  | .equivocation        => 2
  | .forgedKingRoot      => 3
  | .falseAccusation     => 4
  | .corruptDropletStrip => 5
  | .corruptStreamColumn => 6
  | .corruptQuorumShard  => 7

def FraudKind.fromU8 : UInt8 → Option FraudKind
  | 1 => some .offCodewordShare
  | 2 => some .equivocation
  | 3 => some .forgedKingRoot
  | 4 => some .falseAccusation
  | 5 => some .corruptDropletStrip
  | 6 => some .corruptStreamColumn
  | 7 => some .corruptQuorumShard
  | _ => none

theorem fraudKind_roundtrip (k : FraudKind) : FraudKind.fromU8 k.toU8 = some k := by
  cases k <;> rfl

/-- Canonical `FraudStatement::WIRE_LEN = 121` and RFC 8032 `Ed448` `(57 B, 114 B)` wire constants. -/
def fraudStatementWireLen : Nat := 8 + 1 + 8 + 32 + 8 + 32 + 32
def ed448PubKeyBytes : Nat := 57
def ed448SigBytes : Nat := 114

theorem ed448_slash_wire_constants :
    fraudStatementWireLen = 121 ∧ ed448PubKeyBytes = 57 ∧ ed448SigBytes = 114 := by
  decide

/-- Unique protocol commitment slot `(kind, epoch, session_id, round_or_step, accused_operator)`
    matching `slash.rs::check_equivocation_pair` and `ed448_slash.rs::equivocation_fraud_digest`. -/
structure FraudSlot (OpId Digest : Type) where
  kind : FraudKind
  epoch : UInt64
  sessionId : Digest
  roundOrStep : UInt64
  accusedOperator : OpId
  deriving DecidableEq, Repr

/-- Canonical `121 B` `DRGSLSH1` statement signed by operators on every protocol round/reply. -/
structure FraudStatement (OpId Digest : Type) where
  slot : FraudSlot OpId Digest
  payloadDigest : Digest
  deriving DecidableEq, Repr

/-- Abstract RFC 8032 strict `Ed448` context-bound (`"DRGSLSH1"`) signature interface. -/
structure Ed448SigScheme (PrivKey PubKey Msg Sig : Type) where
  pubOf : PrivKey → PubKey
  sign : PrivKey → Msg → Sig
  verify : PubKey → Msg → Sig → Bool
  sign_correct : ∀ (sk : PrivKey) (m : Msg), verify (pubOf sk) m (sign sk m) = true

/-- Structural equivocation check (`slash.rs::check_equivocation_pair`):
    identical `(kind, epoch, session_id, round_or_step, accused_operator)` slot, distinct `payload_digest`. -/
def checkEquivocationPair {OpId Digest : Type} [DecidableEq OpId] [DecidableEq Digest]
    (stmtA stmtB : FraudStatement OpId Digest) : Bool :=
  decide (stmtA.slot = stmtB.slot ∧ stmtA.payloadDigest ≠ stmtB.payloadDigest)

/-- **Buggy / Naive Single-Signature Slasher (`naiveSingleSigSlasher`):**
    Accepts a lone accused-signed `FraudStatement` (`kind ≠ .equivocation`) once `OperatorId::derive`
    and `Ed448` verification pass — **without** checking any payload fault predicate on `payloadDigest`! -/
def naiveSingleSigSlasher {PrivKey PubKey OpId Digest PqRoot Sig : Type}
    [DecidableEq OpId]
    (M : Ed448SigScheme PrivKey PubKey (FraudStatement OpId Digest) Sig)
    (deriveOpId : PubKey → PqRoot → OpId)
    (pk : PubKey) (pqRoot : PqRoot)
    (stmt : FraudStatement OpId Digest) (sig : Sig) : Bool :=
  decide (deriveOpId pk pqRoot = stmt.slot.accusedOperator ∧ stmt.slot.kind ≠ .equivocation) &&
  M.verify pk stmt sig

/-- **Negative Floor 6 (`single_sig_fraud_statement_slashes_honest_floor`):**
    Because honest enclave shards, droplet workers, and `StreamReinsPIRe` nodes sign a canonical
    `FraudStatement` (`kind ∈ {.corruptQuorumShard, .corruptDropletStrip, .corruptStreamColumn, ...}`)
    on **every routine round commitment**, an on-chain slasher that accepts a lone signed
    `FraudStatement` without verifying a payload fault predicate allows **any** observer to take an
    honest operator's routine signed reply `(stmt, M.sign sk stmt)` and **slash the honest operator
    100% of the time**! -/
theorem single_sig_fraud_statement_slashes_honest_floor
    {PrivKey PubKey OpId Digest PqRoot Sig : Type} [DecidableEq OpId]
    (M : Ed448SigScheme PrivKey PubKey (FraudStatement OpId Digest) Sig)
    (deriveOpId : PubKey → PqRoot → OpId)
    (sk : PrivKey) (pqRoot : PqRoot)
    (honestStmt : FraudStatement OpId Digest)
    (hId : deriveOpId (M.pubOf sk) pqRoot = honestStmt.slot.accusedOperator)
    (hRoutineKind : honestStmt.slot.kind ≠ .equivocation) :
    let honestSig := M.sign sk honestStmt
    naiveSingleSigSlasher M deriveOpId (M.pubOf sk) pqRoot honestStmt honestSig = true := by
  intro honestSig
  unfold naiveSingleSigSlasher
  rw [Bool.and_eq_true]
  exact ⟨decide_eq_true ⟨hId, hRoutineKind⟩, M.sign_correct sk honestStmt⟩

/-- Shipped two-purpose `Ed448` on-chain fraud submission (`ed448_slash.rs` `purpose::COMPUTATIONAL_FAULT = 2`
    and `purpose::EQUIVOCATION = 3`). -/
inductive Ed448SlashSubmission (OpId Digest Sig Witness : Type) where
  | equivocation
      (stmtA : FraudStatement OpId Digest) (sigA : Sig)
      (stmtB : FraudStatement OpId Digest) (sigB : Sig)
  | computationalFault
      (stmt : FraudStatement OpId Digest) (sig : Sig)
      (witness : Witness)

/-- Shipped grief-repellent `Ed448` on-chain slasher:
    - `.equivocation`: verifies `OperatorId` binding, `checkEquivocationPair stmtA stmtB`, and **both**
      strict `Ed448` signatures `sigA`, `sigB`.
    - `.computationalFault`: verifies `OperatorId` binding, strict `Ed448` signature `sig`, **and**
      the self-verifying mathematical fault predicate `verifyFaultWitness stmt.slot.kind stmt.payloadDigest witness`! -/
def ed448OnChainSlasher {PrivKey PubKey OpId Digest PqRoot Sig Witness : Type}
    [DecidableEq OpId] [DecidableEq Digest]
    (M : Ed448SigScheme PrivKey PubKey (FraudStatement OpId Digest) Sig)
    (deriveOpId : PubKey → PqRoot → OpId)
    (verifyFaultWitness : FraudKind → Digest → Witness → Bool)
    (pk : PubKey) (pqRoot : PqRoot) :
    Ed448SlashSubmission OpId Digest Sig Witness → Bool
  | .equivocation stmtA sigA stmtB sigB =>
      decide (deriveOpId pk pqRoot = stmtA.slot.accusedOperator) &&
      checkEquivocationPair stmtA stmtB &&
      M.verify pk stmtA sigA &&
      M.verify pk stmtB sigB
  | .computationalFault stmt sig witness =>
      decide (deriveOpId pk pqRoot = stmt.slot.accusedOperator) &&
      M.verify pk stmt sig &&
      verifyFaultWitness stmt.slot.kind stmt.payloadDigest witness

/-- **Positive Theorem 4d (`equivocation_or_fault_witness_never_slashes_honest`):**
    Models `dregg-id/src/slash.rs` + `dreggference-wire/src/ed448_slash.rs`:
    1. **Unconditional Honest Non-Slashing (`ed448OnChainSlasher = false`):**
       Assuming `Ed448` EUF-CMA unforgeability for `pk` (`M.verify pk s sig = true → honestSigned s`),
       deterministic slot signing (`honestSigned s₁ → honestSigned s₂ → s₁.slot = s₂.slot → s₁.payloadDigest = s₂.payloadDigest`),
       and fault-witness soundness on honest commitments (`honestSigned s → verifyFaultWitness s.slot.kind s.payloadDigest w = false`),
       **no** submission `sub` (neither equivocation nor computational fault) ever slashes `pk`!
    2. **Finite-Digest Collision-Extracting Non-Framing (`Digest = Digest32`, zero injectivity assumed!):**
       Even when `payloadDigest = hashPayload p` over a finite digest type, if every `honestSigned s`
       hashes a valid payload (`IsValidPayload s.slot.kind p`) and every accepted `witness` extracts
       `badPayload w` with `hashPayload (badPayload w) = s.payloadDigest ∧ ¬ IsValidPayload s.slot.kind (badPayload w)`,
       then `ed448OnChainSlasher ... sub = true` constructively implies an explicit hash collision
       `∃ p₁ p₂ : Payload, p₁ ≠ p₂ ∧ hashPayload p₁ = hashPayload p₂`!
    3. **Positive Equivocation & Fault Completeness:**
       Any operator signing two distinct digests in the same slot (`stmtA.slot = stmtB.slot`,
       `stmtA.payloadDigest ≠ stmtB.payloadDigest`) IS deterministically slashed! -/
theorem equivocation_or_fault_witness_never_slashes_honest
    {PrivKey PubKey OpId Digest PqRoot Sig Witness Payload : Type}
    [DecidableEq OpId] [DecidableEq Digest]
    (M : Ed448SigScheme PrivKey PubKey (FraudStatement OpId Digest) Sig)
    (deriveOpId : PubKey → PqRoot → OpId)
    (verifyFaultWitness : FraudKind → Digest → Witness → Bool)
    (pk : PubKey) (pqRoot : PqRoot)
    (honestSigned : FraudStatement OpId Digest → Prop)
    (hUnforgeable : ∀ s sig, M.verify pk s sig = true → honestSigned s)
    (hDetSlot : ∀ s₁ s₂, honestSigned s₁ → honestSigned s₂ → s₁.slot = s₂.slot → s₁.payloadDigest = s₂.payloadDigest)
    (hashPayload : Payload → Digest)
    (IsValidPayload : FraudKind → Payload → Prop)
    (badPayload : Witness → Payload)
    (skEqv : PrivKey) (stmtEqvA stmtEqvB : FraudStatement OpId Digest)
    (hEqvId : deriveOpId (M.pubOf skEqv) pqRoot = stmtEqvA.slot.accusedOperator)
    (hEqvSlot : stmtEqvA.slot = stmtEqvB.slot)
    (hEqvDiff : stmtEqvA.payloadDigest ≠ stmtEqvB.payloadDigest) :
    ((∀ s w, honestSigned s → verifyFaultWitness s.slot.kind s.payloadDigest w = false) →
      ∀ sub : Ed448SlashSubmission OpId Digest Sig Witness,
        ed448OnChainSlasher M deriveOpId verifyFaultWitness pk pqRoot sub = false) ∧
    ((∀ s, honestSigned s → ∃ p : Payload, s.payloadDigest = hashPayload p ∧ IsValidPayload s.slot.kind p) →
     (∀ k d w, verifyFaultWitness k d w = true →
        hashPayload (badPayload w) = d ∧ ¬ IsValidPayload k (badPayload w)) →
      ∀ sub : Ed448SlashSubmission OpId Digest Sig Witness,
        ed448OnChainSlasher M deriveOpId verifyFaultWitness pk pqRoot sub = false ∨
        (∃ p₁ p₂ : Payload, p₁ ≠ p₂ ∧ hashPayload p₁ = hashPayload p₂)) ∧
    ed448OnChainSlasher M deriveOpId verifyFaultWitness (M.pubOf skEqv) pqRoot
      (.equivocation stmtEqvA (M.sign skEqv stmtEqvA) stmtEqvB (M.sign skEqv stmtEqvB)) = true := by
  refine ⟨?_, ?_, ?_⟩
  · intro hNoFault sub
    cases hSlash : ed448OnChainSlasher M deriveOpId verifyFaultWitness pk pqRoot sub with
    | false => rfl
    | true =>
      exfalso
      cases sub with
      | equivocation stmtA sigA stmtB sigB =>
        simp only [ed448OnChainSlasher, Bool.and_eq_true] at hSlash
        rcases hSlash with ⟨⟨⟨_, hPair⟩, hVerA⟩, hVerB⟩
        rcases of_decide_eq_true hPair with ⟨hSlotEq, hDigNe⟩
        exact hDigNe (hDetSlot stmtA stmtB (hUnforgeable stmtA sigA hVerA) (hUnforgeable stmtB sigB hVerB) hSlotEq)
      | computationalFault stmt sig witness =>
        simp only [ed448OnChainSlasher, Bool.and_eq_true] at hSlash
        rcases hSlash with ⟨⟨_, hVer⟩, hFault⟩
        rw [hNoFault stmt witness (hUnforgeable stmt sig hVer)] at hFault
        cases hFault
  · intro hHonPayload hWitnessSound sub
    cases hSlash : ed448OnChainSlasher M deriveOpId verifyFaultWitness pk pqRoot sub with
    | false => exact Or.inl rfl
    | true =>
      right
      cases sub with
      | equivocation stmtA sigA stmtB sigB =>
        simp only [ed448OnChainSlasher, Bool.and_eq_true] at hSlash
        rcases hSlash with ⟨⟨⟨_, hPair⟩, hVerA⟩, hVerB⟩
        rcases of_decide_eq_true hPair with ⟨hSlotEq, hDigNe⟩
        exact False.elim (hDigNe (hDetSlot stmtA stmtB (hUnforgeable stmtA sigA hVerA) (hUnforgeable stmtB sigB hVerB) hSlotEq))
      | computationalFault stmt sig witness =>
        simp only [ed448OnChainSlasher, Bool.and_eq_true] at hSlash
        rcases hSlash with ⟨⟨_, hVer⟩, hFault⟩
        rcases hHonPayload stmt (hUnforgeable stmt sig hVer) with ⟨pHon, hpDigest, hpValid⟩
        rcases hWitnessSound stmt.slot.kind stmt.payloadDigest witness hFault with ⟨hBadHash, hBadInvalid⟩
        refine ⟨pHon, badPayload witness, fun hEq => ?_, hpDigest.symm.trans hBadHash.symm⟩
        rw [← hEq] at hBadInvalid
        exact hBadInvalid hpValid
  · unfold ed448OnChainSlasher checkEquivocationPair
    simp only [Bool.and_eq_true]
    exact ⟨⟨⟨decide_eq_true hEqvId, decide_eq_true ⟨hEqvSlot, hEqvDiff⟩⟩,
            M.sign_correct skEqv stmtEqvA⟩,
           M.sign_correct skEqv stmtEqvB⟩

end Spec.Dispute58
