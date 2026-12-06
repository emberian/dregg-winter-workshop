import Spec.Prelude
import Spec.StreamReinsPire

/-!
# `Dispute58` Leaf-Pair & 2-Round On-Chain `(Coarse, Fine)` Prefix Court, Collision-Extracting Framing Immunity & Bond-Direct Unbond Safety

Formalizes:
1. **Positive Theorem 4a (`leaf_pair_telescoping_completeness`)**: Constructive completeness over
   `ℤ/Qℤ` (`0 < Q`, including canonical `Q = Q_STREAM`).
2. **Positive Theorem 4a' (`two_round_coarse_fine_no_withholding_completeness`)**: The 2-round
   explicit on-chain `(Coarse[0..M], Fine[0..K_fine])` prefix-sum protocol eliminating worker data
   withholding — proving the challenger **computably** extracts `(c*, j*)` from on-chain `coarse`/`fine`
   calldata + honest steps `h` alone!
3. **Positive Theorem 4b (`honest_worker_framing_immunity`)**: Non-vacuous constructive collision-extracting
   Merkle binding over **any** digest type (including finite 256-bit `SHA-256` — **never** assuming
   impossible global injectivity of `Digest × Digest → Digest`!): any valid Merkle opening framing an
   honest worker constructively yields an explicit hash collision `HasHashCollision H`!
4. **Negative Floor 5 (`channel_pda_deletion_slash_escape` & `unbond_eq_open_races_court`)** vs
   **Positive Theorem 4c (`bond_direct_unbond_extension_prevents_escape`)**.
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

/-- **Positive Theorem 4a'' (`two_round_court_cheater_always_slashed`):**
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

/-- **Positive Theorem 4b (`honest_worker_framing_immunity`):**
    Valid over **every** `Digest` type (including finite 256-bit SHA-256, **zero** vacuous assumptions!):
    1. An honest worker's Leaf-Pair trace `a_s = ∑_{i < s} h_i, b_s = ∑_{i ≤ s} h_i (mod Q)`
       with `target = ∑_{i < L} h_i (mod Q)` satisfies:
       `¬ boundaryFault ∧ ¬ continuityFault ∧ (∀ s, ¬ stepFault s)` unconditionally!
    2. For any Merkle tree `tree` committing to `honestLeafPairTrace Q hQ h` at addresses `stepDirs`,
       any valid Merkle opening against `treeRoot H tree` either agrees with the honest step/continuity
       equations (`openedPair.2 - openedPair.1 = h s` and `pair_s.2 = pair_next.1`, so `0` slash!)
       OR constructively exhibits a concrete hash collision `HasHashCollision H`! -/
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
      zSub Q hQ openedPair.2 openedPair.1 = h s ∨ HasHashCollision H) ∧
    (∀ (s : Nat) (hs : s + 1 < L)
       (pair_s pair_next : Fin Q × Fin Q)
       (path_s path_next : List (MerkleStep Digest)),
      pathDirections path_s = stepDirs ⟨s, Nat.lt_of_succ_lt hs⟩ →
      pathDirections path_next = stepDirs ⟨s + 1, hs⟩ →
      verifyMerkleTD H pair_s path_s root →
      verifyMerkleTD H pair_next path_next root →
      pair_s.2 = pair_next.1 ∨ HasHashCollision H) := by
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
  refine ⟨hNoBoundary, hNoCont, hNoStep, ?_, ?_⟩
  · intro s openedPair path hdirs hVer
    rcases merkle_opening_binding_or_collision H tree openedPair path hVer with hBind | hColl
    · rw [hdirs, hTreeCommits s] at hBind
      injection hBind with hEq
      subst hEq
      left
      dsimp only [honestLeafPairTrace]
      simp only [prefixSumMod, dite_pos s.isLt]
      exact zAdd_sub_cancel Q hQ (prefixSumMod Q hQ h s.val) (h s)
    · exact Or.inr hColl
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

end Spec.Dispute58
