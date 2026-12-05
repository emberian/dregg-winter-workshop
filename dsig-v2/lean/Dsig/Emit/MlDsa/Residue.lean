import Dsig.Emit.MlDsa.NttMul
import Dsig.Piop.Core

/-! # The residue identity over `ℤ` and what it says about `w'_approx`

The residue descriptor (`Dsig.Emit.MlDsa65ResidueDescriptor`) checks, for each row `r`,

    P − w' − q k − (X^256 + 1) h ≡ 0   (mod p61, coefficientwise),
    P = Σ_s A_rs z_s − 2^13 t1_r c    (the product over `ℤ[X]`, degree ≤ 510).

* `residue_lift`: with `w'` canonical, `|k| ≤ 2^31` and `|P_n| ≤ 2^54`, the congruences mod `p61`
  force `w'_j = (P_j − P_{j+256}) mod q`: the coefficients `n ≥ 256` determine `h`, and what is
  left of each low coefficient is an integer smaller than `p61` divisible by `p61`.
* `residue_P_bound`: the bound on `P` from the ranges the descriptor enforces (`A < q`,
  `|z| < 2^19`, `t1 < 2^10`, `c ∈ {-1, 0, 1}`).
* `wApprox_of_residue`: with `NTT(A_rs) = A_hat[r][s]` and `c` congruent to the challenge
  polynomial, that value is `wApprox` (`wApprox_eq_negacyclic`), the `w'_approx` of Algorithm 8.
-/
namespace Dsig.Emit.MlDsa

open Dsig.Piop

set_option autoImplicit false

/-! ## The product over `ℤ` -/

/-- Coefficient `n` of `a b` over `ℤ[X]`, for `a`, `b` of degree below `256`. -/
def mulZ (a b : Nat → Int) (n : Nat) : Int :=
  sumZ 256 fun i => sumZ 256 fun k => if i + k = n then a i * b k else 0

theorem mulZ_comm (a b : Nat → Int) (n : Nat) : mulZ a b n = mulZ b a n := by
  unfold mulZ
  rw [sumZ_comm]
  apply sumZ_ext; intro k _; apply sumZ_ext; intro i _
  by_cases h : i + k = n
  · rw [if_pos h, if_pos (by omega), Int.mul_comm]
  · rw [if_neg h, if_neg (by omega)]

theorem sumZ_indicator (f : Nat → Int) (i n : Nat) : ∀ m : Nat,
    sumZ m (fun k => if i + k = n then f k else 0) = if i ≤ n ∧ n - i < m then f (n - i) else 0
  | 0 => by simp [sumZ]
  | m + 1 => by
    simp only [sumZ]
    rw [sumZ_indicator f i n m]
    by_cases hk : i + m = n
    · rw [if_pos hk, if_neg (by omega), if_pos (by omega)]
      rw [show n - i = m by omega]; simp
    · rw [if_neg hk, Int.add_zero]
      by_cases h1 : i ≤ n ∧ n - i < m
      · rw [if_pos h1, if_pos (by omega)]
      · rw [if_neg h1, if_neg (by omega)]

/-- The single-sum form of `mulZ`. -/
theorem mulZ_single (a b : Nat → Int) (n : Nat) :
    mulZ a b n = sumZ 256 fun i => if i ≤ n ∧ n - i < 256 then a i * b (n - i) else 0 := by
  unfold mulZ
  apply sumZ_ext; intro i _
  rw [show (fun k => if i + k = n then a i * b k else 0) = (fun k => if i + k = n then (fun k => a i * b k) k else 0)
    from rfl, sumZ_indicator]

theorem mulZ_above (a b : Nat → Int) (n : Nat) (hn : 511 ≤ n) : mulZ a b n = 0 := by
  rw [mulZ_single]
  have : ∀ i, i < 256 → (if i ≤ n ∧ n - i < 256 then a i * b (n - i) else 0) = (0 : Int) :=
    fun i hi => if_neg (by omega)
  rw [sumZ_ext this]
  clear this
  induction 256 with
  | zero => rfl
  | succ m ih => simp [sumZ, ih]

/-- Reduction mod `X^256 + 1`: `negacyclicZ` is the low half minus the high half. -/
theorem negacyclicZ_eq_mulZ (a b : Nat → Int) (j : Nat) (hj : j < 256) :
    negacyclicZ a b j = mulZ a b j - mulZ a b (j + 256) := by
  rw [mulZ_single, mulZ_single, ← sumZ_sub]
  unfold negacyclicZ
  apply sumZ_ext; intro i hi
  by_cases h : i ≤ j
  · rw [if_pos h, if_pos ⟨h, by omega⟩, if_neg (by omega), Int.sub_zero]
  · rw [if_neg h, if_neg (by omega), if_pos ⟨by omega, by omega⟩, Int.zero_sub,
      show 256 + j - i = j + 256 - i by omega]

/-! ## Bounds -/

theorem natAbs_sumZ_le (B : Nat) : ∀ (n : Nat) (f : Nat → Int), (∀ i, i < n → (f i).natAbs ≤ B) →
    (sumZ n f).natAbs ≤ n * B
  | 0, _, _ => by simp [sumZ]
  | n + 1, f, h => by
    simp only [sumZ]
    have ih := natAbs_sumZ_le B n f (fun i hi => h i (by omega))
    have := h n (by omega)
    have := Int.natAbs_add_le (sumZ n f) (f n)
    rw [Nat.succ_mul]; omega

theorem natAbs_mulZ_le (a b : Nat → Int) (Ba Bb : Nat) (ha : ∀ i, i < 256 → (a i).natAbs ≤ Ba)
    (hb : ∀ i, i < 256 → (b i).natAbs ≤ Bb) (n : Nat) : (mulZ a b n).natAbs ≤ 256 * (Ba * Bb) := by
  rw [mulZ_single]
  apply natAbs_sumZ_le
  intro i hi
  split
  · rw [Int.natAbs_mul]; exact Nat.mul_le_mul (ha i hi) (hb _ (by omega))
  · simp

/-- `P = Σ_s A_s z_s − 2^13 t c`, one row of the residue identity before reduction. -/
def residueP (A : Nat → Nat → Int) (z : Nat → Nat → Int) (t c : Nat → Int) (n : Nat) : Int :=
  sumZ lCols (fun s => mulZ (A s) (z s) n) - 2 ^ dBits * mulZ t c n

theorem residueP_above (A : Nat → Nat → Int) (z : Nat → Nat → Int) (t c : Nat → Int) (n : Nat)
    (hn : 511 ≤ n) : residueP A z t c n = 0 := by
  unfold residueP
  rw [mulZ_above _ _ _ hn]
  have : ∀ s, s < lCols → mulZ (A s) (z s) n = 0 := fun s _ => mulZ_above _ _ _ hn
  rw [sumZ_ext this]
  unfold lCols; simp [sumZ]

/-- The ranges the descriptor enforces bound every coefficient of `P` by `2^54`. -/
theorem residue_P_bound (A : Nat → Nat → Int) (z : Nat → Nat → Int) (t c : Nat → Int)
    (hA : ∀ s i, s < lCols → i < 256 → (A s i).natAbs < q)
    (hz : ∀ s j, s < lCols → j < 256 → (z s j).natAbs < 2 ^ 19)
    (ht : ∀ i, i < 256 → (t i).natAbs < 2 ^ 10) (hc : ∀ i, i < 256 → (c i).natAbs ≤ 1)
    (n : Nat) : (residueP A z t c n).natAbs ≤ 2 ^ 54 := by
  unfold residueP
  have h1 : (sumZ lCols (fun s => mulZ (A s) (z s) n)).natAbs ≤ lCols * (256 * (q * 2 ^ 19)) :=
    natAbs_sumZ_le _ _ _ fun s hs =>
      natAbs_mulZ_le _ _ _ _ (fun i hi => Nat.le_of_lt (hA s i hs hi)) (fun j hj => Nat.le_of_lt (hz s j hs hj)) n
  have h2 : (mulZ t c n).natAbs ≤ 256 * (2 ^ 10 * 1) :=
    natAbs_mulZ_le _ _ _ _ (fun i hi => Nat.le_of_lt (ht i hi)) hc n
  generalize sumZ lCols (fun s => mulZ (A s) (z s) n) = X at h1 ⊢
  generalize mulZ t c n = Y at h2 ⊢
  rw [show (2 : Int) ^ dBits = 8192 by decide]
  unfold lCols q at h1
  omega

/-! ## The lift -/

/-- **The residue identity mod `p61` is the one over `ℤ`, and it fixes `w'` mod `q`.**
    `hhi`: the coefficients `256 + j` (`j < 255`) say `h_j ≡ P_{256 + j}`; `hlo`: the
    coefficients `j < 256` say `P_j − w'_j − q k_j − h_j ≡ 0` (`h_255 = 0`). With `w'` canonical
    and the bounds, `w'_j = (P_j − P_{j+256}) mod q`. -/
theorem residue_lift (P W K H : Nat → Int)
    (hP : ∀ n, (P n).natAbs ≤ 2 ^ 54) (hP511 : P 511 = 0)
    (hW : ∀ j, j < 256 → 0 ≤ W j ∧ W j < q) (hK : ∀ j, j < 256 → (K j).natAbs ≤ 2 ^ 31)
    (hlo : ∀ j, j < 256 → (p61 : Int) ∣ P j - W j - q * K j - (if j < 255 then H j else 0))
    (hhi : ∀ j, j < 255 → (p61 : Int) ∣ P (j + 256) - H j)
    (j : Nat) (hj : j < 256) : W j = (P j - P (j + 256)) % (q : Int) := by
  have hdiv : (p61 : Int) ∣ P j - P (j + 256) - W j - q * K j := by
    by_cases h255 : j < 255
    · have := Int.dvd_sub (hlo j hj) (hhi j h255)
      rw [if_pos h255] at this
      rwa [show P j - W j - ↑q * K j - H j - (P (j + 256) - H j) =
          P j - P (j + 256) - W j - ↑q * K j by omega] at this
    · have := hlo j hj
      rw [if_neg h255, Int.sub_zero] at this
      rw [show j + 256 = 511 by omega, hP511, Int.sub_zero]; exact this
  have hzero : P j - P (j + 256) - W j - q * K j = 0 := by
    apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hdiv
    have a1 := hP j
    have a2 := hP (j + 256)
    have a3 := hK j hj
    have ⟨w0, w1⟩ := hW j hj
    have b1 := Int.natAbs_sub_le (P j - P (j + 256) - W j) (q * K j)
    have b2 := Int.natAbs_sub_le (P j - P (j + 256)) (W j)
    have b3 := Int.natAbs_sub_le (P j) (P (j + 256))
    rw [Int.natAbs_mul] at b1
    have b4 : (W j).natAbs < q := by omega
    have b5 : (q : Int).natAbs * (K j).natAbs ≤ q * 2 ^ 31 := by
      rw [Int.natAbs_natCast]; exact Nat.mul_le_mul_left _ a3
    have : ((p61 : Nat) : Int).natAbs = p61 := Int.natAbs_natCast _
    rw [this]
    unfold q p61 at *
    omega
  have e : P j - P (j + 256) = W j + (q : Int) * K j := by omega
  rw [e, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (hW j hj).1 (hW j hj).2]

/-! ## `w'_approx` -/

theorem mulZ_mul_right (a b : Nat → Int) (k : Int) (n : Nat) :
    mulZ a (fun i => b i * k) n = mulZ a b n * k := by
  unfold mulZ
  rw [← sumZ_mul_right]
  apply sumZ_ext; intro i _
  rw [← sumZ_mul_right]
  apply sumZ_ext; intro m _
  split
  · rw [Int.mul_assoc]
  · rw [Int.zero_mul]

theorem mulZ_congr_left (a a' b : Nat → Int) (h : ∀ i, i < 256 → CongQ (a i) (a' i)) (n : Nat) :
    CongQ (mulZ a b n) (mulZ a' b n) := by
  unfold mulZ
  apply sumZ_congr; intro i hi
  apply sumZ_congr; intro m _
  split
  · exact CongQ.mul (h i hi) (CongQ.refl _)
  · exact CongQ.refl _

theorem CongQ.emod_eq {x y : Int} (h : CongQ x y) : x % (q : Int) = y % (q : Int) := by
  unfold CongQ at h
  rw [Int.emod_emod_of_dvd x (Int.dvd_refl _) |>.symm, Int.emod_emod_of_dvd y (Int.dvd_refl _) |>.symm]
  have := Int.emod_emod_of_dvd (x - y) (Int.dvd_refl (q : Int))
  rw [Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd h)]

/-- The reduced residue row is congruent to the `wApprox` numerator. -/
theorem residue_cong (A : Nat → Nat → Nat) (z : Nat → Nat → Int) (t : Nat → Nat) (c : Poly)
    (cI : Nat → Int) (hcc : ∀ i, i < 256 → CongQ ((c.getD i 0 : Nat) : Int) (cI i)) (j : Nat) (hj : j < 256) :
    CongQ (residueP (fun s i => (A s i : Int)) z (fun i => (t i : Int)) cI j -
        residueP (fun s i => (A s i : Int)) z (fun i => (t i : Int)) cI (j + 256))
      (sumZ lCols (fun s => negacyclicZ (fun i => (A s i : Int)) (z s) j)
        - negacyclicZ (fun i => ((c.getD i 0 : Nat) : Int)) (fun i => ((t i * 2 ^ dBits : Nat) : Int)) j) := by
  unfold residueP
  have hs : sumZ lCols (fun s => mulZ (fun i => (A s i : Int)) (z s) j) -
      sumZ lCols (fun s => mulZ (fun i => (A s i : Int)) (z s) (j + 256)) =
      sumZ lCols (fun s => negacyclicZ (fun i => (A s i : Int)) (z s) j) := by
    rw [← sumZ_sub]; apply sumZ_ext; intro s _; rw [negacyclicZ_eq_mulZ _ _ _ hj]
  have hc : negacyclicZ (fun i => ((c.getD i 0 : Nat) : Int)) (fun i => ((t i * 2 ^ dBits : Nat) : Int)) j =
      (mulZ (fun i => ((c.getD i 0 : Nat) : Int)) (fun i => (t i : Int)) j -
        mulZ (fun i => ((c.getD i 0 : Nat) : Int)) (fun i => (t i : Int)) (j + 256)) * 2 ^ dBits := by
    rw [negacyclicZ_eq_mulZ _ _ _ hj]
    have e : (fun i => ((t i * 2 ^ dBits : Nat) : Int)) = fun i => (t i : Int) * 2 ^ dBits := by
      funext i; push_cast; rfl
    rw [e, mulZ_mul_right, mulZ_mul_right, Int.sub_mul]
  rw [hc]
  have key : CongQ (mulZ (fun i => (t i : Int)) cI j - mulZ (fun i => (t i : Int)) cI (j + 256))
      (mulZ (fun i => ((c.getD i 0 : Nat) : Int)) (fun i => (t i : Int)) j -
        mulZ (fun i => ((c.getD i 0 : Nat) : Int)) (fun i => (t i : Int)) (j + 256)) := by
    rw [mulZ_comm (fun i => (t i : Int)) cI j, mulZ_comm (fun i => (t i : Int)) cI (j + 256)]
    exact CongQ.sub (CongQ.symm (mulZ_congr_left _ _ _ hcc j)) (CongQ.symm (mulZ_congr_left _ _ _ hcc (j + 256)))
  have e2 : sumZ lCols (fun s => mulZ (fun i => (A s i : Int)) (z s) j) - 2 ^ dBits * mulZ (fun i => (t i : Int)) cI j -
      (sumZ lCols (fun s => mulZ (fun i => (A s i : Int)) (z s) (j + 256)) -
        2 ^ dBits * mulZ (fun i => (t i : Int)) cI (j + 256)) =
      (sumZ lCols (fun s => mulZ (fun i => (A s i : Int)) (z s) j) -
        sumZ lCols (fun s => mulZ (fun i => (A s i : Int)) (z s) (j + 256))) -
      (mulZ (fun i => (t i : Int)) cI j - mulZ (fun i => (t i : Int)) cI (j + 256)) * 2 ^ dBits := by
    rw [Int.sub_mul, Int.mul_comm (mulZ _ cI j), Int.mul_comm (mulZ _ cI (j + 256))]; omega
  rw [e2, hs]
  exact CongQ.sub (CongQ.refl _) (CongQ.mul key (CongQ.refl _))

/-- **`w'_approx` from the residue identity.** The value `(P_j − P_{j+256}) mod q` that
    `residue_lift` pins is the `wApprox` of Algorithm 8, given `NTT(A_s) ≡ A_hat[r][s]` and the
    challenge `c` congruent to the small integers `cI` the identity uses. -/
theorem wApprox_of_residue (aHat : Nat → Nat → Nat → Nat) (t1 : Nat → Nat → Nat) (c : Poly)
    (z : Nat → Nat → Int) (r : Nat) (A : Nat → Nat → Nat) (cI : Nat → Int)
    (hA : ∀ s, s < lCols → ∀ k, k < 256 → (ntt (tab (A s))).getD k 0 % q = aHat r s k % q)
    (hcc : ∀ i, i < 256 → CongQ ((c.getD i 0 : Nat) : Int) (cI i)) (j : Nat) (hj : j < 256) :
    (residueP (fun s i => (A s i : Int)) z (fun i => (t1 r i : Int)) cI j -
        residueP (fun s i => (A s i : Int)) z (fun i => (t1 r i : Int)) cI (j + 256)) % (q : Int) =
      ((wApprox aHat t1 c z r).getD j 0 : Int) := by
  rw [wApprox_eq_negacyclic aHat t1 c z r A hA j hj,
    Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))]
  exact CongQ.emod_eq (residue_cong A z (t1 r) c cI hcc j hj)

end Dsig.Emit.MlDsa
