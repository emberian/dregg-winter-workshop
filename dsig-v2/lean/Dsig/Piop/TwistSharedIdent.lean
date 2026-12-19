-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Piop.TwistSharedRed

/-!
# `Dsig.Piop.TwistSharedIdent` — the identities each stage of `shared.rs` turns on

* `cubeSum_read`: read checking sums `Σ_j eq(r', j) Σ_l eq(ρ, l) Vread l j`, the reads the tables
  give; the consumer's `rv^(ρ, r')` minus it is the extension of the read defect at `(r', ρ)`
  (`read_defect_mle`).
* `claim2_true`: with the true `Val~`, the value claim `Val~ + Init~` is what value evaluation
  sums (`cubeSum_value`), in characteristic 2.
* `cubeSum_red`: the reduction sums `RA~ + h5 H~ + Σ_p μ_p L_p + inc Inc~ + link Σ_q λ_q bit~_q
  + overflow Ovf~`, and `red_defect`: the reduction's claim plus that is `wpoly` of the weights,
  coefficients the differences of the sent and true values, the mirror defects and the link
  defects.
* `fin3_true`: the verifier's last reduction check on the true row at `r_6` is the terms'
  value on the extensions.
-/

namespace Dsig.Piop.Twist

set_option autoImplicit false
set_option linter.unusedSectionVars false

open CommRingOps LawfulCommRing
open Dsig.Piop.TwistPorts (Digit chainEntry)

namespace Shared

namespace SInst

variable {R : Type} [LawfulCommRing R] (I : SInst R)

/-! ## 1. Read checking -/

/-- The `eq(r', j)` factor on `(k, j)`, constant in the address. -/
def eqKF (r' : List R) : Factor R := ⟨fun e => eqTab r' (e / 2 ^ I.κ), fun i => decide (I.κ ≤ i)⟩

/-- Read checking's summand `eq(r', j) RA(k, j) Val(k, j)` on `e = k + 2^κ j`. -/
def readTerms (r' rho : List R) : List (Term R) :=
  [(one, [I.eqKF r', Factor.full (fun e => I.RAs rho (e % 2 ^ I.κ) (e / 2 ^ I.κ)),
    Factor.full (fun e => I.Vals (e % 2 ^ I.κ) (e / 2 ^ I.κ))])]

theorem eqKF_valid (r' : List R) : (I.eqKF r').Valid := by
  intro i hi a b hb
  have hi' : i < I.κ := by simp [eqKF] at hi; omega
  show eqTab r' ((b + 2 ^ i * (2 * a)) / 2 ^ I.κ) = eqTab r' ((b + 2 ^ i * (2 * a + 1)) / 2 ^ I.κ)
  congr 1
  have hp : 2 ^ I.κ = 2 ^ (i + 1) * 2 ^ (I.κ - (i + 1)) := by rw [← Nat.pow_add]; congr 1; omega
  have hs : 2 ^ (i + 1) = 2 * 2 ^ i := by rw [Nat.pow_succ, Nat.mul_comm]
  rw [hp, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
  congr 1
  have e1 : b + 2 ^ i * (2 * a) = b + 2 ^ (i + 1) * a := by rw [hs]; ac_rfl
  have e2 : b + 2 ^ i * (2 * a + 1) = (b + 2 ^ i) + 2 ^ (i + 1) * a := by rw [hs, Nat.mul_add]; ac_rfl
  have hpos : 0 < 2 ^ (i + 1) := Nat.two_pow_pos _
  rw [e1, e2, Nat.add_mul_div_left _ _ hpos, Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt (by omega),
    Nat.div_eq_of_lt (by omega)]

theorem readTerms_valid (r' rho : List R) : TermsValid (I.readTerms r' rho) := by
  intro t ht f hf
  rw [readTerms, List.mem_singleton] at ht
  subst ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact I.eqKF_valid r'
  · exact Factor.full_valid _
  · exact Factor.full_valid _

theorem readTerms_deg (r' rho : List R) : ∀ t, t ∈ I.readTerms r' rho → ∀ i, termDeg t i ≤ I.readDeg i := by
  intro t ht i
  rw [readTerms, List.mem_singleton] at ht
  subst ht
  unfold termDeg readDeg
  by_cases hi : i < I.κ
  · simp [eqKF, Factor.full, hi, show ¬ (I.κ ≤ i) by omega]
  · simp [eqKF, Factor.full, hi, show I.κ ≤ i by omega]

/-- **What read checking sums**: `Σ_j eq(r', j) Σ_l eq(ρ, l) Vread l j`. -/
theorem cubeSum_read (r' rho : List R) (hr : r'.length = I.τ) (hrho : rho.length = I.ν) :
    cubeSum (I.readTerms r' rho) (I.κ + I.τ) = mle (fun j => mle (fun l => I.Vread l j) rho) r' := by
  unfold cubeSum
  rw [Nat.pow_add]
  have he : ∀ e, evalTerms (I.readTerms r' rho) e
      = (fun k j => mul (eqTab r' j) (mul (I.RAs rho k j) (I.Vals k j))) (e % 2 ^ I.κ) (e / 2 ^ I.κ) := by
    intro e
    simp only [readTerms, evalTerms, prodAt, eqKF, Factor.full, mul_one, one_mul, add_zero]
  rw [sumTo_congr _ (fun e _ => he e), sumTo_pair (fun k j => mul (eqTab r' j) (mul (I.RAs rho k j) (I.Vals k j)))
    _ (Nat.two_pow_pos _), mle_eq_sum, hr]
  apply sumTo_congr
  intro j _
  rw [sumTo_scale, mle_eq_sum, hrho]
  congr 1
  unfold RAs Vread
  simp only [← sumTo_scale_right]
  rw [sumTo_swap]
  apply sumTo_congr
  intro l _
  rw [← sumTo_scale]
  apply sumTo_congr
  intro k _
  ac_rfl

/-- The consumer's read word at `(ρ, r')`. -/
theorem mle_rvW (r' rho : List R) (hrho : rho.length = I.ν) :
    mle I.rvW (rho ++ r') = mle (fun j => mle (fun l => I.rvW (l + I.n * j)) rho) r' := by
  rw [mle_append, hrho]; rfl

/-- **The read defect.** `rv^(ρ, r')` minus what read checking sums is the extension at
`(r', ρ)` of the defect table `rv(l, j) - Vread l j` laid out `j + 2^τ l`. -/
theorem read_defect_mle (r' rho : List R) (hr : r'.length = I.τ) (hrho : rho.length = I.ν) :
    sub (mle I.rvW (rho ++ r')) (cubeSum (I.readTerms r' rho) (I.κ + I.τ))
      = mle (fun e => sub (I.rvW (e / 2 ^ I.τ + I.n * (e % 2 ^ I.τ))) (I.Vread (e / 2 ^ I.τ) (e % 2 ^ I.τ))) (r' ++ rho) := by
  rw [mle_rvW I r' rho hrho, cubeSum_read I r' rho hr hrho, ← mle_sub]
  have h1 := mle_pair (fun j l => sub (I.rvW (l + I.n * j)) (I.Vread l j)) r' rho
  rw [hr] at h1
  rw [h1, mle_swap (fun l j => sub (I.rvW (l + I.n * j)) (I.Vread l j)) rho r']
  congr 1; funext j; rw [mle_sub]

/-! ## 2. Value evaluation -/

/-- Value evaluation's summand `lt(j, r_cyc) H(x, l, j) inc(l, j)` on `e = l + n j`. -/
def valueTerms (x y : List R) : List (Term R) :=
  [(one, [Factor.full (fun e => ltPoints ((bitsOf I.τ (e / I.n)).map bitVal) y),
    Factor.full (fun e => I.Hx x (e % I.n) (e / I.n)), Factor.full (fun e => I.incW (e % I.n) (e / I.n))])]

theorem valueTerms_valid (x y : List R) : TermsValid (I.valueTerms x y) := by
  intro t ht f hf
  rw [valueTerms, List.mem_singleton] at ht
  subst ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl <;> exact Factor.full_valid _

theorem valueTerms_deg (x y : List R) : ∀ t, t ∈ I.valueTerms x y → ∀ i, termDeg t i ≤ 3 := by
  intro t ht i
  rw [valueTerms, List.mem_singleton] at ht
  subst ht
  exact termDeg_le_len _ _

/-- `Val~(x, j)` is the extension of `Val(·, j)`. -/
theorem mle_Vals (x : List R) (hx : x.length = I.κ) (j : Nat) : mle (fun k => I.Vals k j) x = I.Valx x j := by
  unfold Vals Valx
  rw [mle_add, mle_sumTo]
  congr 1
  apply sumTo_congr
  intro j' _
  rw [mle_scale, mle_sumTo]
  congr 1
  apply sumTo_congr
  intro l _
  rw [mle_scale_right, mle_HB I x hx]

theorem n_eq (rho : List R) (hrho : rho.length = I.ν) : 2 ^ rho.length = I.n := by rw [hrho]; rfl

/-- **The value claim.** With the true `Val~`, `Val~ + Init~` is what value evaluation sums. -/
theorem claim2_true (h2 : Char2 R) (x y : List R) (hx : x.length = I.κ) (hy : y.length = I.τ) :
    add (mle (fun e => I.Vals (e % 2 ^ I.κ) (e / 2 ^ I.κ)) (x ++ y)) (mle I.init x)
      = cubeSum (I.valueTerms x y) (I.ν + I.τ) := by
  have h1 := mle_pair (fun k j => I.Vals k j) x y
  rw [hx] at h1
  rw [h1]
  simp only [mle_Vals I x hx]
  unfold Valx
  rw [mle_add, mle_const, mle_sumTo]
  rw [add_comm (mle I.init x), add_assoc, add_self_char2 h2, add_zero]
  unfold cubeSum
  rw [Nat.pow_add]
  have he : ∀ e, evalTerms (I.valueTerms x y) e
      = (fun l j => mul (ltPoints ((bitsOf I.τ j).map bitVal) y) (mul (I.Hx x l j) (I.incW l j))) (e % I.n) (e / I.n) := by
    intro e
    simp only [valueTerms, evalTerms, prodAt, Factor.full, mul_one, one_mul, add_zero]
  rw [sumTo_congr _ (fun e _ => he e), show 2 ^ I.ν = I.n from rfl,
    sumTo_pair (fun l j => mul (ltPoints ((bitsOf I.τ j).map bitVal) y) (mul (I.Hx x l j) (I.incW l j))) I.n (Nat.two_pow_pos _)]
  apply sumTo_congr
  intro j hj
  rw [mle_scale_right, mle_ltBool j y (by rw [hy]; exact hj), hy, sumTo_scale]

/-- The value check's right side on the extensions. -/
theorem evalMle_value (x y rho5 r5 : List R) (hrho5 : rho5.length = I.ν) (hr5 : r5.length = I.τ) (hy : y.length = I.τ) :
    evalMle (I.valueTerms x y) (rho5 ++ r5)
      = mul (mul (ltPoints r5 y) (mle (fun e => I.Hx x (e % I.n) (e / I.n)) (rho5 ++ r5)))
          (mle (fun e => I.incW (e % I.n) (e / I.n)) (rho5 ++ r5)) := by
  simp only [valueTerms, evalMle, prodMle, Factor.full, mul_one, one_mul, add_zero]
  have hlt : mle (fun e => ltPoints ((bitsOf I.τ (e / I.n)).map bitVal) y) (rho5 ++ r5) = ltPoints r5 y := by
    rw [mle_append, I.n_eq rho5 hrho5]
    have : (fun hi => mle (fun lo => ltPoints ((bitsOf I.τ ((lo + I.n * hi) / I.n)).map bitVal) y) rho5)
        = fun hi => ltPoints ((bitsOf r5.length hi).map bitVal) y := by
      funext hi
      rw [← mle_const (ltPoints ((bitsOf r5.length hi).map bitVal) y) rho5]
      apply mle_congr
      intro lo hlo
      rw [I.n_eq rho5 hrho5] at hlo
      have hpos : 0 < I.n := Nat.two_pow_pos _
      rw [Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt hlo, Nat.zero_add, hr5]
    rw [this, mle_ltTab r5 y (by rw [hr5, hy])]
  rw [hlt, mul_assoc]

/-! ## 3. The reduction -/

/-- The mirror test's left side for the `p`-th one-hot digit: `Σ_j eq(r_cyc, j) A(x, j) A(1 + x, j)`. -/
def MirL (x y : List R) (p : Nat) : R :=
  mle (fun j => mul (I.facOf (fun e => I.row e j) (I.wc p) (eqTab (I.xi x (I.wc p))))
    (I.facOf (fun e => I.row e j) (I.wc p) (eqTab ((I.xi x (I.wc p)).map (add one))))) y

/-- The overflow term `Σ_j eq(r', j) Ox(x, j)` (none without ports). -/
def OvfT (x r' : List R) : R := if I.ν = 0 then zero else mle (I.Ox x) r'

/-- The increment at `ρ_5` over the cycles. -/
def incT5 (rho5 : List R) (j : Nat) : R := I.incAt (fun e => I.row e j) rho5

/-- **The summand on one cycle**, separated into its parts. -/
theorem summand_cycle (x rho rho5 y r5 r' : List R) (hd : 0 < I.d) (hn : I.n ≤ 2 ^ I.wd 0)
    (hρ : I.ν = 0 → rho = [] ∧ rho5 = []) (wh5 wlink winc wovf : R) (mu lam : Nat → R) (j : Nat) :
    I.summandV wh5 wlink winc wovf mu (eqTab y j) (eqTab r5 j) (eqTab r' j) (I.incT5 rho5 j)
        (I.linkOf (fun e => I.row e j) lam) (fun i k => I.facOf (fun e => I.row e j) i (I.wt x rho rho5 i k))
      = add (add (add (add (add (mul (eqTab y j) (I.RAx x rho j)) (mul wh5 (mul (eqTab r5 j) (I.RAx x rho5 j))))
          (sumTo (fun p => mul (mu p) (mul (eqTab y j) (mul (I.facOf (fun e => I.row e j) (I.wc p) (eqTab (I.xi x (I.wc p))))
            (I.facOf (fun e => I.row e j) (I.wc p) (eqTab ((I.xi x (I.wc p)).map (add one))))))) I.nw))
          (mul winc (mul (eqTab r5 j) (I.incT5 rho5 j))))
          (mul wlink (sumTo (fun q => mul (lam q) (mul (eqTab r' j) (I.bitT q j))) I.nb)))
          (mul wovf (if I.ν = 0 then zero else mul (eqTab r' j) (I.Ox x j))) := by
  have hn1 : 1 ≤ I.n := Nat.two_pow_pos _
  have hmir : mul (eqTab y j) (sumTo (fun p => mul (mul (mu p) (I.facOf (fun e => I.row e j) (I.wc p) (I.wt x rho rho5 (I.wc p) 0)))
        (I.facOf (fun e => I.row e j) (I.wc p) (I.wt x rho rho5 (I.wc p) 8))) I.nw)
      = sumTo (fun p => mul (mu p) (mul (eqTab y j) (mul (I.facOf (fun e => I.row e j) (I.wc p) (eqTab (I.xi x (I.wc p))))
            (I.facOf (fun e => I.row e j) (I.wc p) (eqTab ((I.xi x (I.wc p)).map (add one))))))) I.nw := by
    rw [← sumTo_scale]
    apply sumTo_congr
    intro p _
    show mul _ (mul (mul _ (I.facOf _ _ (eqTab (I.xi x (I.wc p))))) (I.facOf _ _ (eqTab ((I.xi x (I.wc p)).map (add one))))) = _
    ac_rfl
  have hlink : mul (eqTab r' j) (mul wlink (I.linkOf (fun e => I.row e j) lam))
      = mul wlink (sumTo (fun q => mul (lam q) (mul (eqTab r' j) (I.bitT q j))) I.nb) := by
    unfold linkOf bitT
    rw [← sumTo_scale, ← sumTo_scale, ← sumTo_scale]
    apply sumTo_congr
    intro q _
    ac_rfl
  unfold summandV
  by_cases hν : I.ν = 0
  · obtain ⟨hr, hr5⟩ := hρ hν
    simp only [hν, ↓reduceIte]
    rw [chain_cycle0 I x rho rho5 j hν hr hr5, hmir]
    simp only [LawfulCommRing.mul_zero, add_zero]
    rw [hlink]
    ac_rfl
  · simp only [hν, ↓reduceIte]
    have hc := chain_cycle I x rho rho5 j hd hn (eqTab y j) (eqTab r5 j) wh5
    unfold SInst.msAt at hc
    rw [hc, ovf_cycle I x rho rho5 j hd hn hn1, hmir, left_distrib, hlink]
    ac_rfl

/-- **What the reduction sums.** -/
theorem cubeSum_red (x rho rho5 y r5 r' : List R) (hd : 0 < I.d) (hn : I.n ≤ 2 ^ I.wd 0)
    (hρ : I.ν = 0 → rho = [] ∧ rho5 = []) (hy : y.length = I.τ) (hr5 : r5.length = I.τ) (hr : r'.length = I.τ)
    (wh5 wlink winc wovf : R) (mu lam : Nat → R) :
    cubeSum (I.redTerms wh5 wlink winc wovf mu lam x rho rho5 y r5 r') I.τ
      = add (add (add (add (add (mle (I.RAx x rho) y) (mul wh5 (mle (I.RAx x rho5) r5)))
          (sumTo (fun p => mul (mu p) (I.MirL x y p)) I.nw)) (mul winc (mle (I.incT5 rho5) r5)))
          (mul wlink (sumTo (fun q => mul (lam q) (mle (I.bitT q) r')) I.nb))) (mul wovf (I.OvfT x r')) := by
  unfold cubeSum
  have hc := fun j => summand_cycle I x rho rho5 y r5 r' hd hn hρ wh5 wlink winc wovf mu lam j
  rw [sumTo_congr _ (fun j _ => (evalTerms_eq _ j).trans ((evalWith_redTerms I _ _ _ _ _ _ _ _ _ _ _ _ _).trans (hc j)))]
  simp only [sumTo_add]
  have e1 : sumTo (fun j => mul (eqTab y j) (I.RAx x rho j)) (2 ^ I.τ) = mle (I.RAx x rho) y := by
    rw [mle_eq_sum, hy]
  have e2 : sumTo (fun j => mul wh5 (mul (eqTab r5 j) (I.RAx x rho5 j))) (2 ^ I.τ) = mul wh5 (mle (I.RAx x rho5) r5) := by
    rw [sumTo_scale, mle_eq_sum, hr5]
  have e3 : sumTo (fun j => sumTo (fun p => mul (mu p) (mul (eqTab y j) (mul (I.facOf (fun e => I.row e j) (I.wc p) (eqTab (I.xi x (I.wc p))))
        (I.facOf (fun e => I.row e j) (I.wc p) (eqTab ((I.xi x (I.wc p)).map (add one))))))) I.nw) (2 ^ I.τ)
      = sumTo (fun p => mul (mu p) (I.MirL x y p)) I.nw := by
    rw [sumTo_swap]
    apply sumTo_congr
    intro p _
    rw [sumTo_scale, MirL, mle_eq_sum, hy]
  have e4 : sumTo (fun j => mul winc (mul (eqTab r5 j) (I.incT5 rho5 j))) (2 ^ I.τ) = mul winc (mle (I.incT5 rho5) r5) := by
    rw [sumTo_scale, mle_eq_sum, hr5]
  have e5 : sumTo (fun j => mul wlink (sumTo (fun q => mul (lam q) (mul (eqTab r' j) (I.bitT q j))) I.nb)) (2 ^ I.τ)
      = mul wlink (sumTo (fun q => mul (lam q) (mle (I.bitT q) r')) I.nb) := by
    rw [sumTo_scale, sumTo_swap]
    congr 1
    apply sumTo_congr
    intro q _
    rw [sumTo_scale, mle_eq_sum, hr]
  have e6 : sumTo (fun j => mul wovf (if I.ν = 0 then zero else mul (eqTab r' j) (I.Ox x j))) (2 ^ I.τ) = mul wovf (I.OvfT x r') := by
    rw [sumTo_scale]
    unfold OvfT
    by_cases hν : I.ν = 0
    · simp only [hν, ↓reduceIte]; rw [sumTo_eq_zero _ (fun _ _ => rfl)]
    · simp only [hν, ↓reduceIte]; rw [mle_eq_sum, hr]
  rw [e1, e2, e3, e4, e5, e6]

/-- `RA~` is the cycles' sum. -/
theorem mle_RAs (x y rho : List R) (hx : x.length = I.κ) :
    mle (fun e => I.RAs rho (e % 2 ^ I.κ) (e / 2 ^ I.κ)) (x ++ y) = mle (I.RAx x rho) y := by
  have h1 := mle_pair (fun k j => I.RAs rho k j) x y
  rw [hx] at h1
  rw [h1]
  congr 1
  funext j
  unfold RAs RAx
  rw [mle_sumTo]
  apply sumTo_congr
  intro l _
  rw [mle_scale, mle_HB I x hx]

/-- `H~(ρ_5, r_5)` is the cycles' sum. -/
theorem mle_H5 (x rho5 r5 : List R) (hrho5 : rho5.length = I.ν) :
    mle (fun e => I.Hx x (e % I.n) (e / I.n)) (rho5 ++ r5) = mle (I.RAx x rho5) r5 := by
  have h1 := mle_pair (fun l j => I.Hx x l j) rho5 r5
  rw [I.n_eq rho5 hrho5] at h1
  rw [h1]
  congr 1
  funext j
  rw [mle_eq_sum, I.n_eq rho5 hrho5]
  rfl

/-- `inc^(ρ_5, r_5)` is the cycles' sum. -/
theorem mle_inc5 (rho5 r5 : List R) (hrho5 : rho5.length = I.ν) :
    mle (fun e => I.incW (e % I.n) (e / I.n)) (rho5 ++ r5) = mle (I.incT5 rho5) r5 := by
  have h1 := mle_pair (fun l j => I.incW l j) rho5 r5
  rw [I.n_eq rho5 hrho5] at h1
  rw [h1]
  congr 1
  funext j
  rw [mle_eq_sum, I.n_eq rho5 hrho5]
  rfl

/-- The mirror test's left side plus its right side is the extension of the cycles' mirror
defects. -/
theorem mirL_defect (x y : List R) (hx : x.length = I.κ) (hy : y.length = I.τ) (p : Nat) (hp : I.wc p < I.d) :
    add (I.MirL x y p) (mirrorRhs (I.xi x (I.wc p)))
      = mle (fun j => mirDef (fun v => I.fullV (I.wc p) v j) (I.xi x (I.wc p))) y := by
  have hl := xi_length I x hx (I.wc p) hp
  unfold MirL mirDef
  rw [mle_add, mle_const]
  congr 2
  funext j
  congr 1
  · rw [mle_eq_sum, hl]; rfl
  · rw [mle_eq_sum, List.length_map, hl]; rfl

end SInst

end Shared

end Dsig.Piop.Twist
