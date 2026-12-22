import Dsig.Crypto.Phi71LnpLiteZk
import Dsig.Tactics.StdAxioms
import Dsig.Tooth

/-!
# `Dsig.Crypto.CyclotomicNormSlack` — bit and norm statements read off one constant coefficient

Ring `R = ℤ[X]/(X^n + 1)` for any `n ≥ 1` (the power-of-two cyclotomic rings are the case
`n = 2^k`), coefficient vectors `Nat → Int` read at indices `< n`. Everything is proven over
`Int`; a statement modulo `p` is a divisibility `p ∣ _`.

The statements follow ePrint 2026/3392 (Auditorus), Section 5:

* Lemma 9: `ψ₀(a · conj b) = ⟨a, b⟩` (`constCoeff_mul_conj_eq_dot`), so `ψ₀(x · conj x) = ‖x‖²`.
* Lemma 13: for a vector whose norm is already bounded, `2‖b‖² < p`, the single sum
  `ψ₀(⟨b, conj b − conj 1⟩) ≡ 0 (mod p)` forces every coefficient into `{0, 1}`
  (`zeroChal_binary_of_short`). No challenge enters. The norm bound is a hypothesis: it has to
  come from the argument system that extracted `b` (a Johnson–Lindenstrauss projection, or an
  exact opening). Without it the sum can vanish modulo `p` on a non-binary vector
  (`tooth_zeroChal_wraps_at_pDsig`).
* Lemma 14: with one committed slack element `s`, `Σ‖w‖² + ‖s‖² ≡ E (mod p)` and the same norm
  hypothesis give `Σ‖w‖² ≤ E` over `ℤ` (`normSlack_sound`). The honest prover always has a slack:
  `greedySquares` writes `E − Σ‖w‖²` as a sum of squares by repeatedly taking the largest one, in
  at most `greedySlots` coefficients for every value below `2^64` (`greedySquares_sum`,
  `greedySquares_length_le`, `slack_complete`), so the prover never aborts.
* Lemma 15: splitting `ℤ[X]/(X^(g·m) + 1)` into `g` elements of `ℤ[X]/(X^m + 1)` by the residue of
  the coefficient index modulo `g` preserves inner products, norms and the constant coefficient of
  `a · conj b` (`ringDescent_preserves_dot`, `ringDescent_preserves_normSq`,
  `ringDescent_preserves_constCoeff_conj`); `g = 16`, `m = 64` is degree `1024`.

The `Φ₇₁` form: over `ℤ_p[X]/Φ₇₁` the trace chain of `Dsig.Crypto.Phi71LnpLiteZk`
(`binary_chain_identity`) equals `71² · Σ b(b − 1)`; `zeroChal_binary_scaled` removes a factor
coprime to `p`, and `zeroChal_binary_phi71_pDsig` is the instance at the field modulus of
`dsig-field` (`2^61 − 2^54 + 1`).
-/

set_option autoImplicit false

namespace Dsig.Crypto.CyclotomicNormSlack

/-! ## 1. Finite sums -/


open Phi71LnpLiteZk (sumTo sumTo_succ sumTo_congr sumTo_const sumTo_add sumTo_mul_left
  sumTo_succ_left sumTo_reflect sumTo_le sumTo_eq_zero_of_nonneg binTerm_nonneg
  eq_zero_of_dvd_small mul_small_zero)

private theorem splitSum (l r : Nat) (f : Nat → Int) :
    sumTo (l + r) f = sumTo l f + sumTo r (fun i => f (l + i)) := by
  induction r with
  | zero => exact (Int.add_zero _).symm
  | succ r ih => rw [← Nat.add_assoc, sumTo_succ, ih, sumTo_succ, Int.add_assoc]

private theorem sumNonneg {n : Nat} {f : Nat → Int} (h : ∀ i, i < n → 0 ≤ f i) :
    0 ≤ sumTo n f := by
  have t := sumTo_le (f := fun _ => 0) h
  rw [sumTo_const, Int.mul_zero] at t
  exact t

/-! ## 2. The ring `ℤ[X]/(X^n + 1)` -/

/-- Coefficient `i` of the antiperiodic extension of `a`: `a (i mod n)`, negated when
`i mod 2n ≥ n` (`X^n = −1`). -/
def ext (n : Nat) (a : Nat → Int) (i : Nat) : Int :=
  if i % (2 * n) < n then a (i % n) else -a (i % n)

/-- The product in `ℤ[X]/(X^n + 1)`: coefficient `k` is `Σ_{i<n} a_i · b[k − i]`, the index of
`b` read modulo `2n` through `ext`. -/
def nmul (n : Nat) (a b : Nat → Int) (k : Nat) : Int :=
  sumTo n (fun i => a i * ext n b (k + 2 * n - i))

/-- The conjugation `σ₋₁ : X ↦ X⁻¹ = −X^(n−1)`. -/
def conj (n : Nat) (a : Nat → Int) (k : Nat) : Int := ext n a (2 * n - k)

/-- `⟨a, b⟩ = Σ_{i<n} a_i b_i`. -/
def dot (n : Nat) (a b : Nat → Int) : Int := sumTo n (fun i => a i * b i)

/-- `‖a‖² = Σ_{i<n} a_i²`. -/
def normSq (n : Nat) (a : Nat → Int) : Int := dot n a a

/-- The all-ones element `Σ_{i<n} X^i`. -/
def ones : Nat → Int := fun _ => 1

/-- The monomial `X^j`. -/
def mono (j : Nat) : Nat → Int := fun i => if i = j then 1 else 0

-- Sanity of the definitions on `ℤ[X]/(X^4 + 1)`: `X · X^3 = −1`, `conj X = −X^3`,
-- `(1 + X)(1 + X^3) = X + X^3`.
#guard (List.range 4).map (nmul 4 (mono 1) (mono 3)) = [-1, 0, 0, 0]
#guard (List.range 4).map (conj 4 (mono 1)) = [0, 0, 0, -1]
#guard (List.range 4).map (nmul 4 (fun i => if i ≤ 1 then 1 else 0)
    (fun i => if i = 0 ∨ i = 3 then 1 else 0)) = [0, 1, 0, 1]


private theorem conj_zero (n : Nat) (hn : 0 < n) (a : Nat → Int) : conj n a 0 = a 0 := by
  simp [conj, ext, hn]

private theorem conj_pos (n : Nat) (a : Nat → Int) (k : Nat) (hk : k < n) (hp : 0 < k) :
    conj n a k = -a (n - k) := by
  unfold conj ext
  rw [Nat.mod_eq_of_lt (show 2*n-k < 2*n by omega), ite_eq_right (by omega),
    show 2*n-k = n-k+n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

private theorem term (n k i : Nat) (hk : k < n) (hi : i < n) (b : Nat → Int) :
    ext n b (k + 2*n - i) = if i ≤ k then b (k-i) else -b (k+n-i) := by
  unfold ext
  by_cases h : i ≤ k <;> simp only [h, ↓reduceIte]
  · rw [show k + 2*n-i = k-i + 2*n by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega), ite_eq_left (by omega),
      show k-i+2*n = k-i+n+n by omega, Nat.add_mod_right, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)]
  · rw [Nat.mod_eq_of_lt (show k+2*n-i < 2*n by omega), ite_eq_right (by omega),
      show k+2*n-i = k+n-i+n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

/-- `conj` is an involution on the coefficients `< n`. -/
theorem conj_involutive (n : Nat) (hn : 0 < n) (a : Nat → Int) (k : Nat) (hk : k < n) :
    conj n (conj n a) k = a k := by
  by_cases h : k = 0
  · subst k; rw [conj_zero _ hn, conj_zero _ hn]
  rw [conj_pos _ _ _ hk (by omega), conj_pos _ _ _ (by omega) (by omega),
    show n-(n-k) = k by omega, Int.neg_neg]

/-- The product is commutative. -/
theorem nmul_comm (n : Nat) (_hn : 0 < n) (a b : Nat → Int) (k : Nat) (hk : k < n) :
    nmul n a b k = nmul n b a k := by
  let f := fun (x y : Nat → Int) i => x i * ext n y (k + 2*n - i)
  have splitN (x y : Nat → Int) : nmul n x y k =
      sumTo (k+1) (f x y) + sumTo (n-(k+1)) (fun i => f x y (k+1+i)) := by
    rw [← splitSum, Nat.add_sub_of_le hk]; rfl
  rw [splitN, splitN]
  congr 1
  · rw [← sumTo_reflect _ (f b a)]
    apply sumTo_congr
    intro i hi
    dsimp [f]
    rw [term _ _ _ hk (by omega), term _ _ _ hk (by omega), ite_eq_left (by omega),
      ite_eq_left (by omega), show k-(k-i) = i by omega, Int.mul_comm]
  · rw [← sumTo_reflect _ (fun i => f b a (k+1+i))]
    apply sumTo_congr
    intro i hi
    dsimp [f]
    rw [term _ _ _ hk (by omega), term _ _ _ hk (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), Int.mul_neg, Int.mul_neg, Int.mul_comm]
    congr 3 <;> omega

/-- `conj` is multiplicative: it is the ring automorphism `X ↦ X⁻¹`. -/
theorem conj_nmul (n : Nat) (hn : 0 < n) (a b : Nat → Int) (k : Nat) (hk : k < n) :
    conj n (nmul n a b) k = nmul n (conj n a) (conj n b) k := by
  by_cases hz : k = 0
  · subst k
    rw [conj_zero _ hn, nmul_comm n hn a b 0 hk]
    unfold nmul
    apply sumTo_congr
    intro i hi
    rw [Nat.zero_add]
    change b i * conj n a i = conj n a i * conj n (conj n b) i
    rw [conj_involutive n hn b i hi, Int.mul_comm]
  rw [conj_pos _ _ _ hk (by omega)]
  have front (f : Nat → Int) : sumTo n f = f 0 + sumTo (n-1) (fun i => f (i+1)) := by
    rw [← sumTo_succ_left, Nat.sub_add_cancel hn]
  unfold nmul
  rw [front, front, Int.neg_add, term _ _ 0 (by omega) hn, term _ _ 0 hk hn,
    ite_eq_left (by omega), ite_eq_left (by omega), Nat.sub_zero, Nat.sub_zero,
    conj_zero _ hn, conj_pos _ _ _ hk (by omega), Int.mul_neg]
  congr 1
  rw [← Int.neg_one_mul, ← sumTo_mul_left, ← sumTo_reflect (n-1) (fun i =>
    conj n a (i+1) * ext n (conj n b) (k+2*n-(i+1)))]
  apply sumTo_congr
  intro i hi
  rw [show n-1-1-i+1 = n-(i+1) by omega, term _ _ _ (by omega) (by omega),
    term _ _ _ hk (by omega), conj_pos _ _ _ (by omega) (by omega),
    show n-(n-(i+1)) = i+1 by omega]
  by_cases h : i+1 = n-k
  · rw [ite_eq_left (by omega), ite_eq_left (by omega), show n-k-(i+1) = 0 by omega,
      show k-(n-(i+1)) = 0 by omega, conj_zero _ hn]; grind
  by_cases hl : i+1 < n-k
  · rw [ite_eq_left (by omega), ite_eq_right (by omega), conj_pos _ _ _ (by omega) (by omega),
      show n-(k+n-(n-(i+1))) = n-k-(i+1) by omega]; grind
  · rw [ite_eq_right (by omega), ite_eq_left (by omega), conj_pos _ _ _ (by omega) (by omega),
      show n-(k-(n-(i+1))) = n-k+n-(i+1) by omega]; grind

/-- Auditorus Lemma 9: the constant coefficient of `a · conj b` is `⟨a, b⟩`. -/
theorem constCoeff_mul_conj_eq_dot (n : Nat) (hn : 0 < n) (a b : Nat → Int) :
    nmul n a (conj n b) 0 = dot n a b := by
  apply sumTo_congr
  intro i hi
  rw [Nat.zero_add]
  exact congrArg (a i * ·) (conj_involutive n hn b i hi)

/-- `ψ₀(x · conj x) = ‖x‖²`. -/
theorem constCoeff_self_conj_eq_normSq (n : Nat) (hn : 0 < n) (a : Nat → Int) :
    nmul n a (conj n a) 0 = normSq n a := by
  exact constCoeff_mul_conj_eq_dot n hn a a

/-- `ψ₀(x · conj 1) = Σ_i x_i`. -/
theorem constCoeff_mul_conj_ones (n : Nat) (hn : 0 < n) (a : Nat → Int) :
    nmul n a (conj n ones) 0 = sumTo n a := by
  simpa [dot, ones] using constCoeff_mul_conj_eq_dot n hn a ones

/-- The vector form of Lemma 9, over `m` ring elements. -/
theorem constCoeff_vec_mul_conj_eq_dot (m n : Nat) (hn : 0 < n) (a b : Nat → Nat → Int) :
    sumTo m (fun r => nmul n (a r) (conj n (b r)) 0) = sumTo m (fun r => dot n (a r) (b r)) := by
  exact sumTo_congr fun r _ => constCoeff_mul_conj_eq_dot n hn _ _

/-! ## 3. Bits from one sum (Lemma 13) -/

/-- `ψ₀(⟨b, conj b − conj 1⟩)` over `m` ring elements. -/
def binResidual (m n : Nat) (b : Nat → Nat → Int) : Int :=
  sumTo m (fun r => nmul n (b r) (fun k => conj n (b r) k - conj n ones k) 0)

/-- The residual is `Σ_r Σ_i b_{r,i} (b_{r,i} − 1)`. -/
theorem binResidual_eq (m n : Nat) (hn : 0 < n) (b : Nat → Nat → Int) :
    binResidual m n b = sumTo m (fun r => sumTo n (fun i => b r i * (b r i - 1))) := by
  apply sumTo_congr
  intro r _
  let diff := fun i => b r i - ones i
  have h : (fun k => conj n (b r) k - conj n ones k) = conj n diff := by
    funext i
    unfold conj ext diff
    split <;> omega
  rw [h, constCoeff_mul_conj_eq_dot _ hn]
  rfl


private theorem square_nn (a : Int) : 0 ≤ a * a := by
  have := binTerm_nonneg a
  have := binTerm_nonneg (-a)
  grind

private theorem residual_le (x : Int) : x * (x-1) ≤ 2 * (x*x) := by
  have := binTerm_nonneg (-x)
  grind

private theorem residual_sum {m : Nat} (n : Nat) (b : Nat → Nat → Int) (p : Int)
    (hs : 2 * sumTo m (fun r => normSq n (b r)) < p)
    (hd : p ∣ sumTo m (fun r => sumTo n (fun i => b r i * (b r i - 1)))) :
    ∀ r, r < m → ∀ i, i < n → b r i = 0 ∨ b r i = 1 := by
  have lo (r : Nat) (_ : r < m) := sumNonneg (n := n) (fun i _ => binTerm_nonneg (b r i))
  have hi := sumTo_le (n := m) (fun r _ =>
    sumTo_le (n := n) (fun i _ => residual_le (b r i)))
  simp only [sumTo_mul_left] at hi
  unfold normSq dot at hs
  have h0 := sumNonneg lo
  have hz := eq_zero_of_dvd_small p _ (by omega) h0 (by omega) hd
  intro r hr i hi'
  have ht := sumTo_eq_zero_of_nonneg (fun j _ => binTerm_nonneg (b r j))
    (sumTo_eq_zero_of_nonneg lo hz r hr) i hi'
  rcases Int.mul_eq_zero.mp ht with h | h <;> omega

/-- The arithmetic core: a vector with `2‖x‖² < p` whose `Σ x(x − 1)` is divisible by `p` is
binary. -/
theorem zeroChal_binary_flat (N : Nat) (p : Int) (x : Nat → Int)
    (hshort : 2 * sumTo N (fun j => x j * x j) < p)
    (hzero : p ∣ sumTo N (fun j => x j * (x j - 1))) :
    ∀ j, j < N → x j = 0 ∨ x j = 1 := by
  have h := residual_sum (m := 1) N (fun _ => x) p
  simp only [sumTo_succ, show ∀ f, sumTo 0 f = 0 from fun _ => rfl, Int.zero_add, normSq, dot] at h
  exact h hshort hzero 0 (by decide)

/-- Auditorus Lemma 13 in `ℤ[X]/(X^n + 1)`: a short vector whose un-challenged residual vanishes
modulo `p` has every coefficient in `{0, 1}`. -/
theorem zeroChal_binary_of_short (m n : Nat) (hn : 0 < n) (p : Int) (b : Nat → Nat → Int)
    (hshort : 2 * sumTo m (fun r => normSq n (b r)) < p)
    (hzero : p ∣ binResidual m n b) :
    ∀ r, r < m → ∀ i, i < n → b r i = 0 ∨ b r i = 1 := by
  rw [binResidual_eq m n hn] at hzero
  exact residual_sum n b p hshort hzero

/-- The same with a public factor `c` coprime to `p` in front of the sum (`c = 71²` for the
trace form of `Φ₇₁`). -/
theorem zeroChal_binary_scaled (N : Nat) (p c : Int) (x : Nat → Int)
    (hcop : Int.gcd c p = 1)
    (hshort : 2 * sumTo N (fun j => x j * x j) < p)
    (hzero : p ∣ c * sumTo N (fun j => x j * (x j - 1))) :
    ∀ j, j < N → x j = 0 ∨ x j = 1 := by
  apply zeroChal_binary_flat _ _ _ hshort
  have g : Nat.Coprime p.natAbs c.natAbs := Nat.gcd_comm .. |>.trans hcop
  rw [← Int.natAbs_dvd_natAbs]
  rw [← Int.natAbs_dvd_natAbs, Int.natAbs_mul] at hzero
  exact g.dvd_of_dvd_mul_left hzero

/-- The field modulus of `dsig-field` (`fp.rs`, `P`). -/
def pDsig : Int := 2 ^ 61 - 2 ^ 54 + 1

theorem pDsig_coprime_71sq : Int.gcd (71 ^ 2) pDsig = 1 := by
  decide

/-- The `Φ₇₁` instance at the shipped modulus: `71² Σ b(b − 1) ≡ 0` and `2‖b‖² < p`. -/
theorem zeroChal_binary_phi71_pDsig (N : Nat) (x : Nat → Int)
    (hshort : 2 * sumTo N (fun j => x j * x j) < pDsig)
    (hzero : pDsig ∣ 71 ^ 2 * sumTo N (fun j => x j * (x j - 1))) :
    ∀ j, j < N → x j = 0 ∨ x j = 1 := by
  exact zeroChal_binary_scaled N pDsig _ x pDsig_coprime_71sq hshort hzero


/-- The stronger sized variant used when even the scaled residual must fit. -/
theorem phi71_scaled_short (N : Nat) (x : Nat → Int)
    (hs : 71^2 * (2 * sumTo N (fun i => x i * x i)) < pDsig)
    (hz : pDsig ∣ 71^2 * sumTo N (fun i => x i * (x i - 1))) :
    ∀ i, i < N → x i = 0 ∨ x i = 1 := by
  apply zeroChal_binary_phi71_pDsig _ _ _ hz
  unfold pDsig at *
  omega

/-- Without the norm hypothesis the conclusion fails at the shipped modulus: the constant vector
`2` of length `p` has residual `2p`. -/
#tooth tooth_zeroChal_wraps_at_pDsig :
    pDsig ∣ sumTo pDsig.toNat (fun _ => (2 : Int) * (2 - 1)) ∧ ¬((2 : Int) = 0 ∨ (2 : Int) = 1) :=
  by
  rw [sumTo_const]
  exact ⟨⟨2, by decide⟩, by decide⟩

/-- A small instance of the same failure, with the norm hypothesis false: `p = 2`, `x = (2)`. -/
#tooth tooth_zeroChal_wraps_small :
    (2 : Int) ∣ sumTo 1 (fun _ => (2 : Int) * (2 - 1)) ∧ ¬((2 : Int) = 0 ∨ (2 : Int) = 1) ∧
      ¬(2 * sumTo 1 (fun _ => (2 : Int) * 2) < 2) :=
  by decide


/-- At X = 1, reduction by Φ₇₁ changes the coefficient sum by a multiple of 71.
Consequently the difference 1 − X has no integral inverse. A bound on a folded
OuterLab71 opening alone does not justify cancelling the difference over ℤ.
FastBool supplies the column bound. LNP-Lite projects the bit vector itself. -/
#tooth tooth_one_sub_X_nonunit :
    ¬ ∃ y : Nat → Int, ∀ i, i < 70 →
      Phi71LnpLiteZk.mulPhi71 (fun j => mono 0 j - mono 1 j) y i = mono 0 i := by
  let x := fun j => mono 0 j - mono 1 j
  rintro ⟨y, hy⟩
  have hx : sumTo 70 x = 0 := by
    unfold x mono
    rw [Phi71LnpLiteZk.sumTo_sub, Phi71LnpLiteZk.sumTo_ite_eq, Phi71LnpLiteZk.sumTo_ite_eq]
    decide
  let z := Phi71LnpLiteZk.cycFull (Phi71LnpLiteZk.ext x) (Phi71LnpLiteZk.ext y)
  have h : sumTo 70 (fun i => z i - z 70) = sumTo 70 (mono 0) := sumTo_congr hy
  unfold mono at h
  rw [Phi71LnpLiteZk.sumTo_sub, sumTo_const, Phi71LnpLiteZk.sumTo_ite_eq,
    ite_eq_left (by decide)] at h
  have tot : sumTo 71 z = 0 := by
    unfold z
    rw [Phi71LnpLiteZk.cycFull_total, Phi71LnpLiteZk.sumTo_ext, hx, Int.zero_mul]
  rw [sumTo_succ] at tot
  omega

/-! ## 4. Norm budgets with one slack element (Lemma 14) -/

/-- Auditorus Lemma 14. `w` is a list of `m` ring elements, `s` the slack. If the integer
`Σ‖w‖² + ‖s‖²` is below `p` and the constant coefficient of `Σ w · conj w + s · conj s` is `E`
modulo `p` with `0 ≤ E < p`, then `Σ‖w‖² + ‖s‖² = E` over `ℤ`, so `Σ‖w‖² ≤ E`. -/
theorem normSlack_sound (m n : Nat) (hn : 0 < n) (p E : Int) (w : Nat → Nat → Int) (s : Nat → Int)
    (hE0 : 0 ≤ E) (hEp : E < p)
    (hshort : sumTo m (fun r => normSq n (w r)) + normSq n s < p)
    (hcong : p ∣ sumTo m (fun r => nmul n (w r) (conj n (w r)) 0) + nmul n s (conj n s) 0 - E) :
    sumTo m (fun r => normSq n (w r)) + normSq n s = E ∧
      sumTo m (fun r => normSq n (w r)) ≤ E := by
  rw [constCoeff_vec_mul_conj_eq_dot _ _ hn, constCoeff_self_conj_eq_normSq _ hn] at hcong
  have nn (a : Nat → Int) : 0 ≤ normSq n a :=
    sumNonneg (n := n) (fun i _ => square_nn (a i))
  have h1 := nn s
  have h2 := sumNonneg (n := m) (fun r _ => nn (w r))
  change p ∣ sumTo m (fun r => normSq n (w r)) + normSq n s - E at hcong
  obtain ⟨d, hd⟩ := hcong
  have := mul_small_zero p d (by omega) (by omega) (by omega)
  rw [this, Int.mul_zero] at hd
  omega

/-- Without the norm hypothesis the budget is not enforced: `p = 5`, one coefficient `w = 3`
(`‖w‖² = 9 ≡ 4`), no slack, `E = 4`. -/
#tooth tooth_normSlack_wraps_small :
    (5 : Int) ∣ (3 : Int) * 3 + 0 - 4 ∧ ¬((3 : Int) * 3 ≤ 4) :=
  by decide

/-- The roots of the greedy decomposition of `n` into squares, largest first:
`n = a₁² + a₂² + …` with `a₁ = ⌊√n⌋` and the rest the decomposition of `n − a₁²`. -/
def greedySquares (n : Nat) : List Nat :=
  if h : n = 0 then [] else
    have : n - Nat.sqrt n * Nat.sqrt n < n := by
      have ht := Nat.lt_succ_sqrt n
      have hp : 0 < Nat.sqrt n := by
        apply Nat.pos_of_ne_zero
        intro he
        rw [show Nat.sqrt n = 0 by omega] at ht
        omega
      exact Nat.sub_lt (by omega) (Nat.mul_pos hp hp)
    Nat.sqrt n :: greedySquares (n - Nat.sqrt n * Nat.sqrt n)
termination_by n

#guard greedySquares 0 = []
#guard greedySquares 7 = [2, 1, 1, 1]
#guard greedySquares 12 = [3, 1, 1, 1]
#guard greedySquares (2 ^ 64 - 1) = [4294967295, 92681, 408, 19, 2]
#guard (greedySquares 13053767).length = 8

/-- The squares add up. -/
theorem greedySquares_sum (n : Nat) :
    ((greedySquares n).map (fun a => a * a)).sum = n := by
  induction n using greedySquares.induct with
  | case1 => rw [greedySquares, dite_eq_left rfl]; rfl
  | case2 n h _ ih =>
    rw [greedySquares, dite_eq_right h, List.map_cons, List.sum_cons, ih]
    exact Nat.add_sub_of_le (Nat.sqrt_le n)

/-- Coefficient slots that hold the greedy decomposition of every value below `2^64`. -/
def greedySlots : Nat := 9


-- If t is the first deficit not covered by k slots, the next threshold is
-- ceil(t/2)^2 + t. Smaller roots leave at most twice the root.
private def limit : Nat → Nat
  | 0 => 1
  | k+1 => let r := (limit k + 1) / 2; r*r + limit k

private theorem length_limit (k n : Nat) (h : n < limit k) :
    (greedySquares n).length ≤ k := by
  induction k generalizing n with
  | zero =>
    rw [limit] at h
    rw [show n = 0 by omega, greedySquares, dite_eq_left rfl]
    exact Nat.le_refl _
  | succ k ih =>
    rw [greedySquares]
    split
    · simp
    rw [List.length_cons]
    apply Nat.succ_le_succ
    apply ih
    simp only [limit] at h
    by_cases hr : (limit k+1)/2 ≤ Nat.sqrt n
    · have := Nat.mul_le_mul hr hr
      have hp : 0 < limit k := by
        by_cases ht : limit k = 0
        · simp [ht] at h
        omega
      omega
    · have ht := Nat.lt_succ_sqrt n
      simp only [Nat.succ_mul, Nat.mul_succ] at ht
      omega

/-- Every value below `2^64` takes at most `greedySlots` squares. -/
theorem greedySquares_length_le (n : Nat) (h : n < 2 ^ 64) :
    (greedySquares n).length ≤ greedySlots := by
  exact length_limit greedySlots n (Nat.lt_of_lt_of_le h (by decide))

/-- The slack element of a deficit `D`: its coefficients are the greedy roots. -/
def slackOf (D : Nat) (i : Nat) : Int := ((greedySquares D).getD i 0 : Nat)


private theorem padded_sum (xs : List Nat) (n : Nat) (h : xs.length ≤ n) :
    normSq n (fun i => (xs.getD i 0 : Int)) = (((xs.map (fun x => x*x)).sum : Nat) : Int) := by
  induction xs generalizing n with
  | nil =>
    unfold normSq dot
    simp [List.getD, sumTo_const]
  | cons x xs ih =>
    cases n with
    | zero => simp at h
    | succ n =>
      simp only [List.length_cons, Nat.succ_le_succ_iff] at h
      specialize ih n h
      unfold normSq dot at *
      rw [sumTo_succ_left]
      simpa [List.getD] using congrArg (fun a : Int => (x : Int)*x+a) ih

/-- The slack of `D` has norm exactly `D` in any ring with at least `greedySlots` coefficients. -/
theorem slackOf_normSq (n D : Nat) (hslots : greedySlots ≤ n) (hD : D < 2 ^ 64) :
    normSq n (slackOf D) = (D : Int) := by
  unfold slackOf
  rw [padded_sum _ _ (Nat.le_trans (greedySquares_length_le D hD) hslots), greedySquares_sum]

/-- Completeness of the budget check with no abort: whenever the honest norm is within the
budget `E < 2^64`, `slackOf (E − Σ‖w‖²)` meets the equation of `normSlack_sound` over `ℤ`. -/
theorem slack_complete (m n : Nat) (hn : 0 < n) (hslots : greedySlots ≤ n) (E : Nat)
    (hE : E < 2 ^ 64) (w : Nat → Nat → Int)
    (hle : sumTo m (fun r => normSq n (w r)) ≤ (E : Int)) :
    let s := slackOf ((E : Int) - sumTo m (fun r => normSq n (w r))).toNat
    sumTo m (fun r => nmul n (w r) (conj n (w r)) 0) + nmul n s (conj n s) 0 = (E : Int) := by
  have h0 : 0 ≤ sumTo m (fun r => normSq n (w r)) :=
    sumNonneg fun r _ => sumNonneg fun i _ => square_nn (w r i)
  dsimp only
  rw [constCoeff_vec_mul_conj_eq_dot _ _ hn, constCoeff_self_conj_eq_normSq _ hn,
    slackOf_normSq _ _ hslots (by omega)]
  unfold normSq at *
  omega

/-- An exhaustive search for `n = a² + b² + c² + d²` with `a ≥ b ≥ c ≥ d`. -/
def fourSq? (n : Nat) : Option (Nat × Nat × Nat × Nat) :=
  let r := Nat.sqrt n
  (List.range (r + 1)).reverse.findSome? fun a =>
    (List.range (a + 1)).reverse.findSome? fun b =>
      (List.range (b + 1)).reverse.findSome? fun c =>
        let rest := n - a * a - b * b - c * c
        let d := Nat.sqrt rest
        if a * a + b * b + c * c + d * d = n ∧ d ≤ c then some (a, b, c, d) else none

#guard fourSq? 7 = some (2, 1, 1, 1)
#guard fourSq? 310 = some (17, 4, 2, 1)
#guard (List.range 2000).all fun n => (fourSq? n).isSome

/-- What the search returns is a four-square decomposition. -/
theorem fourSq?_sound (n a b c d : Nat) (h : fourSq? n = some (a, b, c, d)) :
    a * a + b * b + c * c + d * d = n := by
  unfold fourSq? at h
  obtain ⟨x, _, h⟩ := List.exists_of_findSome?_eq_some h
  obtain ⟨y, _, h⟩ := List.exists_of_findSome?_eq_some h
  obtain ⟨z, _, h⟩ := List.exists_of_findSome?_eq_some h
  dsimp only at h
  split at h <;> grind

/-! ## 5. Descent to a smaller ring (Lemma 15) -/

/-- The `j`-th coefficient of `a ∈ ℤ[X]/(X^(g·m) + 1)` over `ℤ[X^g] ≅ ℤ[W]/(W^m + 1)`: the
coefficients of `a` whose index is `j` modulo `g`. -/
def descend (g : Nat) (a : Nat → Int) (j : Nat) : Nat → Int := fun k => a (j + g * k)

/-- Regrouping a sum of length `g · m` by the residue of the index modulo `g`. -/
theorem sumTo_mul_split (g m : Nat) (f : Nat → Int) :
    sumTo (g * m) f = sumTo g (fun j => sumTo m (fun k => f (j + g * k))) := by
  rw [Phi71LnpLiteZk.sumTo_swap]
  induction m with
  | zero => simp [Phi71LnpLiteZk.sumTo]
  | succ m ih =>
    rw [Nat.mul_succ, splitSum, ih, sumTo_succ]
    exact congrArg (_ + ·) (sumTo_congr fun i _ => by rw [Nat.add_comm])

theorem ringDescent_preserves_dot (g m : Nat) (a b : Nat → Int) :
    dot (g * m) a b = sumTo g (fun j => dot m (descend g a j) (descend g b j)) := by
  exact sumTo_mul_split g m (fun i => a i * b i)

theorem ringDescent_preserves_normSq (g m : Nat) (a : Nat → Int) :
    normSq (g * m) a = sumTo g (fun j => normSq m (descend g a j)) := by
  exact ringDescent_preserves_dot _ _ a a

/-- Auditorus Lemma 15: the constant coefficient of `a · conj b` in the large ring is the sum of
the constant coefficients of `a_j · conj b_j` in the small one. -/
theorem ringDescent_preserves_constCoeff_conj (g m : Nat) (hg : 0 < g) (hm : 0 < m)
    (a b : Nat → Int) :
    nmul (g * m) a (conj (g * m) b) 0 =
      sumTo g (fun j => nmul m (descend g a j) (conj m (descend g b j)) 0) := by
  rw [constCoeff_mul_conj_eq_dot _ (Nat.mul_pos hg hm), ringDescent_preserves_dot]
  exact sumTo_congr fun j _ => (constCoeff_mul_conj_eq_dot _ hm _ _).symm

/-- The bit residual descends: a bit check over degree `g · m` is the bit check over the `g · M`
descended elements of degree `m`. -/
theorem ringDescent_preserves_binResidual (M g m : Nat) (hg : 0 < g) (hm : 0 < m)
    (b : Nat → Nat → Int) :
    binResidual M (g * m) b =
      sumTo M (fun r => binResidual g m (fun j => descend g (b r) j)) := by
  rw [binResidual_eq _ _ (Nat.mul_pos hg hm)]
  apply sumTo_congr
  intro r _
  rw [binResidual_eq _ _ hm, sumTo_mul_split]
  rfl

/-- Degree `1024` over sixteen elements of degree `64`. -/
theorem ringDescent_1024_to_64 (a b : Nat → Int) :
    nmul 1024 a (conj 1024 b) 0 =
        sumTo 16 (fun j => nmul 64 (descend 16 a j) (conj 64 (descend 16 b j)) 0) ∧
      normSq 1024 a = sumTo 16 (fun j => normSq 64 (descend 16 a j)) := by
  exact ⟨ringDescent_preserves_constCoeff_conj 16 64 (by decide) (by decide) a b,
    ringDescent_preserves_normSq 16 64 a⟩

#assert_std_axioms conj_involutive nmul_comm conj_nmul constCoeff_mul_conj_eq_dot
#assert_std_axioms constCoeff_self_conj_eq_normSq constCoeff_mul_conj_ones constCoeff_vec_mul_conj_eq_dot
#assert_std_axioms binResidual_eq zeroChal_binary_flat zeroChal_binary_of_short zeroChal_binary_scaled
#assert_std_axioms pDsig_coprime_71sq zeroChal_binary_phi71_pDsig phi71_scaled_short
#assert_std_axioms tooth_zeroChal_wraps_at_pDsig tooth_zeroChal_wraps_small tooth_one_sub_X_nonunit
#assert_std_axioms normSlack_sound tooth_normSlack_wraps_small greedySquares_sum greedySquares_length_le
#assert_std_axioms slackOf_normSq slack_complete fourSq?_sound sumTo_mul_split ringDescent_preserves_dot
#assert_std_axioms ringDescent_preserves_normSq ringDescent_preserves_constCoeff_conj
#assert_std_axioms ringDescent_preserves_binResidual ringDescent_1024_to_64

end Dsig.Crypto.CyclotomicNormSlack
