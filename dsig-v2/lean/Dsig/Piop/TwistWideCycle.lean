/-
# `Dsig.Piop.TwistWideCycle` — the second Twist sum-check with one-hot digits

* `mle_digitProd`, `mle_indTab`: **the product rule**.  A table that is a product of one factor
  per digit, factor `i` reading only digit `i` of the address, has as extension the product of
  the factors' extensions at the digits' coordinates.  For the address indicator built from the
  committed digit columns this is `wa~(x, j) = Π_i wa_i~(x_i, j)`.
* `mle_vtW`, `cycle_cube`: `Val` built from the committed write columns, at a field point, is
  `Init~(x) + Σ_j Π_i wa_i~(x_i, j) · inc(j) · LT~(j, y)`.
* `secondTerms`: the summand of the cycle sum-check of `notes/twist.md` section 4.2 step 3,

      wa~(x, j) · inc(j) · LT~(j, y) + Σ_A z_A · eq(r', j) · A~(rho_i, j) · A~(sigma_i, j),

  with its flags (`secondTerms_valid`), degree `max(d + 2, 3)` (`secondTerms_deg`), cube sum
  (`secondTerms_cubeSum`) and value on the extensions (`secondTerms_evalMle`).
* `digClaim`: the digit claim `assemble_claims` emits, on the committed one-hot table for a wide
  digit and on the address bit column for a one-bit digit; `digClaim_iff` identifies it with the
  claim on the digit table `digTab`.
-/
import Dsig.Piop.TwistWideZeroCheck

namespace Dsig.Piop.Twist

set_option autoImplicit false
set_option linter.unusedSectionVars false

open CommRingOps LawfulCommRing

namespace Wide

/-! ## 1. The product rule -/

section Product

variable {R : Type} [LawfulCommRing R]

theorem dig_cons_zero (c : Nat) (cs : List Nat) (k : Nat) : dig (c :: cs) 0 k = k % 2 ^ c := by
  simp [dig, off, wd]

theorem wd_cons_succ (c : Nat) (cs : List Nat) (i : Nat) : wd (c :: cs) (i + 1) = wd cs i := by
  simp [wd]

theorem dig_cons_succ (c : Nat) (cs : List Nat) (i k : Nat) :
    dig (c :: cs) (i + 1) k = dig cs i (k / 2 ^ c) := by
  unfold dig
  rw [off_cons_succ, Nat.pow_add, ← Nat.div_div_eq_div_mul, wd_cons_succ]

theorem digPt_cons_zero (c : Nat) (cs : List Nat) (x : List R) : digPt (c :: cs) 0 x = x.take c := by
  simp [digPt, seg, off, wd]

theorem digPt_cons_succ (c : Nat) (cs : List Nat) (i : Nat) (x : List R) :
    digPt (c :: cs) (i + 1) x = digPt cs i (x.drop c) := by
  unfold digPt seg
  rw [off_cons_succ, wd_cons_succ, List.drop_drop]

/-- **The product rule.**  A product of digit factors, factor `i` reading digit `i` of the
address, has as extension the product of the factors' extensions at the digits' coordinates. -/
theorem mle_digitProd : ∀ (cs : List Nat) (G : Nat → Nat → R) (x : List R), x.length = cs.sum →
    mle (fun k => prodTo (fun i => G i (dig cs i k)) cs.length) x
      = prodTo (fun i => mle (G i) (digPt cs i x)) cs.length
  | [], _, x, _ => mle_const one x
  | c :: cs, G, x, hx => by
    have hxl : x.length = c + cs.sum := by rw [hx, List.sum_cons]
    have htl : (x.take c).length = c := by rw [List.length_take]; omega
    have hdl : (x.drop c).length = cs.sum := by rw [List.length_drop]; omega
    have inner : ∀ hi, mle (fun lo => prodTo (fun i => G i (dig (c :: cs) i
          (lo + 2 ^ (x.take c).length * hi))) (cs.length + 1)) (x.take c)
        = mul (mle (G 0) (x.take c)) (prodTo (fun b => G (b + 1) (dig cs b hi)) cs.length) := by
      intro hi
      rw [← mle_scale_right]
      apply mle_congr
      intro lo hlo
      rw [htl] at hlo ⊢
      rw [prodTo_succ_left, dig_cons_zero, mod_low _ _ _ hlo]
      congr 1
      apply prodTo_congr
      intro b _
      rw [dig_cons_succ, div_low _ _ _ hlo]
    show mle (fun k => prodTo (fun i => G i (dig (c :: cs) i k)) (cs.length + 1)) x
      = prodTo (fun i => mle (G i) (digPt (c :: cs) i x)) (cs.length + 1)
    conv => lhs; rw [← List.take_append_drop c x, mle_append]
    rw [show (fun hi => mle (fun lo => prodTo (fun i => G i (dig (c :: cs) i
          (lo + 2 ^ (x.take c).length * hi))) (cs.length + 1)) (x.take c))
        = fun hi => mul (mle (G 0) (x.take c)) (prodTo (fun b => G (b + 1) (dig cs b hi)) cs.length)
        from funext inner,
      mle_scale, mle_digitProd cs (fun b => G (b + 1)) (x.drop c) hdl, prodTo_succ_left,
      digPt_cons_zero]
    congr 1
    apply prodTo_congr
    intro b _
    rw [digPt_cons_succ]

/-- **`wa~(x, j) = Π_i wa_i~(x_i, j)`** for the address indicator built from the digit tables. -/
theorem mle_indTab (cs : List Nat) (a : Nat → Nat) (A : Nat → Nat → R) (x : List R)
    (hx : x.length = cs.sum) (j : Nat) :
    mle (fun k => indTab cs a A (k + 2 ^ cs.sum * j)) x
      = prodTo (fun i => colAt cs i (digTab cs a A i) (digPt cs i x) j) cs.length := by
  have h : ∀ k, k < 2 ^ x.length → indTab cs a A (k + 2 ^ cs.sum * j)
      = prodTo (fun i => (fun i m => digTab cs a A i (m + 2 ^ wd cs i * j)) i (dig cs i k))
          cs.length := by
    intro k hk
    rw [hx] at hk
    unfold indTab digits
    rw [prodAt_range]
    apply prodTo_congr
    intro i _
    show digTab cs a A i (dig cs i (k + 2 ^ cs.sum * j)
        + 2 ^ wd cs i * ((k + 2 ^ cs.sum * j) / 2 ^ cs.sum)) = _
    rw [dig_low _ _ _ _ hk, div_low _ _ _ hk]
  rw [mle_congr x h]
  exact mle_digitProd cs (fun i m => digTab cs a A i (m + 2 ^ wd cs i * j)) x hx

end Product

/-! ## 2. `Val` from the columns at field points -/

section ValPoint

variable {R : Type} [LawfulCommRing R]

theorem sumTo_lt_ind (f : Nat → R) (h N : Nat) (hh : h ≤ N) :
    sumTo f h = sumTo (fun j => mul (f j) (bitVal (decide (j < h)))) N := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hh
  rw [sumTo_add_len, sumTo_eq_zero k (fun l _ => by
    rw [decide_eq_false (by omega)]; exact LawfulCommRing.mul_zero _), add_zero]
  exact sumTo_congr h (fun j hj => by rw [decide_eq_true hj]; exact (mul_one _).symm)

theorem sub_add_cancel_left (a b : R) : sub (add a b) a = b := by
  rw [add_comm, sub_eq_add_neg, add_assoc, add_right_neg, add_zero]

/-- **`Val` from the committed write columns at a field point.** -/
theorem mle_vtW (κ τ : Nat) (init W inc : Nat → R) (x y : List R) (hx : x.length = κ)
    (hy : y.length = τ) :
    mle (vtW κ init W inc) (x ++ y)
      = add (mle init x) (sumTo (fun j' => mul (mle (fun k => W (k + 2 ^ κ * j')) x)
          (mul (inc j') (ltPoints ((bitsOf τ j').map bitVal) y))) (2 ^ τ)) := by
  rw [mle_append]
  have inner : ∀ hi, hi < 2 ^ y.length →
      mle (fun lo => vtW κ init W inc (lo + 2 ^ x.length * hi)) x
        = add (mle init x) (sumTo (fun j' => mul (mle (fun k => W (k + 2 ^ κ * j')) x)
            (mul (inc j') (bitVal (decide (j' < hi))))) (2 ^ τ)) := by
    intro hi hhi
    rw [hy] at hhi
    have hpt : ∀ lo, lo < 2 ^ x.length → vtW κ init W inc (lo + 2 ^ x.length * hi)
        = add (init lo) (sumTo (fun j' => mul (W (lo + 2 ^ κ * j'))
            (mul (inc j') (bitVal (decide (j' < hi))))) (2 ^ τ)) := by
      intro lo hlo
      rw [hx] at hlo ⊢
      unfold vtW
      rw [mod_low _ _ _ hlo, div_low _ _ _ hlo, sumTo_lt_ind _ hi (2 ^ τ) (Nat.le_of_lt hhi)]
      congr 1
      apply sumTo_congr
      intro j' _
      rw [mul_assoc]
    rw [mle_congr x hpt, mle_add, mle_sumTo (fun j' lo => mul (W (lo + 2 ^ κ * j'))
      (mul (inc j') (bitVal (decide (j' < hi))))) x]
    congr 1
    apply sumTo_congr
    intro j' _
    rw [mle_scale_right]
  rw [mle_congr y inner, mle_add, mle_const,
    mle_sumTo (fun j' hi => mul (mle (fun k => W (k + 2 ^ κ * j')) x)
      (mul (inc j') (bitVal (decide (j' < hi))))) y]
  congr 1
  apply sumTo_congr
  intro j' hj'
  rw [mle_scale, mle_scale, mle_ltBool j' y (by rw [hy]; exact hj'), hy]

/-- The write digit tables at the address point `x`, as tables on the cycle variables. -/
def cycWs (cs : List Nat) (C : Cols R) (x : List R) : List (Nat → R) :=
  (List.range cs.length).map (fun i => colAt cs i (digTab cs C.wa C.WA i) (digPt cs i x))

/-- **The cycle part of the second sum-check sums to `Val~(x, y) - Init~(x)`.** -/
theorem cycle_cube (cs : List Nat) (τ : Nat) (init : Nat → R) (C : Cols R) (inc : Nat → R)
    (x y : List R) (hx : x.length = cs.sum) (hy : y.length = τ) :
    sumTo (fun j' => mul (mul (prodTabs (cycWs cs C x) j') (inc j'))
        (ltPoints ((bitsOf τ j').map bitVal) y)) (2 ^ τ)
      = sub (mle (vtW cs.sum init (indTab cs C.wa C.WA) inc) (x ++ y)) (mle init x) := by
  rw [mle_vtW cs.sum τ init _ inc x y hx hy, sub_add_cancel_left]
  apply sumTo_congr
  intro j' _
  unfold cycWs
  rw [prodTabs_range, mle_indTab cs C.wa C.WA x hx j', mul_assoc]

end ValPoint

/-! ## 3. The summand of the second sum-check -/

section Second

variable {R : Type} [LawfulCommRing R]

/-- `z · eq(r', j) · A(j) · B(j)` on the cycle variables. -/
def orthTerm (rp : List R) (z : R) (A B : Nat → R) : Term R :=
  (z, [Factor.full (eqTab rp), Factor.full A, Factor.full B])

/-- One-hot column `p`'s table at the digit coordinates of `pt`, on the cycle variables. -/
def colPt (cs : List Nat) (C : Cols R) (p : Nat) (pt : List R) : Nat → R :=
  colAt cs (wcol cs p).2 (colT cs C p) (digPt cs (wcol cs p).2 pt)

/-- **The summand of the second sum-check**: `wa~(x, j) inc(j) lt(j)` plus, per one-hot column,
`z_A eq(r', j) A~(rho_i, j) A~(sigma_i, j)`. -/
def secondTerms (cs : List Nat) (rp rho sigma x : List R) (z : Nat → R) (C : Cols R)
    (lt inc : Nat → R) : List (Term R) :=
  cycleTerms lt inc (cycWs cs C x)
    ++ wideAll (fun p => [orthTerm rp (z p) (colPt cs C p rho) (colPt cs C p sigma)]) (nwide cs)

theorem secondTerms_valid (cs : List Nat) (rp rho sigma x : List R) (z : Nat → R) (C : Cols R)
    (lt inc : Nat → R) : TermsValid (secondTerms cs rp rho sigma x z C lt inc) := by
  intro t ht f hf
  rcases List.mem_append.mp ht with ht | ht
  · exact cycleTerms_valid _ _ _ t ht f hf
  · obtain ⟨p, _, hp⟩ := mem_wideAll _ _ t ht
    rcases List.mem_singleton.mp hp with rfl
    simp only [orthTerm, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl <;> exact Factor.full_valid _

theorem secondTerms_deg (cs : List Nat) (rp rho sigma x : List R) (z : Nat → R) (C : Cols R)
    (lt inc : Nat → R) :
    ∀ t, t ∈ secondTerms cs rp rho sigma x z C lt inc → ∀ i, termDeg t i ≤ max (cs.length + 2) 3 := by
  intro t ht i
  rcases List.mem_append.mp ht with ht | ht
  · have h := cycleTerms_deg lt inc (cycWs cs C x) t ht i
    rw [show (cycWs cs C x).length = cs.length by simp [cycWs]] at h
    exact Nat.le_trans h (Nat.le_max_left _ _)
  · obtain ⟨p, _, hp⟩ := mem_wideAll _ _ t ht
    rcases List.mem_singleton.mp hp with rfl
    exact Nat.le_trans (List.length_filter_le _ _) (Nat.le_max_right _ _)

theorem cubeSum_orthTerm (rp : List R) (z : R) (A B : Nat → R) :
    cubeSum [orthTerm rp z A B] rp.length = mul z (mle (fun j => mul (A j) (B j)) rp) := by
  rw [cubeSum_single, ← sum_eq_mul_eq_mle, sumTo_mul_left]
  congr 1
  apply sumTo_congr
  intro j _
  show mul (eqTab rp j) (mul (A j) (mul (B j) one)) = _
  rw [mul_one]

/-- **The cube sum of the second sum-check.** -/
theorem secondTerms_cubeSum (cs : List Nat) (rp rho sigma x : List R) (z : Nat → R) (C : Cols R)
    (lt inc : Nat → R) :
    cubeSum (secondTerms cs rp rho sigma x z C lt inc) rp.length
      = add (sumTo (fun j => mul (mul (prodTabs (cycWs cs C x) j) (inc j)) (lt j)) (2 ^ rp.length))
          (sumTo (fun p => mul (z p) (mle (fun j => mul (colPt cs C p rho j) (colPt cs C p sigma j)) rp))
            (nwide cs)) := by
  unfold secondTerms
  rw [cubeSum_append, cubeSum_wideAll]
  congr 1
  · exact sumTo_congr _ (fun j _ => cycleTerms_eval lt inc _ j)
  · exact sumTo_congr _ (fun p _ => cubeSum_orthTerm rp _ _ _)

theorem mle_colAt (cs : List Nat) (i : Nat) (T : Nat → R) (pt r : List R) (hpt : pt.length = wd cs i) :
    mle (colAt cs i T pt) r = mle T (pt ++ r) := by
  unfold colAt
  rw [mle_append, hpt]

/-- **The value of the second sum-check's summand on the extensions** at `r2`:
`Π_i wa_i~(x_i, r2) · inc~(r2) · lt~(r2) + eq(r', r2) · Σ_A z_A A~(rho_i, r2) A~(sigma_i, r2)`. -/
theorem secondTerms_evalMle (cs : List Nat) (rp rho sigma x : List R) (z : Nat → R) (C : Cols R)
    (lt inc : Nat → R) (r2 : List R) (hx : x.length = cs.sum) (hrho : rho.length = cs.sum)
    (hsig : sigma.length = cs.sum) (hr : rp.length = r2.length) :
    evalMle (secondTerms cs rp rho sigma x z C lt inc) r2
      = add (mul (mul (prodTo (fun i => mle (digTab cs C.wa C.WA i) (digPt cs i x ++ r2)) cs.length)
            (mle inc r2)) (mle lt r2))
          (mul (eqPoints rp r2) (sumTo (fun p => mul (mul (z p)
              (mle (colT cs C p) (digPt cs (wcol cs p).2 rho ++ r2)))
              (mle (colT cs C p) (digPt cs (wcol cs p).2 sigma ++ r2))) (nwide cs))) := by
  unfold secondTerms
  rw [evalMle_append, cycleTerms_evalMle, evalMle_wideAll]
  congr 1
  · congr 2
    unfold cycWs
    rw [prodMles_range]
    exact prodTo_congr _ (fun i _ => mle_colAt cs i _ _ r2 (digPt_length cs i x hx))
  · rw [← sumTo_mul_left]
    apply sumTo_congr
    intro p _
    rw [evalMle_single]
    show mul (z p) (mul (mle (eqTab rp) r2) (mul (mle (colPt cs C p rho) r2)
      (mul (mle (colPt cs C p sigma) r2) one))) = _
    unfold colPt
    rw [mul_one, mle_eqTab rp r2 hr, mle_colAt cs _ _ _ r2 (digPt_length cs _ rho hrho),
      mle_colAt cs _ _ _ r2 (digPt_length cs _ sigma hsig), mul_left_comm' (z p), ← mul_assoc (z p)]

end Second

/-! ## 4. The digit claims -/

section DigClaim

variable {R : Type} [LawfulCommRing R]

/-- **The digit claim of `assemble_claims`** for digit `i` of address column `(a, A)` at
`(x_i, y)` with value `v`: on the address bit column, `eq(x_b, a_b~(y)) = v`, for a one-bit
digit; on the committed one-hot table, `A_i~(x_i, y) = v`, for a wider digit. -/
def digClaim (cs : List Nat) (a : Nat → Nat) (A : Nat → Nat → R) (i : Nat) (x y : List R) (v : R) :
    Prop :=
  if wd cs i = 1 then eqBit (x.getD (off cs i) zero) (mle (bitCol a (off cs i)) y) = v
  else mle (A i) (digPt cs i x ++ y) = v

theorem digPt_getD (cs : List Nat) (i : Nat) (x : List R) (t : Nat) (ht : t < wd cs i) :
    (digPt cs i x).getD t zero = x.getD (off cs i + t) zero := by
  unfold digPt seg
  simp only [List.getD_eq_getElem?_getD, List.getElem?_take, ite_eq_left ht, List.getElem?_drop]

theorem digClaim_iff (cs : List Nat) (a : Nat → Nat) (A : Nat → Nat → R) (i : Nat) (x y : List R)
    (v : R) (hx : x.length = cs.sum) :
    digClaim cs a A i x y v ↔ mle (digTab cs a A i) (digPt cs i x ++ y) = v := by
  unfold digClaim digTab
  by_cases h1 : wd cs i = 1
  · rw [ite_eq_left h1, ite_eq_left h1]
    have hl : (digPt cs i x).length = 1 := by rw [digPt_length cs i x hx, h1]
    have e : mle (fun q => eqBit (bitVal (q.testBit 0)) (bitCol a (off cs i) (q / 2)))
        (digPt cs i x ++ y) = eqBit (x.getD (off cs i) zero) (mle (bitCol a (off cs i)) y) := by
      rw [mle_append, hl]
      have inner : ∀ hi, mle (fun lo => eqBit (bitVal ((lo + 2 ^ 1 * hi).testBit 0))
            (bitCol a (off cs i) ((lo + 2 ^ 1 * hi) / 2))) (digPt cs i x)
          = eqBit (x.getD (off cs i) zero) (bitCol a (off cs i) hi) := by
        intro hi
        rw [mle_congr (digPt cs i x) (w := fun lo => eqBit (bitVal (lo.testBit 0))
          (bitCol a (off cs i) hi)) (fun lo hlo => by
            rw [hl] at hlo
            rw [testBit_low 1 lo hi 0 hlo (by decide), show (lo + 2 ^ 1 * hi) / 2 = hi by omega]),
          mle_eqBit_bit _ 0 (by rw [hl]; decide), digPt_getD cs i x 0 (by omega), Nat.add_zero]
      rw [mle_congr y (w := fun hi => eqBit (x.getD (off cs i) zero) (bitCol a (off cs i) hi))
        (fun hi _ => inner hi), mle_eqBit_col]
    rw [e]
  · rw [ite_eq_right h1, ite_eq_right h1]

end DigClaim

end Wide

end Dsig.Piop.Twist
