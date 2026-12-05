/-
# `Dsig.Piop.TwistWideDefects` — the one-hot defects at random points

* `linComb_catL`, `linComb_range`: a linear combination over a list built from blocks is the sum
  of the blocks' combinations against the matching segments of the scalars;
* `mle_oTab`: the extension of the (O) defect table of a one-hot column at `(r', rho, sigma)` is
  `Σ_j eq(r', j) (A~(rho_i, j) A~(sigma_i, j) - Σ_m eq(rho_i, m) eq(sigma_i, m) A(m, j))`, the
  prover's orthogonality value `L_A` minus the first sum-check's `q` term: the step from
  `orth_lhs` to `O~ = 0`;
* `mle_padHigh`: a table on the cycle variables, padded with ignored high variables;
* `digTab_onehot`, `indTab_onehot`: when every one-hot digit vector is a unit vector and (L)
  ties it to the address bits, every digit table is the indicator of the address digit and the
  address indicator `Π_i a_i(k_i, j)` is `[k = a j]`.
-/
import Dsig.Piop.TwistWideTerms

namespace Dsig.Piop.Twist

set_option autoImplicit false
set_option linter.unusedSectionVars false

open CommRingOps LawfulCommRing

namespace Wide

/-! ## 1. Linear combinations over blocks -/

section Lin

variable {R : Type} [LawfulIntegralDomain R]

theorem linComb_nil_right (a₀ : R) : ∀ as : List R, linComb a₀ as [] = a₀
  | [] => rfl
  | _ :: _ => rfl

theorem linComb_add (a₀ : R) : ∀ (as gs : List R), linComb a₀ as gs = add a₀ (linComb zero as gs)
  | [], _ => (add_zero _).symm
  | _ :: _, [] => (add_zero _).symm
  | a :: as, g :: gs => by
    show linComb (add a₀ (mul g a)) as gs = add a₀ (linComb (add zero (mul g a)) as gs)
    rw [linComb_add (add a₀ (mul g a)) as gs, linComb_add (add zero (mul g a)) as gs, zero_add,
      add_assoc]

theorem linComb_append (a₀ : R) : ∀ (l₁ l₂ gs : List R),
    linComb a₀ (l₁ ++ l₂) gs = linComb (linComb a₀ l₁ (gs.take l₁.length)) l₂ (gs.drop l₁.length)
  | [], _, _ => rfl
  | _ :: _, l₂, [] => by
    show a₀ = linComb (linComb a₀ _ []) l₂ []
    rw [linComb_nil_right, linComb_nil_right]
  | a :: l₁, l₂, g :: gs => linComb_append (add a₀ (mul g a)) l₁ l₂ gs

theorem linComb_take (a₀ : R) : ∀ (as gs : List R), linComb a₀ as gs = linComb a₀ as (gs.take as.length)
  | [], _ => rfl
  | _ :: _, [] => rfl
  | a :: as, g :: gs => linComb_take (add a₀ (mul g a)) as gs

/-- `f 0 ++ ... ++ f (n - 1)`. -/
def catL (f : Nat → List R) : Nat → List R
  | 0 => []
  | n + 1 => catL f n ++ f n

/-- Start of block `n`. -/
def blkOff (len : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => blkOff len n + len n

theorem catL_length (f : Nat → List R) (len : Nat → Nat) (h : ∀ p, (f p).length = len p) :
    ∀ n, (catL f n).length = blkOff len n
  | 0 => rfl
  | n + 1 => by rw [catL, List.length_append, catL_length f len h n, h]; rfl

theorem blkOff_mono (len : Nat → Nat) (p : Nat) : ∀ n, blkOff len p ≤ blkOff len (p + n)
  | 0 => Nat.le_refl _
  | n + 1 => Nat.le_trans (blkOff_mono len p n) (Nat.le_add_right _ _)

theorem blkOff_end_le (len : Nat → Nat) (p n : Nat) (h : p < n) :
    blkOff len p + len p ≤ blkOff len n := by
  have := blkOff_mono len (p + 1) (n - (p + 1))
  rw [show p + 1 + (n - (p + 1)) = n by omega] at this
  exact this

theorem seg_take {α : Type} (l : List α) (ℓ o k : Nat) (h : o + k ≤ ℓ) :
    seg (l.take ℓ) o k = seg l o k := by
  unfold seg
  rw [List.drop_take, List.take_take]
  congr 1
  omega

theorem linComb_catL (f : Nat → List R) (len : Nat → Nat) (h : ∀ p, (f p).length = len p)
    (gs : List R) : ∀ n,
    linComb zero (catL f n) gs = sumTo (fun p => linComb zero (f p) (seg gs (blkOff len p) (len p))) n
  | 0 => by cases gs <;> rfl
  | n + 1 => by
    rw [catL, linComb_append, linComb_add, catL_length f len h, linComb_catL f len h _ n]
    show _ = add (sumTo _ n) _
    congr 1
    · apply sumTo_congr
      intro p hp
      rw [seg_take gs _ _ _ (blkOff_end_le len p n hp)]
    · rw [linComb_take, h]
      rfl

theorem linComb_single (g a : R) (gs : List R) :
    linComb zero [a] (g :: gs) = mul g a := by
  show add zero (mul g a) = mul g a
  rw [zero_add]

theorem linComb_range (f : Nat → R) : ∀ (w : Nat) (gs : List R),
    linComb zero ((List.range w).map f) gs = sumTo (fun t => mul (gs.getD t zero) (f t)) w
  | 0, _ => rfl
  | w + 1, gs => by
    rw [List.range_succ, List.map_append, linComb_append, linComb_add, List.length_map,
      List.length_range, linComb_range f w]
    show _ = add (sumTo _ w) _
    congr 1
    · apply sumTo_congr
      intro t ht
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take,
        ite_eq_left ht]
    · rw [List.map_singleton]
      rcases hd : gs.drop w with _ | ⟨g, gs'⟩
      · show linComb zero [f w] [] = mul (gs.getD w zero) (f w)
        rw [linComb_nil_right, List.getD_eq_getElem?_getD,
          show gs[w]? = none from by
            rw [List.getElem?_eq_none_iff]
            have := congrArg List.length hd
            rw [List.length_drop] at this
            simp at this
            omega]
        exact (LawfulCommRing.zero_mul _).symm
      · show linComb zero [f w] (g :: gs') = mul (gs.getD w zero) (f w)
        rw [linComb_single]
        congr 1
        have := congrArg (fun l => l.getD 0 zero) hd
        simp only [List.getD_eq_getElem?_getD, List.getElem?_drop, Nat.add_zero] at this
        rw [List.getD_eq_getElem?_getD, this]
        rfl

end Lin

/-! ## 2. Padded tables and the (O) defect at field points -/

section ODefect

variable {R : Type} [LawfulCommRing R]

/-- A table on the low `tau` variables, ignoring the high ones. -/
theorem mle_padHigh (f : Nat → R) (rp rest : List R) :
    mle (fun idx => f (idx % 2 ^ rp.length)) (rp ++ rest) = mle f rp := by
  rw [mle_append]
  have h : ∀ hi, mle (fun lo => f ((lo + 2 ^ rp.length * hi) % 2 ^ rp.length)) rp = mle f rp :=
    fun hi => mle_congr rp (fun lo hlo => by rw [mod_low _ _ _ hlo])
  simp only [h]
  exact mle_const _ _

/-- The extension of the indicator of `y`. -/
theorem mle_ind (rs : List R) (y : Nat) (hy : y < 2 ^ rs.length) :
    mle (fun x => (bitVal (decide (x = y)) : R)) rs = eqTab rs y := by
  rw [← sum_eq_mul_eq_mle]
  rw [sumTo_congr _ (fun x _ => mul_comm (eqTab rs x) (bitVal (decide (x = y))))]
  exact sumTo_ind_mul (eqTab rs) y _ hy

/-- The (O) defect of column `T` of digit `i`, `T(x, j) T(y, j) - [x = y] T(y, j)`, as a table
on `tau + 2 kappa` variables: the cycle `j` low, then `rho`, then `sigma`. -/
def oTab (cs : List Nat) (τ i : Nat) (T : Nat → R) (idx : Nat) : R :=
  sub (mul (T (dig cs i ((idx / 2 ^ τ) % 2 ^ cs.sum) + 2 ^ wd cs i * (idx % 2 ^ τ)))
      (T (dig cs i (idx / 2 ^ τ / 2 ^ cs.sum) + 2 ^ wd cs i * (idx % 2 ^ τ))))
    (mul (bitVal (decide (dig cs i ((idx / 2 ^ τ) % 2 ^ cs.sum) = dig cs i (idx / 2 ^ τ / 2 ^ cs.sum))))
      (T (dig cs i (idx / 2 ^ τ / 2 ^ cs.sum) + 2 ^ wd cs i * (idx % 2 ^ τ))))

/-- The column's extension in its digit variables at cycle `j`. -/
def colAt (cs : List Nat) (i : Nat) (T : Nat → R) (x : List R) (j : Nat) : R :=
  mle (fun m => T (m + 2 ^ wd cs i * j)) x

/-- **The (O) defect at `(r', rho, sigma)`** is the prover's orthogonality value minus the first
sum-check's `q` term. -/
theorem mle_oTab (cs : List Nat) (i : Nat) (T : Nat → R) (rp rho sigma : List R)
    (hrho : rho.length = cs.sum) (hsig : sigma.length = cs.sum) :
    mle (oTab cs rp.length i T) (rp ++ (rho ++ sigma))
      = mle (fun j => sub (mul (colAt cs i T (digPt cs i rho) j) (colAt cs i T (digPt cs i sigma) j))
          (qW cs i T (digPt cs i rho) (digPt cs i sigma) j)) rp := by
  rw [mle_append, mle_swap (fun u j => oTab cs rp.length i T (j + 2 ^ rp.length * u))]
  apply mle_congr
  intro j hj
  have hρl := digPt_length cs i rho hrho
  have hσl := digPt_length cs i sigma hsig
  -- the summand as a function of `(dig rho, dig sigma)`
  let Ob : Nat → Nat → R := fun x y => sub (mul (T (x + 2 ^ wd cs i * j)) (T (y + 2 ^ wd cs i * j)))
    (mul (bitVal (decide (x = y))) (T (y + 2 ^ wd cs i * j)))
  have e1 : ∀ u, oTab cs rp.length i T (j + 2 ^ rp.length * u)
      = Ob (dig cs i (u % 2 ^ cs.sum)) (dig cs i (u / 2 ^ cs.sum)) := by
    intro u
    unfold oTab
    rw [div_low _ _ _ hj, mod_low _ _ _ hj]
  simp only [e1]
  rw [mle_append, hrho]
  have e2 : ∀ hi, mle (fun lo => Ob (dig cs i ((lo + 2 ^ cs.sum * hi) % 2 ^ cs.sum))
        (dig cs i ((lo + 2 ^ cs.sum * hi) / 2 ^ cs.sum))) rho
      = mle (fun x => Ob x (dig cs i hi)) (digPt cs i rho) := by
    intro hi
    refine (mle_congr rho (w := fun lo => Ob (dig cs i lo) (dig cs i hi)) (fun lo hlo => ?_)).trans
      (mle_dig cs i (fun x => Ob x (dig cs i hi)) rho hrho)
    rw [hrho] at hlo
    show Ob _ _ = Ob _ _
    rw [mod_low _ _ _ hlo, div_low _ _ _ hlo]
  simp only [e2]
  rw [mle_dig cs i (fun y => mle (fun x => Ob x y) (digPt cs i rho)) sigma hsig]
  have e3 : ∀ y, y < 2 ^ (digPt cs i sigma).length → mle (fun x => Ob x y) (digPt cs i rho)
      = sub (mul (colAt cs i T (digPt cs i rho) j) (T (y + 2 ^ wd cs i * j)))
          (mul (eqTab (digPt cs i rho) y) (T (y + 2 ^ wd cs i * j))) := by
    intro y hy
    rw [hσl, ← hρl] at hy
    show mle (fun x => sub (mul (T (x + 2 ^ wd cs i * j)) (T (y + 2 ^ wd cs i * j)))
      (mul (bitVal (decide (x = y))) (T (y + 2 ^ wd cs i * j)))) (digPt cs i rho) = _
    rw [mle_sub, mle_scale_right, mle_scale_right, mle_ind _ y hy]
    rfl
  rw [mle_congr _ e3, mle_sub, mle_scale, ← sum_eq_mul_eq_mle (digPt cs i sigma)
    (fun y => mul (eqTab (digPt cs i rho) y) (T (y + 2 ^ wd cs i * j))), hσl]
  unfold colAt qW
  congr 1
  apply sumTo_congr
  intro m _
  rw [mul_left_comm' (eqTab (digPt cs i sigma) m), ← mul_assoc]

end ODefect

/-! ## 3. Unit vectors tied to the address bits -/

section Onehot

variable {R : Type} [LawfulIntegralDomain R]

theorem bitVal_inj {p q : Bool} (h : (bitVal p : R) = bitVal q) : p = q := by
  have hne := (LawfulIntegralDomain.zero_ne_one : (zero : R) ≠ one)
  cases p <;> cases q
  · rfl
  · exact absurd h hne
  · exact absurd h.symm hne
  · rfl

theorem unit_bitVal (A : Nat → R) (N k₀ : Nat) (hA : ∀ m, m < N → A m = if m = k₀ then one else zero) :
    ∀ m, m < N → A m = bitVal (decide (m = k₀)) := by
  intro m hm
  rw [hA m hm]
  by_cases h : m = k₀
  · rw [ite_eq_left h, decide_eq_true h]; rfl
  · rw [ite_eq_right h, decide_eq_false h]; rfl

/-- **A one-hot digit vector that is a unit vector and satisfies (L) selects the address digit.** -/
theorem wide_onehot (cs : List Nat) (i : Nat) (T : Nat → R) (a j : Nat)
    (hunit : IsUnitVector (fun m => T (m + 2 ^ wd cs i * j)) (2 ^ wd cs i))
    (hlink : ∀ t, t < wd cs i → bitVal (a.testBit (off cs i + t)) = lW cs i T t j) :
    ∀ m, m < 2 ^ wd cs i → T (m + 2 ^ wd cs i * j) = bitVal (decide (m = dig cs i a)) := by
  obtain ⟨k₀, hk₀, hA⟩ := hunit
  have hA' := unit_bitVal _ _ _ hA
  have hbits : ∀ t, t < wd cs i → a.testBit (off cs i + t) = k₀.testBit t := by
    intro t ht
    apply bitVal_inj (R := R)
    rw [hlink t ht]
    unfold lW
    rw [sumTo_congr _ (fun m hm => by rw [hA' m hm, mul_comm])]
    exact sumTo_ind_mul (fun m => bitVal (m.testBit t)) k₀ _ hk₀
  have hk : k₀ = dig cs i a := by
    apply Nat.eq_of_testBit_eq
    intro t
    by_cases ht : t < wd cs i
    · rw [testBit_dig cs i a t ht, hbits t ht]
    · have hp : 2 ^ wd cs i ≤ 2 ^ t := Nat.pow_le_pow_right (by decide) (by omega)
      rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hk₀ hp),
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (dig_lt cs i a) hp)]
  intro m hm
  rw [hA' m hm, hk]

/-- A one-bit digit's table is the indicator of the address bit. -/
theorem onebit_onehot (cs : List Nat) (i : Nat) (a : Nat → Nat) (A : Nat → Nat → R)
    (hw : wd cs i = 1) (j m : Nat) (hm : m < 2 ^ wd cs i) :
    digTab cs a A i (m + 2 ^ wd cs i * j) = bitVal (decide (m = dig cs i (a j))) := by
  unfold digTab
  rw [ite_eq_left hw]
  rw [hw] at hm ⊢
  rw [show (m + 2 ^ 1 * j) / 2 = j by omega]
  show eqBit (bitVal ((m + 2 ^ 1 * j).testBit 0) : R) (bitVal ((a j).testBit (off cs i))) = _
  rw [eqBit_bitVal]
  congr 1
  have e1 : (m + 2 ^ 1 * j).testBit 0 = decide (m = 1) := by
    rw [Nat.testBit_zero]
    congr 1
    apply propext
    omega
  have e2 : (a j).testBit (off cs i) = decide ((a j / 2 ^ off cs i) % 2 = 1) := by
    rw [← Nat.zero_add (off cs i), ← Nat.testBit_div_two_pow, Nat.testBit_zero, Nat.zero_add]
  rw [e1, e2]
  unfold dig
  rw [hw]
  have hd : (a j / 2 ^ off cs i) % 2 ^ 1 < 2 := Nat.mod_lt _ (by decide)
  rw [show (2 : Nat) ^ 1 = 2 from rfl] at hd ⊢
  rcases (show m = 0 ∨ m = 1 by omega) with rfl | rfl <;>
    rcases (show (a j / 2 ^ off cs i) % 2 = 0 ∨ (a j / 2 ^ off cs i) % 2 = 1 by omega) with h | h <;>
    simp [h]

/-- **The address indicator is `[k = a j]`** when every digit table is its digit's indicator. -/
theorem indTab_onehot (cs : List Nat) (a : Nat → Nat) (A : Nat → Nat → R) (j k : Nat)
    (hdig : ∀ i, i < cs.length → ∀ m, m < 2 ^ wd cs i →
      digTab cs a A i (m + 2 ^ wd cs i * j) = bitVal (decide (m = dig cs i (a j))))
    (hk : k < 2 ^ cs.sum) (ha : a j < 2 ^ cs.sum) :
    indTab cs a A (k + 2 ^ cs.sum * j) = bitVal (decide (k = a j)) := by
  unfold indTab digits
  rw [prodAt_range]
  rw [prodTo_congr _ (fun i hi => by
    show digTab cs a A i (dig cs i (k + 2 ^ cs.sum * j) + 2 ^ wd cs i * ((k + 2 ^ cs.sum * j) / 2 ^ cs.sum)) = _
    rw [dig_low _ _ _ _ hk, div_low _ _ _ hk, hdig i hi _ (dig_lt cs i k)]),
    prodTo_bitVal]
  congr 1
  apply decide_eq_decide.mpr
  constructor
  · intro h
    apply Nat.eq_of_testBit_eq
    intro b
    by_cases hb : b < cs.sum
    · obtain ⟨i, hi, hd⟩ := inDig_exists cs b hb
      have hr := (inDig_iff cs i b).mp hd
      have e := of_decide_eq_true (h i hi)
      have := congrArg (fun n => n.testBit (b - off cs i)) e
      rw [testBit_dig cs i k _ (by omega), testBit_dig cs i (a j) _ (by omega),
        show off cs i + (b - off cs i) = b by omega] at this
      exact this
    · have hp : 2 ^ cs.sum ≤ 2 ^ b := Nat.pow_le_pow_right (by decide) (by omega)
      rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hk hp),
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le ha hp)]
  · intro h i _
    rw [h]
    exact decide_eq_true rfl

end Onehot

/-! ## 4. `Val` from the columns -/

section ValCols

variable {R : Type} [LawfulCommRing R]

/-- `Val(k, j) = Init(k) + Σ_{j' < j} wa(k, j') inc(j')` with the address indicator `W` built from
the committed digit columns, on the index `k + 2^kappa j`. -/
def vtW (κ : Nat) (init W inc : Nat → R) (idx : Nat) : R :=
  add (init (idx % 2 ^ κ)) (sumTo (fun j' => mul (W (idx % 2 ^ κ + 2 ^ κ * j')) (inc j')) (idx / 2 ^ κ))

/-- With the true address indicator, the column-built `Val` is the memory semantics' `val`. -/
theorem vtW_eq_val (κ : Nat) (init W inc : Nat → R) (tr : Nat → Cycle R) (k : Nat) (hk : k < 2 ^ κ)
    (T : Nat) (hW : ∀ j', j' < T → W (k + 2 ^ κ * j') = bitVal (decide (k = (tr j').wa))) :
    ∀ j, j ≤ T → vtW κ init W inc (k + 2 ^ κ * j) = val init tr inc k j
  | 0, _ => by
    unfold vtW
    rw [mod_low _ _ _ hk, div_low _ _ _ hk]
    show add (init k) zero = init k
    rw [add_zero]
  | j + 1, hj => by
    have ih := vtW_eq_val κ init W inc tr k hk T hW j (by omega)
    unfold vtW at ih ⊢
    rw [mod_low _ _ _ hk, div_low _ _ _ hk] at ih ⊢
    show add (init k) (add (sumTo _ j) (mul (W (k + 2 ^ κ * j)) (inc j)))
      = add (val init tr inc k j) (if (tr j).wa = k then inc j else zero)
    rw [← add_assoc, ih, hW j (by omega)]
    by_cases h : (tr j).wa = k
    · rw [ite_eq_left h, decide_eq_true h.symm]
      show add _ (mul one (inc j)) = _
      rw [one_mul]
    · rw [ite_eq_right h, decide_eq_false (fun e => h e.symm)]
      show add _ (mul zero (inc j)) = _
      rw [LawfulCommRing.zero_mul]

end ValCols

end Wide

end Dsig.Piop.Twist
