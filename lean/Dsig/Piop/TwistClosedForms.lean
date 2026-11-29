/-
# `Dsig.Piop.TwistClosedForms` — the verifier's `eq` and less-than closed forms

`crates/dsig-twist/src/sumcheck.rs` evaluates two polynomials itself:

* `eq_points(a, b) = Π_i eq(a_i, b_i)`.  Here `eq(a, b) = a b + (1 - a)(1 - b)` in any
  characteristic; the Rust uses `1 + a + b`, which is the same polynomial when `1 + 1 = 0`
  (that specialisation is not proved here).
* `lt_points(x, y)`, folding `lt' = (1 - a) b + eq(a, b) lt` from the low variable up.

Proved:

1. `mle_eqTab`: `eqPoints a b` is the multilinear extension of the table `eqTab a` at `b`, the
   table for which `sum_eq_mul_eq_mle` holds.
2. `ltPoints_bits`: on Boolean arguments `ltPoints` is the indicator of `j' < j`.
3. `mle_ltTab`: for any `y`, `ltPoints rs y` is the multilinear extension in the first argument
   of the table `j' ↦ ltPoints (bits j') y`.
4. `twist_cycle_sumcheck_sound_lt`: the cycle sum-check with that table, whose final check is
   the verifier's `product(wa_evals2) * inc_eval2 * lt_points(r2, r_cycle)`.
5. `cycle_sum_eq_val_sub_init`: at a Boolean `r_cycle = bits j` and the indicator of a Boolean
   address `k`, the sum that sum-check proves is `val k j - init k`.
-/
import Dsig.Piop.TwistCycle
import Dsig.Piop.TwistZeroCheck

namespace Dsig.Piop.Twist

set_option autoImplicit false

open CommRingOps LawfulCommRing

section ClosedForms

variable {R : Type} [LawfulCommRing R]

/-! ## 1. `eq` -/

/-- `eq(a, b) = a b + (1 - a)(1 - b)`. -/
def eqBit (a b : R) : R := add (mul a b) (mul (sub one a) (sub one b))

/-- `eq_points(a, b) = Π_i eq(a_i, b_i)`. -/
def eqPoints : List R → List R → R
  | a :: as, b :: bs => mul (eqBit a b) (eqPoints as bs)
  | _, _ => one

theorem sub_add_swap (x y z : R) : add (sub x y) z = add x (sub z y) := by
  rw [sub_eq_add_neg, sub_eq_add_neg, add_assoc, add_comm (neg y) z]

theorem add_sub_add_left (c x y : R) : sub (add c x) (add c y) = sub x y := by
  rw [← add_sub_sub_comm, LawfulCommRing.sub_self, zero_add]

theorem mul_left_comm' (a b c : R) : mul a (mul b c) = mul b (mul a c) := by
  rw [← mul_assoc, mul_comm a b, mul_assoc]

theorem eq_fold_bit (r y e : R) :
    add (mul (sub one r) e) (mul y (sub (mul r e) (mul (sub one r) e)))
      = mul (eqBit r y) e := by
  unfold eqBit
  rw [right_distrib, LawfulCommRing.mul_sub (sub one r) one y, mul_one,
    LawfulCommRing.sub_mul (sub one r), LawfulCommRing.mul_sub y, mul_left_comm' y r e,
    ← mul_assoc r y e, mul_left_comm' y (sub one r) e, ← mul_assoc (sub one r) y e,
    ← sub_add_swap, add_comm]

theorem foldLow_scale (c : R) (v : Nat → R) (r : R) :
    foldLow (fun j => mul c (v j)) r = fun j => mul c (foldLow v r j) := by
  funext j
  show add (mul c (v (2 * j))) (mul r (sub (mul c (v (2 * j + 1))) (mul c (v (2 * j)))))
    = mul c (add (v (2 * j)) (mul r (sub (v (2 * j + 1)) (v (2 * j)))))
  rw [left_distrib, ← LawfulCommRing.mul_sub, mul_left_comm' r c]

theorem foldAll_scale (c : R) : ∀ (rs : List R) (v : Nat → R),
    foldAll (fun j => mul c (v j)) rs = fun j => mul c (foldAll v rs j)
  | [], _ => rfl
  | r :: rs, v => by
    show foldAll (foldLow (fun j => mul c (v j)) r) rs = _
    rw [foldLow_scale, foldAll_scale c rs (foldLow v r)]
    rfl

theorem mle_scale (c : R) (v : Nat → R) (rs : List R) :
    mle (fun j => mul c (v j)) rs = mul c (mle v rs) :=
  congrFun (foldAll_scale c rs v) 0

theorem foldLow_eqTab (a : R) (as : List R) (b : R) :
    foldLow (eqTab (a :: as)) b = fun j => mul (eqBit a b) (eqTab as j) := by
  funext j
  have e0 : ¬ (2 * j) % 2 = 1 := by omega
  have e1 : (2 * j + 1) % 2 = 1 := by omega
  have d0 : (2 * j) / 2 = j := by omega
  have d1 : (2 * j + 1) / 2 = j := by omega
  show add (mul (if (2 * j) % 2 = 1 then a else sub one a) (eqTab as ((2 * j) / 2)))
      (mul b (sub (mul (if (2 * j + 1) % 2 = 1 then a else sub one a) (eqTab as ((2 * j + 1) / 2)))
        (mul (if (2 * j) % 2 = 1 then a else sub one a) (eqTab as ((2 * j) / 2)))))
    = mul (eqBit a b) (eqTab as j)
  rw [d0, d1, ite_eq_right e0, ite_eq_left e1]
  exact eq_fold_bit a b (eqTab as j)

/-- **`eq_points(a, b)` is the multilinear extension of the `eq(a, ·)` table at `b`.** -/
theorem mle_eqTab : ∀ (as bs : List R), as.length = bs.length →
    mle (eqTab as) bs = eqPoints as bs
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | a :: as, b :: bs, h => by
    show mle (foldLow (eqTab (a :: as)) b) bs = mul (eqBit a b) (eqPoints as bs)
    rw [foldLow_eqTab, mle_scale, mle_eqTab as bs (by simpa using h)]

/-- On a Boolean second argument `eq_points` reads the `eq` table. -/
theorem eqPoints_bits (as : List R) (bs : List Bool) (h : as.length = bs.length) :
    eqPoints as (bs.map bitVal) = eqTab as (bitIndex bs) := by
  rw [← mle_eqTab as _ (by simpa using h), mle_bits]

/-! ## 2. Less-than -/

/-- One step of the Rust fold: `(1 - a) b + eq(a, b) lt`. -/
def ltStep (lt a b : R) : R := add (mul (sub one a) b) (mul (eqBit a b) lt)

def ltAcc : R → List R → List R → R
  | lt, a :: as, b :: bs => ltAcc (ltStep lt a b) as bs
  | lt, _, _ => lt

/-- `lt_points(x, y)`. -/
def ltPoints (x y : List R) : R := ltAcc zero x y

set_option linter.unusedSimpArgs false in
theorem ltStep_bits (c x y : Bool) :
    ltStep (bitVal c : R) (bitVal x) (bitVal y) = bitVal ((!x && y) || ((x == y) && c)) := by
  cases c <;> cases x <;> cases y <;>
    simp [ltStep, eqBit, bitVal, LawfulCommRing.mul_zero, LawfulCommRing.zero_mul,
      LawfulCommRing.mul_one, LawfulCommRing.one_mul, LawfulCommRing.add_zero,
      LawfulCommRing.zero_add, LawfulCommRing.sub_zero, LawfulCommRing.sub_self]

theorem ltAcc_bits : ∀ (xs ys : List Bool) (c : Bool), xs.length = ys.length →
    ltAcc (bitVal c : R) (xs.map bitVal) (ys.map bitVal)
      = bitVal (decide (bitIndex xs < bitIndex ys ∨ (bitIndex xs = bitIndex ys ∧ c = true)))
  | [], [], c, _ => by cases c <;> rfl
  | [], _ :: _, _, h => by simp at h
  | _ :: _, [], _, h => by simp at h
  | x :: xs, y :: ys, c, h => by
    show ltAcc (ltStep (bitVal c) (bitVal x) (bitVal y)) (xs.map bitVal) (ys.map bitVal) = _
    rw [ltStep_bits, ltAcc_bits xs ys _ (by simpa using h)]
    congr 1
    apply decide_eq_decide.mpr
    simp only [bitIndex]
    cases c <;> cases x <;> cases y <;> simp <;> omega

/-- **On Boolean arguments `lt_points` is the indicator of `<`** (little-endian bits). -/
theorem ltPoints_bits (xs ys : List Bool) (h : xs.length = ys.length) :
    ltPoints (xs.map bitVal : List R) (ys.map bitVal)
      = bitVal (decide (bitIndex xs < bitIndex ys)) := by
  have := ltAcc_bits (R := R) xs ys false h
  have e : (bitVal false : R) = zero := rfl
  rw [e] at this
  unfold ltPoints
  rw [this]
  congr 1
  apply decide_eq_decide.mpr
  simp

theorem affine_step (c e A B r : R) :
    add c (mul e (add A (mul r (sub B A))))
      = add (add c (mul e A)) (mul r (sub (add c (mul e B)) (add c (mul e A)))) := by
  rw [add_sub_add_left, left_distrib, mul_left_comm' e r, LawfulCommRing.mul_sub, add_assoc]

theorem ltStep_affine_acc (A B r a b : R) :
    ltStep (add A (mul r (sub B A))) a b
      = add (ltStep A a b) (mul r (sub (ltStep B a b) (ltStep A a b))) :=
  affine_step _ _ A B r

theorem ltAcc_affine : ∀ (as bs : List R) (A B r : R),
    ltAcc (add A (mul r (sub B A))) as bs
      = add (ltAcc A as bs) (mul r (sub (ltAcc B as bs) (ltAcc A as bs)))
  | [], _, _, _, _ => rfl
  | _ :: _, [], _, _, _ => rfl
  | a :: as, b :: bs, A, B, r => by
    show ltAcc (ltStep (add A (mul r (sub B A))) a b) as bs = _
    rw [ltStep_affine_acc, ltAcc_affine as bs]
    rfl

theorem affine_sum (p₀ p₁ e₀ e₁ lt r : R) :
    add (add p₀ (mul r (sub p₁ p₀))) (mul (add e₀ (mul r (sub e₁ e₀))) lt)
      = add (add p₀ (mul e₀ lt))
          (mul r (sub (add p₁ (mul e₁ lt)) (add p₀ (mul e₀ lt)))) := by
  rw [right_distrib, mul_assoc r, LawfulCommRing.sub_mul, add_add_add_comm, ← left_distrib,
    add_sub_sub_comm]

theorem eqBit_affine (r b : R) :
    eqBit r b = add (eqBit zero b) (mul r (sub (eqBit one b) (eqBit zero b))) := by
  have h0 : eqBit zero b = sub one b := by
    unfold eqBit
    rw [LawfulCommRing.zero_mul, LawfulCommRing.sub_zero, one_mul, zero_add]
  have h1 : eqBit one b = b := by
    unfold eqBit
    rw [one_mul, LawfulCommRing.sub_self, LawfulCommRing.zero_mul, add_zero]
  rw [h0, h1]
  unfold eqBit
  generalize sub one b = w
  have hw : mul (sub one r) w = sub w (mul r w) := by rw [LawfulCommRing.sub_mul, one_mul]
  rw [hw, add_comm, sub_add_swap, LawfulCommRing.mul_sub r b w]

theorem ltStep_affine_bit (lt r b : R) :
    ltStep lt r b
      = add (ltStep lt zero b) (mul r (sub (ltStep lt one b) (ltStep lt zero b))) := by
  have hp : mul (sub one r) b = add (mul (sub one zero) b)
      (mul r (sub (mul (sub one one) b) (mul (sub one zero) b))) := by
    rw [LawfulCommRing.sub_zero, one_mul, LawfulCommRing.sub_self, LawfulCommRing.zero_mul,
      LawfulCommRing.zero_sub, LawfulCommRing.mul_neg, ← sub_eq_add_neg,
      LawfulCommRing.sub_mul, one_mul]
  unfold ltStep
  rw [hp, eqBit_affine r b, affine_sum]

/-- The little-endian bits of `j` on `n` positions. -/
def bitsOf : Nat → Nat → List Bool
  | 0, _ => []
  | n + 1, j => (j % 2 == 1) :: bitsOf n (j / 2)

theorem bitsOf_length : ∀ (n j : Nat), (bitsOf n j).length = n
  | 0, _ => rfl
  | n + 1, j => by simp [bitsOf, bitsOf_length n]

theorem bitIndex_bitsOf : ∀ (n j : Nat), j < 2 ^ n → bitIndex (bitsOf n j) = j
  | 0, j, h => by
    simp at h
    simp [bitsOf, bitIndex, h]
  | n + 1, j, h => by
    have hlt : j / 2 < 2 ^ n := by
      have : 2 ^ (n + 1) = 2 ^ n * 2 := by rw [Nat.pow_succ]
      omega
    show (if (j % 2 == 1) = true then 1 else 0) + 2 * bitIndex (bitsOf n (j / 2)) = j
    rw [bitIndex_bitsOf n (j / 2) hlt]
    rcases Nat.mod_two_eq_zero_or_one j with h0 | h1
    · simp [h0]; omega
    · simp [h1]; omega

theorem foldLow_ltTab (n : Nat) (acc y r : R) (ys : List R) :
    foldLow (fun j' => ltAcc acc ((bitsOf (n + 1) j').map bitVal) (y :: ys)) r
      = fun j => ltAcc (ltStep acc r y) ((bitsOf n j).map bitVal) ys := by
  funext j
  have b0 : bitsOf (n + 1) (2 * j) = false :: bitsOf n j := by
    have h1 : (2 * j) % 2 = 0 := by omega
    have h2 : (2 * j) / 2 = j := by omega
    simp [bitsOf, h1, h2]
  have b1 : bitsOf (n + 1) (2 * j + 1) = true :: bitsOf n j := by
    have h1 : (2 * j + 1) % 2 = 1 := by omega
    have h2 : (2 * j + 1) / 2 = j := by omega
    simp [bitsOf, h1, h2]
  show add (ltAcc acc ((bitsOf (n + 1) (2 * j)).map bitVal) (y :: ys))
      (mul r (sub (ltAcc acc ((bitsOf (n + 1) (2 * j + 1)).map bitVal) (y :: ys))
        (ltAcc acc ((bitsOf (n + 1) (2 * j)).map bitVal) (y :: ys))))
    = ltAcc (ltStep acc r y) ((bitsOf n j).map bitVal) ys
  rw [b0, b1, ltStep_affine_bit acc r y, ltAcc_affine]
  rfl

theorem mle_ltAccTab : ∀ (rs ys : List R) (acc : R), rs.length = ys.length →
    mle (fun j' => ltAcc acc ((bitsOf rs.length j').map bitVal) ys) rs = ltAcc acc rs ys
  | [], [], _, _ => rfl
  | [], _ :: _, _, h => by simp at h
  | _ :: _, [], _, h => by simp at h
  | r :: rs, y :: ys, acc, h => by
    show mle (foldLow (fun j' => ltAcc acc ((bitsOf (rs.length + 1) j').map bitVal) (y :: ys)) r) rs
      = ltAcc (ltStep acc r y) rs ys
    rw [foldLow_ltTab, mle_ltAccTab rs ys _ (by simpa using h)]

/-- **`lt_points(rs, y)` is the multilinear extension, in its first argument, of the table
`j' ↦ lt_points(bits j', y)`**, for an arbitrary second argument `y`. -/
theorem mle_ltTab (rs ys : List R) (h : rs.length = ys.length) :
    mle (fun j' => ltPoints ((bitsOf rs.length j').map bitVal) ys) rs = ltPoints rs ys :=
  mle_ltAccTab rs ys zero h

/-! ## 3. What the cycle sum-check proves at a Boolean point -/

/-- For a Boolean cycle `j` and the indicator table of a Boolean address `k`, the sum of the
cycle sum-check, with the verifier's own `lt_points`, is `val k j - init k`. -/
theorem cycle_sum_eq_val_sub_init (init : Nat → R) (tr : Nat → Cycle R) (inc : Nat → R)
    (tau k j : Nat) (hj : j < 2 ^ tau) :
    sumTo (fun j' => mul (mul (prodTabs [fun i => if (tr i).wa = k then (one : R) else zero] j')
        (inc j')) (ltPoints ((bitsOf tau j').map bitVal) ((bitsOf tau j).map bitVal))) (2 ^ tau)
      = sub (val init tr inc k j) (init k) := by
  have hval := val_eq_valOrd_lt init tr inc (2 ^ tau) k j (Nat.le_of_lt hj)
  unfold valOrd at hval
  have hsum : sumTo (fun j' => mul (mul (prodTabs [fun i => if (tr i).wa = k then (one : R) else zero] j')
        (inc j')) (ltPoints ((bitsOf tau j').map bitVal) ((bitsOf tau j).map bitVal))) (2 ^ tau)
      = sumTo (fun j' => if decide (j' < j) = true ∧ (tr j').wa = k then inc j' else zero)
          (2 ^ tau) := by
    apply sumTo_congr
    intro j' hj'
    rw [ltPoints_bits _ _ (by rw [bitsOf_length, bitsOf_length]), bitIndex_bitsOf tau j' hj',
      bitIndex_bitsOf tau j hj]
    show mul (mul (mul (if (tr j').wa = k then (one : R) else zero) one) (inc j'))
      (bitVal (decide (j' < j))) = _
    by_cases hw : (tr j').wa = k <;> by_cases hlt : j' < j <;>
      simp [hw, hlt, bitVal, LawfulCommRing.mul_zero, LawfulCommRing.zero_mul,
        LawfulCommRing.mul_one, LawfulCommRing.one_mul]
  rw [hsum, hval]
  apply add_right_cancel (c := init k)
  rw [sub_add_cancel, add_comm]

end ClosedForms

/-! ## 4. The cycle sum-check with the verifier's `lt_points` -/

section CycleLt

variable {R : Type} [LawfulIntegralDomain R] [DecidableEq R]

/-- **The Twist cycle sum-check without wide digits, with the verifier's final check.**  With
the less-than table taken at the verifier's `r_cycle`, the final check is
`product(wa_evals2) * inc_eval2 * lt_points(r2, r_cycle)`, where the first two are the
extensions of the digit tables and of `inc` at `r2`. -/
theorem twist_cycle_sumcheck_sound_lt (S : List R) (hS : S.Nodup) (tau : Nat)
    (rcycle : List R) (hrc : rcycle.length = tau)
    (inc : Nat → R) (ws : List (Nat → R)) (P : List R → UniPoly R) (claim : R)
    (hfalse : claim ≠ sumTo (fun j' => mul (mul (prodTabs ws j') (inc j'))
        (ltPoints ((bitsOf tau j').map bitVal) rcycle)) (2 ^ tau)) :
    ((tuples S tau).filter (fun r2 => decide
        (scRun P (fun _ => ws.length + 2) [] claim r2
          = some (mul (mul (prodMles ws r2) (mle inc r2)) (ltPoints r2 rcycle))))).length
        * S.length
      ≤ tau * (ws.length + 2) * S.length ^ tau := by
  have h := twist_cycle_sumcheck_sound S hS tau
    (fun j' => ltPoints ((bitsOf tau j').map bitVal) rcycle) inc ws P claim hfalse
  have hcongr : (tuples S tau).filter (fun r2 => decide
        (scRun P (fun _ => ws.length + 2) [] claim r2
          = some (mul (mul (prodMles ws r2) (mle inc r2))
              (mle (fun j' => ltPoints ((bitsOf tau j').map bitVal) rcycle) r2))))
      = (tuples S tau).filter (fun r2 => decide
        (scRun P (fun _ => ws.length + 2) [] claim r2
          = some (mul (mul (prodMles ws r2) (mle inc r2)) (ltPoints r2 rcycle)))) := by
    apply List.filter_congr
    intro r2 hr2
    have hl := tuples_length S tau r2 hr2
    have := mle_ltTab r2 rcycle (by rw [hl, hrc])
    rw [hl] at this
    rw [this]
  rw [hcongr] at h
  exact h

end CycleLt

end Dsig.Piop.Twist
