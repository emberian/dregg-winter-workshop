import Dsig.Piop.TwistZeroCheck
import Dsig.Piop.TwistSumcheck

/-! # `Dsig.Spine.Wiring` — the random weighting, rearrangement, and sumcheck soundness of wiring

`crates/dsig-spine/src/wiring.rs` checks a public list of constraints on the committed table
`m`: "positions `p` and `q` hold the same bit" and "position `p` holds `c`". Constraint `i` has
the defect `d_i = m(p) - m(q)` or `m(p) - c`, and the verifier tests the single equation
`Σ_i eq(r, i) d_i = 0` at a point `r` drawn after the commitment.

* `wiring_zero_test`: if some constraint fails, that equation holds for at most `n · |S|^(n-1)`
  of the points `r ∈ S^n`, where `2^n` bounds the number of constraints.
* `wiring_rearrangement`: `Σ_i eq(r, i) d_i = Σ_{x < 2^k} W_r(x) m(x) - target(r)`, the exact
  rearrangement `crates/dsig-spine/src/wiring.rs` computes `W_r` and `target` from.
* `wiring_sumcheck_sound`: at any `r` where `mle (defects m cs) r ≠ 0`, the degree-2 sumcheck
  claiming `Σ_{x < 2^k} W_r(x) m(x) = target(r)` accepts on at most `2 k · |S|^(k - 1)` sumcheck
  challenge tuples `ρ ∈ S^k`.
* falsifiers: unweighted defect cancellation, weighted rejection, and a copy-forgery refutation showing
  `Σ_x W_r(x) m(x) ≠ target(r)` on a forged copied bit. -/

namespace Dsig.Spine.Wiring

open Dsig.Piop Dsig.Piop.Twist CommRingOps LawfulCommRing

set_option autoImplicit false

variable {R : Type}

inductive Constraint (R : Type) where
  | equal (p q : Nat)
  | fixed (p : Nat) (c : R)

def Constraint.Holds (m : Nat → R) : Constraint R → Prop
  | .equal p q => m p = m q
  | .fixed p c => m p = c

def Constraint.defect [CommRingOps R] (m : Nat → R) : Constraint R → R
  | .equal p q => sub (m p) (m q)
  | .fixed p c => sub (m p) c

/-- The defects as a table: entry `i` is the defect of constraint `i`, and zero past the list. -/
def defects [CommRingOps R] (m : Nat → R) (cs : List (Constraint R)) : Nat → R :=
  fun i => ((cs.map (Constraint.defect m))[i]?).getD zero

/-- Every table index referenced by a constraint is below `bound`. -/
def Constraint.InBounds (bound : Nat) : Constraint R → Prop
  | .equal p q => p < bound ∧ q < bound
  | .fixed p _ => p < bound

/-- The contribution of constraint `c` (weighted by `w`) to table weight `W_r(x)`. -/
def constraintWeight [CommRingOps R] (w : R) (x : Nat) : Constraint R → R
  | .equal p q => sub (if x = p then w else zero) (if x = q then w else zero)
  | .fixed p _ => if x = p then w else zero

/-- The contribution of constraint `c` (weighted by `w`) to the public constant target. -/
def constraintTarget [CommRingOps R] (w : R) : Constraint R → R
  | .equal _ _ => zero
  | .fixed _ v => mul w v

/-- Accumulated table weight `W_r(x) = Σ_i eq(r, i) · weight_i(x)`. -/
def wiringWeight [LawfulCommRing R] (cs : List (Constraint R)) (r : List R) (x : Nat) : R :=
  sumTo (fun i => match cs[i]? with
    | some c => constraintWeight (eqTab r i) x c
    | none => zero) cs.length

/-- Public constant target `target(r) = Σ_{i : fixed(p, v)} eq(r, i) · v`. -/
def wiringTarget [LawfulCommRing R] (cs : List (Constraint R)) (r : List R) : R :=
  sumTo (fun i => match cs[i]? with
    | some c => constraintTarget (eqTab r i) c
    | none => zero) cs.length

theorem length_of_mem_tuples {α : Type} (S : List α) : ∀ (n : Nat) (rs : List α),
    rs ∈ tuples S n → rs.length = n
  | 0, rs, h => by
    simp only [tuples, List.mem_singleton] at h
    rw [h]; rfl
  | n + 1, rs, h => by
    simp only [tuples, List.mem_flatMap, List.mem_map] at h
    obtain ⟨_, _, tl, htl, rfl⟩ := h
    simp [length_of_mem_tuples S n tl htl]

section Rearrangement
variable [LawfulCommRing R]

private theorem sumTo_zero_all (n : Nat) : (sumTo (fun _ => (zero : R)) n) = zero := by
  induction n with
  | zero => rfl
  | succ k ih => show add (sumTo (fun _ => zero) k) zero = zero; rw [ih, add_zero]

private theorem sumTo_single (bound p : Nat) (hp : p < bound) (val : R) :
    sumTo (fun x => if x = p then val else zero) bound = val := by
  induction bound with
  | zero => omega
  | succ b ih =>
    show add (sumTo (fun x => if x = p then val else zero) b) (if b = p then val else zero) = val
    by_cases hbp : b = p
    · subst hbp
      have hz : sumTo (fun x => if x = b then val else zero) b = zero := by
        rw [sumTo_congr (f := fun x => if x = b then val else zero) (g := fun _ => zero) b
          (fun x hx => ite_eq_right (by omega))]
        exact sumTo_zero_all b
      rw [hz, ite_eq_left rfl, zero_add]
    · rw [ite_eq_right hbp, add_zero]
      exact ih (by omega)

private theorem sumTo_sub (f g : Nat → R) (n : Nat) :
    sumTo (fun x => sub (f x) (g x)) n = sub (sumTo f n) (sumTo g n) := by
  induction n with
  | zero =>
    show zero = sub zero zero
    rw [sub_self]
  | succ k ih =>
    show add (sumTo (fun x => sub (f x) (g x)) k) (sub (f k) (g k)) =
      sub (add (sumTo f k) (f k)) (add (sumTo g k) (g k))
    rw [ih, sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, neg_add, add_add_add_comm]

private theorem sumTo_mul_right (f : Nat → R) (c : R) (n : Nat) :
    sumTo (fun x => mul (f x) c) n = mul (sumTo f n) c := by
  induction n with
  | zero =>
    show zero = mul zero c
    rw [zero_mul]
  | succ k ih =>
    show add (sumTo (fun x => mul (f x) c) k) (mul (f k) c) = mul (add (sumTo f k) (f k)) c
    rw [ih, right_distrib]

private theorem sumTo_swap (f : Nat → Nat → R) (m n : Nat) :
    sumTo (fun x => sumTo (fun i => f x i) n) m = sumTo (fun i => sumTo (fun x => f x i) m) n := by
  induction m with
  | zero =>
    show zero = sumTo (fun _ => zero) n
    exact (sumTo_zero_all n).symm
  | succ m ih =>
    show add (sumTo (fun x => sumTo (fun i => f x i) n) m) (sumTo (fun i => f m i) n) =
      sumTo (fun i => add (sumTo (fun x => f x i) m) (f m i)) n
    rw [ih, sumTo_add]

private theorem sumTo_extend_zero (f : Nat → R) {a b : Nat} (hab : a ≤ b)
    (hz : ∀ i, a ≤ i → i < b → f i = zero) :
    sumTo f b = sumTo f a := by
  induction b with
  | zero =>
    have ha : a = 0 := by omega
    subst ha; rfl
  | succ b ih =>
    by_cases h : a = b + 1
    · subst h; rfl
    · have hab' : a ≤ b := by omega
      show add (sumTo f b) (f b) = sumTo f a
      rw [hz b hab' (by omega), add_zero]
      exact ih hab' (fun i hi1 hi2 => hz i hi1 (by omega))

private theorem single_constraint_rearrangement (m : Nat → R) (bound : Nat) (w : R)
    (c : Constraint R) (hb : c.InBounds bound) :
    sub (sumTo (fun x => mul (constraintWeight w x c) (m x)) bound) (constraintTarget w c) =
      mul w (c.defect m) := by
  cases c with
  | equal p q =>
    obtain ⟨hp, hq⟩ := hb
    simp only [constraintWeight, constraintTarget, Constraint.defect]
    rw [sub_zero]
    have hstep : sumTo (fun x => mul (sub (if x = p then w else zero) (if x = q then w else zero)) (m x)) bound =
        sub (sumTo (fun x => if x = p then mul w (m p) else zero) bound)
            (sumTo (fun x => if x = q then mul w (m q) else zero) bound) := by
      rw [← sumTo_sub]
      apply sumTo_congr
      intro x _
      rw [LawfulCommRing.sub_mul]
      congr 1
      · by_cases h : x = p <;> simp [h, zero_mul]
      · by_cases h : x = q <;> simp [h, zero_mul]
    rw [hstep, sumTo_single bound p hp, sumTo_single bound q hq, ← LawfulCommRing.mul_sub]
  | fixed p v =>
    simp only [constraintWeight, constraintTarget, Constraint.defect]
    have hstep : sumTo (fun x => mul (if x = p then w else zero) (m x)) bound =
        sumTo (fun x => if x = p then mul w (m p) else zero) bound := by
      apply sumTo_congr
      intro x _
      by_cases h : x = p <;> simp [h, zero_mul]
    rw [hstep, sumTo_single bound p hb, ← LawfulCommRing.mul_sub]

/-- **Wiring rearrangement identity.** For any constraint list `cs` referencing table positions
below `bound` (`cs.length ≤ 2 ^ r.length`), the weighted defect MLE `Σ_i eq(r, i) d_i` equals
`Σ_{x < bound} W_r(x) m(x) - target(r)`. -/
theorem wiring_rearrangement (m : Nat → R) (cs : List (Constraint R)) (r : List R) (bound : Nat)
    (hlen : cs.length ≤ 2 ^ r.length) (hb : ∀ c ∈ cs, c.InBounds bound) :
    mle (defects m cs) r =
      sub (sumTo (fun x => mul (wiringWeight cs r x) (m x)) bound) (wiringTarget cs r) := by
  rw [← sum_eq_mul_eq_mle]
  have hext : sumTo (fun i => mul (eqTab r i) (defects m cs i)) (2 ^ r.length) =
      sumTo (fun i => mul (eqTab r i) (defects m cs i)) cs.length := by
    apply sumTo_extend_zero _ hlen
    intro i hi _
    have hnone : (cs.map (Constraint.defect m))[i]? = none := by
      rw [List.getElem?_eq_none]; simp [hi]
    simp [defects, hnone, mul_zero]
  rw [hext]
  unfold wiringWeight wiringTarget
  have hswap : sumTo (fun x => mul (sumTo (fun i => match cs[i]? with
        | some c => constraintWeight (eqTab r i) x c
        | none => zero) cs.length) (m x)) bound =
      sumTo (fun i => sumTo (fun x => mul (match cs[i]? with
        | some c => constraintWeight (eqTab r i) x c
        | none => zero) (m x)) bound) cs.length := by
    rw [← sumTo_swap]
    apply sumTo_congr
    intro x _
    rw [← sumTo_mul_right]
  rw [hswap, ← sumTo_sub]
  apply sumTo_congr
  intro i hi
  have hget : cs[i]? = some cs[i] := List.getElem?_eq_getElem hi
  have hdef : defects m cs i = cs[i].defect m := by simp [defects, hi]
  rw [hget, hdef]
  exact (single_constraint_rearrangement m bound (eqTab r i) cs[i] (hb cs[i] (List.getElem_mem hi))).symm

end Rearrangement

section Domain
variable [LawfulIntegralDomain R] [DecidableEq R]

omit [DecidableEq R] in
theorem defect_ne_zero {m : Nat → R} {c : Constraint R} (h : ¬ c.Holds m) : c.defect m ≠ zero := by
  cases c with
  | equal p q => exact fun h0 => h (eq_of_sub_eq_zero h0)
  | fixed p v => exact fun h0 => h (eq_of_sub_eq_zero h0)

/-- **The zero test.** If a constraint fails, the weighted sum of the defects vanishes at no
more than an `n / |S|` fraction of the points. -/
theorem wiring_zero_test (S : List R) (hS : S.Nodup) (m : Nat → R) (cs : List (Constraint R))
    (n : Nat) (hn : cs.length ≤ 2 ^ n) (hbad : ∃ c ∈ cs, ¬ c.Holds m) :
    ((tuples S n).filter fun r => decide (mle (defects m cs) r = zero)).length * S.length
      ≤ n * S.length ^ n := by
  obtain ⟨c, hc, hfail⟩ := hbad
  obtain ⟨i, hi, hci⟩ := List.getElem_of_mem hc
  have hne : ∃ v, v ∈ [defects m cs] ∧ ∃ x, x < 2 ^ n ∧ v x ≠ zero := by
    refine ⟨defects m cs, List.mem_singleton.mpr rfl, i, Nat.lt_of_lt_of_le hi hn, ?_⟩
    have : defects m cs i = c.defect m := by
      simp [defects, hi, hci]
    rw [this]
    exact defect_ne_zero hfail
  have h := batched_zero_count S hS (defects m cs) [] n hne
  have hcongr : ((tuples S n).filter fun r => decide (mle (defects m cs) r = zero)) =
      (tuples S (n + ([] : List (Nat → R)).length)).filter (fun rs => decide
        (linComb (mle (defects m cs) (rs.take n))
          (([] : List (Nat → R)).map (fun v => mle v (rs.take n))) (rs.drop n) = zero)) := by
    show ((tuples S n).filter _) = (tuples S n).filter _
    apply List.filter_congr
    intro rs hrs
    have hlen := length_of_mem_tuples S n rs hrs
    rw [List.take_of_length_le (Nat.le_of_eq hlen)]
    rfl
  rw [hcongr]
  exact h

/-- **Sum-check soundness for wiring.** At any `r` where `mle (defects m cs) r ≠ 0`, by
`wiring_rearrangement` the claimed inner product `target(r)` disagrees with the true sum
`Σ_{x < 2^k} W_r(x) m(x)`, so any prover strategy `P` passes the `k`-round degree-2 sumcheck on at
most `2 k · |S|^(k - 1)` challenge tuples `ρ ∈ S^k`. -/
theorem wiring_sumcheck_sound (S : List R) (hS : S.Nodup) (m : Nat → R) (cs : List (Constraint R))
    (r : List R) (k : Nat) (hlen : cs.length ≤ 2 ^ r.length)
    (hb : ∀ c ∈ cs, c.InBounds (2 ^ k)) (hnonzero : mle (defects m cs) r ≠ zero)
    (Tsum : List R → R) (G : List R → UniPoly R)
    (hinit : Tsum [] = sumTo (fun x => mul (wiringWeight cs r x) (m x)) (2 ^ k))
    (hG : ∀ pref x, pref.length < k → (G pref).eval x = Tsum (pref ++ [x]))
    (hdeg : ∀ pref, pref.length < k → (G pref).coeffs.length ≤ 3)
    (hsum : ∀ pref, pref.length < k → Tsum pref = add (Tsum (pref ++ [zero])) (Tsum (pref ++ [one])))
    (P : List R → UniPoly R) :
    ((tuples S k).filter
        (fun ρ => decide (scRun P (fun _ => 2) [] (wiringTarget cs r) ρ = some (Tsum ρ)))).length * S.length
      ≤ (2 * k) * S.length ^ k := by
  have hfalse : wiringTarget cs r ≠ Tsum [] := by
    intro heq
    apply hnonzero
    rw [wiring_rearrangement m cs r (2 ^ k) hlen hb, ← hinit, ← heq, sub_self]
  have h := sumcheck_sound S hS k (fun _ => 2) Tsum G hG hdeg hsum P (wiringTarget cs r) hfalse
  rw [degSum_const _ 2 k 0 (fun _ _ => rfl), Nat.mul_comm k 2] at h
  exact h

end Domain

/-! ## Falsifiers

The table `m = 0` on two positions, and the constraints "position 0 holds 1" and "position 1
holds -1". Both fail, with defects `-1` and `1`. -/

def falsifierTable : Nat → Int := fun _ => 0
def falsifierConstraints : List (Constraint Int) := [.fixed 0 1, .fixed 1 (-1)]

/-- A verifier that adds the defects without weights accepts: they cancel. -/
theorem falsifier_unweighted_sum_accepts :
    falsifierTable 0 ≠ 1 ∧ falsifierTable 1 ≠ -1 ∧
      add (defects falsifierTable falsifierConstraints 0) (defects falsifierTable falsifierConstraints 1) = 0 := by
  decide

/-- The weighted test rejects them at the point `r = 2`. -/
theorem falsifier_weighted_test_rejects : mle (defects falsifierTable falsifierConstraints) [2] ≠ 0 := by
  decide

/-- falsifier theorem: forging a copied bit (`m(0) = 1`, `m(1) = 0` under `equal 0 1`) makes the rearranged
sumcheck claim `Σ_x W_r(x) m(x) = target(r)` strictly false at `r = []` (1 constraint). -/
def falsifierCopyForgeryTable : Nat → Int := fun x => if x = 0 then 1 else 0
def falsifierCopyConstraint : List (Constraint Int) := [.equal 0 1]

theorem falsifier_copy_forgery_breaks_rearranged_sumcheck_claim :
    let lhs := sumTo (fun x => mul (wiringWeight falsifierCopyConstraint [] x) (falsifierCopyForgeryTable x)) 2
    let rhs := wiringTarget falsifierCopyConstraint []
    falsifierCopyForgeryTable 0 ≠ falsifierCopyForgeryTable 1 ∧ lhs ≠ rhs := by
  dsimp only [falsifierCopyForgeryTable, falsifierCopyConstraint, wiringWeight, wiringTarget, constraintWeight,
    constraintTarget, sumTo, eqTab]
  decide

end Dsig.Spine.Wiring
