-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Piop.Core
import Dsig.Tooth
import Dsig.Tactics.StdAxioms

/-!
# One check for a window of requests

A receipt claims `Y = X Wᵀ` for a window: `2^a` requests, `2^b` outputs each. The verifier does not check the rows one by one. It
draws a point of `Eⁿ`, `n = a + b`, and compares the multilinear extensions of the claimed and the true table there
(`dsig_projection::release`, the challenges `r_t` and `r_n`). So a window costs one sumcheck and one evaluation of the weights,
however many requests it has.

`window_bound`: two tables that differ anywhere agree on at most `n · |E|ⁿ⁻¹` points of `Eⁿ`, so a wrong window passes this step
with probability at most `n / |E|`. The field of the receipts has more than `2^304` elements. How many of the requests are wrong,
and how, plays no part. `E` is any list of distinct elements of an integral domain.

A window with independent coefficients, one a request, would have the bound `1 / |E|` and `2^a` challenges;
`tooth_equal_coefficients` is what goes wrong with one coefficient for all of them.
-/

namespace Dreggference.Moe.Window
open Dsig.Piop CommRingOps LawfulCommRing
set_option autoImplicit false

/-- `2ⁿ` values, split at the last variable drawn. -/
def Table (R : Type) : Nat → Type
  | 0 => R
  | n + 1 => Table R n × Table R n

/-- The one value of a table without variables. -/
def Table.only {R : Type} (a : Table R 0) : R := a

variable {R : Type} [LawfulIntegralDomain R]

/-- The multilinear extension of a table at a point. -/
def eval : (n : Nat) → Table R n → List R → R
  | 0, a, _ => a.only
  | _ + 1, _, [] => zero
  | n + 1, t, r :: rs => add (mul (sub one r) (eval n t.1 rs)) (mul r (eval n t.2 rs))

def Nonzero : (n : Nat) → Table R n → Prop
  | 0, a => a.only ≠ zero
  | n + 1, t => Nonzero n t.1 ∨ Nonzero n t.2

def minus : (n : Nat) → Table R n → Table R n → Table R n
  | 0, a, b => sub (R := R) a.only b.only
  | n + 1, s, t => (minus n s.1 t.1, minus n s.2 t.2)

/-- Every point of `Eⁿ`. -/
def points (E : List R) : Nat → List (List R)
  | 0 => [[]]
  | n + 1 => (points E n).flatMap fun rs => E.map (· :: rs)

omit [LawfulIntegralDomain R] in
theorem points_length (E : List R) (n : Nat) : (points E n).length = E.length ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [points, List.length_flatMap, List.length_map, List.map_const', List.sum_replicate_nat, ih, Nat.pow_succ]

/-- `(1 - r) a + r b` is `a + r (b - a)`. -/
theorem line (r a b : R) : add (mul (sub one r) a) (mul r b) = add a (mul r (sub b a)) := by
  rw [LawfulCommRing.sub_mul, one_mul, LawfulCommRing.mul_sub, sub_eq_add_neg, sub_eq_add_neg, add_assoc,
    add_comm (neg _)]

variable [DecidableEq R]

theorem countP_le_one {α : Type} {p : α → Bool} : ∀ {l : List α}, l.Nodup →
    (∀ x ∈ l, ∀ y ∈ l, p x = true → p y = true → x = y) → l.countP p ≤ 1
  | [], _, _ => Nat.zero_le _
  | a :: l, nd, one => by
    obtain ⟨fresh, nd⟩ := List.nodup_cons.mp nd
    rw [List.countP_cons]
    split
    · next pa =>
      have : l.countP p = 0 := List.countP_eq_zero.mpr fun y hy py =>
        fresh (one a List.mem_cons_self y (List.mem_cons_of_mem _ hy) pa py ▸ hy)
      omega
    · have := countP_le_one nd fun x hx y hy => one x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy)
      omega

/-- A line that is not zero at both ends has at most one root. -/
theorem slice {E : List R} (nd : E.Nodup) {a b : R} (h : a ≠ zero ∨ b ≠ zero) :
    E.countP (fun r => decide (add (mul (sub one r) a) (mul r b) = zero)) ≤ 1 := by
  refine countP_le_one nd fun r _ s _ hr hs => ?_
  have hr := of_decide_eq_true hr
  have hs := of_decide_eq_true hs
  rw [line] at hr hs
  have same : mul r (sub b a) = mul s (sub b a) := add_left_cancel (hr.trans hs.symm)
  have : mul (sub r s) (sub b a) = zero := by rw [LawfulCommRing.sub_mul, same, sub_self]
  rcases LawfulIntegralDomain.mul_eq_zero _ _ this with h0 | h0
  · exact eq_of_sub_eq_zero h0
  · rw [h0, mul_zero, add_zero] at hr
    exact absurd h (by rw [eq_of_sub_eq_zero h0, hr]; simp)

/-- Points of a window at which a table that is not zero vanishes. -/
theorem roots (E : List R) (nd : E.Nodup) : ∀ (n : Nat) (t : Table R n), Nonzero n t →
    (points E n).countP (fun rs => decide (eval n t rs = zero)) ≤ n * E.length ^ (n - 1)
  | 0, a, h => by
    have : ((points E 0).countP fun rs => decide (eval 0 a rs = zero)) = 0 :=
      List.countP_eq_zero.mpr fun _ _ e => h (of_decide_eq_true e)
    omega
  | n + 1, t, h => by
    let both := fun rs => decide (eval n t.1 rs = zero) && decide (eval n t.2 rs = zero)
    -- A point below gives one root above, or all of `E` when both halves vanish there.
    have walk : ∀ P : List (List R), (P.flatMap fun rs => E.map (· :: rs)).countP
        (fun rs => decide (eval (n + 1) t rs = zero)) ≤ P.length + E.length * P.countP both := by
      intro P
      induction P with
      | nil => simp
      | cons rs P ih =>
        rw [List.flatMap_cons, List.countP_append, List.countP_map, List.countP_cons, List.length_cons]
        by_cases hb : both rs = true
        · have := List.countP_le_length (l := E) (p := (fun q => decide (eval (n + 1) t q = zero)) ∘ (· :: rs))
          simp only [hb, ↓reduceIte, Nat.mul_add, Nat.mul_one]
          omega
        · have one := slice nd (a := eval n t.1 rs) (b := eval n t.2 rs) (by
            simp only [both, Bool.and_eq_true, decide_eq_true_eq] at hb
            exact Decidable.not_and_iff_not_or_not.mp hb)
          have : E.countP ((fun q => decide (eval (n + 1) t q = zero)) ∘ (· :: rs)) ≤ 1 := one
          simp only [hb, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
          omega
    have half : (points E n).countP both ≤ n * E.length ^ (n - 1) := by
      rcases h with h | h
      · exact Nat.le_trans (List.countP_mono_left fun _ _ hb => (Bool.and_eq_true _ _ ▸ hb).1) (roots E nd n t.1 h)
      · exact Nat.le_trans (List.countP_mono_left fun _ _ hb => (Bool.and_eq_true _ _ ▸ hb).2) (roots E nd n t.2 h)
    have all := walk (points E n)
    rw [points_length] at all
    refine Nat.le_trans all (Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ half) _) (Nat.le_of_eq ?_))
    cases n with
    | zero => simp
    | succ n =>
      rw [Nat.add_sub_cancel, Nat.add_sub_cancel, Nat.mul_left_comm, ← Nat.pow_succ', Nat.succ_mul (n + 1), Nat.add_comm]

omit [DecidableEq R] in
theorem eval_minus : ∀ (n : Nat) (s t : Table R n) (rs : List R), rs.length = n →
    eval n (minus n s t) rs = sub (eval n s rs) (eval n t rs)
  | 0, _, _, _, _ => rfl
  | n + 1, s, t, r :: rs, h => by
    have h : rs.length = n := Nat.succ.inj h
    simp only [eval, minus, eval_minus n _ _ rs h, LawfulCommRing.mul_sub, add_sub_sub_comm]

omit [DecidableEq R] in
theorem nonzero_minus : ∀ (n : Nat) (s t : Table R n), s ≠ t → Nonzero n (minus n s t)
  | 0, s, t, h => fun e => h (show s.only = t.only from eq_of_sub_eq_zero e)
  | n + 1, s, t, h => by
    rcases Classical.em (s.1 = t.1) with h1 | h1
    · exact Or.inr (nonzero_minus n _ _ fun h2 => h (Prod.ext h1 h2))
    · exact Or.inl (nonzero_minus n _ _ h1)

omit [LawfulIntegralDomain R] [DecidableEq R] in
theorem length_of_mem {E : List R} : ∀ {n : Nat} {rs : List R}, rs ∈ points E n → rs.length = n
  | 0, rs, h => by simp only [points, List.mem_singleton] at h; subst h; rfl
  | n + 1, rs, h => by
    simp only [points, List.mem_flatMap, List.mem_map] at h
    obtain ⟨q, hq, r, _, rfl⟩ := h
    rw [List.length_cons, length_of_mem hq]

/-- **The window's check.** A claimed table that is not the true one has the true one's value at no more than `n · |E|ⁿ⁻¹` of the
`|E|ⁿ` points. -/
theorem window_bound (E : List R) (nd : E.Nodup) (n : Nat) (claimed true_ : Table R n) (wrong : claimed ≠ true_) :
    (points E n).countP (fun rs => decide (eval n claimed rs = eval n true_ rs)) ≤ n * E.length ^ (n - 1) := by
  refine Nat.le_trans (List.countP_mono_left fun rs hrs h => ?_) (roots E nd n _ (nonzero_minus n _ _ wrong))
  have h := of_decide_eq_true h
  exact decide_eq_true (by rw [eval_minus n _ _ rs (length_of_mem hrs), h, sub_self])

/-- With one coefficient for every request, two errors that cancel pass under every challenge. -/
#tooth tooth_equal_coefficients : ∀ r : Int, r * (5 + 1) + r * (7 - 1) = r * 5 + r * 7 := by
  intro r; omega

#assert_std_axioms points_length slice roots window_bound tooth_equal_coefficients

end Dreggference.Moe.Window
