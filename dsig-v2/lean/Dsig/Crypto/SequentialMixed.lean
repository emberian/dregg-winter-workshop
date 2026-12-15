import Dsig.Piop.TwistSumcheck
import Dsig.Tactics.FieldAlg

/-!
# Sequential heterogeneous micro-fold after the JL augmentation

Fix K = n + 1 augmented lanes, witnesses and right sides. The prover may
choose a different mixed scalar at every prefix, before the next coin.
The bound counts interactive transcripts. It assumes the fixed lifts and
does not extract them from commitments, bound their norms or analyze the
Fiat–Shamir transform, grinding, JL or OuterLab.
-/
namespace Dsig.Crypto.SequentialMixed

set_option autoImplicit false
open Dsig.Piop Dsig.Piop.Twist Dsig.Tactics.FieldAlg
open CommRingOps LawfulCommRing

variable {R : Type}

structure Row (R : Type) where
  lane : Nat → R
  witness : Nat → R
  rhs : R

section Algebra
variable [LawfulCommRing R]

def dot (l w : Nat → R) : Nat → R
  | 0 => zero
  | i+1 => add (dot l w i) (mul (l i) (w i))

def residual (m : Nat) (a : Row R) := sub (dot a.lane a.witness m) a.rhs

def honest (m : Nat) (a b : Row R) : R :=
  add (dot a.lane b.witness m) (dot b.lane a.witness m)

def step (a b : Row R) (h c : R) : Row R :=
  ⟨fun j => add (a.lane j) (mul c (b.lane j)),
   fun j => add (a.witness j) (mul c (b.witness j)),
   add a.rhs (mul c (add h (mul c b.rhs)))⟩

def update (d e b c : R) := add d (mul c (add e (mul c b)))

theorem recurrence (m : Nat) (a b : Row R) (h c : R) :
    residual m (step a b h c) =
      update (residual m a) (sub (honest m a b) h) (residual m b) c := by
  unfold residual update honest step
  dsimp only
  induction m with
  | zero => simp only [dot]; field_alg
  | succ m ih =>
    simp only [dot]
    have shift : ∀ x y z : R, sub (add x z) y = add (sub x y) z := by
      intro x y z; field_alg
    rw [shift, ih]
    field_alg
end Algebra

variable [LawfulIntegralDomain R] [DecidableEq R]

theorem quadratic (S : List R) (hs : S.Nodup) (d e b : R) (hb : b ≠ zero) :
    (S.filter fun c => decide (update d e b c = zero)).length ≤ 2 := by
  let p : UniPoly R := ⟨[d,e,b]⟩
  have hp : ∀ c, p.eval c = update d e b c := by
    intro c
    change add d (mul c (add e (mul c (add b (mul c zero))))) = _
    rw [mul_zero, add_zero]; rfl
  simp only [← hp]
  exact schwartzZippel_roots_le_deg 2 p S hs (by simp [p]) ⟨b, by simp [p], hb⟩

theorem affine (S : List R) (hs : S.Nodup) (d e : R) (hd : d ≠ zero) :
    (S.filter fun c => decide (update d e zero c = zero)).length ≤ 1 := by
  let p : UniPoly R := ⟨[d,e]⟩
  have hp : ∀ c, p.eval c = update d e zero c := fun _ => rfl
  simp only [← hp]
  exact schwartzZippel_roots_le_deg 1 p S hs (by simp [p]) ⟨d, by simp [p], hd⟩

private def cost (j i : Nat) := if i + 1 = j then 2 else 1

private theorem budget (j n s : Nat) :
    degSum (cost j) s n ≤ n + (if s < j then 1 else 0) := by
  induction n generalizing s with
  | zero => simp [degSum]
  | succ n ih =>
    rw [degSum]
    have h := ih (s + 1)
    unfold cost at *
    split at h <;> split <;> split <;> omega

omit [LawfulIntegralDomain R] [DecidableEq R] in
private theorem tuple_size (S : List R) (n : Nat) :
    ∀ p ∈ tuples S n, p.length = n := by
  induction n with
  | zero => simp [tuples]
  | succ n ih =>
    intro p hp
    obtain ⟨c, _, hc⟩ := List.mem_flatMap.mp hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hc
    simp [ih q hq]

/-- Choose j as the last false fixed claim. Before j success is impossible
by definition of the counting state. At j there are at most two repair coins,
and after j there is at most one per step. The arbitrary mixed message h
depends on the prefix only. -/
theorem adaptive_bound (S : List R) (hs : S.Nodup) (m n j : Nat)
    (row : Nat → Row R) (acc : List R → Row R) (h : List R → R)
    (start : acc [] = row 0)
    (advance : ∀ p c, acc (p ++ [c]) = step (acc p) (row (p.length+1)) (h p) c)
    (hj : j ≤ n) (bad : residual m (row j) ≠ zero)
    (after : ∀ i, j < i → i ≤ n → residual m (row i) = zero) :
    ((tuples S n).filter fun p => decide (residual m (acc p) = zero)).length * S.length
      ≤ (n + 1) * S.length ^ n := by
  let live := fun p : List R => decide (j ≤ p.length ∧ residual m (acc p) = zero)
  have dead : live [] = false := by
    apply decide_eq_false
    rintro ⟨hle, hz⟩
    have hj0 : j = 0 := by simpa using hle
    rw [start, ← hj0] at hz
    exact bad hz
  have flip : ∀ p : List R, p.length < n → live p = false →
      (S.filter fun c => live (p ++ [c])).length ≤ cost j p.length := by
    intro p hp hd
    by_cases early : p.length + 1 < j
    · have e : (S.filter fun c => live (p ++ [c])) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro c _
        simp [live, Nat.not_le.mpr early]
      rw [e]
      exact Nat.zero_le _
    have eq : (S.filter fun c => live (p ++ [c])) =
        S.filter fun c => decide (update (residual m (acc p))
          (sub (honest m (acc p) (row (p.length+1))) (h p))
          (residual m (row (p.length+1))) c = zero) := by
      apply List.filter_congr
      intro c _
      simp [live, Nat.le_of_not_gt early, advance p c, recurrence]
    rw [eq]
    unfold cost
    split
    next he => rw [he]; exact quadratic S hs _ _ _ bad
    next he =>
      rw [after _ (by omega) (by omega)]
      apply affine S hs
      intro hz
      have hl : j ≤ p.length := by omega
      simp [live, hl, hz] at hd
  have bound := rbr_count S live (cost j) n flip n [] (by simp) dead
  rw [countLive_eq_filter_length] at bound
  have filters : ((tuples S n).filter fun p => live ([] ++ p)) =
      ((tuples S n).filter fun p => decide (residual m (acc p) = zero)) := by
    apply List.filter_congr
    intro p hp
    simp [live, tuple_size S n p hp, hj]
  rw [filters, List.length_nil] at bound
  exact Nat.le_trans bound (Nat.mul_le_mul_right _ (Nat.le_trans (budget j n 0) (by split <;> omega)))

end Dsig.Crypto.SequentialMixed
