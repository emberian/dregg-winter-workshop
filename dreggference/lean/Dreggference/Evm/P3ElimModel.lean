-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.P3ElimC
import Dsig.Piop.Core
import Dsig.Tactics.StdAxioms

/-!
# The scalar elimination at its model instance

`P3ElimC.full` is the elimination the hiding screen runs, over operations a
caller supplies. Here the token is a table of vectors over a commutative
ring `R` (`St R`: vector `i` is `rows i`, a function of the coordinate) with
an inverse `inv` that nothing here assumes right, and the operations are the
ring's (`instModel`).

* `elim_closed`: every vector forward elimination leaves is in each set `S`
  of vectors that holds the `n` input vectors and is closed under the
  operations of `Closed` (zero, adding or subtracting a multiple of a member,
  scaling a member).
* `units_of_tri`: when vectors `0 .. R` are triangular (one at their own
  index, zero below it), every unit vector on the coordinates `0 .. R` agrees
  there with a member of each such set.
* `full_reach`: when `P3ElimC.full` accepts, every vector agrees on the
  coordinates `0 .. R` with a member of each closed set holding the inputs;
  `full_units` is the case of the unit vectors.

Read with `S` the image of a linear map, this is the right inverse: when the
check accepts the columns of a matrix with `R` rows, every unit of `R^R` is
the image of some vector, so every right-hand side is
(`P3HidingScreen` instantiates it for the high side, the low side and the
wire bits).
-/
namespace Dreggference.Evm.P3ElimModel
set_option autoImplicit false
open Dsig.Piop CommRingOps LawfulCommRing
open Dreggference.Evm.P3ElimC

/-- The model token: the vectors, the last answer read, and the inverse
`norm` scales by. -/
structure St (R : Type) where
  rows : Nat → Nat → R
  flag : Bool
  inv : R → R

/-- `f` with its values at `a` and `b` exchanged. -/
def swapF {α : Type} (f : Nat → α) (a b : Nat) : Nat → α :=
  fun i => if i = a then f b else if i = b then f a else f i

/-- `f` with the value `x` at `a`. -/
def setF {α : Type} (f : Nat → α) (a : Nat) (x : α) : Nat → α := fun i => if i = a then x else f i

variable {R : Type} [LawfulCommRing R] [DecidableEq R]
set_option linter.unusedSectionVars false
set_option linter.deprecated false

instance instModel : Ops (St R) where
  test m i j := { m with flag := !decide (m.rows i.toNat j.toNat = zero) }
  testOne m i j := { m with flag := decide (m.rows i.toNat j.toNat = one) }
  flag m := m.flag
  swap m a b := { m with rows := swapF m.rows a.toNat b.toNat }
  norm m i j := { m with rows := setF m.rows i.toNat (fun c =>
    mul (m.inv (m.rows i.toNat j.toNat)) (m.rows i.toNat c)) }
  clear m t j k := { m with rows := setF m.rows t.toNat (fun c =>
    sub (m.rows t.toNat c) (mul (m.rows t.toNat j.toNat) (m.rows k.toNat c))) }

/-- A set of vectors closed under the operations the elimination applies and
the ones its triangular form is read back with. -/
structure Closed (S : (Nat → R) → Prop) : Prop where
  zero : S fun _ => zero
  addMul : ∀ x y c, S x → S y → S fun i => add (x i) (mul c (y i))
  scale : ∀ x c, S x → S fun i => mul c (x i)

theorem Closed.subMul {S : (Nat → R) → Prop} (hS : Closed S) (x y : Nat → R) (c : R) (hx : S x)
    (hy : S y) : S fun i => sub (x i) (mul c (y i)) := by
  have e : (fun i => sub (x i) (mul c (y i))) = fun i => add (x i) (mul (neg c) (y i)) := by
    funext i
    rw [sub_eq_add_neg, neg_mul]
  rw [e]
  exact hS.addMul x y (neg c) hx hy

theorem toNat_succ {i n : UInt64} (h : i < n) : (i + 1).toNat = i.toNat + 1 := by
  have h' : i.toNat < n.toNat := UInt64.lt_iff_toNat_lt.1 h
  have hn : n.toNat < 2 ^ 64 := n.toNat_lt
  rw [UInt64.toNat_add]; simp; omega

theorem search_ge (n j : UInt64) (m : St R) (i : UInt64) : search m n j i < n → i ≤ search m n j i := by
  refine search.induct n j (motive := fun m i => search m n j i < n → i ≤ search m n j i) ?_ ?_ ?_ m i
  · intro m i h m1 hf _
    simp only [m1] at hf
    rw [search, dite_eq_left_of_eq_true (eq_true h)]
    simp only [hf, ite_true]
    exact UInt64.le_refl i
  · intro m i h m1 hf ih hs
    simp only [m1] at hf ih
    rw [search, dite_eq_left_of_eq_true (eq_true h)] at hs ⊢
    simp only [hf] at hs ⊢
    have := ih hs
    have e := toNat_succ h
    rw [UInt64.le_iff_toNat_le] at this ⊢
    simp only [Bool.false_eq_true, ite_false] at this ⊢
    omega
  · intro m i h hs
    rw [search, dite_eq_right_of_eq_false (eq_false h)] at hs
    exact absurd hs (UInt64.lt_irrefl n)

/-- The vectors `0 .. n` of a token are in `S`. -/
def Inv (S : (Nat → R) → Prop) (n : Nat) (m : St R) : Prop := ∀ i, i < n → S (m.rows i)

theorem inv_swap {S : (Nat → R) → Prop} {n : Nat} {m : St R} (h : Inv S n m) (a b : UInt64)
    (ha : a.toNat < n) (hb : b.toNat < n) : Inv S n (Ops.swap m a b) := by
  intro i hi
  show S (swapF m.rows a.toNat b.toNat i)
  unfold swapF
  split
  · exact h _ hb
  · split
    · exact h _ ha
    · exact h _ hi

theorem inv_set {S : (Nat → R) → Prop} {n : Nat} {m : St R} (h : Inv S n m) (a : Nat) (x : Nat → R)
    (hx : S x) : ∀ i, i < n → S (setF m.rows a x i) := by
  intro i hi
  unfold setF
  split
  · exact hx
  · exact h _ hi

theorem inv_clearFrom {S : (Nat → R) → Prop} (hS : Closed S) (n j k : UInt64) (hk : k.toNat < n.toNat)
    (m : St R) (t : UInt64) : Inv S n.toNat m → Inv S n.toNat (clearFrom n j k m t) := by
  refine clearFrom.induct n j k
    (motive := fun m t => Inv S n.toNat m → Inv S n.toNat (clearFrom n j k m t)) ?_ ?_ m t
  · intro m t h m1 ih hm
    simp only [m1] at ih
    rw [clearFrom, dite_eq_left_of_eq_true (eq_true h)]
    apply ih
    have hm1 : Inv S n.toNat (Ops.test m t j) := hm
    split
    · have ht : t.toNat < n.toNat := UInt64.lt_iff_toNat_lt.1 h
      exact inv_set hm1 t.toNat _ (hS.subMul _ _ _ (hm1 _ ht) (hm1 _ hk))
    · exact hm1
  · intro m t h hm
    rw [clearFrom, dite_eq_right_of_eq_false (eq_false h)]
    exact hm

/-- **Forward elimination keeps every vector in each closed set holding the
inputs.** -/
theorem elim_closed {S : (Nat → R) → Prop} (hS : Closed S) (n Rc : UInt64) (m : St R) (j k : UInt64) :
    Inv S n.toNat m → Inv S n.toNat (elimFrom n Rc m j k) := by
  refine elimFrom.induct n Rc
    (motive := fun m j k => Inv S n.toNat m → Inv S n.toNat (elimFrom n Rc m j k)) ?_ ?_ ?_ m j k
  · intro m j k h s hs ih hm
    simp only [s] at hs ih
    rw [elimFrom, dite_eq_left_of_eq_true (eq_true h)]
    simp only
    rw [if_pos hs]
    have hs' : (search m n j k).toNat < n.toNat := UInt64.lt_iff_toNat_lt.1 hs
    have hks : k.toNat ≤ (search m n j k).toNat := UInt64.le_iff_toNat_le.1 (search_ge n j m k hs)
    have hk : k.toNat < n.toNat := by omega
    apply ih
    apply inv_clearFrom hS n j k hk
    have h1 := inv_swap hm k (search m n j k) hk hs'
    exact inv_set h1 k.toNat _ (hS.scale _ _ (h1 _ hk))
  · intro m j k h s hs ih hm
    simp only [s] at hs ih
    rw [elimFrom, dite_eq_left_of_eq_true (eq_true h)]
    simp only
    rw [if_neg hs]
    exact ih hm
  · intro m j k h hm
    rw [elimFrom, dite_eq_right_of_eq_false (eq_false h)]
    exact hm

theorem zeroBelow_spec (k : UInt64) (m : St R) (j : UInt64) : zeroBelow m k j = true →
    ∀ j', j.toNat ≤ j' → j' < k.toNat → m.rows k.toNat j' = zero := by
  refine zeroBelow.induct k (motive := fun m j => zeroBelow m k j = true →
    ∀ j', j.toNat ≤ j' → j' < k.toNat → m.rows k.toNat j' = zero) ?_ ?_ m j
  · intro m j h m1 ih hz j' h1 h2
    simp only [m1] at ih
    rw [zeroBelow, dite_eq_left_of_eq_true (eq_true h)] at hz
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hz
    have e := toNat_succ h
    by_cases hj : j' = j.toNat
    · have := hz.1
      simp only [Ops.flag, Ops.test] at this
      subst hj
      simpa using this
    · exact ih hz.2 j' (by omega) h2
  · intro m j h _ j' h1 h2
    have := mt UInt64.lt_iff_toNat_lt.2 h
    omega

theorem triFrom_spec (Rc : UInt64) (m : St R) (k : UInt64) : triFrom m Rc k = true →
    ∀ k', k.toNat ≤ k' → k' < Rc.toNat → m.rows k' k' = one ∧ ∀ j, j < k' → m.rows k' j = zero := by
  refine triFrom.induct Rc (motive := fun m k => triFrom m Rc k = true →
    ∀ k', k.toNat ≤ k' → k' < Rc.toNat → m.rows k' k' = one ∧ ∀ j, j < k' → m.rows k' j = zero)
    ?_ ?_ m k
  · intro m k h m1 ih ht k' h1 h2
    simp only [m1] at ih
    rw [triFrom, dite_eq_left_of_eq_true (eq_true h)] at ht
    simp only [Bool.and_eq_true] at ht
    obtain ⟨⟨h1', hz⟩, hr⟩ := ht
    have e := toNat_succ h
    by_cases hk : k' = k.toNat
    · subst hk
      simp only [Ops.flag, Ops.testOne, decide_eq_true_eq] at h1'
      refine ⟨h1', fun j hj => ?_⟩
      exact zeroBelow_spec k _ 0 hz j (by simp) hj
    · exact ih hr k' (by omega) h2
  · intro m k h _ k' h1 h2
    have := mt UInt64.lt_iff_toNat_lt.2 h
    omega

/-- **Triangular vectors reach every unit.** Vectors `0 .. R` in a closed set
`S`, one at their own index and zero below it: for every target vanishing on
the coordinates below `R - d`, a member of `S` agrees with it on the
coordinates below `R`. -/
theorem reach_tri {S : (Nat → R) → Prop} (hS : Closed S) (rows : Nat → Nat → R) (Rn : Nat)
    (hm : ∀ k, k < Rn → S (rows k))
    (tri : ∀ k, k < Rn → rows k k = one ∧ ∀ j, j < k → rows k j = zero) :
    ∀ d, d ≤ Rn → ∀ t : Nat → R, (∀ j, j < Rn - d → t j = zero) →
      ∃ x, S x ∧ ∀ j, j < Rn → x j = t j := by
  intro d
  induction d with
  | zero =>
    intro _ t ht
    exact ⟨fun _ => zero, hS.zero, fun j hj => (ht j (by omega)).symm⟩
  | succ d ih =>
    intro hd t ht
    have hk : Rn - (d + 1) < Rn := by omega
    let k := Rn - (d + 1)
    obtain ⟨one_k, zero_k⟩ := tri k hk
    obtain ⟨x, hx, ex⟩ := ih (by omega) (fun j => sub (t j) (mul (t k) (rows k j))) (by
      intro j hj
      by_cases e : j = k
      · rw [e, one_k, mul_one, sub_self]
      · rw [ht j (by omega), zero_k j (by omega), mul_zero, sub_self])
    refine ⟨fun j => add (x j) (mul (t k) (rows k j)), hS.addMul _ _ _ hx (hm k hk), fun j hj => ?_⟩
    show add (x j) (mul (t k) (rows k j)) = t j
    rw [ex j hj, sub_add_cancel]

/-- **Triangular vectors reach every unit vector** on the coordinates below
`R`. -/
theorem units_of_tri {S : (Nat → R) → Prop} (hS : Closed S) (rows : Nat → Nat → R) (Rn : Nat)
    (hm : ∀ k, k < Rn → S (rows k))
    (tri : ∀ k, k < Rn → rows k k = one ∧ ∀ j, j < k → rows k j = zero) (k : Nat) :
    ∃ x, S x ∧ ∀ j, j < Rn → x j = if j = k then one else zero :=
  reach_tri hS rows Rn hm tri Rn (Nat.le_refl Rn) _ (fun j hj => by omega)

/-- **When the elimination's check accepts, every vector agrees on the
coordinates `0 .. R` with a member of each closed set holding the `n`
inputs.** -/
theorem full_reach {S : (Nat → R) → Prop} (hS : Closed S) (m : St R) (n Rc : UInt64)
    (hm : ∀ i, i < n.toNat → S (m.rows i)) (ok : full m n Rc = true) (t : Nat → R) :
    ∃ x, S x ∧ ∀ j, j < Rc.toNat → x j = t j := by
  unfold full at ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨hle, ht⟩ := ok
  have hle' := UInt64.le_iff_toNat_le.1 hle
  have inv := elim_closed hS n Rc m 0 0 hm
  exact reach_tri hS _ Rc.toNat (fun k hk => inv k (by omega))
    (fun k' hk' => triFrom_spec Rc _ 0 ht k' (by simp) hk') Rc.toNat (Nat.le_refl _) t
    (fun j hj => by omega)

/-- **When the elimination's check accepts, every unit vector on the
coordinates `0 .. R` agrees there with a member of each closed set holding
the `n` inputs.** -/
theorem full_units {S : (Nat → R) → Prop} (hS : Closed S) (m : St R) (n Rc : UInt64)
    (hm : ∀ i, i < n.toNat → S (m.rows i)) (ok : full m n Rc = true) (k : Nat) :
    ∃ x, S x ∧ ∀ j, j < Rc.toNat → x j = if j = k then one else zero := by
  unfold full at ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨hle, ht⟩ := ok
  have hle' := UInt64.le_iff_toNat_le.1 hle
  have inv := elim_closed hS n Rc m 0 0 hm
  exact units_of_tri hS _ Rc.toNat (fun k hk => inv k (by omega))
    (fun k' hk' => triFrom_spec Rc _ 0 ht k' (by simp) hk') k

end Dreggference.Evm.P3ElimModel

open Dreggference.Evm.P3ElimModel in
#assert_std_axioms elim_closed units_of_tri full_reach full_units
