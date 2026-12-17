-- SPDX-License-Identifier: Apache-2.0 OR MIT
import Dreggference.Evm.P3OrdinaryMeaning

/-!
# The normal form of a `Form` keeps its value

`Form.norm` expands a form into a list of monomials (`Form.expand`), sorts
it and drops adjacent equal pairs (`Form.cancel`). `Form.checked plan naive`
keeps `plan` only when both have the same normal form. This file proves that
the choice never changes the value: over every commutative ring of
characteristic two, `(Form.checked plan naive).eval ρ = naive.eval ρ`
(`Form.checked_eval`), so every cheaper expression the optimizer proposes is
accepted only when it is the same polynomial.

A monomial has the product of its atoms as value (`monoVal`) and a list of
monomials the sum (`listVal`). `expand_val` shows that `Form.expand f acc`
has value `f.eval ρ + listVal acc`; sorting permutes (`List.mergeSort_perm`)
and sums and products do not depend on the order (`listVal_perm`,
`monoVal_perm`); `cancel_val` drops pairs that add to zero. No sortedness
invariant is needed.
-/
namespace Dreggference.Evm.P3OrdinaryTape
set_option autoImplicit false
open Dsig.Piop

variable {R : Type} [LawfulCommRing R]

/-- The value of a monomial: the product of its atoms. -/
def monoVal (ρ : Nat → Nat → R) (m : Form.Mono) : R :=
  m.foldr (fun a acc => CommRingOps.mul (ρ a.1 a.2) acc) CommRingOps.one

/-- The value of a list of monomials: their sum. -/
def listVal (ρ : Nat → Nat → R) (ms : List Form.Mono) : R :=
  ms.foldr (fun m acc => CommRingOps.add (monoVal ρ m) acc) CommRingOps.zero

theorem monoVal_nil (ρ : Nat → Nat → R) : monoVal ρ [] = CommRingOps.one := rfl

theorem monoVal_cons (ρ : Nat → Nat → R) (a : Nat × Nat) (m : Form.Mono) :
    monoVal ρ (a :: m) = CommRingOps.mul (ρ a.1 a.2) (monoVal ρ m) := rfl

theorem listVal_nil (ρ : Nat → Nat → R) : listVal ρ [] = CommRingOps.zero := rfl

theorem listVal_cons (ρ : Nat → Nat → R) (m : Form.Mono) (ms : List Form.Mono) :
    listVal ρ (m :: ms) = CommRingOps.add (monoVal ρ m) (listVal ρ ms) := rfl

theorem monoVal_append (ρ : Nat → Nat → R) :
    ∀ m n : Form.Mono, monoVal ρ (m ++ n) = CommRingOps.mul (monoVal ρ m) (monoVal ρ n)
  | [], n => by rw [List.nil_append, monoVal_nil, LawfulCommRing.one_mul]
  | a :: m, n => by
    rw [List.cons_append, monoVal_cons, monoVal_cons, monoVal_append ρ m n, LawfulCommRing.mul_assoc]

theorem monoVal_perm (ρ : Nat → Nat → R) {m n : Form.Mono} (h : m.Perm n) :
    monoVal ρ m = monoVal ρ n := by
  induction h with
  | nil => rfl
  | cons a _ ih => rw [monoVal_cons, monoVal_cons, ih]
  | swap a b l =>
    rw [monoVal_cons, monoVal_cons, monoVal_cons, monoVal_cons, ← LawfulCommRing.mul_assoc,
      ← LawfulCommRing.mul_assoc, LawfulCommRing.mul_comm (ρ b.1 b.2)]
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem listVal_perm (ρ : Nat → Nat → R) {xs ys : List Form.Mono} (h : xs.Perm ys) :
    listVal ρ xs = listVal ρ ys := by
  induction h with
  | nil => rfl
  | cons a _ ih => rw [listVal_cons, listVal_cons, ih]
  | swap a b l =>
    rw [listVal_cons, listVal_cons, listVal_cons, listVal_cons, ← LawfulCommRing.add_assoc,
      ← LawfulCommRing.add_assoc, LawfulCommRing.add_comm (monoVal ρ b)]
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Dropping adjacent equal monomials keeps the sum in characteristic two. -/
theorem cancel_val (two : ∀ x : R, CommRingOps.add x x = CommRingOps.zero) (ρ : Nat → Nat → R) :
    ∀ xs : List Form.Mono, listVal ρ (Form.cancel xs) = listVal ρ xs
  | [] => by simp only [Form.cancel]
  | [a] => by simp only [Form.cancel]
  | a :: b :: rest => by
    rw [Form.cancel]
    split
    · next h =>
      subst h
      rw [cancel_val two ρ rest, listVal_cons, listVal_cons, ← LawfulCommRing.add_assoc, two,
        LawfulCommRing.zero_add]
    · rw [listVal_cons, cancel_val two ρ (b :: rest)]
      rfl

theorem canon_val (two : ∀ x : R, CommRingOps.add x x = CommRingOps.zero) (ρ : Nat → Nat → R)
    (xs : List Form.Mono) : listVal ρ (Form.canon xs) = listVal ρ xs := by
  rw [Form.canon, cancel_val two ρ, listVal_perm ρ (List.mergeSort_perm _ _)]

/-- The products one factor monomial `m` makes with each monomial of `ys`,
in front of `acc`. -/
theorem inner_val (ρ : Nat → Nat → R) (m : Form.Mono) :
    ∀ (ys acc : List Form.Mono),
      listVal ρ (ys.foldl (fun acc n => (m ++ n).mergeSort Form.leAtom :: acc) acc) =
        CommRingOps.add (CommRingOps.mul (monoVal ρ m) (listVal ρ ys)) (listVal ρ acc)
  | [], acc => by rw [List.foldl_nil, listVal_nil, LawfulCommRing.mul_zero, LawfulCommRing.zero_add]
  | y :: ys, acc => by
    rw [List.foldl_cons, inner_val ρ m ys, listVal_cons, listVal_cons,
      monoVal_perm ρ (List.mergeSort_perm _ _), monoVal_append, LawfulCommRing.left_distrib,
      LawfulCommRing.add_comm (CommRingOps.mul (monoVal ρ m) (monoVal ρ y))
        (CommRingOps.mul (monoVal ρ m) (listVal ρ ys)), LawfulCommRing.add_assoc]

theorem outer_val (ρ : Nat → Nat → R) (ys : List Form.Mono) :
    ∀ (xs acc : List Form.Mono),
      listVal ρ (xs.foldl
          (fun acc m => ys.foldl (fun acc n => (m ++ n).mergeSort Form.leAtom :: acc) acc) acc) =
        CommRingOps.add (CommRingOps.mul (listVal ρ xs) (listVal ρ ys)) (listVal ρ acc)
  | [], acc => by rw [List.foldl_nil, listVal_nil, LawfulCommRing.zero_mul, LawfulCommRing.zero_add]
  | x :: xs, acc => by
    rw [List.foldl_cons, outer_val ρ ys xs, inner_val, listVal_cons, LawfulCommRing.right_distrib,
      LawfulCommRing.add_comm (CommRingOps.mul (monoVal ρ x) (listVal ρ ys))
        (CommRingOps.mul (listVal ρ xs) (listVal ρ ys)), LawfulCommRing.add_assoc]

/-- **Expansion keeps the value**: the monomials of `f` in front of `acc`
add up to the value of `f` plus the monomials of `acc`. -/
theorem expand_val (two : ∀ x : R, CommRingOps.add x x = CommRingOps.zero) (ρ : Nat → Nat → R) :
    ∀ (f : Form) (acc : List Form.Mono),
      listVal ρ (Form.expand f acc) = CommRingOps.add (f.eval ρ) (listVal ρ acc)
  | .zero, acc => by rw [Form.expand, Form.eval, LawfulCommRing.zero_add]
  | .one, acc => by rw [Form.expand, Form.eval, listVal_cons, monoVal_nil]
  | .atom t i, acc => by
    rw [Form.expand, Form.eval, listVal_cons, monoVal_cons, monoVal_nil, LawfulCommRing.mul_one]
  | .add a b, acc => by
    rw [Form.expand, Form.eval, expand_val two ρ a, expand_val two ρ b, LawfulCommRing.add_assoc]
  | .mul a b, acc => by
    rw [Form.expand, outer_val, canon_val two, canon_val two, expand_val two ρ a,
      expand_val two ρ b, listVal_nil, LawfulCommRing.add_zero, LawfulCommRing.add_zero, Form.eval]

/-- The normal form of a form adds up to its value. -/
theorem norm_val (two : ∀ x : R, CommRingOps.add x x = CommRingOps.zero) (ρ : Nat → Nat → R)
    (f : Form) : listVal ρ f.norm = f.eval ρ := by
  rw [Form.norm, canon_val two, expand_val two, listVal_nil, LawfulCommRing.add_zero]

/-- **The checked choice keeps the value**: over a commutative ring of
characteristic two, `Form.checked plan naive` has the value of `naive` for
every assignment of the table entries. -/
theorem Form.checked_eval (two : ∀ x : R, CommRingOps.add x x = CommRingOps.zero)
    (ρ : Nat → Nat → R) (plan naive : Form) :
    (Form.checked plan naive).eval ρ = naive.eval ρ := by
  unfold Form.checked
  split
  · next h => rw [← norm_val two ρ plan, h, norm_val two ρ naive]
  · rfl

#assert_std_axioms Form.checked_eval

end Dreggference.Evm.P3OrdinaryTape
