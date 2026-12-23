/- SPDX-License-Identifier: AGPL-3.0-or-later -/
import Dsig.Tactics.StdAxioms

/-! # When the record of a settled batch may go

L1 keeps a record of a batch that pays exits: which of them are claimed, and how many lamports of them are not. A claim of exit `i`,
once, takes its amount off what is left, and the claim that leaves nothing closes the record (`bridge.rs`, `claim`). Without the
record no exit of the batch can be claimed, so it may go only when that loses nobody anything.

* `left_is_owed`: what is left is the sum of the exits not claimed, as long as the batch said what its exits come to.
* `closed_owes_nothing`: when nothing is left, every exit that is not claimed pays nothing.
* `claims_within`: whatever a batch said, its claims together pay no more than that. A quorum that signs for less than the exits of its
  batch has claims refused, where before they came out of what other batches were let pay. -/

namespace PanZk.Zkvm.SolanaSquared.BatchRecord

set_option autoImplicit false

/-- The amounts not claimed: `claimed i` says whether exit `i` is. -/
def owed : List Nat → (Nat → Bool) → Nat
  | [], _ => 0
  | n :: l, claimed => (if claimed 0 then 0 else n) + owed l fun i => claimed (i + 1)

/-- The record of a batch. -/
structure Record where
  claimed : Nat → Bool
  left : Nat

/-- The record of a batch that says its exits come to `total`. -/
def Record.opened (total : Nat) : Record := ⟨fun _ => false, total⟩

/-- `claim` of exit `i`: it is there, it is not claimed, and what is left covers it. -/
inductive Claims (exits : List Nat) : Record → Record → Nat → Prop
  | exit (r : Record) (i n : Nat) (is : exits[i]? = some n) (fresh : r.claimed i = false) (covered : n ≤ r.left) :
      Claims exits r ⟨fun j => j == i || r.claimed j, r.left - n⟩ n

/-- A record after claims that paid `paid` in all. -/
inductive Led (exits : List Nat) (total : Nat) : Record → Nat → Prop
  | opened : Led exits total (.opened total) 0
  | claim {r r' : Record} {paid n : Nat} (h : Led exits total r paid) (c : Claims exits r r' n) : Led exits total r' (paid + n)

theorem owed_none (l : List Nat) : owed l (fun _ => false) = l.sum := by
  induction l with
  | nil => rfl
  | cons n l ih => simp [owed, ih]

theorem owed_claim : ∀ (l : List Nat) (c : Nat → Bool) (i n : Nat), l[i]? = some n → c i = false →
    owed l (fun j => j == i || c j) + n = owed l c
  | [], _, _, _, h, _ => by simp at h
  | m :: l, c, 0, n, h, hc => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    simp [owed, hc, Nat.add_comm]
  | m :: l, c, i + 1, n, h, hc => by
    have ih := owed_claim l (fun j => c (j + 1)) i n (by simpa using h) hc
    simp only [owed]
    have e : (fun j => (j + 1 == i + 1 || c (j + 1))) = fun j => (j == i || c (j + 1)) := by
      funext j; simp
    have z : ((0 : Nat) == i + 1) = false := by simp
    simp only [e, z, Bool.false_or]
    omega

/-- An exit that is not claimed is owed. -/
theorem le_owed : ∀ (l : List Nat) (c : Nat → Bool) (i n : Nat), l[i]? = some n → c i = false → n ≤ owed l c :=
  fun l c i n h hc => by have := owed_claim l c i n h hc; omega

/-- **What is left is what the exits not claimed come to**, of a batch that says what its exits come to. -/
theorem left_is_owed {exits : List Nat} {r : Record} {paid : Nat} (h : Led exits exits.sum r paid) : r.left = owed exits r.claimed := by
  induction h with
  | opened => exact (owed_none exits).symm
  | @claim r r' paid n h c ih =>
    obtain ⟨i, is, fresh, covered, rfl⟩ : ∃ i, exits[i]? = some n ∧ r.claimed i = false ∧ n ≤ r.left ∧
        r' = ⟨fun j => j == i || r.claimed j, r.left - n⟩ := by
      cases c with
      | exit => exact ⟨_, ‹_›, ‹_›, ‹_›, rfl⟩
    have := owed_claim exits _ i n is fresh
    show r.left - n = owed exits fun j => j == i || r.claimed j
    omega

/-- **A closed record owed nothing**: when nothing is left, an exit that is not claimed pays nothing. -/
theorem closed_owes_nothing {exits : List Nat} {r : Record} {paid : Nat} (h : Led exits exits.sum r paid) (closed : r.left = 0)
    {i n : Nat} (is : exits[i]? = some n) (fresh : r.claimed i = false) : n = 0 := by
  have := le_owed exits r.claimed i n is fresh
  have := left_is_owed h
  omega

/-- **The claims of a batch pay no more than it said**, whatever its exits are. -/
theorem claims_within {exits : List Nat} {total : Nat} {r : Record} {paid : Nat} (h : Led exits total r paid) : paid + r.left = total := by
  induction h with
  | opened => exact Nat.zero_add _
  | @claim r r' paid n h c ih =>
    cases c
    show paid + n + (r.left - n) = total
    omega

/-- Three exits, two claimed: the record is there, with the third in it. -/
example : ∃ r, Led [5, 0, 7] 12 r 5 ∧ r.left = 7 :=
  ⟨_, .claim (.claim .opened (.exit _ 0 5 rfl rfl (by decide))) (.exit _ 1 0 rfl rfl (by decide)), rfl⟩

#assert_std_axioms left_is_owed closed_owes_nothing claims_within

end PanZk.Zkvm.SolanaSquared.BatchRecord
