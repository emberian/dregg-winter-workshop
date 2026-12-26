-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Cfg.Links

/-! Continuation membership is one-way in the pointer lookup. The control
table identifies each live step with its physical slot, imposes the
successor stamp, and checks every halt against a single terminal stamp. -/
namespace SolanaLift.Cfg.Links
set_option autoImplicit false

variable {α β : Type}

/-- Distinct queries occupying at least as many slots as their target
exhaust the target, with its multiplicities. -/
private theorem exhaust {xs ys : List β} (fresh : xs.Nodup) (lookup : xs ⊆ ys)
    (size : ys.length ≤ xs.length) : xs.Perm ys := by
  classical
  induction xs generalizing ys with
  | nil =>
    have h : ys = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero size)
    exact List.Perm.of_eq h.symm
  | cons x xs ih =>
    obtain ⟨absent, nd⟩ := List.nodup_cons.mp fresh
    have found : x ∈ ys := lookup List.mem_cons_self
    have sub : xs ⊆ ys.erase x := by
      intro y hy
      have ne : y ≠ x := fun h => absent (h ▸ hy)
      exact (List.mem_erase_of_ne ne).mpr (lookup (List.mem_cons_of_mem x hy))
    have le : (ys.erase x).length ≤ xs.length := by
      rw [List.length_erase_of_mem found]
      rw [List.length_cons] at size
      omega
    exact ((ih nd sub le).cons x).trans (List.perm_cons_erase found).symm

variable {src : α → β} {dst : α → Option β} (rank : β → Nat) {root : β}
  {rows : List α} {slot : α → Nat} {order : Nat → Nat} {last : Nat}

/-- Two rows at the same step would have the same physical address.
Consequently sends are distinct, and at most one send can be absent. -/
private theorem sends
    (distinct : (rows.map slot).Nodup)
    (placed : ∀ a ∈ rows, order (rank (src a)) = slot a)
    (seq : ∀ a ∈ rows, ∀ b, dst a = some b → rank b = rank (src a) + 1)
    (halt : ∀ a ∈ rows, dst a = none → rank (src a) = last) :
    (rows.filterMap dst).Nodup ∧ rows.length ≤ (rows.filterMap dst).length + 1 := by
  induction rows with
  | nil => simp
  | cons a tail ih =>
    rw [List.map_cons, List.nodup_cons] at distinct
    rw [List.forall_mem_cons] at placed seq halt
    have fresh (x : α) (hx : x ∈ tail) : rank (src a) ≠ rank (src x) := by
      intro eq
      exact distinct.1 (List.mem_map.mpr ⟨x, hx, by rw [← placed.1, ← placed.2 x hx, eq]⟩)
    obtain ⟨nd, size⟩ := ih distinct.2 placed.2 seq.2 halt.2
    cases send : dst a with
    | none =>
      have all : (tail.filterMap dst).length = tail.length := by
        apply List.filterMap_length_eq_length.mpr
        intro x hx
        cases e : dst x with
        | some => rfl
        | none => exact False.elim (fresh x hx ((halt.1 send).trans (halt.2 x hx e).symm))
      rw [List.filterMap_cons_none send, List.length_cons, all]
      exact ⟨nd, Nat.le_refl _⟩
    | some b =>
      rw [List.filterMap_cons_some send, List.nodup_cons]
      refine ⟨⟨?_, nd⟩, Nat.succ_le_succ size⟩
      intro hb
      obtain ⟨x, hx, e⟩ := List.mem_filterMap.mp hb
      exact fresh x hx (Nat.succ.inj ((seq.1 b send).symm.trans (seq.2 x hx b e)))

/-- Recover the exact continuation permutation from lookup membership.
The order table is addressed by logical step, and the physical slots
are fixed by the layout independently of the step values. -/
theorem of_lookups
    (initial : rank root = 0)
    (distinct : (rows.map slot).Nodup)
    (placed : ∀ a ∈ rows, order (rank (src a)) = slot a)
    (seq : ∀ a ∈ rows, ∀ b, dst a = some b → rank b = rank (src a) + 1)
    (halt : ∀ a ∈ rows, dst a = none → rank (src a) = last)
    (lookups : (root :: rows.filterMap dst) ⊆ rows.map src) :
    (root :: rows.filterMap dst).Perm (rows.map src) := by
  obtain ⟨nd, size⟩ := sends rank distinct placed seq halt
  refine exhaust (List.nodup_cons.mpr ⟨?_, nd⟩) lookups ?_
  · intro mem
    obtain ⟨a, ha, e⟩ := List.mem_filterMap.mp mem
    have := seq a ha root e
    omega
  · rw [List.length_map, List.length_cons]
    exact size

#assert_std_axioms of_lookups
end SolanaLift.Cfg.Links
