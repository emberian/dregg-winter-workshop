-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Tactics.StdAxioms

/-!
# `PanZk.Zkvm.SbpfRam`: a table whose records name their predecessors is a memory

The RAM argument of `PanZk.Zkvm.SbpfChiplets`. Record `i` holds an address, the value there after
it, the index `prev` of an earlier record and the index `next` of a later one. The first `nd`
records are the touched words before the run, each address once; the others are the accesses in
order. An access checks three things of the one record `prev` names: it is earlier, it has the same
address, and its `next` is this access. So no two accesses share a predecessor, and `prev` is the
latest record of the address (`access_reads_memory`). A record of an address whose `next` is `0` is
the last one (`final_is_memory`).
-/

namespace PanZk.Zkvm.SbpfRam

set_option autoImplicit false

structure Rec where
  addr : BitVec 64
  after : BitVec 64
  prev : Nat
  next : Nat

/-- The latest record of address `a` among the first `i`. -/
def latest (R : Nat → Rec) : Nat → BitVec 64 → Option Nat
  | 0, _ => none
  | i + 1, a => if (R i).addr = a then some i else latest R i a

/-- The memory after the first `i` records: each one stores `after` at `addr`. -/
def mem (R : Nat → Rec) : Nat → BitVec 64 → Option (BitVec 64)
  | 0, _ => none
  | i + 1, a => if (R i).addr = a then some (R i).after else mem R i a

/-- What the rows of the memory families check of the accesses `nd ≤ i < n`. -/
def Linked (R : Nat → Rec) (nd n : Nat) : Prop :=
  ∀ i, nd ≤ i → i < n →
    (R i).prev < i ∧ (R (R i).prev).addr = (R i).addr ∧ (R (R i).prev).next = i

/-- What the dictionary's increasing addresses give. -/
def Distinct (R : Nat → Rec) (nd : Nat) : Prop :=
  ∀ i j, i < nd → j < nd → (R i).addr = (R j).addr → i = j

theorem mem_eq_latest (R : Nat → Rec) (a : BitVec 64) :
    ∀ i, mem R i a = (latest R i a).map fun k => (R k).after
  | 0 => rfl
  | i + 1 => by
    simp only [mem, latest]
    split
    · rfl
    · exact mem_eq_latest R a i

private theorem latest_dict {R : Nat → Rec} {nd : Nat} (hd : Distinct R nd) :
    ∀ i, i ≤ nd → ∀ k, k < i → latest R i (R k).addr = some k
  | 0, _, k, hk => absurd hk (Nat.not_lt_zero k)
  | i + 1, hi, k, hk => by
    simp only [latest]
    split
    · rename_i h; rw [hd i k (by omega) (by omega) h]
    · rename_i h
      have : k ≠ i := fun e => h (by rw [e])
      exact latest_dict hd i (by omega) k (by omega)

/-- Every record so far is the latest of its address or has a later one that names it. -/
private theorem latest_or_followed {R : Nat → Rec} {nd n : Nat} (hd : Distinct R nd) (hl : Linked R nd n) :
    ∀ i, nd ≤ i → i ≤ n → ∀ k, k < i →
      latest R i (R k).addr = some k ∨ (nd ≤ (R k).next ∧ (R k).next < i) := by
  intro i hi
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hi
  clear hi
  induction m with
  | zero => exact fun _ k hk => Or.inl (latest_dict hd nd (Nat.le_refl nd) k hk)
  | succ m ih =>
    intro hn k hk
    have hi : nd ≤ nd + m := by omega
    rw [show nd + (m + 1) = nd + m + 1 by omega] at hn hk ⊢
    generalize nd + m = i at *
    obtain ⟨hp, ha, hx⟩ := hl i hi (by omega)
    simp only [latest]
    by_cases hki : k = i
    · subst hki; simp
    have hk' : k < i := by omega
    split
    · rename_i h
      rcases ih (by omega) k hk' with hlat | hfol
      · have hlp : latest R i (R (R i).prev).addr = some (R i).prev := by
          rcases ih (by omega) (R i).prev hp with h' | h'
          · exact h'
          · omega
        rw [ha, h, hlat, Option.some.injEq] at hlp
        exact Or.inr (by rw [hlp, hx]; omega)
      · exact Or.inr ⟨hfol.1, by omega⟩
    · rcases ih (by omega) k hk' with hlat | hfol
      · exact Or.inl hlat
      · exact Or.inr ⟨hfol.1, by omega⟩

/-- **An access finds the memory's value.** The record an access names holds what the accesses
before it left at its address. -/
theorem access_reads_memory {R : Nat → Rec} {nd n : Nat} (hd : Distinct R nd) (hl : Linked R nd n)
    {i : Nat} (hi : nd ≤ i) (hn : i < n) : mem R i (R i).addr = some (R (R i).prev).after := by
  obtain ⟨hp, ha, hx⟩ := hl i hi hn
  rw [mem_eq_latest, ← ha]
  rcases latest_or_followed hd hl i hi (by omega) _ hp with h | h
  · rw [h]; rfl
  · omega

/-- **The dictionary's last value is the memory's.** A record without a successor holds what the
whole run left at its address. -/
theorem final_is_memory {R : Nat → Rec} {nd n : Nat} (hd : Distinct R nd) (hl : Linked R nd n)
    (h0 : 0 < nd) (hnd : nd ≤ n) {k : Nat} (hk : k < n) (hx : (R k).next = 0) :
    mem R n (R k).addr = some (R k).after := by
  rw [mem_eq_latest]
  rcases latest_or_followed hd hl n hnd (Nat.le_refl n) k hk with h | h
  · rw [h]; rfl
  · omega

end PanZk.Zkvm.SbpfRam

#assert_std_axioms
  PanZk.Zkvm.SbpfRam.access_reads_memory
  PanZk.Zkvm.SbpfRam.final_is_memory
