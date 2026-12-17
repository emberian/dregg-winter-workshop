-- SPDX-License-Identifier: Apache-2.0 OR MIT
import Jaune

/-!
# Memory as Jaune's reads see it, byte by byte

`mb m j` is the byte at `j` as every `Jaune.Memory.read` sees it. `read_eq` and `mb_write`
reduce Jaune's array-backed reads and writes to it.
-/

namespace Dreggference.Evm
open Jaune
set_option autoImplicit false

/-- The byte at `j` as every Jaune memory read sees it. -/
def mb (m : Memory) (j : Nat) : UInt8 := m.data.getD j 0

theorem mb_extend (m : Memory) (i n : Nat) : mb (m.extend i n) = mb m := rfl

private theorem sliceD_go (xs : Array UInt8) (acc : List UInt8) (i n : Nat) :
    Jaune.Array.sliceD.go xs acc i n 0 = (List.range n).map (fun k => xs.getD (i + k) 0) ++ acc := by
  induction n generalizing acc with
  | zero => rfl
  | succ n ih =>
    rw [Jaune.Array.sliceD.go, ih, List.range_succ, List.map_append, List.append_assoc]
    rfl

theorem read_eq (m : Memory) (i n : Nat) :
    (m.read i n).1 = (List.range n).map (fun k => mb m (i + k)) := by
  simp only [Memory.read, Jaune.Array.sliceD, sliceD_go, List.append_nil, mb]

private theorem getD_set (xs : Array UInt8) (n j : Nat) (y : UInt8) (h : n < xs.size) :
    (xs.set n y h).getD j 0 = if j = n then y else xs.getD j 0 := by
  by_cases e : j = n
  · subst e; simp [Array.getD, h]
  · simp [Array.getD, e, Ne.symm e, Array.getElem_set]

private theorem getD_writeIfInBounds (bs : List UInt8) (xs : Array UInt8) (n j : Nat) :
    (Jaune.Array.writeIfInBounds xs n bs).getD j 0 =
      if n ≤ j ∧ j < n + bs.length ∧ j < xs.size then bs.getD (j - n) 0 else xs.getD j 0 := by
  induction bs generalizing xs n with
  | nil =>
    simp only [Jaune.Array.writeIfInBounds, List.length_nil, Nat.add_zero]
    rw [ite_eq_right (by omega)]
  | cons y ys ih =>
    rw [Jaune.Array.writeIfInBounds]
    split
    · rename_i h
      rw [ih, getD_set _ _ _ _ h, Array.size_set]
      by_cases e : j = n
      · subst e; simp [h]; intro h1; omega
      · by_cases lo : n + 1 ≤ j
        · have : j - n = (j - (n+1)) + 1 := by omega
          simp only [List.length_cons, this, List.getD_cons_succ, e, ite_false]
          by_cases w : j < n + 1 + ys.length ∧ j < xs.size
          · simp [lo, w, show n ≤ j by omega, show j < n + (ys.length + 1) by omega]
          · simp only [lo, w, ite_false, true_and]
            split
            · rename_i k; exfalso; exact w ⟨by omega, k.2.2⟩
            · rfl
        · have : ¬ n ≤ j := by omega
          simp [this, lo, e]
    · rename_i h
      have : ¬ (n ≤ j ∧ j < n + (ys.length + 1) ∧ j < xs.size) := by omega
      simp [this]

private theorem getD_copy (src dst : Array UInt8) (j : Nat) (hz : ∀ k, dst.getD k 0 = 0)
    (hs : src.size ≤ dst.size) :
    (Jaune.Array.copyIfInBounds src dst).getD j 0 = src.getD j 0 := by
  have key : ∀ (l : List UInt8) (a : Array UInt8) (n : Nat),
      (List.foldl (fun (ysn : Array UInt8 × Nat) x => (ysn.fst.setIfInBounds ysn.snd x, ysn.snd + 1))
        (a, n) l).fst.getD j 0 =
        if n ≤ j ∧ j < n + l.length ∧ j < a.size then l.getD (j - n) 0 else a.getD j 0 := by
    intro l
    induction l with
    | nil =>
      intro a n
      simp only [List.foldl_nil, List.length_nil, Nat.add_zero]
      rw [ite_eq_right (by omega)]
    | cons y ys ih =>
      intro a n
      rw [List.foldl_cons, ih]
      have hsz : (a.setIfInBounds n y).size = a.size := Array.size_setIfInBounds
      rw [hsz]
      have hset : (a.setIfInBounds n y).getD j 0 = if j = n ∧ n < a.size then y else a.getD j 0 := by
        by_cases e : j = n
        · subst e
          by_cases h : j < a.size
          · simp [Array.getD, h, Array.setIfInBounds]
          · simp [Array.getD, h, Array.setIfInBounds]
        · simp [Array.getD, e, Array.setIfInBounds]
          split
          · simp [Array.getElem_set, Ne.symm e]
          · rfl
      rw [hset]
      by_cases e : j = n
      · subst e; simp; intro h1; omega
      · by_cases lo : n + 1 ≤ j
        · have : j - n = (j - (n+1)) + 1 := by omega
          simp only [List.length_cons, this, List.getD_cons_succ, e, false_and, ite_false]
          by_cases w : j < n + 1 + ys.length ∧ j < a.size
          · simp [lo, w, show n ≤ j by omega, show j < n + (ys.length + 1) by omega]
          · simp only [lo, w, ite_false, true_and]
            split
            · rename_i k; exfalso; exact w ⟨by omega, k.2.2⟩
            · rfl
        · have : ¬ n ≤ j := by omega
          simp [this, lo, e]
  unfold Jaune.Array.copyIfInBounds
  dsimp only
  rw [← Array.foldl_toList, key]
  simp only [Nat.zero_le, true_and, Nat.zero_add, Array.length_toList, Nat.sub_zero]
  by_cases h : j < src.size
  · have h2 : j < dst.size := by omega
    simp [h, h2, Array.getD, List.getD]
  · simp only [h, false_and, ite_false, hz]
    simp [Array.getD, h]

theorem le_ceil32 (n : Nat) : n ≤ ceil32 n := by
  unfold ceil32; split <;> omega

theorem mb_write (m : Memory) (i : Nat) (bs : List UInt8) (j : Nat) :
    mb (m.write i bs) j = if i ≤ j ∧ j < i + bs.length then bs.getD (j - i) 0 else mb m j := by
  cases bs with
  | nil => simp only [Memory.write, List.length_nil, Nat.add_zero]; rw [ite_eq_right (by omega)]
  | cons b bs =>
    unfold mb
    simp only [Memory.write]
    have rep : ∀ N k, (Array.replicate N (0 : UInt8)).getD k 0 = 0 := by
      intro N k; simp [Array.getD]
    split
    · split
      · rename_i fits inside
        rw [getD_writeIfInBounds]
        by_cases w : i ≤ j ∧ j < i + (b :: bs).length
        · simp [w, show j < m.data.size by omega]
        · simp only [w, ite_false]
          split
          · rename_i k; exact absurd ⟨k.1, k.2.1⟩ w
          · rfl
      · rename_i fits outside
        rw [getD_writeIfInBounds, Array.size_copyIfInBounds, Array.size_replicate,
          getD_copy _ _ _ (rep _) (by simp only [Array.size_replicate, List.length_cons] at *; omega)]
        by_cases w : i ≤ j ∧ j < i + (b :: bs).length
        · simp [w]
        · simp only [w, ite_false]
          split
          · rename_i k; exact absurd ⟨k.1, k.2.1⟩ w
          · rfl
    · rename_i fits
      rw [getD_writeIfInBounds, Array.size_copyIfInBounds, Array.size_replicate,
        getD_copy _ _ _ (rep _) (by have := m.wf; have := le_ceil32 (i + (b :: bs).length); simp only [Array.size_replicate, List.length_cons] at *; omega)]
      by_cases w : i ≤ j ∧ j < i + (b :: bs).length
      · have := le_ceil32 (i + (b :: bs).length)
        simp only [List.length_cons] at this w
        simp [w, show j < ceil32 (i + (bs.length + 1)) by omega]
      · simp only [w, ite_false]
        split
        · rename_i k; exact absurd ⟨k.1, k.2.1⟩ w
        · rfl


end Dreggference.Evm
