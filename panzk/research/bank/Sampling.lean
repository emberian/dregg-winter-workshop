-- SPDX-License-Identifier: Apache-2.0 OR MIT
import Std

/-!
The Run10 sampling adapter checks membership and exact cardinality using
two bitmaps. Merkle traversal separately checks strictly increasing keys.
Model a bitmap by the list of keys whose bit was set for the first time.
No random-oracle, hash binding or Solidity refinement claim.
-/
namespace BankSampling
set_option autoImplicit false

def mark (seen : List Nat) (q : Nat) : List Nat :=
  if q ∈ seen then seen else q :: seen

theorem mark_count (seen : List Nat) (q : Nat) :
    (mark seen q).length = seen.length + (if q ∈ seen then 0 else 1) := by
  unfold mark
  split <;> simp_all

theorem marks (draws seen : List Nat) (i : Nat) :
    i ∈ draws.foldl mark seen ↔ i ∈ draws ∨ i ∈ seen := by
  induction draws generalizing seen with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldl_cons, ih, List.mem_cons]
    by_cases h : x ∈ seen
    · simp only [mark, h]
      grind
    · simp only [mark, h]
      grind

structure Checked (draws entries : List Nat) : Prop where
  sorted : entries.Pairwise (· < ·)
  count : entries.length = (draws.foldl mark []).length
  member : entries ⊆ draws.foldl mark []

/-- A missing query would allow one more distinct entry in a full set. -/
theorem Checked.exactly {draws entries : List Nat} (h : Checked draws entries) (q : Nat) :
    q ∈ entries ↔ q ∈ draws := by
  have hm : q ∈ draws.foldl mark [] ↔ q ∈ draws := by simp [marks]
  refine ⟨fun e => hm.mp (h.member e), fun e => ?_⟩
  apply Classical.byContradiction
  intro missing
  have nd : entries.Nodup := h.sorted.imp (fun lt => Nat.ne_of_lt lt)
  have larger : (q :: entries).Nodup := List.nodup_cons.mpr ⟨missing, nd⟩
  have sub : q :: entries ⊆ draws.foldl mark [] := by
    intro i hi
    rcases List.mem_cons.mp hi with rfl | hi
    · exact hm.mpr e
    · exact h.member hi
  have le := larger.length_le_of_subset sub
  simp [h.count] at le
  omega

/-- The second set is exactly the image of the accepted first set.
Repeated draws and many-to-one folds need no special case. -/
theorem fold_coverage {draws first second : List Nat}
    (a : Checked draws first) (b : Checked (draws.map (· / 8)) second) (q : Nat) :
    q ∈ second ↔ ∃ p ∈ first, p / 8 = q := by
  simp only [b.exactly, List.mem_map, a.exactly]

/-- The bitmaps occupy disjoint words and a key can be recovered from
its word and bit. The contract masks each initial draw to 16 bits. -/
theorem bitmap_bounds (q : Nat) (h : q < 65536) :
    q / 256 < 256 ∧ 256 ≤ 256 + (q / 8) / 256 ∧ 256 + (q / 8) / 256 < 288 ∧
    256 * (q / 256) + q % 256 = q ∧ 256 * (q / 8 / 256) + (q / 8) % 256 = q / 8 := by
  omega

/-- The EVM reads a big-endian three-byte prefix. Rust interprets the
same bytes as a little-endian draw and asks for twenty low zero bits. -/
theorem grind_mask (a b c : BitVec 8) :
    ((a ++ b ++ c) &&& (0xffff0f : BitVec 24) = 0) ↔
    ((c ++ b ++ a) &&& (0x0fffff : BitVec 24) = 0) := by
  have splitZero {m n : Nat} (x : BitVec m) (y : BitVec n) :
      x ++ y = 0 ↔ x = 0 ∧ y = 0 := by
    constructor
    · intro h
      have low := congrArg (fun z : BitVec (m+n) => z.setWidth n) h
      have hy : y = 0 := by
        rw [BitVec.setWidth_append_eq_right] at low
        simpa using low
      subst y
      exact ⟨(BitVec.append_left_inj (0 : BitVec n)).mp (by simpa using h), rfl⟩
    · rintro ⟨rfl, rfl⟩
      exact BitVec.zero_append_zero
  change ((a ++ b ++ c) &&& (255#8 ++ 255#8 ++ 15#8) = (0 : BitVec 24)) ↔
         ((c ++ b ++ a) &&& (15#8 ++ 255#8 ++ 255#8) = (0 : BitVec 24))
  simp only [BitVec.and_append, splitZero]
  grind

end BankSampling
