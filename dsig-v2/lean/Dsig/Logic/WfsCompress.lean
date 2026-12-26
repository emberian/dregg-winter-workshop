import Dsig.Tactics.StdAxioms

/-!
# Order-preserving compression of well-founded ranks

The high bit puts undefined atoms last. The low 64 bits hold the relevant
order within each group. In a binary radix tree, each fork counts keys sent
left. Summing these counts on right turns counts *all* strictly smaller keys,
including repetitions. Ties share a rank and may leave gaps.

Both passes count their own radix decisions. A decision compares a key with
the midpoint and traverses one edge. Insertion also rebuilds one fork. No
allocation proportional to the key universe is needed.
-/

namespace Dsig.Logic.WfsSingleRank

set_option autoImplicit false

private inductive Tree where
  | empty
  | fork (count : Nat) (left right : Tree)

namespace Tree

private def weight : Tree → Nat
  | .empty => 0
  | .fork n _ _ => n

private def lo : Tree → Tree
  | .empty => .empty
  | .fork _ l _ => l

private def hi : Tree → Tree
  | .empty => .empty
  | .fork _ _ r => r

private def mid (base d : Nat) := base + (1 <<< d)

private def put : Nat → Nat → Nat → Tree → Tree × Nat
  | 0, _, _, t => (t, 0)
  | d+1, base, x, t =>
    if x < mid base d then
      let (l, steps) := put d base x t.lo
      (.fork (t.weight + 1) l t.hi, steps + 1)
    else
      let (r, steps) := put d (mid base d) x t.hi
      (.fork t.weight t.lo r, steps + 1)

private def query : Nat → Nat → Nat → Tree → Nat × Nat
  | 0, _, _, _ => (0, 0)
  | d+1, base, y, t =>
    if y < mid base d then
      let (k, steps) := query d base y t.lo
      (k, steps + 1)
    else
      let (k, steps) := query d (mid base d) y t.hi
      (t.weight + k, steps + 1)

private theorem put_steps (d base x : Nat) (t : Tree) :
    (put d base x t).2 = d := by
  induction d generalizing base t with
  | zero => rfl
  | succ d ih => simp only [put]; split <;> simp [ih]

private theorem query_steps (d base y : Nat) (t : Tree) :
    (query d base y t).2 = d := by
  induction d generalizing base t with
  | zero => rfl
  | succ d ih => simp only [query]; split <;> simp [ih]

private theorem query_empty (d base y : Nat) : (query d base y .empty).1 = 0 := by
  induction d generalizing base with
  | zero => rfl
  | succ d ih => simp only [query]; split <;> simp [lo, hi, weight, ih]

/-- An inserted key affects precisely the queries above it. -/
private theorem query_put (d base x y : Nat) (t : Tree)
    (hx : base ≤ x ∧ x < base + 2^d) (hy : base ≤ y ∧ y < base + 2^d) :
    (query d base y (put d base x t).1).1 =
      (query d base y t).1 + if x < y then 1 else 0 := by
  induction d generalizing base t with
  | zero =>
    simp only [Nat.pow_zero] at hx hy
    simp [query, show ¬x < y by omega]
  | succ d ih =>
    rw [Nat.two_pow_succ] at hx hy
    have hm : mid base d = base + 2^d := by simp [mid, Nat.one_shiftLeft]
    by_cases a : x < mid base d <;> by_cases b : y < mid base d <;>
      simp only [put, query, a, b, ↓reduceIte, lo, hi, weight]
    · exact ih base t.lo (by omega) (by omega)
    · rw [ite_eq_left (show x < y by omega)]
      omega
    · simp [show ¬x < y by omega]
    · rw [Nat.add_assoc]
      exact congrArg (t.weight + ·) (ih (mid base d) t.hi (by omega) (by omega))

private def addKey (d : Nat) (acc : Tree × Nat) (x : Nat) : Tree × Nat :=
  let (t, steps) := put d 0 x acc.1
  (t, acc.2 + steps)

private def addRank (d : Nat) (t : Tree) (acc : Array Nat × Nat) (x : Nat) :
    Array Nat × Nat :=
  let (k, steps) := query d 0 x t
  (acc.1.push k, acc.2 + steps)

private theorem addKey_steps (d : Nat) (xs : List Nat) (acc : Tree × Nat) :
    (xs.foldl (addKey d) acc).2 = acc.2 + xs.length * d := by
  induction xs generalizing acc with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldl_cons, ih]
    simp only [addKey, put_steps, List.length_cons, Nat.succ_mul]
    omega

private theorem addRank_steps (d : Nat) (t : Tree) (xs : List Nat) (acc : Array Nat × Nat) :
    (xs.foldl (addRank d t) acc).2 = acc.2 + xs.length * d := by
  induction xs generalizing acc with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldl_cons, ih]
    simp only [addRank, query_steps, List.length_cons, Nat.succ_mul]
    omega

private theorem query_fold (d y : Nat) (xs : List Nat) (acc : Tree × Nat)
    (hx : ∀ x ∈ xs, x < 2^d) (hy : y < 2^d) :
    (query d 0 y (xs.foldl (addKey d) acc).1).1 =
      (query d 0 y acc.1).1 + xs.countP (· < y) := by
  induction xs generalizing acc with
  | nil => simp
  | cons x xs ih =>
    rw [List.forall_mem_cons] at hx
    rw [List.foldl_cons, ih _ hx.2, List.countP_cons]
    simp only [addKey, query_put d 0 x y acc.1 (by simpa using hx.1) (by simpa using hy),
      decide_eq_true_eq]
    omega

private theorem addRank_result (d : Nat) (t : Tree) (xs : List Nat) (acc : Array Nat × Nat) :
    (xs.foldl (addRank d t) acc).1.toList =
      acc.1.toList ++ xs.map (fun x => (query d 0 x t).1) := by
  induction xs generalizing acc with
  | nil => simp
  | cons x xs ih => simp [ih, addRank]

end Tree

open Tree

/-- The output array and the number of radix decisions in the two passes. -/
def compressMeasured (n : Nat) (key : Nat → Nat) : Array Nat × Nat :=
  let xs := (List.range n).map key
  let (t, steps) := xs.foldl (addKey 65) (.empty, 0)
  xs.foldl (addRank 65 t) (Array.emptyWithCapacity n, steps)

/-- Rank each key by the number of strictly smaller input keys. -/
def compress (n : Nat) (key : Nat → Nat) : Array Nat :=
  (compressMeasured n key).1

/-- Each key contributes 65 radix decisions in each pass. -/
theorem compress_cost (n : Nat) (key : Nat → Nat) :
    (compressMeasured n key).2 = 130 * n := by
  simp only [compressMeasured, addRank_steps, addKey_steps, List.length_map, List.length_range]
  omega

private theorem compress_list (n : Nat) (key : Nat → Nat) (h : ∀ a, a < n → key a < 2^65) :
    (compress n key).toList =
      (List.range n).map fun a => ((List.range n).map key).countP (· < key a) := by
  simp only [compress, compressMeasured, addRank_result, List.map_map, Function.comp_def]
  apply List.map_congr_left
  intro i hi
  rw [query_fold _ _ _ _ _ (h i (List.mem_range.mp hi)), query_empty, Nat.zero_add]
  intro x hx
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
  exact h a (List.mem_range.mp ha)

/-- Concrete index semantics, including duplicate keys. -/
theorem compress_getD (n : Nat) (key : Nat → Nat) (h : ∀ a, a < n → key a < 2^65)
    (a : Nat) (ha : a < n) :
    (compress n key).getD a 0 = ((List.range n).map key).countP (· < key a) := by
  rw [Array.getD_eq_getD_getElem?, ← Array.getElem?_toList, compress_list n key h,
    List.getElem?_map, List.getElem?_range ha]
  rfl

private theorem count_lt {xs : List Nat} {x y : Nat} (hx : x ∈ xs) (hlt : x < y) :
    xs.countP (· < x) < xs.countP (· < y) := by
  rw [← show (xs.filter (· < y)).countP (· < x) = xs.countP (· < x) from by
    rw [List.countP_filter]
    apply List.countP_congr
    intro a _
    simp
    omega]
  rw [List.countP_eq_length_filter, List.countP_eq_length_filter]
  apply List.length_filter_lt_length_iff_exists.mpr
  exact ⟨x, List.mem_filter.mpr ⟨hx, by simpa using hlt⟩, by simp⟩

/-- Compression preserves and reflects strict order, within the atom budget. -/
theorem compress_spec (n : Nat) (key : Nat → Nat) (h : ∀ a, a < n → key a < 2^65) :
    (compress n key).size = n ∧
    (∀ a, a < n → (compress n key).getD a 0 < n) ∧
    (∀ a, a < n → ∀ b, b < n →
      ((compress n key).getD a 0 < (compress n key).getD b 0 ↔ key a < key b)) := by
  have mem : ∀ i, i < n → key i ∈ (List.range n).map key :=
    fun i hi => List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [← Array.length_toList, compress_list n key h, List.length_map, List.length_range]
  · intro a ha
    rw [compress_getD n key h a ha, List.countP_eq_length_filter]
    have ht := (List.length_filter_lt_length_iff_exists
      (p := fun x => decide (x < key a))).mpr ⟨key a, mem a ha, by simp⟩
    simpa using ht
  · intro a ha b hb
    rw [compress_getD n key h a ha, compress_getD n key h b hb]
    refine ⟨fun hlt => ?_, count_lt (mem a ha)⟩
    apply Decidable.byContradiction
    intro hn
    refine Nat.not_le.mpr hlt (List.countP_mono_left ?_)
    intro x _ hx
    simp at hx ⊢
    omega

#assert_std_axioms compress_spec compress_cost compress_getD

end Dsig.Logic.WfsSingleRank
