-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredBook.Commit

/-!
# The blocks that are hashed for a chain and for a tree, as lists

A statement that ends in "or two blocks that were hashed collide" says which blocks: a list that is computed from what the statement is of (`Queries`). `Covers.chain`, `Covers.tree`: over such a list the
premises `ChainIn` and `TreeIn` are met. `Covers.map`, `Covers.set`: and `WholeIn` and `SetIn`, over the lists of a map's trees.
-/

namespace PanZk.Zkvm.SolanaSquared.Book

set_option autoImplicit false

abbrev Queries := List (Dg × Dg)

def chainInputs (H : Comp) : Dg → List Dg → Queries
  | _, [] => []
  | x, y :: ys => (x,y) :: chainInputs H (H x y) ys

def treeInputs (H : Comp) : Nat → (Nat → Dg) → Queries
  | 0, _ => []
  | n+1, f => ((List.range (2^n)).map fun i => (f (2*i), f (2*i+1))) ++ treeInputs H n (up H f)

def Covers (Q : Asked) (qs : Queries) : Prop := ∀ a b, (a,b) ∈ qs → Q a b

variable {H : Comp} {Q : Asked}

theorem Covers.split {xs ys : Queries} (h : Covers Q (xs ++ ys)) : Covers Q xs ∧ Covers Q ys :=
  ⟨fun a b hm => h a b (List.mem_append_left _ hm), fun a b hm => h a b (List.mem_append_right _ hm)⟩

theorem Covers.chain : ∀ {ys : List Dg} {x}, Covers Q (chainInputs H x ys) → ChainIn H Q x ys
  | [], _, _ => True.intro
  | y :: _, x, h => ⟨h x y List.mem_cons_self, Covers.chain fun a b hm => h a b (List.mem_cons_of_mem _ hm)⟩

theorem Covers.tree : ∀ {n f}, Covers Q (treeInputs H n f) → TreeIn H Q n f
  | 0, _, _ => True.intro
  | n+1, f, h => by
    rw [treeInputs] at h
    exact ⟨fun i hi => h.split.1 _ _ (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩), Covers.tree h.split.2⟩

open Classical in
/-- The blocks of the trees under a leaf (`CellIn`). -/
noncomputable def cellInputs (H : Comp) : Nat → Nat → (Nat → Dg) → Queries
  | 0, _, _ => []
  | n + 1, q, f => if Two f then (Dg.zero, level H n q f) :: (treeInputs H 32 (fun d => cell H n (q + 1) (only H q d f)) ++
      (List.range (2 ^ 32)).flatMap fun d => cellInputs H n (q + 1) (only H q d f)) else []

/-- The blocks of a map's trees (`WholeIn`). -/
noncomputable def mapInputs (H : Comp) (f : Nat → Dg) : Queries :=
  treeInputs H 32 (fun d => cell H 7 1 (only H 0 d f)) ++ (List.range (2 ^ 32)).flatMap fun d => cellInputs H 7 1 (only H 0 d f)

/-- No key has a digit past 32 bits. -/
theorem only_past {q d : Nat} {f : Nat → Dg} (h : ¬ d < 2 ^ 32) : ¬ Two (only H q d f) := fun ⟨i, _, _, hi, _⟩ =>
  h ((only_ne hi).1 ▸ digit_lt q (placeOf H i))

theorem Covers.cell : ∀ {n q : Nat} {f : Nat → Dg}, Covers Q (cellInputs H n q f) → CellIn H Q n q f
  | 0, _, _, _ => trivial
  | n + 1, q, f, h => fun t => by
    rw [cellInputs, ite_eq_left t] at h
    have rest : Covers Q _ := fun a b m => h a b (List.mem_cons_of_mem _ m)
    refine ⟨h _ _ List.mem_cons_self, rest.split.1.tree, fun d => ?_⟩
    by_cases hd : d < 2 ^ 32
    · exact Covers.cell fun a b m => rest.split.2 a b (List.mem_flatMap.2 ⟨d, List.mem_range.2 hd, m⟩)
    · exact .of_not_two (only_past hd)

theorem Covers.map {f : Nat → Dg} (vals : ∀ i, f i ≠ Dg.zero → Val H Q i (f i)) (h : Covers Q (mapInputs H f)) : WholeIn H Q f := by
  refine ⟨vals, h.split.1.tree, fun d => ?_⟩
  by_cases hd : d < 2 ^ 32
  · exact Covers.cell fun a b m => h.split.2 a b (List.mem_flatMap.2 ⟨d, List.mem_range.2 hd, m⟩)
  · exact .of_not_two (only_past hd)

theorem accLeaf_vals {l : Ledger} (h : ∀ e ∈ l, ChainIn H Q Dg.zero (enc e.1 e.2)) : ∀ i, accLeaf H l i ≠ Dg.zero → Val H Q i (accLeaf H l i) := by
  intro i hi
  unfold accLeaf at hi ⊢
  split at hi
  · rename_i e f
    obtain rfl : slot e.1 = i := by simpa using List.find?_some f
    exact enc_val (h e (List.mem_of_find?_eq_some f))
  · exact absurd rfl hi

theorem setLeaf_vals {l : List Digest} (h : ∀ x ∈ l, ChainIn H Q Dg.zero (regL x)) : ∀ i, setLeaf H l i ≠ Dg.zero → Val H Q i (setLeaf H l i) := by
  intro i hi
  unfold setLeaf at hi ⊢
  split at hi
  · rename_i x f
    obtain rfl : regNum x = i := by simpa using List.find?_some f
    exact entry_val (h x (List.mem_of_find?_eq_some f))
  · exact absurd rfl hi

/-- The blocks of a set's part of a commitment. -/
noncomputable def setInputs (H : Comp) (l : List Digest) : Queries := mapInputs H (setLeaf H l) ++ l.flatMap fun x => chainInputs H Dg.zero (regL x)

theorem Covers.set {l : List Digest} (h : Covers Q (setInputs H l)) : SetIn H Q l :=
  have recs : ∀ x ∈ l, ChainIn H Q Dg.zero (regL x) := fun x hx => Covers.chain fun a b m => h.split.2 a b (List.mem_flatMap.2 ⟨x, hx, m⟩)
  ⟨h.split.1.map (setLeaf_vals recs), recs⟩

end PanZk.Zkvm.SolanaSquared.Book
