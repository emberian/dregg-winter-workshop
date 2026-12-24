-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredBook.Commit

/-!
# The blocks that are hashed for a chain and for a tree, as lists

A statement that ends in "or two blocks that were hashed collide" says which blocks: a list that is computed from what the statement is of (`Queries`). `Covers.chain`, `Covers.tree`: over such a list the
premises `ChainIn` and `TreeIn` are met.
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

end PanZk.Zkvm.SolanaSquared.Book
