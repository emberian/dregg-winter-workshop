-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Tactics
import Dsig.Prelude.CollisionIn
import Dsig.Tactics.StdAxioms

/-!
# Openings of a binary Merkle tree

`merkleFoldNodeInputs` lists the pairs a path hashes, so a collision can be placed among them.
`treeRoot` is the root of the tree over the leaf digests `f 0 .. f (2^n - 1)` and `honestPath` the
path of a leaf in it.

* `merkleFold_same_index_eq_or_collision`: two paths of one length at one index with one root start
  from the same leaf digest, or two of the pairs they hash collide.
* `opening_of_tree`: a path to the root of a tree starts from the tree's own leaf digest, or two of
  the pairs hashed along it and along the leaf's `honestPath` collide.
-/

namespace Dreggference.MerkleOpening

open Dreggference.Tactics

set_option autoImplicit false

variable {D : Type}

/-- The `(left, right)` digest pairs `merkleFold nodeHash leaf idx path` passes to `nodeHash`. -/
def merkleFoldNodeInputs (nodeHash : D → D → D) :
    D → Nat → List D → List (D × D)
  | _, _, [] => []
  | leaf, idx, s :: r =>
    let pair := if idx % 2 = 0 then (leaf, s) else (s, leaf)
    pair :: merkleFoldNodeInputs nodeHash (nodeHash pair.1 pair.2) (idx / 2) r

/-- Two paths of equal length at one index with the same root start from the same leaf digest, or
two of the digest pairs hashed along those paths collide under `nodeHash`. -/
theorem merkleFold_same_index_eq_or_collision (nodeHash : D → D → D) :
    ∀ (p₁ p₂ : List D) (leaf₁ leaf₂ : D) (idx : Nat),
      p₁.length = p₂.length →
      merkleFold nodeHash leaf₁ idx p₁ = merkleFold nodeHash leaf₂ idx p₂ →
      leaf₁ = leaf₂ ∨
        Dsig.CollisionIn (fun p => nodeHash p.1 p.2)
          (merkleFoldNodeInputs nodeHash leaf₁ idx p₁ ++
            merkleFoldNodeInputs nodeHash leaf₂ idx p₂)
  | [], [], leaf₁, leaf₂, _, _, hEq => Or.inl hEq
  | _ :: _, [], _, _, _, hLen, _ => absurd hLen (by simp)
  | [], _ :: _, _, _, _, hLen, _ => absurd hLen (by simp)
  | s₁ :: r₁, s₂ :: r₂, leaf₁, leaf₂, idx, hLen, hEq => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hLen
    dsimp only [merkleFold] at hEq
    rcases merkleFold_same_index_eq_or_collision nodeHash r₁ r₂ _ _ (idx / 2) hLen hEq with hPar | hColl
    · by_cases hEven : idx % 2 = 0
      · rw [ite_eq_left hEven, ite_eq_left hEven] at hPar
        by_cases hl : leaf₁ = leaf₂
        · exact Or.inl hl
        · exact Or.inr ⟨(leaf₁, s₁),
            List.mem_append_left _ (by simp [merkleFoldNodeInputs, hEven]),
            (leaf₂, s₂),
            List.mem_append_right _ (by simp [merkleFoldNodeInputs, hEven]),
            fun e => hl (Prod.mk.inj e).1, hPar⟩
      · rw [ite_eq_right hEven, ite_eq_right hEven] at hPar
        by_cases hl : leaf₁ = leaf₂
        · exact Or.inl hl
        · exact Or.inr ⟨(s₁, leaf₁),
            List.mem_append_left _ (by simp [merkleFoldNodeInputs, hEven]),
            (s₂, leaf₂),
            List.mem_append_right _ (by simp [merkleFoldNodeInputs, hEven]),
            fun e => hl (Prod.mk.inj e).2, hPar⟩
    · refine Or.inr (hColl.mono fun p hp => ?_)
      by_cases hEven : idx % 2 = 0
      · rw [ite_eq_left hEven, ite_eq_left hEven] at hp
        simp only [merkleFoldNodeInputs, hEven, ↓reduceIte, List.mem_append, List.mem_cons] at hp ⊢
        rcases hp with hp | hp
        · exact .inl (.inr hp)
        · exact .inr (.inr hp)
      · rw [ite_eq_right hEven, ite_eq_right hEven] at hp
        simp only [merkleFoldNodeInputs, hEven, ↓reduceIte, List.mem_append, List.mem_cons] at hp ⊢
        rcases hp with hp | hp
        · exact .inl (.inr hp)
        · exact .inr (.inr hp)

/-! ## The tree of a list of leaf digests -/

/-- The level above the digests `f`. -/
def levelUp (nodeHash : D → D → D) (f : Nat → D) : Nat → D := fun i => nodeHash (f (2 * i)) (f (2 * i + 1))

/-- The root of the tree of depth `n` over the leaf digests `f 0 .. f (2^n - 1)`. -/
def treeRoot (nodeHash : D → D → D) : Nat → (Nat → D) → D
  | 0, f => f 0
  | n + 1, f => treeRoot nodeHash n (levelUp nodeHash f)

/-- The siblings of leaf `i` in that tree, from the leaf up. -/
def honestPath (nodeHash : D → D → D) : Nat → (Nat → D) → Nat → List D
  | 0, _, _ => []
  | n + 1, f, i => f (if i % 2 = 0 then i + 1 else i - 1) :: honestPath nodeHash n (levelUp nodeHash f) (i / 2)

theorem honestPath_length (nodeHash : D → D → D) :
    ∀ (n : Nat) (f : Nat → D) (i : Nat), (honestPath nodeHash n f i).length = n
  | 0, _, _ => rfl
  | n + 1, f, i => by rw [honestPath, List.length_cons, honestPath_length nodeHash n]

/-- A leaf's own path leads to the root. -/
theorem merkleFold_honestPath (nodeHash : D → D → D) :
    ∀ (n : Nat) (f : Nat → D) (i : Nat), i < 2 ^ n →
      merkleFold nodeHash (f i) i (honestPath nodeHash n f i) = treeRoot nodeHash n f
  | 0, f, i, h => by obtain rfl : i = 0 := by simpa using h
                     rfl
  | n + 1, f, i, h => by
    have hi : i / 2 < 2 ^ n := by rw [Nat.pow_succ] at h; omega
    have key : (if i % 2 = 0 then nodeHash (f i) (f (if i % 2 = 0 then i + 1 else i - 1))
        else nodeHash (f (if i % 2 = 0 then i + 1 else i - 1)) (f i)) = levelUp nodeHash f (i / 2) := by
      unfold levelUp
      by_cases m : i % 2 = 0
      · rw [ite_eq_left m, ite_eq_left m, show 2 * (i / 2) = i by omega]
      · rw [ite_eq_right m, ite_eq_right m, show 2 * (i / 2) = i - 1 by omega, show i - 1 + 1 = i by omega]
    rw [honestPath, merkleFold, key, treeRoot]
    exact merkleFold_honestPath nodeHash n _ _ hi

/-- **A path to the root of a tree opens the tree's own leaf**, or two of the pairs hashed along the
path presented and along the leaf's own path collide. -/
theorem opening_of_tree (nodeHash : D → D → D) {n : Nat} {f : Nat → D} {i : Nat} (hi : i < 2 ^ n) {leaf : D}
    {path : List D} (hLen : path.length = n) (hRoot : merkleFold nodeHash leaf i path = treeRoot nodeHash n f) :
    leaf = f i ∨
      Dsig.CollisionIn (fun p => nodeHash p.1 p.2)
        (merkleFoldNodeInputs nodeHash leaf i path ++
          merkleFoldNodeInputs nodeHash (f i) i (honestPath nodeHash n f i)) :=
  merkleFold_same_index_eq_or_collision nodeHash _ _ _ _ _ (hLen.trans (honestPath_length nodeHash n f i).symm)
    (hRoot.trans (merkleFold_honestPath nodeHash n f i hi).symm)

#assert_std_axioms merkleFold_same_index_eq_or_collision merkleFold_honestPath opening_of_tree

end Dreggference.MerkleOpening
