-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Policy.StatefulGuardrail

/-!
# `Dsig.Policy.GuardrailTree` — the accumulator of state commitments

A binary tree of digests of a fixed depth; leaves not there yet are `zeroDigest`. `treeFold` is the
root an authentication path gives a leaf. `tree_extract`: a path that ends in a tree's root starts at
the tree's leaf of the path's index, or two of the node inputs the path and the tree hash collide.
-/

namespace Dsig.Policy.StatefulGuardrail

set_option autoImplicit false

def zeroDigest : Digest := [0#64, 0#64, 0#64, 0#64]

def nodeInput (l r : Digest) : Query := (nodeTag, l ++ r)

/-- One step of a path: whether the running digest is the right child, and its sibling. -/
abbrev PathStep := Bool × Digest

def stepInput (cur : Digest) (s : PathStep) : Query := if s.1 then nodeInput s.2 cur else nodeInput cur s.2

def treeFold (H : Hash) (leaf : Digest) (steps : List PathStep) : Digest :=
  steps.foldl (fun cur s => H (stepInput cur s)) leaf

/-- The inputs a path hashes, from the leaf up. -/
def foldInputs (H : Hash) : Digest → List PathStep → List Query
  | _, [] => []
  | cur, s :: rest => stepInput cur s :: foldInputs H (H (stepInput cur s)) rest

theorem foldInputs_append (H : Hash) : ∀ (a b : List PathStep) (cur : Digest),
    foldInputs H cur (a ++ b) = foldInputs H cur a ++ foldInputs H (treeFold H cur a) b
  | [], _, _ => rfl
  | s :: a, b, cur => by
    rw [List.cons_append, foldInputs, foldInputs, foldInputs_append H a b, List.cons_append]; rfl

/-- The leaf index a path's directions spell, least significant first. -/
def pathIndex : List Bool → Nat
  | [] => 0
  | b :: bs => b.toNat + 2 * pathIndex bs

theorem pathIndex_lt : ∀ bs : List Bool, pathIndex bs < 2 ^ bs.length
  | [] => by decide
  | b :: bs => by
    have ih := pathIndex_lt bs
    simp only [pathIndex, List.length_cons, Nat.pow_succ]
    cases b <;> simp <;> omega

theorem pathIndex_snoc : ∀ (bs : List Bool) (b : Bool), pathIndex (bs ++ [b]) = pathIndex bs + b.toNat * 2 ^ bs.length
  | [], b => by cases b <;> rfl
  | x :: bs, b => by
    simp only [List.cons_append, pathIndex, pathIndex_snoc bs b, List.length_cons, Nat.pow_succ]
    cases b <;> simp <;> omega

/-- The node of height `d` at index `i`. -/
def treeNode (H : Hash) (leaves : List Digest) : Nat → Nat → Digest
  | 0, i => leaves.getD i zeroDigest
  | d + 1, i => H (nodeInput (treeNode H leaves d (2 * i)) (treeNode H leaves d (2 * i + 1)))

def treeRoot (H : Hash) (depth : Nat) (leaves : List Digest) : Digest := treeNode H leaves depth 0

/-- The node inputs of the tree below node `i` of height `d`. -/
def treeInputs (H : Hash) (leaves : List Digest) : Nat → Nat → List Query
  | 0, _ => []
  | d + 1, i => nodeInput (treeNode H leaves d (2 * i)) (treeNode H leaves d (2 * i + 1)) ::
      (treeInputs H leaves d (2 * i) ++ treeInputs H leaves d (2 * i + 1))

/-- A hash into four words. -/
def Hash.Four (H : Hash) : Prop := ∀ q, (H q).length = 4

theorem treeNode_length {H : Hash} (hH : H.Four) {leaves : List Digest} (hl : ∀ l ∈ leaves, l.length = 4) :
    ∀ d i, (treeNode H leaves d i).length = 4
  | 0, i => by
    rw [treeNode, List.getD_eq_getElem?_getD]
    cases h : leaves[i]? with
    | none => rfl
    | some l => exact hl l (List.mem_of_getElem? h)
  | _ + 1, _ => hH _

theorem treeFold_length {H : Hash} (hH : H.Four) : ∀ (steps : List PathStep) (leaf : Digest),
    leaf.length = 4 → (treeFold H leaf steps).length = 4
  | [], _, h => h
  | _ :: rest, _, _ => treeFold_length hH rest _ (hH _)

theorem snoc_of_length {α : Type} {xs : List α} {n : Nat} (h : xs.length = n + 1) :
    ∃ init last, xs = init ++ [last] ∧ init.length = n := by
  have hne : xs ≠ [] := fun e => by simp [e] at h
  exact ⟨xs.dropLast, xs.getLast hne, (List.dropLast_concat_getLast hne).symm, by simp [h]⟩

/-- **A path into a tree's root opens the tree's leaf at its index**, or two of the node inputs that
the path and the tree hash collide. -/
theorem tree_extract {H : Hash} (hH : H.Four) {leaves : List Digest} (hl : ∀ l ∈ leaves, l.length = 4) :
    ∀ (d : Nat) (steps : List PathStep) (leaf : Digest) (i : Nat), steps.length = d →
      leaf.length = 4 → (∀ s ∈ steps, s.2.length = 4) →
      treeFold H leaf steps = treeNode H leaves d i →
      leaf = leaves.getD (i * 2 ^ d + pathIndex (steps.map Prod.fst)) zeroDigest ∨
        CollisionIn H (foldInputs H leaf steps ++ treeInputs H leaves d i)
  | 0, steps, leaf, i, hlen, _, _, hroot => by
    obtain rfl := List.eq_nil_of_length_eq_zero hlen
    left
    simpa [treeFold, treeNode, pathIndex] using hroot
  | d + 1, steps, leaf, i, hlen, hleaf, hsib, hroot => by
    obtain ⟨init, ⟨dir, sib⟩, rfl, hinit⟩ := snoc_of_length hlen
    have hs4 : sib.length = 4 := hsib (dir, sib) (List.mem_append_right _ (List.mem_singleton.2 rfl))
    have hmid := treeFold_length hH init leaf hleaf
    have hn := treeNode_length hH hl d
    rw [show treeFold H leaf (init ++ [(dir, sib)]) = H (stepInput (treeFold H leaf init) (dir, sib)) by
      simp [treeFold]] at hroot
    have hin : foldInputs H leaf (init ++ [(dir, sib)]) =
        foldInputs H leaf init ++ [stepInput (treeFold H leaf init) (dir, sib)] := foldInputs_append H init _ leaf
    have hfst : (init.map Prod.fst).length = d := by rw [List.length_map, hinit]
    rw [List.map_append, List.map_singleton, pathIndex_snoc, hfst, hin]
    rcases eq_or_collisionIn (H := H)
        (qs := foldInputs H leaf init ++ [stepInput (treeFold H leaf init) (dir, sib)] ++ treeInputs H leaves (d + 1) i)
        (List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton.2 rfl)))
        (List.mem_append_right _ (List.mem_cons_self ..)) hroot with he | hc
    · have sub : ∀ k, (k = 2 * i ∨ k = 2 * i + 1) → ∀ q ∈ foldInputs H leaf init ++ treeInputs H leaves d k,
          q ∈ foldInputs H leaf init ++ [stepInput (treeFold H leaf init) (dir, sib)] ++ treeInputs H leaves (d + 1) i := by
        intro k hk q hq
        rcases List.mem_append.1 hq with hq | hq
        · exact List.mem_append_left _ (List.mem_append_left _ hq)
        · refine List.mem_append_right _ (List.mem_cons_of_mem _ ?_)
          rcases hk with rfl | rfl
          · exact List.mem_append_left _ hq
          · exact List.mem_append_right _ hq
      have hsib' : ∀ s ∈ init, s.2.length = 4 := fun s hs => hsib s (List.mem_append_left _ hs)
      have hw := congrArg Prod.snd he
      cases dir with
      | false =>
        have hm : treeFold H leaf init = treeNode H leaves d (2 * i) :=
          (List.append_inj hw (hmid.trans (hn _).symm)).1
        rcases tree_extract hH hl d init leaf (2 * i) hinit hleaf hsib' hm with h | hc
        · left
          rw [h]; congr 1
          rw [Nat.pow_succ, Nat.mul_comm 2 i, Nat.mul_assoc, Nat.mul_comm 2 (2 ^ d)]; simp
        · exact .inr (hc.mono (sub _ (.inl rfl)))
      | true =>
        have hm : treeFold H leaf init = treeNode H leaves d (2 * i + 1) :=
          (List.append_inj hw (hs4.trans (hn _).symm)).2
        rcases tree_extract hH hl d init leaf (2 * i + 1) hinit hleaf hsib' hm with h | hc
        · left
          rw [h]; congr 1
          rw [Nat.pow_succ, Nat.add_mul, Nat.mul_comm 2 i, Nat.mul_assoc, Nat.mul_comm 2 (2 ^ d)]
          simp; omega
        · exact .inr (hc.mono (sub _ (.inr rfl)))
    · exact .inr hc

#assert_std_axioms Dsig.Policy.StatefulGuardrail.tree_extract

end Dsig.Policy.StatefulGuardrail
