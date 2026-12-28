import Dsig.Spine.BinPcsPaths

/-!
# `Dsig.Spine.BinPcsMerge` — single-leaf openings under one root make one merged opening

A verifier that checks each query's path alone (a recursive key does, one draw a
lane) accepts the same leaves as `BinPcsVerify.rootFromOpening`, which opens the
distinct leaves of a tree together, unless `hashNode` collides.

* `merge_spec`: two pruned trees of one shape and one addressed hash, with no
  same-address collision among their nodes, merge into one with that hash, the
  union of their leaves, and nodes from theirs.
* `draws_merge`: if each draw's one-leaf opening reaches `R`, every nonempty
  strictly increasing set of the draws' `(index, digest)` pairs has a merged
  opening that reaches `R`, or `hashNode tree` has a same-address collision
  among the nodes of the draws' openings (`openingTree`).
-/

namespace Dsig.Spine.BinPcsMerge

set_option autoImplicit false

open Dsig.Spine.BinPcsVerify (Bytes MerkleSuite hashNode increasing rootFromOpening)
open Dsig.Spine.BinPcsPaths
open Dsig.Spine.BinPcsPaths.PTree
open Dsig.Emit.Duplex (Permutation)

variable [Permutation] {ms : MerkleSuite}

/-- Two pruned trees overlaid: a known subtree wins over an opaque one. -/
def merge : PTree → PTree → PTree
  | .hidden _, b => b
  | .leaf d, _ => .leaf d
  | .node l r, .node l' r' => .node (merge l l') (merge r r')
  | a, _ => a

theorem merge_node_hidden (l r : PTree) (d : Bytes) : merge (.node l r) (.hidden d) = .node l r := by
  simp [merge]

theorem merge_node_leaf (l r : PTree) (d : Bytes) : merge (.node l r) (.leaf d) = .node l r := by
  simp [merge]

theorem mem_leaves_node (k : Nat) (l r : PTree) (p : Nat × Bytes) :
    p ∈ (PTree.node l r).leaves (k + 1) ↔ p ∈ l.leaves k ∨ ∃ q ∈ r.leaves k, sh (2 ^ k) q = p := by
  simp [leaves, List.mem_map]

theorem mem_nodes_node (tree k idx : Nat) (l r : PTree) (x : Nat × Nat × Bytes × Bytes) :
    x ∈ (PTree.node l r).nodes ms tree (k + 1) idx ↔
      x ∈ l.nodes ms tree k (2 * idx) ∨ x ∈ r.nodes ms tree k (2 * idx + 1) ∨
        x = (k + 1, idx, l.hash ms tree k (2 * idx), r.hash ms tree k (2 * idx + 1)) := by
  simp [PTree.nodes, or_assoc]

/-- **Two pruned trees merge.** -/
theorem merge_spec {tree : Nat} {S : List (Nat × Nat × Bytes × Bytes)} (hnc : ¬CollisionAmong ms tree S) :
    ∀ {k : Nat} (idx : Nat) {a b : PTree}, Shaped k a → Shaped k b →
      a.hash ms tree k idx = b.hash ms tree k idx →
      (∀ x ∈ a.nodes ms tree k idx, x ∈ S) → (∀ x ∈ b.nodes ms tree k idx, x ∈ S) →
      Shaped k (merge a b) ∧ (merge a b).hash ms tree k idx = a.hash ms tree k idx ∧
        (∀ p, p ∈ (merge a b).leaves k ↔ p ∈ a.leaves k ∨ p ∈ b.leaves k) ∧
        (∀ x ∈ (merge a b).nodes ms tree k idx, x ∈ a.nodes ms tree k idx ∨ x ∈ b.nodes ms tree k idx)
  | _, idx, _, b, .hidden k d, hb, he, _, _ => by
    refine ⟨hb, he.symm, fun p => ?_, fun x hx => .inr hx⟩
    simp [merge, leaves]
  | _, idx, _, b, .leaf d, hb, he, _, _ => by
    cases hb with
    | hidden _ d' => exact ⟨.leaf d, rfl, fun p => by simp [merge, leaves], fun x hx => by simp [merge, PTree.nodes] at hx⟩
    | leaf d' =>
      simp only [PTree.hash] at he
      subst he
      exact ⟨.leaf d, rfl, fun p => by simp [merge, leaves], fun x hx => by simp [merge, PTree.nodes] at hx⟩
  | _, idx, _, b, @Shaped.node k l r hl hr, hb, he, ha, hbS => by
    cases hb with
    | hidden _ d' =>
      rw [merge_node_hidden]
      exact ⟨.node hl hr, rfl, fun p => by simp [leaves], fun x hx => .inl hx⟩
    | @node _ l' r' hl' hr' =>
      simp only [PTree.hash] at he
      have e := hashNode_inj_on hnc
        (ha (k + 1, idx, l.hash ms tree k (2 * idx), r.hash ms tree k (2 * idx + 1)) (by simp [PTree.nodes]))
        (hbS (k + 1, idx, l'.hash ms tree k (2 * idx), r'.hash ms tree k (2 * idx + 1)) (by simp [PTree.nodes])) he
      simp only [Prod.mk.injEq] at e
      have subA := fun x hx => ha x ((mem_nodes_node tree k idx l r x).2 (.inl hx))
      have subA' := fun x hx => ha x ((mem_nodes_node tree k idx l r x).2 (.inr (.inl hx)))
      have subB := fun x hx => hbS x ((mem_nodes_node tree k idx l' r' x).2 (.inl hx))
      have subB' := fun x hx => hbS x ((mem_nodes_node tree k idx l' r' x).2 (.inr (.inl hx)))
      obtain ⟨sl, hsl, ll, nl⟩ := merge_spec hnc (2 * idx) hl hl' e.1 subA subB
      obtain ⟨sr, hsr, lr, nr⟩ := merge_spec hnc (2 * idx + 1) hr hr' e.2 subA' subB'
      refine ⟨.node sl sr, by simp only [merge, PTree.hash, hsl, hsr], fun p => ?_, fun x hx => ?_⟩
      · simp only [merge, mem_leaves_node, ll, lr]
        constructor
        · rintro ((h | h) | ⟨q, h | h, rfl⟩)
          · exact .inl (.inl h)
          · exact .inr (.inl h)
          · exact .inl (.inr ⟨q, h, rfl⟩)
          · exact .inr (.inr ⟨q, h, rfl⟩)
        · rintro ((h | ⟨q, h, rfl⟩) | (h | ⟨q, h, rfl⟩))
          · exact .inl (.inl h)
          · exact .inr ⟨q, .inl h, rfl⟩
          · exact .inl (.inr h)
          · exact .inr ⟨q, .inr h, rfl⟩
      · simp only [merge] at hx
        rcases (mem_nodes_node tree k idx _ _ x).1 hx with h | h | rfl
        · rcases nl x h with h | h
          · exact .inl ((mem_nodes_node tree k idx l r x).2 (.inl h))
          · exact .inr ((mem_nodes_node tree k idx l' r' x).2 (.inl h))
        · rcases nr x h with h | h
          · exact .inl ((mem_nodes_node tree k idx l r x).2 (.inr (.inl h)))
          · exact .inr ((mem_nodes_node tree k idx l' r' x).2 (.inr (.inl h)))
        · exact .inl ((mem_nodes_node tree k idx l r _).2 (.inr (.inr (by rw [hsl, hsr]))))

/-- Several pruned trees with one root merge into one. -/
theorem mergeAll_spec {tree h : Nat} {R : Bytes} {S : List (Nat × Nat × Bytes × Bytes)} (hnc : ¬CollisionAmong ms tree S) :
    ∀ (Ps : List PTree), (∀ P ∈ Ps, Shaped h P ∧ P.hash ms tree h 0 = R ∧ ∀ x ∈ P.nodes ms tree h 0, x ∈ S) →
      let M := Ps.foldr merge (.hidden R)
      Shaped h M ∧ M.hash ms tree h 0 = R ∧ (∀ p, (∃ P ∈ Ps, p ∈ P.leaves h) → p ∈ M.leaves h) ∧
        ∀ x ∈ M.nodes ms tree h 0, x ∈ S
  | [], _ => ⟨.hidden _ _, by simp [PTree.hash], fun p ⟨P, hP, _⟩ => by simp at hP, fun x hx => by simp [PTree.nodes] at hx⟩
  | P :: Ps, hPs => by
    obtain ⟨sP, eP, nP⟩ := hPs P (List.mem_cons_self ..)
    obtain ⟨sM, eM, lM, nM⟩ := mergeAll_spec hnc Ps fun Q hQ => hPs Q (List.mem_cons_of_mem _ hQ)
    obtain ⟨s, e, l, n⟩ := merge_spec hnc 0 sP sM (eP.trans eM.symm) nP nM
    refine ⟨s, e.trans eP, fun p ⟨Q, hQ, hp⟩ => ?_, fun x hx => (n x hx).elim (nP x) (nM x)⟩
    simp only [List.foldr_cons]
    rcases List.mem_cons.1 hQ with rfl | hQ
    · exact (l p).2 (.inl hp)
    · exact (l p).2 (.inr (lM p ⟨Q, hQ, hp⟩))

/-- **Single-leaf openings to one merged opening.** `D` holds each draw's index,
    leaf digest and siblings. -/
theorem draws_merge (tree h : Nat) (h64 : h < 64) (R : Bytes) (D : List (Nat × Bytes × List Bytes))
    (hacc : ∀ x ∈ D, rootFromOpening ms tree h [(x.1, x.2.1)] x.2.2 = some R)
    (L : List (Nat × Bytes)) (hne : L ≠ []) (hinc : increasing (L.map (·.1)) = true)
    (hL : ∀ p ∈ L, ∃ x ∈ D, (x.1, x.2.1) = p) :
    (∃ sibs, rootFromOpening ms tree h L sibs = some R) ∨
      CollisionAmong ms tree (D.flatMap fun x => (openingTree h [(x.1, x.2.1)] x.2.2).nodes ms tree h 0) := by
  by_cases hcol : CollisionAmong ms tree (D.flatMap fun x => (openingTree h [(x.1, x.2.1)] x.2.2).nodes ms tree h 0)
  · exact .inr hcol
  refine .inl ?_
  let Ps := D.map fun x => openingTree h [(x.1, x.2.1)] x.2.2
  obtain ⟨sM, eM, lM, -⟩ := mergeAll_spec hcol Ps fun P hP => by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hP
    obtain ⟨s, e, -⟩ := rootFromOpening_tree tree h _ _ R (hacc x hx)
    exact ⟨s, e, fun y hy => List.mem_flatMap.2 ⟨x, hx, hy⟩⟩
  have hsub : ∀ p ∈ L, p ∈ (Ps.foldr merge (.hidden R)).leaves h := fun p hp => by
    obtain ⟨x, hx, rfl⟩ := hL p hp
    refine lM _ ⟨_, List.mem_map.2 ⟨x, hx, rfl⟩, ?_⟩
    rw [(rootFromOpening_tree tree h _ _ R (hacc x hx)).2.2]
    exact List.mem_singleton_self _
  have hc := consistent_of_sub (ms := ms) (tree := tree) sM ((increasing_iff _).1 hinc) hsub
  rw [eM] at hc
  exact rootFromOpening_complete tree h L R hc hne h64

#assert_std_axioms merge_spec mergeAll_spec draws_merge

end Dsig.Spine.BinPcsMerge
