import Dsig.Spine.BinPcsVerify
import Dsig.Tactics.StdAxioms

/-!
# `Dsig.Spine.BinPcsPaths` — the canopy-path encoding of a Merkle opening, beside the merged one

wire.md 3.3: one commitment, the root of one binary tree, and two encodings of an opening. The
merged opening (encoding 0) is `Dsig.Spine.BinPcsVerify.rootFromOpening`. The canopy paths
(encoding 1) are `rootFromPaths` here: the `2^c` nodes at depth `c` once, then per query, in any
order and with repeats, its leaf digest and the `h - c` siblings up to its canopy node; each query
is checked alone, and the canopy is hashed once to the root.

The leaf sets a root accepts are stated without either encoding: `Consistent h L R`, a pruned tree
(`PTree`: opaque digests, leaves, nodes; `Shaped h`: leaves exactly at depth `h`) whose hash is
`R` and whose leaves are `L`.

* `rootFromOpening_sound`, `rootFromOpening_complete`: the merged opening accepts exactly the
  consistent leaf sets (nonempty, height below `64`, the definition's side conditions; strictly
  increasing indices below `2^h` follow from consistency).
* `rootFromPaths_sound`: accepted canopy paths give a consistent leaf set, the queries' pairs
  sorted and deduplicated, or a collision of `hashNode` among the pairs the canopy and the queries
  hash (`pathsPairs`). Two different digests at one index reach one canopy node only through such
  a collision.
* `rootFromPaths_complete`: the honest canopy and paths of a tree accept any list of its leaf
  indices. The tree must have no opaque subtree above depth `c` (`FullTo c`): a canopy node under
  an opaque digest would be a preimage of `hashNode`.
* `opening_iff_paths`, `opening_to_paths`, `paths_to_opening`: against the committed tree `T`
  (`Full`: every leaf known), both encodings accept every set of `T`'s leaves, and a leaf set
  either one accepts with root `T.hash` is a set of `T`'s leaves or `hashNode` collides among the
  pairs of `T` and of the accepted opening's tree.

Collisions are always among named, finite lists of pairs (`CollisionAmong`): `hashNode` maps
infinitely many inputs to 50-byte digests, so a statement guarded by "no collision anywhere"
would be vacuous. `instance_opening`, `instance_paths` are acceptances on a tree of height 2;
`tooth_paths_sibling` and `tooth_opening_sibling` refuse a changed sibling there, with the two
digests that must differ evaluated by `decide`.
-/

namespace Dsig.Spine.BinPcsPaths

set_option autoImplicit false

open Dsig.Spine.BinPcsVerify (Bytes hashNode climbOne climb climbAll increasing rootFromOpening)

/-! ## The canopy-path verifier (wire.md 3.3, encoding 1) -/

/-- A leaf digest climbed through its siblings, the leaf's side at each level the index's bit
(`climbOne`'s rule). -/
def climbPath (i : Nat) (d : Bytes) : List Bytes → Bytes
  | [] => d
  | s :: ss => climbPath (i / 2) (if i % 2 == 0 then hashNode d s else hashNode s d) ss

/-- One level of the fixed tree over the canopy: adjacent nodes hashed in pairs. -/
def pairUp : List Bytes → List Bytes
  | a :: b :: rest => hashNode a b :: pairUp rest
  | _ => []

/-- The root of the fixed tree over `2^c` canopy nodes, a level at a time. -/
def canopyRoot : Nat → List Bytes → Bytes
  | 0, l => l.headD []
  | c + 1, l => canopyRoot c (pairUp l)

/-- One query `(i, d, path)` alone: in range, `h - c` siblings, and the climb of `d` is the canopy
node at `i >>> (h - c)`. -/
def queryOk (h c : Nat) (canopy : List Bytes) (q : Nat × Bytes × List Bytes) : Bool :=
  q.1 < 2 ^ h && q.2.2.length == h - c && canopy[q.1 >>> (h - c)]? == some (climbPath q.1 q.2.1 q.2.2)

/-- The canopy-path verifier for one tree of height `h`, canopy depth `c`: every query checked
alone against the canopy, the canopy hashed once to the root. -/
def rootFromPaths (h c : Nat) (canopy : List Bytes) (queries : List (Nat × Bytes × List Bytes)) :
    Option Bytes :=
  if c ≤ h ∧ canopy.length = 2 ^ c ∧ queries.all (queryOk h c canopy) = true then
    some (canopyRoot c canopy)
  else none

/-! ## Pruned trees and consistency -/

/-- A pruned tree: opaque digests, leaves, and nodes. -/
inductive PTree
  | hidden (d : Bytes)
  | leaf (d : Bytes)
  | node (l r : PTree)
  deriving Inhabited

namespace PTree

def hash : PTree → Bytes
  | hidden d => d
  | leaf d => d
  | node l r => hashNode l.hash r.hash

/-- An index moved right by `k`. -/
def sh (k : Nat) (p : Nat × Bytes) : Nat × Bytes := (p.1 + k, p.2)

/-- The leaves of a tree of height `k`, left to right, with their indices. -/
def leaves : Nat → PTree → List (Nat × Bytes)
  | _, hidden _ => []
  | _, leaf d => [(0, d)]
  | 0, node _ _ => []
  | k + 1, node l r => leaves k l ++ (leaves k r).map (sh (2 ^ k))

end PTree

open PTree

/-- Shaped for height `k`: leaves exactly at depth `k`, opaque subtrees anywhere. -/
inductive Shaped : Nat → PTree → Prop
  | hidden (k : Nat) (d : Bytes) : Shaped k (.hidden d)
  | leaf (d : Bytes) : Shaped 0 (.leaf d)
  | node {k : Nat} {l r : PTree} : Shaped k l → Shaped k r → Shaped (k + 1) (.node l r)

/-- The leaf set `L` is consistent with the root `R` of a tree of height `h`: some pruned tree of
that shape hashes to `R` and has exactly the leaves `L`. -/
def Consistent (h : Nat) (L : List (Nat × Bytes)) (R : Bytes) : Prop :=
  ∃ t : PTree, Shaped h t ∧ t.hash = R ∧ t.leaves h = L

/-- The node pairs of a tree: each node's children's digests, the inputs of its `hashNode`. -/
def PTree.pairs : PTree → List (Bytes × Bytes)
  | .hidden _ => []
  | .leaf _ => []
  | .node l r => l.pairs ++ r.pairs ++ [(l.hash, r.hash)]

/-- A collision of `hashNode` among the pairs `S`: two different pairs with one digest. -/
def CollisionAmong (S : List (Bytes × Bytes)) : Prop :=
  ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ hashNode x.1 x.2 = hashNode y.1 y.2

theorem hashNode_inj_on {S : List (Bytes × Bytes)} (hnc : ¬CollisionAmong S) {x y : Bytes × Bytes}
    (hx : x ∈ S) (hy : y ∈ S) (h : hashNode x.1 x.2 = hashNode y.1 y.2) : x = y :=
  Classical.byContradiction fun hne => hnc ⟨x, hx, y, hy, hne, h⟩

/-! ## Facts about indices -/

theorem increasing_iff : ∀ l : List Nat, increasing l = true ↔ l.Pairwise (· < ·)
  | [] => by simp [increasing]
  | [a] => by simp [increasing]
  | a :: b :: tl => by
    have ih := increasing_iff (b :: tl)
    simp only [increasing, Bool.and_eq_true, decide_eq_true_eq, ih]
    constructor
    · rintro ⟨hab, hp⟩
      refine List.Pairwise.cons ?_ hp
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hab
      · exact Nat.lt_trans hab (List.rel_of_pairwise_cons hp hx)
    · intro hp
      exact ⟨List.rel_of_pairwise_cons hp (by simp), hp.of_cons⟩

/-- Leaves of a shaped tree are below `2^k` and strictly increasing. -/
theorem leaves_bound : ∀ {k : Nat} {t : PTree}, Shaped k t →
    (∀ p ∈ t.leaves k, p.1 < 2 ^ k) ∧ ((t.leaves k).map (·.1)).Pairwise (· < ·)
  | _, _, .hidden k d => by simp [leaves]
  | _, _, .leaf d => by simp [leaves]
  | _, _, @Shaped.node k l r hl hr => by
    obtain ⟨bl, pl⟩ := leaves_bound hl
    obtain ⟨br, pr⟩ := leaves_bound hr
    have hp : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ]; omega
    refine ⟨?_, ?_⟩
    · intro p hp'
      simp only [leaves, List.mem_append, List.mem_map, sh] at hp'
      rcases hp' with hp' | ⟨q, hq, rfl⟩
      · have := bl p hp'; omega
      · have := br q hq; simp only; omega
    · simp only [leaves, List.map_append, List.map_map, List.pairwise_append, List.pairwise_map]
      simp only [List.pairwise_map] at pl pr
      refine ⟨pl, ?_, ?_⟩
      · exact pr.imp (fun h => by simp [sh]; omega)
      · intro a ha b hb
        simp only [List.mem_map, Function.comp, sh] at ha hb
        obtain ⟨p, hp1, rfl⟩ := ha
        obtain ⟨q, _, rfl⟩ := hb
        have := bl p hp1; omega

theorem hash_eq_leaf_of_mem {t : PTree} {d : Bytes} : Shaped 0 t → (0, d) ∈ t.leaves 0 → t = .leaf d := by
  intro hs hm
  cases hs with
  | hidden => simp [leaves] at hm
  | leaf d' => simp [leaves] at hm; rw [hm]

/-- Two strictly increasing lists with the same members are equal. -/
theorem eq_of_mem_iff : ∀ (A B : List (Nat × Bytes)), (A.map (·.1)).Pairwise (· < ·) →
    (B.map (·.1)).Pairwise (· < ·) → (∀ p, p ∈ A ↔ p ∈ B) → A = B
  | [], [], _, _, _ => rfl
  | [], b :: _, _, _, h => by simpa using (h b).2 (by simp)
  | a :: _, [], _, _, h => by simpa using (h a).1 (by simp)
  | a :: A, b :: B, hA, hB, h => by
    simp only [List.map_cons, List.pairwise_cons, List.mem_map] at hA hB
    have hab : a = b := by
      rcases List.mem_cons.mp ((h a).1 (by simp)) with e | ha
      · exact e
      rcases List.mem_cons.mp ((h b).2 (by simp)) with e | hb
      · exact e.symm
      have h1 := hB.1 _ ⟨a, ha, rfl⟩
      have h2 := hA.1 _ ⟨b, hb, rfl⟩
      omega
    subst hab
    have hA' : (A.map (·.1)).Pairwise (· < ·) := by simpa [List.pairwise_map] using hA.2
    have hB' : (B.map (·.1)).Pairwise (· < ·) := by simpa [List.pairwise_map] using hB.2
    have hne : ∀ p ∈ A, p ≠ a := fun p hp e => by
      have := hA.1 _ ⟨p, hp, rfl⟩; subst e; omega
    have hne' : ∀ p ∈ B, p ≠ a := fun p hp e => by
      have := hB.1 _ ⟨p, hp, rfl⟩; subst e; omega
    rw [eq_of_mem_iff A B hA' hB' fun p => by
      constructor
      · intro hp
        rcases List.mem_cons.mp ((h p).1 (List.mem_cons_of_mem _ hp)) with e | hp'
        · exact absurd e (hne p hp)
        · exact hp'
      · intro hp
        rcases List.mem_cons.mp ((h p).2 (List.mem_cons_of_mem _ hp)) with e | hp'
        · exact absurd e (hne' p hp)
        · exact hp']

theorem digest_unique {L : List (Nat × Bytes)} (hL : (L.map (·.1)).Pairwise (· < ·)) {i : Nat}
    {d d' : Bytes} (h1 : (i, d) ∈ L) (h2 : (i, d') ∈ L) : d = d' := by
  induction L with
  | nil => simp at h1
  | cons a L ih =>
    simp only [List.map_cons, List.pairwise_cons, List.mem_map] at hL
    rcases List.mem_cons.mp h1 with e1 | h1' <;> rcases List.mem_cons.mp h2 with e2 | h2'
    · rw [← e1] at e2; simp only [Prod.mk.injEq] at e2; exact e2.2.symm
    · have := hL.1 _ ⟨_, h2', rfl⟩; rw [← e1] at this; simp at this
    · have := hL.1 _ ⟨_, h1', rfl⟩; rw [← e2] at this; simp at this
    · exact ih (by simpa [List.pairwise_map] using hL.2) h1' h2'


/-! ## Merging two pruned trees with one hash -/

/-- The union of two pruned trees: an opaque side takes the other side. -/
def merge : PTree → PTree → PTree
  | .hidden _, b => b
  | .node l r, .node l' r' => .node (merge l l') (merge r r')
  | a, _ => a

theorem merge_spec {S : List (Bytes × Bytes)} (hnc : ¬CollisionAmong S) :
    ∀ {k : Nat} {a b : PTree}, Shaped k a → Shaped k b → a.hash = b.hash →
      (∀ x ∈ a.pairs, x ∈ S) → (∀ x ∈ b.pairs, x ∈ S) →
      Shaped k (merge a b) ∧ (merge a b).hash = a.hash ∧
        (∀ p, p ∈ (merge a b).leaves k ↔ p ∈ a.leaves k ∨ p ∈ b.leaves k) ∧
        ∀ x ∈ (merge a b).pairs, x ∈ a.pairs ∨ x ∈ b.pairs
  | _, _, b, .hidden k d, hb, he, _, _ => by
    refine ⟨hb, he.symm, fun p => ?_, fun x hx => .inr hx⟩
    simp [merge, leaves]
  | _, _, b, .leaf d, hb, he, _, _ => by
    cases hb with
    | hidden _ d' => exact ⟨.leaf d, rfl, fun p => by simp [merge, leaves], fun x hx => .inl hx⟩
    | leaf d' =>
      simp only [PTree.hash] at he; subst he
      exact ⟨.leaf d, rfl, fun p => by simp [merge], fun x hx => .inl hx⟩
  | _, _, b, @Shaped.node k l r hl hr, hb, he, hSa, hSb => by
    cases hb with
    | hidden _ d' =>
      exact ⟨.node hl hr, rfl, fun p => by simp [merge, leaves], fun x hx => .inl hx⟩
    | node hl' hr' =>
      rename_i l' r'
      simp only [PTree.hash] at he
      have e := hashNode_inj_on hnc (hSa (l.hash, r.hash) (by simp [PTree.pairs]))
        (hSb (l'.hash, r'.hash) (by simp [PTree.pairs])) he
      simp only [Prod.mk.injEq] at e
      obtain ⟨e1, e2⟩ := e
      have sub {t u : PTree} (h : ∀ x ∈ (PTree.node t u).pairs, x ∈ S) :
          (∀ x ∈ t.pairs, x ∈ S) ∧ ∀ x ∈ u.pairs, x ∈ S :=
        ⟨fun x hx => h x (by simp [PTree.pairs, hx]), fun x hx => h x (by simp [PTree.pairs, hx])⟩
      obtain ⟨sl, hl1, ml, pl⟩ := merge_spec hnc hl hl' e1 (sub hSa).1 (sub hSb).1
      obtain ⟨sr, hr1, mr, pr⟩ := merge_spec hnc hr hr' e2 (sub hSa).2 (sub hSb).2
      refine ⟨.node sl sr, by simp [merge, PTree.hash, hl1, hr1], fun p => ?_, fun x hx => ?_⟩
      · simp only [merge, leaves, List.mem_append, List.mem_map, ml, mr]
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
      · simp only [merge, PTree.pairs, List.mem_append, List.mem_singleton, hl1, hr1] at hx ⊢
        rcases hx with (hx | hx) | rfl
        · rcases pl x hx with h | h
          · exact .inl (.inl (.inl h))
          · exact .inr (.inl (.inl h))
        · rcases pr x hx with h | h
          · exact .inl (.inl (.inr h))
          · exact .inr (.inl (.inr h))
        · exact .inl (.inr rfl)

/-! ## The tree one path describes -/

/-- The pruned tree of a path: the subtree `t` climbed through the siblings, each opaque. -/
def pathTree (i : Nat) (t : PTree) : List Bytes → PTree
  | [] => t
  | s :: ss => pathTree (i / 2) (if i % 2 == 0 then .node t (.hidden s) else .node (.hidden s) t) ss

theorem pathTree_hash : ∀ (ss : List Bytes) (i : Nat) (t : PTree),
    (pathTree i t ss).hash = climbPath i t.hash ss
  | [], _, _ => rfl
  | s :: ss, i, t => by
    simp only [pathTree, climbPath]
    rw [pathTree_hash ss]
    congr 1
    split <;> rfl

theorem pathTree_shaped : ∀ (ss : List Bytes) (i k : Nat) (t : PTree), Shaped k t →
    Shaped (k + ss.length) (pathTree i t ss)
  | [], _, _, _, h => h
  | s :: ss, i, k, t, h => by
    simp only [pathTree, List.length_cons]
    rw [show k + (ss.length + 1) = (k + 1) + ss.length by omega]
    apply pathTree_shaped
    split
    · exact .node h (.hidden _ _)
    · exact .node (.hidden _ _) h

theorem pathTree_leaves : ∀ (ss : List Bytes) (i0 k : Nat) (t : PTree) (d : Bytes),
    t.leaves k = [(i0 % 2 ^ k, d)] →
    (pathTree (i0 / 2 ^ k) t ss).leaves (k + ss.length) = [(i0 % 2 ^ (k + ss.length), d)]
  | [], _, _, _, _, h => h
  | s :: ss, i0, k, t, d, h => by
    simp only [pathTree, List.length_cons]
    rw [show k + (ss.length + 1) = (k + 1) + ss.length by omega]
    have hdiv : i0 / 2 ^ k / 2 = i0 / 2 ^ (k + 1) := by
      rw [Nat.div_div_eq_div_mul, Nat.pow_succ]
    rw [hdiv]
    apply pathTree_leaves
    have hm := @Nat.mod_pow_succ i0 2 k
    split
    · rename_i hb
      simp only [beq_iff_eq] at hb
      simp [leaves, h, hm, hb]
    · rename_i hb
      simp only [beq_iff_eq] at hb
      have hb1 : i0 / 2 ^ k % 2 = 1 := by omega
      simp [leaves, h, hm, hb1, sh, Nat.add_comm]

/-! ## The fixed tree over the canopy -/

theorem pairUp_append : ∀ (a b : List Bytes), a.length % 2 = 0 → pairUp (a ++ b) = pairUp a ++ pairUp b
  | [], _, _ => rfl
  | [_], _, h => by simp at h
  | x :: y :: a, b, h => by
    simp only [List.cons_append, pairUp]
    rw [pairUp_append a b (by simp at h; omega)]

theorem length_pairUp : ∀ l : List Bytes, (pairUp l).length = l.length / 2
  | [] => rfl
  | [_] => by simp [pairUp]
  | x :: y :: l => by simp only [pairUp, List.length_cons, length_pairUp l]; omega

theorem canopyRoot_append : ∀ (c : Nat) (a b : List Bytes), a.length = 2 ^ c → b.length = 2 ^ c →
    canopyRoot (c + 1) (a ++ b) = hashNode (canopyRoot c a) (canopyRoot c b)
  | 0, a, b, ha, hb => by
    obtain ⟨x, rfl⟩ := List.length_eq_one_iff.mp (by simpa using ha)
    obtain ⟨y, rfl⟩ := List.length_eq_one_iff.mp (by simpa using hb)
    simp only [List.cons_append, List.nil_append, canopyRoot, pairUp, List.headD_cons]
  | c + 1, a, b, ha, hb => by
    have hp : 2 ^ (c + 1) = 2 ^ c * 2 := Nat.pow_succ ..
    rw [canopyRoot.eq_2 (a ++ b) (c + 1), canopyRoot.eq_2 a c, canopyRoot.eq_2 b c]
    rw [pairUp_append a b (by rw [ha, hp]; omega)]
    exact canopyRoot_append c _ _ (by rw [length_pairUp, ha, hp]; omega)
      (by rw [length_pairUp, hb, hp]; omega)

/-- The perfect tree of depth `c` over `2^c` subtrees. -/
def fullTree : Nat → List PTree → PTree
  | 0, ts => ts.headD (.hidden [])
  | c + 1, ts => .node (fullTree c (ts.take (2 ^ c))) (fullTree c (ts.drop (2 ^ c)))

theorem fullTree_hash : ∀ (c : Nat) (ts : List PTree), ts.length = 2 ^ c →
    (fullTree c ts).hash = canopyRoot c (ts.map PTree.hash)
  | 0, ts, h => by
    obtain ⟨t, rfl⟩ := List.length_eq_one_iff.mp (by simpa using h)
    rfl
  | c + 1, ts, h => by
    have hp : 2 ^ (c + 1) = 2 ^ c * 2 := Nat.pow_succ ..
    have h1 : (ts.take (2 ^ c)).length = 2 ^ c := by simp [h, hp]; omega
    have h2 : (ts.drop (2 ^ c)).length = 2 ^ c := by simp [h, hp]; omega
    simp only [fullTree, PTree.hash, fullTree_hash c _ h1, fullTree_hash c _ h2]
    conv => rhs; rw [← List.take_append_drop (2 ^ c) ts]
    rw [List.map_append, canopyRoot_append c _ _ (by simpa using h1) (by simpa using h2)]

theorem fullTree_shaped : ∀ (c k : Nat) (ts : List PTree), ts.length = 2 ^ c →
    (∀ t ∈ ts, Shaped k t) → Shaped (k + c) (fullTree c ts)
  | 0, k, ts, h, hs => by
    obtain ⟨t, rfl⟩ := List.length_eq_one_iff.mp (by simpa using h)
    exact hs t (by simp)
  | c + 1, k, ts, h, hs => by
    have hp : 2 ^ (c + 1) = 2 ^ c * 2 := Nat.pow_succ ..
    exact .node
      (fullTree_shaped c k _ (by simp [h, hp]; omega) fun t ht => hs t (List.mem_of_mem_take ht))
      (fullTree_shaped c k _ (by simp [h, hp]; omega) fun t ht => hs t (List.mem_of_mem_drop ht))

theorem mem_fullTree_leaves : ∀ (c k : Nat) (ts : List PTree), ts.length = 2 ^ c → ∀ p,
    p ∈ (fullTree c ts).leaves (k + c) ↔
      ∃ j t q, ts[j]? = some t ∧ q ∈ t.leaves k ∧ p = (j * 2 ^ k + q.1, q.2)
  | 0, k, ts, h, p => by
    obtain ⟨t, rfl⟩ := List.length_eq_one_iff.mp (by simpa using h)
    constructor
    · intro hp; exact ⟨0, t, p, rfl, hp, by simp⟩
    · rintro ⟨j, t', q, hj, hq, rfl⟩
      cases j with
      | zero => simp at hj; subst hj; simpa [fullTree] using hq
      | succ j => simp at hj
  | c + 1, k, ts, h, p => by
    have hp : 2 ^ (c + 1) = 2 ^ c * 2 := Nat.pow_succ ..
    have h1 : (ts.take (2 ^ c)).length = 2 ^ c := by simp [h, hp]; omega
    have h2 : (ts.drop (2 ^ c)).length = 2 ^ c := by simp [h, hp]; omega
    have hkc : 2 ^ (k + c) = 2 ^ c * 2 ^ k := by rw [Nat.pow_add, Nat.mul_comm]
    rw [show k + (c + 1) = (k + c) + 1 from rfl]
    simp only [fullTree, leaves, List.mem_append, List.mem_map, mem_fullTree_leaves c k _ h1,
      mem_fullTree_leaves c k _ h2, List.getElem?_take, List.getElem?_drop]
    constructor
    · rintro (⟨j, t, q, hj, hq, rfl⟩ | ⟨p', ⟨j, t, q, hj, hq, rfl⟩, rfl⟩)
      · split at hj
        · exact ⟨j, t, q, hj, hq, rfl⟩
        · simp at hj
      · refine ⟨2 ^ c + j, t, q, hj, hq, ?_⟩
        simp only [sh, hkc, Nat.add_mul]; ext <;> simp; omega
    · rintro ⟨j, t, q, hj, hq, rfl⟩
      by_cases hjc : j < 2 ^ c
      · exact .inl ⟨j, t, q, by simp [hjc, hj], hq, rfl⟩
      · refine .inr ⟨(( j - 2 ^ c) * 2 ^ k + q.1, q.2), ⟨j - 2 ^ c, t, q, ?_, hq, rfl⟩, ?_⟩
        · rw [show 2 ^ c + (j - 2 ^ c) = j by omega]; exact hj
        · have : j = (j - 2 ^ c) + 2 ^ c := by omega
          simp only [sh, hkc]
          conv => rhs; rw [this]
          rw [Nat.add_mul]; ext <;> simp; omega


/-! ## Soundness of the canopy paths -/

/-- The tree one query certifies: the fixed tree over the canopy, opaque but for the query's path
under its canopy node. -/
def qTree (h c : Nat) (canopy : List Bytes) (q : Nat × Bytes × List Bytes) : PTree :=
  fullTree c ((canopy.map .hidden).set (q.1 >>> (h - c)) (pathTree q.1 (.leaf q.2.1) q.2.2))

theorem map_hash_hidden (l : List Bytes) : (l.map PTree.hidden).map PTree.hash = l := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons, PTree.hash, ih]

theorem qTree_spec {h c : Nat} {canopy : List Bytes} {q : Nat × Bytes × List Bytes} (hch : c ≤ h)
    (hlen : canopy.length = 2 ^ c) (hq : queryOk h c canopy q = true) :
    Shaped h (qTree h c canopy q) ∧ (qTree h c canopy q).hash = canopyRoot c canopy ∧
      ∀ p, p ∈ (qTree h c canopy q).leaves h ↔ p = (q.1, q.2.1) := by
  obtain ⟨i, d, ss⟩ := q
  simp only [queryOk, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hq
  obtain ⟨⟨hi, hss⟩, hcan⟩ := hq
  have hk : h - c + c = h := by omega
  have hpow : 2 ^ h = 2 ^ c * 2 ^ (h - c) := by rw [← Nat.pow_add]; congr 1; omega
  have hpos : 0 < 2 ^ (h - c) := Nat.two_pow_pos _
  rw [Nat.shiftRight_eq_div_pow] at hcan
  have hp : i / 2 ^ (h - c) < 2 ^ c := (Nat.div_lt_iff_lt_mul hpos).mpr (by rw [← hpow]; exact hi)
  have hP := pathTree_shaped ss i 0 (.leaf d) (.leaf d)
  rw [Nat.zero_add, hss] at hP
  have hPh := pathTree_hash ss i (.leaf d)
  have hPl := pathTree_leaves ss i 0 (.leaf d) d (by simp [leaves, Nat.mod_one])
  simp only [Nat.pow_zero, Nat.div_one, Nat.zero_add, hss] at hPl
  simp only [qTree, Nat.shiftRight_eq_div_pow]
  have hts : ((canopy.map PTree.hidden).set (i / 2 ^ (h - c)) (pathTree i (.leaf d) ss)).length = 2 ^ c := by
    simp [hlen]
  refine ⟨?_, ?_, fun p => ?_⟩
  · have := fullTree_shaped c (h - c) _ hts (fun t ht => by
      rcases List.mem_or_eq_of_mem_set ht with ht | rfl
      · simp only [List.mem_map] at ht; obtain ⟨_, _, rfl⟩ := ht; exact .hidden _ _
      · exact hP)
    rwa [hk] at this
  · rw [fullTree_hash c _ hts, List.map_set, map_hash_hidden, hPh]
    congr 1
    apply List.ext_getElem?
    intro n
    rw [List.getElem?_set]
    split
    · rename_i e; subst e
      rw [List.getElem?_eq_getElem (by rw [hlen]; exact hp)] at hcan
      simp only [Option.some.injEq] at hcan
      simp [hlen, hp, PTree.hash, hcan]
    · rfl
  · have := mem_fullTree_leaves c (h - c) _ hts p
    rw [hk] at this
    rw [this]
    constructor
    · rintro ⟨j, t, q, hj, hq, rfl⟩
      rw [List.getElem?_set] at hj
      split at hj
      · rename_i e; subst e
        simp only [List.length_map, hlen, hp, ↓reduceIte, Option.some.injEq] at hj; subst hj
        rw [hPl] at hq; simp only [List.mem_singleton] at hq; subst hq
        simp only [Prod.mk.injEq, and_true]
        rw [Nat.mul_comm]; exact Nat.div_add_mod i _
      · simp only [List.getElem?_map, Option.map_eq_some_iff] at hj
        obtain ⟨_, _, rfl⟩ := hj; simp [leaves] at hq
    · rintro rfl
      refine ⟨i / 2 ^ (h - c), pathTree i (.leaf d) ss, (i % 2 ^ (h - c), d), by simp [hlen, hp], by rw [hPl]; simp, ?_⟩
      simp only [Prod.mk.injEq, and_true]
      rw [Nat.mul_comm]; exact (Nat.div_add_mod i _).symm

theorem foldl_merge {S : List (Bytes × Bytes)} (hnc : ¬CollisionAmong S) {h : Nat} {R : Bytes}
    (f : Nat × Bytes × List Bytes → PTree) :
    ∀ (Q : List (Nat × Bytes × List Bytes)) (acc : PTree), Shaped h acc → acc.hash = R →
      (∀ x ∈ acc.pairs, x ∈ S) →
      (∀ q ∈ Q, Shaped h (f q) ∧ (f q).hash = R ∧ (∀ p, p ∈ (f q).leaves h ↔ p = (q.1, q.2.1)) ∧
        ∀ x ∈ (f q).pairs, x ∈ S) →
      Shaped h (Q.foldl (fun a q => merge a (f q)) acc) ∧ (Q.foldl (fun a q => merge a (f q)) acc).hash = R ∧
        (∀ p, p ∈ (Q.foldl (fun a q => merge a (f q)) acc).leaves h ↔
          p ∈ acc.leaves h ∨ p ∈ Q.map (fun q => (q.1, q.2.1))) ∧
        ∀ x ∈ (Q.foldl (fun a q => merge a (f q)) acc).pairs, x ∈ S
  | [], acc, hs, he, hS, _ => ⟨hs, he, fun p => by simp, hS⟩
  | q :: Q, acc, hs, he, hS, hQ => by
    obtain ⟨hs1, he1, hl1, hS1⟩ := hQ q (by simp)
    obtain ⟨sm, hm, lm, pm⟩ := merge_spec hnc hs hs1 (by rw [he, he1]) hS hS1
    obtain ⟨s', e', l', p'⟩ := foldl_merge hnc f Q _ sm (by rw [hm, he])
      (fun x hx => (pm x hx).elim (hS x) (hS1 x)) (fun q' hq' => hQ q' (by simp [hq']))
    refine ⟨s', e', fun p => ?_, p'⟩
    rw [List.foldl_cons, l', lm, hl1]
    simp only [List.map_cons, List.mem_cons]
    constructor
    · rintro ((h | h) | h)
      · exact .inl h
      · exact .inr (.inl h)
      · exact .inr (.inr h)
    · rintro (h | h | h)
      · exact .inl (.inl h)
      · exact .inl (.inr h)
      · exact .inr h

/-- The node pairs of the trees the queries describe: the canopy's fixed tree and, per query,
that tree with the query's path under its canopy node. They are the pairs `hashNode` is
evaluated on by the canopy's hashing and by each query's climb. -/
def pathsPairs (h c : Nat) (canopy : List Bytes) (Q : List (Nat × Bytes × List Bytes)) :
    List (Bytes × Bytes) :=
  (fullTree c (canopy.map .hidden)).pairs ++ Q.flatMap fun q => (qTree h c canopy q).pairs

/-- The pruned tree the queries describe: their trees merged into the canopy's fixed tree. -/
def pathsTree (h c : Nat) (canopy : List Bytes) (Q : List (Nat × Bytes × List Bytes)) : PTree :=
  Q.foldl (fun a q => merge a (qTree h c canopy q)) (fullTree c (canopy.map .hidden))

/-- Accepted queries without a collision among `pathsPairs` describe a pruned tree of height `h`
with root `R` whose leaves are the queries' pairs. -/
theorem rootFromPaths_tree (h c : Nat) (canopy : List Bytes) (Q : List (Nat × Bytes × List Bytes))
    (R : Bytes) (hacc : rootFromPaths h c canopy Q = some R)
    (hnc : ¬CollisionAmong (pathsPairs h c canopy Q)) :
    Shaped h (pathsTree h c canopy Q) ∧ (pathsTree h c canopy Q).hash = R ∧
      (∀ p, p ∈ (pathsTree h c canopy Q).leaves h ↔ p ∈ Q.map (fun q => (q.1, q.2.1))) ∧
      ∀ x ∈ (pathsTree h c canopy Q).pairs, x ∈ pathsPairs h c canopy Q := by
  unfold rootFromPaths at hacc
  split at hacc
  · rename_i hc
    obtain ⟨hch, hlen, hall⟩ := hc
    simp only [Option.some.injEq] at hacc
    subst hacc
    rw [List.all_eq_true] at hall
    have hts : (canopy.map PTree.hidden).length = 2 ^ c := by simp [hlen]
    have hk : h - c + c = h := by omega
    have s0 := fullTree_shaped c (h - c) _ hts (fun t ht => by
      simp only [List.mem_map] at ht; obtain ⟨_, _, rfl⟩ := ht; exact .hidden _ _)
    rw [hk] at s0
    have e0 : (fullTree c (canopy.map PTree.hidden)).hash = canopyRoot c canopy := by
      rw [fullTree_hash c _ hts, map_hash_hidden]
    have l0 : ∀ p, p ∉ (fullTree c (canopy.map PTree.hidden)).leaves h := by
      intro p hp
      have := (mem_fullTree_leaves c (h - c) _ hts p).1 (by rw [hk]; exact hp)
      obtain ⟨j, t, q, hj, hq, _⟩ := this
      simp only [List.getElem?_map, Option.map_eq_some_iff] at hj
      obtain ⟨_, _, rfl⟩ := hj; simp [leaves] at hq
    obtain ⟨sT, eT, lT, pT⟩ := foldl_merge hnc (qTree h c canopy) Q _ s0 e0
      (fun x hx => by simp [pathsPairs, hx])
      (fun q hq => ⟨(qTree_spec hch hlen (hall q hq)).1, (qTree_spec hch hlen (hall q hq)).2.1,
        (qTree_spec hch hlen (hall q hq)).2.2, fun x hx => by
          simp only [pathsPairs, List.mem_append, List.mem_flatMap]; exact .inr ⟨q, hq, hx⟩⟩)
    refine ⟨sT, eT, fun p => ?_, pT⟩
    rw [pathsTree, lT]
    exact ⟨fun h => h.resolve_left (l0 p), .inr⟩
  · simp at hacc

/-- **Soundness of the canopy paths.** An accepted set of queries certifies a pruned tree with
root `R` whose leaves are exactly the queries' `(index, digest)` pairs, strictly increasing in
index (so the pairs sorted and deduplicated), or there is a collision of `hashNode` among the
pairs the canopy and the queries hash. -/
theorem rootFromPaths_sound (h c : Nat) (canopy : List Bytes) (Q : List (Nat × Bytes × List Bytes))
    (R : Bytes) (hacc : rootFromPaths h c canopy Q = some R) :
    (∃ L : List (Nat × Bytes), increasing (L.map (·.1)) = true ∧
        (∀ p, p ∈ L ↔ p ∈ Q.map (fun q => (q.1, q.2.1))) ∧ Consistent h L R) ∨
      CollisionAmong (pathsPairs h c canopy Q) := by
  by_cases hnc : CollisionAmong (pathsPairs h c canopy Q)
  · exact .inr hnc
  obtain ⟨sT, eT, lT, _⟩ := rootFromPaths_tree h c canopy Q R hacc hnc
  exact .inl ⟨_, (increasing_iff _).2 (leaves_bound sT).2, lT, _, sT, eT, rfl⟩

/-! ## Soundness of the merged opening

`tClimb` is `climb` on pruned trees in place of digests: the climb of the leaves, each a leaf,
builds the tree its digests hash. -/

def tClimbOne (n : Nat) (t : PTree) : List Bytes → Option ((Nat × PTree) × List Bytes)
  | [] => none
  | s :: ss => some ((n / 2, if n % 2 == 0 then .node t (.hidden s) else .node (.hidden s) t), ss)

def tClimb : List (Nat × PTree) → List Bytes → Option (List (Nat × PTree) × List Bytes)
  | [], sibs => some ([], sibs)
  | [(n, t)], sibs => (tClimbOne n t sibs).map fun (x, s) => ([x], s)
  | (n, t) :: tl@((m, u) :: rest), sibs =>
    if m == n ^^^ 1 then (tClimb rest sibs).map fun (l, s) => ((n / 2, .node t u) :: l, s)
    else match tClimbOne n t sibs with
      | some (x, s) => (tClimb tl s).map fun (l, s) => (x :: l, s)
      | none => none

def tClimbAll : Nat → List (Nat × PTree) → List Bytes → Option (List (Nat × PTree) × List Bytes)
  | 0, level, sibs => some (level, sibs)
  | n + 1, level, sibs => match tClimb level sibs with
    | some (level, sibs) => tClimbAll n level sibs
    | none => none

/-- A positioned tree's digest. -/
def hp (x : Nat × PTree) : Nat × Bytes := (x.1, x.2.hash)

theorem climbOne_hp (n : Nat) (t : PTree) (sibs : List Bytes) :
    climbOne n t.hash sibs = (tClimbOne n t sibs).map fun r => (hp r.1, r.2) := by
  cases sibs with
  | nil => rfl
  | cons s ss =>
    simp only [climbOne, tClimbOne, Option.map_some, hp]
    cases (n % 2 == 0) <;> simp [PTree.hash]

theorem climb_hp : ∀ (lv : List (Nat × PTree)) (sibs : List Bytes),
    climb (lv.map hp) sibs = (tClimb lv sibs).map fun r => (r.1.map hp, r.2)
  | [], _ => by simp [climb, tClimb]
  | [(n, t)], sibs => by
    show climb [(n, t.hash)] sibs = _
    simp only [climb, tClimb, climbOne_hp n t sibs]
    cases tClimbOne n t sibs <;> rfl
  | (n, t) :: (m, u) :: rest, sibs => by
    show climb ((n, t.hash) :: (m, u.hash) :: rest.map hp) sibs = _
    simp only [climb, tClimb]
    by_cases hm : (m == n ^^^ 1) = true
    · simp only [hm, ↓reduceIte, climb_hp rest sibs]
      cases tClimb rest sibs <;> rfl
    · simp only [hm, Bool.false_eq_true, ↓reduceIte, climbOne_hp n t sibs]
      cases tClimbOne n t sibs with
      | none => rfl
      | some r =>
        obtain ⟨x, s⟩ := r
        simp only [Option.map_some]
        have := climb_hp ((m, u) :: rest) s
        simp only [List.map_cons] at this
        rw [show hp (m, u) = (m, u.hash) from rfl] at this
        rw [this]
        cases tClimb ((m, u) :: rest) s <;> rfl

theorem climbAll_hp : ∀ (d : Nat) (lv : List (Nat × PTree)) (sibs : List Bytes),
    climbAll d (lv.map hp) sibs = (tClimbAll d lv sibs).map fun r => (r.1.map hp, r.2)
  | 0, _, _ => rfl
  | d + 1, lv, sibs => by
    simp only [climbAll, tClimbAll, climb_hp]
    cases tClimb lv sibs with
    | none => rfl
    | some r => exact climbAll_hp d r.1 r.2

theorem xor_one (n : Nat) : n ^^^ 1 = 2 * (n / 2) + (1 - n % 2) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_xor]
  cases i with
  | zero =>
    simp only [Nat.testBit_zero]
    have : (2 * (n / 2) + (1 - n % 2)) % 2 = 1 - n % 2 := by omega
    rw [this]; rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [h]
  | succ i =>
    simp only [Nat.testBit_succ]
    have h1 : (1 : Nat) / 2 = 0 := rfl
    have h2 : (2 * (n / 2) + (1 - n % 2)) / 2 = n / 2 := by omega
    rw [h1, h2]; simp

theorem half_mul (n j : Nat) : n * 2 ^ j = n / 2 * 2 ^ (j + 1) + n % 2 * 2 ^ j := by
  conv => lhs; rw [← Nat.div_add_mod n 2]
  rw [Nat.add_mul, Nat.pow_succ]
  ac_rfl

/-- A level `k` above the root, of trees of height `j`: indices in `[2^k, 2^(k+1))`, strictly
increasing. -/
def Lvl (k j : Nat) (lv : List (Nat × PTree)) : Prop :=
  (∀ x ∈ lv, 2 ^ k ≤ x.1 ∧ x.1 < 2 ^ (k + 1) ∧ Shaped j x.2) ∧ (lv.map (·.1)).Pairwise (· < ·)

/-- The leaves of a level, at their heap indices. -/
def HL (j : Nat) (lv : List (Nat × PTree)) : List (Nat × Bytes) :=
  lv.flatMap fun x => (x.2.leaves j).map fun q => (x.1 * 2 ^ j + q.1, q.2)

theorem tClimbOne_spec {n : Nat} {t : PTree} {sibs : List Bytes} {x : Nat × PTree} {s : List Bytes}
    (h : tClimbOne n t sibs = some (x, s)) {j : Nat} (hs : Shaped j t) :
    x.1 = n / 2 ∧ Shaped (j + 1) x.2 ∧
      (x.2.leaves (j + 1)).map (fun q => (x.1 * 2 ^ (j + 1) + q.1, q.2)) =
        (t.leaves j).map (fun q => (n * 2 ^ j + q.1, q.2)) := by
  cases sibs with
  | nil => simp [tClimbOne] at h
  | cons s' ss =>
    simp only [tClimbOne, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    have hm := half_mul n j
    refine ⟨rfl, ?_, ?_⟩
    · split
      · exact .node hs (.hidden _ _)
      · exact .node (.hidden _ _) hs
    · split
      · rename_i hb
        simp only [beq_iff_eq] at hb
        simp only [leaves, List.map_nil, List.append_nil, hm, hb, Nat.zero_mul, Nat.add_zero]
      · rename_i hb
        simp only [beq_iff_eq] at hb
        have hb1 : n % 2 = 1 := by omega
        simp only [leaves, List.nil_append, List.map_map, hm, hb1, Nat.one_mul]
        apply List.map_congr_left
        intro q _
        simp only [Function.comp, sh]
        congr 1
        omega

theorem tClimb_spec : ∀ (lv : List (Nat × PTree)) (sibs : List Bytes) (lv' : List (Nat × PTree))
    (s : List Bytes), tClimb lv sibs = some (lv', s) → ∀ k j, Lvl (k + 1) j lv →
      Lvl k (j + 1) lv' ∧ HL (j + 1) lv' = HL j lv ∧ (lv ≠ [] → lv' ≠ []) ∧
        ∀ y ∈ lv', ∃ z ∈ lv, y.1 = z.1 / 2
  | [], sibs, lv', s, h, k, j, _ => by
    simp only [tClimb, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨⟨by simp, by simp⟩, rfl, by simp, by simp⟩
  | [(n, t)], sibs, lv', s, h, k, j, hL => by
    simp only [tClimb, Option.map_eq_some_iff] at h
    obtain ⟨⟨x, s1⟩, hc, he⟩ := h
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    obtain ⟨hn1, hn2, hn3⟩ := hL.1 (n, t) (by simp)
    obtain ⟨hx1, hx2, hx3⟩ := tClimbOne_spec hc hn3
    have p1 : 2 ^ (k + 1) = 2 ^ k * 2 := Nat.pow_succ ..
    have p2 : 2 ^ (k + 1 + 1) = 2 ^ k * 2 * 2 := by rw [Nat.pow_succ, p1]
    simp only at hn1 hn2
    refine ⟨⟨fun y hy => ?_, by simp⟩, ?_, by simp, fun y hy => ⟨(n, t), by simp, ?_⟩⟩
    · simp only [List.mem_singleton] at hy; subst hy
      refine ⟨?_, ?_, hx2⟩ <;> omega
    · simp only [HL, List.flatMap_cons, List.flatMap_nil, List.append_nil, hx3]
    · simp only [List.mem_singleton] at hy; subst hy; exact hx1
  | (n, t) :: (m, u) :: rest, sibs, lv', s, h, k, j, hL => by
    obtain ⟨hL1, hL2⟩ := hL
    simp only [List.map_cons, List.pairwise_cons, List.mem_cons, List.mem_map] at hL2
    obtain ⟨hn1, hn2, hn3⟩ := hL1 (n, t) (by simp)
    obtain ⟨hm1, hm2, hm3⟩ := hL1 (m, u) (by simp)
    simp only at hn1 hn2 hm1 hm2
    have hnm : n < m := hL2.1 m (.inl rfl)
    have hnr : ∀ z ∈ rest, m < z.1 := fun z hz => hL2.2.1 z.1 ⟨z, hz, rfl⟩
    have p1 : 2 ^ (k + 1) = 2 ^ k * 2 := Nat.pow_succ ..
    have p2 : 2 ^ (k + 1 + 1) = 2 ^ k * 2 * 2 := by rw [Nat.pow_succ, p1]
    simp only [tClimb] at h
    by_cases hm : (m == n ^^^ 1) = true
    · simp only [hm, ↓reduceIte, Option.map_eq_some_iff] at h
      obtain ⟨⟨l, s1⟩, hc, he⟩ := h
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      have hmx : m = n + 1 ∧ n % 2 = 0 := by
        simp only [beq_iff_eq, xor_one] at hm; omega
      have hLr : Lvl (k + 1) j rest := ⟨fun z hz => hL1 z (by simp [hz]), by
        have := hL2.2.2; simpa [List.pairwise_map] using this⟩
      obtain ⟨⟨r1, r2⟩, r3, _, r5⟩ := tClimb_spec rest sibs l s1 hc k j hLr
      refine ⟨⟨fun y hy => ?_, ?_⟩, ?_, by simp, fun y hy => ?_⟩
      · simp only [List.mem_cons] at hy
        rcases hy with rfl | hy
        · exact ⟨by simp only; omega, by simp only; omega, .node hn3 hm3⟩
        · exact r1 y hy
      · simp only [List.map_cons, List.pairwise_cons]
        refine ⟨fun b hb => ?_, r2⟩
        simp only [List.mem_map] at hb
        obtain ⟨y, hy, rfl⟩ := hb
        obtain ⟨z, hz, hyz⟩ := r5 y hy
        have := hnr z hz
        omega
      · have hmul := half_mul n j
        rw [hmx.2, Nat.zero_mul, Nat.add_zero] at hmul
        have hmm : m * 2 ^ j = n * 2 ^ j + 2 ^ j := by rw [hmx.1, Nat.add_mul, Nat.one_mul]
        simp only [HL, List.flatMap_cons] at r3 ⊢
        rw [r3, ← List.append_assoc]
        congr 1
        simp only [leaves, List.map_append, List.map_map]
        congr 1
        · apply List.map_congr_left; intro q _; simp only [hmul]
        · apply List.map_congr_left; intro q _; simp only [Function.comp, sh, hmm, hmul]
          congr 1; omega
      · simp only [List.mem_cons] at hy
        rcases hy with rfl | hy
        · exact ⟨(n, t), by simp, rfl⟩
        · obtain ⟨z, hz, e⟩ := r5 y hy; exact ⟨z, by simp [hz], e⟩
    · simp only [hm, Bool.false_eq_true, ↓reduceIte] at h
      cases hc1 : tClimbOne n t sibs with
      | none => simp [hc1] at h
      | some r =>
        obtain ⟨x, s1⟩ := r
        simp only [hc1, Option.map_eq_some_iff] at h
        obtain ⟨⟨l, s2⟩, hc, he⟩ := h
        simp only [Prod.mk.injEq] at he
        obtain ⟨rfl, rfl⟩ := he
        obtain ⟨hx1, hx2, hx3⟩ := tClimbOne_spec hc1 hn3
        have hLt : Lvl (k + 1) j ((m, u) :: rest) := ⟨fun z hz => hL1 z (by simp_all), by
          simp only [List.map_cons, List.pairwise_cons, List.mem_map]
          exact ⟨fun b ⟨z, hz, e⟩ => e ▸ hnr z hz, by simpa [List.pairwise_map] using hL2.2.2⟩⟩
        obtain ⟨⟨r1, r2⟩, r3, _, r5⟩ := tClimb_spec ((m, u) :: rest) s1 l s2 hc k j hLt
        have hgap : n / 2 < m / 2 := by
          simp only [beq_iff_eq, xor_one] at hm; omega
        refine ⟨⟨fun y hy => ?_, ?_⟩, ?_, by simp, fun y hy => ?_⟩
        · simp only [List.mem_cons] at hy
          rcases hy with rfl | hy
          · exact ⟨by omega, by omega, hx2⟩
          · exact r1 y hy
        · simp only [List.map_cons, List.pairwise_cons]
          refine ⟨fun b hb => ?_, r2⟩
          simp only [List.mem_map] at hb
          obtain ⟨y, hy, rfl⟩ := hb
          obtain ⟨z, hz, hyz⟩ := r5 y hy
          simp only [List.mem_cons] at hz
          rcases hz with rfl | hz
          · simp only at hyz; omega
          · have := hnr z hz; omega
        · simp only [HL, List.flatMap_cons] at r3 ⊢
          rw [r3, hx3]
        · simp only [List.mem_cons] at hy
          rcases hy with rfl | hy
          · exact ⟨(n, t), by simp, hx1⟩
          · obtain ⟨z, hz, e⟩ := r5 y hy; exact ⟨z, List.mem_cons_of_mem _ hz, e⟩

theorem tClimbAll_spec : ∀ (d : Nat) (lv : List (Nat × PTree)) (sibs : List Bytes)
    (lv' : List (Nat × PTree)) (s : List Bytes), tClimbAll d lv sibs = some (lv', s) →
      ∀ k j, Lvl (k + d) j lv → Lvl k (j + d) lv' ∧ HL (j + d) lv' = HL j lv ∧ (lv ≠ [] → lv' ≠ [])
  | 0, lv, sibs, lv', s, h, k, j, hL => by
    simp only [tClimbAll, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨hL, rfl, id⟩
  | d + 1, lv, sibs, lv', s, h, k, j, hL => by
    simp only [tClimbAll] at h
    split at h
    · rename_i lv1 s1 hc
      obtain ⟨a1, a2, a3, _⟩ := tClimb_spec lv sibs lv1 s1 hc (k + d) j hL
      obtain ⟨b1, b2, b3⟩ := tClimbAll_spec d lv1 s1 lv' s h k (j + 1) a1
      rw [show j + (d + 1) = j + 1 + d by omega]
      exact ⟨b1, b2.trans a2, fun hne => b3 (a3 hne)⟩
    · simp at h

theorem flatMap_single {α β : Type} (f : α → β) : ∀ L : List α, L.flatMap (fun a => [f a]) = L.map f
  | [] => rfl
  | a :: L => by simp only [List.flatMap_cons, List.map_cons, flatMap_single f L]; rfl

theorem map_injective {α β : Type} {f : α → β} (hf : ∀ a b, f a = f b → a = b) :
    ∀ A B : List α, A.map f = B.map f → A = B
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | a :: A, b :: B, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    rw [hf a b h.1, map_injective hf A B h.2]

theorem le_last {L : List (Nat × Bytes)} (hL : (L.map (·.1)).Pairwise (· < ·)) {a : Nat × Bytes}
    (ha : L.getLast? = some a) : ∀ p ∈ L, p.1 ≤ a.1 := by
  obtain ⟨ys, rfl⟩ := List.getLast?_eq_some_iff.mp ha
  intro p hp
  simp only [List.map_append, List.pairwise_append, List.map_cons, List.map_nil, List.mem_map,
    List.mem_singleton] at hL
  rcases List.mem_append.mp hp with hp | hp
  · exact Nat.le_of_lt (hL.2.2 _ ⟨p, hp, rfl⟩ _ rfl)
  · simp only [List.mem_singleton] at hp; subst hp; exact Nat.le_refl _

/-- The pruned tree a merged opening describes: the climb of its leaves on trees. -/
def openingTree (h : Nat) (L : List (Nat × Bytes)) (sibs : List Bytes) : PTree :=
  match tClimbAll h (L.map fun p => (2 ^ h + p.1, PTree.leaf p.2)) sibs with
  | some (x :: _, _) => x.2
  | _ => .hidden []

/-- An accepted merged opening describes a pruned tree of height `h` with root `R` whose leaves
are exactly the opened `(index, digest)` pairs. -/
theorem rootFromOpening_tree (h : Nat) (L : List (Nat × Bytes)) (sibs : List Bytes) (R : Bytes)
    (hacc : rootFromOpening h L sibs = some R) :
    Shaped h (openingTree h L sibs) ∧ (openingTree h L sibs).hash = R ∧
      (openingTree h L sibs).leaves h = L := by
  unfold rootFromOpening at hacc
  split at hacc
  · simp at hacc
  rename_i h1
  simp only [Bool.or_eq_true, List.isEmpty_iff, Bool.not_eq_true', not_or, Bool.not_eq_false] at h1
  obtain ⟨hne, hinc⟩ := h1
  have hpw := (increasing_iff _).1 hinc
  split at hacc
  · split at hacc
    · rename_i h0 hl
      obtain ⟨hl1, hl2, hl3⟩ := hl
      simp only [List.isEmpty_iff] at hl3; subst hl3
      obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp hl1
      simp only [List.headD_cons, Option.some.injEq] at hl2 hacc
      subst h0; subst hacc
      obtain ⟨i, d⟩ := a
      simp only at hl2; subst hl2
      exact ⟨.leaf d, rfl, rfl⟩
    · simp at hacc
  rename_i h0
  split at hacc
  · simp at hacc
  rename_i hr
  simp only [not_or, Nat.not_le, Decidable.not_not] at hr
  obtain ⟨_, hlast⟩ := hr
  split at hacc
  · rename_i level heq
    simp only [Option.some.injEq] at hacc
    let lv0 := L.map fun p => (2 ^ h + p.1, PTree.leaf p.2)
    have hmap : (L.map fun (i, d) => (2 ^ h + i, d)) = lv0.map hp := by
      simp only [lv0, List.map_map]
      apply List.map_congr_left; intro p _; rfl
    rw [hmap, climbAll_hp] at heq
    simp only [Option.map_eq_some_iff, Prod.mk.injEq] at heq
    obtain ⟨⟨lv', s⟩, ht, hlv, hs⟩ := heq
    simp only at hs hlv
    subst hs; subst hlv
    obtain ⟨a, ha⟩ : ∃ a, L.getLast? = some a := by
      cases hL : L.getLast? with
      | none => simp [List.getLast?_eq_none_iff] at hL; exact absurd hL hne
      | some a => exact ⟨a, rfl⟩
    rw [ha] at hlast
    simp only [Option.map_some, Option.getD_some, Nat.shiftRight_eq_div_pow] at hlast
    have hlt : ∀ p ∈ L, p.1 < 2 ^ h := by
      intro p hp
      have := le_last hpw ha p hp
      have h2 : a.1 < 2 ^ h := by
        rcases Nat.lt_or_ge a.1 (2 ^ h) with h' | h'
        · exact h'
        · have := Nat.div_pos h' (Nat.two_pow_pos h); omega
      omega
    have h00 : Lvl (0 + h) 0 lv0 := by
      refine ⟨fun x hx => ?_, ?_⟩
      · simp only [lv0, List.mem_map] at hx
        obtain ⟨p, hp, rfl⟩ := hx
        have := hlt p hp
        have p1 : 2 ^ (0 + h + 1) = 2 ^ h * 2 := by rw [Nat.zero_add, Nat.pow_succ]
        refine ⟨by simp, by simp only [p1]; omega, .leaf _⟩
      · simp only [lv0, List.map_map]
        simp only [List.pairwise_map] at hpw ⊢
        exact hpw.imp (fun h => by simp only [Function.comp]; omega)
    obtain ⟨b1, b2, b3⟩ := tClimbAll_spec h lv0 sibs lv' [] ht 0 0 h00
    have hlv0 : lv0 ≠ [] := by simp [lv0, hne]
    obtain ⟨x, rfl⟩ : ∃ x, lv' = [x] := by
      match lv', b3 hlv0, b1 with
      | [x], _, _ => exact ⟨x, rfl⟩
      | x :: y :: _, _, b1 =>
        have hx := b1.1 x (by simp)
        have hy := b1.1 y (by simp)
        have hxy := b1.2
        simp only [List.map_cons, List.pairwise_cons, List.mem_cons] at hxy
        have := hxy.1 y.1 (.inl rfl)
        simp at hx hy; omega
    have hx := b1.1 x (by simp)
    simp only [Nat.pow_zero, Nat.zero_add, Nat.pow_one] at hx
    have hx1 : x.1 = 1 := by omega
    subst hacc
    have hot : openingTree h L sibs = x.2 := by
      simp only [openingTree]
      rw [show (L.map fun p => (2 ^ h + p.1, PTree.leaf p.2)) = lv0 from rfl, ht]
    rw [hot]
    refine ⟨hx.2.2, rfl, ?_⟩
    have e1 : HL 0 lv0 = L.map fun p => (2 ^ h + p.1, p.2) := by
      simp only [HL, lv0, List.flatMap_map, leaves, List.map_cons, List.map_nil, Nat.pow_zero,
        Nat.mul_one, Nat.add_zero]
      exact flatMap_single _ _
    rw [e1] at b2
    simp only [HL, List.flatMap_cons, List.flatMap_nil, List.append_nil, Nat.zero_add, hx1,
      Nat.one_mul] at b2
    exact map_injective (fun p q e => by
      simp only [Prod.mk.injEq] at e; exact Prod.ext (by omega) e.2) _ _ b2
  · simp at hacc


/-- **Soundness of the merged opening.** An accepted opening certifies a pruned tree with root
`R` whose leaves are exactly the opened `(index, digest)` pairs. -/
theorem rootFromOpening_sound (h : Nat) (L : List (Nat × Bytes)) (sibs : List Bytes) (R : Bytes)
    (hacc : rootFromOpening h L sibs = some R) : Consistent h L R :=
  ⟨_, rootFromOpening_tree h L sibs R hacc⟩

/-! ## Completeness of the merged opening

The honest opening of a pruned tree: per level from the leaves up, left to right, the sibling of
each node that has leaves under it and whose partner has none. -/

def hasLeaf : PTree → Bool
  | .hidden _ => false
  | .leaf _ => true
  | .node l r => hasLeaf l || hasLeaf r

/-- The subtrees at depth `d` under a tree at heap index `n` that have leaves, with their heap
indices. -/
def cut : Nat → Nat → PTree → List (Nat × PTree)
  | 0, n, t => if hasLeaf t then [(n, t)] else []
  | d + 1, n, .node l r => cut d (2 * n) l ++ cut d (2 * n + 1) r
  | _ + 1, _, _ => []

/-- The siblings the climb takes from depth `d + 1` to depth `d`. -/
def sibsAt : Nat → PTree → List Bytes
  | 0, .node l r =>
    if hasLeaf l && hasLeaf r then [] else if hasLeaf l then [r.hash] else if hasLeaf r then [l.hash]
    else []
  | d + 1, .node l r => sibsAt d l ++ sibsAt d r
  | _, _ => []

/-- The honest siblings of a tree of height `d`, in the order the climb takes them. -/
def honestSibs : Nat → PTree → List Bytes
  | 0, _ => []
  | d + 1, t => sibsAt d t ++ honestSibs d t

theorem leaves_nil_of_hasLeaf : ∀ {k : Nat} {t : PTree}, hasLeaf t = false → t.leaves k = []
  | _, .hidden _, _ => by simp [leaves]
  | _, .leaf _, h => by simp [hasLeaf] at h
  | 0, .node _ _, _ => rfl
  | k + 1, .node l r, h => by
    simp only [hasLeaf, Bool.or_eq_false_iff] at h
    simp [leaves, leaves_nil_of_hasLeaf h.1, leaves_nil_of_hasLeaf h.2]

theorem cut_idx : ∀ (d n : Nat) (t : PTree), ∀ x ∈ cut d n t, x.1 / 2 ^ d = n
  | 0, n, t, x, hx => by
    simp only [cut] at hx
    split at hx
    · simp only [List.mem_singleton] at hx; subst hx; simp
    · simp at hx
  | d + 1, n, .node l r, x, hx => by
    simp only [cut, List.mem_append] at hx
    rw [Nat.pow_succ, ← Nat.div_div_eq_div_mul]
    rcases hx with hx | hx
    · rw [cut_idx d _ l x hx]; omega
    · rw [cut_idx d _ r x hx]; omega
  | _ + 1, _, .hidden _, x, hx => by simp [cut] at hx
  | _ + 1, _, .leaf _, x, hx => by simp [cut] at hx

theorem climb_append : ∀ (A B : List (Nat × Bytes)) (s : List Bytes),
    (∀ a ∈ A, ∀ b ∈ B, a.1 / 2 < b.1 / 2) →
    climb (A ++ B) s = (climb A s).bind fun r => (climb B r.2).map fun r' => (r.1 ++ r'.1, r'.2)
  | [], B, s, _ => by
    simp only [List.nil_append, climb, Option.bind_some, List.nil_append]
    cases climb B s <;> rfl
  | [(n, d)], [], s, _ => by
    simp only [List.append_nil, climb]
    cases climbOne n d s <;> rfl
  | [(n, d)], (m, e) :: B, s, hAB => by
    have hne : (m == n ^^^ 1) = false := by
      have := hAB (n, d) (by simp) (m, e) (by simp)
      simp only [beq_eq_false_iff_ne, ne_eq, xor_one]; simp only at this; omega
    simp only [List.cons_append, List.nil_append, climb, hne, Bool.false_eq_true, ↓reduceIte]
    cases climbOne n d s with
    | none => rfl
    | some r => simp only [Option.map_some, Option.bind_some]; cases climb ((m, e) :: B) r.2 <;> rfl
  | (n, d) :: (m, e) :: A, B, s, hAB => by
    simp only [List.cons_append, climb]
    by_cases hm : (m == n ^^^ 1) = true
    · simp only [hm, ↓reduceIte]
      rw [climb_append A B s (fun a ha b hb => hAB a (by simp [ha]) b hb)]
      cases climb A s with
      | none => rfl
      | some r => simp only [Option.bind_some, Option.map_some, Option.map_map]; cases climb B r.2 <;> rfl
    · simp only [hm, Bool.false_eq_true, ↓reduceIte]
      cases climbOne n d s with
      | none => rfl
      | some r =>
        simp only
        have := climb_append ((m, e) :: A) B r.2 (fun a ha b hb => hAB a (by simp_all) b hb)
        simp only [List.cons_append] at this
        rw [this]
        cases climb ((m, e) :: A) r.2 with
        | none => rfl
        | some r' => simp only [Option.bind_some, Option.map_some, Option.map_map]; cases climb B r'.2 <;> rfl

theorem cut_climb : ∀ (d n k : Nat) (t : PTree), Shaped k t → d + 1 ≤ k → ∀ rest : List Bytes,
    climb ((cut (d + 1) n t).map hp) (sibsAt d t ++ rest) = some ((cut d n t).map hp, rest)
  | 0, n, k, t, hs, hk, rest => by
    cases hs with
    | hidden _ _ => simp [cut, sibsAt, hasLeaf, climb]
    | leaf _ => omega
    | @node k l r hl hr =>
      have hx : (2 * n) ^^^ 1 = 2 * n + 1 := by rw [xor_one]; omega
      have h2 : 2 * n / 2 = n := by omega
      have h3 : (2 * n + 1) / 2 = n := by omega
      have h4 : (2 * n + 1) % 2 = 1 := by omega
      cases hl' : hasLeaf l <;> cases hr' : hasLeaf r <;>
        simp [cut, sibsAt, hasLeaf, hl', hr', climb, climbOne, hp, hx, h2, h3, h4, PTree.hash]
  | d + 1, n, k, t, hs, hk, rest => by
    cases hs with
    | hidden _ _ => simp [cut, sibsAt, climb]
    | leaf _ => omega
    | @node k l r hl hr =>
      simp only [cut, sibsAt, List.map_append, List.append_assoc]
      rw [climb_append _ _ _ (fun a ha b hb => by
        simp only [List.mem_map] at ha hb
        obtain ⟨a', ha', rfl⟩ := ha
        obtain ⟨b', hb', rfl⟩ := hb
        have e1 := cut_idx (d + 1) _ l a' ha'
        have e2 := cut_idx (d + 1) _ r b' hb'
        simp only [hp]
        rw [Nat.pow_succ', ← Nat.div_div_eq_div_mul] at e1 e2
        rcases Nat.lt_or_ge (a'.1 / 2) (b'.1 / 2) with h | h
        · exact h
        · have := Nat.div_le_div_right (c := 2 ^ d) h; omega)]
      rw [cut_climb d (2 * n) k l hl (by omega) (sibsAt d r ++ rest)]
      simp only [Option.bind_some]
      rw [cut_climb d (2 * n + 1) k r hr (by omega) rest]
      rfl

theorem climbAll_cut : ∀ (d k : Nat) (t : PTree), Shaped k t → d ≤ k → ∀ rest : List Bytes,
    climbAll d ((cut d 1 t).map hp) (honestSibs d t ++ rest) = some ((cut 0 1 t).map hp, rest)
  | 0, _, _, _, _, _ => rfl
  | d + 1, k, t, hs, hk, rest => by
    simp only [climbAll, honestSibs, List.append_assoc]
    rw [cut_climb d 1 k t hs hk]
    exact climbAll_cut d k t hs (by omega) rest

theorem cut_leaves : ∀ (k n : Nat) (t : PTree), Shaped k t →
    (cut k n t).map hp = (t.leaves k).map fun q => (n * 2 ^ k + q.1, q.2)
  | _, n, _, .hidden k d => by cases k <;> simp [cut, hasLeaf, leaves]
  | _, n, _, .leaf d => by simp [cut, hasLeaf, leaves, hp, PTree.hash]
  | _, n, _, @Shaped.node k l r hl hr => by
    simp only [cut, leaves, List.map_append, List.map_map, cut_leaves k _ l hl, cut_leaves k _ r hr]
    have e : n * 2 ^ (k + 1) = 2 * n * 2 ^ k := by rw [Nat.pow_succ]; ac_rfl
    congr 1
    · apply List.map_congr_left; intro q _; simp only [e]
    · apply List.map_congr_left; intro q _; simp only [Function.comp, e, sh, Nat.add_mul, Nat.one_mul]
      congr 1; omega

/-- **Completeness of the merged opening.** A leaf set consistent with `R`, nonempty, in a tree
of height below `64`, is accepted with root `R` by the honest siblings. (`rootFromOpening`'s
other side conditions, strictly increasing indices below `2^h`, follow from consistency.) -/
theorem rootFromOpening_complete (h : Nat) (L : List (Nat × Bytes)) (R : Bytes) (hc : Consistent h L R)
    (hne : L ≠ []) (h64 : h < 64) : ∃ sibs, rootFromOpening h L sibs = some R := by
  obtain ⟨t, hs, hR, hL⟩ := hc
  obtain ⟨hb, hpw⟩ := leaves_bound hs
  rw [hL] at hb hpw
  have hinc := (increasing_iff _).2 hpw
  have ht : hasLeaf t = true := by
    cases e : hasLeaf t
    · rw [leaves_nil_of_hasLeaf e] at hL; exact absurd hL.symm hne
    · rfl
  by_cases h0 : h = 0
  · subst h0
    cases hs with
    | hidden _ d => simp only [leaves] at hL; exact absurd hL.symm hne
    | leaf d =>
      refine ⟨[], ?_⟩
      simp only [leaves] at hL; subst hL; subst hR
      simp [rootFromOpening, increasing, PTree.hash]
  refine ⟨honestSibs h t, ?_⟩
  obtain ⟨a, ha⟩ : ∃ a, L.getLast? = some a := by
    cases e : L.getLast? with
    | none => simp [List.getLast?_eq_none_iff] at e; exact absurd e hne
    | some a => exact ⟨a, rfl⟩
  have hla : a.1 < 2 ^ h := hb a (List.mem_of_getLast? ha)
  have hmap : (L.map fun (i, d) => (2 ^ h + i, d)) = (cut h 1 t).map hp := by
    rw [cut_leaves h 1 t hs, hL, Nat.one_mul]
  have hcl := climbAll_cut h h t hs (Nat.le_refl _) []
  rw [List.append_nil] at hcl
  simp only [cut, ht, ↓reduceIte, List.map_cons, List.map_nil] at hcl
  have hdiv : a.1 >>> h = 0 := by
    rw [Nat.shiftRight_eq_div_pow]; exact Nat.div_eq_of_lt hla
  simp only [rootFromOpening, List.isEmpty_iff, hne, hinc, Bool.not_true, Bool.or_false, h0,
    ↓reduceIte, ha, Option.map_some, Option.getD_some, hdiv, Nat.not_le.2 h64,
    ne_eq, not_true_eq_false, or_self, hmap, hcl, List.headD_cons, hp, hR]


/-! ## Completeness of the canopy paths

The honest canopy is the tree's nodes at depth `c`, which exist when no subtree above that depth
is opaque (`FullTo c`): a canopy node under an opaque digest would be a preimage of `hashNode`. -/

/-- No opaque subtree above depth `c`. -/
def FullTo : Nat → PTree → Prop
  | 0, _ => True
  | c + 1, .node l r => FullTo c l ∧ FullTo c r
  | _ + 1, _ => False

/-- The nodes at depth `c`, left to right. -/
def canopyOf : Nat → PTree → List Bytes
  | 0, t => [t.hash]
  | c + 1, .node l r => canopyOf c l ++ canopyOf c r
  | _ + 1, _ => []

/-- The subtree at depth `c` and position `p`. -/
def descend : Nat → Nat → PTree → PTree
  | 0, _, t => t
  | c + 1, p, .node l r => if p < 2 ^ c then descend c p l else descend c (p - 2 ^ c) r
  | _ + 1, _, t => t

/-- The leaf at index `i` of a tree of height `k` and its siblings from the leaf up. -/
def pathIn : Nat → Nat → PTree → Option (Bytes × List Bytes)
  | 0, _, .leaf d => some (d, [])
  | k + 1, i, .node l r =>
    if i < 2 ^ k then (pathIn k i l).map fun x => (x.1, x.2 ++ [r.hash])
    else (pathIn k (i - 2 ^ k) r).map fun x => (x.1, x.2 ++ [l.hash])
  | _, _, _ => none

/-- The honest query for index `i`: the leaf digest and its `h - c` siblings. -/
def honestQuery (h c : Nat) (t : PTree) (i : Nat) : Nat × Bytes × List Bytes :=
  let x := (pathIn (h - c) (i % 2 ^ (h - c)) (descend c (i / 2 ^ (h - c)) t)).getD ([], [])
  (i, x.1, x.2)

theorem canopyOf_length : ∀ (c : Nat) (t : PTree), FullTo c t → (canopyOf c t).length = 2 ^ c
  | 0, _, _ => rfl
  | c + 1, .node l r, hf => by
    simp only [canopyOf, List.length_append, canopyOf_length c l hf.1, canopyOf_length c r hf.2,
      Nat.pow_succ]
    omega
  | _ + 1, .hidden _, hf => hf.elim
  | _ + 1, .leaf _, hf => hf.elim

theorem canopyRoot_canopyOf : ∀ (c : Nat) (t : PTree), FullTo c t → canopyRoot c (canopyOf c t) = t.hash
  | 0, _, _ => rfl
  | c + 1, .node l r, hf => by
    simp only [canopyOf, PTree.hash]
    rw [canopyRoot_append c _ _ (canopyOf_length c l hf.1) (canopyOf_length c r hf.2),
      canopyRoot_canopyOf c l hf.1, canopyRoot_canopyOf c r hf.2]
  | _ + 1, .hidden _, hf => hf.elim
  | _ + 1, .leaf _, hf => hf.elim

theorem canopyOf_getElem? : ∀ (c : Nat) (t : PTree) (p : Nat), FullTo c t → p < 2 ^ c →
    (canopyOf c t)[p]? = some (descend c p t).hash
  | 0, t, p, _, hp => by
    have : p = 0 := by simpa using hp
    subst this; rfl
  | c + 1, .node l r, p, hf, hp => by
    simp only [canopyOf, descend]
    by_cases hpc : p < 2 ^ c
    · rw [List.getElem?_append_left (by rw [canopyOf_length c l hf.1]; exact hpc)]
      simp only [hpc, ↓reduceIte]
      exact canopyOf_getElem? c l p hf.1 hpc
    · rw [List.getElem?_append_right (by rw [canopyOf_length c l hf.1]; omega),
        canopyOf_length c l hf.1]
      simp only [hpc, ↓reduceIte]
      exact canopyOf_getElem? c r _ hf.2 (by rw [Nat.pow_succ] at hp; omega)
  | _ + 1, .hidden _, _, hf, _ => hf.elim
  | _ + 1, .leaf _, _, hf, _ => hf.elim

theorem climbPath_append : ∀ (ss ts : List Bytes) (i : Nat) (d : Bytes),
    climbPath i d (ss ++ ts) = climbPath (i / 2 ^ ss.length) (climbPath i d ss) ts
  | [], _, i, _ => by simp [climbPath]
  | s :: ss, ts, i, d => by
    simp only [List.cons_append, climbPath, List.length_cons]
    rw [climbPath_append ss ts, Nat.div_div_eq_div_mul, ← Nat.pow_succ']

theorem climbPath_mod : ∀ (ss : List Bytes) (i i' : Nat) (d : Bytes),
    i % 2 ^ ss.length = i' % 2 ^ ss.length → climbPath i d ss = climbPath i' d ss
  | [], _, _, _, _ => rfl
  | s :: ss, i, i', d, h => by
    simp only [List.length_cons] at h
    have h2 : i % 2 = i' % 2 := by
      have e1 := Nat.mod_mod_of_dvd i (Nat.pow_dvd_pow 2 (Nat.succ_le_succ (Nat.zero_le ss.length)))
      have e2 := Nat.mod_mod_of_dvd i' (Nat.pow_dvd_pow 2 (Nat.succ_le_succ (Nat.zero_le ss.length)))
      simp only [Nat.pow_one] at e1 e2
      rw [← e1, ← e2, h]
    have hd : i / 2 % 2 ^ ss.length = i' / 2 % 2 ^ ss.length := by
      rw [← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self, ← Nat.pow_succ', h]
    simp only [climbPath, h2]
    exact climbPath_mod ss _ _ _ hd

theorem pathIn_spec : ∀ (k : Nat) (u : PTree) (i : Nat) (d : Bytes), Shaped k u → (i, d) ∈ u.leaves k →
    ∃ ss, pathIn k i u = some (d, ss) ∧ ss.length = k ∧ climbPath i d ss = u.hash
  | _, _, i, d, .hidden k e, hm => by simp [leaves] at hm
  | _, _, i, d, .leaf e, hm => by
    simp only [leaves, List.mem_singleton, Prod.mk.injEq] at hm
    obtain ⟨rfl, rfl⟩ := hm
    exact ⟨[], rfl, rfl, rfl⟩
  | _, _, i, d, @Shaped.node k l r hl hr, hm => by
    obtain ⟨bl, _⟩ := leaves_bound hl
    obtain ⟨br, _⟩ := leaves_bound hr
    simp only [leaves, List.mem_append, List.mem_map, sh] at hm
    rcases hm with hm | ⟨⟨j, e⟩, hj, he⟩
    · have hi := bl _ hm
      obtain ⟨ss, h1, h2, h3⟩ := pathIn_spec k l i d hl hm
      refine ⟨ss ++ [r.hash], by simp [pathIn, hi, h1], by simp [h2], ?_⟩
      rw [climbPath_append, h3, h2, Nat.div_eq_of_lt hi]
      simp [climbPath, PTree.hash]
    · simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      have hj' := br _ hj
      simp only at hj'
      obtain ⟨ss, h1, h2, h3⟩ := pathIn_spec k r j e hr hj
      have hsub : j + 2 ^ k - 2 ^ k = j := by omega
      have hnl : ¬ j + 2 ^ k < 2 ^ k := by omega
      refine ⟨ss ++ [l.hash], by simp [pathIn, hsub, hnl, h1], by simp [h2], ?_⟩
      have hdiv : (j + 2 ^ k) / 2 ^ k = 1 := by
        rw [show j + 2 ^ k = j + 1 * 2 ^ k by omega, Nat.add_mul_div_right _ _ (Nat.two_pow_pos k),
          Nat.div_eq_of_lt hj']
      rw [climbPath_append, h2, hdiv,
        climbPath_mod ss (j + 2 ^ k) j e (by rw [h2, Nat.add_mod_right]), h3]
      simp [climbPath, PTree.hash]

theorem shaped_descend : ∀ (c k : Nat) (p : Nat) (t : PTree), Shaped (c + k) t → Shaped k (descend c p t)
  | 0, k, _, t, hs => by simpa [descend] using hs
  | c + 1, k, p, t, hs => by
    rw [show c + 1 + k = (c + k) + 1 by omega] at hs
    cases hs with
    | hidden _ d => exact .hidden _ _
    | node hl hr =>
      simp only [descend]
      split
      · exact shaped_descend c k _ _ hl
      · exact shaped_descend c k _ _ hr

theorem mem_leaves_descend : ∀ (c k : Nat) (t : PTree) (i : Nat) (d : Bytes), Shaped (c + k) t →
    (i, d) ∈ t.leaves (c + k) → (i % 2 ^ k, d) ∈ (descend c (i / 2 ^ k) t).leaves k
  | 0, k, t, i, d, hs, hm => by
    simp only [Nat.zero_add] at hs hm
    have hi := (leaves_bound hs).1 _ hm
    simp only [descend, Nat.mod_eq_of_lt hi]
    exact hm
  | c + 1, k, t, i, d, hs, hm => by
    have hck : c + 1 + k = (c + k) + 1 := by omega
    rw [hck] at hs hm
    have hpos := Nat.two_pow_pos k
    cases hs with
    | hidden _ e => simp [leaves] at hm
    | @node _ l r hl hr =>
      simp only [leaves, List.mem_append, List.mem_map, sh] at hm
      simp only [descend]
      rcases hm with hm | ⟨⟨j, e⟩, hj, he⟩
      · have hi := (leaves_bound hl).1 _ hm
        have hlt : i / 2 ^ k < 2 ^ c :=
          (Nat.div_lt_iff_lt_mul hpos).2 (by rw [← Nat.pow_add]; exact hi)
        simp only [hlt, ↓reduceIte]
        exact mem_leaves_descend c k l i d hl hm
      · simp only [Prod.mk.injEq] at he
        obtain ⟨rfl, rfl⟩ := he
        have hpk : 2 ^ (c + k) = 2 ^ c * 2 ^ k := Nat.pow_add ..
        have e1 : (j + 2 ^ (c + k)) / 2 ^ k = j / 2 ^ k + 2 ^ c := by
          rw [hpk, Nat.add_mul_div_right _ _ hpos]
        have e2 : (j + 2 ^ (c + k)) % 2 ^ k = j % 2 ^ k := by
          rw [hpk, Nat.add_mul_mod_self_right]
        have hnl : ¬ j / 2 ^ k + 2 ^ c < 2 ^ c := Nat.not_lt.2 (Nat.le_add_left _ _)
        rw [e1, e2]
        simp only [hnl, ↓reduceIte, Nat.add_sub_cancel]
        exact mem_leaves_descend c k r j e hr hj

/-- **Completeness of the canopy paths.** For a pruned tree with no opaque subtree above depth
`c`, every list of its leaf indices (repeats allowed, any order) is accepted with the tree's root,
from its canopy and its honest paths, and each query carries the leaf's digest. -/
theorem rootFromPaths_complete (h c : Nat) (L : List (Nat × Bytes)) (R : Bytes) (t : PTree)
    (hs : Shaped h t) (hR : t.hash = R) (hL : t.leaves h = L) (hf : FullTo c t) (hc : c ≤ h)
    (Q : List Nat) (hQ : ∀ i ∈ Q, i ∈ L.map (·.1)) :
    rootFromPaths h c (canopyOf c t) (Q.map (honestQuery h c t)) = some R ∧
      ∀ q ∈ Q.map (honestQuery h c t), (q.1, q.2.1) ∈ L := by
  have hk : h = c + (h - c) := by omega
  have hq : ∀ i ∈ Q, queryOk h c (canopyOf c t) (honestQuery h c t i) = true ∧
      ((honestQuery h c t i).1, (honestQuery h c t i).2.1) ∈ L := by
    intro i hi
    obtain ⟨⟨_, d⟩, hm, rfl⟩ := List.mem_map.1 (hQ i hi)
    rw [← hL] at hm
    have hb := (leaves_bound hs).1 _ hm
    simp only at hb
    have hs' : Shaped (c + (h - c)) t := hk ▸ hs
    have hm' : (_, d) ∈ t.leaves (c + (h - c)) := hk ▸ hm
    have hml := mem_leaves_descend c (h - c) t _ d hs' hm'
    obtain ⟨ss, h1, h2, h3⟩ := pathIn_spec (h - c) _ _ d (shaped_descend c (h - c) _ t hs') hml
    have hpos := Nat.two_pow_pos (h - c)
    have hp : _ / 2 ^ (h - c) < 2 ^ c :=
      (Nat.div_lt_iff_lt_mul hpos).2 (by rw [← Nat.pow_add, ← hk]; exact hb)
    simp only [honestQuery, h1, Option.getD_some]
    refine ⟨?_, hL ▸ hm⟩
    simp only [queryOk, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Nat.shiftRight_eq_div_pow]
    refine ⟨⟨hb, h2⟩, ?_⟩
    rw [canopyOf_getElem? c t _ hf hp, ← h3]
    congr 1
    exact climbPath_mod ss _ _ d (by rw [h2, Nat.mod_mod])
  refine ⟨?_, ?_⟩
  · have hall : (Q.map (honestQuery h c t)).all (queryOk h c (canopyOf c t)) = true := by
      rw [List.all_eq_true]
      intro q hq'
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hq'
      exact (hq i hi).1
    have hcond : c ≤ h ∧ (canopyOf c t).length = 2 ^ c ∧
        (Q.map (honestQuery h c t)).all (queryOk h c (canopyOf c t)) = true :=
      ⟨hc, canopyOf_length c t hf, hall⟩
    simp only [rootFromPaths, hcond, and_self, ↓reduceIte, canopyRoot_canopyOf c t hf, hR]
  · intro q hq'
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hq'
    exact (hq i hi).2


/-! ## The two encodings accept the same leaf sets

Against the committed tree `T` (every leaf known, no opaque subtree): a set of `T`'s leaves is
accepted by some merged opening and by some canopy paths with root `T.hash`; a leaf set either
encoding accepts with that root is a set of `T`'s leaves, or `hashNode` collides among the pairs
`T` and that opening hash. A collision is always among named pairs: `hashNode` has infinitely
many inputs and finitely many outputs, so "no collision anywhere" is false. -/

/-- A tree without opaque subtrees. -/
def Full : PTree → Prop
  | .hidden _ => False
  | .leaf _ => True
  | .node l r => Full l ∧ Full r

theorem fullTo_of_full : ∀ (c k : Nat) (t : PTree), Shaped k t → Full t → c ≤ k → FullTo c t
  | 0, _, _, _, _, _ => trivial
  | c + 1, _, _, .hidden _ _, hf, _ => hf.elim
  | c + 1, _, _, .leaf _, _, hc => by omega
  | c + 1, _, _, @Shaped.node k l r hl hr, hf, hc =>
    ⟨fullTo_of_full c k l hl hf.1 (by omega), fullTo_of_full c k r hr hf.2 (by omega)⟩

theorem CollisionAmong.mono {S S' : List (Bytes × Bytes)} (h : CollisionAmong S)
    (hs : ∀ x ∈ S, x ∈ S') : CollisionAmong S' := by
  obtain ⟨x, hx, y, hy, hne, he⟩ := h
  exact ⟨x, hs x hx, y, hs y hy, hne, he⟩

/-- Without a collision among pairs `S` holding those of `P` and `T`, a pruned tree with the hash
of a full tree has only leaves of it. -/
theorem leaves_sub {S : List (Bytes × Bytes)} (hnc : ¬CollisionAmong S) :
    ∀ {k : Nat} {P T : PTree}, Shaped k P → Shaped k T → Full T → P.hash = T.hash →
      (∀ x ∈ P.pairs, x ∈ S) → (∀ x ∈ T.pairs, x ∈ S) → ∀ p ∈ P.leaves k, p ∈ T.leaves k
  | _, _, _, .hidden _ _, _, _, _, _, _, p, hp => by simp [leaves] at hp
  | _, _, T, .leaf d, hT, hf, he, _, _, p, hp => by
    cases hT with
    | hidden _ _ => exact hf.elim
    | leaf d' => simp only [PTree.hash] at he; subst he; exact hp
  | _, _, T, @Shaped.node k l r hl hr, hT, hf, he, hP, hTS, p, hp => by
    cases hT with
    | hidden _ _ => exact hf.elim
    | @node _ l' r' hl' hr' =>
      simp only [PTree.hash] at he
      have e := hashNode_inj_on hnc (hP (l.hash, r.hash) (by simp [PTree.pairs]))
        (hTS (l'.hash, r'.hash) (by simp [PTree.pairs])) he
      simp only [Prod.mk.injEq] at e
      have sub {t u : PTree} (h : ∀ x ∈ (PTree.node t u).pairs, x ∈ S) :
          (∀ x ∈ t.pairs, x ∈ S) ∧ ∀ x ∈ u.pairs, x ∈ S :=
        ⟨fun x hx => h x (by simp [PTree.pairs, hx]), fun x hx => h x (by simp [PTree.pairs, hx])⟩
      simp only [leaves, List.mem_append, List.mem_map] at hp ⊢
      rcases hp with hp | ⟨q, hq, rfl⟩
      · exact .inl (leaves_sub hnc hl hl' hf.1 e.1 (sub hP).1 (sub hTS).1 p hp)
      · exact .inr ⟨q, leaves_sub hnc hr hr' hf.2 e.2 (sub hP).2 (sub hTS).2 q hq, rfl⟩

/-- The tree `t` keeping the leaves whose index (counted from `off`) is in `S`, the others
opaque. -/
def prune : Nat → Nat → List Nat → PTree → PTree
  | _, _, _, .hidden d => .hidden d
  | _, off, S, .leaf d => if off ∈ S then .leaf d else .hidden d
  | 0, _, _, t => t
  | k + 1, off, S, .node l r => .node (prune k off S l) (prune k (off + 2 ^ k) S r)

theorem prune_spec : ∀ {k : Nat} {t : PTree} (off : Nat) (S : List Nat), Shaped k t →
    Shaped k (prune k off S t) ∧ (prune k off S t).hash = t.hash ∧
      (prune k off S t).leaves k = (t.leaves k).filter fun q => off + q.1 ∈ S
  | _, _, off, S, .hidden k d => by
    rw [show prune k off S (.hidden d) = .hidden d by simp [prune]]
    exact ⟨.hidden _ _, rfl, by simp [leaves]⟩
  | _, _, off, S, .leaf d => by
    by_cases h : off ∈ S
    · rw [show prune 0 off S (.leaf d) = .leaf d by simp [prune, h]]
      exact ⟨.leaf d, rfl, by simp [leaves, h]⟩
    · rw [show prune 0 off S (.leaf d) = .hidden d by simp [prune, h]]
      exact ⟨.hidden _ _, rfl, by simp [leaves, h]⟩
  | _, _, off, S, @Shaped.node k l r hl hr => by
    obtain ⟨sl, hl1, ll⟩ := prune_spec off S hl
    obtain ⟨sr, hr1, lr⟩ := prune_spec (off + 2 ^ k) S hr
    refine ⟨.node sl sr, by simp [prune, PTree.hash, hl1, hr1], ?_⟩
    simp only [prune, leaves, ll, lr, List.filter_append, List.filter_map]
    congr 2
    apply List.filter_congr
    intro q _
    simp only [Function.comp, sh, show off + (q.1 + 2 ^ k) = off + 2 ^ k + q.1 by omega]

/-- A strictly increasing set of a tree's leaves is consistent with its root. -/
theorem consistent_of_sub {h : Nat} {T : PTree} (hT : Shaped h T) {L : List (Nat × Bytes)}
    (hinc : (L.map (·.1)).Pairwise (· < ·)) (hsub : ∀ p ∈ L, p ∈ T.leaves h) :
    Consistent h L T.hash := by
  obtain ⟨s, e, l⟩ := prune_spec 0 (L.map (·.1)) hT
  refine ⟨_, s, e, ?_⟩
  rw [l]
  have hTpw := (leaves_bound hT).2
  apply eq_of_mem_iff _ _ (hTpw.sublist ((List.filter_sublist).map _)) hinc
  intro p
  simp only [List.mem_filter, Nat.zero_add, decide_eq_true_eq, List.mem_map]
  constructor
  · rintro ⟨hp, ⟨q, hq, e⟩⟩
    have hq' := hsub q hq
    rw [show q = (p.1, q.2) from Prod.ext e rfl] at hq hq'
    rw [digest_unique hTpw hq' hp] at hq
    exact hq
  · intro hp; exact ⟨hsub p hp, p, hp, rfl⟩

/-- **Both encodings accept the leaf sets of the committed tree, and only those up to a
collision.** For a full tree `T` of height `h < 64`, a canopy depth `c ≤ h`, and a nonempty leaf
set `L` strictly increasing in index: if every pair of `L` is a leaf of `T`, some merged opening
and some canopy paths accept `L` with root `T.hash`; if a merged opening or canopy paths accept
`L` with root `T.hash`, every pair of `L` is a leaf of `T` or `hashNode` collides among the pairs
of `T` and of the tree the accepted opening describes. -/
theorem opening_iff_paths (h c : Nat) (T : PTree) (hT : Shaped h T) (hF : Full T) (hc : c ≤ h)
    (h64 : h < 64) (L : List (Nat × Bytes)) (hne : L ≠ []) (hinc : increasing (L.map (·.1)) = true) :
    ((∀ p ∈ L, p ∈ T.leaves h) → ∃ sibs, rootFromOpening h L sibs = some T.hash) ∧
    (∀ sibs, rootFromOpening h L sibs = some T.hash →
      (∀ p ∈ L, p ∈ T.leaves h) ∨ CollisionAmong (T.pairs ++ (openingTree h L sibs).pairs)) ∧
    ((∀ p ∈ L, p ∈ T.leaves h) → ∃ (canopy : List Bytes) (Q : List (Nat × Bytes × List Bytes)),
      Q.map (fun q => (q.1, q.2.1)) = L ∧ rootFromPaths h c canopy Q = some T.hash) ∧
    (∀ (canopy : List Bytes) (Q : List (Nat × Bytes × List Bytes)),
      Q.map (fun q => (q.1, q.2.1)) = L → rootFromPaths h c canopy Q = some T.hash →
      (∀ p ∈ L, p ∈ T.leaves h) ∨ CollisionAmong (T.pairs ++ pathsPairs h c canopy Q)) := by
  have hpw := (increasing_iff _).1 hinc
  have hTpw := (leaves_bound hT).2
  refine ⟨fun hsub => rootFromOpening_complete h L _ (consistent_of_sub hT hpw hsub) hne h64,
    fun sibs hacc => ?_, fun hsub => ?_, fun canopy Q hQ hacc => ?_⟩
  · by_cases hcol : CollisionAmong (T.pairs ++ (openingTree h L sibs).pairs)
    · exact .inr hcol
    obtain ⟨sP, eP, lP⟩ := rootFromOpening_tree h L sibs _ hacc
    refine .inl fun p hp => leaves_sub hcol sP hT hF eP (fun x hx => by simp [hx])
      (fun x hx => by simp [hx]) p (by rw [lP]; exact hp)
  · have hall := rootFromPaths_complete h c _ _ T hT rfl rfl (fullTo_of_full c h T hT hF hc) hc
      (L.map (·.1)) (fun i hi => by
        obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hi
        exact List.mem_map.2 ⟨p, hsub p hp, rfl⟩)
    refine ⟨canopyOf c T, (L.map (·.1)).map (honestQuery h c T), ?_, hall.1⟩
    rw [List.map_map, List.map_map]
    conv => rhs; rw [← List.map_id L]
    apply List.map_congr_left
    intro p hp
    have hq := hall.2 _ (List.mem_map.2 ⟨p.1, List.mem_map.2 ⟨p, hp, rfl⟩, rfl⟩)
    simp only [Function.comp, honestQuery] at hq ⊢
    exact Prod.ext rfl (digest_unique hTpw hq (hsub p hp))
  · by_cases hcol : CollisionAmong (T.pairs ++ pathsPairs h c canopy Q)
    · exact .inr hcol
    have hnc : ¬CollisionAmong (pathsPairs h c canopy Q) :=
      fun h' => hcol (h'.mono fun x hx => by simp [hx])
    obtain ⟨sP, eP, lP, pP⟩ := rootFromPaths_tree h c canopy Q _ hacc hnc
    refine .inl fun p hp => leaves_sub hcol sP hT hF eP (fun x hx => by simp [pP x hx])
      (fun x hx => by simp [hx]) p ((lP p).2 (hQ ▸ hp))

/-- The sentence of wire.md 9.2 (E4), merged to canopy: a leaf set of the committed tree that a
merged opening accepts is accepted by some canopy paths, or `hashNode` collides among the pairs
of `T` and of that opening. -/
theorem opening_to_paths (h c : Nat) (T : PTree) (hT : Shaped h T) (hF : Full T) (hc : c ≤ h)
    (h64 : h < 64) (L : List (Nat × Bytes)) (hne : L ≠ []) (hinc : increasing (L.map (·.1)) = true)
    (sibs : List Bytes) (hacc : rootFromOpening h L sibs = some T.hash) :
    (∃ (canopy : List Bytes) (Q : List (Nat × Bytes × List Bytes)),
      Q.map (fun q => (q.1, q.2.1)) = L ∧ rootFromPaths h c canopy Q = some T.hash) ∨
      CollisionAmong (T.pairs ++ (openingTree h L sibs).pairs) := by
  obtain ⟨_, ho, hp, _⟩ := opening_iff_paths h c T hT hF hc h64 L hne hinc
  exact (ho sibs hacc).imp_left hp

/-- The sentence of wire.md 9.2 (E4), canopy to merged. -/
theorem paths_to_opening (h c : Nat) (T : PTree) (hT : Shaped h T) (hF : Full T) (hc : c ≤ h)
    (h64 : h < 64) (L : List (Nat × Bytes)) (hne : L ≠ []) (hinc : increasing (L.map (·.1)) = true)
    (canopy : List Bytes) (Q : List (Nat × Bytes × List Bytes)) (hQ : Q.map (fun q => (q.1, q.2.1)) = L)
    (hacc : rootFromPaths h c canopy Q = some T.hash) :
    (∃ sibs, rootFromOpening h L sibs = some T.hash) ∨ CollisionAmong (T.pairs ++ pathsPairs h c canopy Q) := by
  obtain ⟨hm, _, _, hq⟩ := opening_iff_paths h c T hT hF hc h64 L hne hinc
  exact (hq canopy Q hQ hacc).imp_left hm

/-! ## Instances and teeth

A tree of height 2 over the leaf digests `[1]`, `[2]`, `[3]`, `[4]`; its nodes are `hashNode`'s,
named, never evaluated. -/

/-- The full tree of height 2 over four one-byte leaves. -/
def T2 : PTree := .node (.node (.leaf [1]) (.leaf [2])) (.node (.leaf [3]) (.leaf [4]))

theorem T2_shaped : Shaped 2 T2 := .node (.node (.leaf _) (.leaf _)) (.node (.leaf _) (.leaf _))

theorem T2_full : Full T2 := ⟨⟨trivial, trivial⟩, trivial, trivial⟩

theorem T2_leaves : T2.leaves 2 = [(0, [1]), (1, [2]), (2, [3]), (3, [4])] := rfl

theorem T2_hash : T2.hash = hashNode (hashNode [1] [2]) (hashNode [3] [4]) := rfl

/-- The merged opening of leaves 1 and 2 (siblings: leaf 0, then leaf 3) is accepted. -/
theorem instance_opening :
    rootFromOpening 2 [(1, [2]), (2, [3])] [[1], [4]] = some (hashNode (hashNode [1] [2]) (hashNode [3] [4])) := by
  simp [rootFromOpening, increasing, climbAll, climb, climbOne]

/-- Canopy depth 1: queries 1, 1 and 3 (a repeat, out of order) are accepted from the canopy and
the honest paths, by `rootFromPaths_complete`. -/
theorem instance_paths :
    rootFromPaths 2 1 [hashNode [1] [2], hashNode [3] [4]] [(1, [2], [[1]]), (1, [2], [[1]]), (3, [4], [[3]])] =
      some (hashNode (hashNode [1] [2]) (hashNode [3] [4])) :=
  (rootFromPaths_complete 2 1 _ _ T2 T2_shaped rfl rfl ⟨trivial, trivial⟩ (by decide) [1, 1, 3]
    (by rw [T2_leaves]; decide)).1

set_option maxRecDepth 100000 in
/-- `hashNode` separates the pairs the teeth change (TurboSHAKE256 evaluated by `decide`). -/
theorem hashNode_12_ne_92 : hashNode [1] [2] ≠ hashNode [9] [2] := by decide

set_option maxRecDepth 100000 in
theorem hashNode_root_ne : hashNode (hashNode [9] [2]) (hashNode [3] [4]) ≠
    hashNode (hashNode [1] [2]) (hashNode [3] [4]) := by decide

/-- The tooth: query 1 with its sibling changed from `[1]` to `[9]` is refused. -/
theorem tooth_paths_sibling :
    rootFromPaths 2 1 [hashNode [1] [2], hashNode [3] [4]] [(1, [2], [[9]])] = none := by
  simp [rootFromPaths, queryOk, climbPath, hashNode_12_ne_92]

/-- The merged opening's tooth: the same change of a sibling gives another root. -/
theorem tooth_opening_sibling :
    rootFromOpening 2 [(1, [2]), (2, [3])] [[9], [4]] ≠
      some (hashNode (hashNode [1] [2]) (hashNode [3] [4])) := by
  have : rootFromOpening 2 [(1, [2]), (2, [3])] [[9], [4]] =
      some (hashNode (hashNode [9] [2]) (hashNode [3] [4])) := by
    simp [rootFromOpening, increasing, climbAll, climb, climbOne]
  rw [this]
  simpa using hashNode_root_ne

#assert_std_axioms rootFromPaths_sound rootFromPaths_complete rootFromOpening_sound
  rootFromOpening_complete opening_iff_paths opening_to_paths paths_to_opening instance_opening
  instance_paths hashNode_12_ne_92 hashNode_root_ne tooth_paths_sibling tooth_opening_sibling

end Dsig.Spine.BinPcsPaths
