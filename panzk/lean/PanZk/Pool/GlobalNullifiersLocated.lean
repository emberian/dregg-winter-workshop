-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Pool.GlobalNullifiers

/-!
# The global nullifier tree, with the collision among the inputs that were hashed

`GlobalNullifiers.stepBatch_sound_or_collision` is a program: from an accepted batch it computes the honest tree after it, or a
collision. A theorem that forgets the program and says `... ∨ Nonempty (MerkleCollision leaf node)` says nothing of a hash that
compresses: two inputs with one output exist (`collision_exists`). A proof about a book of the VM is a proposition and cannot return
the collision, so it has to say where the collision is.

Here it is in two lists that are computed from the honest tree before, and from the paths that were shown: the gaps
(`gapsOf`) and the pairs of digests (`pairsOf`) that hashing those trees and those paths takes.

* `path_located`: a path that opens the root of a tree opens that tree's own leaf and rewrites that leaf, or two of the inputs hashed collide.
* `insert_located`: an accepted insertion leaves the honest tree of one nullifier more.
* `edits_located`: so does any sequence of them, over the doublings of the tree. The tree after is `after G es`, a function.
* `spent_twice_located`: a sequence that spends a nullifier for the second time collides within the lists.
-/

namespace PanZk.Pool.GlobalNullifiers.Located

open PanZk.Zkvm.SortedGapNft
open PanZk.Pool.GlobalNullifiers
open PanZk.Pool.RoutedNullifiers (treeSiblings treeSiblings_length eval_treeSiblings)

set_option autoImplicit false

variable {D : Type} (leaf : GapLeaf → D) (node : D → D → D)

/-! ## What is hashed -/

/-- The gaps in the leaves of a tree. -/
def treeGaps : {d : Nat} → MTree d → List GapLeaf
  | 0, .leaf g => [g]
  | _ + 1, .node l r => treeGaps l ++ treeGaps r

/-- The pairs hashed for the root of a tree. -/
def treePairs : {d : Nat} → MTree d → List (D × D)
  | 0, .leaf _ => []
  | _ + 1, .node l r => (l.root leaf node, r.root leaf node) :: (treePairs l ++ treePairs r)

/-- The pairs hashed by `merkleEvalPath`. -/
def pathPairs : (d : Nat) → Nat → D → List D → List (D × D)
  | 0, _, _, _ => []
  | _ + 1, _, _, [] => []
  | d + 1, idx, x, sib :: rest =>
    let child := merkleEvalPath node d (idx % 2 ^ d) x rest
    (if idx / 2 ^ d % 2 = 1 then (sib, child) else (child, sib)) :: pathPairs d (idx % 2 ^ d) x rest

/-- Two of these gaps have one digest, or two of these pairs have. -/
def CollisionAmong (gs : List GapLeaf) (ps : List (D × D)) : Prop :=
  (∃ a ∈ gs, ∃ b ∈ gs, a ≠ b ∧ leaf a = leaf b) ∨
    ∃ p ∈ ps, ∃ q ∈ ps, p ≠ q ∧ node p.1 p.2 = node q.1 q.2

variable {leaf node}

theorem CollisionAmong.mono {gs gs' : List GapLeaf} {ps ps' : List (D × D)} (h : CollisionAmong leaf node gs ps)
    (hg : ∀ g ∈ gs, g ∈ gs') (hp : ∀ p ∈ ps, p ∈ ps') : CollisionAmong leaf node gs' ps' := by
  rcases h with ⟨a, ha, b, hb, h⟩ | ⟨p, hp', q, hq, h⟩
  · exact .inl ⟨a, hg a ha, b, hg b hb, h⟩
  · exact .inr ⟨p, hp p hp', q, hp q hq, h⟩

/-- A hash without two equal digests among the inputs of a list has no collision there. -/
theorem no_collision {gs : List GapLeaf} {ps : List (D × D)}
    (hl : ∀ a ∈ gs, ∀ b ∈ gs, leaf a = leaf b → a = b)
    (hn : ∀ p ∈ ps, ∀ q ∈ ps, node p.1 p.2 = node q.1 q.2 → p = q) : ¬ CollisionAmong leaf node gs ps := by
  rintro (⟨a, ha, b, hb, ne, e⟩ | ⟨p, hp, q, hq, ne, e⟩)
  · exact ne (hl a ha b hb e)
  · exact ne (hn p hp q hq e)

private theorem no_injection : ∀ (n : Nat) (f : Nat → Nat), (∀ i j, f i = f j → i = j) → (∀ i, f i < n) → False
  | 0, _, _, lt => Nat.not_lt_zero _ (lt 0)
  | n + 1, f, inj, lt => by
    by_cases h : ∃ k, f k = n
    · obtain ⟨k, hk⟩ := h
      refine no_injection n (fun i => if i < k then f i else f (i + 1)) ?_ ?_
      · intro i j e
        split at e <;> split at e <;> have := inj _ _ e <;> omega
      · intro i
        split
        · have := lt i
          have : f i ≠ n := fun e => by have := inj i k (e.trans hk.symm); omega
          omega
        · have := lt (i + 1)
          have : f (i + 1) ≠ n := fun e => by have := inj (i + 1) k (e.trans hk.symm); omega
          omega
    · refine no_injection n f inj fun i => ?_
      have := lt i
      have : f i ≠ n := fun e => h ⟨i, e⟩
      omega

/-- Why the lists are needed: when the digests can be numbered below some `n`, a collision exists, whatever the hashes are. -/
theorem collision_exists (n : Nat) (code : D → Nat) (inj : ∀ x y, code x = code y → x = y) (lt : ∀ x, code x < n) :
    Nonempty (MerkleCollision leaf node) := by
  classical
  by_cases h : ∃ a b : GapLeaf, a ≠ b ∧ leaf a = leaf b
  · obtain ⟨a, b, ne, e⟩ := h
    exact ⟨.leafCollision a b ne e⟩
  · refine (no_injection n (fun i => code (leaf ⟨i, 0⟩)) (fun i j e => ?_) fun i => lt _).elim
    by_cases hij : i = j
    · exact hij
    · exact absurd ⟨⟨i, 0⟩, ⟨j, 0⟩, by simpa using hij, inj _ _ e⟩ h

/-! ## One path -/

theorem path_located : ∀ {d : Nat} (t : MTree d) (idx : Nat) (g : GapLeaf) (sibs : List D), sibs.length = d →
    merkleEvalPath node d idx (leaf g) sibs = t.root leaf node →
    (t.get idx = g ∧ ∀ g', merkleEvalPath node d idx (leaf g') sibs = (t.set idx g').root leaf node) ∨
      CollisionAmong leaf node (g :: treeGaps t) (pathPairs node d idx (leaf g) sibs ++ treePairs leaf node t)
  | 0, .leaf t0, _, g, _, _, e => by
    by_cases h : t0 = g
    · exact .inl ⟨h, fun _ => rfl⟩
    · exact .inr (.inl ⟨g, List.mem_cons_self, t0, by simp [treeGaps], fun x => h x.symm, e⟩)
  | d + 1, .node l r, idx, g, [], len, _ => by simp at len
  | d + 1, .node l r, idx, g, sib :: rest, len, e => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at len
    by_cases hb : idx / 2 ^ d % 2 = 1
    · by_cases hp : (sib, merkleEvalPath node d (idx % 2 ^ d) (leaf g) rest) = (l.root leaf node, r.root leaf node)
      · obtain ⟨hs, hc⟩ := Prod.mk.inj hp
        rcases path_located r (idx % 2 ^ d) g rest len hc with ⟨hg, hu⟩ | c
        · refine .inl ⟨by simp [MTree.get, hb, hg], fun g' => ?_⟩
          simp [merkleEvalPath, MTree.set, MTree.root, hb, hs, hu g']
        · refine .inr (c.mono ?_ ?_)
          · intro x hx
            simp only [treeGaps, List.mem_cons, List.mem_append] at hx ⊢
            rcases hx with h | h
            · exact .inl h
            · exact .inr (.inr h)
          · intro x hx
            simp only [pathPairs, treePairs, List.mem_cons, List.mem_append] at hx ⊢
            rcases hx with h | h
            · exact .inl (.inr h)
            · exact .inr (.inr (.inr h))
      · refine .inr (.inr ⟨_, ?_, _, ?_, hp, ?_⟩)
        · simp [pathPairs, hb]
        · simp [treePairs]
        · simpa [merkleEvalPath, MTree.root, hb] using e
    · by_cases hp : (merkleEvalPath node d (idx % 2 ^ d) (leaf g) rest, sib) = (l.root leaf node, r.root leaf node)
      · obtain ⟨hc, hs⟩ := Prod.mk.inj hp
        rcases path_located l (idx % 2 ^ d) g rest len hc with ⟨hg, hu⟩ | c
        · refine .inl ⟨by simp [MTree.get, hb, hg], fun g' => ?_⟩
          simp [merkleEvalPath, MTree.set, MTree.root, hb, hs, hu g']
        · refine .inr (c.mono ?_ ?_)
          · intro x hx
            simp only [treeGaps, List.mem_cons, List.mem_append] at hx ⊢
            rcases hx with h | h
            · exact .inl h
            · exact .inr (.inl h)
          · intro x hx
            simp only [pathPairs, treePairs, List.mem_cons, List.mem_append] at hx ⊢
            rcases hx with h | h
            · exact .inl (.inr h)
            · exact .inr (.inr (.inl h))
      · refine .inr (.inr ⟨_, ?_, _, ?_, hp, ?_⟩)
        · simp [pathPairs, hb]
        · simp [treePairs]
        · simpa [merkleEvalPath, MTree.root, hb] using e

/-! ## One insertion -/

/-- An insertion as it is shown: the nullifier, the slot of the gap around it, the gap, and the siblings of the two paths,
from the root down. -/
structure Edit (D : Type) where
  nf : Nat
  slot : Nat
  gap : GapLeaf
  cut : List D
  app : List D

def Edit.low (e : Edit D) : GapLeaf := ⟨e.gap.lo, e.nf⟩
def Edit.high (e : Edit D) : GapLeaf := ⟨e.nf, e.gap.hi⟩

/-- The guards and the two comparisons of roots, in a tree that has room. The second path opens against the root that the
first one made. -/
structure Edit.Fits (leaf : GapLeaf → D) (node : D → D → D) (MAX : Nat) (s : VState D) (e : Edit D) (post : D) : Prop where
  live : e.slot < s.next
  room : s.next < 2 ^ s.depth
  upper : e.gap.hi ≤ MAX
  strict : e.gap.lo < e.nf ∧ e.nf < e.gap.hi
  cutLen : e.cut.length = s.depth
  appLen : e.app.length = s.depth
  head : merkleEvalPath node s.depth e.slot (leaf e.gap) e.cut = s.root
  middle : merkleEvalPath node s.depth s.next (leaf GapLeaf.empty) e.app = merkleEvalPath node s.depth e.slot (leaf e.low) e.cut
  result : merkleEvalPath node s.depth s.next (leaf e.high) e.app = post

/-- The tree with the gap cut in two. -/
def cutTree (G : GState) (e : Edit D) : MTree G.depth := G.tree.set e.slot e.low

/-- The tree after an insertion. -/
def insertG (G : GState) (e : Edit D) : GState :=
  ⟨G.depth, (cutTree G e).set G.next e.high, G.next + 1⟩

def insertGaps (G : GState) (e : Edit D) : List GapLeaf :=
  e.gap :: GapLeaf.empty :: (treeGaps G.tree ++ treeGaps (cutTree G e))

def insertPairs (leaf : GapLeaf → D) (node : D → D → D) (G : GState) (e : Edit D) : List (D × D) :=
  pathPairs node G.depth e.slot (leaf e.gap) e.cut ++ treePairs leaf node G.tree ++
    (pathPairs node G.depth G.next (leaf GapLeaf.empty) e.app ++ treePairs leaf node (cutTree G e))

private theorem free_root_inj : ∀ {d : Nat} {t₁ t₂ : MTree d},
    t₁.root FreeHash.leaf FreeHash.node = t₂.root FreeHash.leaf FreeHash.node → t₁ = t₂
  | 0, .leaf _, .leaf _, h => by cases h; rfl
  | _ + 1, .node _ _, .node _ _, h => by
    simp only [MTree.root] at h
    have ⟨hl, hr⟩ := FreeHash.node.inj h
    rw [free_root_inj hl, free_root_inj hr]

private theorem free_path {d : Nat} (t : MTree d) (idx : Nat) (g' : GapLeaf) :
    merkleEvalPath FreeHash.node d idx (FreeHash.leaf g') (treeSiblings FreeHash.leaf FreeHash.node t idx) =
      (t.set idx g').root FreeHash.leaf FreeHash.node := by
  rcases merkle_path_update_sound_or_collision FreeHash.leaf FreeHash.node t idx (t.get idx) _
    (treeSiblings_length _ _ t idx) (eval_treeSiblings _ _ t idx) with ok | c
  · exact ok.updRoot g'
  · exact (freeHash_no_collision c).elim

/-- About trees alone: to cut a live gap in two and append the upper half keeps the invariant. -/
theorem inv_insert {MAX startDepth maxDepth : Nat} {hist : List Nat} {G : GState} (inv : Inv MAX startDepth maxDepth hist G)
    {e : Edit D} (live : e.slot < G.next) (room : G.next < 2 ^ G.depth) (upper : e.gap.hi ≤ MAX)
    (strict : e.gap.lo < e.nf ∧ e.nf < e.gap.hi) (hcut : G.tree.get e.slot = e.gap)
    (happ : (cutTree G e).get G.next = GapLeaf.empty) :
    Inv MAX startDepth maxDepth (hist ++ [e.nf]) (insertG G e) := by
  let s1 := treeSiblings FreeHash.leaf FreeHash.node G.tree e.slot
  let s2 := treeSiblings FreeHash.leaf FreeHash.node (cutTree G e) G.next
  have e1 : merkleEvalPath FreeHash.node G.depth e.slot (FreeHash.leaf e.gap) s1 = G.tree.root FreeHash.leaf FreeHash.node := by
    rw [← hcut]; exact eval_treeSiblings _ _ G.tree e.slot
  have e2 : merkleEvalPath FreeHash.node G.depth e.slot (FreeHash.leaf ⟨e.gap.lo, e.nf⟩) s1 =
      (cutTree G e).root FreeHash.leaf FreeHash.node := free_path G.tree e.slot e.low
  have e3 : merkleEvalPath FreeHash.node G.depth G.next (FreeHash.leaf GapLeaf.empty) s2 =
      (cutTree G e).root FreeHash.leaf FreeHash.node := by
    rw [← happ]; exact eval_treeSiblings _ _ (cutTree G e) G.next
  have e4 : merkleEvalPath FreeHash.node G.depth G.next (FreeHash.leaf ⟨e.nf, e.gap.hi⟩) s2 =
      (insertG G e).tree.root FreeHash.leaf FreeHash.node := free_path (cutTree G e) G.next e.high
  have l1 : s1.length = G.depth := treeSiblings_length _ _ _ _
  have l2 : s2.length = G.depth := treeSiblings_length _ _ _ _
  have bd : G.next + 1 ≤ 2 ^ G.depth := room
  have ver : verifyBatchInsert FreeHash.leaf FreeHash.node MAX G.depth (G.tree.root FreeHash.leaf FreeHash.node)
      ((insertG G e).tree.root FreeHash.leaf FreeHash.node) G.next (G.next + 1) [e.nf]
      [⟨e.slot, e.gap, [e.nf], s1, [s2]⟩] = true := by
    simp [verifyBatchInsert, verifyRunsAux, verifyTailAppends, splitGapTail, checkChainStrict, strict, live, room, upper, bd,
      l1, l2, e1, e2, e3, e4]
  rcases batch_insert_sound_or_collision FreeHash.leaf FreeHash.node MAX G.depth G.tree hist G.next (G.next + 1) _ [e.nf] _
    inv.nextBound inv.part inv.tail ver with v | c
  · have ht : v.postTree = (insertG G e).tree := free_root_inj v.postRootEq
    have hp := v.postPartition
    have htl := v.postTailEmpty
    rw [ht] at hp htl
    have fresh := (v.freshAndBounded e.nf List.mem_cons_self).2.2
    refine ⟨inv.startLe, inv.depthLe, Nat.succ_le_succ (Nat.zero_le _), bd, ?_, ?_, hp, htl⟩
    · have := inv.nextCount
      simp only [insertG, List.length_append, List.length_singleton]
      omega
    · rw [List.nodup_append]
      refine ⟨inv.fresh, by simp, fun a ha b hb eq => ?_⟩
      rw [List.mem_singleton] at hb
      exact fresh (hb ▸ eq ▸ ha)
  · exact (freeHash_no_collision c).elim

/-- An insertion that the two comparisons of roots let through leaves `insertG G e`, an honest tree of one nullifier more, or
two of the inputs hashed for it collide. -/
theorem insert_located {MAX startDepth maxDepth : Nat} {hist : List Nat} {G : GState}
    (inv : Inv MAX startDepth maxDepth hist G) {e : Edit D} {post : D} (h : e.Fits leaf node MAX (G.toV leaf node) post) :
    (Inv MAX startDepth maxDepth (hist ++ [e.nf]) (insertG G e) ∧ (insertG G e).toV leaf node = ⟨G.depth, post, G.next + 1⟩) ∨
      CollisionAmong leaf node (insertGaps G e) (insertPairs leaf node G e) := by
  rcases path_located G.tree e.slot e.gap e.cut h.cutLen h.head with ⟨hg, hu⟩ | c
  · have mid : merkleEvalPath node G.depth G.next (leaf GapLeaf.empty) e.app = (cutTree G e).root leaf node :=
      h.middle.trans (hu e.low)
    rcases path_located (cutTree G e) G.next GapLeaf.empty e.app h.appLen mid with ⟨hg', hu'⟩ | c
    · refine .inl ⟨inv_insert inv h.live h.room h.upper h.strict hg hg', ?_⟩
      have := (hu' e.high).symm.trans h.result
      simp only [GState.toV, insertG, this]
    · refine .inr (c.mono ?_ ?_)
      · intro x hx
        simp only [insertGaps, List.mem_cons, List.mem_append] at hx ⊢
        rcases hx with h | h
        · exact .inr (.inl h)
        · exact .inr (.inr (.inr h))
      · intro x hx
        exact List.mem_append_right _ hx
  · refine .inr (c.mono ?_ ?_)
    · intro x hx
      simp only [insertGaps, List.mem_cons, List.mem_append] at hx ⊢
      rcases hx with h | h
      · exact .inl h
      · exact .inr (.inr (.inl h))
    · intro x hx
      exact List.mem_append_left _ hx

/-! ## A sequence of insertions, over the doublings of the tree -/

/-- The honest tree with room: a full one is doubled. -/
def ready (G : GState) : GState := if G.next = 2 ^ G.depth then growG G else G

/-- The same of what a validator holds. -/
def readyV (leaf : GapLeaf → D) (node : D → D → D) (s : VState D) : VState D :=
  if s.next = 2 ^ s.depth then ⟨s.depth + 1, node s.root (emptyRoot leaf node s.depth), s.next⟩ else s

/-- The insertions are let through one after the other from `s` to `u`. A full tree is doubled first, if it may still grow. -/
def Accepted (leaf : GapLeaf → D) (node : D → D → D) (MAX maxDepth : Nat) : VState D → List (Edit D) → VState D → Prop
  | s, [], u => u = s
  | s, e :: es, u => (s.next = 2 ^ s.depth → s.depth < maxDepth) ∧
      ∃ post, e.Fits leaf node MAX (readyV leaf node s) post ∧
        Accepted leaf node MAX maxDepth ⟨(readyV leaf node s).depth, post, s.next + 1⟩ es u

theorem Accepted.append {MAX maxDepth : Nat} : ∀ {es : List (Edit D)} {es' : List (Edit D)} {s u v : VState D},
    Accepted leaf node MAX maxDepth s es u → Accepted leaf node MAX maxDepth u es' v →
      Accepted leaf node MAX maxDepth s (es ++ es') v
  | [], _, _, _, _, h, h' => by cases h; exact h'
  | _ :: _, _, _, _, _, ⟨grow, post, fits, rest⟩, h' => ⟨grow, post, fits, rest.append h'⟩

/-- The honest tree after. -/
def after : GState → List (Edit D) → GState
  | G, [] => G
  | G, e :: es => after (insertG (ready G) e) es

/-- Every gap hashed on the way. -/
def gapsOf : GState → List (Edit D) → List GapLeaf
  | _, [] => []
  | G, e :: es => insertGaps (ready G) e ++ gapsOf (insertG (ready G) e) es

/-- Every pair of digests hashed on the way. -/
def pairsOf (leaf : GapLeaf → D) (node : D → D → D) : GState → List (Edit D) → List (D × D)
  | _, [] => []
  | G, e :: es => insertPairs leaf node (ready G) e ++ pairsOf leaf node (insertG (ready G) e) es

theorem ready_toV (G : GState) : (ready G).toV leaf node = readyV leaf node (G.toV leaf node) := by
  by_cases h : G.next = 2 ^ G.depth
  · rw [ready, ite_eq_left h, readyV, ite_eq_left (show (G.toV leaf node).next = 2 ^ (G.toV leaf node).depth from h)]
    simp only [growG, GState.toV, growTree_root]
  · rw [ready, ite_eq_right h, readyV, ite_eq_right (show ¬ (G.toV leaf node).next = 2 ^ (G.toV leaf node).depth from h)]

theorem ready_next (G : GState) : (ready G).next = G.next := by
  unfold ready; split <;> rfl

theorem inv_ready {MAX startDepth maxDepth : Nat} {hist : List Nat} {G : GState} (inv : Inv MAX startDepth maxDepth hist G)
    (h : G.next = 2 ^ G.depth → G.depth < maxDepth) : Inv MAX startDepth maxDepth hist (ready G) := by
  unfold ready
  split
  · next full => exact inv_grow MAX inv (h full)
  · exact inv

/-- **The nullifiers of an accepted sequence are new, each of them, and the state after is that of the honest tree which has
them; or two of the inputs in `gapsOf` or `pairsOf` collide.** -/
theorem edits_located {MAX startDepth maxDepth : Nat} : ∀ (es : List (Edit D)) {hist : List Nat} {G : GState} {u : VState D},
    Inv MAX startDepth maxDepth hist G → Accepted leaf node MAX maxDepth (G.toV leaf node) es u →
    (Inv MAX startDepth maxDepth (hist ++ es.map Edit.nf) (after G es) ∧ (after G es).toV leaf node = u) ∨
      CollisionAmong leaf node (gapsOf G es) (pairsOf leaf node G es)
  | [], hist, G, u, inv, h => .inl ⟨by simpa [after] using inv, h.symm⟩
  | e :: es, hist, G, u, inv, ⟨grow, post, fits, rest⟩ => by
    have inv' := inv_ready inv grow
    rw [← ready_toV] at fits rest
    rcases insert_located inv' fits with ⟨i, ev⟩ | c
    · have hs : (⟨((ready G).toV leaf node).depth, post, (G.toV leaf node).next + 1⟩ : VState D) =
          (insertG (ready G) e).toV leaf node := by
        rw [ev, ready_next]; rfl
      rw [hs] at rest
      rcases edits_located es i rest with ⟨j, ej⟩ | c
      · exact .inl ⟨by simpa [after, List.append_assoc] using j, ej⟩
      · exact .inr (c.mono (fun _ h => List.mem_append_right _ h) (fun _ h => List.mem_append_right _ h))
    · exact .inr (c.mono (fun _ h => List.mem_append_left _ h) (fun _ h => List.mem_append_left _ h))

/-- A nullifier that was spent before, or comes twice in the sequence, is let through only with a collision in the lists. -/
theorem spent_twice_located {MAX startDepth maxDepth : Nat} {es : List (Edit D)} {hist : List Nat} {G : GState} {u : VState D}
    (inv : Inv MAX startDepth maxDepth hist G) (h : Accepted leaf node MAX maxDepth (G.toV leaf node) es u)
    (twice : ¬ (hist ++ es.map Edit.nf).Nodup) : CollisionAmong leaf node (gapsOf G es) (pairsOf leaf node G es) :=
  (edits_located es inv h).resolve_left fun ⟨i, _⟩ => twice i.fresh

/-! ## The premises have an instance -/

/-- The first nullifier of an account, 5, in a tree of depth 1 under the free hash, where nothing collides. -/
def firstEdit : Edit FreeHash :=
  ⟨5, 0, ⟨0, 100⟩, [.leaf GapLeaf.empty], [.leaf ⟨0, 5⟩]⟩

theorem first_accepted : Accepted FreeHash.leaf FreeHash.node 100 4 ((genesisG 100 1).toV FreeHash.leaf FreeHash.node) [firstEdit]
    ⟨1, .node (.leaf ⟨0, 5⟩) (.leaf ⟨5, 100⟩), 2⟩ := by
  refine ⟨by decide, _, ⟨by decide, by decide, by decide, by decide, rfl, rfl, by decide, by decide, rfl⟩, rfl⟩

/-- A second insertion of the same nullifier is not let through, whatever is shown for it. -/
#tooth tooth_second_spend_refused : ∀ (e : Edit FreeHash) (u : VState FreeHash), e.nf = 5 →
    ¬ Accepted FreeHash.leaf FreeHash.node 100 4 ((genesisG 100 1).toV FreeHash.leaf FreeHash.node) [firstEdit, e] u := by
  intro e u h acc
  have inv := inv_genesis (MAX := 100) (startDepth := 1) (maxDepth := 4) (by decide) (by decide)
  refine no_collision ?_ ?_ (spent_twice_located inv acc (by simp [firstEdit, h]))
  · intro a _ b _ e; exact FreeHash.leaf.inj e
  · intro p _ q _ e; exact Prod.ext (FreeHash.node.inj e).1 (FreeHash.node.inj e).2

#assert_std_axioms collision_exists Accepted.append path_located inv_insert insert_located edits_located spent_twice_located first_accepted
  tooth_second_spend_refused

end PanZk.Pool.GlobalNullifiers.Located
