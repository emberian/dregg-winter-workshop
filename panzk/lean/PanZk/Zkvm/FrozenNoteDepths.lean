-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.ShieldedFrozenExit
import PanZk.Pool.FrozenEscape

/-!
# A frozen vault takes a note's proof at either depth of the tree

The notes' tree has depth 12 until it is full, and depth 20 from then on. The roots that a settled state keeps can be of both. A frozen vault has the
sealed digests of two circuits, one for each depth, and takes a proof under either: the public words are the same, and the vault does not ask which depth the root
has. This says that it need not.

* `opened_at_any_depth`: a path of any length from a real note to the root of a tree of any depth, over notes, ends at that note's own place; or two of the finitely many blocks that
  were hashed (`calls`: the notes', the path's and the tree's) have one digest, or one of them has the digest of an empty place. Where the two depths differ only
  the second is left (`other_depth_meets`).
* `Grown`: a ledger of notes that keeps roots of trees of different depths. `Grown.widen` is the same ledger with the roots of its prefixes at depth 20 alone, which is one of `NoteLedger`.
* `widened`: an opened input at depth 12 or 20 of a `Grown` ledger is one of depth 20 of the widened, with the same nullifier, asset and value.
* `grown_exits_pay_no_more_than_the_notes`, `grown_notes_stay_covered`: so exits of a frozen vault, each at a depth of its own, pay no more than the notes were worth, and what stays in the port covers the
  notes that are left.
* `real_input_is_a_note`: the same of the circuit of one note, which `FrozenEscape.noteKeyAt_sound` opens at each depth.
-/

namespace PanZk.Zkvm.FrozenNoteDepths

open PanZk.Pool.PoolSpend (hash32Lo nodeTag SpongeQuery QuadStep StepWF pathRoot pathIdx pathIdx_lt pathRoot_length climb climbMsg nodeMsg treeNode treeNode_length
  poolLeaf poolLeaf_length emptyLeaf quadNode TraceCollision pathQueries member_extract)
open PanZk.Pool.Pool5Spend (note5Tag pool5Root QuadMemberAt pool5Depth pool5MaxDepth ValidInput5)
open PanZk.Pool.NoteLedger
open PanZk.Pool.SwapClear (Each)
open PanZk.Zkvm.ShieldedPublicLiquidity
open PanZk.Zkvm.ShieldedFrozenExit

set_option autoImplicit false

/-! ## The blocks that are hashed -/

abbrev digest (q : SpongeQuery) : List Word := hash32Lo q.1 q.2

/-- Two of these blocks have one digest, or one of them has that of an empty place. The list is finite and given: nothing is claimed of blocks that nobody hashed. -/
def Meet (qs : List SpongeQuery) : Prop :=
  (∃ a ∈ qs, ∃ b ∈ qs, a ≠ b ∧ digest a = digest b) ∨ ∃ a ∈ qs, digest a = emptyLeaf

theorem Meet.mono {p q : List SpongeQuery} (h : ∀ x ∈ p, x ∈ q) : Meet p → Meet q
  | .inl ⟨a, ha, b, hb, r⟩ => .inl ⟨a, h a ha, b, h b hb, r⟩
  | .inr ⟨a, ha, r⟩ => .inr ⟨a, h a ha, r⟩

theorem Meet.of_trace {qs : List SpongeQuery} : TraceCollision qs → Meet qs
  | ⟨_, a, b, ha, hb, _, _, ne, e⟩ => .inl ⟨(_, a), ha, (_, b), hb, fun h => ne (Prod.mk.inj h).2, e⟩

/-- The nodes that a path from `x` hashes. -/
def pathCalls : List QuadStep → List Word → List SpongeQuery
  | [], _ => []
  | s :: ps, x => (nodeTag, climbMsg s (pathRoot ps x)) :: pathCalls ps x

/-- The block of node `j` at height `k + 1` of a tree. -/
def nodeCall (lf : Nat → List Word) (k j : Nat) : SpongeQuery :=
  (nodeTag, nodeMsg (treeNode lf k (4 * j)) (treeNode lf k (4 * j + 1)) (treeNode lf k (4 * j + 2)) (treeNode lf k (4 * j + 3)))

/-- The nodes of a tree of depth `d`. -/
def treeCalls (lf : Nat → List Word) (d : Nat) : List SpongeQuery :=
  (List.range d).flatMap fun k => (List.range (4 ^ (d - (k + 1)))).map (nodeCall lf k)

/-- What is hashed where the note `n` is shown by the path `ps` against the tree of depth `d` over the notes `l`: the notes, the path's nodes and the tree's. -/
def calls (d : Nat) (l : List Note) (ps : List QuadStep) (n : Note) : List SpongeQuery :=
  (n :: l).map (fun m => (note5Tag, m.block)) ++ (pathCalls ps n.cm ++ treeCalls (poolLeaf (leavesOf l)) d)

theorem mem_treeCalls {lf : Nat → List Word} {d k j : Nat} (hk : k < d) (hj : j < 4 ^ (d - (k + 1))) : nodeCall lf k j ∈ treeCalls lf d :=
  List.mem_flatMap.2 ⟨k, List.mem_range.2 hk, List.mem_map.2 ⟨j, List.mem_range.2 hj, rfl⟩⟩

theorem climb_digest (s : QuadStep) (x : List Word) : climb s x = digest (nodeTag, climbMsg s x) := by
  unfold climb climbMsg
  split
  · rfl
  · split
    · rfl
    · split <;> rfl

theorem pathRoot_append : ∀ (p q : List QuadStep) (x : List Word), pathRoot (p ++ q) x = pathRoot p (pathRoot q x)
  | [], _, _ => rfl
  | s :: p, q, x => congrArg (climb s) (pathRoot_append p q x)

theorem pathCalls_append : ∀ (p q : List QuadStep) (x : List Word), pathCalls (p ++ q) x = pathCalls p (pathRoot q x) ++ pathCalls q x
  | [], _, _ => rfl
  | s :: p, q, x => by simp only [List.cons_append, pathCalls, pathRoot_append, pathCalls_append p q x]

/-- A tree is one over the nodes at a height of it. -/
theorem treeNode_over (lf : Nat → List Word) (q : Nat) : ∀ d j, treeNode (treeNode lf q) d j = treeNode lf (q + d) j
  | 0, _ => rfl
  | d + 1, j => by
    show quadNode _ _ _ _ = quadNode _ _ _ _
    rw [treeNode_over lf q d, treeNode_over lf q d, treeNode_over lf q d, treeNode_over lf q d]
    rfl

/-- What a path is checked with are its own nodes and nodes of the tree. -/
theorem queries_are_calls (lf : Nat → List Word) (q d : Nat) : ∀ (ps : List QuadStep) (x : List Word) (j : Nat), (∀ s ∈ ps, StepWF s) → ps.length ≤ d →
    j < 4 ^ (d - ps.length) → ∀ c ∈ pathQueries (treeNode lf q) ps x j, c ∈ pathCalls ps x ++ treeCalls lf (q + d)
  | [], _, _, _, _, _, c, h => absurd h List.not_mem_nil
  | s :: ps, x, j, wf, le, lt, c, h => by
    simp only [List.length_cons] at le lt
    simp only [pathQueries, List.cons_append, List.nil_append, List.mem_cons] at h
    rcases h with rfl | rfl | h
    · exact List.mem_append_left _ List.mem_cons_self
    · refine List.mem_append_right _ ?_
      have m := mem_treeCalls (lf := lf) (d := q + d) (k := q + ps.length) (j := j) (by omega) (by rwa [show q + d - (q + ps.length + 1) = d - (ps.length + 1) by omega])
      simpa only [nodeCall, treeNode_over] using m
    · have hs := (wf s List.mem_cons_self).1
      have room : 4 * j + s.1 < 4 ^ (d - ps.length) := by
        rw [show d - ps.length = d - (ps.length + 1) + 1 by omega, Nat.pow_succ]; omega
      rcases List.mem_append.1 (queries_are_calls lf q d ps x _ (fun t ht => wf t (List.mem_cons_of_mem _ ht)) (by omega) room c h) with m | m
      · exact List.mem_append_left _ (List.mem_cons_of_mem _ m)
      · exact List.mem_append_right _ m

/-! ## A path of one length and a tree of another -/

theorem cm_digest (n : Note) : n.cm = digest (note5Tag, n.block) := rfl

/-- The tags of a note and of a node are different ones. -/
theorem tags_differ : note5Tag ≠ nodeTag := by decide

variable {l : List Note} {n : Note} {ps : List QuadStep} {d : Nat}

theorem mem_note {m : Note} (h : m = n ∨ m ∈ l) : (note5Tag, m.block) ∈ calls d l ps n :=
  List.mem_append_left _ (List.mem_map.2 ⟨m, List.mem_cons.2 h, rfl⟩)

/-- A node of the path or of the tree that has the digest of a note, or of no note. -/
theorem node_meets {c : SpongeQuery} (hc : c ∈ calls d l ps n) (tag : c.1 = nodeTag) {i : Nat} (e : digest c = poolLeaf (leavesOf l) i) : Meet (calls d l ps n) := by
  unfold poolLeaf at e
  cases h : leavesOf l i with
  | none => rw [h] at e; exact .inr ⟨c, hc, e⟩
  | some x =>
    rw [h] at e
    simp only [leavesOf, Option.map_eq_some_iff] at h
    obtain ⟨m, hm, rfl⟩ := h
    exact .inl ⟨c, hc, _, mem_note (.inr (List.mem_of_getElem? hm)), fun same => tags_differ ((congrArg Prod.fst same).symm.trans tag), e⟩

/-- **A path that is longer or shorter than the tree is deep shows no note**, or two of the blocks hashed have one digest, or one has that of an empty place. -/
theorem other_depth_meets (wf : ∀ s ∈ ps, StepWF s) (root : pathRoot ps n.cm = pool5Root d (leavesOf l)) (other : ps.length ≠ d) : Meet (calls d l ps n) := by
  let lf := poolLeaf (leavesOf l)
  have hlf : ∀ j, (lf j).length = 4 := poolLeaf_length _ (leaves_length l)
  rcases Nat.lt_or_gt_of_ne other with short | long
  · -- The path ends at a node of the tree, whose digest is then the note's.
    obtain ⟨q, rfl⟩ : ∃ q, d = q + 1 + ps.length := ⟨d - ps.length - 1, by omega⟩
    have root' : pathRoot ps n.cm = treeNode (treeNode lf (q + 1)) ps.length 0 := by rw [treeNode_over]; exact root
    have idx := pathIdx_lt ps 0 wf
    rw [Nat.zero_add, Nat.one_mul] at idx
    rcases member_extract _ (treeNode_length lf hlf (q + 1)) rfl ps rfl wf root' rfl with c | e
    · refine (Meet.of_trace c).mono fun x hx => List.mem_append_right _ ?_
      exact queries_are_calls lf (q + 1) ps.length ps n.cm 0 wf (Nat.le_refl _) (by simp) x hx
    · refine .inl ⟨_, mem_note (.inl rfl), nodeCall lf q (pathIdx ps 0), List.mem_append_right _ (List.mem_append_right _ (mem_treeCalls (by omega) ?_)),
        fun same => tags_differ (congrArg Prod.fst same), e⟩
      rwa [show q + 1 + ps.length - (q + 1) = ps.length by omega]
  · -- The first part of the path ends at a place of the tree, and what is there is a node of the path.
    have len : (ps.take d).length = d := by rw [List.length_take]; omega
    have cut : ps.take d ++ ps.drop d = ps := List.take_append_drop d ps
    have wf₁ : ∀ s ∈ ps.take d, StepWF s := fun s h => wf s (List.mem_of_mem_take h)
    have root' : pathRoot (ps.take d) (pathRoot (ps.drop d) n.cm) = treeNode lf d 0 := by rw [← pathRoot_append, cut]; exact root
    have sub : ∀ c ∈ pathCalls (ps.take d) (pathRoot (ps.drop d) n.cm) ++ pathCalls (ps.drop d) n.cm, c ∈ calls d l ps n := fun c hc => by
      rw [← pathCalls_append, cut] at hc
      exact List.mem_append_right _ (List.mem_append_left _ hc)
    rcases member_extract lf hlf (pathRoot_length _ _ rfl) (ps.take d) len wf₁ root' rfl with c | e
    · refine (Meet.of_trace c).mono fun x hx => ?_
      have m := queries_are_calls lf 0 d (ps.take d) _ 0 wf₁ (by omega) (by rw [len]; simp) x hx
      rw [Nat.zero_add] at m
      rcases List.mem_append.1 m with m | m
      · exact sub x (List.mem_append_left _ m)
      · exact List.mem_append_right _ (List.mem_append_right _ m)
    · cases h : ps.drop d with
      | nil => have := congrArg List.length h; rw [List.length_drop, List.length_nil] at this; omega
      | cons s r =>
        rw [h] at e sub
        exact node_meets (c := (nodeTag, climbMsg s (pathRoot r n.cm))) (sub _ (List.mem_append_right _ List.mem_cons_self)) rfl ((climb_digest _ _).symm.trans e)

/-- **A note is shown at its own place alone**, whatever the length of the path and the depth of the tree. -/
theorem opened_at_any_depth (sn : n.Shaped) (sl : ∀ m ∈ l, m.Shaped) (wf : ∀ s ∈ ps, StepWF s) (root : pathRoot ps n.cm = pool5Root d (leavesOf l)) :
    l[pathIdx ps 0]? = some n ∨ Meet (calls d l ps n) := by
  by_cases len : ps.length = d
  · let lf := poolLeaf (leavesOf l)
    have hlf : ∀ j, (lf j).length = 4 := poolLeaf_length _ (leaves_length l)
    rcases member_extract lf hlf rfl ps len wf root rfl with c | e
    · refine .inr ((Meet.of_trace c).mono fun x hx => List.mem_append_right _ ?_)
      have m := queries_are_calls lf 0 d ps n.cm 0 wf (by omega) (by rw [len]; simp) x hx
      rwa [Nat.zero_add] at m
    · change n.cm = poolLeaf (leavesOf l) (pathIdx ps 0) at e
      unfold poolLeaf at e
      cases h : leavesOf l (pathIdx ps 0) with
      | none => rw [h] at e; exact .inr (.inr ⟨_, mem_note (.inl rfl), e⟩)
      | some x =>
        rw [h] at e
        simp only [leavesOf, Option.map_eq_some_iff] at h
        obtain ⟨m, hm, rfl⟩ := h
        have ml := List.mem_of_getElem? hm
        by_cases b : n.block = m.block
        · exact .inl (Note.block_inj sn (sl m ml) b ▸ hm)
        · exact .inr (.inl ⟨_, mem_note (.inl rfl), _, mem_note (.inr ml), fun same => b (congrArg Prod.snd same), e⟩)
  · exact .inr (other_depth_meets wf root len)

/-! ## The path that a tree has -/

/-- Each place of a tree has a path. -/
theorem tree_path (lf : Nat → List Word) (hlf : ∀ j, (lf j).length = 4) : ∀ (d j i : Nat), j * 4 ^ d ≤ i → i < (j + 1) * 4 ^ d →
    ∃ ps : List QuadStep, ps.length = d ∧ (∀ s ∈ ps, StepWF s) ∧ pathRoot ps (lf i) = treeNode lf d j ∧ pathIdx ps j = i
  | 0, j, i, lo, hi => by
    obtain rfl : i = j := by simp only [Nat.pow_zero, Nat.mul_one] at lo hi; omega
    exact ⟨[], rfl, fun _ h => absurd h List.not_mem_nil, rfl, rfl⟩
  | d + 1, j, i, lo, hi => by
    have T := treeNode_length lf hlf d
    have pos : 0 < 4 ^ d := Nat.pow_pos (by decide)
    rw [Nat.pow_succ] at lo hi
    -- Which of the four.
    have part : ∃ p, p < 4 ∧ (4 * j + p) * 4 ^ d ≤ i ∧ i < (4 * j + p + 1) * 4 ^ d := by
      have e₀ : j * (4 ^ d * 4) = (4 * j) * 4 ^ d := by rw [Nat.mul_comm (4 ^ d) 4, ← Nat.mul_assoc, Nat.mul_comm j 4]
      have e₁ : (j + 1) * (4 ^ d * 4) = (4 * j) * 4 ^ d + 4 * 4 ^ d := by rw [Nat.add_mul, Nat.one_mul, e₀, Nat.mul_comm (4 ^ d) 4]
      rw [e₀] at lo; rw [e₁] at hi
      have f (p : Nat) : (4 * j + p) * 4 ^ d = (4 * j) * 4 ^ d + p * 4 ^ d := Nat.add_mul ..
      by_cases h₁ : i < (4 * j) * 4 ^ d + 4 ^ d
      · exact ⟨0, by decide, by rw [f]; omega, by rw [Nat.add_assoc, f]; omega⟩
      by_cases h₂ : i < (4 * j) * 4 ^ d + 2 * 4 ^ d
      · exact ⟨1, by decide, by rw [f]; omega, by rw [Nat.add_assoc, f]; omega⟩
      by_cases h₃ : i < (4 * j) * 4 ^ d + 3 * 4 ^ d
      · exact ⟨2, by decide, by rw [f]; omega, by rw [Nat.add_assoc, f]; omega⟩
      · exact ⟨3, by decide, by rw [f]; omega, by rw [Nat.add_assoc, f]; omega⟩
    obtain ⟨p, hp, a, b⟩ := part
    obtain ⟨ps, len, wf, root, idx⟩ := tree_path lf hlf d (4 * j + p) i a b
    have step (s : QuadStep) (e : s.1 = p) (ws : StepWF s) (r : climb s (treeNode lf d (4 * j + p)) = treeNode lf (d + 1) j) :
        ∃ ps : List QuadStep, ps.length = d + 1 ∧ (∀ s ∈ ps, StepWF s) ∧ pathRoot ps (lf i) = treeNode lf (d + 1) j ∧ pathIdx ps j = i :=
      ⟨s :: ps, by rw [List.length_cons, len], fun t ht => (List.mem_cons.1 ht).elim (fun h => h ▸ ws) (wf t), by rw [← r, ← root]; rfl, by rw [← idx, ← e]; rfl⟩
    have four : p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3 := by omega
    rcases four with rfl | rfl | rfl | rfl
    · exact step (0, _, _, _) rfl ⟨hp, T (4 * j + 1), T (4 * j + 2), T (4 * j + 3)⟩ rfl
    · exact step (1, _, _, _) rfl ⟨hp, T (4 * j), T (4 * j + 2), T (4 * j + 3)⟩ rfl
    · exact step (2, _, _, _) rfl ⟨hp, T (4 * j), T (4 * j + 1), T (4 * j + 3)⟩ rfl
    · exact step (3, _, _, _) rfl ⟨hp, T (4 * j), T (4 * j + 1), T (4 * j + 2)⟩ rfl

/-- A note is a member of the tree over the notes, at its place. -/
theorem member_at {i : Nat} (h : l[i]? = some n) (lt : i < 4 ^ d) : QuadMemberAt d (pool5Root d (leavesOf l)) n.cm i := by
  obtain ⟨ps, len, wf, root, idx⟩ := tree_path (poolLeaf (leavesOf l)) (poolLeaf_length _ (leaves_length l)) d 0 i (by omega) (by omega)
  have leaf : poolLeaf (leavesOf l) i = n.cm := by simp only [poolLeaf, leavesOf, h, Option.map_some]
  exact ⟨ps, len, wf, by rw [← leaf]; exact root, idx⟩

/-! ## A ledger that keeps roots of both depths -/

/-- As `NoteLedger.Good`, but each root that is kept is of a tree of some depth of its own over the notes made until then. -/
structure Grown (Q : Asked) (scope : List Word) (L : Notes) : Prop where
  shaped : ∀ n ∈ L.made, n.Shaped ∧ Q note5Tag n.block
  roots : ∀ a ∈ L.anchors, ∃ k D, k ≤ L.made.length ∧ a = pool5Root D (leavesOf (L.made.take k))
  used : ∀ i ∈ L.used, ∃ n, L.made[i]? = some n ∧ SpentAt Q scope n L.spent i

/-- The root at depth 20 over the first `k` notes. -/
def wideRoot (L : Notes) (k : Nat) : List Word := pool5Root pool5MaxDepth (leavesOf (L.made.take k))

/-- The same notes with the roots of all their prefixes at depth 20. -/
def widen (L : Notes) : Notes := { L with anchors := (List.range (L.made.length + 1)).map (wideRoot L) }

theorem Grown.widen {Q : Asked} {scope : List Word} {L : Notes} (g : Grown Q scope L) : Good Q pool5MaxDepth scope (widen L) :=
  ⟨g.shaped, fun a ha => by obtain ⟨k, _, rfl⟩ := List.mem_map.1 ha; exact ⟨k, rfl⟩, g.used⟩

/-- A ledger of one depth is one of these. -/
theorem Good.grown {Q : Asked} {scope : List Word} {L : Notes} {d : Nat} (g : Good Q d scope L) : Grown Q scope L := by
  refine ⟨g.shaped, fun a ha => ?_, g.used⟩
  obtain ⟨k, rfl⟩ := g.roots a ha
  exact ⟨min k L.made.length, d, Nat.min_le_right _ _, by rw [← List.take_take, List.take_length]⟩

/-- An account without notes, and one that takes notes and keeps the new root at whatever depth its tree has then, 12 or 20: this is how a settled account comes to keep roots of both. -/
theorem Grown.empty (Q : Asked) (scope : List Word) (D : Nat) : Grown Q scope ⟨[], [], [], [pool5Root D (leavesOf [])]⟩ :=
  ⟨fun _ h => (List.not_mem_nil h).elim, fun a ha => ⟨0, D, Nat.le_refl _, by obtain rfl := List.mem_singleton.1 ha; rfl⟩, fun _ h => (List.not_mem_nil h).elim⟩

theorem Grown.grow {Q : Asked} {scope : List Word} {L : Notes} (g : Grown Q scope L) {l : List Note} (h : ∀ n ∈ l, n.Shaped ∧ Q note5Tag n.block) (D : Nat) :
    Grown Q scope { L with made := L.made ++ l, anchors := pool5Root D (leavesOf (L.made ++ l)) :: L.anchors } := by
  refine ⟨fun n hn => (List.mem_append.1 hn).elim (g.shaped n) (h n), fun a ha => ?_, fun i hi => ?_⟩
  · rcases List.mem_cons.1 ha with rfl | ha
    · exact ⟨(L.made ++ l).length, D, Nat.le_refl _, by rw [List.take_length]⟩
    · obtain ⟨k, E, le, rfl⟩ := g.roots a ha
      exact ⟨k, E, by simp only [List.length_append]; omega, by rw [List.take_append_of_le_length le]⟩
  · obtain ⟨n, hn, s⟩ := g.used i hi
    exact ⟨n, by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 hn).1]; exact hn, s⟩

/-- What would have to be found for a proof to show a note that is not at its place: among the blocks of one path of the input against one root that the ledger keeps. -/
def Broken {d : Nat} {scope : List Word} (L : Notes) (x : Input d scope) : Prop :=
  ∃ k D ps, x.anchor = pool5Root D (leavesOf (L.made.take k)) ∧ ps.length = d ∧ (∀ s ∈ ps, StepWF s) ∧ pathRoot ps x.note.cm = x.anchor ∧
    pathIdx ps 0 = x.opened.leafIdx.toNat ∧ Meet (calls D (L.made.take k) ps x.note)

/-- An input at another depth, with the same words but its root. -/
structure Same {d e : Nat} {scope : List Word} (x : Input d scope) (y : Input e scope) : Prop where
  nf : y.nf = x.nf
  asset : y.asset = x.asset
  value : y.value = x.value
  note : y.note = x.note
  dummy : y.opened.isDummy = x.opened.isDummy

/-- The input `x` under another root and depth, where that has its note. -/
def moved {d e : Nat} {scope : List Word} (x : Input d scope) (a : List Word) (deep : d ≤ e)
    (at_ : x.opened.isDummy = false → QuadMemberAt e a x.note.cm x.opened.leafIdx.toNat) : Input e scope :=
  let o := x.opened
  ⟨a, x.nf, x.asset, x.value, ⟨o.isDummy, o.skSpend, o.guardRoot, o.asset, o.amt, o.appTag, o.salt, o.leafIdx, o.hsk, o.hguard, o.hasset, o.happ, o.hsalt,
    fun h => Nat.lt_of_lt_of_le (o.hleafIdxBound h) (Nat.pow_le_pow_right (by decide) deep), o.hdummyIdx, o.hdummyZero, o.hnf, o.heff, o.hrealAsset, o.hrealStandard, at_⟩⟩

/-- **An input that is opened at a depth up to 20 is one at depth 20**, under the wide root over the same notes: whatever depth the root has that it was shown under. -/
theorem widened {Q : Asked} {scope : List Word} {L : Notes} (g : Grown Q scope L) {d : Nat} (deep : d ≤ pool5MaxDepth) (x : Input d scope) {k D : Nat}
    (known : x.anchor = pool5Root D (leavesOf (L.made.take k))) :
    (∃ y : Input pool5MaxDepth scope, y.anchor = wideRoot L k ∧ Same x y ∧ (x.Hashed Q → y.Hashed Q)) ∨ Broken L x := by
  have put (at_ : x.opened.isDummy = false → QuadMemberAt pool5MaxDepth (wideRoot L k) x.note.cm x.opened.leafIdx.toNat) :
      ∃ y : Input pool5MaxDepth scope, y.anchor = wideRoot L k ∧ Same x y ∧ (x.Hashed Q → y.Hashed Q) :=
    ⟨moved x _ deep at_, rfl, ⟨rfl, rfl, rfl, rfl, rfl⟩, fun h => ⟨h.pk, h.own, h.note⟩⟩
  cases real : x.opened.isDummy with
  | true => exact .inl (put fun h => by rw [real] at h; cases h)
  | false =>
    obtain ⟨ps, len, wf, root, idx⟩ := x.opened.hrealMember real
    have root : pathRoot ps x.note.cm = x.anchor := root
    rcases opened_at_any_depth x.shaped (fun m hm => (g.shaped m (List.mem_of_mem_take hm)).1) wf (root.trans known) with here | meet
    · refine .inl (put fun _ => ?_)
      rw [idx] at here
      exact member_at here (Nat.lt_of_lt_of_le (x.opened.hleafIdxBound real) (Nat.pow_le_pow_right (by decide) deep))
    · exact .inr ⟨k, D, ps, known, len, wf, root, idx, meet⟩

/-! ## Exits from a frozen vault, each at its own depth -/

variable {scope : List Word}

/-- An exit that is opened, and the depth of its circuit. -/
structure DeepExit (scope : List Word) where
  depth : Nat
  deep : depth ≤ pool5MaxDepth
  open_ : ExitOpen depth scope

def DeepExit.Of (e : SpendPub × Word) (o : DeepExit scope) : Prop := ExitOpen.Of e.1 e.2 o.open_
def DeepExit.Hashed (Q : Asked) (o : DeepExit scope) : Prop := o.open_.in₀.Hashed Q ∧ o.open_.in₁.Hashed Q
def DeepExit.Broken (L : Notes) (o : DeepExit scope) : Prop := FrozenNoteDepths.Broken L o.open_.in₀ ∨ FrozenNoteDepths.Broken L o.open_.in₁

/-- **A trace of the spend circuit of depth 12 or of depth 20 that moves lamports out is such an exit.** -/
theorem DeepExit.of_trace {d : Nat} (deep : d ≤ pool5MaxDepth) {binding : List Word} {x : SpendPub} (hx : x.Shaped) (hs : scope.length = 4) (hb : binding.length = 4) {out : Word}
    (pos : out ≠ 0#64) {w : Nat → Word} (sat : (PanZk.Pool.Pool5Spend.pool5SpendCircuit d).Sat (exitWords scope binding x out) w) :
    ∃ o : DeepExit scope, o.depth = d ∧ DeepExit.Of (x, out) o := by
  have small : 2 * d < 64 := by have : pool5MaxDepth = 20 := rfl; omega
  obtain ⟨o, h⟩ := exit_opens small hx hs hb pos sat
  exact ⟨⟨d, deep, o⟩, rfl, h⟩

/-- The blocks of the owner, the key and the note that the inputs of some exits hash. -/
def asked (os : List (DeepExit scope)) : Asked := fun tag b => ∃ o ∈ os,
  (tag, b) ∈ [(PanZk.Pool.Pool5Spend.pk5Tag, o.open_.in₀.opened.skSpend), (PanZk.Pool.Pool5Spend.own5Tag, PanZk.Pool.Pool5Spend.pkPrf5 o.open_.in₀.opened.skSpend ++ o.open_.in₀.opened.guardRoot),
    (note5Tag, o.open_.in₀.note.block), (PanZk.Pool.Pool5Spend.pk5Tag, o.open_.in₁.opened.skSpend),
    (PanZk.Pool.Pool5Spend.own5Tag, PanZk.Pool.Pool5Spend.pkPrf5 o.open_.in₁.opened.skSpend ++ o.open_.in₁.opened.guardRoot), (note5Tag, o.open_.in₁.note.block)]

theorem asked_hashed {os : List (DeepExit scope)} {o : DeepExit scope} (h : o ∈ os) : o.Hashed (asked os) :=
  ⟨⟨⟨o, h, by simp⟩, ⟨o, h, by simp⟩, ⟨o, h, by simp⟩⟩, ⟨⟨o, h, by simp⟩, ⟨o, h, by simp⟩, ⟨o, h, by simp⟩⟩⟩

/-- An exit at depth 20 with the inputs of `o` under another root. -/
def DeepExit.Moved (Q : Asked) (o : DeepExit scope) (p : ExitOpen pool5MaxDepth scope) : Prop :=
  (Same o.open_.in₀ p.in₀ ∧ p.in₀.Hashed Q) ∧ Same o.open_.in₁ p.in₁ ∧ p.in₁.Hashed Q

/-- One exit that the vault takes is one that it takes of the widened ledger, by a spend at depth 20 that pays the same and has the same nullifiers. -/
theorem takes_widened {Q : Asked} {L : Notes} (g : Grown Q scope L) {port : Nat} {F G : Left} {x : SpendPub} {out : Word} {o : DeepExit scope} (of : o.Of (x, out))
    (hq : o.Hashed Q) (t : takes L port F x out = some G) :
    (∃ (y : SpendPub) (p : ExitOpen pool5MaxDepth scope), ExitOpen.Of y out p ∧ o.Moved Q p ∧ takes (widen L) port F y out = some G) ∨ o.Broken L := by
  simp only [takes] at t
  split at t
  rotate_left
  · cases t
  rename_i c
  obtain ⟨known, s, m, room⟩ := c
  obtain ⟨k, D, le, root⟩ := g.roots _ known
  obtain ⟨a₀, a₁⟩ := of.anchors
  rcases widened g o.deep o.open_.in₀ (a₀.trans root) with ⟨y₀, w₀, s₀, q₀⟩ | b
  rotate_left
  · exact .inr (.inl b)
  rcases widened g o.deep o.open_.in₁ (a₁.trans root) with ⟨y₁, w₁, s₁, q₁⟩ | b
  rotate_left
  · exact .inr (.inr b)
  refine .inl ⟨{ x with anchor := wideRoot L k }, ⟨y₀, y₁, o.open_.dropped⟩, ⟨⟨w₀, w₁⟩, ⟨s₀.nf.trans of.nfs.1, s₁.nf.trans of.nfs.2⟩, of.two,
    ⟨s₀.asset.trans of.assets.1, s₁.asset.trans of.assets.2⟩, ?_⟩, ⟨⟨s₀, q₀ hq.1⟩, s₁, q₁ hq.2⟩, ?_⟩
  · show y₀.value.toNat + y₁.value.toNat = _
    rw [s₀.value, s₁.value]; exact of.value
  · have there : wideRoot L k ∈ (widen L).anchors := List.mem_map.2 ⟨k, List.mem_range.2 (by omega), rfl⟩
    simp only [takes]
    rw [ite_eq_left ⟨there, s, m, room⟩]
    exact t

/-- Any exits that the vault takes, each at a depth of its own, are exits at depth 20 from the widened ledger that leave the vault as it is. -/
theorem run_widened {Q : Asked} {L : Notes} (g : Grown Q scope L) {port : Nat} {es : List (SpendPub × Word)} {os : List (DeepExit scope)}
    (each : Each (fun e o => DeepExit.Of e o) es os) (hq : ∀ o ∈ os, o.Hashed Q) {F G : Left} (h : run L port F es = some G) :
    (∃ (fs : List (SpendPub × Word)) (ps : List (ExitOpen pool5MaxDepth scope)), Each (fun e p => ExitOpen.Of e.1 e.2 p) fs ps ∧
      (∀ p ∈ ps, ∃ o ∈ os, o.Moved Q p) ∧ run (widen L) port F fs = some G) ∨ ∃ o ∈ os, o.Broken L := by
  induction each generalizing F with
  | nil => exact .inl ⟨[], [], .nil, fun _ h => absurd h List.not_mem_nil, h⟩
  | @cons e o es os of _ ih =>
    simp only [run, Option.bind_eq_some_iff] at h
    obtain ⟨F₁, t, h⟩ := h
    rcases takes_widened g of (hq o List.mem_cons_self) t with ⟨y, p, op, qp, tp⟩ | b
    · rcases ih (fun o' m => hq o' (List.mem_cons_of_mem _ m)) h with ⟨fs, ps, ea, q, r⟩ | ⟨o', m, b⟩
      · refine .inl ⟨(y, e.2) :: fs, p :: ps, .cons op ea, fun z hz => ?_, ?_⟩
        · rcases List.mem_cons.1 hz with rfl | hz
          · exact ⟨o, List.mem_cons_self, qp⟩
          · obtain ⟨o', m, r⟩ := q z hz; exact ⟨o', List.mem_cons_of_mem _ m, r⟩
        · simp only [run, tp, Option.bind_some, r]
      · exact .inr ⟨o', List.mem_cons_of_mem _ m, b⟩
    · exact .inr ⟨o, List.mem_cons_self, b⟩

/-- What breaks where exits are not of the ledger's notes: a block of an exit's own path, or what `NoteLedger.Break` says of an exit's input at depth 20 of the widened ledger. -/
def ExitsBroken (Q : Asked) (L : Notes) (os : List (DeepExit scope)) : Prop :=
  (∃ o ∈ os, o.Broken L) ∨ ∃ o ∈ os, ∃ p, o.Moved Q p ∧ ∃ y ∈ [p.in₀, p.in₁], Break Q pool5MaxDepth L.made y

/-- **All exits together pay no more than the notes were worth at the freeze**, where each has a proof of a depth of its own and the state keeps roots of both. -/
theorem grown_exits_pay_no_more_than_the_notes {Q : Asked} {L : Notes} (g : Grown Q scope L) {port : Nat} {es : List (SpendPub × Word)} {os : List (DeepExit scope)}
    (each : Each (fun e o => DeepExit.Of e o) es os) (hq : ∀ o ∈ os, o.Hashed Q) {F : Left} (h : run L port ⟨[], 0⟩ es = some F) :
    F.paid ≤ L.live lamports ∨ ExitsBroken Q L os := by
  rcases run_widened g each hq h with ⟨fs, ps, ea, q, r⟩ | b
  · have hashed : ∀ p ∈ ps, p.in₀.Hashed Q ∧ p.in₁.Hashed Q := fun p m => by obtain ⟨_, _, a, _, b⟩ := q p m; exact ⟨a.2, b⟩
    rcases exits_pay_no_more_than_the_notes g.widen ea hashed r with p | ⟨p, m, y, my, b⟩
    · exact .inl p
    · obtain ⟨o, mo, mv⟩ := q p m
      exact .inr (.inr ⟨o, mo, p, mv, y, my, b⟩)
  · exact .inr (.inl b)

/-- **The notes stay covered by what is left of the port**, after exits at either depth. -/
theorem grown_notes_stay_covered {Q : Asked} {L : Notes} (g : Grown Q scope L) {port : Nat} (covered : L.live lamports ≤ port) {es : List (SpendPub × Word)} {os : List (DeepExit scope)}
    (each : Each (fun e o => DeepExit.Of e o) es os) (hq : ∀ o ∈ os, o.Hashed Q) {F : Left} (h : run L port ⟨[], 0⟩ es = some F) :
    (∃ M, Behind Q pool5MaxDepth scope (widen L) F M ∧ M.live lamports + F.paid ≤ port) ∨ ExitsBroken Q L os := by
  rcases run_widened g each hq h with ⟨fs, ps, ea, q, r⟩ | b
  · have hashed : ∀ p ∈ ps, p.in₀.Hashed Q ∧ p.in₁.Hashed Q := fun p m => by obtain ⟨_, _, a, _, b⟩ := q p m; exact ⟨a.2, b⟩
    rcases frozen_notes_stay_covered g.widen covered ea hashed r with p | ⟨p, m, y, my, b⟩
    · exact .inl p
    · obtain ⟨o, mo, mv⟩ := q p m
      exact .inr (.inr ⟨o, mo, p, mv, y, my, b⟩)
  · exact .inr (.inl b)

/-! ## The circuit of one note -/

/-- **What the program of a clean vault takes**: `FrozenEscape.noteKeyAt_sound` makes of a trace of the circuit for depth 12 or for depth 20 a real input under the root that was shown. Where the settled
state keeps that root, the input is of the note that the ledger made at its place, whatever depth either has. -/
theorem real_input_is_a_note {Q : Asked} {L : Notes} (g : Grown Q scope L) {d : Nat} (x : Input d scope) (known : x.anchor ∈ L.anchors) (real : x.opened.isDummy = false) :
    L.made[x.opened.leafIdx.toNat]? = some x.note ∨ Broken L x := by
  obtain ⟨k, D, _, r⟩ := g.roots _ known
  obtain ⟨ps, len, wf, path, idx⟩ := x.opened.hrealMember real
  have path : pathRoot ps x.note.cm = x.anchor := path
  rcases opened_at_any_depth x.shaped (fun m hm => (g.shaped m (List.mem_of_mem_take hm)).1) wf (path.trans r) with here | meet
  · rw [idx, List.getElem?_take] at here
    split at here
    · exact .inl here
    · cases here
  · exact .inr ⟨k, D, ps, r, len, wf, path, idx, meet⟩

#assert_std_axioms other_depth_meets opened_at_any_depth tree_path member_at Grown.widen Good.grown Grown.empty Grown.grow DeepExit.of_trace asked_hashed widened takes_widened run_widened grown_exits_pay_no_more_than_the_notes
  grown_notes_stay_covered real_input_is_a_note

end PanZk.Zkvm.FrozenNoteDepths
