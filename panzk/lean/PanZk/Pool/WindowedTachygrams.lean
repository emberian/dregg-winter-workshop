-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Pool.GlobalNullifiers
import Dsig.Emit.TurboShake
import Dsig.Tactics.StdAxioms
import Dsig.Tooth

/-!
# Windowed nullifiers and a fixed-width tachystamp

A window has W spends. Its first W-1 splits fill all W slots, including the
genesis gap. The final split is represented by the old tree and a split key
in its commitment. The previous window needs one inequality against that key.
Only these two trees need to be hot. An untrusted archive retains public slabs.

We use a materialized union for succinctness. Each spend checks a second
sorted-gap insertion into a working union. At a carry this root becomes the
sealed union, authenticated alongside the MMR peaks and previous window.
Opening that union discharges all of the ordered block claims in one path.
Unlike replaying a tree of receipts, the verifier never reads the tree.
The compact check covers even the prefix before birth. The archive can lie
about birth or omit a slab without making an old spend fresh.

Depth k of the auxiliary index is a protocol parameter (64 on wire).
As with any fixed address width, live completeness requires a vacant slot.
The space and exclusion bounds have no age or trace-length restriction.
-/

namespace PanZk.Pool.WindowedTachygrams

open PanZk.Zkvm.SortedGapNft
open PanZk.Pool.GlobalNullifiers
open PanZk.Pool.RoutedNullifiers (Block Chain cover cover_chain Opening)

set_option autoImplicit false
set_option linter.unusedSectionVars false

structure WindowedVState (Digest : Type) where
  windowIdx : Nat
  activeDepth : Nat
  activeRoot : Digest
  sealedMmrRoot : Digest
  deriving DecidableEq

structure ActiveWindowGState where
  current : GState
  previous : GState
  lastSplit : Nat

def ActiveWindowGState.leaves (g : ActiveWindowGState) : Nat :=
  2 ^ g.current.depth + 2 ^ g.previous.depth

structure Slab where
  gaps : GState
  body : List Nat
  lastSplit : Nat

def Slab.spends (s : Slab) := s.body ++ [s.lastSplit]

/-- Mathematical history and archive indexes. None of these lists or the
two index trees is a field of the validator. -/
structure Archive where
  closed : List Slab
  pending : List Nat
  live : GState
  checkpoint : GState
  working : GState

def Archive.past (a : Archive) := a.closed.flatMap Slab.spends
def Archive.trace (a : Archive) := a.past ++ a.pending

def Archive.prev (a : Archive) (M w : Nat) : Slab :=
  match a.closed.reverse with
  | [] => ⟨genesisG M w, [], 0⟩
  | s :: _ => s

def Archive.hot (a : Archive) (M w : Nat) : ActiveWindowGState :=
  ⟨a.live, (a.prev M w).gaps, (a.prev M w).lastSplit⟩

def initial (M w k : Nat) : Archive :=
  ⟨[], [], genesisG M w, genesisG M k, genesisG M k⟩

/-- Promotion happens on exactly the Wth spend. No old tree is copied
into the next hot pair except the just-sealed current one. -/
def record (M w : Nat) (a : Archive) (x : Nat) (u c : GState) : Archive :=
  if a.live.next = 2 ^ w then
    ⟨a.closed ++ [⟨a.live, a.pending, x⟩], [], genesisG M w, u, u⟩
  else
    {a with live := c, pending := a.pending ++ [x], working := u}

theorem record_trace (M w : Nat) (a : Archive) (x : Nat) (u c : GState) :
    (record M w a x u c).trace = a.trace ++ [x] := by
  unfold record
  split <;> simp [Archive.trace, Archive.past, Slab.spends, List.flatMap_append, List.append_assoc]

theorem rollover_prunes (M w : Nat) (a : Archive) (x : Nat) (u c : GState)
    (full : a.live.next = 2 ^ w) :
    (record M w a x u c).hot M w = ⟨genesisG M w, a.live, x⟩ := by
  simp [record, full, Archive.hot, Archive.prev]

structure Honest (M w k : Nat) (a : Archive) : Prop where
  positive : 0 < M
  live : Inv M w w a.pending a.live
  slabs : ∀ s ∈ a.closed, Inv M w w s.body s.gaps ∧ s.gaps.next = 2 ^ w
  sealedInv : Inv M k k a.past a.checkpoint
  working : Inv M k k a.trace a.working
  count : a.past.length = a.closed.length * 2 ^ w

variable {M w k x : Nat} {a : Archive}

theorem honest_initial (h : 0 < M) (w k : Nat) : Honest M w k (initial M w k) :=
  ⟨h, inv_genesis M h (Nat.le_refl w), (fun _ hs => by cases hs),
    inv_genesis M h (Nat.le_refl k), inv_genesis M h (Nat.le_refl k), by simp [initial, Archive.past]⟩

theorem Honest.previous (ha : Honest M w k a) :
    Inv M w w (a.prev M w).body (a.prev M w).gaps ∧
    (∀ y ∈ (a.prev M w).body, y ∈ a.past) ∧
    ((a.prev M w).lastSplit = 0 ∨ (a.prev M w).lastSplit ∈ a.past) := by
  unfold Archive.prev
  cases hr : a.closed.reverse with
  | nil => exact ⟨inv_genesis M ha.positive (Nat.le_refl w), (fun _ h => by cases h), .inl rfl⟩
  | cons s ss =>
    have hs : s ∈ a.closed := List.mem_reverse.mp (by rw [hr]; exact List.mem_cons_self)
    refine ⟨(ha.slabs s hs).1, fun y hy => ?_, Or.inr ?_⟩
    · exact List.mem_flatMap.mpr ⟨s, hs, List.mem_append_left _ hy⟩
    · exact List.mem_flatMap.mpr ⟨s, hs, List.mem_append_right _ List.mem_cons_self⟩

/-- Ghost outputs of checked single insertions. At capacity the current tree
is closed with the last split instead of making a W+1st gap slot. -/
structure Writes (M w k : Nat) (a : Archive) (x : Nat) (u c : GState) : Prop where
  work : Inv M k k (a.trace ++ [x]) u
  current : a.live.next ≠ 2 ^ w → Inv M w w (a.pending ++ [x]) c

theorem Honest.record_ok (ha : Honest M w k a) {u c : GState} (hw : Writes M w k a x u c) :
    Honest M w k (record M w a x u c) := by
  have hu : Inv M k k (record M w a x u c).trace u := by
    rw [record_trace]
    exact hw.work
  unfold record at hu ⊢
  by_cases full : a.live.next = 2 ^ w
  · simp only [full, ↓reduceIte] at hu ⊢
    refine ⟨ha.positive, inv_genesis M ha.positive (Nat.le_refl w), ?_, ?_, hu, ?_⟩
    · intro s hs
      rcases List.mem_append.mp hs with old | added
      · exact ha.slabs s old
      · have he := List.mem_singleton.mp added
        subst s
        exact ⟨ha.live, full⟩
    · simpa only [Archive.trace, List.append_nil] using hu
    · have hc := ha.live.nextCount
      have hp := ha.count
      unfold Archive.past at hp
      simp only [Archive.past, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, Slab.spends, List.length_append, List.length_singleton, Nat.succ_mul]
      omega
  · simp only [full, ↓reduceIte] at hu ⊢
    exact ⟨ha.positive, hw.current full, ha.slabs, ha.sealedInv, hu, ha.count⟩

inductive Trace (M w k : Nat) : List Nat → Archive → Prop
  | start : 0 < M → Trace M w k [] (initial M w k)
  | push {xs : List Nat} {a : Archive} {x : Nat} {u c : GState} :
      Trace M w k xs a → Writes M w k a x u c →
      Trace M w k (xs ++ [x]) (record M w a x u c)

theorem Trace.invariant {xs : List Nat} (ht : Trace M w k xs a) :
    Honest M w k a ∧ a.trace = xs := by
  induction ht with
  | start h => exact ⟨honest_initial h _ _, rfl⟩
  | push _ hw ih => exact ⟨ih.1.record_ok hw, by rw [record_trace, ih.2]⟩

theorem windowed_validator_space_bounded {maxWindowDepth : Nat} {xs : List Nat}
    (ht : Trace M maxWindowDepth k xs a) :
    (a.hot M maxWindowDepth).leaves ≤ 2 * 2 ^ maxWindowDepth := by
  have ha := ht.invariant.1
  have hc := Nat.pow_le_pow_right (by decide : 0 < 2) ha.live.depthLe
  have hp := Nat.pow_le_pow_right (by decide : 0 < 2) ha.previous.1.depthLe
  simp only [ActiveWindowGState.leaves, Archive.hot]
  omega

/-! The MMR has the newest (lowest) peak first. Each odd run consumes
the adjacent equal-height left peak. Epoch numbers enter the leaf hash. -/

structure Hashes (D : Type) where
  leaf : GapLeaf → D
  node : D → D → D
  emptyBag : D
  sealLeaf : Nat → D → D
  merge : D → D → D
  bag : D → D → D

variable {D : Type} (H : Hashes D)

def carry : Nat → D → List D → List D
  | _, r, [] => [r]
  | n, r, p :: ps =>
    if n % 2 = 1 then carry (n / 2) (H.merge p r) ps else r :: p :: ps

def gapRoot (g : GState) := g.tree.root H.leaf H.node

def slabRoot (s : Slab) :=
  H.node (gapRoot H s.gaps) (H.leaf ⟨s.lastSplit, s.lastSplit⟩)

def peaks (ss : List Slab) : Nat × List D :=
  ss.foldl (fun z s => (z.1 + 1, carry H z.1 (H.sealLeaf z.1 (slabRoot H s)) z.2)) (0, [])

theorem peaks_append (ss : List Slab) (s : Slab) :
    peaks H (ss ++ [s]) =
      ((peaks H ss).1 + 1, carry H (peaks H ss).1
        (H.sealLeaf (peaks H ss).1 (slabRoot H s)) (peaks H ss).2) := by
  simp [peaks, List.foldl_append]

theorem peaks_count (ss : List Slab) : (peaks H ss).1 = ss.length := by
  have aux : ∀ (ys : List Slab) (z : Nat × List D),
      (ys.foldl (fun p s => (p.1 + 1, carry H p.1 (H.sealLeaf p.1 (slabRoot H s)) p.2)) z).1 =
        z.1 + ys.length := by
    intro ys
    induction ys with
    | nil => intro z; rfl
    | cons s ys ih =>
      intro z
      rw [List.foldl_cons, ih, List.length_cons]
      simp only
      omega
  simpa [peaks] using aux ss (0, [])

structure Roots (D : Type) where
  next : Nat
  current : D
  working : D
  previous : D
  lastSplit : Nat
  sealedIndex : D
  bagged : D

def roots (M w : Nat) (a : Archive) : Roots D :=
  ⟨a.live.next, gapRoot H a.live, gapRoot H a.working, gapRoot H (a.prev M w).gaps,
    (a.prev M w).lastSplit, gapRoot H a.checkpoint, (peaks H a.closed).2.foldr H.bag H.emptyBag⟩

def view (e w : Nat) (r : Roots D) : WindowedVState D :=
  ⟨e, w, H.node r.current (H.node (H.leaf ⟨r.next, 0⟩) r.working),
    H.node r.bagged (H.node (H.node r.previous (H.leaf ⟨r.lastSplit, r.lastSplit⟩)) r.sealedIndex)⟩

def head (M w : Nat) (a : Archive) := view H a.closed.length w (roots H M w a)

/-- The server can checkpoint the public peak forest and continue with a
suffix. Neither the note nor even its birth is an input to this operation. -/
def advanceTachystamp (start : Nat × List D) (publicSlabs : List Slab) : Nat × List D :=
  publicSlabs.foldl (fun z s =>
    (z.1 + 1, carry H z.1 (H.sealLeaf z.1 (slabRoot H s)) z.2)) start

theorem untrusted_server_zero_vk_input (before after : List Slab) :
    advanceTachystamp H (peaks H before) after = peaks H (before ++ after) ∧
    (advanceTachystamp H (peaks H before) after).1 = before.length + after.length := by
  have hp : advanceTachystamp H (peaks H before) after = peaks H (before ++ after) := by
    simp only [advanceTachystamp, peaks, List.foldl_append]
  exact ⟨hp, by rw [hp, peaks_count, List.length_append]⟩

/-- An explicit inclusion derivation. The leaf is addressed by its epoch,
and an arbitrary sequence of left/right joins leads to one of the peaks. -/
inductive Below (d : D) : D → Prop
  | here : Below d d
  | left {p : D} (q : D) : Below d p → Below d (H.merge p q)
  | right {p : D} (q : D) : Below d p → Below d (H.merge q p)

def InForest (d : D) (ps : List D) : Prop := ∃ p ∈ ps, Below H d p

theorem carry_preserves (d : D) (ps : List D) (n : Nat) (r : D)
    (h : Below H d r ∨ InForest H d ps) : InForest H d (carry H n r ps) := by
  induction ps generalizing n r with
  | nil =>
    rcases h with hr | ⟨_, hmem, _⟩
    · exact ⟨r, List.mem_cons_self, hr⟩
    · cases hmem
  | cons p ps ih =>
    rw [carry]
    split
    · apply ih
      rcases h with hr | ⟨q, hq, proof⟩
      · exact .inl (.right p hr)
      · rcases List.mem_cons.mp hq with rfl | tail
        · exact .inl (.left r proof)
        · exact .inr ⟨q, tail, proof⟩
    · rcases h with hr | ⟨q, hq, proof⟩
      · exact ⟨r, List.mem_cons_self, hr⟩
      · exact ⟨q, List.mem_cons_of_mem _ hq, proof⟩

theorem window_authenticated (ss : List Slab) (i : Nat) (hi : i < ss.length) :
    InForest H (H.sealLeaf i (slabRoot H ss[i])) (peaks H ss).2 := by
  suffices aux : ∀ ys : List Slab, ∀ j, ∀ hj : j < ys.reverse.length,
      InForest H (H.sealLeaf j (slabRoot H ys.reverse[j])) (peaks H ys.reverse).2 by
    simpa using aux ss.reverse i (by simpa using hi)
  intro ys
  induction ys with
  | nil => intro j hj; simp at hj
  | cons s ys ih =>
    rw [List.reverse_cons]
    intro j hj
    rw [peaks_append, peaks_count]
    apply carry_preserves
    by_cases lt : j < ys.reverse.length
    · rw [List.getElem_append_left lt]
      exact Or.inr (ih j lt)
    · have he : j = ys.reverse.length := by
        simp only [List.length_append, List.length_singleton] at hj
        omega
      subst j
      rw [List.getElem_append_right (Nat.le_refl _)]
      simp only [Nat.sub_self, List.getElem_cons_zero]
      exact Or.inl .here

/-- At rollover the new authenticated head includes the final split, the
promoted union and exactly the binary carries of this epoch. -/
theorem head_rollover (M w : Nat) (a : Archive) (x : Nat) (u c : GState)
    (full : a.live.next = 2 ^ w) :
    head H M w (record M w a x u c) =
    let e := a.closed.length
    let r := slabRoot H ⟨a.live, a.pending, x⟩
    let ps := carry H e (H.sealLeaf e r) (peaks H a.closed).2
    view H (e+1) w ⟨1, gapRoot H (genesisG M w), gapRoot H u, gapRoot H a.live, x,
      gapRoot H u, ps.foldr H.bag H.emptyBag⟩ := by
  simp [head, roots, record, full, Archive.prev, peaks_append, peaks_count, genesisG]

variable [DecidableEq D]

/-- The expanded receipt opens each constituent window in a dyadic block.
The archive is replayed under one authenticated bag. Joins retain both
children. No new sorted tree for a merge is trusted. -/
def BlockChecks (a : Archive) (x : Nat) (b : Block) : Prop :=
  ∀ e, b.Contains e → ∀ he : e < a.closed.length,
    InForest H (H.sealLeaf e (slabRoot H a.closed[e])) (peaks H a.closed).2 ∧
    x ≠ a.closed[e].lastSplit ∧ ∃ o : Opening D,
      frozenAccepts H.leaf H.node (a.closed[e].gaps.toV H.leaf H.node) x o = true

inductive TachystampAcc (a : Archive) (x : Nat) : Nat → Nat → List Block → Prop
  | nil (i : Nat) : TachystampAcc a x i i []
  | cons {i h : Nat} {b : Block} {bs : List Block} :
      b.start = i → BlockChecks H a x b → TachystampAcc a x b.stop h bs →
      TachystampAcc a x i h (b :: bs)

theorem fold_chain {i h : Nat} {bs : List Block} (f : TachystampAcc H a x i h bs) :
    Chain i h bs ∧ ∀ b ∈ bs, BlockChecks H a x b := by
  induction f with
  | nil i => exact ⟨.nil i, fun _ hb => by cases hb⟩
  | cons hs check _ ih =>
    refine ⟨.cons _ _ hs ih.1, ?_⟩
    intro b hb
    rcases List.mem_cons.mp hb with rfl | hm
    · exact check
    · exact ih.2 b hm

theorem fold_block_sound {i h e : Nat} {bs : List Block} (ha : Honest M w k a)
    (f : TachystampAcc H a x i h bs) (hi : i ≤ e) (hh : e < h) (he : e < a.closed.length)
    (spent : x ∈ a.closed[e].spends) : Nonempty (MerkleCollision H.leaf H.node) := by
  have ⟨chain, checks⟩ := fold_chain H f
  obtain ⟨b, hb, contains⟩ := (chain.mem_iff e).mpr ⟨hi, hh⟩
  obtain ⟨_, ne, o, ok⟩ := checks b hb e contains he
  rcases List.mem_append.mp spent with old | tip
  · exact ⟨frozen_accepts_fresh_or_collision H.leaf H.node M
      (ha.slabs _ (List.getElem_mem he)).1 ok old⟩
  · exact absurd (List.mem_singleton.mp tip) ne

private theorem expanded_complete (ha : Honest M w k a) (hx : 0 < x) (hm : x < M)
    (fresh : x ∉ a.past) {i h : Nat} {bs : List Block} (chain : Chain i h bs) :
    TachystampAcc H a x i h bs := by
  induction chain with
  | nil i => exact .nil i
  | cons b bs hs _ ih =>
    refine .cons hs ?_ ih
    intro e _ he
    have hs' := List.getElem_mem he
    have notIn : x ∉ a.closed[e].spends :=
      fun hmem => fresh (List.mem_flatMap.mpr ⟨_, hs', hmem⟩)
    have body : x ∉ a.closed[e].body := fun hmem => notIn (List.mem_append_left _ hmem)
    obtain ⟨o, _, ok⟩ := frozen_complete H.leaf H.node M (ha.slabs _ hs').1 hx hm body
    exact ⟨window_authenticated H _ _ he, fun eq => notIn (List.mem_append_right _ (List.mem_singleton.mpr eq)), o, ok⟩

structure Stamp (D : Type) where
  r : Roots D
  sealedGap : Opening D
  prevGap : Opening D
  currentGap : Opening D

/-- Constant work in note age. The two equalities to the public roots
authenticate the hidden preimages, including the cursor and promoted index. -/
structure Frozen (k : Nat) (v : WindowedVState D) (x : Nat) (s : Stamp D) : Prop where
  bind : view H v.windowIdx v.activeDepth s.r = v
  pos : 1 ≤ s.r.next
  bound : s.r.next ≤ 2 ^ v.activeDepth
  tip : x ≠ s.r.lastSplit
  past : s.sealedGap.check H.leaf H.node k s.r.sealedIndex x = true
  prev : s.prevGap.check H.leaf H.node v.activeDepth s.r.previous x = true
  now : s.currentGap.check H.leaf H.node v.activeDepth s.r.current x = true

def Insert (M d : Nat) (r : D) (next x : Nat) : Prop :=
  ∃ (p : InsertWitness D) (post : VState D), p.nf = x ∧
    stepInsertOne H.leaf H.node M d ⟨d, r, next⟩ p = some post

structure Live (M k : Nat) (v : WindowedVState D) (x : Nat) (s : Stamp D) : Prop where
  frozen : Frozen H k v x s
  work : Insert H M k s.r.working (v.windowIdx * 2 ^ v.activeDepth + s.r.next) x
  current : s.r.next ≠ 2 ^ v.activeDepth → Insert H M v.activeDepth s.r.current s.r.next x

theorem frozen_size {v : WindowedVState D} {s : Stamp D} (ok : Frozen H k v x s) :
    s.sealedGap.sibs.length + s.prevGap.sibs.length + s.currentGap.sibs.length =
    k + 2 * v.activeDepth := by
  have len : ∀ (o : Opening D) d r, o.check H.leaf H.node d r x = true →
      o.sibs.length = d := by
    intro o d r h
    simp only [Opening.check, Bool.and_eq_true, beq_iff_eq] at h
    exact h.1.1.1.2
  rw [len _ _ _ ok.past, len _ _ _ ok.prev, len _ _ _ ok.now]
  omega

private def unpair {l r l' r' : D} (eq : H.node l r = H.node l' r') :
    PSum (l = l' ∧ r = r') (MerkleCollision H.leaf H.node) :=
  if he : (l, r) = (l', r') then .inl (Prod.mk.inj he)
  else .inr (.nodeCollision l r l' r' he eq)

private def unleaf {g g' : GapLeaf} (eq : H.leaf g = H.leaf g') :
    PSum (g = g') (MerkleCollision H.leaf H.node) :=
  if he : g = g' then .inl he else .inr (.leafCollision g g' he eq)

/-- Bind *all* stamp preimages, including the count, final key and working
root. The functions for MMR merges need no injectivity assumption here. -/
def bind_roots {e w : Nat} {r t : Roots D} (eq : view H e w r = view H e w t) :
    PSum (r = t) (MerkleCollision H.leaf H.node) := by
  have h1 := congrArg WindowedVState.activeRoot eq
  have h2 := congrArg WindowedVState.sealedMmrRoot eq
  simp only [view] at h1 h2
  match unpair H h1 with
  | .inr col => exact .inr col
  | .inl ac =>
    match unpair H ac.2 with
    | .inr col => exact .inr col
    | .inl wk =>
      match unleaf H wk.1 with
      | .inr col => exact .inr col
      | .inl ne =>
        match unpair H h2 with
        | .inr col => exact .inr col
        | .inl bg =>
          match unpair H bg.2 with
          | .inr col => exact .inr col
          | .inl ix =>
            match unpair H ix.1 with
            | .inr col => exact .inr col
            | .inl pr =>
              match unleaf H pr.2 with
              | .inr col => exact .inr col
              | .inl tip =>
                apply PSum.inl
                have hn := congrArg GapLeaf.lo ne
                have hl := congrArg GapLeaf.lo tip
                cases r
                cases t
                exact Roots.mk.injEq .. |>.mpr
                  ⟨hn, ac.1, wk.2, pr.1, hl, ix.2, bg.1⟩

private theorem exact_depth {d : Nat} {ys : List Nat} {g : GState} (hg : Inv M d d ys g) :
    g.depth = d := Nat.le_antisymm hg.depthLe hg.startLe

private def gap_excludes {d : Nat} {ys : List Nat} {g : GState} {o : Opening D}
    (hg : Inv M d d ys g) (ok : o.check H.leaf H.node d (gapRoot H g) x = true)
    (old : x ∈ ys) : MerkleCollision H.leaf H.node :=
  frozen_accepts_fresh_or_collision H.leaf H.node M hg (o := o)
    (by simp only [frozenAccepts, GState.toV, exact_depth hg]; exact ok) old

/-- The compact proof alone suffices for exclusion. Even a fabricated
birth or a missing expanded receipt cannot skip an old occurrence. -/
def frozen_sound_or_collision (ha : Honest M w k a) {s : Stamp D}
    (ok : Frozen H k (head H M w a) x s) :
    PSum (x ∉ a.trace) (MerkleCollision H.leaf H.node) := by
  match bind_roots H (e := a.closed.length) (w := w) (r := s.r) (t := roots H M w a) ok.bind with
  | .inr col => exact .inr col
  | .inl eq =>
    have past := ok.past
    have now := ok.now
    rw [eq] at past now
    by_cases hp : x ∈ a.past
    · exact .inr (gap_excludes H ha.sealedInv past hp)
    by_cases hn : x ∈ a.pending
    · exact .inr (gap_excludes H ha.live now hn)
    exact .inl fun h => (List.mem_append.mp h).elim hp hn

/-- Constructive soundness for a live spend. This also works when the
user supplies no expansion. The proof checks an even stronger prefix. -/
def tachystamp_fold_sound_or_collision (ha : Honest M w k a) {s : Stamp D}
    (ok : Live H M k (head H M w a) x s) :
    PSum (x ∉ a.trace) (MerkleCollision H.leaf H.node) :=
  frozen_sound_or_collision H ha ok.frozen

private theorem make_gap {d : Nat} {ys : List Nat} {g : GState} (hg : Inv M d d ys g)
    (hx : 0 < x) (hm : x < M) (hf : x ∉ ys) :
    ∃ o : Opening D, o.check H.leaf H.node d (gapRoot H g) x = true := by
  obtain ⟨o, _, ok⟩ := frozen_complete H.leaf H.node M hg hx hm hf
  exact ⟨o, by simpa only [frozenAccepts, GState.toV, exact_depth hg, gapRoot] using ok⟩

theorem frozen_complete_stamp (ha : Honest M w k a) (hx : 0 < x) (hm : x < M)
    (hf : x ∉ a.trace) :
    ∃ s : Stamp D, s.r = roots H M w a ∧ Frozen H k (head H M w a) x s := by
  have hp : x ∉ a.past := fun h => hf (List.mem_append_left _ h)
  have hn : x ∉ a.pending := fun h => hf (List.mem_append_right _ h)
  have ⟨prev, part, tip⟩ := ha.previous
  have ne : x ≠ (a.prev M w).lastSplit := by
    intro eq
    rcases tip with zero | old
    · omega
    · exact hp (eq.symm ▸ old)
  obtain ⟨p, h₁⟩ := make_gap H ha.sealedInv hx hm hp
  obtain ⟨q, h₂⟩ := make_gap H prev hx hm (fun h => hp (part x h))
  obtain ⟨r, h₃⟩ := make_gap H ha.live hx hm hn
  have bound := ha.live.nextBound
  rw [exact_depth ha.live] at bound
  exact ⟨⟨roots H M w a, p, q, r⟩, rfl, rfl, ha.live.nextPos, bound, ne, h₁, h₂, h₃⟩

theorem frozen_windowed_exit_iff (ha : Honest M w k a) (hx : 0 < x) (hm : x < M)
    (free : MerkleCollision H.leaf H.node → False) :
    (∃ s : Stamp D, Frozen H k (head H M w a) x s) ↔ x ∉ a.trace := by
  constructor
  · rintro ⟨s, ok⟩
    match frozen_sound_or_collision H ha ok with
    | .inl hf => exact hf
    | .inr col => exact False.elim (free col)
  · intro hf
    obtain ⟨s, _, ok⟩ := frozen_complete_stamp H ha hx hm hf
    exact ⟨s, ok⟩

private theorem make_insert {d : Nat} {ys : List Nat} {g : GState}
    (hg : Inv M d d ys g) (hx : 0 < x) (hm : x < M)
    (hf : x ∉ ys) (room : g.next < 2 ^ d) :
    Insert H M d (gapRoot H g) g.next x := by
  obtain ⟨p, post, he, _, _, ok⟩ := stepInsertOne_complete H.leaf H.node M hg hx hm hf room
  refine ⟨p, post.toV H.leaf H.node, he, ?_⟩
  simpa only [GState.toV, exact_depth hg, gapRoot] using ok

theorem working_cursor (ha : Honest M w k a) :
    a.working.next = a.closed.length * 2 ^ w + a.live.next := by
  rw [ha.working.nextCount, ha.live.nextCount, Archive.trace, List.length_append, ha.count]
  omega

/-- For arbitrary birth and ladder height, derive both the fully expanded
dyadic fold and its fixed-width discharge, with live update witnesses.
There is no hypothesis about a supplied list of historical openings. -/
theorem tachystamp_fold_complete (ha : Honest M w k a) (hx : 0 < x) (hm : x < M)
    (hf : x ∉ a.trace) (room : a.working.next < 2 ^ k)
    (L born : Nat) (hb : born ≤ a.closed.length) :
    TachystampAcc H a x born a.closed.length (cover L born a.closed.length) ∧
    ∃ s : Stamp D, Live H M k (head H M w a) x s := by
  have hp : x ∉ a.past := fun h => hf (List.mem_append_left _ h)
  have hn : x ∉ a.pending := fun h => hf (List.mem_append_right _ h)
  obtain ⟨s, eq, ok⟩ := frozen_complete_stamp H ha hx hm hf
  refine ⟨expanded_complete H ha hx hm hp (cover_chain L born _ hb), s, ok, ?_, ?_⟩
  · have hw := make_insert H ha.working hx hm hf room
    rw [working_cursor ha] at hw
    rw [eq]
    exact hw
  · rw [eq]
    intro ne
    change a.live.next ≠ 2 ^ w at ne
    have bound := ha.live.nextBound
    rw [exact_depth ha.live] at bound
    have space : a.live.next < 2 ^ w := by omega
    exact make_insert H ha.live hx hm hn space

/-- Recover the tree of the checked split, including the root the
validator actually received. -/
theorem insert_checked {d : Nat} {ys : List Nat} {g : GState}
    (hg : Inv M d d ys g) {p : InsertWitness D} {post : VState D}
    (ok : stepInsertOne H.leaf H.node M d ⟨d, gapRoot H g, g.next⟩ p = some post) :
    (∃ g' : GState, Inv M d d (ys ++ [p.nf]) g' ∧ g'.toV H.leaf H.node = post) ∨
      Nonempty (MerkleCollision H.leaf H.node) := by
  have pre : g.toV H.leaf H.node = ⟨d, gapRoot H g, g.next⟩ := by
    simp only [GState.toV, gapRoot, exact_depth hg]
  rw [← pre] at ok
  match stepInsertOne_sound_or_collision H.leaf H.node M hg p ok with
  | .inr col => exact Or.inr ⟨col⟩
  | .inl v => exact Or.inl ⟨v.val, v.property⟩

/-- The union cannot be supplied as a trusted summary. Every live step
has checked insertions realizing the next archive, including promotion. -/
theorem live_extends_trace {xs : List Nat} (ht : Trace M w k xs a) {s : Stamp D}
    (ok : Live H M k (head H M w a) x s) :
    (∃ u c : GState, Trace M w k (xs ++ [x]) (record M w a x u c)) ∨
    Nonempty (MerkleCollision H.leaf H.node) := by
  have ha := ht.invariant.1
  match bind_roots H (e := a.closed.length) (w := w) (r := s.r)
      (t := roots H M w a) ok.frozen.bind with
  | .inr col => exact .inr ⟨col⟩
  | .inl eq =>
    have hw := ok.work
    have hc := ok.current
    rw [eq] at hw hc
    change Insert H M k (gapRoot H a.working) (a.closed.length * 2 ^ w + a.live.next) x at hw
    rw [← working_cursor ha] at hw
    obtain ⟨p, post, he, checked⟩ := hw
    rcases insert_checked H ha.working checked with ⟨u, hu, _⟩ | col
    · rw [he] at hu
      by_cases full : a.live.next = 2 ^ w
      · exact .inl ⟨u, a.live, .push ht ⟨hu, fun ne => absurd full ne⟩⟩
      · obtain ⟨q, out, heq, checked'⟩ := hc full
        rcases insert_checked H ha.live checked' with ⟨c, hcur, _⟩ | col
        · rw [heq] at hcur
          exact .inl ⟨u, c, .push ht ⟨hu, fun _ => hcur⟩⟩
        · exact .inr col
    · exact .inr col

/-- A compact frozen receipt can be expanded against the authenticated
public archive at *any* birth, even one chosen after verification. -/
theorem compact_to_fold (ha : Honest M w k a) {s : Stamp D}
    (ok : Frozen H k (head H M w a) x s) (hx : 0 < x) (hm : x < M)
    (L born : Nat) (hb : born ≤ a.closed.length) :
    TachystampAcc H a x born a.closed.length (cover L born a.closed.length) ∨
    Nonempty (MerkleCollision H.leaf H.node) := by
  match frozen_sound_or_collision H ha ok with
  | .inr col => exact .inr ⟨col⟩
  | .inl fresh =>
    exact .inl (expanded_complete H ha hx hm (fun old => fresh (List.mem_append_left _ old))
      (cover_chain L born _ hb))

/-- With no occurrence before birth, expanded checks plus the current
opening imply a compact stamp. The fold-to-stamp direction needs no
assumption about an auxiliary proving system. -/
theorem fold_to_compact (ha : Honest M w k a) (hx : 0 < x) (hm : x < M)
    {born : Nat} {bs : List Block} (f : TachystampAcc H a x born a.closed.length bs)
    (early : ∀ e, e < born → ∀ he : e < a.closed.length, x ∉ a.closed[e].spends)
    {o : Opening D} (curr : frozenAccepts H.leaf H.node (a.live.toV H.leaf H.node) x o = true) :
    (∃ s : Stamp D, Frozen H k (head H M w a) x s) ∨
    Nonempty (MerkleCollision H.leaf H.node) := by
  by_cases old : x ∈ a.trace
  · right
    rcases List.mem_append.mp old with past | now
    · obtain ⟨sl, hsl, mem⟩ := List.mem_flatMap.mp past
      obtain ⟨e, he, rfl⟩ := List.mem_iff_getElem.mp hsl
      by_cases lt : e < born
      · exact absurd mem (early e lt he)
      · exact fold_block_sound H ha f (by omega) he he mem
    · exact ⟨frozen_accepts_fresh_or_collision H.leaf H.node M ha.live curr now⟩
  · obtain ⟨s, _, ok⟩ := frozen_complete_stamp H ha hx hm old
    exact .inl ⟨s, ok⟩

/-- Realizability. The bound holds on arbitrarily long duplicate-free
histories as the index width grows. There is no W-dependent cutoff. -/
theorem realize_trace (M w k : Nat) (pos : 0 < M) (xs : List Nat)
    (valid : ∀ y ∈ xs, 0 < y ∧ y < M) (distinct : xs.Nodup)
    (capacity : 1 + xs.length ≤ 2 ^ k) :
    ∃ a : Archive, Trace M w k xs a := by
  suffices more : ∀ (ys : List Nat) (a : Archive) (zs : List Nat),
      Trace M w k ys a → (∀ y ∈ zs, 0 < y ∧ y < M ∧ y ∉ ys) → zs.Nodup →
      1 + ys.length + zs.length ≤ 2 ^ k → ∃ b : Archive, Trace M w k (ys ++ zs) b by
    have h := more [] (initial M w k) xs (.start pos)
      (fun y hy => ⟨(valid y hy).1, (valid y hy).2, by simp⟩) distinct capacity
    simpa using h
  intro ys a zs
  induction zs generalizing ys a with
  | nil => intro ht _ _ _; exact ⟨a, by simpa using ht⟩
  | cons y zs ih =>
    intro ht good nd fit
    obtain ⟨ha, hist⟩ := ht.invariant
    obtain ⟨lo, high, absent⟩ := good y List.mem_cons_self
    have fresh : y ∉ a.trace := by rw [hist]; exact absent
    have room : a.working.next < 2 ^ k := by
      rw [ha.working.nextCount, hist]
      simp only [List.length_cons] at fit
      omega
    -- The symbolic hash supplies actual trees even when a concrete digest
    -- might identify two different paths.
    obtain ⟨_, u, _, _, hu, _⟩ := stepInsertOne_complete FreeHash.leaf FreeHash.node M
      ha.working lo high fresh room
    have writes : ∃ c, Writes M w k a y u c := by
      by_cases full : a.live.next = 2 ^ w
      · exact ⟨a.live, hu, fun ne => absurd full ne⟩
      have b := ha.live.nextBound
      rw [exact_depth ha.live] at b
      have slot : a.live.next < 2 ^ w := by omega
      have f : y ∉ a.pending := fun h => fresh (List.mem_append_right _ h)
      obtain ⟨_, c, _, _, hc, _⟩ := stepInsertOne_complete FreeHash.leaf FreeHash.node M
        ha.live lo high f slot
      exact ⟨c, hu, fun _ => hc⟩
    obtain ⟨c, out⟩ := writes
    have ⟨miss, tail⟩ := List.nodup_cons.mp nd
    have rest : ∀ z ∈ zs, 0 < z ∧ z < M ∧ z ∉ ys ++ [y] := by
      intro z hz
      obtain ⟨hz₁, hz₂, old⟩ := good z (List.mem_cons_of_mem _ hz)
      refine ⟨hz₁, hz₂, fun mem => ?_⟩
      rcases List.mem_append.mp mem with h | h
      · exact old h
      · exact miss ((List.mem_singleton.mp h) ▸ hz)
    have left : 1 + (ys ++ [y]).length + zs.length ≤ 2 ^ k := by
      simp only [List.length_append, List.length_nil, List.length_cons] at fit ⊢
      omega
    simpa [List.append_assoc] using ih _ _ (.push ht out) rest tail left

/-- A finite digest need not be globally injective. If this equivalence
fails, the very forgery at this head supplies a collision. -/
theorem frozen_iff_or_collision (ha : Honest M w k a) (hx : 0 < x) (hm : x < M) :
    ((∃ s : Stamp D, Frozen H k (head H M w a) x s) ↔ x ∉ a.trace) ∨
      Nonempty (MerkleCollision H.leaf H.node) := by
  by_cases ok : ∃ s : Stamp D, Frozen H k (head H M w a) x s
  · obtain ⟨s, hs⟩ := ok
    match frozen_sound_or_collision H ha hs with
    | .inr col => exact .inr ⟨col⟩
    | .inl fresh => exact .inl ⟨fun _ => fresh, fun _ => ⟨s, hs⟩⟩
  · left
    refine ⟨fun h => absurd h ok, fun fresh => ?_⟩
    obtain ⟨s, _, hs⟩ := frozen_complete_stamp H ha hx hm fresh
    exact ⟨s, hs⟩

#tooth tooth_skipped_first_block :
    ¬ Chain 0 4 [⟨0, 1⟩, ⟨1, 1⟩] := by
  intro h
  have := (h.mem_iff 0).mpr ⟨Nat.le_refl _, by decide⟩
  simp [Block.Contains, Block.start] at this

#tooth tooth_forged_bag :
    ∀ s : Stamp D, s.r.bagged ≠ (roots H M w a).bagged →
      Frozen H k (head H M w a) x s → Nonempty (MerkleCollision H.leaf H.node) := by
  intro s wrong ok
  match bind_roots H (e := a.closed.length) (w := w) (r := s.r)
      (t := roots H M w a) ok.bind with
  | .inr col => exact ⟨col⟩
  | .inl eq => exact absurd (congrArg Roots.bagged eq) wrong

#tooth tooth_last_split_replay :
    Honest M w k a → ∀ sl ∈ a.closed, ∀ s : Stamp D,
    Frozen H k (head H M w a) sl.lastSplit s →
    Nonempty (MerkleCollision H.leaf H.node) := by
  intro ha sl mem s ok
  match frozen_sound_or_collision H ha ok with
  | .inr col => exact ⟨col⟩
  | .inl fresh =>
    exact absurd (List.mem_append_left _ (List.mem_flatMap.mpr
      ⟨sl, mem, List.mem_append_right _ List.mem_cons_self⟩)) fresh

#assert_std_axioms honest_initial rollover_prunes record_trace Honest.record_ok Trace.invariant
  windowed_validator_space_bounded peaks_append peaks_count untrusted_server_zero_vk_input
  carry_preserves window_authenticated head_rollover
  fold_chain fold_block_sound frozen_size bind_roots frozen_sound_or_collision
  tachystamp_fold_sound_or_collision frozen_windowed_exit_iff working_cursor
  tachystamp_fold_complete insert_checked live_extends_trace compact_to_fold fold_to_compact
  realize_trace frozen_iff_or_collision tooth_skipped_first_block tooth_forged_bag tooth_last_split_replay

namespace Wire

abbrev Bytes := List UInt8

def le50 (n : Nat) : Bytes := (List.range 50).map fun i => (n / 256 ^ i).toUInt8
def fromLE (bs : Bytes) := bs.foldr (fun b n => b.toNat + 256 * n) 0
def ascii (s : String) : Bytes := s.toList.map (fun c => c.toNat.toUInt8)
def ts (msg : Bytes) (d : UInt8) : Bytes := Dsig.Emit.turboShake256List msg d 50

/-- v5 key derivation on 32-byte nullifiers. -/
def key (nf : Bytes) : Nat :=
  let out := ts (ascii "DRG-GNF/v1" ++ nf) 0x1f
  fromLE (out.take 49 ++ [1 + (out[49]?.getD 0) % 254])

def tagged (t : String) (l r : Bytes) := ts (ascii t ++ l ++ r) 0x1f

def hashes : Hashes Bytes where
  leaf g := ts (le50 g.lo ++ le50 g.hi) 0x1a
  node l r := ts (l ++ r) 0x1b
  emptyBag := tagged "DRG-W0/v1" (le50 0) (le50 0)
  sealLeaf i r := tagged "DRG-WL/v1" (le50 i) r
  merge := tagged "DRG-WM/v1"
  bag := tagged "DRG-WB/v1"

/-! Executable parity fixtures. Build the gap slots in insertion order.
Evaluate the occupied prefix and the uniform empty suffix bottom-up to
avoid evaluating a full depth-64 mathematical tree in a KAT. -/
private def ceilingKey : Nat := 2^400 - 1

private def splitSlots (x : Nat) : List GapLeaf → List GapLeaf
  | [] => []
  | g :: gs =>
    if g.lo < x ∧ x < g.hi then ⟨g.lo, x⟩ :: (gs ++ [⟨x, g.hi⟩])
    else g :: splitSlots x gs

private def slots (xs : List Nat) : List GapLeaf :=
  xs.foldl (fun gs x => splitSlots x gs) [⟨0, ceilingKey⟩]

private def pairLevel (z : Bytes) : List Bytes → List Bytes
  | [] => []
  | [r] => [hashes.node r z]
  | l :: r :: rs => hashes.node l r :: pairLevel z rs

private def indexRoot (xs : List Nat) : Bytes :=
  let initialLevel := ((slots xs).map hashes.leaf, hashes.leaf GapLeaf.empty)
  let root := (List.range 64).foldl (fun p _ =>
    (pairLevel p.2 p.1, hashes.node p.2 p.2)) initialLevel
  root.1.head?.getD []

private def small (xs : List Nat) : GState :=
  let gs := slots xs
  let atSlot := fun i => MTree.leaf (gs[i]?.getD GapLeaf.empty)
  ⟨2, .node (.node (atSlot 0) (atSlot 1)) (.node (atSlot 2) (atSlot 3)), gs.length⟩

private def fixture (n : Nat) : WindowedVState Bytes :=
  let xs := (List.range n).map fun i => key (List.replicate 32 (i + 1).toUInt8)
  let e := n / 4
  let closed := (List.range e).map fun i =>
    let body := (xs.drop (4*i)).take 3
    (⟨small body, body, xs[4*i+3]?.getD 0⟩ : Slab)
  let current := small (xs.drop (4*e))
  let prev := closed.reverse.head?.getD ⟨small [], [], 0⟩
  let forest := advanceTachystamp hashes (0, []) closed
  view hashes e 2 ⟨current.next, gapRoot hashes current, indexRoot xs,
    gapRoot hashes prev.gaps, prev.lastSplit, indexRoot (xs.take (4*e)),
    forest.2.foldr hashes.bag hashes.emptyBag⟩

private def hex (bs : Bytes) : String :=
  let digits := "0123456789abcdef".toList
  String.ofList (bs.flatMap fun b =>
    [digits[b.toNat / 16]?.getD '?', digits[b.toNat % 16]?.getD '?'])

private def kat (n : Nat) (active sealedRoot : String) : Bool :=
  let v := fixture n
  hex v.activeRoot == active && hex v.sealedMmrRoot == sealedRoot

#guard kat 0
  "597574eff07a9424dad70779c8124d880e05898b6cd602af5c1e9791cded17288dbf184141b44d43e705b7dd1718d70b113b"
  "536f0bc5ab22542cd10f356422f2de6e3c38c2a81f66f1b481c438824b889b9e169c52ea434b9dbccc96de6180a67b4942ae"
#guard kat 4
  "7c96791a6579b3497929fc3dbb5b92bd74c3f65385ce0c09b409a1419f375282fc6900ff4d09a73a83eae2aa3936b3f9ce0d"
  "6a043c65b8c62a4723dc2b61f4507a11c877e543d21d8b390cab54711f26b84e253d9ad36831c11a762757b72f9ca0597e54"
#guard kat 8
  "1096056bb20fdd230d974d1f107e1930f0b9c77c1b1494d2ad61a71b13e49e500e534a0398f253c596504e15fd27a7ae50a7"
  "2e773220b602a89e415c6d869c0406d4aff4844dc7a171ef9eea7ba648205d38eacd124615bef9dde0600b67aac554fc1452"
#guard kat 12
  "dc7f9fdbff62e92f8ca882931e5c656e97e9d102abef60293ccead4430f14365a007bd3e8e242f4e941c5080b347b7cd270c"
  "fdf5d162f70168efeb5cced2a6a212588679b420debe523fabf20b3afcbeaabe1e030ba21eaa4565d3ee0b080130417925b8"
#guard kat 16
  "121722176e5a36f12bcd53ace2f6cda34afe2cc6451242d3b1ce38f86006f7d2f52594db4ec219dcf0afd9d0f12463c84670"
  "4fab252ca747762da0351f29400e1d86ecc051c966bde4a854afef1b3f4f1a3c2e35fc81d69cb1ec158ae5d1c8c0a0a67a2e"
#guard kat 17
  "55979c74e6033c8eaeecc435c5bcfa62915a17bf176b0b453ae8ba001ab5798f0fd2b9813ed356a97e3527be61ba72585f11"
  "4fab252ca747762da0351f29400e1d86ecc051c966bde4a854afef1b3f4f1a3c2e35fc81d69cb1ec158ae5d1c8c0a0a67a2e"

end Wire
end PanZk.Pool.WindowedTachygrams
