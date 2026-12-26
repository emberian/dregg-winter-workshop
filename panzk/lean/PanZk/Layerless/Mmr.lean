import PanZk.Layerless.SpineTransition

/-! # `PanZk.Layerless.Mmr` — a Merkle Mountain Range for `tctRoot`, with locally extendable witnesses

`SpineParams.tctAppend` takes the old `tctRoot` and a block's surviving output commitments and
returns the new root. This file gives the accumulator that `tctAppend` is meant to be, and proves
the property an offline note owner needs from it: the owner's membership witness rolls forward
across any number of later blocks using only the commitments those blocks publish.

* **Forest.** An `MmrForest` is its leaf count and its peaks, newest first, each a height and a
  digest. Appending a leaf pushes a height-`0` peak and merges equal-height neighbours
  (`pushPeak`): the older peak is the left child. The root bags the peaks with `HB`
  (`mmrRoot`). A full node keeps only the peaks.
* **Witness.** An `MmrWitness` holds the leaf index, the rank of its peak, the authentication path
  from that peak down to the leaf (top first, each step a sibling and the side it sits on), and
  the peaks and size it was taken against. `mmrVerify` checks the bagged peaks against the root
  and the climbed path against the peak of that rank.
* **Local extension.** `MmrWitness.extend` applies one appended leaf to a witness, using only the
  witness's own peaks and the new leaf: when the merge cascade reaches the witness's peak it
  gains one sibling, and otherwise only its rank moves. `mmrAppend_extends_witness_locally`: a
  witness that verifies against the root of `F` and was taken against `F` verifies, extended by
  any list of appended leaves, against the root of `F` with those leaves appended, for the same
  leaf and index. No full node is asked for anything.
  `mmrAppend_extends_witness_or_collision` drops the "taken against `F`" hypothesis: a witness
  that verifies against `F`'s root either extends or exhibits a collision of `HB`.
* **A fresh witness.** `MmrWitness.ofAppend` is the witness for a leaf at the moment it is
  appended, built from the peaks before it (`ofAppend_verifies`), so the owner of an output
  commitment of a block derives its witness from the pre-block peaks and that block's commitments.
* **Soundness.** `mmrVerify_sound`: a witness that verifies against the root of the forest built
  from `ls` proves `leaf ∈ ls`, or exhibits a collision of `HB` or of `HN`. The forest is modelled
  by perfect trees (`MTree`, `pushTree`) whose peaks are the accumulator's (`peaksOf_buildTrees`).
* **Spine.** `TctIsMmr P HN HB F` says `P.tctAppend` is the MMR append on the root of `F`. Then an
  accepted `spineStep` moves `tctRoot` from the root of `F` to the root of `F` with the block's
  surviving commitments appended (`spineStep_tct_mmr`), and a note witness for the pre-state
  extends by those public commitments to one for the post-state
  (`spineStep_extends_note_witness`); `spineRun_extends_note_witness` iterates over blocks.
* **The append a node runs.** A root alone cannot be appended to: a node keeps the peaks behind it. `appendFrom` appends to
  the forest that the node keeps for the root, and `tctIsMmr_of_kept` is `TctIsMmr` for it. `kept_run_extends_note_witness`
  is the theorem about runs for that append, or two of the run's own forests have one root.

`HN` (node) and `HB` (bag) are abstract; every soundness statement returns a collision of one of
them as its alternative. -/

namespace PanZk.Layerless.Mmr

open PanZk.Layerless.Spine

set_option autoImplicit false

/-- A peak: its height and its digest. -/
abbrev Peak := Nat × Digest50

/-- One step of an authentication path: `true` when the sibling is the right child. -/
abbrev PathStep := Bool × Digest50

/-! ## The accumulator -/

/-- Climb from `leaf` along a top-down path: the head is the sibling just below the peak. -/
def climb (HN : Digest50 × Digest50 → Digest50) (leaf : Digest50) : List PathStep → Digest50
  | [] => leaf
  | (right, s) :: rest =>
    if right then HN (climb HN leaf rest, s) else HN (s, climb HN leaf rest)

@[simp] theorem climb_nil (HN : Digest50 × Digest50 → Digest50) (leaf : Digest50) :
    climb HN leaf [] = leaf := rfl

@[simp] theorem climb_cons_right (HN : Digest50 × Digest50 → Digest50) (leaf s : Digest50)
    (rest : List PathStep) : climb HN leaf ((true, s) :: rest) = HN (climb HN leaf rest, s) := rfl

@[simp] theorem climb_cons_left (HN : Digest50 × Digest50 → Digest50) (leaf s : Digest50)
    (rest : List PathStep) : climb HN leaf ((false, s) :: rest) = HN (s, climb HN leaf rest) := rfl

/-- Push a carry peak onto peaks listed newest first, merging equal heights; the older peak is the
left child. -/
def pushPeak (HN : Digest50 × Digest50 → Digest50) : Peak → List Peak → List Peak
  | c, [] => [c]
  | (h, d), (h', d') :: rest =>
    if h = h' then pushPeak HN (h + 1, HN (d', d)) rest else (h, d) :: (h', d') :: rest

structure MmrForest where
  size : Nat
  /-- Newest first. -/
  peaks : List Peak
  deriving DecidableEq, Repr

def MmrForest.empty : MmrForest := ⟨0, []⟩

def MmrForest.append (HN : Digest50 × Digest50 → Digest50) (F : MmrForest) (leaf : Digest50) :
    MmrForest :=
  ⟨F.size + 1, pushPeak HN (0, leaf) F.peaks⟩

def MmrForest.appendMany (HN : Digest50 × Digest50 → Digest50) (F : MmrForest)
    (leaves : List Digest50) : MmrForest :=
  leaves.foldl (MmrForest.append HN) F

def MmrForest.ofLeaves (HN : Digest50 × Digest50 → Digest50) (leaves : List Digest50) : MmrForest :=
  MmrForest.empty.appendMany HN leaves

@[simp] theorem MmrForest.appendMany_nil (HN : Digest50 × Digest50 → Digest50) (F : MmrForest) :
    F.appendMany HN [] = F := rfl

@[simp] theorem MmrForest.appendMany_cons (HN : Digest50 × Digest50 → Digest50) (F : MmrForest)
    (l : Digest50) (ls : List Digest50) :
    F.appendMany HN (l :: ls) = (F.append HN l).appendMany HN ls := rfl

theorem MmrForest.appendMany_append (HN : Digest50 × Digest50 → Digest50) (F : MmrForest)
    (as bs : List Digest50) : F.appendMany HN (as ++ bs) = (F.appendMany HN as).appendMany HN bs := by
  simp [MmrForest.appendMany, List.foldl_append]

/-- The root: the leaf count and the peaks, bagged. -/
def mmrRoot (HB : Nat × List Peak → Digest50) (F : MmrForest) : Digest50 := HB (F.size, F.peaks)

/-! ## Witnesses and their local extension -/

structure MmrWitness where
  idx : Nat
  /-- Position of the leaf's peak in `peaks`, newest first. -/
  rank : Nat
  path : List PathStep
  size : Nat
  peaks : List Peak
  deriving DecidableEq, Repr

/-- The path climbs from `leaf` to the peak of rank `rank`. -/
def MmrWitness.Valid (HN : Digest50 × Digest50 → Digest50) (w : MmrWitness) (leaf : Digest50) :
    Prop :=
  w.idx < w.size ∧ w.peaks[w.rank]? = some (w.path.length, climb HN leaf w.path)

/-- The witness was taken against `F`. -/
def MmrWitness.For (w : MmrWitness) (F : MmrForest) : Prop := w.size = F.size ∧ w.peaks = F.peaks

def mmrVerify (HN : Digest50 × Digest50 → Digest50) (HB : Nat × List Peak → Digest50)
    (root leaf : Digest50) (w : MmrWitness) : Bool :=
  decide (HB (w.size, w.peaks) = root) && decide (w.idx < w.size) &&
    decide (w.peaks[w.rank]? = some (w.path.length, climb HN leaf w.path))

theorem mmrVerify_iff (HN : Digest50 × Digest50 → Digest50) (HB : Nat × List Peak → Digest50)
    (root leaf : Digest50) (w : MmrWitness) :
    mmrVerify HN HB root leaf w = true ↔ HB (w.size, w.peaks) = root ∧ w.Valid HN leaf := by
  simp [mmrVerify, MmrWitness.Valid, and_assoc]

/-- Run the merge cascade of a pushed carry and follow one peak through it. `pos = none`: the
followed peak is the carry; `pos = some r`: it has rank `r` in the remaining peaks. Returns its
rank in the result and its path, grown by one sibling per merge it takes part in. -/
def extAux (HN : Digest50 × Digest50 → Digest50) :
    Peak → List Peak → Option Nat → List PathStep → Nat × List PathStep
  | _, [], none, p => (0, p)
  | _, [], some r, p => (r + 1, p)
  | (h, d), (h', d') :: rest, none, p =>
    if h = h' then extAux HN (h + 1, HN (d', d)) rest none ((false, d') :: p) else (0, p)
  | (h, d), (h', d') :: rest, some 0, p =>
    if h = h' then extAux HN (h + 1, HN (d', d)) rest none ((true, d) :: p) else (1, p)
  | (h, d), (h', d') :: rest, some (r + 1), p =>
    if h = h' then extAux HN (h + 1, HN (d', d)) rest (some r) p else (r + 2, p)

/-- The followed peak sits, after the push, at the returned rank with the returned path. -/
theorem extAux_valid (HN : Digest50 × Digest50 → Digest50) (leaf : Digest50) :
    ∀ (peaks : List Peak) (c : Peak) (pos : Option Nat) (p : List PathStep),
      (pos = none → c = (p.length, climb HN leaf p)) →
      (∀ r, pos = some r → peaks[r]? = some (p.length, climb HN leaf p)) →
      (pushPeak HN c peaks)[(extAux HN c peaks pos p).1]? =
        some ((extAux HN c peaks pos p).2.length, climb HN leaf (extAux HN c peaks pos p).2)
  | [], c, none, p, hc, _ => by simp [pushPeak, extAux, hc rfl]
  | [], _, some r, _, _, hr => by simp at hr
  | (h', d') :: rest, (h, d), none, p, hc, _ => by
    have hc' := hc rfl
    simp only [Prod.mk.injEq] at hc'
    obtain ⟨rfl, rfl⟩ := hc'
    by_cases hh : p.length = h'
    · simp only [pushPeak, extAux, hh, ↓reduceIte]
      exact extAux_valid HN leaf rest _ none _ (fun _ => by simp [hh]) (fun _ h => by cases h)
    · simp [pushPeak, extAux, hh]
  | (h', d') :: rest, (h, d), some 0, p, _, hr => by
    have hr' := hr 0 rfl
    simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hr'
    obtain ⟨rfl, rfl⟩ := hr'
    by_cases hh : h = p.length
    · simp only [pushPeak, extAux, hh, ↓reduceIte]
      exact extAux_valid HN leaf rest _ none _ (fun _ => by simp) (fun _ h => by cases h)
    · simp [pushPeak, extAux, hh]
  | (h', d') :: rest, (h, d), some (r + 1), p, _, hr => by
    have hr' := hr (r + 1) rfl
    simp only [List.getElem?_cons_succ] at hr'
    by_cases hh : h = h'
    · simp only [pushPeak, extAux, hh, ↓reduceIte]
      exact extAux_valid HN leaf rest _ (some r) _ (fun h => by cases h)
        (fun r' h => by cases h; exact hr')
    · simp [pushPeak, extAux, hh, hr']

/-- Extend a witness by one appended leaf, from the witness and the leaf alone. -/
def MmrWitness.extend (HN : Digest50 × Digest50 → Digest50) (w : MmrWitness) (l : Digest50) :
    MmrWitness :=
  let e := extAux HN (0, l) w.peaks (some w.rank) w.path
  { idx := w.idx, rank := e.1, path := e.2, size := w.size + 1,
    peaks := pushPeak HN (0, l) w.peaks }

def MmrWitness.extendMany (HN : Digest50 × Digest50 → Digest50) (w : MmrWitness)
    (ls : List Digest50) : MmrWitness :=
  ls.foldl (MmrWitness.extend HN) w

@[simp] theorem MmrWitness.extendMany_nil (HN : Digest50 × Digest50 → Digest50) (w : MmrWitness) :
    w.extendMany HN [] = w := rfl

@[simp] theorem MmrWitness.extendMany_cons (HN : Digest50 × Digest50 → Digest50) (w : MmrWitness)
    (l : Digest50) (ls : List Digest50) :
    w.extendMany HN (l :: ls) = (w.extend HN l).extendMany HN ls := rfl

theorem MmrWitness.extendMany_append (HN : Digest50 × Digest50 → Digest50) (w : MmrWitness)
    (as bs : List Digest50) :
    w.extendMany HN (as ++ bs) = (w.extendMany HN as).extendMany HN bs := by
  simp [MmrWitness.extendMany, List.foldl_append]

theorem MmrWitness.extend_valid (HN : Digest50 × Digest50 → Digest50) {w : MmrWitness}
    {leaf : Digest50} (hv : w.Valid HN leaf) (l : Digest50) : (w.extend HN l).Valid HN leaf :=
  ⟨Nat.lt_succ_of_lt hv.1,
    extAux_valid HN leaf w.peaks (0, l) (some w.rank) w.path (fun h => by cases h)
      (fun r h => by cases h; exact hv.2)⟩

theorem MmrWitness.extend_for (HN : Digest50 × Digest50 → Digest50) {w : MmrWitness}
    {F : MmrForest} (hf : w.For F) (l : Digest50) : (w.extend HN l).For (F.append HN l) := by
  obtain ⟨h1, h2⟩ := hf
  exact ⟨by simp [MmrWitness.extend, MmrForest.append, h1], by
    simp [MmrWitness.extend, MmrForest.append, h2]⟩

theorem MmrWitness.extendMany_valid_for (HN : Digest50 × Digest50 → Digest50) (leaf : Digest50) :
    ∀ (ls : List Digest50) (w : MmrWitness) (F : MmrForest), w.Valid HN leaf → w.For F →
      (w.extendMany HN ls).Valid HN leaf ∧ (w.extendMany HN ls).For (F.appendMany HN ls) ∧
        (w.extendMany HN ls).idx = w.idx
  | [], _, _, hv, hf => ⟨hv, hf, rfl⟩
  | l :: ls, w, F, hv, hf => by
    obtain ⟨a, b, c⟩ := extendMany_valid_for HN leaf ls (w.extend HN l) (F.append HN l)
      (w.extend_valid HN hv l) (w.extend_for HN hf l)
    exact ⟨a, b, c⟩

/-- **A note witness rolls forward locally.** A witness that verifies against the root of `F` and
was taken against `F`, extended by the leaves appended after it (public data, nothing else),
verifies against the root of the extended forest for the same leaf and index, and is taken
against that forest. -/
theorem mmrAppend_extends_witness_locally (HN : Digest50 × Digest50 → Digest50)
    (HB : Nat × List Peak → Digest50) (F : MmrForest) (leaf : Digest50) (w : MmrWitness)
    (hf : w.For F) (hv : mmrVerify HN HB (mmrRoot HB F) leaf w = true) (news : List Digest50) :
    mmrVerify HN HB (mmrRoot HB (F.appendMany HN news)) leaf (w.extendMany HN news) = true ∧
      (w.extendMany HN news).idx = w.idx ∧ (w.extendMany HN news).For (F.appendMany HN news) := by
  obtain ⟨_, hval⟩ := (mmrVerify_iff HN HB _ leaf w).1 hv
  obtain ⟨a, b, c⟩ := MmrWitness.extendMany_valid_for HN leaf news w F hval hf
  refine ⟨(mmrVerify_iff HN HB _ leaf _).2 ⟨?_, a⟩, c, b⟩
  rw [b.1, b.2]
  rfl

/-- **A verifying witness extends, or `HB` collides.** No assumption on where the witness came
from: if its bagged peaks are not `F`'s, they collide with them under `HB`. -/
def mmrAppend_extends_witness_or_collision (HN : Digest50 × Digest50 → Digest50)
    (HB : Nat × List Peak → Digest50) (F : MmrForest) (leaf : Digest50) (w : MmrWitness)
    (hv : mmrVerify HN HB (mmrRoot HB F) leaf w = true) (news : List Digest50) :
    PLift (mmrVerify HN HB (mmrRoot HB (F.appendMany HN news)) leaf (w.extendMany HN news) = true ∧
        (w.extendMany HN news).idx = w.idx) ⊕ Dsig.Digest50.Collision HB :=
  if hs : (w.size, w.peaks) = (F.size, F.peaks) then
    have hf : w.For F := by
      simp only [Prod.mk.injEq] at hs
      exact hs
    let r := mmrAppend_extends_witness_locally HN HB F leaf w hf hv news
    .inl ⟨⟨r.1, r.2.1⟩⟩
  else
    .inr ⟨(w.size, w.peaks), (F.size, F.peaks), hs, ((mmrVerify_iff HN HB _ leaf w).1 hv).1⟩

/-- The witness of a leaf at the moment it is appended to `F`, from `F`'s peaks alone. -/
def MmrWitness.ofAppend (HN : Digest50 × Digest50 → Digest50) (F : MmrForest) (l : Digest50) :
    MmrWitness :=
  let e := extAux HN (0, l) F.peaks none []
  { idx := F.size, rank := e.1, path := e.2, size := F.size + 1,
    peaks := pushPeak HN (0, l) F.peaks }

theorem MmrWitness.ofAppend_verifies (HN : Digest50 × Digest50 → Digest50)
    (HB : Nat × List Peak → Digest50) (F : MmrForest) (l : Digest50) :
    mmrVerify HN HB (mmrRoot HB (F.append HN l)) l (MmrWitness.ofAppend HN F l) = true ∧
      (MmrWitness.ofAppend HN F l).For (F.append HN l) := by
  refine ⟨(mmrVerify_iff HN HB _ l _).2 ⟨rfl, Nat.lt_succ_self _, ?_⟩, rfl, rfl⟩
  exact extAux_valid HN l F.peaks (0, l) none [] (fun _ => rfl) (fun _ h => by cases h)

/-- **Mint, then roll forward.** The owner of a leaf appended to `F` and followed by `news`
derives its witness from `F`'s peaks, the leaf and `news`, and it verifies against the root of
`F` with the leaf and `news` appended. -/
theorem minted_note_witness_extends (HN : Digest50 × Digest50 → Digest50)
    (HB : Nat × List Peak → Digest50) (F : MmrForest) (l : Digest50) (news : List Digest50) :
    mmrVerify HN HB (mmrRoot HB ((F.append HN l).appendMany HN news)) l
      ((MmrWitness.ofAppend HN F l).extendMany HN news) = true :=
  let h := MmrWitness.ofAppend_verifies HN HB F l
  (mmrAppend_extends_witness_locally HN HB _ l _ h.2 h.1 news).1

/-! ## Soundness, by perfect trees -/

inductive MTree where
  | leaf (d : Digest50)
  | node (l r : MTree)
  deriving Repr

def MTree.digest (HN : Digest50 × Digest50 → Digest50) : MTree → Digest50
  | .leaf d => d
  | .node l r => HN (l.digest HN, r.digest HN)

def MTree.leaves : MTree → List Digest50
  | .leaf d => [d]
  | .node l r => l.leaves ++ r.leaves

inductive MTree.Perfect : MTree → Nat → Prop
  | leaf (d : Digest50) : MTree.Perfect (.leaf d) 0
  | node {l r : MTree} {n : Nat} : l.Perfect n → r.Perfect n → MTree.Perfect (.node l r) (n + 1)

/-- A path that climbs to the digest of a perfect tree of its length reaches one of its leaves,
or `HN` collides. -/
def climb_sound (HN : Digest50 × Digest50 → Digest50) (leaf : Digest50) :
    ∀ (path : List PathStep) (t : MTree), t.Perfect path.length →
      t.digest HN = climb HN leaf path → PLift (leaf ∈ t.leaves) ⊕ Dsig.Digest50.Collision HN
  | [], .leaf d, _, he => .inl ⟨by simp [MTree.leaves, MTree.digest] at he ⊢; exact he.symm⟩
  | [], .node _ _, hp, _ => False.elim (by cases hp)
  | _ :: _, .leaf _, hp, _ => False.elim (by cases hp)
  | (right, s) :: rest, .node l r, hp, he =>
    have hl : l.Perfect rest.length := by cases hp; assumption
    have hr : r.Perfect rest.length := by cases hp; assumption
    if hright : right = true then
      if hpair : (l.digest HN, r.digest HN) = (climb HN leaf rest, s) then
        match climb_sound HN leaf rest l hl (Prod.mk.inj hpair).1 with
        | .inl m => .inl ⟨by simp [MTree.leaves, m.down]⟩
        | .inr c => .inr c
      else .inr ⟨_, _, hpair, by subst hright; simpa [MTree.digest] using he⟩
    else
      have hf : right = false := by simpa using hright
      if hpair : (l.digest HN, r.digest HN) = (s, climb HN leaf rest) then
        match climb_sound HN leaf rest r hr (Prod.mk.inj hpair).2 with
        | .inl m => .inl ⟨by simp [MTree.leaves, m.down]⟩
        | .inr c => .inr c
      else .inr ⟨_, _, hpair, by subst hf; simpa [MTree.digest] using he⟩

/-- `pushPeak` on trees. -/
def pushTree : Nat × MTree → List (Nat × MTree) → List (Nat × MTree)
  | c, [] => [c]
  | (h, t), (h', t') :: rest =>
    if h = h' then pushTree (h + 1, .node t' t) rest else (h, t) :: (h', t') :: rest

def peaksOf (HN : Digest50 × Digest50 → Digest50) (ts : List (Nat × MTree)) : List Peak :=
  ts.map fun p => (p.1, p.2.digest HN)

def forestLeaves (ts : List (Nat × MTree)) : List Digest50 := ts.flatMap fun p => p.2.leaves

theorem peaksOf_pushTree (HN : Digest50 × Digest50 → Digest50) :
    ∀ (ts : List (Nat × MTree)) (c : Nat × MTree),
      peaksOf HN (pushTree c ts) = pushPeak HN (c.1, c.2.digest HN) (peaksOf HN ts)
  | [], _ => rfl
  | (h', t') :: rest, (h, t) => by
    by_cases hh : h = h'
    · simp only [pushTree, pushPeak, peaksOf, List.map_cons, hh, ↓reduceIte]
      exact peaksOf_pushTree HN rest (h' + 1, .node t' t)
    · simp [pushTree, pushPeak, peaksOf, hh]

theorem pushTree_perfect :
    ∀ (ts : List (Nat × MTree)) (c : Nat × MTree), c.2.Perfect c.1 →
      (∀ p ∈ ts, p.2.Perfect p.1) → ∀ p ∈ pushTree c ts, p.2.Perfect p.1
  | [], c, hc, _, p, hp => by simp [pushTree] at hp; subst hp; exact hc
  | (h', t') :: rest, (h, t), hc, hts, p, hp => by
    by_cases hh : h = h'
    · simp only [pushTree, hh, ↓reduceIte] at hp
      have ht' := hts (h', t') (by simp)
      refine pushTree_perfect rest _ ?_ (fun q hq => hts q (by simp [hq])) p hp
      subst hh
      exact .node ht' hc
    · simp only [pushTree, hh, ↓reduceIte, List.mem_cons] at hp
      rcases hp with rfl | rfl | hp
      · exact hc
      · exact hts _ (by simp)
      · exact hts p (by simp [hp])

theorem mem_forestLeaves_pushTree (x : Digest50) :
    ∀ (ts : List (Nat × MTree)) (c : Nat × MTree),
      x ∈ forestLeaves (pushTree c ts) ↔ x ∈ c.2.leaves ∨ x ∈ forestLeaves ts
  | [], c => by simp [pushTree, forestLeaves]
  | (h', t') :: rest, (h, t) => by
    by_cases hh : h = h'
    · simp only [pushTree, hh, ↓reduceIte]
      rw [mem_forestLeaves_pushTree x rest]
      simp only [forestLeaves, MTree.leaves, List.mem_append, List.flatMap_cons]
      constructor
      · rintro ((h | h) | h)
        · exact .inr (.inl h)
        · exact .inl h
        · exact .inr (.inr h)
      · rintro (h | h | h)
        · exact .inl (.inr h)
        · exact .inl (.inl h)
        · exact .inr h
    · simp only [pushTree, hh, ↓reduceIte]
      simp [forestLeaves]

def buildTrees (ls : List Digest50) : List (Nat × MTree) :=
  ls.foldl (fun ts l => pushTree (0, .leaf l) ts) []

theorem buildTrees_aux (HN : Digest50 × Digest50 → Digest50) :
    ∀ (ls : List Digest50) (ts : List (Nat × MTree)) (F : MmrForest), peaksOf HN ts = F.peaks →
      (∀ p ∈ ts, p.2.Perfect p.1) →
      peaksOf HN (ls.foldl (fun ts l => pushTree (0, .leaf l) ts) ts) = (F.appendMany HN ls).peaks ∧
      (∀ p ∈ ls.foldl (fun ts l => pushTree (0, .leaf l) ts) ts, p.2.Perfect p.1) ∧
      ∀ x, x ∈ forestLeaves (ls.foldl (fun ts l => pushTree (0, .leaf l) ts) ts) ↔
        x ∈ ls ∨ x ∈ forestLeaves ts
  | [], ts, F, hp, hperf => ⟨hp, hperf, fun x => by simp⟩
  | l :: ls, ts, F, hp, hperf => by
    have hp' : peaksOf HN (pushTree (0, .leaf l) ts) = (F.append HN l).peaks := by
      rw [peaksOf_pushTree, hp]; rfl
    have hperf' := pushTree_perfect ts (0, .leaf l) (.leaf l) hperf
    obtain ⟨a, b, c⟩ := buildTrees_aux HN ls _ (F.append HN l) hp' hperf'
    refine ⟨a, b, fun x => ?_⟩
    rw [List.foldl_cons, c x, mem_forestLeaves_pushTree]
    simp only [MTree.leaves, List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro (h | h | h)
      · exact .inl (.inr h)
      · exact .inl (.inl h)
      · exact .inr h
    · rintro ((h | h) | h)
      · exact .inr (.inl h)
      · exact .inl h
      · exact .inr (.inr h)

theorem peaksOf_buildTrees (HN : Digest50 × Digest50 → Digest50) (ls : List Digest50) :
    peaksOf HN (buildTrees ls) = (MmrForest.ofLeaves HN ls).peaks ∧
      (∀ p ∈ buildTrees ls, p.2.Perfect p.1) ∧ ∀ x, x ∈ forestLeaves (buildTrees ls) ↔ x ∈ ls := by
  obtain ⟨a, b, c⟩ := buildTrees_aux HN ls [] MmrForest.empty rfl (fun _ h => by cases h)
  exact ⟨a, b, fun x => by rw [buildTrees, c x]; simp [forestLeaves]⟩

/-- **MMR soundness.** A witness that verifies against the root of the forest of `ls` proves that
`leaf` was appended, or exhibits a collision of the bag hash or of the node hash. -/
def mmrVerify_sound (HN : Digest50 × Digest50 → Digest50) (HB : Nat × List Peak → Digest50)
    (ls : List Digest50) (leaf : Digest50) (w : MmrWitness)
    (hv : mmrVerify HN HB (mmrRoot HB (MmrForest.ofLeaves HN ls)) leaf w = true) :
    PLift (leaf ∈ ls) ⊕ (Dsig.Digest50.Collision HB ⊕ Dsig.Digest50.Collision HN) :=
  let F := MmrForest.ofLeaves HN ls
  have hvv := (mmrVerify_iff HN HB _ leaf w).1 hv
  if hs : (w.size, w.peaks) = (F.size, F.peaks) then
    have hpk : w.peaks = peaksOf HN (buildTrees ls) := by
      rw [(peaksOf_buildTrees HN ls).1]; exact (Prod.mk.inj hs).2
    have hget : (buildTrees ls)[w.rank]?.map (fun p => (p.1, p.2.digest HN)) =
        some (w.path.length, climb HN leaf w.path) := by
      rw [← List.getElem?_map]
      have h2 := hvv.2.2
      rw [hpk] at h2
      exact h2
    match hb : (buildTrees ls)[w.rank]? with
    | none => False.elim (by rw [hb] at hget; cases hget)
    | some (h, t) =>
      have he : h = w.path.length ∧ t.digest HN = climb HN leaf w.path := by
        rw [hb] at hget; simpa using hget
      have hperf : t.Perfect w.path.length :=
        he.1 ▸ (peaksOf_buildTrees HN ls).2.1 (h, t) (List.mem_of_getElem? hb)
      match climb_sound HN leaf w.path t hperf he.2 with
      | .inl m => .inl ⟨((peaksOf_buildTrees HN ls).2.2 leaf).1
          (List.mem_flatMap.2 ⟨(h, t), List.mem_of_getElem? hb, m.down⟩)⟩
      | .inr c => .inr (.inr c)
  else .inr (.inl ⟨_, _, hs, hvv.1⟩)

/-! ## The spine -/

/-- `P.tctAppend`, on the root of `F`, is the MMR append. -/
def TctIsMmr (P : SpineParams) (HN : Digest50 × Digest50 → Digest50)
    (HB : Nat × List Peak → Digest50) (F : MmrForest) : Prop :=
  ∀ cms, P.tctAppend (mmrRoot HB F) cms = mmrRoot HB (F.appendMany HN cms)

/-- **An accepted block appends its surviving commitments to the MMR.** -/
theorem spineStep_tct_mmr {P : SpineParams} {HN : Digest50 × Digest50 → Digest50}
    {HB : Nat × List Peak → Digest50} {F : MmrForest} {s s' : NecessityState} {blk : SpineBlock}
    (hstep : spineStep P s blk = some s') (hroot : s.tctRoot = mmrRoot HB F)
    (hmmr : TctIsMmr P HN HB F) : s'.tctRoot = mmrRoot HB (F.appendMany HN (blockCms blk)) := by
  obtain ⟨_, rfl⟩ := spineStep_some hstep
  show P.tctAppend s.tctRoot (blockCms blk) = _
  rw [hroot, hmmr]

/-- **A note witness crosses an accepted block using only the block's public commitments.** -/
theorem spineStep_extends_note_witness {P : SpineParams} {HN : Digest50 × Digest50 → Digest50}
    {HB : Nat × List Peak → Digest50} {F : MmrForest} {s s' : NecessityState} {blk : SpineBlock}
    (hstep : spineStep P s blk = some s') (hroot : s.tctRoot = mmrRoot HB F)
    (hmmr : TctIsMmr P HN HB F) (leaf : Digest50) (w : MmrWitness) (hf : w.For F)
    (hv : mmrVerify HN HB s.tctRoot leaf w = true) :
    mmrVerify HN HB s'.tctRoot leaf (w.extendMany HN (blockCms blk)) = true ∧
      (w.extendMany HN (blockCms blk)).For (F.appendMany HN (blockCms blk)) := by
  rw [hroot] at hv
  rw [spineStep_tct_mmr hstep hroot hmmr]
  obtain ⟨a, _, b⟩ := mmrAppend_extends_witness_locally HN HB F leaf w hf hv (blockCms blk)
  exact ⟨a, b⟩

/-- Apply blocks in order; `none` at the first refused one. -/
def spineRun (P : SpineParams) : NecessityState → List SpineBlock → Option NecessityState
  | s, [] => some s
  | s, blk :: rest => (spineStep P s blk).bind fun s' => spineRun P s' rest

/-- The public commitments of a run of blocks. -/
def runCms (blks : List SpineBlock) : List Digest50 := blks.flatMap blockCms

/-- The forests of a run from `F`: before the first block and after each. -/
def runForests (HN : Digest50 × Digest50 → Digest50) : MmrForest → List SpineBlock → List MmrForest
  | F, [] => [F]
  | F, blk :: rest => F :: runForests HN (F.appendMany HN (blockCms blk)) rest

theorem mem_runForests_head (HN : Digest50 × Digest50 → Digest50) (F : MmrForest) (blks : List SpineBlock) : F ∈ runForests HN F blks := by
  cases blks <;> exact List.mem_cons_self

/-- **A note witness crosses any run of accepted blocks**, extended by the run's public
commitments, when `tctAppend` is the MMR append on the forests of the run. -/
theorem spineRun_extends_note_witness {P : SpineParams} {HN : Digest50 × Digest50 → Digest50}
    {HB : Nat × List Peak → Digest50} (leaf : Digest50) :
    ∀ (blks : List SpineBlock) (s s' : NecessityState) (F : MmrForest) (w : MmrWitness),
      (∀ G ∈ runForests HN F blks, TctIsMmr P HN HB G) →
      spineRun P s blks = some s' → s.tctRoot = mmrRoot HB F → w.For F →
      mmrVerify HN HB s.tctRoot leaf w = true →
      s'.tctRoot = mmrRoot HB (F.appendMany HN (runCms blks)) ∧
        mmrVerify HN HB s'.tctRoot leaf (w.extendMany HN (runCms blks)) = true
  | [], s, s', F, w, _, hrun, hroot, _, hv => by
    cases hrun
    exact ⟨hroot, hv⟩
  | blk :: rest, s, s', F, w, hmmr, hrun, hroot, hf, hv => by
    have here := hmmr F (mem_runForests_head HN F _)
    simp only [spineRun, Option.bind_eq_some_iff] at hrun
    obtain ⟨s1, h1, hrest⟩ := hrun
    have hr1 := spineStep_tct_mmr h1 hroot here
    obtain ⟨hv1, hf1⟩ := spineStep_extends_note_witness h1 hroot here leaf w hf hv
    obtain ⟨a, b⟩ := spineRun_extends_note_witness leaf rest s1 s'
      (F.appendMany HN (blockCms blk)) (w.extendMany HN (blockCms blk)) (fun G hG => hmmr G (List.mem_cons_of_mem _ hG)) hrest hr1 hf1 hv1
    refine ⟨?_, ?_⟩
    · simp only [a, runCms, List.flatMap_cons, MmrForest.appendMany_append]
    · simp only [runCms, List.flatMap_cons, MmrWitness.extendMany_append]; exact b

/-! ### The append of a node that keeps the peaks -/

/-- The first of the kept forests with the root `r`. -/
def keptAt (HB : Nat × List Peak → Digest50) (kept : List MmrForest) (r : Digest50) : Option MmrForest :=
  kept.find? fun F => mmrRoot HB F == r

/-- `tctAppend` of a node that keeps the forests `kept`: it appends to the one behind the root, and leaves a root that it knows nothing of. -/
def appendFrom (HN : Digest50 × Digest50 → Digest50) (HB : Nat × List Peak → Digest50) (kept : List MmrForest) (r : Digest50)
    (cms : List Digest50) : Digest50 :=
  match keptAt HB kept r with
  | some F => mmrRoot HB (F.appendMany HN cms)
  | none => r

/-- A kept forest is found by its root, or another kept one has that root. -/
theorem keptAt_root (HB : Nat × List Peak → Digest50) {kept : List MmrForest} {F : MmrForest} (h : F ∈ kept) :
    keptAt HB kept (mmrRoot HB F) = some F ∨ ∃ G ∈ kept, G ≠ F ∧ mmrRoot HB G = mmrRoot HB F := by
  cases e : keptAt HB kept (mmrRoot HB F) with
  | none => exact absurd (List.find?_eq_none.1 e F h) (by simp)
  | some G =>
    have root : mmrRoot HB G = mmrRoot HB F := by simpa using List.find?_some e
    by_cases same : G = F
    · exact .inl (by rw [same])
    · exact .inr ⟨G, List.mem_of_find?_eq_some e, same, root⟩

/-- **The append of a node that keeps the forest behind the root is the MMR append.** -/
theorem tctIsMmr_of_kept {P : SpineParams} {HN : Digest50 × Digest50 → Digest50} {HB : Nat × List Peak → Digest50} {kept : List MmrForest}
    {F : MmrForest} (runs : P.tctAppend = appendFrom HN HB kept) (at_ : keptAt HB kept (mmrRoot HB F) = some F) : TctIsMmr P HN HB F := by
  intro cms
  rw [runs]
  simp only [appendFrom, at_]

/-- **A note witness crosses any run of a node that keeps the run's forests**, or two of those forests are different and have one root. -/
theorem kept_run_extends_note_witness {P : SpineParams} {HN : Digest50 × Digest50 → Digest50} {HB : Nat × List Peak → Digest50}
    {blks : List SpineBlock} {F : MmrForest} (runs : P.tctAppend = appendFrom HN HB (runForests HN F blks)) (leaf : Digest50)
    {s s' : NecessityState} {w : MmrWitness} (hrun : spineRun P s blks = some s') (hroot : s.tctRoot = mmrRoot HB F) (hf : w.For F)
    (hv : mmrVerify HN HB s.tctRoot leaf w = true) :
    (s'.tctRoot = mmrRoot HB (F.appendMany HN (runCms blks)) ∧
        mmrVerify HN HB s'.tctRoot leaf (w.extendMany HN (runCms blks)) = true) ∨
      ∃ G ∈ runForests HN F blks, ∃ G' ∈ runForests HN F blks, G ≠ G' ∧ mmrRoot HB G = mmrRoot HB G' := by
  by_cases apart : ∃ G ∈ runForests HN F blks, ∃ G' ∈ runForests HN F blks, G ≠ G' ∧ mmrRoot HB G = mmrRoot HB G'
  · exact .inr apart
  · refine .inl (spineRun_extends_note_witness leaf blks s s' F w (fun G hG => tctIsMmr_of_kept runs ?_) hrun hroot hf hv)
    exact (keptAt_root HB hG).resolve_right fun ⟨G', hG', ne, e⟩ => apart ⟨G', hG', G, hG, ne, e⟩

end PanZk.Layerless.Mmr
