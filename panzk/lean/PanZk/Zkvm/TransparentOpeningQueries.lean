-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.TransparentOpeningFoldSteps

/-!
# The queries of an opening, as steps

A query of an opening reads, stage by stage, a fiber of the code and folds it to one value; the value is one of the next stage's fiber, at the place
the query's bits say; the last stage's value is the last polynomial's at the place's point; and each fiber's digest goes up its tree to the stage's
root, a digest the left or the right half of the block above it by a bit of the place.

Where the words are and the constants of the code is data: `LevelAt` for a fold (its constant `g`, where its coins are drawn, and for each pair
after the first the constants of `c + β e`), `AddrAt` for an address word of a block, `NodeAt` for a level of a tree (the bit, the block's halves,
the block's digest, its address), `StageAt`, `QueryAt`. A tree's way up ends at the digests the transcript absorbed for it, one root or the `2^c` of
a canopy, among which the place's top bits choose. `queryStep` is the steps of one query and `QueryOk` what they say, in the values of
`TransparentOpeningFoldSteps`; `queries_accepts`: the program of all queries accepts exactly the streams of which `QueriesOk` holds.

What a tree's digest is of is not said here: a table that holds the blocks and their digests says it. The steps read a block's halves and address,
a fiber's symbols and the digests at the places the data names. The bits of a place are values the steps are given; `TransparentOpeningBits` has
the steps that tie them to the drawn word.
-/

namespace PanZk.Zkvm.TransparentOpeningQueries

open PanZk.Zkvm.TransparentRun PanZk.Zkvm.TransparentVm PanZk.Zkvm.TransparentVmSpec PanZk.Zkvm.TransparentVmSumcheck
open PanZk.Zkvm.TransparentOpeningRounds PanZk.Zkvm.TransparentOpeningWeight PanZk.Zkvm.TransparentOpeningPoints
open PanZk.Zkvm.TransparentOpeningFoldSteps
open Dsig.BinField Dsig.Piop

set_option autoImplicit false

variable {F : ChallengeField} {S : Streams}

/-- A place of the streams: the stream and the word. -/
abbrev At := Nat × Nat

/-! ## A fold's data -/

/-- A fold of a stage: the constant of the step's map, the words of the drawn stream its two coins start at, and for each pair after the first the
constants `(c, e)` of what its factor adds to the first pair's, `c + β e`. -/
structure LevelAt (F : ChallengeField) where
  g : F.E
  a : Nat
  b : Nat
  δ : List (F.E × F.E)

def levelValsOf (S : Streams) (l : LevelAt F) : F.E × F.E × F.E × List F.E :=
  (l.g, extAt S 1 l.a, extAt S 1 l.b, l.δ.map fun ce => ce.1 + ce.2 * extAt S 1 l.b)

def levelRegs (l : LevelAt F) : VM F (F.E × V × V × List V) := do
  let a ← value (.input 1 l.a)
  let b ← value (.input 1 l.b)
  let ds ← l.δ.mapM fun ce => lin ce.1 [(b, ce.2)]
  pure (l.g, a, b, ds)

theorem levelRegs_spec {s : St F} (h : Inv S s) (l : LevelAt F) :
    Spec S s (levelRegs l) True (fun r s' => LevelRel S s' r (levelValsOf S l) ∧ Same s s') := by
  unfold levelRegs
  refine Spec.bindT (value_spec h (op := .input 1 l.a) rfl) ?_
  rintro a s1 hE1 ⟨ha, c1, e1⟩
  refine Spec.bindT (value_spec hE1.inv (op := .input 1 l.b) rfl) ?_
  rintro b s2 hE2 ⟨hb, c2, e2⟩
  refine Spec.bindT (mapM_rel (fun s' (x y : F.E × F.E) => x = y ∧ Holds S s' b (extAt S 1 l.b)) (fun _ _ _ _ _ hE hr => ⟨hr.1, hr.2.mono hE⟩)
    (Holds S) (fun _ _ _ _ _ hE hq => hq.mono hE) (fun ce => lin ce.1 [(b, ce.2)]) (fun ce => ce.1 + ce.2 * extAt S 1 l.b) ?_ l.δ l.δ s2
    hE2.inv (All₂.refl l.δ fun _ _ => ⟨rfl, hb⟩)) ?_
  · rintro ce _ s' h' ⟨rfl, hb'⟩
    refine (lin_spec' h' ce.1 (ts := [(b, ce.2)]) (xs := [extAt S 1 l.b]) (.cons hb' .nil)).conseq Iff.rfl ?_
    rintro v s'' - ⟨hv, c', e'⟩
    exact ⟨hv, c', e'⟩
  rintro ds s3 hE3 ⟨hds, c3, e3⟩
  exact Spec.pure hE3.inv _ ⟨⟨rfl, (ha.mono hE2).mono hE3, hb.mono hE3, hds⟩, by rw [c3, c2, c1], by rw [e3, e2, e1]⟩

/-! ## A block's address -/

/-- An address of a block: the value at a place of the streams is `c + k idx`, `idx` the index of the place's node at level `idx` of the query's
indices (zr past the last). -/
structure AddrAt (F : ChallengeField) where
  at_ : At
  c : F.E
  k : F.E
  idx : Nat

def AddrOk (S : Streams) (iv : List F.E) : List (AddrAt F) → Prop
  | [] => True
  | a :: as => (extAt S a.at_.1 a.at_.2 : F.E) = a.c + a.k * iv.getD a.idx 0 ∧ AddrOk S iv as

def addrSteps (idxs : List V) (zr : V) : List (AddrAt F) → VM F Unit
  | [] => pure ()
  | a :: as => do
    let x ← value (.input a.at_.1 a.at_.2)
    let e ← lin a.c [(idxs.getD a.idx zr, a.k)]
    assertEq x e
    addrSteps idxs zr as

theorem All₂.getD_default {α β : Type} {R : α → β → Prop} {as : List α} {bs : List β} (hr : All₂ R as bs) {a0 : α} {b0 : β} (h0 : R a0 b0)
    (i : Nat) : R (as.getD i a0) (bs.getD i b0) := by
  induction hr generalizing i with
  | nil => exact h0
  | cons h1 _ ih =>
    cases i with
    | zero => exact h1
    | succ i => exact ih i

theorem addrSteps_spec {idxs : List V} {iv : List F.E} {zr : V} : ∀ (as : List (AddrAt F)) (s : St F), Inv S s → HoldsL S s idxs iv →
    Holds S s zr 0 → Spec S s (addrSteps idxs zr as) (AddrOk S iv as) (fun _ s' => Same s s')
  | [], s, h, _, _ => Spec.pure h _ ⟨rfl, rfl⟩
  | a :: as, s, h, hi, hz => by
    refine Spec.bindT (value_spec h (op := .input a.at_.1 a.at_.2) rfl) ?_
    rintro x s1 hE1 ⟨hx, c1, e1⟩
    refine Spec.bindT (lin_spec' hE1.inv a.c (ts := [(idxs.getD a.idx zr, a.k)]) (xs := [iv.getD a.idx 0])
      (.cons ((All₂.getD_default hi hz a.idx).mono hE1) .nil)) ?_
    rintro e s2 hE2 ⟨he, c2, e2⟩
    refine Spec.bind (assertEq_spec hE2.inv (hx.mono hE2) he) ?_
    rintro _ s3 hE3 ⟨c3, e3⟩
    exact (addrSteps_spec as s3 hE3.inv (HoldsL.mono hE3 (HoldsL.mono hE2 (HoldsL.mono hE1 hi))) (((hz.mono hE1).mono hE2).mono hE3)).conseq Iff.rfl
      fun _ _ _ hq => ⟨by rw [hq.1, c3, c2, c1], by rw [hq.2, e3, e2, e1]⟩

/-! ## A tree's levels -/

/-- A level of a tree on a query's way up: where the bit of the place is, the left and the right half of the block the digest below is hashed in,
the block's digest, and the block's address. -/
structure NodeAt (F : ChallengeField) where
  bit : At
  left : List At
  right : List At
  dig : List At
  addr : List (AddrAt F)

/-- The digest at the top of the levels. -/
def pathTop (S : Streams) : List F.E → List (NodeAt F) → List F.E
  | cur, [] => cur
  | _, l :: ls => pathTop S (valsAt F S l.dig) ls

/-- **Each digest on the way up is the half of the block above that its bit names**, and the block's address is its node's. -/
def PathOk (S : Streams) (iv : List F.E) : List F.E → List (NodeAt F) → Prop
  | _, [] => True
  | cur, l :: ls =>
    RouteOk (extAt S l.bit.1 l.bit.2 : F.E) (cur.zip ((valsAt F S l.left).zip (valsAt F S l.right))) ∧ AddrOk S iv l.addr ∧
      PathOk S iv (valsAt F S l.dig) ls

def pathSteps (idxs : List V) (zr : V) : List V → List (NodeAt F) → VM F (List V)
  | cur, [] => pure cur
  | cur, l :: ls => do
    let b ← value (.input l.bit.1 l.bit.2)
    let left ← readL l.left
    let right ← readL l.right
    routeSteps b (cur.zip (left.zip right))
    addrSteps idxs zr l.addr
    let d ← readL l.dig
    pathSteps idxs zr d ls

theorem pathSteps_spec {idxs : List V} {iv : List F.E} {zr : V} : ∀ (ls : List (NodeAt F)) (cur : List V) (cv : List F.E) (s : St F),
    Inv S s → HoldsL S s idxs iv → Holds S s zr 0 → HoldsL S s cur cv →
    Spec S s (pathSteps idxs zr cur ls) (PathOk S iv cv ls) (fun top s' => HoldsL S s' top (pathTop S cv ls) ∧ Same s s')
  | [], _, _, s, h, _, _, hc => Spec.pure h _ ⟨hc, rfl, rfl⟩
  | l :: ls, cur, cv, s, h, hi, hz, hc => by
    refine Spec.bindT (value_spec h (op := .input l.bit.1 l.bit.2) rfl) ?_
    rintro b s1 hE1 ⟨hb, c1, e1⟩
    refine Spec.bindT (readL_spec hE1.inv l.left) ?_
    rintro left s2 hE2 ⟨hl, c2, e2⟩
    refine Spec.bindT (readL_spec hE2.inv l.right) ?_
    rintro right s3 hE3 ⟨hr, c3, e3⟩
    refine Spec.bind (routeSteps_spec _ _ s3 hE3.inv ((hb.mono hE2).mono hE3)
      (All₂.zip (HoldsL.mono hE3 (HoldsL.mono hE2 (HoldsL.mono hE1 hc))) (All₂.zip (HoldsL.mono hE3 hl) hr))) ?_
    rintro _ s4 hE4 ⟨c4, e4⟩
    have hi4 := HoldsL.mono hE4 (HoldsL.mono hE3 (HoldsL.mono hE2 (HoldsL.mono hE1 hi)))
    have hz4 := (((hz.mono hE1).mono hE2).mono hE3).mono hE4
    refine Spec.bind (addrSteps_spec l.addr s4 hE4.inv hi4 hz4) ?_
    rintro _ s4' hE4' ⟨c4', e4'⟩
    refine Spec.bindT (readL_spec hE4'.inv l.dig) ?_
    rintro d s5 hE5 ⟨hd, c5, e5⟩
    exact (pathSteps_spec ls d _ s5 hE5.inv (HoldsL.mono hE5 (HoldsL.mono hE4' hi4)) ((hz4.mono hE4').mono hE5) hd).conseq Iff.rfl
      fun _ _ _ hq => ⟨hq.1, by rw [hq.2.1, c5, c4', c4, c3, c2, c1], by rw [hq.2.2, e5, e4', e4, e3, e2, e1]⟩

/-! ## The digests a tree's way up ends at -/

/-- **The digest at the top is the one of those the transcript absorbed that the bits choose**: for each value of a digest, the candidates'. -/
def CanopyOk (S : Streams) (bv : List F.E) : List F.E → List (List At) → Prop
  | [], _ => True
  | _ :: _, [] => True
  | t :: ts, c :: cs => sumE (muxVals bv (valsAt F S c)) = t ∧ CanopyOk S bv ts cs

def canopySteps (bits : List V) : List V → List (List At) → VM F Unit
  | [], _ => pure ()
  | _ :: _, [] => pure ()
  | t :: ts, c :: cs => do
    let xs ← readL c
    let m ← muxSteps bits xs
    let m0 ← TransparentVm.sum m
    assertEq m0 t
    canopySteps bits ts cs

theorem canopySteps_spec {bits : List V} {bv : List F.E} : ∀ (top : List V) (tv : List F.E) (cs : List (List At)) (s : St F), Inv S s →
    HoldsL S s bits bv → HoldsL S s top tv → Spec S s (canopySteps bits top cs) (CanopyOk S bv tv cs) (fun _ s' => Same s s')
  | [], _, _, s, h, _, ht => by cases ht; exact Spec.pure h _ ⟨rfl, rfl⟩
  | _ :: _, _, [], s, h, _, ht => by cases ht; exact Spec.pure h _ ⟨rfl, rfl⟩
  | t :: ts, _, c :: cs, s, h, hb, ht => by
    cases ht with | cons ht1 ht2 =>
    refine Spec.bindT (readL_spec h c) ?_
    rintro xs s1 hE1 ⟨hxs, c1, e1⟩
    refine Spec.bindT (muxSteps_spec bits xs _ _ s1 hE1.inv (HoldsL.mono hE1 hb) hxs) ?_
    rintro m s2 hE2 ⟨hm, c2, e2⟩
    refine Spec.bindT (sum_spec hE2.inv hm) ?_
    rintro m0 s3 hE3 ⟨hm0, c3, e3⟩
    refine Spec.bind (assertEq_spec hE3.inv hm0 (((ht1.mono hE1).mono hE2).mono hE3)) ?_
    rintro _ s4 hE4 ⟨c4, e4⟩
    exact (canopySteps_spec ts _ cs s4 hE4.inv (HoldsL.mono hE4 (HoldsL.mono hE3 (HoldsL.mono hE2 (HoldsL.mono hE1 hb))))
      (HoldsL.mono hE4 (HoldsL.mono hE3 (HoldsL.mono hE2 (HoldsL.mono hE1 ht2))))).conseq Iff.rfl
      fun _ _ _ hq => ⟨by rw [hq.1, c4, c3, c2, c1], by rw [hq.2, e4, e3, e2, e1]⟩

/-! ## A stage of a query -/

/-- A stage of a query: its folds; the constant, the coefficients and the bits of the first pair's point (the coefficients are of the values the
stage is handed, then of the bits); its fiber's symbols; the bits of the place in its fiber of the value the stage before folds to; its fiber's
digest and address, its tree's levels, and the digests its way up ends at with the bits that choose among them. -/
structure StageAt (F : ChallengeField) where
  levels : List (LevelAt F)
  startC : F.E
  startCoef : List F.E
  startBits : List At
  syms : List At
  mux : List At
  leaf : List At
  leafAddr : List (AddrAt F)
  path : List (NodeAt F)
  canopy : List (List At)
  canopyBits : List At

/-- The point a stage ends at and the row its folds leave, from the values `ys` it is handed. -/
def stageOut (S : Streams) (st : StageAt F) (ys : List F.E) : F.E × List F.E :=
  stageVal (st.levels.map (levelValsOf S)) (comb st.startC (ys ++ valsAt F S st.startBits) st.startCoef) (valsAt F S st.syms)

/-- **The fiber's digest goes up its tree to a digest the transcript absorbed**, and the blocks' addresses are its nodes'. -/
def StageOk (S : Streams) (iv : List F.E) (st : StageAt F) : Prop :=
  AddrOk S iv st.leafAddr ∧ PathOk S iv (valsAt F S st.leaf) st.path ∧
    CanopyOk S (valsAt F S st.canopyBits) (pathTop S (valsAt F S st.leaf) st.path) st.canopy

def stageCore (idxs : List V) (zr : V) (st : StageAt F) (ys : List V) : VM F (V × V) := do
  let bits ← readL st.startBits
  let x ← lin st.startC ((ys ++ bits).zip st.startCoef)
  let lv ← st.levels.mapM levelRegs
  let syms ← readL st.syms
  let r ← stageSteps lv x syms
  let v ← TransparentVm.sum r.2
  addrSteps idxs zr st.leafAddr
  let leaf ← readL st.leaf
  let top ← pathSteps idxs zr leaf st.path
  let cb ← readL st.canopyBits
  canopySteps cb top st.canopy
  pure (v, r.1)

theorem stageCore_spec {s : St F} (h : Inv S s) {idxs : List V} {iv : List F.E} {zr : V} (hi : HoldsL S s idxs iv) (hz : Holds S s zr 0)
    (st : StageAt F) {ys : List V} {yv : List F.E} (hy : HoldsL S s ys yv) :
    Spec S s (stageCore idxs zr st ys) (StageOk S iv st)
      (fun r s' => Holds S s' r.1 (sumE (stageOut S st yv).2) ∧ Holds S s' r.2 (stageOut S st yv).1 ∧ Same s s') := by
  unfold stageCore
  refine Spec.bindT (readL_spec h st.startBits) ?_
  rintro bits s1 hE1 ⟨hbits, c1, e1⟩
  refine Spec.bindT (lin_zip_spec hE1.inv (ys ++ bits) (yv ++ valsAt F S st.startBits) st.startCoef st.startC
    (All₂.append (HoldsL.mono hE1 hy) hbits)) ?_
  rintro x s2 hE2 ⟨hx, c2, e2⟩
  refine Spec.bindT (mapM_rel (fun _ (a b : LevelAt F) => a = b) (fun _ _ _ _ _ _ hr => hr) (LevelRel S) LevelRel.mono levelRegs
    (levelValsOf S) ?_ st.levels st.levels s2 hE2.inv (All₂.refl _ fun _ _ => rfl)) ?_
  · rintro l _ s' h' rfl
    exact levelRegs_spec h' l
  rintro lv s3 hE3 ⟨hlv, c3, e3⟩
  refine Spec.bindT (readL_spec hE3.inv st.syms) ?_
  rintro syms s4 hE4 ⟨hsyms, c4, e4⟩
  refine Spec.bindT (stageSteps_spec lv _ x _ syms _ s4 hE4.inv (All₂.imp (fun _ _ hq => LevelRel.mono _ _ _ _ _ hE4 hq) hlv)
    ((hx.mono hE3).mono hE4) hsyms) ?_
  rintro r s5 hE5 ⟨hr1, hr2, c5, e5⟩
  refine Spec.bindT (sum_spec hE5.inv hr2) ?_
  rintro v s6 hE6 ⟨hv, c6, e6⟩
  have hi6 := HoldsL.mono hE6 (HoldsL.mono hE5 (HoldsL.mono hE4 (HoldsL.mono hE3 (HoldsL.mono hE2 (HoldsL.mono hE1 hi)))))
  have hz6 := (((((hz.mono hE1).mono hE2).mono hE3).mono hE4).mono hE5).mono hE6
  refine Spec.bind (addrSteps_spec st.leafAddr s6 hE6.inv hi6 hz6) ?_
  rintro _ s6' hE6' ⟨c6', e6'⟩
  refine Spec.bindT (readL_spec hE6'.inv st.leaf) ?_
  rintro leaf s7 hE7 ⟨hleaf, c7, e7⟩
  refine Spec.bind (pathSteps_spec st.path leaf _ s7 hE7.inv (HoldsL.mono hE7 (HoldsL.mono hE6' hi6)) ((hz6.mono hE6').mono hE7) hleaf) ?_
  rintro top s8 hE8 ⟨htop, c8, e8⟩
  refine Spec.bindT (readL_spec hE8.inv st.canopyBits) ?_
  rintro cb s9 hE9 ⟨hcb, c9, e9⟩
  refine Spec.bind_T (canopySteps_spec top _ st.canopy s9 hE9.inv hcb (HoldsL.mono hE9 htop)) ?_
  rintro _ s10 hE10 ⟨c10, e10⟩
  exact Spec.pure hE10.inv _ ⟨((((hv.mono hE6').mono hE7).mono hE8).mono hE9).mono hE10,
    ((((((hr1.mono hE6).mono hE6').mono hE7).mono hE8).mono hE9).mono hE10),
    by rw [c10, c9, c8, c7, c6', c6, c5, c4, c3, c2, c1], by rw [e10, e9, e8, e7, e6', e6, e5, e4, e3, e2, e1]⟩

/-- **The value the stage before folds to is the fiber's symbol at its place**, and the fiber's digest goes up its tree. -/
def StageNextOk (S : Streams) (iv : List F.E) (st : StageAt F) (v : F.E) : Prop :=
  sumE (muxVals (valsAt F S st.mux) (valsAt F S st.syms)) = v ∧ StageOk S iv st

def stageNext (idxs : List V) (zr : V) (st : StageAt F) (vy : V × V) : VM F (V × V) := do
  let bits ← readL st.mux
  let syms ← readL st.syms
  let m ← muxSteps bits syms
  let m0 ← TransparentVm.sum m
  assertEq m0 vy.1
  stageCore idxs zr st [vy.2]

theorem stageNext_spec {s : St F} (h : Inv S s) {idxs : List V} {iv : List F.E} {zr : V} (hi : HoldsL S s idxs iv) (hz : Holds S s zr 0)
    (st : StageAt F) {vy : V × V} {v y : F.E} (hv : Holds S s vy.1 v) (hy : Holds S s vy.2 y) :
    Spec S s (stageNext idxs zr st vy) (StageNextOk S iv st v)
      (fun r s' => Holds S s' r.1 (sumE (stageOut S st [y]).2) ∧ Holds S s' r.2 (stageOut S st [y]).1 ∧ Same s s') := by
  unfold stageNext
  refine Spec.bindT (readL_spec h st.mux) ?_
  rintro bits s1 hE1 ⟨hbits, c1, e1⟩
  refine Spec.bindT (readL_spec hE1.inv st.syms) ?_
  rintro syms s2 hE2 ⟨hsyms, c2, e2⟩
  refine Spec.bindT (muxSteps_spec bits syms _ _ s2 hE2.inv (HoldsL.mono hE2 hbits) hsyms) ?_
  rintro m s3 hE3 ⟨hm, c3, e3⟩
  refine Spec.bindT (sum_spec hE3.inv hm) ?_
  rintro m0 s4 hE4 ⟨hm0, c4, e4⟩
  refine Spec.bind (assertEq_spec hE4.inv hm0 ((((hv.mono hE1).mono hE2).mono hE3).mono hE4)) ?_
  rintro _ s5 hE5 ⟨c5, e5⟩
  exact (stageCore_spec hE5.inv (HoldsL.mono hE5 (HoldsL.mono hE4 (HoldsL.mono hE3 (HoldsL.mono hE2 (HoldsL.mono hE1 hi)))))
    (((((hz.mono hE1).mono hE2).mono hE3).mono hE4).mono hE5) st
    (.cons (((((hy.mono hE1).mono hE2).mono hE3).mono hE4).mono hE5) .nil)).conseq Iff.rfl fun _ _ _ hq =>
    ⟨hq.1, hq.2.1, by rw [hq.2.2.1, c5, c4, c3, c2, c1], by rw [hq.2.2.2, e5, e4, e3, e2, e1]⟩

/-! ## A query -/

/-- The value and the point the stages end at, from those `vy` of the stage before them. -/
def stagesOut (S : Streams) : List (StageAt F) → F.E × F.E → F.E × F.E
  | [], vy => vy
  | st :: sts, vy => stagesOut S sts (sumE (stageOut S st [vy.2]).2, (stageOut S st [vy.2]).1)

def StagesOk (S : Streams) (iv : List F.E) : List (StageAt F) → F.E × F.E → Prop
  | [], _ => True
  | st :: sts, vy => StageNextOk S iv st vy.1 ∧ StagesOk S iv sts (sumE (stageOut S st [vy.2]).2, (stageOut S st [vy.2]).1)

def stagesSteps (idxs : List V) (zr : V) : List (StageAt F) → V × V → VM F (V × V)
  | [], vy => pure vy
  | st :: sts, vy => do stagesSteps idxs zr sts (← stageNext idxs zr st vy)

theorem stagesSteps_spec {idxs : List V} {iv : List F.E} {zr : V} : ∀ (sts : List (StageAt F)) (vy : V × V) (v y : F.E) (s : St F),
    Inv S s → HoldsL S s idxs iv → Holds S s zr 0 → Holds S s vy.1 v → Holds S s vy.2 y →
    Spec S s (stagesSteps idxs zr sts vy) (StagesOk S iv sts (v, y))
      (fun r s' => Holds S s' r.1 (stagesOut S sts (v, y)).1 ∧ Holds S s' r.2 (stagesOut S sts (v, y)).2 ∧ Same s s')
  | [], _, _, _, s, h, _, _, hv, hy => Spec.pure h _ ⟨hv, hy, rfl, rfl⟩
  | st :: sts, vy, v, y, s, h, hi, hz, hv, hy => by
    refine Spec.bind (stageNext_spec h hi hz st hv hy) ?_
    rintro r s1 hE1 ⟨hr1, hr2, c1, e1⟩
    exact (stagesSteps_spec sts r _ _ s1 hE1.inv (HoldsL.mono hE1 hi) (hz.mono hE1) hr1 hr2).conseq Iff.rfl fun _ _ _ hq =>
      ⟨hq.1, hq.2.1, hq.2.2.1.trans c1, hq.2.2.2.trans e1⟩

/-- A query: where the bits of its place are, the low one first, and the constant `X` of the indices' chain; its first stage, which is handed
the place's index; the stages after it; and the constants of the steps of the last polynomial's point. -/
structure QueryAt (F : ChallengeField) where
  bits : List At
  xc : F.E
  first : StageAt F
  rest : List (StageAt F)
  gs : List F.E

/-- The indices of a query's nodes. -/
def queryIdx (S : Streams) (q : QueryAt F) : List F.E := chainVals q.xc (valsAt F S q.bits)

/-- The value and the point a query's first stage ends at. -/
def queryFirst (S : Streams) (q : QueryAt F) : F.E × F.E :=
  (sumE (stageOut S q.first [(queryIdx S q).getD 0 0]).2, (stageOut S q.first [(queryIdx S q).getD 0 0]).1)

/-- The value and the point a query's stages end at. -/
def queryOut (S : Streams) (q : QueryAt F) : F.E × F.E := stagesOut S q.rest (queryFirst S q)

/-- **What a query's steps say**: every fiber's digest goes up its tree, every stage's value is the next fiber's symbol at its place, and the
last stage's value is the last polynomial's, of coefficients `cv` and `hv`, at the place's point. -/
def QueryOk (S : Streams) (q : QueryAt F) (cv : List F.E) (hv : F.E) : Prop :=
  StageOk S (queryIdx S q) q.first ∧ StagesOk S (queryIdx S q) q.rest (queryFirst S q) ∧
    finalAt (pointsVal q.gs (queryOut S q).2) cv hv = (queryOut S q).1

def queryStep (q : QueryAt F) (cs : List V) (high : V) : VM F Unit := do
  let z ← const 0
  let bits ← readL q.bits
  let idxs ← chainSteps q.xc bits
  let r0 ← stageCore idxs z q.first [idxs.getD 0 z]
  let r ← stagesSteps idxs z q.rest r0
  finalSteps q.gs cs high r.2 r.1

theorem queryStep_spec {s : St F} (h : Inv S s) (q : QueryAt F) {cs : List V} {cv : List F.E} {high : V} {hv : F.E}
    (hcs : HoldsL S s cs cv) (hh : Holds S s high hv) :
    Spec S s (queryStep q cs high) (QueryOk S q cv hv) (fun _ s' => Same s s') := by
  unfold queryStep
  refine Spec.bindT (const_spec h 0) ?_
  rintro z s1 hE1 ⟨hz, c1, e1⟩
  refine Spec.bindT (readL_spec hE1.inv q.bits) ?_
  rintro bits s1' hE1' ⟨hbits, c1', e1'⟩
  refine Spec.bindT (chainSteps_spec q.xc bits _ s1' hE1'.inv hbits) ?_
  rintro idxs s1'' hE1'' ⟨hidx, c1'', e1''⟩
  have hz' := (hz.mono hE1').mono hE1''
  refine Spec.bind (stageCore_spec hE1''.inv hidx hz' q.first (.cons (All₂.getD_default hidx hz' 0) .nil)) ?_
  rintro r0 s2 hE2 ⟨hr1, hr2, c2, e2⟩
  refine Spec.bind (stagesSteps_spec q.rest r0 _ _ s2 hE2.inv (HoldsL.mono hE2 hidx) (hz'.mono hE2) hr1 hr2) ?_
  rintro r s3 hE3 ⟨hq1, hq2, c3, e3⟩
  exact (finalSteps_spec hE3.inv q.gs (HoldsL.mono hE3 (HoldsL.mono hE2 (HoldsL.mono hE1'' (HoldsL.mono hE1' (HoldsL.mono hE1 hcs)))))
    (((((hh.mono hE1).mono hE1').mono hE1'').mono hE2).mono hE3) hq2 hq1).conseq
    Iff.rfl fun _ _ _ hq => ⟨by rw [hq.1, c3, c2, c1'', c1', c1], by rw [hq.2, e3, e2, e1'', e1', e1]⟩

/-! ## The queries -/

def QueriesOk (S : Streams) (cv : List F.E) (hv : F.E) : List (QueryAt F) → Prop
  | [] => True
  | q :: qs => QueryOk S q cv hv ∧ QueriesOk S cv hv qs

def queriesSteps (cs : List V) (high : V) : List (QueryAt F) → VM F Unit
  | [] => pure ()
  | q :: qs => do
    queryStep q cs high
    queriesSteps cs high qs

theorem queriesSteps_spec {cs : List V} {cv : List F.E} {high : V} {hv : F.E} : ∀ (qs : List (QueryAt F)) (s : St F), Inv S s →
    HoldsL S s cs cv → Holds S s high hv → Spec S s (queriesSteps cs high qs) (QueriesOk S cv hv qs) (fun _ s' => Same s s')
  | [], s, h, _, _ => Spec.pure h _ ⟨rfl, rfl⟩
  | q :: qs, s, h, hcs, hh => by
    refine Spec.bind (queryStep_spec h q hcs hh) ?_
    rintro _ s1 hE1 ⟨c1, e1⟩
    exact (queriesSteps_spec qs s1 hE1.inv (HoldsL.mono hE1 hcs) (hh.mono hE1)).conseq Iff.rfl fun _ _ _ hq =>
      ⟨hq.1.trans c1, hq.2.trans e1⟩

/-- Where the last polynomial's `n` low coefficients are, from absorbed word `low` on; the high one is after them. -/
def coeffsAt (F : ChallengeField) (low n : Nat) : List At := (List.range n).map fun c => (0, low + F.words * c)

/-- The queries of an opening whose last polynomial is absorbed from word `low` on, `n` low coefficients and the high one. -/
def queriesProg (qs : List (QueryAt F)) (low n : Nat) : VM F Unit := do
  let cs ← readL (coeffsAt F low n)
  let high ← value (.input 0 (low + F.words * n))
  queriesSteps cs high qs

/-- **The program accepts exactly the streams of which what the queries' steps say holds.** -/
theorem queries_accepts (qs : List (QueryAt F)) (low n : Nat) (cur : Cursor) (epos : Nat) (S : Streams) :
    accepts ((queriesProg (F := F) qs low n).run { cur, epos }).2.prog S ↔
      QueriesOk S (valsAt F S (coeffsAt F low n)) (extAt S 0 (low + F.words * n)) qs := by
  have h0 : Inv S ({ cur, epos } : St F) := inv_init cur epos
  refine accepts_iff _ cur epos (Spec.bindT (Q := fun _ _ => True) (readL_spec h0 _) ?_).1
  rintro cs s1 hE1 ⟨hcs, c1, e1⟩
  refine Spec.bindT (value_spec hE1.inv (op := .input 0 (low + F.words * n)) rfl) ?_
  rintro high s2 hE2 ⟨hh, c2, e2⟩
  exact (queriesSteps_spec qs s2 hE2.inv (HoldsL.mono hE2 hcs) hh).conseq Iff.rfl fun _ _ _ _ => trivial

#assert_std_axioms levelRegs_spec addrSteps_spec pathSteps_spec canopySteps_spec stageCore_spec stageNext_spec stagesSteps_spec queryStep_spec
  queriesSteps_spec queries_accepts

end PanZk.Zkvm.TransparentOpeningQueries
