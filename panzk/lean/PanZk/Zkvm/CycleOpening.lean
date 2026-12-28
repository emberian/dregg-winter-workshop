-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.CycleLeaves
import Dsig.Sheetpan.RouteSound
import PanZk.Zkvm.CycleVerifiedStep
import Dsig.Spine.BinPcsMerge

/-!
# The query phase of a child's opening, draw by draw

`Slot` is one child slot of a cycle key that authenticates a whole opening:
its segments, and the numbers its registration chose. `Slot.Holds` says that
the six pieces hold there and that the Keccak segment holds permutations.
`draw_opens` is what the table then has for each draw, with `R` the raw word
the transcript drew:

* the fiber of every stage, hashed at the draw's place, opens the stage's one
  root (`BinPcsVerify.rootFromOpening`);
* the same fiber folds, at the transcript's coins, to the stage's fold
  (`BinPcsVerify.foldFiber`);
* the next stage's fiber has that fold at the draw's place, and the read port
  of the final codeword has the last one.

These are the checks of `BinPcsVerify.queryPhase`, which opens all draws of a
tree together, for one draw at a time. The final codeword's value at the read
port is `Dsig.Sheetpan.Successor.address`'s and the lookup's.
-/

namespace PanZk.Zkvm.CycleOpening

open Dsig.Sheetpan Dsig.Sheetpan.Fibers Dsig.Sheetpan.FibersSound
open Dsig.Sheetpan.Leaves (leaves blocks blocksBefore width payload)
open Dsig.Sheetpan.Paths (paths before)
open Dsig.Sheetpan.Route (height)
open Dsig.Spine.BinPcsVerify (rootFromOpening hashLeafGf hashLeafExt foldFiber twBases Bytes)
open PanZk.Zkvm.CyclePaths (Permuted digestAt siblingAt path_root)
open PanZk.Zkvm.CycleLeaves (slot_leaf leaf_base leaf_ext)

set_option autoImplicit false

/-- Piece-local segments. -/
def segs (l : List Seg) : Nat → Seg := fun i => l.getD i fun _ => 0

/-- Whether every Keccak instance of a segment is a permutation. -/
def permutedCheck (w : Seg) (inst : Nat) : Bool :=
  (List.range inst).all fun r => (List.range 25).all fun j => decide ((w (32 * (inst + r) + j)).toBitVec =
    (TransparentDuplex.perm 12 ((List.range 25).map fun i => (w (32 * r + i)).toBitVec)).getD j 0#64)

theorem permuted_of_check {w : Seg} {inst : Nat} (h : permutedCheck w inst = true) : Permuted w inst := by
  simp only [permutedCheck, List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
  exact h

/-- A child slot with a whole opening. -/
structure Slot where
  data : Seg
  route : Seg
  coord : Seg
  fib : Seg
  reads : Seg
  root : Seg
  branches : Seg
  tree : Seg
  /-- The schedule, the draws, the Keccak instances and the first leaf row. -/
  sel : Nat
  draws : Nat
  inst : Nat
  base : Nat
  /-- Words of the transcript's draws, coins and later roots, of the table's
      root and of the first read port. -/
  raw : Nat
  alpha : Nat
  beta : Nat
  inner : Nat
  rootAt : Nat
  port : Nat
  /-- The slot of the coin products, the slot the second fiber is compared
      with, and the variables of two segments. -/
  products : Nat
  out : Nat
  branchVars : Nat
  treeVars : Nat

namespace Slot
variable (t : Slot)

def sched : Sched := .of t.sel
/-- The first row of the last leaf block of stage `st`. -/
def leaf (st : Nat) : Nat := t.base + (blocksBefore t.sched st + (blocks t.sched st - 1)) * t.draws
/-- The first path row. -/
def first : Nat := t.base + blocksBefore t.sched 3 * t.draws

/-- The slot's rows hold. -/
structure Holds : Prop where
  known : t.sel < 2
  fits : t.first + (before t.sched 3 0 + height t.sched 0) * t.draws ≤ t.inst
  routeW : (Route.route.piece [t.draws, t.raw, t.alpha, t.beta, t.inner, t.rootAt, 11, 3, t.port, t.sel]).WordsHold CycleWork.ops
    (segs [t.data, t.route, t.fib, t.reads, t.root])
  routeL : (Route.route.piece [t.draws, t.raw, t.alpha, t.beta, t.inner, t.rootAt, 11, 3, t.port, t.sel]).Linked
    (segs [t.data, t.route, t.fib, t.reads, t.root])
  pointsW : (Fibers.points.piece [t.draws, t.sel]).WordsHold CycleWork.ops fun i => segs [t.route, t.coord] (if i = 0 then 0 else 1)
  pointsF : (Fibers.points.piece [t.draws, t.sel]).Holds CyclePieces.reading fun i => segs [t.route, t.coord] (if i = 0 then 0 else 1)
  foldsF : (Fibers.folds.piece [t.draws, 8, t.products, 3, t.sel]).Holds CyclePieces.reading fun i => segs [t.coord, t.fib] (if i = 0 then 0 else 1)
  selectW : (Fibers.select.piece [t.draws, t.out, t.sel]).WordsHold CycleWork.ops fun i => segs [t.route, t.fib] (if i = 0 then 0 else 1)
  selectF : (Fibers.select.piece [t.draws, t.out, t.sel]).Holds CyclePieces.reading fun i => segs [t.route, t.fib] (if i = 0 then 0 else 1)
  leavesW : ((leaves 3).piece [t.draws, t.inst, t.base, 11, t.sel]).WordsHold CycleWork.ops (segs [t.route, t.fib, t.tree])
  leavesL : ((leaves 3).piece [t.draws, t.inst, t.base, 11, t.sel]).Linked (segs [t.route, t.fib, t.tree])
  leavesX : ((leaves 3).piece [t.draws, t.inst, t.base, 11, t.sel]).Tripled (segs [t.route, t.fib, t.tree])
  pathsW : ((paths 3).piece [t.draws, t.inst, t.first, t.leaf 0, t.leaf 1, t.leaf 2, t.branchVars, t.treeVars, t.sel]).WordsHold
    CycleWork.ops (segs [t.route, t.branches, t.tree])
  pathsL : ((paths 3).piece [t.draws, t.inst, t.first, t.leaf 0, t.leaf 1, t.leaf 2, t.branchVars, t.treeVars, t.sel]).Linked
    (segs [t.route, t.branches, t.tree])
  keccak : Permuted t.tree t.inst

/-- Whether the rows of a slot hold on a concrete table. -/
def check : Bool :=
  (decide (t.sel < 2)) &&
  (decide (t.first + (before t.sched 3 0 + height t.sched 0) * t.draws ≤ t.inst)) &&
  (CycleVerifiedStep.Recording.checked (Route.route.piece [t.draws, t.raw, t.alpha, t.beta, t.inner, t.rootAt, 11, 3, t.port, t.sel]) (segs [t.data, t.route, t.fib, t.reads, t.root]) (fun _ => 0)) &&
  ((Route.route.piece [t.draws, t.raw, t.alpha, t.beta, t.inner, t.rootAt, 11, 3, t.port, t.sel]).checkLinks (segs [t.data, t.route, t.fib, t.reads, t.root])) &&
  (CycleVerifiedStep.Recording.checked (Fibers.points.piece [t.draws, t.sel]) (fun i => segs [t.route, t.coord] (if i = 0 then 0 else 1)) (fun _ => 0)) &&
  ((Fibers.points.piece [t.draws, t.sel]).checkTrace CyclePieces.reading (fun i => segs [t.route, t.coord] (if i = 0 then 0 else 1))) &&
  ((Fibers.folds.piece [t.draws, 8, t.products, 3, t.sel]).checkTrace CyclePieces.reading (fun i => segs [t.coord, t.fib] (if i = 0 then 0 else 1))) &&
  (CycleVerifiedStep.Recording.checked (Fibers.select.piece [t.draws, t.out, t.sel]) (fun i => segs [t.route, t.fib] (if i = 0 then 0 else 1)) (fun _ => 0)) &&
  ((Fibers.select.piece [t.draws, t.out, t.sel]).checkTrace CyclePieces.reading (fun i => segs [t.route, t.fib] (if i = 0 then 0 else 1))) &&
  (CycleVerifiedStep.Recording.checked ((leaves 3).piece [t.draws, t.inst, t.base, 11, t.sel]) (segs [t.route, t.fib, t.tree]) (fun _ => 0)) &&
  (((leaves 3).piece [t.draws, t.inst, t.base, 11, t.sel]).checkLinks (segs [t.route, t.fib, t.tree])) &&
  (((leaves 3).piece [t.draws, t.inst, t.base, 11, t.sel]).checkTriples (segs [t.route, t.fib, t.tree])) &&
  (CycleVerifiedStep.Recording.checked ((paths 3).piece [t.draws, t.inst, t.first, t.leaf 0, t.leaf 1, t.leaf 2, t.branchVars, t.treeVars, t.sel]) (segs [t.route, t.branches, t.tree]) (fun _ => 0)) &&
  (((paths 3).piece [t.draws, t.inst, t.first, t.leaf 0, t.leaf 1, t.leaf 2, t.branchVars, t.treeVars, t.sel]).checkLinks (segs [t.route, t.branches, t.tree])) &&
  (permutedCheck t.tree t.inst)

theorem holds_of_check (h : t.check = true) : t.Holds := by
  simp only [check, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩, h14⟩ := h
  exact {
    known := of_decide_eq_true h0
    fits := of_decide_eq_true h1
    routeW := (CycleVerifiedStep.Recording.checked_sound h2).1
    routeL := Piece.linked_of_check h3
    pointsW := (CycleVerifiedStep.Recording.checked_sound h4).1
    pointsF := Piece.holds_of_check h5
    foldsF := Piece.holds_of_check h6
    selectW := (CycleVerifiedStep.Recording.checked_sound h7).1
    selectF := Piece.holds_of_check h8
    leavesW := (CycleVerifiedStep.Recording.checked_sound h9).1
    leavesL := Piece.linked_of_check h10
    leavesX := Piece.tripled_of_check h11
    pathsW := (CycleVerifiedStep.Recording.checked_sound h12).1
    pathsL := Piece.linked_of_check h13
    keccak := permuted_of_check h14 }

/-- The draw's place in the tree of stage `st`. -/
def place (q st : Nat) : Nat := index t.sched (t.data (t.raw + q)) st
/-- The coins of the transcript, a pair a fold. -/
def coins : Array (E × E) := ((List.range t.sched.steps).map (coinPair t.fib 8)).toArray
/-- The draw's first fiber, as base-field symbols. -/
def baseFiber (q : Nat) : List Dsig.BinField.GF2_64 := (List.range (2 ^ t.sched.depth 0)).map fun i => el (t.fib (q * 2 ^ 11 + i))
/-- The digest of the draw's fiber at its place. -/
def leafDigest (q st : Nat) : Bytes :=
  letI := Dsig.Emit.Duplex.Permutation.keccak
  if st = 0 then hashLeafGf (.turboShake 48) 0 (t.place q 0) (t.baseFiber q)
  else hashLeafExt (.turboShake 48) st (t.place q st) (fiber t.sched t.fib 8 q st)
/-- The siblings that the path rows of draw `q` hold in the tree of stage `st`. -/
def sibs (q st : Nat) : List Bytes :=
  (List.range (height t.sched st)).map fun l => siblingAt t.tree (PathsSound.row t.sched 3 t.draws t.first st l q) (t.place q st) l
/-- The one root of stage `st`: the table's own or the transcript's. -/
def rootDigest (st : Nat) : Bytes :=
  if st = 0 then digestAt t.root t.rootAt else digestAt t.data (t.inner + 8 * (st - 1))

end Slot

attribute [local instance] Dsig.Emit.Duplex.Permutation.keccak

/-- **A draw of a child's opening.** -/
theorem draw_opens (t : Slot) (h : t.Holds) (q : Nat) (hq : q < t.draws) :
    (∀ st, st < 3 → rootFromOpening (.turboShake 48) st (height t.sched st)
        [(t.place q st, t.leafDigest q st)] (t.sibs q st) = some (t.rootDigest st)) ∧
    (∀ st, st < 3 → slotOf t.fib 8 q (foldAt st) =
      foldFiber (twBases t.sched.dom (t.sched.steps + 1)) t.coins (t.place q st) (t.sched.depth st) (t.sched.start st)
        (fiber t.sched t.fib 8 q st)) ∧
    (fiber t.sched t.fib 8 q 1).getD (t.place q 0 % 2 ^ t.sched.depth 1) 0 = slotOf t.fib 8 q t.out ∧
    (fiber t.sched t.fib 8 q 2).getD (t.place q 1 % 2 ^ t.sched.depth 2) 0 = slotOf t.fib 8 q (foldAt 1) ∧
    ∀ j, j < 5 → t.reads (t.port + q * 8 + j) = t.fib (8 * foldAt 2 + q * 2 ^ 11 + j) := by
  have hg := good_of t.sel h.known
  have R := RouteSound.route_sound CycleFibers.shifts hg h.known rfl h.routeW h.routeL
  have raw : t.route (q * 32) = t.data (t.raw + q) := R.raw q hq
  have place : ∀ st, st < 3 → (t.route (q * 32 + (1 + st))).toNat = t.place q st := fun st hst => by
    have := R.place q hq st hst hst
    have : (t.route (q * 32 + (1 + st))).toNat = index t.sched (t.route (q * 32)) st := this
    rw [this, raw]; rfl
  have facts : ∀ st, st < 3 → t.sched.dom - t.sched.k0 ≤ 20 + 0 ∧ height t.sched st + (t.sched.start (st + 1) - t.sched.k0) = t.sched.dom - t.sched.k0 := by
    have := h.known
    simp only [Slot.sched]
    rcases show t.sel = 0 ∨ t.sel = 1 by omega with e | e <;> rw [e] <;> decide
  have small : ∀ st, st < 3 → t.place q st < 2 ^ height t.sched st := fun st hst => by
    obtain ⟨-, f⟩ := facts st hst
    simp only [Slot.place, index]
    refine Nat.div_lt_of_lt_mul ?_
    rw [← Nat.pow_add, show t.sched.start (st + 1) - t.sched.k0 + height t.sched st = t.sched.dom - t.sched.k0 by omega]
    exact Nat.mod_lt _ (Nat.two_pow_pos _)
  have folds := opened_folds (seg := segs [t.route, t.coord, t.fib]) CycleFibers.shifts 0 1 2 h.known
    (by have e : (fun i => segs [t.route, t.coord, t.fib] (if i = 0 then 0 else 1)) = fun i => segs [t.route, t.coord] (if i = 0 then 0 else 1) := by
          funext i; split <;> rfl
        rw [e]; exact h.pointsW)
    (by have e : (fun i => segs [t.route, t.coord, t.fib] (if i = 0 then 0 else 1)) = fun i => segs [t.route, t.coord] (if i = 0 then 0 else 1) := by
          funext i; split <;> rfl
        rw [e]; exact h.pointsF)
    (by have e : (fun i => segs [t.route, t.coord, t.fib] (if i = 0 then 1 else 2)) = fun i => segs [t.coord, t.fib] (if i = 0 then 0 else 1) := by
          funext i; split <;> rfl
        rw [e]; exact h.foldsF)
    (by have e : (fun i => segs [t.route, t.coord, t.fib] (if i = 0 then 0 else 2)) = fun i => segs [t.route, t.fib] (if i = 0 then 0 else 1) := by
          funext i; split <;> rfl
        rw [e]; exact h.selectW)
    (by have e : (fun i => segs [t.route, t.coord, t.fib] (if i = 0 then 0 else 2)) = fun i => segs [t.route, t.fib] (if i = 0 then 0 else 1) := by
          funext i; split <;> rfl
        rw [e]; exact h.selectF)
    q hq (fun st hst => R.place q hq st (by omega) (by omega))
  have idx : ∀ st, index t.sched (t.route (q * 32)) st = t.place q st := fun st => by rw [raw]; rfl
  obtain ⟨f1, f2, f3⟩ := folds
  refine ⟨fun st hst => ?_, fun st hst => ?_, ?_, ?_, fun j hj => R.last (by decide) q hq j hj⟩
  · have hpl : (t.route (q * 32 + (1 + st))).toNat < 2 ^ height t.sched st := by rw [place st hst]; exact small st hst
    have h20 : (2 : Nat) ^ height t.sched st ≤ 2 ^ 56 := Nat.pow_le_pow_right (by decide) (by have := facts st hst; omega)
    have hadj : [t.leaf 0, t.leaf 1, t.leaf 2].getD (3 - 1) 0 + t.draws = t.first := by
      have : blocksBefore t.sched 3 = blocksBefore t.sched 2 + (blocks t.sched 2 - 1) + 1 := by
        have := h.known
        simp only [Slot.sched]
        rcases show t.sel = 0 ∨ t.sel = 1 by omega with e | e <;> rw [e] <;> decide
      show t.leaf 2 + t.draws = t.first
      simp only [Slot.leaf, Slot.first, this]
      rw [Nat.add_mul _ 1]; omega
    have path := path_root (.inr rfl) h.known h.pathsW h.pathsL hadj h.keccak h.fits q hq st hst hpl
    have leaf := slot_leaf (.inr rfl) h.known h.leavesW h.leavesL h.leavesX h.keccak
      (Nat.le_trans (Nat.le_add_right _ _) h.fits) q hq st hst (Nat.lt_of_lt_of_le hpl h20)
    have rowEq : [t.leaf 0, t.leaf 1, t.leaf 2].getD st 0 + q = LeavesSound.row t.sched t.draws t.base st (blocks t.sched st - 1) q := by
      rcases show st = 0 ∨ st = 1 ∨ st = 2 by omega with rfl | rfl | rfl <;> rfl
    have dig : t.leafDigest q st = digestAt t.tree (32 * (t.inst + ([t.leaf 0, t.leaf 1, t.leaf 2].getD st 0 + q))) := by
      rw [rowEq]
      refine Eq.trans ?_ leaf.symm
      show _ = Dsig.Spine.BinPcsVerify.hashLeaf (.turboShake 48) st (t.route (q * 32 + (1 + st))).toNat _
      rw [place st hst]
      by_cases h0 : st = 0
      · subst h0
        simp only [Slot.leafDigest, ite_true]
        exact (leaf_base (s := t.sched) (F := t.fib) (stride := 11) (q := q) _).symm
      · simp only [Slot.leafDigest, h0, ite_false]
        exact (leaf_ext (s := t.sched) (F := t.fib) (q := q) _ h0).symm
    have rt : t.rootDigest st = digestAt t.route (q * 32 + (4 + 6 * st)) := by
      by_cases h0 : st = 0
      · simp only [Slot.rootDigest, h0, ite_true]
        refine TransparentOpeningClimb.digW_congr 6 _ _ fun j hj => ?_
        have := R.root q hq 0 (by decide) (by decide) j hj
        have : t.route (q * 32 + (4 + 6 * 0) + j) = t.root (t.rootAt + j) := this
        rw [this]
      · simp only [Slot.rootDigest, h0, ite_false]
        refine TransparentOpeningClimb.digW_congr 6 _ _ fun j hj => ?_
        have := R.root q hq st hst hst j hj
        rw [if_neg h0] at this
        have : t.route (q * 32 + (4 + 6 * st) + j) = t.data (t.inner + 8 * (st - 1) + j) := this
        rw [this]
    have path : rootFromOpening (.turboShake 48) st (height t.sched st)
        [((t.route (q * 32 + (1 + st))).toNat, digestAt t.tree (32 * (t.inst + ([t.leaf 0, t.leaf 1, t.leaf 2].getD st 0 + q))))]
        ((List.range (height t.sched st)).map fun l =>
          siblingAt t.tree (PathsSound.row t.sched 3 t.draws t.first st l q) (t.route (q * 32 + (1 + st))).toNat l) =
      some (digestAt t.route (q * 32 + (4 + 6 * st))) := path
    rw [place st hst, ← dig, ← rt] at path
    exact path
  · have := f1 st hst
    rw [← idx st]; exact this
  · rw [← idx 0]; exact f2
  · rw [← idx 1]; exact f3

/-- **The distinct leaves of a stage open at once.** Any nonempty strictly
    increasing set of the draws' `(place, leaf digest)` pairs in stage `st` has a
    merged opening (`BinPcsVerify.rootFromOpening`, what `queryPhase` checks)
    that reaches the stage's root, or `hashNode` has a same-address collision
    among the nodes of the draws' paths that the table holds. -/
theorem stage_opens (t : Slot) (h : t.Holds) (st : Nat) (hst : st < 3) (L : List (Nat × Bytes)) (hne : L ≠ [])
    (hinc : Dsig.Spine.BinPcsVerify.increasing (L.map (·.1)) = true)
    (hL : ∀ p ∈ L, ∃ q, q < t.draws ∧ (t.place q st, t.leafDigest q st) = p) :
    (∃ sibs, rootFromOpening (.turboShake 48) st (height t.sched st) L sibs = some (t.rootDigest st)) ∨
      Dsig.Spine.BinPcsPaths.CollisionAmong (.turboShake 48) st ((List.range t.draws).flatMap fun q =>
        (Dsig.Spine.BinPcsPaths.openingTree (height t.sched st) [(t.place q st, t.leafDigest q st)] (t.sibs q st)).nodes
          (.turboShake 48) st (height t.sched st) 0) := by
  have h64 : height t.sched st < 64 := by
    have := h.known
    simp only [Slot.sched]
    rcases show t.sel = 0 ∨ t.sel = 1 by omega with e | e <;> rw [e] <;>
      rcases show st = 0 ∨ st = 1 ∨ st = 2 by omega with rfl | rfl | rfl <;> decide
  have m := Dsig.Spine.BinPcsMerge.draws_merge st (height t.sched st) h64 (t.rootDigest st)
    ((List.range t.draws).map fun q => (t.place q st, t.leafDigest q st, t.sibs q st))
    (fun x hx => by
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hx
      exact (draw_opens t h q (List.mem_range.1 hq)).1 st hst)
    L hne hinc (fun p hp => by
      obtain ⟨q, hq, e⟩ := hL p hp
      exact ⟨_, List.mem_map.2 ⟨q, List.mem_range.2 hq, rfl⟩, e⟩)
  rwa [List.flatMap_map] at m

#assert_std_axioms Slot.holds_of_check draw_opens stage_opens

end PanZk.Zkvm.CycleOpening
