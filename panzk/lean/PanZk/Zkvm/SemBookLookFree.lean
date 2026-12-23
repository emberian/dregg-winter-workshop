import PanZk.Zkvm.SemBookWP
import Dsig.Tactics.StdAxioms

/-!
# `PanZk.Zkvm.SemBookLookFree`: anchor checks of books whose regions read no tables by position

`checkBookAnchors` (`SemBookWP`) starts from `chainedRegions book`, which compiles every region.
For a book none of whose source operations is a `look` or `peek`, `chainedRegions_nil_of_noLook`
gives `chainedRegions book = []` from a syntactic scan of the operations, and
`scanRegionOps_nil_lookupSafe` reduces the remaining pointer-link scan to `SOp.noField`. Together
they let a kernel `decide` check the anchors of a large book without compiling it.
-/

namespace PanZk.Zkvm.SemBookLookFree

open PanZk.Zkvm.WordCompile
open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemVmRegionsEmit.SemReg
open PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP

set_option autoImplicit false

/-- An operation that reads no table by position. -/
def sopNoLook : SOp → Bool
  | .look .. | .peek .. => false
  | _ => true

private theorem materialize_effects (l : WordLin) (st : RSt) :
    (materialize l st).2.effects = st.effects := by
  unfold materialize
  split
  · rfl
  · split <;> rfl

private theorem asMask_effects (c : WordLin) (st : RSt) :
    (asMask c st).2.effects = st.effects := by
  unfold asMask
  split
  · rfl
  · split
    · rfl
    · exact materialize_effects c st

private theorem asId_effects (l : WordLin) (st : RSt) :
    (asId l st).2.effects = st.effects := by
  unfold asId
  split
  · rfl
  · exact materialize_effects l st

private theorem matList_effects : ∀ (ls : List WordLin) (st : RSt),
    (matList ls st).2.effects = st.effects
  | [], _ => rfl
  | l :: ls, st => (matList_effects ls _).trans (materialize_effects l st)

private theorem enable_effects (c : WordLin) (st : RSt) :
    (enable c st).2.effects = st.effects := by
  unfold enable
  have h1 := asMask_effects c st
  generalize asMask c st = r1 at h1 ⊢
  obtain ⟨m, s1⟩ := r1
  dsimp only at h1 ⊢
  split
  · exact (materialize_effects _ _).trans h1
  · split <;> exact h1

private theorem stepOp_asLook (st : RSt) (op : SOp) (h : sopNoLook op = true) :
    (stepOp st op).effects.filterMap Effect.asLook = st.effects.filterMap Effect.asLook := by
  cases op
  case look | peek => simp [sopNoLook] at h
  case const | xor | not | or | ltu | isZero | neZero | extLin | extMul | extFromWords | extToWords =>
    rfl
  case and a b =>
    dsimp only [stepOp, opAnd]
    split <;> rfl
  case trap c =>
    simp [stepOp, opTrap, trapState, asMask_effects, materialize_effects]
  case shift a sh =>
    dsimp only [stepOp, opShift]
    cases bareWord? (val st a) with
    | some _ => rfl
    | none => simp [pushVal, materialize_effects]
  case add a b =>
    simp [stepOp, opAdd, pushVal, asId_effects]
  case sub a b =>
    simp [stepOp, opAdd, pushVal, asId_effects]
  case mul a b =>
    simp [stepOp, opMul, pushVal, List.filterMap, Effect.asLook, materialize_effects]
  case bit0 a =>
    simp [stepOp, opBit0, pushVal, asMask_effects]
  case mux m t f =>
    simp [stepOp, opMux, pushVal, asMask_effects]
  case consRead c p =>
    simp [stepOp, opRead, pushVal, List.filterMap, Effect.asLook, materialize_effects, enable_effects]
  case consAlloc c f s =>
    simp [stepOp, opAlloc, pushVal, List.filterMap, Effect.asLook, materialize_effects, enable_effects]
  case hashRead c p =>
    simp [stepOp, opHashRead, pushVal, List.filterMap, Effect.asLook, materialize_effects, enable_effects]
  case hashAlloc c v0 v1 v2 v3 =>
    simp [stepOp, opHashAlloc, pushVal, List.filterMap, Effect.asLook, matList_effects, enable_effects]
  case hash c ins =>
    simp [stepOp, opHash, pushVal, List.filterMap, Effect.asLook, matList_effects, enable_effects]
  case call c k a0 a1 cs adj =>
    simp [stepOp, opCall, pushVal, callState, List.filterMap, Effect.asLook, materialize_effects, matList_effects, enable_effects]
  case callRow0 c src a0 a1 cs =>
    simp [stepOp, opCall, pushVal, callState, List.filterMap, Effect.asLook, materialize_effects, matList_effects, enable_effects]
  case hashAl ins nout =>
    simp [stepOp, opHashAl, List.filterMap, Effect.asLook, matList_effects]
  case tread c key tbl pos n =>
    simp [stepOp, opTread, pushVals, List.filterMap, Effect.asLook, materialize_effects, enable_effects]
  case block c ins =>
    simp [stepOp, opBlock, List.filterMap, Effect.asLook, matList_effects]
  case twistRd p cell c a =>
    simp [stepOp, opTwistRd, pushVal, List.filterMap, Effect.asLook, materialize_effects, enable_effects]
  case twistWr cell v =>
    simp [stepOp, opTwistWr, List.filterMap, Effect.asLook, materialize_effects]
  case reserve n =>
    simp [stepOp]

private theorem stepX_asLook (sb : Nat) (p : RSt × XSt) (op : SOp) (h : sopNoLook op = true) :
    (stepX sb p op).1.effects.filterMap Effect.asLook = p.1.effects.filterMap Effect.asLook := by
  cases op with
  | extLin _ _ => rfl
  | extMul _ _ => simp [stepX, fieldRow, List.filterMap, Effect.asLook]
  | extFromWords _ => rfl
  | extToWords a =>
    dsimp only [stepX]
    cases ELin.bareSlot? (xval p.2 a) with
    | some s => rfl
    | none => simp [fieldRow, List.filterMap, Effect.asLook]
  | _ => exact stepOp_asLook p.1 _ h

private theorem foldl_stepX_asLook (sb : Nat) :
    ∀ (ops : List SOp) (p : RSt × XSt),
      ops.all sopNoLook = true →
      (ops.foldl (stepX sb) p).1.effects.filterMap Effect.asLook = p.1.effects.filterMap Effect.asLook
  | [], _, _ => rfl
  | op :: ops, p, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    rw [List.foldl_cons, foldl_stepX_asLook sb ops _ h.2, stepX_asLook sb p op h.1]

private theorem compile_asLook_nil (src : SemSrc) (h : src.ops.all sopNoLook = true) :
    (compile src).effects.filterMap Effect.asLook = [] := by
  have h1 : (compile src).effects = (materialize (runOps src).status (runOps src)).2.effects.reverse := rfl
  rw [h1, List.filterMap_reverse, materialize_effects]
  unfold runOps run2
  rw [foldl_stepX_asLook src.slotBase src.ops _ h]
  rfl

theorem chainedRegions_nil_of_noLook (b : SemBook)
    (h : b.srcs.all (fun s => s.ops.all sopNoLook) = true) :
    chainedRegions b = [] ∧ peeksChains b = true := by
  have hall : ∀ s ∈ b.srcs, (compile s).effects.filterMap Effect.asLook = [] :=
    fun s hs => compile_asLook_nil s (List.all_eq_true.mp h s hs)
  have hp : peeked b = [] := by
    unfold peeked
    rw [List.flatMap_eq_nil_iff]
    intro s hs; rw [hall s hs]; rfl
  have hs : shiftReaders b = [] := by
    unfold shiftReaders
    rw [List.filterMap_eq_nil_iff]
    intro s hmem; rw [hall s hmem]; rfl
  have hch : chainedRegions b = [] := by unfold chainedRegions; rw [hp, hs]; rfl
  exact ⟨hch, by unfold peeksChains; rw [hch]; rfl⟩


/-- With no chained regions forbidden, the pointer-link scan of a region fails exactly on an
operation outside the field-free fragment. -/
theorem stepStaticOpScan_nil_lookupSafe (st : StaticOpScan) (op : SOp) :
    (stepStaticOpScan [] st op).lookupSafe = (st.lookupSafe && op.noField) := by
  unfold stepStaticOpScan
  cases hf : op.noField
  · simp
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.and_true]
    cases op <;> try rfl
    case call c k a0 a1 cs adj =>
      cases adj
      · simp only [Bool.false_eq_true, ↓reduceIte]
        cases lookupConstNat st.constWires k <;> simp
      · rfl

theorem scanRegionOps_nil_lookupSafe (src : SemSrc) :
    (scanRegionOps [] src).lookupSafe = src.ops.all SOp.noField := by
  unfold scanRegionOps
  suffices h : ∀ (ops : List SOp) (st : StaticOpScan),
      (ops.foldl (stepStaticOpScan []) st).lookupSafe = (st.lookupSafe && ops.all SOp.noField) by
    rw [h]; rfl
  intro ops
  induction ops with
  | nil => intro st; simp
  | cons op ops ih =>
    intro st
    rw [List.foldl_cons, ih, stepStaticOpScan_nil_lookupSafe, List.all_cons, Bool.and_assoc]

/-- The anchor gate of a book whose regions do no positional reads: costs, distinct region ids,
the entry region present, and every operation in the field-free fragment. -/
theorem checkBookAnchors_of_noLook (b : SemBook) (entryId : Nat)
    (hLook : b.srcs.all (fun s => s.ops.all sopNoLook) = true)
    (hRest : (checkBookCosts b && checkUniqueRegionIds b &&
      (b.srcs.any fun s => s.regionId == entryId) &&
      b.srcs.all (fun s => s.ops.all SOp.noField)) = true) :
    checkBookAnchors b entryId = true := by
  obtain ⟨hCh, hPk⟩ := chainedRegions_nil_of_noLook b hLook
  unfold checkBookAnchors
  simp only [hCh, hPk, List.all_nil, Bool.and_true, scanRegionOps_nil_lookupSafe] at hRest ⊢
  exact hRest

end PanZk.Zkvm.SemBookLookFree

#assert_std_axioms
  PanZk.Zkvm.SemBookLookFree.chainedRegions_nil_of_noLook
  PanZk.Zkvm.SemBookLookFree.scanRegionOps_nil_lookupSafe
  PanZk.Zkvm.SemBookLookFree.checkBookAnchors_of_noLook
