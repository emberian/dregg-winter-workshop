import PanZk.ZkLean.ZkLeanTables

/-!
# `PanZk.ZkLean.ZkLeanRegionsLookup`: the table reads of `zkLeanSemBook` (`R_12`, `R_13`, `R_16`)

What a run of each region that ends with `status = 0` establishes, over any record predicate
`CallOk` its calls satisfy:

* `R_12` (`open_entry`) returns the pointer of the slot it was asked for, and the slot is below the
  table's count, so `R_4` certified it;
* `R_13` (`get_premise`) returns a fact record of strictly smaller rank than its caller's: either
  the result of a fact region it called, or the certified slot its header names. A context or a
  recursor-schema record is only ever returned from a slot, and carries that slot's index;
* `R_16` (`check_lvl_list_eq`) relates two level lists cell by cell.
-/

namespace PanZk.ZkLean.SemVmBookSound

open PanZk.Zkvm.WordCompile
open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemVmRegionsEmit.SemReg
open PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP
open PanZk.ZkLean.SemVmBook

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

/-- What `R_12` returns. -/
def OpenEntrySpec (mem : Heap) (a0 b ret : BitVec 64) : Prop :=
  ret.getLsbD 0 = false ∧
  (hi32 a0 = 0#64 → (lo32 a0).toNat < nExpr mem b ∧ ret = exprPtr mem b (lo32 a0)) ∧
  (hi32 a0 ≠ 0#64 → (lo32 a0).toNat < nLvl mem b ∧ ret = lvlPtr mem b (lo32 a0))

theorem zlOpenEntrySrc_eval_sound
    (mem : Heap) (sponge : SpongeRel) (CallOk : SRec → Prop)
    (a0 b fuelIn : BitVec 64) (rs : List Reply)
    (hok : (evalSrc zlOpenEntrySrc a0 b fuelIn [] rs).status = 0#64)
    (hlog : ∀ qr ∈ (evalSrc zlOpenEntrySrc a0 b fuelIn [] rs).log, EnvLogOk mem sponge CallOk qr) :
    OpenEntrySpec mem a0 b (evalSrc zlOpenEntrySrc a0 b fuelIn [] rs).ret := by
  apply evalSrc_of_opsBWP0 zlOpenEntrySrc (by decide +kernel) mem sponge CallOk a0 b fuelIn rs
    (fun ret => OpenEntrySpec mem a0 b ret) ?_ hok hlog
  sop_bvcgen (kernel)
  sop_norm_traps
  sop_prune_wires
  zl_words
  refine ⟨hn2, fun h => ?_, fun h => ?_⟩
  · have h : a0 >>> 32 = 0#64 := h
    zl_fire [h] at hn1 ⊢
    exact hn1
  · have h : ¬ a0 >>> 32 = 0#64 := h
    zl_fire [h] at hn1 ⊢
    exact hn1

/-- What `R_13` returns for the premise request at `spec`, with `a1 = bundle | rank << 32`. -/
def PremiseSpec (mem : Heap) (CallOk : SRec → Prop) (spec a1 ret : BitVec 64) : Prop :=
  let b := lo32 a1
  let target := (mem spec).1 >>> 8
  let r := readHash4 mem ret
  (factRank r).toNat < (hi32 a1).toNat ∧
  ((FactRegion target ∧ Called CallOk target (mem spec).2 b ret ∧ factCls r ≠ 2#64 ∧ factCls r ≠ 6#64) ∨
   (target.toNat < nCut mem b ∧ ret = cutPtr mem b target ∧ ret.getLsbD 0 = false ∧
     (factCls r = 2#64 → factC r = target) ∧ (factCls r = 6#64 → factG r = target)))

theorem zlGetPremiseSrc_eval_sound
    (mem : Heap) (sponge : SpongeRel) (CallOk : SRec → Prop)
    (spec a1 fuelIn : BitVec 64) (rs : List Reply)
    (hok : (evalSrc zlGetPremiseSrc spec a1 fuelIn [] rs).status = 0#64)
    (hlog : ∀ qr ∈ (evalSrc zlGetPremiseSrc spec a1 fuelIn [] rs).log, EnvLogOk mem sponge CallOk qr) :
    PremiseSpec mem CallOk spec a1 (evalSrc zlGetPremiseSrc spec a1 fuelIn [] rs).ret := by
  apply evalSrc_of_opsBWP0 zlGetPremiseSrc (by decide +kernel) mem sponge CallOk spec a1 fuelIn rs
    (fun ret => PremiseSpec mem CallOk spec a1 ret) ?_ hok hlog
  sop_bvcgen (kernel)
  sop_norm_traps
  sop_prune_wires
  zl_words
  by_cases h1 : (mem spec).1 &&& 255#64 = 1#64
  · have h0 : ¬ (mem spec).1 &&& 255#64 = 0#64 := by rw [h1]; decide
    zl_fire [h1] at hn5 hn6 hn8 hn10 hn11 ⊢
    exact ⟨hn11, Or.inr ⟨hn5, rfl, hn6, hn8, hn10⟩⟩
  · have h0 : (mem spec).1 &&& 255#64 = 0#64 := hn1.resolve_right h1
    zl_fire [h0] at hn2 he3 hn7 hn9 hn11 ⊢
    refine ⟨hn11, Or.inl ⟨?_, ⟨_, _, he3⟩, hn7, hn9⟩⟩
    rcases hn2 with ((h | h) | h | h) | h <;> simp [FactRegion, h]

/-- What `R_16` establishes of two level-list handles `a0 = uL | uR << 32`: they are one handle, or
two cells of the same kind whose heads have the same closed value and whose tails are related. -/
def LvlListEqSpec (mem : Heap) (CallOk : SRec → Prop) (a0 b : BitVec 64) : Prop :=
  lo32 a0 = hi32 a0 ∨
  ∃ pL pR, Called CallOk 12#64 (lvlArg (lo32 a0)) b pL ∧ Called CallOk 12#64 (lvlArg (hi32 a0)) b pR ∧
    (mem pL).1 &&& 0xFF#64 = (mem pR).1 &&& 0xFF#64 ∧
    ((mem pL).1 &&& 0xFF#64 = 5#64 ∨
     ((mem pL).1 &&& 0xFF#64 = 6#64 ∧
      let kL := (mem (pL ^^^ 1#64)).1
      let kR := (mem (pR ^^^ 1#64)).1
      (lo32 kL = lo32 kR ∨
        ∃ hL hR, Called CallOk 12#64 (lvlArg (lo32 kL)) b hL ∧ Called CallOk 12#64 (lvlArg (lo32 kR)) b hR ∧
          ((mem hL).1 >>> 8) &&& 1#64 = 0#64 ∧ ((mem hR).1 >>> 8) &&& 1#64 = 0#64 ∧
          (mem hL).1 >>> 16 = (mem hR).1 >>> 16) ∧
      (hi32 kL = hi32 kR ∨ ∃ r, Called CallOk 16#64 (packW (hi32 kL) (hi32 kR)) b r)))

theorem zlCheckLvlListEqSrc_eval_sound
    (mem : Heap) (sponge : SpongeRel) (CallOk : SRec → Prop)
    (a0 b fuelIn : BitVec 64) (rs : List Reply)
    (hok : (evalSrc zlCheckLvlListEqSrc a0 b fuelIn [] rs).status = 0#64)
    (hlog : ∀ qr ∈ (evalSrc zlCheckLvlListEqSrc a0 b fuelIn [] rs).log, EnvLogOk mem sponge CallOk qr) :
    LvlListEqSpec mem CallOk a0 b := by
  apply evalSrc_of_opsBWP0 zlCheckLvlListEqSrc (by decide +kernel) mem sponge CallOk a0 b fuelIn rs
    (fun _ => LvlListEqSpec mem CallOk a0 b) ?_ hok hlog
  sop_bvcgen (kernel)
  sop_norm_traps
  sop_prune_wires
  zl_words
  by_cases hD : lo32 a0 = hi32 a0
  · exact Or.inl hD
  · refine Or.inr ?_
    have hD' : ¬ a0 &&& 4294967295#64 = a0 >>> 32 := hD
    zl_fire [hD'] at he1 he3 hn5 hn6 he7 he9 hn11 hn12 hn13 he14
    refine ⟨v15, v17, ⟨_, _, he1⟩, ⟨_, _, he3⟩, hn5, hn6.imp_right fun h6 => ⟨h6, ?_, ?_⟩⟩
    · by_cases hH : (mem (v15 ^^^ 1#64)).1 &&& 4294967295#64 = (mem (v17 ^^^ 1#64)).1 &&& 4294967295#64
      · exact Or.inl hH
      · zl_fire [h6, hH] at he7 he9 hn11 hn12 hn13
        exact Or.inr ⟨v52, v54, ⟨_, _, he7⟩, ⟨_, _, he9⟩, hn11, hn12, hn13⟩
    · by_cases hT : (mem (v15 ^^^ 1#64)).1 >>> 32 = (mem (v17 ^^^ 1#64)).1 >>> 32
      · exact Or.inl hT
      · zl_fire [h6, hT] at he14
        exact Or.inr ⟨v82, _, _, he14⟩

end PanZk.ZkLean.SemVmBookSound

#assert_std_axioms
  PanZk.ZkLean.SemVmBookSound.zlOpenEntrySrc_eval_sound
  PanZk.ZkLean.SemVmBookSound.zlGetPremiseSrc_eval_sound
  PanZk.ZkLean.SemVmBookSound.zlCheckLvlListEqSrc_eval_sound
