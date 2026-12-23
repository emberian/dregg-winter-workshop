import PanZk.Zkvm.WordCompile
import Dsig.Compiler.WRegionWord
import Dsig.Compiler.RegionDescriptor.WordCompile

/-! # `PanZk.Zkvm.CatenaWord`: Catena kernels as word circuits

`compileWRegion r` is the word circuit of a region of `Dsig.Compiler.WRegion`, the form
`Dsig.Compiler.CatenaLower.lowerCatenaProgToWRegion` gives a Catena kernel: rows over whole 64-bit
words, one for an addition, subtraction, shift or bitwise operation. The circuit has one output more
than `r`; it is `1` exactly on the runs in which no assertion fails, and the verifier pins it.

`compileWRegion_sound`: a satisfying trace with that word at `1` holds the inputs and outputs of a run
of `r`. `compileWRegion_complete`: every run of `r` has such a trace.

`none` for regions with effects, signed comparisons, or a division whose divisor is not a power of two
known when lowering (`Opt.optimize` has made the others shifts and masks).
-/

namespace PanZk.Zkvm.CatenaWord

open PanZk.Zkvm.WordCompile
open Dsig.Compiler.WRegion
open Dsig.Compiler.WRegion.Word (toPan toPan_spec vec)
open Dsig.Compiler.PanCatenaWeld (Region Region.wordBackendOkB Region.wordBackendOkB_iff Region.wordBackendOk_iff_isWord)

set_option autoImplicit false

def compileWRegion (r : WRegion) : Option WordCircuit :=
  (toPan r).bind fun g => if Region.wordBackendOkB g then some (compileWordRegion g) else none

/-- The first `n` words of a trace. -/
def inputsOf (n : Nat) (w : Nat → BitVec 64) : List Word64 := (List.range n).map w

theorem vec_inputsOf (n : Nat) (w : Nat → BitVec 64) : vec (inputsOf n w) n = fun i => (w i.1).toNat := by
  funext i
  simp [vec, inputsOf, i.2]

theorem compileWRegion_sound (r : WRegion) (c : WordCircuit) (h : compileWRegion r = some c)
    (w : Nat → BitVec 64) (hsat : c.Sat w) (hok : w (c.outputOffset + r.outputs.length) = 1#64)
    (st : WExecState) :
    r.eval ((inputsOf r.inputs.length w).map .w64) st true =
      some (((List.range r.outputs.length).map fun j => w (c.outputOffset + j)).map .w64, st) := by
  simp only [compileWRegion, Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq] at h
  obtain ⟨g, hg, hw, rfl⟩ := h
  obtain ⟨_, hout⟩ := word_region_eval g ((Region.wordBackendOk_iff_isWord g).mp ((Region.wordBackendOkB_iff g).mp hw)) w hsat
  have hs := toPan_spec r g hg (inputsOf r.inputs.length w) (by simp [inputsOf]) st
  rw [vec_inputsOf] at hs
  have hlast := hout (Fin.last _)
  have h1 : (w ((compileWordRegion g).outputOffset + (Fin.last r.outputs.length).1)).toNat = 1 := by
    simp only [Fin.val_last, hok]; rfl
  cases he : r.eval ((inputsOf r.inputs.length w).map .w64) st true with
  | none =>
    rw [he] at hs
    rw [h1] at hlast
    exact absurd (hlast.trans hs) (by decide)
  | some p =>
    rw [he] at hs
    obtain ⟨h2, _, us, h3, h4, h5⟩ := hs
    have hus : us = (List.range r.outputs.length).map fun j => w ((compileWordRegion g).outputOffset + j) := by
      apply List.ext_getElem (by simp [h4])
      intro j hj hj'
      have := (hout (Fin.castSucc ⟨j, by omega⟩)).trans (h5 ⟨j, by omega⟩)
      apply BitVec.eq_of_toNat_eq
      simpa [hj] using this.symm
    rw [← hus, ← h2, ← h3]

theorem compileWRegion_complete (r : WRegion) (c : WordCircuit) (h : compileWRegion r = some c)
    (ws : List Word64) (hl : ws.length = r.inputs.length) (st st' : WExecState) (o : List WVal)
    (hr : r.eval (ws.map .w64) st true = some (o, st')) :
    ∃ w : Nat → BitVec 64, inputsOf r.inputs.length w = ws ∧ c.Sat w ∧
      w (c.outputOffset + r.outputs.length) = 1#64 := by
  simp only [compileWRegion, Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq] at h
  obtain ⟨g, hg, hw, rfl⟩ := h
  obtain ⟨w, hin, hsat, hout⟩ := word_region_complete g ((Region.wordBackendOk_iff_isWord g).mp ((Region.wordBackendOkB_iff g).mp hw))
    (fun i => ws.getD i.1 0#64)
  have hs := toPan_spec r g hg ws hl st
  rw [hr] at hs
  refine ⟨w, ?_, hsat, ?_⟩
  · apply List.ext_getElem (by simp [inputsOf, hl])
    intro i hi hi'
    have := hin ⟨i, by simpa [inputsOf] using hi⟩
    simpa [inputsOf, hi'] using this
  · apply BitVec.eq_of_toNat_eq
    exact (hout (Fin.last _)).trans hs.2.1

#assert_std_axioms compileWRegion_sound
#assert_std_axioms compileWRegion_complete

end PanZk.Zkvm.CatenaWord
