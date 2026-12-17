import PanZk.Zkvm.TransparentOpeningSig

/-! # The opening's field half: the ring-switching weight `W` from its regions' runs

`BinPcsVerify.wEvalOf` of one claim of weight one is `frobEval` of the Frobenius coefficients
`c_i = tT (i mod 5) · sT (i mod 64)` (`BinPcsVerifyEval.cAt_eq`, `frobEval_eq`). Two regions check
the advice cell the sum-check's end reads as `W`: the Frobenius region (`SemVmQueryPhase.frobSrc`,
its body `frobProg`) computes the tables `sT α a`, `a < 64`, and `tT α b`, `b < 5`, from the coin
`alpha` and traps unless the advice tables hold them (`tri_frobProg`); the weight region
(`wSrc`) sums the 320 terms, eight per lane. -/

namespace PanZk.Zkvm.TransparentOpeningW

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SpTri
open PanZk.Zkvm.SemVmQueryPhase
open PanZk.Zkvm.TransparentRun (heapStream)
open PanZk.Zkvm.TransparentOpeningSound (extW advVal)
open Dsig.BinField (BinExt320 GF2_64 npow npow_add)
open Dsig.Piop (CommRingOps LawfulCommRing)
open PanZk.Zkvm.TransparentReplay (cellWord)
open PanZk.Zkvm.BinExtRecursion (frob)
open Dsig.Crypto.RingSwitchSubfield (ofLimb0 rsum)
open Dsig.Spine.BinPcsVerify (esum dualBasis dualYFrob sqIterG)
open Dsig.Spine.BinPcsVerifyEval (sT tT F32e Yp esum_foldl esum_map_range esum_flatMap_range
  esum_filterMap_range sqIterG_eq rsum_congr' rsum_mul')
open PanZk.Zkvm.TransparentOpeningField (tri_extAdd tri_addC tri_streamExt1 tri_pure_bind getD_mem mono_ext
  tri_valBad tri_orAll_all addC_grows valBad_grows)

set_option autoImplicit false

/-! ## Linear combinations as sums -/

/-- A linear combination is its constant plus the sum of its terms. -/
theorem linVal_esum (x : Nat → BinExt320) (c : BinExt320) (ts : List (Nat × Nat × BinExt320)) :
    linVal x c ts = CommRingOps.add c (esum (ts.map fun t => CommRingOps.mul t.2.2 (frob t.2.1 (x t.1)))) := by
  rw [← esum_foldl, List.foldl_map]
  rfl

theorem gfE_eq (c : GF2_64) : gfE c = ofLimb0 c := by
  apply Subtype.ext
  show [GF2_64.ofNat c.val, GF2_64.ofNat 0, GF2_64.ofNat 0, GF2_64.ofNat 0, GF2_64.ofNat 0] =
    [c, CommRingOps.zero, CommRingOps.zero, CommRingOps.zero, CommRingOps.zero]
  have h : GF2_64.ofNat c.val = c := GF2_64.ext (Nat.mod_eq_of_lt c.isLt)
  rw [h]
  rfl

theorem y_eq : BinExt320.ofWords 0 1 0 0 0 = BinExt320.Y := by
  have h : BinExt320.ofWords 0 1 0 0 0 = Yp 1 :=
    Subtype.ext (by rw [Dsig.Spine.BinPcsVerifyEval.Yp_val.2.1]; rfl)
  rw [h]
  exact LawfulCommRing.mul_one _

/-- The program's table `sTab a`: `Σ_u d_u^(2^a) α^u`, as `sT`. -/
theorem sTab_val (x : Nat → BinExt320) (pows : List Nat) (α : BinExt320) (a : Nat)
    (hp : ∀ u < 64, x (pows.getD u 0) = npow α u) :
    linVal x 0 ((List.range 64).map fun u =>
      (pows.getD u 0, 0, gfE (sqIterG a (dualBasis.getD u (GF2_64.ofNat 0))))) = sT α a := by
  rw [linVal_esum, List.map_map, esum_map_range]
  show CommRingOps.add CommRingOps.zero _ = _
  rw [LawfulCommRing.zero_add]
  refine rsum_congr' 64 fun u hu => ?_
  show CommRingOps.mul (gfE _) (x (pows.getD u 0)) = _
  rw [hp u hu, gfE_eq, sqIterG_eq]
  rfl

/-- The program's table `tTab b`: `Σ_v Σ_{d ∈ mask_v} Y^d α^(64 v)`, as `tT`. -/
theorem tTab_val (x : Nat → BinExt320) (pow64 : List Nat) (α : BinExt320) (b : Nat)
    (hp : ∀ v < 5, x (pow64.getD v 0) = npow α (64 * v)) :
    linVal x 0 ((List.range 5).flatMap fun v => (List.range 5).filterMap fun d =>
      if ((dualYFrob b).getD v 0).testBit d then some (pow64.getD v 0, 0, BinExt320.ofWords 0 1 0 0 0 ^ d)
      else none) = tT α b := by
  rw [linVal_esum, List.map_flatMap, esum_flatMap_range]
  show CommRingOps.add CommRingOps.zero _ = _
  rw [LawfulCommRing.zero_add]
  refine rsum_congr' 5 fun v hv => ?_
  rw [List.map_filterMap]
  have e : ∀ d, Option.map (fun t : Nat × Nat × BinExt320 => CommRingOps.mul t.2.2 (frob t.2.1 (x t.1)))
      (if ((dualYFrob b).getD v 0).testBit d then some (pow64.getD v 0, 0, BinExt320.ofWords 0 1 0 0 0 ^ d)
        else none) =
      if ((dualYFrob b).getD v 0).testBit d then some (CommRingOps.mul (Yp d) (npow α (64 * v))) else none := by
    intro d
    split
    · show some (CommRingOps.mul (BinExt320.ofWords 0 1 0 0 0 ^ d) (x (pow64.getD v 0))) = _
      rw [hp v hv, y_eq]
      rfl
    · rfl
  simp only [e]
  rw [esum_filterMap_range, F32e, LawfulCommRing.mul_comm, ← rsum_mul']
  refine rsum_congr' 5 fun d _ => ?_
  split
  · exact LawfulCommRing.mul_comm _ _
  · exact (LawfulCommRing.mul_zero _).symm

#assert_std_axioms linVal_esum gfE_eq y_eq sTab_val tTab_val

end PanZk.Zkvm.TransparentOpeningW
