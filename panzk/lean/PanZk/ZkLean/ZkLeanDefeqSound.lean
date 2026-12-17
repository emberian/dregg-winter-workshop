import PanZk.ZkLean.SemVmBookSoundBase

/-!
# `PanZk.ZkLean.ZkLeanDefeqSound`: `R_11` (`zlCheckBindIotaSrc`) Soundness & `[C-03, C-06, M-01]` Teeth
-/

namespace PanZk.ZkLean.SemVmBookSound

open PanZk.Zkvm.WordCompile
open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemVmRegionsEmit.SemReg
open PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP
open PanZk.ZkLean
open PanZk.ZkLean.SemVmBook

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

private theorem toNat_le_of_eq_bv {x c : BitVec 64} {bound : Nat}
    (hx : x = c) (hc : c.toNat ≤ bound) : x.toNat ≤ bound := by
  rw [hx]; exact hc

/-- Bit `0` of a SemVM mask word, in the `getElem` form the condition hypotheses carry. -/
theorem maskOf_getElem_zero (b : Bool) : (maskOf b)[0] = b := by cases b <;> rfl

def ValidBindIotaStep (mem : Heap) (advPtr bundlePtr ret : BitVec 64) (CallOk : SRec → Prop) : Prop :=
  let (hdr, fw0, fw1, fw2) := readHash4 mem advPtr
  let (fw3, p1Spec, p2Spec, _) := readHash4 mem (advPtr + 2#64)
  let (p4Spec, p5Spec, _, _) := readHash4 mem (advPtr + 4#64)
  let (_, _, p6Spec, p7Spec) := readHash4 mem (advPtr + 6#64)
  let sub := (hdr &&& 0xFF#64).toNat
  let cls := fw0 &&& 0xFF#64
  let myRank := fw0 >>> 32
  let g := fw1 &&& 0xFFFFFFFF#64
  let lhs := fw2 &&& 0xFFFFFFFF#64
  let rhs := fw2 >>> 32
  let premArg1 := (bundlePtr &&& 0xFFFFFFFF#64) ||| (myRank <<< 32)
  sub ≤ 12 ∧
  readHash4 mem ret = (fw0, fw1, fw2, fw3) ∧
  ((sub = 0 ∨ sub = 1) →
    cls = 0#64 ∧
    ∃ f1 p1Ptr f2,
      CallOk ⟨13#64, p1Spec, premArg1, f1, p1Ptr, f2, 0#64, []⟩ ∧
      ((mem p1Ptr).1 &&& 0xFF#64) = 4#64 ∧
      (((mem p1Ptr).1 >>> 24) &&& 0xFF#64) = 0#64 ∧
      (((mem p1Ptr).1 >>> 8) &&& 0xFFFF#64) = 0#64) ∧
  ((sub = 3 ∨ sub = 7) →
    ∃ f1 p4Ptr f2 f3 p5Ptr f4,
      CallOk ⟨13#64, p4Spec, premArg1, f1, p4Ptr, f2, 0#64, []⟩ ∧
      CallOk ⟨13#64, p5Spec, premArg1, f3, p5Ptr, f4, 0#64, []⟩ ∧
      ((mem p4Ptr).1 &&& 0xFF#64) = 4#64 ∧
      (((mem p4Ptr).1 >>> 24) &&& 0xFF#64) = 2#64 ∧
      (((mem p4Ptr).1 >>> 8) &&& 0xFFFF#64) = 0#64 ∧
      ((mem p5Ptr).1 &&& 0xFF#64) = 4#64 ∧
      (((mem p5Ptr).1 >>> 24) &&& 0xFF#64) = 2#64 ∧
      (((mem p5Ptr).1 >>> 8) &&& 0xFFFF#64) = 0#64) ∧
  (sub = 4 →
    cls = 0#64 ∧
    ∃ (fL1 eL fL2 fM1 eLam fM2 fB1 eLamB fB2 fP1 p1Ptr fP2 fE1 eEtaPi fE2 fQ1 p2Ptr fQ2 : BitVec 64),
      CallOk ⟨12#64, lhs, bundlePtr, fL1, eL, fL2, 0#64, []⟩ ∧
      let ch1L := (mem (eL ^^^ 1#64)).1 &&& 0xFFFFFFFF#64
      let ch2L := (mem (eL ^^^ 1#64)).1 >>> 32
      ((mem eL).1 &&& 0xFF#64) = 5#64 ∧
      CallOk ⟨12#64, ch2L, bundlePtr, fM1, eLam, fM2, 0#64, []⟩ ∧
      let lamA := (mem (eLam ^^^ 1#64)).1 &&& 0xFFFFFFFF#64
      let lamB := (mem (eLam ^^^ 1#64)).1 >>> 32
      ((mem eLam).1 &&& 0xFF#64) = 4#64 ∧
      CallOk ⟨12#64, lamB, bundlePtr, fB1, eLamB, fB2, 0#64, []⟩ ∧
      ((mem eLamB).1 &&& 0xFF#64) = 0#64 ∧
      (mem eLamB).2 = 0#64 ∧
      CallOk ⟨13#64, p1Spec, premArg1, fP1, p1Ptr, fP2, 0#64, []⟩ ∧
      ((mem p1Ptr).1 &&& 0xFF#64) = 1#64 ∧
      ((mem p1Ptr).2 &&& 0xFFFFFFFF#64) = g ∧
      ((mem (p1Ptr ^^^ 1#64)).1 &&& 0xFFFFFFFF#64) = rhs ∧
      CallOk ⟨12#64, (mem (p1Ptr ^^^ 1#64)).1 >>> 32, bundlePtr, fE1, eEtaPi, fE2, 0#64, []⟩ ∧
      ((mem eEtaPi).1 &&& 0xFF#64) = 6#64 ∧
      ((mem (eEtaPi ^^^ 1#64)).1 &&& 0xFFFFFFFF#64) = ch1L ∧
      CallOk ⟨13#64, p2Spec, premArg1, fQ1, p2Ptr, fQ2, 0#64, []⟩ ∧
      ((mem p2Ptr).1 &&& 0xFF#64) = 4#64 ∧
      (((mem p2Ptr).1 >>> 24) &&& 0xFF#64) = 1#64 ∧
      (((mem p2Ptr).1 >>> 8) &&& 0xFFFF#64) = 0#64 ∧
      ((mem (p2Ptr ^^^ 1#64)).2 &&& 0xFFFFFFFF#64) = 1#64 ∧
      ((mem (p2Ptr ^^^ 1#64)).1 &&& 0xFFFFFFFF#64) = rhs ∧
      ((mem (p2Ptr ^^^ 1#64)).1 >>> 32) = lamA) ∧
  (sub = 8 →
    ∃ f1 p4Ptr f2,
      CallOk ⟨13#64, p4Spec, premArg1, f1, p4Ptr, f2, 0#64, []⟩ ∧
      ((mem p4Ptr).1 &&& 0xFF#64) = 4#64 ∧
      (((mem p4Ptr).1 >>> 24) &&& 0xFF#64) = 2#64 ∧
      (((mem p4Ptr).1 >>> 8) &&& 0xFFFF#64) = 0#64) ∧
  (sub = 9 →
    ∃ f1 p5Ptr f2 f3 p6Ptr f4 f5 p7Ptr f6,
      CallOk ⟨13#64, p5Spec, premArg1, f1, p5Ptr, f2, 0#64, []⟩ ∧
      CallOk ⟨13#64, p6Spec, premArg1, f3, p6Ptr, f4, 0#64, []⟩ ∧
      CallOk ⟨13#64, p7Spec, premArg1, f5, p7Ptr, f6, 0#64, []⟩ ∧
      ((mem p5Ptr).1 &&& 0xFF#64) = 4#64 ∧
      (((mem p5Ptr).1 >>> 24) &&& 0xFF#64) = 2#64 ∧
      (((mem p5Ptr).1 >>> 8) &&& 0xFFFF#64) = 0#64 ∧
      ((mem p6Ptr).1 &&& 0xFF#64) = 4#64 ∧
      (((mem p6Ptr).1 >>> 24) &&& 0xFF#64) = 2#64 ∧
      (((mem p6Ptr).1 >>> 8) &&& 0xFFFF#64) = 0#64 ∧
      ((mem p7Ptr).1 &&& 0xFF#64) = 4#64 ∧
      (((mem p7Ptr).1 >>> 24) &&& 0xFF#64) = 0#64 ∧
      (((mem p7Ptr).1 >>> 8) &&& 0xFFFF#64) = 0#64) ∧
  (sub = 12 →
    cls = 0#64 ∧
    ∃ f1 p1Ptr f2 f3 p2Ptr f4,
      CallOk ⟨13#64, p1Spec, premArg1, f1, p1Ptr, f2, 0#64, []⟩ ∧
      CallOk ⟨13#64, p2Spec, premArg1, f3, p2Ptr, f4, 0#64, []⟩ ∧
      ((mem p1Ptr).1 &&& 0xFF#64) = 5#64 ∧
      ((mem p2Ptr).1 &&& 0xFF#64) = 6#64 ∧
      ((mem p1Ptr).2 &&& 0xFFFFFFFF#64) = ((mem p2Ptr).2 &&& 0xFFFFFFFF#64))

theorem zlCheckDefeqSrc_eval_sound
    (mem : Heap) (sponge : SpongeRel) (CallOk : SRec → Prop)
    (advPtr bundlePtr fuelIn : BitVec 64) (rs : List Reply)
    (hok : (evalSrc zlCheckBindIotaSrc advPtr bundlePtr fuelIn [] rs).status = 0#64)
    (hlog : ∀ qr ∈ (evalSrc zlCheckBindIotaSrc advPtr bundlePtr fuelIn [] rs).log,
      EnvLogOk mem sponge CallOk qr) :
    ValidBindIotaStep mem advPtr bundlePtr
      (evalSrc zlCheckBindIotaSrc advPtr bundlePtr fuelIn [] rs).ret CallOk := by
  apply evalSrc_of_opsBWP0 zlCheckBindIotaSrc (by decide +kernel) mem sponge CallOk
    advPtr bundlePtr fuelIn rs
    (fun ret => ValidBindIotaStep mem advPtr bundlePtr ret CallOk) ?_ hok hlog
  sop_bvcgen
  sop_norm_traps
  dsimp only [ValidBindIotaStep, readHash4]
  refine ⟨?_, by exact readHash4_of_alloc halloc1312.1 halloc1312.2, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h := hn1
    change (((((decide (((mem advPtr).1 &&& 0xFF#64) = 0#64) ||
                decide (((mem advPtr).1 &&& 0xFF#64) = 1#64)) ||
               (decide (((mem advPtr).1 &&& 0xFF#64) = 2#64) ||
                decide (((mem advPtr).1 &&& 0xFF#64) = 3#64))) ||
              ((decide (((mem advPtr).1 &&& 0xFF#64) = 4#64) ||
                decide (((mem advPtr).1 &&& 0xFF#64) = 5#64)) ||
               decide (((mem advPtr).1 &&& 0xFF#64) = 6#64))) ||
             (((decide (((mem advPtr).1 &&& 0xFF#64) = 7#64) ||
                decide (((mem advPtr).1 &&& 0xFF#64) = 8#64)) ||
               (decide (((mem advPtr).1 &&& 0xFF#64) = 9#64) ||
                decide (((mem advPtr).1 &&& 0xFF#64) = 10#64))) ||
              (decide (((mem advPtr).1 &&& 0xFF#64) = 11#64) ||
               decide (((mem advPtr).1 &&& 0xFF#64) = 12#64))))) = true at h
    simp only [Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h with (((h | h) | (h | h)) | ((h | h) | h)) | (((h | h) | (h | h)) | (h | h)) <;>
      exact toNat_le_of_eq_bv h (by decide)
  all_goals clear halloc1312 hn1
  · rintro (h0 | h1)
    · have hs : v30 = 0#64 := BitVec.eq_of_toNat_eq (by simpa +zetaDelta using h0)
      sop_fire; sop_prune_lets
      have hsEq : ((mem advPtr).1 &&& 0xFF#64) = 0#64 := hs
      sop_simp_hyps [hsEq, BitVec.xor_eq_zero_iff, muxVal64, isZeroMask64, neZeroMask64, maskOf_getLsbD_zero, maskOf_getElem_zero]
      refine ⟨‹_ = 0#64›, _, _, _, ‹CallOk ⟨13#64, (mem (advPtr + 2#64)).2, _, _, _, _, 0#64, []⟩›, ?_, ?_, ?_⟩
      all_goals sop_close
    · have hs : v30 = 1#64 := BitVec.eq_of_toNat_eq (by simpa +zetaDelta using h1)
      sop_fire; sop_prune_lets
      have hsEq : ((mem advPtr).1 &&& 0xFF#64) = 1#64 := hs
      sop_simp_hyps [hsEq, BitVec.xor_eq_zero_iff, muxVal64, isZeroMask64, neZeroMask64, maskOf_getLsbD_zero, maskOf_getElem_zero]
      refine ⟨‹_ = 0#64›, _, _, _, ‹CallOk ⟨13#64, (mem (advPtr + 2#64)).2, _, _, _, _, 0#64, []⟩›, ?_, ?_, ?_⟩
      all_goals sop_close
  · rintro (h3 | h7)
    · have hs : v30 = 3#64 := BitVec.eq_of_toNat_eq (by simpa +zetaDelta using h3)
      sop_fire; sop_prune_lets
      have hsEq : ((mem advPtr).1 &&& 0xFF#64) = 3#64 := hs
      sop_simp_hyps [hsEq, BitVec.xor_eq_zero_iff, muxVal64, isZeroMask64, neZeroMask64, maskOf_getLsbD_zero, maskOf_getElem_zero]
      refine ⟨_, _, _, _, _, _,
        ‹CallOk ⟨13#64, (mem (advPtr + 4#64)).1, _, _, _, _, 0#64, []⟩›,
        ‹CallOk ⟨13#64, (mem (advPtr + 4#64)).2, _, _, _, _, 0#64, []⟩›,
        ?_, ?_, ?_, ?_, ?_, ?_⟩
      all_goals sop_close
    · have hs : v30 = 7#64 := BitVec.eq_of_toNat_eq (by simpa +zetaDelta using h7)
      sop_fire; sop_prune_lets
      have hsEq : ((mem advPtr).1 &&& 0xFF#64) = 7#64 := hs
      sop_simp_hyps [hsEq, BitVec.xor_eq_zero_iff, muxVal64, isZeroMask64, neZeroMask64, maskOf_getLsbD_zero, maskOf_getElem_zero]
      refine ⟨_, _, _, _, _, _,
        ‹CallOk ⟨13#64, (mem (advPtr + 4#64)).1, _, _, _, _, 0#64, []⟩›,
        ‹CallOk ⟨13#64, (mem (advPtr + 4#64)).2, _, _, _, _, 0#64, []⟩›,
        ?_, ?_, ?_, ?_, ?_, ?_⟩
      all_goals sop_close
  · intro h4
    have hs : v30 = 4#64 := BitVec.eq_of_toNat_eq (by simpa +zetaDelta using h4)
    sop_fire; sop_prune_lets
    have hsEq : ((mem advPtr).1 &&& 0xFF#64) = 4#64 := hs
    sop_simp_hyps [hsEq, BitVec.xor_eq_zero_iff, muxVal64, isZeroMask64, neZeroMask64, maskOf_getLsbD_zero, maskOf_getElem_zero]
    refine ⟨‹_ = 0#64›, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      ‹CallOk ⟨12#64, _, bundlePtr, _, _, _, 0#64, []⟩›,
      ‹_ = 5#64›,
      ‹CallOk ⟨12#64, _, bundlePtr, _, _, _, 0#64, []⟩›,
      ‹_ = 4#64›,
      ‹CallOk ⟨12#64, _, bundlePtr, _, _, _, 0#64, []⟩›,
      ‹_ = 0#64›, ‹_ = 0#64›,
      ‹CallOk ⟨13#64, (mem (advPtr + 2#64)).2, _, _, _, _, 0#64, []⟩›,
      ‹_ = 1#64›, ?_, ?_,
      ‹CallOk ⟨12#64, _, bundlePtr, _, _, _, 0#64, []⟩›,
      ‹_ = 6#64›, ?_,
      ‹CallOk ⟨13#64, (mem ((advPtr + 2#64) ^^^ 1#64)).1, _, _, _, _, 0#64, []⟩›,
      ‹_ = 4#64›, ‹_ = 1#64›, ‹_ = 0#64›, ‹_ = 1#64›, ?_, ?_⟩
    all_goals sop_close
  · intro h8
    have hs : v30 = 8#64 := BitVec.eq_of_toNat_eq (by simpa +zetaDelta using h8)
    sop_fire; sop_prune_lets
    have hsEq : ((mem advPtr).1 &&& 0xFF#64) = 8#64 := hs
    sop_simp_hyps [hsEq, BitVec.xor_eq_zero_iff, muxVal64, isZeroMask64, neZeroMask64, maskOf_getLsbD_zero, maskOf_getElem_zero]
    refine ⟨_, _, _, ‹CallOk ⟨13#64, (mem (advPtr + 4#64)).1, _, _, _, _, 0#64, []⟩›, ?_, ?_, ?_⟩
    all_goals sop_close
  · intro h9
    have hs : v30 = 9#64 := BitVec.eq_of_toNat_eq (by simpa +zetaDelta using h9)
    sop_fire; sop_prune_lets
    have hsEq : ((mem advPtr).1 &&& 0xFF#64) = 9#64 := hs
    sop_simp_hyps [hsEq, BitVec.xor_eq_zero_iff, muxVal64, isZeroMask64, neZeroMask64, maskOf_getLsbD_zero, maskOf_getElem_zero]
    refine ⟨_, _, _, _, _, _, _, _, _,
      ‹CallOk ⟨13#64, (mem (advPtr + 4#64)).2, _, _, _, _, 0#64, []⟩›,
      ‹CallOk ⟨13#64, (mem ((advPtr + 6#64) ^^^ 1#64)).1, _, _, _, _, 0#64, []⟩›,
      ‹CallOk ⟨13#64, (mem ((advPtr + 6#64) ^^^ 1#64)).2, _, _, _, _, 0#64, []⟩›,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals sop_close
  · intro h12
    have hs : v30 = 12#64 := BitVec.eq_of_toNat_eq (by simpa +zetaDelta using h12)
    sop_fire; sop_prune_lets
    have hsEq : ((mem advPtr).1 &&& 0xFF#64) = 12#64 := hs
    sop_simp_hyps [hsEq, BitVec.xor_eq_zero_iff, muxVal64, isZeroMask64, neZeroMask64, maskOf_getLsbD_zero, maskOf_getElem_zero]
    refine ⟨‹_ = 0#64›, _, _, _, _, _, _,
      ‹CallOk ⟨13#64, (mem (advPtr + 2#64)).2, _, _, _, _, 0#64, []⟩›,
      ‹CallOk ⟨13#64, (mem ((advPtr + 2#64) ^^^ 1#64)).1, _, _, _, _, 0#64, []⟩›,
      ?_, ?_, ?_⟩
    all_goals sop_close

theorem tooth_c03_etaLam_non_bvar0_rejected_by_R11
    (mem : Heap) (sponge : SpongeRel) (CallOk : SRec → Prop)
    (advPtr bundlePtr fuelIn : BitVec 64) (rs : List Reply)
    (hSub4 : ((mem advPtr).1 &&& 0xFF#64) = 4#64)
    (hNonBvar0 : ∀ (eL eLam eLamB : BitVec 64),
      (∃ f1 f2, CallOk ⟨12#64, (mem (advPtr ^^^ 1#64)).2 &&& 0xFFFFFFFF#64, bundlePtr, f1, eL, f2, 0#64, []⟩) →
      (∃ f1 f2, CallOk ⟨12#64, (mem (eL ^^^ 1#64)).1 >>> 32, bundlePtr, f1, eLam, f2, 0#64, []⟩) →
      (∃ f1 f2, CallOk ⟨12#64, (mem (eLam ^^^ 1#64)).1 >>> 32, bundlePtr, f1, eLamB, f2, 0#64, []⟩) →
      ((mem eLamB).1 &&& 0xFF#64) ≠ 0#64 ∨ (mem eLamB).2 ≠ 0#64)
    (hlog : ∀ qr ∈ (evalSrc zlCheckBindIotaSrc advPtr bundlePtr fuelIn [] rs).log,
      EnvLogOk mem sponge CallOk qr) :
    (evalSrc zlCheckBindIotaSrc advPtr bundlePtr fuelIn [] rs).status ≠ 0#64 := by
  intro hok
  have hv := zlCheckDefeqSrc_eval_sound mem sponge CallOk advPtr bundlePtr fuelIn rs hok hlog
  dsimp only [ValidBindIotaStep, readHash4] at hv
  obtain ⟨_, _, _, _, h4, _⟩ := hv
  obtain ⟨_, fL1, eL, fL2, fM1, eLam, fM2, fB1, eLamB, fB2, _, _, _, _, _, _, _, _, _,
    hcL, _, hcLam, _, hcLamB, hTag0, hIdx0, _⟩ := h4 (by rw [hSub4]; rfl)
  rcases hNonBvar0 eL eLam eLamB ⟨fL1, fL2, hcL⟩ ⟨fM1, fM2, hcLam⟩ ⟨fB1, fB2, hcLamB⟩ with hne | hne
  · exact hne hTag0
  · exact hne hIdx0

end PanZk.ZkLean.SemVmBookSound

#assert_std_axioms
  PanZk.ZkLean.SemVmBookSound.zlCheckDefeqSrc_eval_sound
  PanZk.ZkLean.SemVmBookSound.tooth_c03_etaLam_non_bvar0_rejected_by_R11
