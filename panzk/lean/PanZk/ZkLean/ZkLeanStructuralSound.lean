import PanZk.ZkLean.SemVmBookSoundBase

/-!
# `PanZk.ZkLean.ZkLeanStructuralSound`: `R_10` (`zlCheckCongSubstAppSrc`) Soundness & `[C-04..C-06]` Teeth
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

def ValidStructuralStep (mem : Heap) (advPtr bundlePtr ret : BitVec 64) (CallOk : SRec → Prop) : Prop :=
  let (hdr, fw0, fw1, fw2) := readHash4 mem advPtr
  let (fw3, p1Spec, p2Spec, p3Spec) := readHash4 mem (advPtr + 2#64)
  let sub := (hdr &&& 0xFF#64).toNat
  let cls := fw0 &&& 0xFF#64
  let cutField := (fw0 >>> 8) &&& 0xFFFF#64
  let opTag := (fw0 >>> 24) &&& 0xFF#64
  let myRank := fw0 >>> 32
  let g := fw1 &&& 0xFFFFFFFF#64
  let lhs := fw2 &&& 0xFFFFFFFF#64
  let rhs := fw2 >>> 32
  let kOrX := fw3 &&& 0xFFFFFFFF#64
  let premArg1 := (bundlePtr &&& 0xFFFFFFFF#64) ||| (myRank <<< 32)
  sub ≤ 10 ∧
  readHash4 mem ret = (fw0, fw1, fw2, fw3) ∧
  ∃ (fL1 eL fL2 : BitVec 64),
    CallOk ⟨12#64, lhs, bundlePtr, fL1, eL, fL2, 0#64, []⟩ ∧
    let (mL, d1L, kidsL, auxL) := readHash4 mem eL
    let tagL := mL &&& 0xFF#64
    let fvBitL := (mL >>> 8) &&& 1#64
    let lpBitL := (mL >>> 9) &&& 1#64
    let rngL := (mL >>> 16) &&& 0xFFFF#64
    let fvbL := mL >>> 32
    let ch1L := kidsL &&& 0xFFFFFFFF#64
    let ch2L := kidsL >>> 32
    let d2L := auxL >>> 32
    (sub = 2 →
      cls = 0#64 ∧ (tagL = 2#64 ∨ tagL = 3#64) ∧
      ∃ (fR1 eR fR2 : BitVec 64),
        CallOk ⟨12#64, rhs, bundlePtr, fR1, eR, fR2, 0#64, []⟩ ∧
        let (mR, d1R, _, auxR) := readHash4 mem eR
        tagL = (mR &&& 0xFF#64) ∧
        (tagL = 3#64 →
          d1L = d1R ∧
          (d2L ≠ (auxR >>> 32) →
            ∃ f1 r16Ret f2,
              CallOk ⟨16#64, (d2L &&& 0xFFFFFFFF#64) ||| ((auxR >>> 32) <<< 32),
                bundlePtr, f1, r16Ret, f2, 0#64, []⟩))) ∧
    (sub = 6 ∧ p3Spec = 0#64 →
      cls = 1#64 ∧ tagL = 4#64 ∧
      ∃ (fP1 p1Ptr fP2 fQ1 p2Ptr fQ2 fE1 ePi fE2 fB1 eBody fB2 : BitVec 64),
        CallOk ⟨13#64, p1Spec, premArg1, fP1, p1Ptr, fP2, 0#64, []⟩ ∧
        CallOk ⟨13#64, p2Spec, premArg1, fQ1, p2Ptr, fQ2, 0#64, []⟩ ∧
        ((mem p1Ptr).1 &&& 0xFF#64) = 1#64 ∧
        ((mem p2Ptr).1 &&& 0xFF#64) = 1#64 ∧
        g = ((mem p1Ptr).2 &&& 0xFFFFFFFF#64) ∧
        g = ((mem p2Ptr).2 &&& 0xFFFFFFFF#64) ∧
        ch1L = ((mem (p1Ptr ^^^ 1#64)).1 &&& 0xFFFFFFFF#64) ∧
        ch2L = ((mem (p2Ptr ^^^ 1#64)).1 &&& 0xFFFFFFFF#64) ∧
        CallOk ⟨12#64, (mem (p1Ptr ^^^ 1#64)).1 >>> 32, bundlePtr, fE1, ePi, fE2, 0#64, []⟩ ∧
        ((mem ePi).1 &&& 0xFF#64) = 6#64 ∧
        ((mem (ePi ^^^ 1#64)).1 &&& 0xFFFFFFFF#64) = ((mem (p2Ptr ^^^ 1#64)).1 >>> 32) ∧
        CallOk ⟨12#64, (mem (ePi ^^^ 1#64)).1 >>> 32, bundlePtr, fB1, eBody, fB2, 0#64, []⟩ ∧
        ((((mem eBody).1 >>> 16) &&& 0xFFFF#64) = 0#64 → rhs = ((mem (ePi ^^^ 1#64)).1 >>> 32))) ∧
    (sub = 7 →
      cls = 4#64 ∧ lhs = rhs ∧ opTag.toNat ≤ 3 ∧
      ((opTag = 0#64 ∨ opTag = 1#64) → rngL.toNat ≤ cutField.toNat) ∧
      (opTag = 2#64 → fvBitL = 0#64 ∨ fvbL.toNat ≤ kOrX.toNat) ∧
      (opTag = 3#64 → lpBitL = 0#64 ∧ cutField = 0#64 ∧ kOrX = 0#64)) ∧
    (sub = 8 →
      cls = 4#64 ∧
      opTag.toNat < 3 ∧
      (tagL = 0#64 ∨ tagL = 1#64 ∨ tagL = 2#64 ∨ tagL = 3#64 ∨ tagL = 8#64)) ∧
    (sub = 9 →
      cls = 4#64 ∧
      opTag.toNat < 3 ∧
      (tagL = 4#64 ∨ tagL = 5#64 ∨ tagL = 6#64 ∨ tagL = 7#64 ∨ tagL = 9#64) ∧
      ∃ f1 p1Ptr f2,
        CallOk ⟨13#64, p1Spec, premArg1, f1, p1Ptr, f2, 0#64, []⟩ ∧
        ((mem p1Ptr).1 &&& 0xFF#64) = 4#64 ∧
        (((mem p1Ptr).1 >>> 24) &&& 0xFF#64) = opTag ∧
        (((mem p1Ptr).1 >>> 8) &&& 0xFFFF#64) = cutField)

theorem zlCheckStructuralSrc_eval_sound
    (mem : Heap) (sponge : SpongeRel) (CallOk : SRec → Prop)
    (advPtr bundlePtr fuelIn : BitVec 64) (rs : List Reply)
    (hok : (evalSrc zlCheckCongSubstAppSrc advPtr bundlePtr fuelIn [] rs).status = 0#64)
    (hlog : ∀ qr ∈ (evalSrc zlCheckCongSubstAppSrc advPtr bundlePtr fuelIn [] rs).log,
      EnvLogOk mem sponge CallOk qr) :
    ValidStructuralStep mem advPtr bundlePtr
      (evalSrc zlCheckCongSubstAppSrc advPtr bundlePtr fuelIn [] rs).ret CallOk := by
  apply evalSrc_of_opsBWP0 zlCheckCongSubstAppSrc (by decide +kernel) mem sponge CallOk
    advPtr bundlePtr fuelIn rs
    (fun ret => ValidStructuralStep mem advPtr bundlePtr ret CallOk) ?_ hok hlog
  sop_bvcgen
  sop_norm_traps
  let eL : BitVec 64 := callRetWire hcall74
  dsimp only [ValidStructuralStep, readHash4]
  refine ⟨?_, by exact readHash4_of_alloc halloc919.1 halloc919.2, _, _, _, hcall74, ?_, ?_, ?_, ?_, ?_⟩
  · have h := hn1
    change ((((decide (((mem advPtr).1 &&& 0xFF#64) = 0#64) ||
               decide (((mem advPtr).1 &&& 0xFF#64) = 1#64)) ||
              (decide (((mem advPtr).1 &&& 0xFF#64) = 2#64) ||
               decide (((mem advPtr).1 &&& 0xFF#64) = 3#64))) ||
             ((decide (((mem advPtr).1 &&& 0xFF#64) = 4#64) ||
               decide (((mem advPtr).1 &&& 0xFF#64) = 5#64)) ||
              (decide (((mem advPtr).1 &&& 0xFF#64) = 6#64) ||
               decide (((mem advPtr).1 &&& 0xFF#64) = 7#64)))) ||
            ((decide (((mem advPtr).1 &&& 0xFF#64) = 8#64) ||
              decide (((mem advPtr).1 &&& 0xFF#64) = 9#64)) ||
             decide (((mem advPtr).1 &&& 0xFF#64) = 10#64))) = true at h
    simp only [Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h with (((h | h) | (h | h)) | ((h | h) | (h | h))) | ((h | h) | h) <;>
      exact toNat_le_of_eq_bv h (by decide)
  all_goals clear halloc919 hn1 hcall74
  · intro hsub2
    have hs2Bv : v19 = 2#64 := BitVec.eq_of_toNat_eq (by simpa +zetaDelta using hsub2)
    sop_fire; sop_prune_lets
    sop_simp_hyps [hs2Bv, isZeroMask64, neZeroMask64, maskOf_getLsbD_zero]
    have hTag23 : ((mem eL).1 &&& 0xFF#64) = 2#64 ∨ ((mem eL).1 &&& 0xFF#64) = 3#64 := ‹_›
    refine ⟨‹_ = 0#64›, hTag23, _, _, _,
      ‹CallOk ⟨12#64, (mem (advPtr ^^^ 1#64)).2 >>> 32, bundlePtr, _, _, _, 0#64, []⟩›,
      by sop_close, ?_⟩
    intro hTag3
    sop_simp_hyps [hTag3]
    refine ⟨by sop_close, ?_⟩
    intro hDiff
    sop_simp_hyps [hDiff]
    exact ⟨_, _, _, ‹CallOk ⟨16#64, _, bundlePtr, _, _, _, 0#64, []⟩›⟩
  · rintro ⟨hsub6, hp30⟩
    have hs6Bv : v19 = 6#64 := BitVec.eq_of_toNat_eq (by simpa +zetaDelta using hsub6)
    have hp30W : v18 = 0#64 := hp30
    sop_fire; sop_prune_lets
    sop_simp_hyps [hs6Bv, hp30W, isZeroMask64, neZeroMask64, maskOf_getLsbD_zero]
    refine ⟨‹_ = 1#64›, ‹((mem eL).1 &&& 0xFF#64) = 4#64›, _, _, _, _, _, _, _, _, _, _, _, _,
      ‹CallOk ⟨13#64, (mem (advPtr + 2#64)).2, _, _, _, _, 0#64, []⟩›,
      ‹CallOk ⟨13#64, (mem ((advPtr + 2#64) ^^^ 1#64)).1, _, _, _, _, 0#64, []⟩›,
      ?_, ?_, ?_, ?_, ?_, ?_,
      ‹CallOk ⟨12#64, _, bundlePtr, _, _, _, 0#64, []⟩›,
      ‹_ = 6#64›, ?_,
      ‹CallOk ⟨12#64, _, bundlePtr, _, _, _, 0#64, []⟩›,
      ?_⟩
    rotate_left 7
    · intro hrng0
      sop_simp_hyps [hrng0]
      sop_close
    all_goals sop_close
  · intro hsub7
    have hs7Bv : v19 = 7#64 := BitVec.eq_of_toNat_eq (by simpa +zetaDelta using hsub7)
    sop_fire; sop_prune_lets
    sop_simp_hyps [hs7Bv, isZeroMask64, neZeroMask64, maskOf_getLsbD_zero]
    have hOp03 : (((mem advPtr).2 >>> 24) &&& 0xFF#64) = 0#64 ∨
        (((mem advPtr).2 >>> 24) &&& 0xFF#64) = 1#64 ∨
        (((mem advPtr).2 >>> 24) &&& 0xFF#64) = 2#64 ∨
        (((mem advPtr).2 >>> 24) &&& 0xFF#64) = 3#64 := by
      have h := ‹(((_ = 0#64 ∨ _ = 1#64) ∨ _ = 2#64) ∨ _ = 3#64)›
      rcases h with ((h | h) | h) | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr h))
    have hOpLe3 : (((mem advPtr).2 >>> 24) &&& 0xFF#64).toNat ≤ 3 := by
      rcases hOp03 with h | h | h | h <;> exact toNat_le_of_eq_bv h (by decide)
    refine ⟨‹_ = 4#64›, by sop_close, hOpLe3, ?_, ?_, ?_⟩
    · rintro (h0 | h1) <;> (sop_simp_hyps [h0, h1]; sop_close)
    · intro h2; sop_simp_hyps [h2]; sop_close
    · intro h3; sop_simp_hyps [h3]
      exact ⟨‹_ = 0#64›, ‹(((mem advPtr).2 >>> 8) &&& 0xFFFF#64) = 0#64›,
        ‹((mem (advPtr + 2#64)).1 &&& 0xFFFFFFFF#64) = 0#64›⟩
  · intro hsub8
    have hs8Bv : v19 = 8#64 := BitVec.eq_of_toNat_eq (by simpa +zetaDelta using hsub8)
    sop_fire; sop_prune_lets
    sop_simp_hyps [hs8Bv, isZeroMask64, neZeroMask64, maskOf_getLsbD_zero]
    have hLeaf : ((mem eL).1 &&& 0xFF#64) = 0#64 ∨ ((mem eL).1 &&& 0xFF#64) = 1#64 ∨
        ((mem eL).1 &&& 0xFF#64) = 2#64 ∨ ((mem eL).1 &&& 0xFF#64) = 3#64 ∨
        ((mem eL).1 &&& 0xFF#64) = 8#64 := by
      have h := ‹(_ = 0#64 ∨ _ = 1#64) ∨ (_ = 2#64 ∨ (_ = 3#64 ∨ _ = 8#64))›
      rcases h with (h | h) | (h | (h | h))
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
    exact ⟨‹_ = 4#64›, ‹_ < 3›, hLeaf⟩
  · intro hsub9
    have hs9Bv : v19 = 9#64 := BitVec.eq_of_toNat_eq (by simpa +zetaDelta using hsub9)
    sop_fire; sop_prune_lets
    sop_simp_hyps [hs9Bv, isZeroMask64, neZeroMask64, maskOf_getLsbD_zero]
    have hComp : ((mem eL).1 &&& 0xFF#64) = 4#64 ∨ ((mem eL).1 &&& 0xFF#64) = 5#64 ∨
        ((mem eL).1 &&& 0xFF#64) = 6#64 ∨ ((mem eL).1 &&& 0xFF#64) = 7#64 ∨
        ((mem eL).1 &&& 0xFF#64) = 9#64 := by
      have h := ‹(_ = 4#64 ∨ _ = 5#64) ∨ (_ = 6#64 ∨ (_ = 7#64 ∨ _ = 9#64))›
      rcases h with (h | h) | (h | (h | h))
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
    refine ⟨‹_ = 4#64›, ‹_ < 3›, hComp, _, _, _,
      ‹CallOk ⟨13#64, (mem (advPtr + 2#64)).2, _, _, _, _, 0#64, []⟩›,
      ?_, ?_, ?_⟩
    all_goals sop_close

theorem tooth_c04_opTag3_rejected_by_R10
    (mem : Heap) (sponge : SpongeRel) (CallOk : SRec → Prop)
    (advPtr bundlePtr fuelIn : BitVec 64) (rs : List Reply)
    (hSub8 : ((mem advPtr).1 &&& 0xFF#64) = 8#64)
    (hOpTagGe3 : 3 ≤ (((mem advPtr).2 >>> 24) &&& 0xFF#64).toNat)
    (hlog : ∀ qr ∈ (evalSrc zlCheckCongSubstAppSrc advPtr bundlePtr fuelIn [] rs).log,
      EnvLogOk mem sponge CallOk qr) :
    (evalSrc zlCheckCongSubstAppSrc advPtr bundlePtr fuelIn [] rs).status ≠ 0#64 := by
  intro hok
  have hv := zlCheckStructuralSrc_eval_sound mem sponge CallOk advPtr bundlePtr fuelIn rs hok hlog
  dsimp only [ValidStructuralStep, readHash4] at hv
  obtain ⟨_, _, _, _, _, _, _, _, _, h8, _⟩ := hv
  have hlt := (h8 (by rw [hSub8]; rfl)).2.1
  omega

theorem tooth_c04_compound_tag_rejected_by_R10
    (mem : Heap) (sponge : SpongeRel) (CallOk : SRec → Prop)
    (advPtr bundlePtr fuelIn : BitVec 64) (rs : List Reply)
    (hSub8 : ((mem advPtr).1 &&& 0xFF#64) = 8#64)
    (hOpenDet : ∀ c : SRec, c.region = 12#64 → c.arg0 = ((mem (advPtr ^^^ 1#64)).2 &&& 0xFFFFFFFF#64) →
      CallOk c → ((mem c.ret).1 &&& 0xFF#64).toNat ∈ ([4, 5, 6, 7, 9] : List Nat))
    (hlog : ∀ qr ∈ (evalSrc zlCheckCongSubstAppSrc advPtr bundlePtr fuelIn [] rs).log,
      EnvLogOk mem sponge CallOk qr) :
    (evalSrc zlCheckCongSubstAppSrc advPtr bundlePtr fuelIn [] rs).status ≠ 0#64 := by
  intro hok
  have hv := zlCheckStructuralSrc_eval_sound mem sponge CallOk advPtr bundlePtr fuelIn rs hok hlog
  dsimp only [ValidStructuralStep, readHash4] at hv
  obtain ⟨_, _, f1, eL, f2, hcL, _, _, _, h8, _⟩ := hv
  have hCompound := hOpenDet _ rfl rfl hcL
  have hLeaf := (h8 (by rw [hSub8]; rfl)).2.2
  rcases hLeaf with h | h | h | h | h <;> (rw [h] at hCompound; simp at hCompound)

end PanZk.ZkLean.SemVmBookSound

#assert_std_axioms
  PanZk.ZkLean.SemVmBookSound.zlCheckStructuralSrc_eval_sound
  PanZk.ZkLean.SemVmBookSound.tooth_c04_opTag3_rejected_by_R10
  PanZk.ZkLean.SemVmBookSound.tooth_c04_compound_tag_rejected_by_R10
