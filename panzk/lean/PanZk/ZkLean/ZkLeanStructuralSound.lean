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
        (((mem p1Ptr).1 >>> 8) &&& 0xFFFF#64) = cutField) ∧
    (sub = 10 →
      cls = 0#64 ∧
      ∃ (fR1 eR fR2 : BitVec 64),
        CallOk ⟨12#64, rhs, bundlePtr, fR1, eR, fR2, 0#64, []⟩ ∧
        readHash4 mem (eL + 2#64) = readHash4 mem (eR + 2#64))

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
  sop_bvcgen (kernel)
  sop_norm_traps
  dsimp only [ValidStructuralStep, readHash4]
  refine ⟨?_, by exact readHash4_of_alloc halloc919.1 halloc919.2, _, _, _, hcall74, ?_, ?_, ?_, ?_, ?_, ?_⟩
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
    have hs2Eq : ((mem advPtr).1 &&& 0xFF#64) = 2#64 := hs2Bv
    sop_simp_hyps [hs2Eq, isZeroMask64, neZeroMask64, maskOf_getLsbD_zero]
    have hTag23 : ((mem v81).1 &&& 0xFF#64) = 2#64 ∨ ((mem v81).1 &&& 0xFF#64) = 3#64 := ‹_›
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
    have hs6Eq : ((mem advPtr).1 &&& 0xFF#64) = 6#64 := hs6Bv
    have hp30Eq : (mem ((advPtr + 2#64) ^^^ 1#64)).2 = 0#64 := hp30W
    sop_simp_hyps [hs6Eq, hp30Eq, isZeroMask64, neZeroMask64, maskOf_getLsbD_zero]
    refine ⟨‹_ = 1#64›, ‹((mem v81).1 &&& 0xFF#64) = 4#64›, _, _, _, _, _, _, _, _, _, _, _, _,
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
    have hs7Eq : ((mem advPtr).1 &&& 0xFF#64) = 7#64 := hs7Bv
    sop_simp_hyps [hs7Eq, isZeroMask64, neZeroMask64, maskOf_getLsbD_zero]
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
    · rintro (h0 | h1)
      · sop_simp_hyps [h0, maskOf_getLsbD_zero]
        simp only [BitVec.toNat_and, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat]; omega
      · sop_simp_hyps [h1, maskOf_getLsbD_zero]
        simp only [BitVec.toNat_and, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat]; omega
    · intro h2; sop_simp_hyps [h2, maskOf_getLsbD_zero]
      simp only [BitVec.toNat_and, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat]
      exact ‹_ = 0#64 ∨ _ ≤ _›
    · intro h3; sop_simp_hyps [h3, maskOf_getLsbD_zero]
      exact ⟨‹_ = 0#64›, ‹(((mem advPtr).2 >>> 8) &&& 0xFFFF#64) = 0#64›,
        ‹((mem (advPtr + 2#64)).1 &&& 0xFFFFFFFF#64) = 0#64›⟩
  · intro hsub8
    have hs8Bv : v19 = 8#64 := BitVec.eq_of_toNat_eq (by simpa +zetaDelta using hsub8)
    sop_fire; sop_prune_lets
    have hs8Eq : ((mem advPtr).1 &&& 0xFF#64) = 8#64 := hs8Bv
    sop_simp_hyps [hs8Eq, isZeroMask64, neZeroMask64, maskOf_getLsbD_zero]
    have hLeaf : ((mem v81).1 &&& 0xFF#64) = 0#64 ∨ ((mem v81).1 &&& 0xFF#64) = 1#64 ∨
        ((mem v81).1 &&& 0xFF#64) = 2#64 ∨ ((mem v81).1 &&& 0xFF#64) = 3#64 ∨
        ((mem v81).1 &&& 0xFF#64) = 8#64 := by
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
    have hs9Eq : ((mem advPtr).1 &&& 0xFF#64) = 9#64 := hs9Bv
    sop_simp_hyps [hs9Eq, isZeroMask64, neZeroMask64, maskOf_getLsbD_zero]
    have hComp : ((mem v81).1 &&& 0xFF#64) = 4#64 ∨ ((mem v81).1 &&& 0xFF#64) = 5#64 ∨
        ((mem v81).1 &&& 0xFF#64) = 6#64 ∨ ((mem v81).1 &&& 0xFF#64) = 7#64 ∨
        ((mem v81).1 &&& 0xFF#64) = 9#64 := by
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
  · intro hsub10
    have hs10Bv : v19 = 10#64 := BitVec.eq_of_toNat_eq (by simpa +zetaDelta using hsub10)
    sop_fire; sop_prune_lets
    have hs10Eq : ((mem advPtr).1 &&& 0xFF#64) = 10#64 := hs10Bv
    sop_simp_hyps [hs10Eq, isZeroMask64, neZeroMask64, maskOf_getLsbD_zero]
    refine ⟨‹_ = 0#64›, _, _, _,
      ‹CallOk ⟨12#64, (mem (advPtr ^^^ 1#64)).2 >>> 32, bundlePtr, _, _, _, 0#64, []⟩›, ?_⟩
    rcases ‹_ = _ ∧ _ = _ ∧ _ = _ ∧ _ = _› with ⟨h0, h1, h2, h3⟩
    exact Prod.ext h0 (Prod.ext h1 (Prod.ext h2 h3))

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

/-- **Adversarial Negative Tooth (`tooth_hashEquiv_mismatched_hash_rejected_by_R10`):**
`R_10` (`sub = 10`, `HashEquiv`) ALWAYS opens BOTH `E[lhs]` and `E[rhs]` via `R_12` and
traps whenever their certified `exprHash` words (`eL + 2`, `eR + 2`) differ. -/
theorem tooth_hashEquiv_mismatched_hash_rejected_by_R10
    (mem : Heap) (sponge : SpongeRel) (CallOk : SRec → Prop)
    (advPtr bundlePtr fuelIn : BitVec 64) (rs : List Reply)
    (hSub10 : ((mem advPtr).1 &&& 0xFF#64) = 10#64)
    (hHashNe : ∀ (eL eR : BitVec 64),
      (∃ f1 f2, CallOk ⟨12#64, (mem (advPtr ^^^ 1#64)).2 &&& 0xFFFFFFFF#64, bundlePtr, f1, eL, f2, 0#64, []⟩) →
      (∃ f1 f2, CallOk ⟨12#64, (mem (advPtr ^^^ 1#64)).2 >>> 32, bundlePtr, f1, eR, f2, 0#64, []⟩) →
      readHash4 mem (eL + 2#64) ≠ readHash4 mem (eR + 2#64))
    (hlog : ∀ qr ∈ (evalSrc zlCheckCongSubstAppSrc advPtr bundlePtr fuelIn [] rs).log,
      EnvLogOk mem sponge CallOk qr) :
    (evalSrc zlCheckCongSubstAppSrc advPtr bundlePtr fuelIn [] rs).status ≠ 0#64 := by
  intro hok
  have hv := zlCheckStructuralSrc_eval_sound mem sponge CallOk advPtr bundlePtr fuelIn rs hok hlog
  dsimp only [ValidStructuralStep, readHash4] at hv
  obtain ⟨_, _, fL1, eL, fL2, hcL, _, _, _, _, _, h10⟩ := hv
  obtain ⟨_, fR1, eR, fR2, hcR, hEq⟩ := h10 (by rw [hSub10]; rfl)
  exact hHashNe eL eR ⟨fL1, fL2, hcL⟩ ⟨fR1, fR2, hcR⟩ hEq

/-- Semantic postcondition of `R_14: zlCheckNatMulSrc` (exact non-overflowing 64-bit `Nat.add` / `Nat.mul`). -/
def ValidNatMulStep (mem : Heap) (advPtr bundlePtr ret : BitVec 64) (CallOk : SRec → Prop) : Prop :=
  let (hdr, fw0, fw1, fw2) := readHash4 mem advPtr
  let cls := fw0 &&& 0xFF#64
  let lhs := fw2 &&& 0xFFFFFFFF#64
  let rhs := fw2 >>> 32
  let natIdsPtr := (mem (bundlePtr + 11#64)).2
  let addId := (mem (natIdsPtr + 1#64)).2
  let mulId := (mem (natIdsPtr + 2#64)).1
  (hdr >>> 1) = 0#64 ∧
  cls = 0#64 ∧
  natIdsPtr ≠ 0#64 ∧
  readHash4 mem ret = (fw0, fw1, fw2, 0#64) ∧
  ∃ (fL1 eL fL2 fA1 eApp1 fA2 fF1 eF fF2 fU1 lF fU2 fEA1 eA fEA2 fEB1 eB fEB2 fR1 eR fR2 : BitVec 64),
    CallOk ⟨12#64, lhs, bundlePtr, fL1, eL, fL2, 0#64, []⟩ ∧
    ((mem eL).1 &&& 0xFF#64) = 4#64 ∧
    let app1Idx := (mem (eL ^^^ 1#64)).1 &&& 0xFFFFFFFF#64
    let litBIdx := (mem (eL ^^^ 1#64)).1 >>> 32
    CallOk ⟨12#64, app1Idx, bundlePtr, fA1, eApp1, fA2, 0#64, []⟩ ∧
    ((mem eApp1).1 &&& 0xFF#64) = 4#64 ∧
    let fIdx := (mem (eApp1 ^^^ 1#64)).1 &&& 0xFFFFFFFF#64
    let litAIdx := (mem (eApp1 ^^^ 1#64)).1 >>> 32
    CallOk ⟨12#64, fIdx, bundlePtr, fF1, eF, fF2, 0#64, []⟩ ∧
    ((mem eF).1 &&& 0xFF#64) = 3#64 ∧
    let constIdF := (mem eF).2
    let ulstF := (mem (eF ^^^ 1#64)).2 >>> 32
    CallOk ⟨12#64, ulstF ||| 0x100000000#64, bundlePtr, fU1, lF, fU2, 0#64, []⟩ ∧
    ((mem lF).1 &&& 0xFF#64) = 5#64 ∧
    CallOk ⟨12#64, litAIdx, bundlePtr, fEA1, eA, fEA2, 0#64, []⟩ ∧
    ((mem eA).1 &&& 0xFF#64) = 8#64 ∧
    CallOk ⟨12#64, litBIdx, bundlePtr, fEB1, eB, fEB2, 0#64, []⟩ ∧
    ((mem eB).1 &&& 0xFF#64) = 8#64 ∧
    CallOk ⟨12#64, rhs, bundlePtr, fR1, eR, fR2, 0#64, []⟩ ∧
    ((mem eR).1 &&& 0xFF#64) = 8#64 ∧
    let valA := (mem eA).2
    let valB := (mem eB).2
    let valR := (mem eR).2
    (hdr.getLsbD 0 = true →
      constIdF = mulId ∧ valA.toNat * valB.toNat < 2 ^ 64 ∧ valR.toNat = valA.toNat * valB.toNat) ∧
    (hdr.getLsbD 0 = false →
      constIdF = addId ∧ valA.toNat + valB.toNat < 2 ^ 64 ∧ valR.toNat = valA.toNat + valB.toNat)

/-- **Semantic `SemWP` Refinement Theorem for `R_14: zlCheckNatMulSrc`:**
Every non-trapping execution of `zlCheckNatMulSrc` certifies exact unbounded `Nat.mul` (all 64 bits
of `prodHi = 0`, closing the even-high-word overflow bypass!) when `hdr.getLsbD 0 = true`, and
exact non-overflowing `Nat.add` when `hdr.getLsbD 0 = false`! -/
theorem zlCheckNatMulSrc_eval_sound
    (mem : Heap) (sponge : SpongeRel) (CallOk : SRec → Prop)
    (advPtr bundlePtr fuelIn : BitVec 64) (rs : List Reply)
    (hok : (evalSrc zlCheckNatMulSrc advPtr bundlePtr fuelIn [] rs).status = 0#64)
    (hlog : ∀ qr ∈ (evalSrc zlCheckNatMulSrc advPtr bundlePtr fuelIn [] rs).log,
      EnvLogOk mem sponge CallOk qr) :
    ValidNatMulStep mem advPtr bundlePtr
      (evalSrc zlCheckNatMulSrc advPtr bundlePtr fuelIn [] rs).ret CallOk := by
  apply evalSrc_of_opsBWP0 zlCheckNatMulSrc (by decide +kernel) mem sponge CallOk
    advPtr bundlePtr fuelIn rs
    (fun ret => ValidNatMulStep mem advPtr bundlePtr ret CallOk) ?_ hok hlog
  sop_bvcgen (kernel)
  sop_norm_traps
  sop_fire; sop_prune_lets
  sop_simp_hyps [isZeroMask64, neZeroMask64, maskOf_getLsbD_zero]
  dsimp only [ValidNatMulStep, readHash4]
  refine ⟨by sop_close, by sop_close, by sop_close,
    by
      rcases ‹mem _ = ((mem advPtr).2, (mem (advPtr ^^^ 1#64)).1) ∧ mem (_ ^^^ 1#64) = ((mem (advPtr ^^^ 1#64)).2, 0#64)› with ⟨ha, hb⟩
      exact readHash4_of_alloc ha hb,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    ‹CallOk ⟨12#64, (mem (advPtr ^^^ 1#64)).2 &&& 0xFFFFFFFF#64, bundlePtr, _, _, _, 0#64, []⟩›,
    by sop_close,
    ‹CallOk ⟨12#64, (mem (_ ^^^ 1#64)).1 &&& 0xFFFFFFFF#64, bundlePtr, _, _, _, 0#64, []⟩›,
    by sop_close,
    ‹CallOk ⟨12#64, (mem (_ ^^^ 1#64)).1 &&& 0xFFFFFFFF#64, bundlePtr, _, _, _, 0#64, []⟩›,
    by sop_close,
    ‹CallOk ⟨12#64, ((mem (_ ^^^ 1#64)).2 >>> 32) ||| 0x100000000#64, bundlePtr, _, _, _, 0#64, []⟩›,
    by sop_close,
    ‹CallOk ⟨12#64, (mem (_ ^^^ 1#64)).1 >>> 32, bundlePtr, _, _, _, 0#64, []⟩›,
    by sop_close,
    ‹CallOk ⟨12#64, (mem (_ ^^^ 1#64)).1 >>> 32, bundlePtr, _, _, _, 0#64, []⟩›,
    by sop_close,
    ‹CallOk ⟨12#64, (mem (advPtr ^^^ 1#64)).2 >>> 32, bundlePtr, _, _, _, 0#64, []⟩›,
    by sop_close, ?_, ?_⟩
  · intro hMul
    have hBit : (mem advPtr).1[0] = true := hMul
    sop_simp_hyps [hBit, muxVal64, isZeroMask64, neZeroMask64, maskOf_getLsbD_zero]
    have hOp : (mem v78).2 = (mem ((mem (bundlePtr + 11#64)).2 + 2#64)).1 := by sop_close
    have hHi0 : BitVec.ofNat 64 (((mem v116).2).toNat * ((mem v121).2).toNat / 2 ^ 64) = 0#64 := by sop_close
    have hLo : (mem v126).2 = BitVec.ofNat 64 (((mem v116).2).toNat * ((mem v121).2).toNat) := by sop_close
    have hProdLt : ((mem v116).2).toNat * ((mem v121).2).toNat < 2 ^ 64 := by
      have hdiv := congrArg BitVec.toNat hHi0
      rw [BitVec.toNat_ofNat] at hdiv
      have ha : ((mem v116).2).toNat < 2 ^ 64 := BitVec.isLt _
      have hb : ((mem v121).2).toNat < 2 ^ 64 := BitVec.isLt _
      have hq : ((mem v116).2).toNat * ((mem v121).2).toNat / 2 ^ 64 < 2 ^ 64 :=
        Nat.div_lt_of_lt_mul (Nat.mul_lt_mul'' ha hb)
      rw [Nat.mod_eq_of_lt hq] at hdiv
      simp at hdiv
      exact hdiv
    have hValEq : ((mem v126).2).toNat = ((mem v116).2).toNat * ((mem v121).2).toNat := by
      have h := congrArg BitVec.toNat hLo
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hProdLt] at h
      exact h
    exact ⟨hOp, hProdLt, hValEq⟩
  · intro hAdd
    have hBit : (mem advPtr).1[0] = false := hAdd
    have hOp : (mem v78).2 = (mem ((mem (bundlePtr + 11#64)).2 + 1#64)).2 := by
      simpa [hBit, maskOf, muxVal64] using hn12
    have hNoWrap : ((mem v116).2).toNat ≤ (((mem v116).2).toNat + ((mem v121).2).toNat) % 2 ^ 64 :=
      hn17 hBit
    have hSumEq : (mem v126).2 = (mem v116).2 + (mem v121).2 := by
      simpa [hBit, maskOf, muxVal64] using hn18
    have hAddLt : ((mem v116).2).toNat + ((mem v121).2).toNat < 2 ^ 64 := by
      have ha : ((mem v116).2).toNat < 2 ^ 64 := BitVec.isLt _
      have hb : ((mem v121).2).toNat < 2 ^ 64 := BitVec.isLt _
      rcases Nat.lt_or_ge (((mem v116).2).toNat + ((mem v121).2).toNat) (2 ^ 64) with hlt | hge
      · exact hlt
      · exfalso
        have hmod : (((mem v116).2).toNat + ((mem v121).2).toNat) % 2 ^ 64 =
            ((mem v116).2).toNat + ((mem v121).2).toNat - 2 ^ 64 := by
          rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)]
        rw [hmod] at hNoWrap
        omega
    have hValEq : ((mem v126).2).toNat = ((mem v116).2).toNat + ((mem v121).2).toNat := by
      have h := congrArg BitVec.toNat hSumEq
      rw [BitVec.toNat_add, Nat.mod_eq_of_lt hAddLt] at h
      exact h
    exact ⟨hOp, hAddLt, hValEq⟩

/-- **Adversarial Negative Tooth (`tooth_r14_nat_mul_even_prodHi_traps`):**
`2^63 * 4` (`prodLo = 0`, even nonzero `prodHi = 2`) MUST trap in `R_14: zlCheckNatMulSrc`! -/
theorem tooth_r14_nat_mul_even_prodHi_traps
    (mem : Heap) (sponge : SpongeRel) (CallOk : SRec → Prop)
    (advPtr bundlePtr fuelIn : BitVec 64) (rs : List Reply)
    (hMul : (mem advPtr).1 = 1#64)
    (hVals : ∀ (eL eApp1 eA eB : BitVec 64),
      (∃ f1 f2, CallOk ⟨12#64, (mem (advPtr ^^^ 1#64)).2 &&& 0xFFFFFFFF#64, bundlePtr, f1, eL, f2, 0#64, []⟩) →
      (∃ f1 f2, CallOk ⟨12#64, (mem (eL ^^^ 1#64)).1 &&& 0xFFFFFFFF#64, bundlePtr, f1, eApp1, f2, 0#64, []⟩) →
      (∃ f1 f2, CallOk ⟨12#64, (mem (eApp1 ^^^ 1#64)).1 >>> 32, bundlePtr, f1, eA, f2, 0#64, []⟩) →
      (∃ f1 f2, CallOk ⟨12#64, (mem (eL ^^^ 1#64)).1 >>> 32, bundlePtr, f1, eB, f2, 0#64, []⟩) →
      (mem eA).2 = (1#64 <<< 63) ∧ (mem eB).2 = 4#64)
    (hlog : ∀ qr ∈ (evalSrc zlCheckNatMulSrc advPtr bundlePtr fuelIn [] rs).log,
      EnvLogOk mem sponge CallOk qr) :
    (evalSrc zlCheckNatMulSrc advPtr bundlePtr fuelIn [] rs).status ≠ 0#64 := by
  intro hok
  have hv := zlCheckNatMulSrc_eval_sound mem sponge CallOk advPtr bundlePtr fuelIn rs hok hlog
  dsimp only [ValidNatMulStep, readHash4] at hv
  obtain ⟨_, _, _, _, fL1, eL, fL2, fA1, eApp1, fA2, _, _, _, _, _, _, fEA1, eA, fEA2, fEB1, eB, fEB2, _, _, _,
    hcL, _, hcApp1, _, _, _, _, _, hcA, _, hcB, _, _, _, hMulSpec, _⟩ := hv
  obtain ⟨_, hLt, _⟩ := hMulSpec (by rw [hMul]; rfl)
  obtain ⟨hA, hB⟩ := hVals eL eApp1 eA eB ⟨fL1, fL2, hcL⟩ ⟨fA1, fA2, hcApp1⟩ ⟨fEA1, fEA2, hcA⟩ ⟨fEB1, fEB2, hcB⟩
  rw [hA, hB] at hLt
  exact absurd hLt (by decide)

/-- **Adversarial Negative Tooth (`tooth_r14_nat_mul_odd_prodHi_traps`):**
`2^63 * 2` (`prodLo = 0`, odd nonzero `prodHi = 1`) MUST trap in `R_14: zlCheckNatMulSrc`! -/
theorem tooth_r14_nat_mul_odd_prodHi_traps
    (mem : Heap) (sponge : SpongeRel) (CallOk : SRec → Prop)
    (advPtr bundlePtr fuelIn : BitVec 64) (rs : List Reply)
    (hMul : (mem advPtr).1 = 1#64)
    (hVals : ∀ (eL eApp1 eA eB : BitVec 64),
      (∃ f1 f2, CallOk ⟨12#64, (mem (advPtr ^^^ 1#64)).2 &&& 0xFFFFFFFF#64, bundlePtr, f1, eL, f2, 0#64, []⟩) →
      (∃ f1 f2, CallOk ⟨12#64, (mem (eL ^^^ 1#64)).1 &&& 0xFFFFFFFF#64, bundlePtr, f1, eApp1, f2, 0#64, []⟩) →
      (∃ f1 f2, CallOk ⟨12#64, (mem (eApp1 ^^^ 1#64)).1 >>> 32, bundlePtr, f1, eA, f2, 0#64, []⟩) →
      (∃ f1 f2, CallOk ⟨12#64, (mem (eL ^^^ 1#64)).1 >>> 32, bundlePtr, f1, eB, f2, 0#64, []⟩) →
      (mem eA).2 = (1#64 <<< 63) ∧ (mem eB).2 = 2#64)
    (hlog : ∀ qr ∈ (evalSrc zlCheckNatMulSrc advPtr bundlePtr fuelIn [] rs).log,
      EnvLogOk mem sponge CallOk qr) :
    (evalSrc zlCheckNatMulSrc advPtr bundlePtr fuelIn [] rs).status ≠ 0#64 := by
  intro hok
  have hv := zlCheckNatMulSrc_eval_sound mem sponge CallOk advPtr bundlePtr fuelIn rs hok hlog
  dsimp only [ValidNatMulStep, readHash4] at hv
  obtain ⟨_, _, _, _, fL1, eL, fL2, fA1, eApp1, fA2, _, _, _, _, _, _, fEA1, eA, fEA2, fEB1, eB, fEB2, _, _, _,
    hcL, _, hcApp1, _, _, _, _, _, hcA, _, hcB, _, _, _, hMulSpec, _⟩ := hv
  obtain ⟨_, hLt, _⟩ := hMulSpec (by rw [hMul]; rfl)
  obtain ⟨hA, hB⟩ := hVals eL eApp1 eA eB ⟨fL1, fL2, hcL⟩ ⟨fA1, fA2, hcApp1⟩ ⟨fEA1, fEA2, hcA⟩ ⟨fEB1, fEB2, hcB⟩
  rw [hA, hB] at hLt
  exact absurd hLt (by decide)

/-- **Adversarial Negative Tooth (`tooth_r14_nat_mul_u64max_traps`):**
`u64::MAX * u64::MAX` MUST trap in `R_14: zlCheckNatMulSrc`! -/
theorem tooth_r14_nat_mul_u64max_traps
    (mem : Heap) (sponge : SpongeRel) (CallOk : SRec → Prop)
    (advPtr bundlePtr fuelIn : BitVec 64) (rs : List Reply)
    (hMul : (mem advPtr).1 = 1#64)
    (hVals : ∀ (eL eApp1 eA eB : BitVec 64),
      (∃ f1 f2, CallOk ⟨12#64, (mem (advPtr ^^^ 1#64)).2 &&& 0xFFFFFFFF#64, bundlePtr, f1, eL, f2, 0#64, []⟩) →
      (∃ f1 f2, CallOk ⟨12#64, (mem (eL ^^^ 1#64)).1 &&& 0xFFFFFFFF#64, bundlePtr, f1, eApp1, f2, 0#64, []⟩) →
      (∃ f1 f2, CallOk ⟨12#64, (mem (eApp1 ^^^ 1#64)).1 >>> 32, bundlePtr, f1, eA, f2, 0#64, []⟩) →
      (∃ f1 f2, CallOk ⟨12#64, (mem (eL ^^^ 1#64)).1 >>> 32, bundlePtr, f1, eB, f2, 0#64, []⟩) →
      (mem eA).2 = BitVec.allOnes 64 ∧ (mem eB).2 = BitVec.allOnes 64)
    (hlog : ∀ qr ∈ (evalSrc zlCheckNatMulSrc advPtr bundlePtr fuelIn [] rs).log,
      EnvLogOk mem sponge CallOk qr) :
    (evalSrc zlCheckNatMulSrc advPtr bundlePtr fuelIn [] rs).status ≠ 0#64 := by
  intro hok
  have hv := zlCheckNatMulSrc_eval_sound mem sponge CallOk advPtr bundlePtr fuelIn rs hok hlog
  dsimp only [ValidNatMulStep, readHash4] at hv
  obtain ⟨_, _, _, _, fL1, eL, fL2, fA1, eApp1, fA2, _, _, _, _, _, _, fEA1, eA, fEA2, fEB1, eB, fEB2, _, _, _,
    hcL, _, hcApp1, _, _, _, _, _, hcA, _, hcB, _, _, _, hMulSpec, _⟩ := hv
  obtain ⟨_, hLt, _⟩ := hMulSpec (by rw [hMul]; rfl)
  obtain ⟨hA, hB⟩ := hVals eL eApp1 eA eB ⟨fL1, fL2, hcL⟩ ⟨fA1, fA2, hcApp1⟩ ⟨fEA1, fEA2, hcA⟩ ⟨fEB1, fEB2, hcB⟩
  rw [hA, hB] at hLt
  exact absurd hLt (by decide)

end PanZk.ZkLean.SemVmBookSound

#assert_std_axioms
  PanZk.ZkLean.SemVmBookSound.zlCheckStructuralSrc_eval_sound
  PanZk.ZkLean.SemVmBookSound.tooth_c04_opTag3_rejected_by_R10
  PanZk.ZkLean.SemVmBookSound.tooth_c04_compound_tag_rejected_by_R10
  PanZk.ZkLean.SemVmBookSound.tooth_hashEquiv_mismatched_hash_rejected_by_R10
  PanZk.ZkLean.SemVmBookSound.zlCheckNatMulSrc_eval_sound
  PanZk.ZkLean.SemVmBookSound.tooth_r14_nat_mul_even_prodHi_traps
  PanZk.ZkLean.SemVmBookSound.tooth_r14_nat_mul_odd_prodHi_traps
  PanZk.ZkLean.SemVmBookSound.tooth_r14_nat_mul_u64max_traps
