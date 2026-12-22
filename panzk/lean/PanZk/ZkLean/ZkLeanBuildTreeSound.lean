import PanZk.ZkLean.SemVmBookSoundBase

/-!
# `PanZk.ZkLean.ZkLeanBuildTreeSound`: `R_4` (`zlBuildTableTreeSrc`) `[C-01]` & Table Freeze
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
set_option maxHeartbeats 400000

def ValidBuildTableTree (mem : Heap) (a0 bundlePtr : BitVec 64) (CallOk : SRec → Prop) : Prop :=
  let kind := (a0 &&& 0xFF#64).toNat
  let depth := ((a0 >>> 8) &&& 0xFF#64).toNat
  let baseIdx := ((a0 >>> 16) &&& 0xFFFFFFFF#64).toNat
  let (depthsWord, countsWord) := mem (bundlePtr + 10#64)
  let fullDepth :=
    if kind = 0 then ((depthsWord >>> 8) &&& 0xFF#64).toNat
    else if kind = 1 then ((depthsWord >>> 16) &&& 0xFF#64).toNat
    else if kind = 2 then ((depthsWord >>> 24) &&& 0xFF#64).toNat
    else ((depthsWord >>> 32) &&& 0xFF#64).toNat
  let cnt :=
    if kind = 0 then (countsWord &&& 0xFFFF#64).toNat
    else if kind = 1 then ((countsWord >>> 16) &&& 0xFFFF#64).toNat
    else if kind = 2 then ((countsWord >>> 32) &&& 0xFFFF#64).toNat
    else (countsWord >>> 48).toNat
  kind < 4 ∧
  depth < 30 ∧
  fullDepth < 30 ∧
  depth ≤ fullDepth ∧
  cnt ≤ 2 ^ fullDepth ∧
  (0 < depth →
    let d1 := BitVec.ofNat 64 (depth - 1)
    let kd := (a0 &&& 0xFF#64) ||| (d1 <<< 8)
    let bBv := (a0 >>> 16) &&& 0xFFFFFFFF#64
    let rBv := bBv + BitVec.ofNat 64 (2 ^ (depth - 1))
    (∃ f1 ret1 f2, CallOk ⟨4#64, kd ||| (bBv <<< 16), bundlePtr, f1, ret1, f2, 0#64, []⟩) ∧
    (rBv.toNat < cnt ∨ a0 &&& 0xFF#64 = 3#64 →
      ∃ f1 ret2 f2, CallOk ⟨4#64, kd ||| (rBv <<< 16), bundlePtr, f1, ret2, f2, 0#64, []⟩)) ∧
  (depth = 0 → baseIdx < cnt →
    let arrsPtr := (mem (bundlePtr + 11#64)).1
    let arr :=
      if kind = 0 then (mem arrsPtr).1
      else if kind = 1 then (mem arrsPtr).2
      else if kind = 2 then (mem (arrsPtr + 1#64)).1
      else (mem (arrsPtr + 1#64)).2
    let (regId, itemPtr) := mem (arr + BitVec.ofNat 64 baseIdx)
    (kind = 0 →
      regId = 5#64 ∧
      ((mem itemPtr).1 &&& 0xFFFFFFFF#64) = BitVec.ofNat 64 baseIdx ∧
      ∃ f1 certPair f2,
        CallOk ⟨regId, itemPtr, bundlePtr, f1, certPair, f2, 0#64, []⟩ ∧
        let tabDPtr := (mem ((mem (bundlePtr + 2#64)).1 + BitVec.ofNat 64 baseIdx)).2
        tabDPtr.getLsbD 0 = false ∧
        readHash4 mem (mem certPair).1 = readHash4 mem tabDPtr ∧
        readHash4 mem (mem certPair).2 = readHash4 mem (tabDPtr + 2#64)) ∧
    (kind = 1 →
      (regId = 6#64 ∨ regId = 7#64) ∧
      ((mem itemPtr).1 &&& 0xFFFFFFFF#64) = BitVec.ofNat 64 baseIdx ∧
      ∃ f1 certPair f2,
        CallOk ⟨regId, itemPtr, bundlePtr, f1, certPair, f2, 0#64, []⟩ ∧
        let tabDPtr := (mem ((mem (bundlePtr + 2#64)).2 + BitVec.ofNat 64 baseIdx)).2
        tabDPtr.getLsbD 0 = false ∧
        readHash4 mem (mem certPair).1 = readHash4 mem tabDPtr ∧
        readHash4 mem (mem certPair).2 = readHash4 mem (tabDPtr + 2#64)) ∧
    (kind = 2 →
      (regId = 8#64 ∨ regId = 9#64 ∨ regId = 10#64 ∨ regId = 11#64 ∨ regId = 14#64) ∧
      ∃ f1 factPtr f2,
        CallOk ⟨regId, itemPtr, bundlePtr, f1, factPtr, f2, 0#64, []⟩ ∧
        let tabFPtr := (mem ((mem (bundlePtr + 3#64)).1 + BitVec.ofNat 64 baseIdx)).2
        tabFPtr.getLsbD 0 = false ∧
        readHash4 mem factPtr = readHash4 mem tabFPtr))

private theorem mux_true_eq {m a b : BitVec 64} (hm : m.getLsbD 0 = true) :
    muxVal64 m a b = a := by
  unfold muxVal64; rw [hm]; rfl

private theorem mux_false_eq {m a b : BitVec 64} (hm : m.getLsbD 0 = false) :
    muxVal64 m a b = b := by
  unfold muxVal64; rw [hm]; rfl

private theorem if_true_eq {α : Type} {c : Bool} {a b : α} (hc : c = true) :
    (if c = true then a else b) = a := by
  rw [hc]; rfl

private theorem isZeroMask_self_bit0 (x : BitVec 64) :
    (isZeroMask64 (x ^^^ x)).getLsbD 0 = true := by
  rw [BitVec.xor_self]; decide

private theorem isZeroMask_eq_bit0 {x y : BitVec 64} (h : x = y) :
    (isZeroMask64 (x ^^^ y)).getLsbD 0 = true := by
  subst h; exact isZeroMask_self_bit0 x

private theorem isZeroMask_ne_bit0 {x y : BitVec 64} (h : x = y → False) :
    (isZeroMask64 (x ^^^ y)).getLsbD 0 = false := by
  change (maskOf (decide ((x ^^^ y) = 0#64))).getLsbD 0 = false
  rw [maskOf_getLsbD_zero, decide_eq_false_iff_not]
  intro hz
  exact h (by simpa [BitVec.xor_eq_zero_iff] using hz)

private theorem eq_of_if_true_both {α : Type} {c : Bool} {a b d : α}
    (hc : c = true) (h : (if c = true then a else d) = (if c = true then b else d)) :
    a = b := by
  rw [hc] at h; simpa only [↓reduceIte] using h

private theorem mk_g3 {A B C : Prop} [dA : Decidable A] [dB : Decidable B] [dC : Decidable C]
    (ha : A) (hb : B) (hc : C) : ((@decide A dA && @decide B dB) && @decide C dC) = true := by
  rw [decide_eq_true ha, decide_eq_true hb, decide_eq_true hc]; rfl

private theorem mk_g3_orL {A B C : Prop} [dA : Decidable A] [dB : Decidable B] [dC : Decidable C]
    (r : Bool) (ha : A) (hb : B) (hc : C) :
    (((@decide A dA && @decide B dB) && @decide C dC) || r) = true := by
  rw [mk_g3 ha hb hc]; rfl

private theorem mk_g3_orR {A B C : Prop} [dA : Decidable A] [dB : Decidable B] [dC : Decidable C]
    (l : Bool) (ha : A) (hb : B) (hc : C) :
    (l || ((@decide A dA && @decide B dB) && @decide C dC)) = true := by
  rw [mk_g3 ha hb hc, Bool.or_true]

private theorem ltuMask_bit0_true {x y : BitVec 64} (h : x.toNat < y.toNat) :
    (ltuMask64 x y).getLsbD 0 = true := by
  change (maskOf (decide (x.toNat < y.toNat))).getLsbD 0 = true
  rw [maskOf_getLsbD_zero, decide_eq_true_eq]; exact h

private theorem bv64_sub_one_of_pos {x : BitVec 64} (hpos : 0 < x.toNat) :
    x - 1#64 = BitVec.ofNat 64 (x.toNat - 1) := by
  apply BitVec.eq_of_toNat_eq
  have hlt := x.isLt
  have hmod : (x.toNat - 1) % 2 ^ 64 = x.toNat - 1 := Nat.mod_eq_of_lt (by omega)
  rw [BitVec.toNat_ofNat, hmod, BitVec.toNat_sub]
  change (2 ^ 64 - 1 + x.toNat) % 2 ^ 64 = x.toNat - 1
  omega

private theorem pow2Shift5_step_eq
    (d one two b0 s0 d1 b1 s0s s1 d2 b2 s1s s2 d3 b3 s2s s3 d4 b4 s3s s4 : BitVec 64)
    (h1 : one = 1#64) (h2 : two = 2#64)
    (hb0 : b0 = maskOf (d.getLsbD 0)) (hs0 : s0 = muxVal64 b0 two one)
    (hd1 : d1 = ShiftOp.eval (.srl 1) d) (hb1 : b1 = maskOf (d1.getLsbD 0))
    (hs0s : s0s = ShiftOp.eval (.sll 2) s0) (hs1 : s1 = muxVal64 b1 s0s s0)
    (hd2 : d2 = ShiftOp.eval (.srl 2) d) (hb2 : b2 = maskOf (d2.getLsbD 0))
    (hs1s : s1s = ShiftOp.eval (.sll 4) s1) (hs2 : s2 = muxVal64 b2 s1s s1)
    (hd3 : d3 = ShiftOp.eval (.srl 3) d) (hb3 : b3 = maskOf (d3.getLsbD 0))
    (hs2s : s2s = ShiftOp.eval (.sll 8) s2) (hs3 : s3 = muxVal64 b3 s2s s2)
    (hd4 : d4 = ShiftOp.eval (.srl 4) d) (hb4 : b4 = maskOf (d4.getLsbD 0))
    (hs3s : s3s = ShiftOp.eval (.sll 16) s3) (hs4 : s4 = muxVal64 b4 s3s s3) :
    s4 = pow2Shift5Val d := by
  subst h1 h2 hb0 hs0 hd1 hb1 hs0s hs1 hd2 hb2 hs1s hs2 hd3 hb3 hs2s hs3 hd4 hb4 hs3s hs4
  rfl

/-- **Kernel-Verified `evalSrc → ValidBuildTableTree` Soundness for `zlBuildTableTreeSrc` (`R_4`):** -/
theorem zlBuildTableTreeSrc_eval_sound
    (mem : Heap) (sponge : SpongeRel) (CallOk : SRec → Prop)
    (a0 bundlePtr fuelIn : BitVec 64) (rs : List Reply)
    (hok : (evalSrc zlBuildTableTreeSrc a0 bundlePtr fuelIn [] rs).status = 0#64)
    (hlog : ∀ qr ∈ (evalSrc zlBuildTableTreeSrc a0 bundlePtr fuelIn [] rs).log,
      EnvLogOk mem sponge CallOk qr) :
    ValidBuildTableTree mem a0 bundlePtr CallOk := by
  apply evalSrc_of_opsBWP0 zlBuildTableTreeSrc (by decide +kernel) mem sponge CallOk
    a0 bundlePtr fuelIn rs (fun _ => ValidBuildTableTree mem a0 bundlePtr CallOk) ?_ hok hlog
  sop_bvcgen
  sop_norm_traps
  have hv10 : v10 = (a0 >>> 8) &&& 0xFF#64 := rfl
  have hv8  : v8 = a0 &&& 0xFF#64 := rfl
  have hv12 : v12 = (a0 >>> 16) &&& 0xFFFFFFFF#64 := rfl
  have hv4  : v4 = 4#64 := rfl
  have hv86 : v86 = ((a0 >>> 8) &&& 0xFF#64) - 1#64 := rfl
  have hDepthLt30 : ((a0 >>> 8) &&& 0xFF#64).toNat < 30 := by
    have h := hn1; rw [hv10] at h; exact h
  have hFdWireLt30 : v52.toNat < 30 := hn3
  have hDLeWire : ((a0 >>> 8) &&& 0xFF#64).toNat ≤ v52.toNat := by
    have h := of_decide_eq_true hn4; rw [hv10] at h; exact h
  have h78 : v78 = pow2Shift5Val v52 :=
    pow2Shift5_step_eq v52 v59 v60 v61 v62 v63 v64 v65 v66 v67 v68 v69 v70 v71 v72 v73 v74 v75 v76 v77 v78
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  have h106 : v106 = pow2Shift5Val v86 :=
    pow2Shift5_step_eq v86 v87 v88 v89 v90 v91 v92 v93 v94 v95 v96 v97 v98 v99 v100 v101 v102 v103 v104 v105 v106
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  have h112 : v112 = ((a0 &&& 0xFF#64) ||| (v86 <<< 8)) ||| (((a0 >>> 16) &&& 0xFFFFFFFF#64) <<< 16) := rfl
  have h113 : v113 = ((a0 &&& 0xFF#64) ||| (v86 <<< 8)) |||
      ((((a0 >>> 16) &&& 0xFFFFFFFF#64) + v106) <<< 16) := rfl
  have hCntLeWire : v55.toNat ≤ 2 ^ v52.toNat := by
    have h5 := of_decide_eq_true hn5
    rw [h78, pow2Shift5Val_toNat hFdWireLt30] at h5
    exact h5
  have hbBv : BitVec.ofNat 64 ((a0 >>> 16) &&& 0xFFFFFFFF#64).toNat = ((a0 >>> 16) &&& 0xFFFFFFFF#64) :=
    bv64_ofNat_toNat _
  have hkValid : (a0 &&& 0xFF#64) = 0#64 ∨ (a0 &&& 0xFF#64) = 1#64 ∨
      (a0 &&& 0xFF#64) = 2#64 ∨ (a0 &&& 0xFF#64) = 3#64 := by
    have h := hn2
    rw [hv8] at h
    simp only [Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h with (h | h) | (h | h)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))
  have hBranchBoth : 0 < ((a0 >>> 8) &&& 0xFF#64).toNat →
      let d1 := BitVec.ofNat 64 (((a0 >>> 8) &&& 0xFF#64).toNat - 1)
      let kd := (a0 &&& 0xFF#64) ||| (d1 <<< 8)
      let bBv := (a0 >>> 16) &&& 0xFFFFFFFF#64
      let rBv := bBv + BitVec.ofNat 64 (2 ^ (((a0 >>> 8) &&& 0xFF#64).toNat - 1))
      (∃ f1 ret1 f2, CallOk ⟨4#64, kd ||| (bBv <<< 16), bundlePtr, f1, ret1, f2, 0#64, []⟩) ∧
      (rBv.toNat < v55.toNat ∨ a0 &&& 0xFF#64 = 3#64 →
        ∃ f1 ret2 f2, CallOk ⟨4#64, kd ||| (rBv <<< 16), bundlePtr, f1, ret2, f2, 0#64, []⟩) := by
    intro hdPos
    have hdNe : v10 ≠ 0#64 := by
      rw [hv10]; intro hz; rw [hz] at hdPos; exact Nat.not_lt_zero _ hdPos
    have hd1Eq : ((a0 >>> 8) &&& 0xFF#64) - 1#64 =
        BitVec.ofNat 64 (((a0 >>> 8) &&& 0xFF#64).toNat - 1) :=
      bv64_sub_one_of_pos hdPos
    have hd1Lt30 : (((a0 >>> 8) &&& 0xFF#64) - 1#64).toNat < 30 := by
      rw [hd1Eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
    have hhalfEq : pow2Shift5Val (((a0 >>> 8) &&& 0xFF#64) - 1#64) =
        BitVec.ofNat 64 (2 ^ (((a0 >>> 8) &&& 0xFF#64).toNat - 1)) := by
      apply BitVec.eq_of_toNat_eq
      rw [pow2Shift5Val_toNat hd1Lt30, hd1Eq, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega), BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) (by omega))]
    have cL := he6 (decide_eq_true hdNe)
    rw [hv4, h112, hv86, hd1Eq] at cL
    refine ⟨⟨_, _, _, cL⟩, ?_⟩
    intro hLive
    have hRight : v8 = 3#64 ∨ v107.toNat < v55.toNat := by
      change v8 = 3#64 ∨ (v12 + v106).toNat < _
      rw [hv8, hv12, h106, hv86, hhalfEq]
      exact hLive.symm
    have cR := he8 (by
      simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
      exact ⟨hdNe, hRight⟩)
    rw [hv4, h113, h106, hv86, hhalfEq, hd1Eq] at cR
    exact ⟨_, _, _, cR⟩
  clear h78 h106 h112 h113 hv86 hv4 hn1 hn2 hn3 hn4 hn5 he6 he7 he8 he9
  dsimp only [ValidBuildTableTree]
  rcases hkValid with hk | hk | hk | hk
  · -- `kind = 0`:
    have hkNat : (a0 &&& 0xFF#64).toNat = 0 := by rw [hk]; rfl
    have hk8 : v8 = 0#64 := by rwa [hv8]
    have b19 : v19.getLsbD 0 = true := isZeroMask_eq_bit0 hk8
    have b21 : v21.getLsbD 0 = false := isZeroMask_ne_bit0 (by rw [hk8]; decide)
    have b25 : v25.getLsbD 0 = false := isZeroMask_ne_bit0 (by rw [hk8]; decide)
    have b27 : v27.getLsbD 0 = false := isZeroMask_ne_bit0 (by rw [hk8]; decide)
    have b29 : v29.getLsbD 0 = false := by
      change (v25 ||| v27).getLsbD 0 = false; rw [BitVec.getLsbD_or, b25, b27]; rfl
    have hv52 : v52 = ((mem (bundlePtr + 10#64)).1 >>> 8) &&& 0xFF#64 := by
      change muxVal64 v29 v51 v50 = _; rw [mux_false_eq b29]
      change muxVal64 v21 v39 v37 = _; rw [mux_false_eq b21]; rfl
    have hv55 : v55 = (mem (bundlePtr + 10#64)).2 &&& 0xFFFF#64 := by
      change muxVal64 v29 v54 v53 = _; rw [mux_false_eq b29]
      change muxVal64 v21 v46 v44 = _; rw [mux_false_eq b21]
    rw [hv52] at hFdWireLt30 hDLeWire hCntLeWire
    rw [hv55] at hCntLeWire hBranchBoth
    simp only [hkNat, ↓reduceIte, reduceCtorEq]
    refine ⟨by decide, hDepthLt30, hFdWireLt30, hDLeWire, hCntLeWire, hBranchBoth, ?_⟩
    intro hdZero hInB
    have hd0W : v10 = 0#64 := by rw [hv10]; exact BitVec.eq_of_toNat_eq hdZero
    have hlt55 : v12.toNat < v55.toNat := by rwa [hv12, hv55]
    have b14 : v14.getLsbD 0 = true := by
      change (isZeroMask64 v10).getLsbD 0 = true; rw [hd0W]; decide
    have b147 : v147.getLsbD 0 = true := ltuMask_bit0_true hlt55
    have b148 : v148.getLsbD 0 = true := by
      change (v14 &&& v147).getLsbD 0 = true; rw [BitVec.getLsbD_and, b14, b147]; rfl
    have b156 : v156.getLsbD 0 = true := by
      change (v148 &&& v19).getLsbD 0 = true; rw [BitVec.getLsbD_and, b148, b19]; rfl
    have b158 : v158.getLsbD 0 = true := by
      change (v156 ||| v157).getLsbD 0 = true; rw [BitVec.getLsbD_or, b156]; rfl
    have hv136 : v136 = (mem (bundlePtr + 11#64)).1 := if_true_eq b14
    have hv146 : v146 = (mem (mem (bundlePtr + 11#64)).1).1 := by
      change muxVal64 v29 v145 v144 = _; rw [mux_false_eq b29]
      change muxVal64 v21 v139 v138 = _; rw [mux_false_eq b21]
      change (if v14.getLsbD 0 = true then (mem v136).1 else 0#64) = _
      rw [if_true_eq b14, hv136]
    have hv153 : v153 = (mem (mem (bundlePtr + 11#64)).1).1 + BitVec.ofNat 64 ((a0 >>> 16) &&& 0xFFFFFFFF#64).toNat := by
      change v146 + v12 = _; rw [hv146, hv12, hbBv]
    have hv154 : v154 = (mem ((mem (mem (bundlePtr + 11#64)).1).1 + BitVec.ofNat 64 ((a0 >>> 16) &&& 0xFFFFFFFF#64).toNat)).1 := by
      change (if v148.getLsbD 0 = true then (mem v153).1 else 0#64) = _; rw [if_true_eq b148, hv153]
    have hv155 : v155 = (mem ((mem (mem (bundlePtr + 11#64)).1).1 + BitVec.ofNat 64 ((a0 >>> 16) &&& 0xFFFFFFFF#64).toNat)).2 := by
      change (if v148.getLsbD 0 = true then (mem v153).2 else 0#64) = _; rw [if_true_eq b148, hv153]
    have hv176 : v176 = (mem v155).1 &&& 0xFFFFFFFF#64 := by
      change v174 &&& v7 = _; change (if v158.getLsbD 0 = true then (mem v155).1 else 0#64) &&& 0xFFFFFFFF#64 = _
      rw [if_true_eq b158]
    have hv181 : v181 = (mem v180).1 := if_true_eq b158
    have hv182 : v182 = (mem v180).2 := if_true_eq b158
    have hv187 : v187 = (mem (bundlePtr + 2#64)).1 := by
      change muxVal64 v21 v186 v185 = _; rw [mux_false_eq b21]; exact if_true_eq b158
    have hv190 : v190 = (mem ((mem (bundlePtr + 2#64)).1 + BitVec.ofNat 64 ((a0 >>> 16) &&& 0xFFFFFFFF#64).toNat)).2 := by
      change (if v158.getLsbD 0 = true then (mem (v187 + v12)).2 else 0#64) = _
      rw [if_true_eq b158, hv187, hv12, hbBv]
    refine ⟨fun _ => ?_, fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
    have r5 := hn16 (mk_g3 hd0W hlt55 hk8); rw [hv154] at r5
    have idxEq := hn18 (mk_g3_orL _ hd0W hlt55 hk8); rw [hv176, hv12, ← hbBv, hv155] at idxEq
    have call19 := he19 (mk_g3_orL _ hd0W hlt55 hk8); rw [hv154, hv155] at call19
    have even21 := hn21 (mk_g3_orL _ hd0W hlt55 hk8)
    have hb0 : v190.getLsbD 0 = false := by
      have h := congrArg (fun w : BitVec 64 => w.getLsbD 0) even21
      change (maskOf (v190.getLsbD 0)).getLsbD 0 = (0#64 : BitVec 64).getLsbD 0 at h
      rw [maskOf_getLsbD_zero] at h; exact h
    obtain ⟨a0eq, a1eq, a2eq, a3eq⟩ := hn22 (mk_g3_orL _ hd0W hlt55 hk8)
    obtain ⟨b0eq, b1eq, b2eq, b3eq⟩ := hn23 (mk_g3_orL _ hd0W hlt55 hk8)
    have hH0 : readHash4 mem v181 = readHash4 mem v190 :=
      hash256_of_words (eq_of_if_true_both b158 a0eq) (eq_of_if_true_both b158 a1eq)
        (eq_of_if_true_both b158 a2eq) (eq_of_if_true_both b158 a3eq)
    have hH1 : readHash4 mem v182 = readHash4 mem (v190 + 2#64) :=
      hash256_of_words (eq_of_if_true_both b158 b0eq) (eq_of_if_true_both b158 b1eq)
        (eq_of_if_true_both b158 b2eq) (eq_of_if_true_both b158 b3eq)
    rw [hv181, hv190] at hH0
    rw [hv182, hv190] at hH1
    rw [hv190] at hb0
    exact ⟨r5, idxEq, _, _, _, call19, hb0, hH0, hH1⟩
  · -- `kind = 1`:
    have hkNat : (a0 &&& 0xFF#64).toNat = 1 := by rw [hk]; rfl
    have hk8 : v8 = 1#64 := by rwa [hv8]
    have b21 : v21.getLsbD 0 = true := isZeroMask_eq_bit0 hk8
    have b25 : v25.getLsbD 0 = false := isZeroMask_ne_bit0 (by rw [hk8]; decide)
    have b27 : v27.getLsbD 0 = false := isZeroMask_ne_bit0 (by rw [hk8]; decide)
    have b29 : v29.getLsbD 0 = false := by
      change (v25 ||| v27).getLsbD 0 = false; rw [BitVec.getLsbD_or, b25, b27]; rfl
    have hv52 : v52 = ((mem (bundlePtr + 10#64)).1 >>> 16) &&& 0xFF#64 := by
      change muxVal64 v29 v51 v50 = _; rw [mux_false_eq b29]
      change muxVal64 v21 v39 v37 = _; rw [mux_true_eq b21]; rfl
    have hv55 : v55 = ((mem (bundlePtr + 10#64)).2 >>> 16) &&& 0xFFFF#64 := by
      change muxVal64 v29 v54 v53 = _; rw [mux_false_eq b29]
      change muxVal64 v21 v46 v44 = _; rw [mux_true_eq b21]; rfl
    rw [hv52] at hFdWireLt30 hDLeWire hCntLeWire
    rw [hv55] at hCntLeWire hBranchBoth
    simp only [hkNat, ↓reduceIte, reduceCtorEq]
    refine ⟨by decide, hDepthLt30, hFdWireLt30, hDLeWire, hCntLeWire, hBranchBoth, ?_⟩
    intro hdZero hInB
    have hd0W : v10 = 0#64 := by rw [hv10]; exact BitVec.eq_of_toNat_eq hdZero
    have hlt55 : v12.toNat < v55.toNat := by rwa [hv12, hv55]
    have b14 : v14.getLsbD 0 = true := by
      change (isZeroMask64 v10).getLsbD 0 = true; rw [hd0W]; decide
    have b147 : v147.getLsbD 0 = true := ltuMask_bit0_true hlt55
    have b148 : v148.getLsbD 0 = true := by
      change (v14 &&& v147).getLsbD 0 = true; rw [BitVec.getLsbD_and, b14, b147]; rfl
    have b157 : v157.getLsbD 0 = true := by
      change (v148 &&& v21).getLsbD 0 = true; rw [BitVec.getLsbD_and, b148, b21]; rfl
    have b158 : v158.getLsbD 0 = true := by
      change (v156 ||| v157).getLsbD 0 = true; rw [BitVec.getLsbD_or, b157, Bool.or_true]
    have hv136 : v136 = (mem (bundlePtr + 11#64)).1 := if_true_eq b14
    have hv146 : v146 = (mem (mem (bundlePtr + 11#64)).1).2 := by
      change muxVal64 v29 v145 v144 = _; rw [mux_false_eq b29]
      change muxVal64 v21 v139 v138 = _; rw [mux_true_eq b21]
      change (if v14.getLsbD 0 = true then (mem v136).2 else 0#64) = _
      rw [if_true_eq b14, hv136]
    have hv153 : v153 = (mem (mem (bundlePtr + 11#64)).1).2 + BitVec.ofNat 64 ((a0 >>> 16) &&& 0xFFFFFFFF#64).toNat := by
      change v146 + v12 = _; rw [hv146, hv12, hbBv]
    have hv154 : v154 = (mem ((mem (mem (bundlePtr + 11#64)).1).2 + BitVec.ofNat 64 ((a0 >>> 16) &&& 0xFFFFFFFF#64).toNat)).1 := by
      change (if v148.getLsbD 0 = true then (mem v153).1 else 0#64) = _; rw [if_true_eq b148, hv153]
    have hv155 : v155 = (mem ((mem (mem (bundlePtr + 11#64)).1).2 + BitVec.ofNat 64 ((a0 >>> 16) &&& 0xFFFFFFFF#64).toNat)).2 := by
      change (if v148.getLsbD 0 = true then (mem v153).2 else 0#64) = _; rw [if_true_eq b148, hv153]
    have hv176 : v176 = (mem v155).1 &&& 0xFFFFFFFF#64 := by
      change v174 &&& v7 = _; change (if v158.getLsbD 0 = true then (mem v155).1 else 0#64) &&& 0xFFFFFFFF#64 = _
      rw [if_true_eq b158]
    have hv181 : v181 = (mem v180).1 := if_true_eq b158
    have hv182 : v182 = (mem v180).2 := if_true_eq b158
    have hv187 : v187 = (mem (bundlePtr + 2#64)).2 := by
      change muxVal64 v21 v186 v185 = _; rw [mux_true_eq b21]; exact if_true_eq b158
    have hv190 : v190 = (mem ((mem (bundlePtr + 2#64)).2 + BitVec.ofNat 64 ((a0 >>> 16) &&& 0xFFFFFFFF#64).toNat)).2 := by
      change (if v158.getLsbD 0 = true then (mem (v187 + v12)).2 else 0#64) = _
      rw [if_true_eq b158, hv187, hv12, hbBv]
    refine ⟨fun h => absurd h (by decide), fun _ => ?_, fun h => absurd h (by decide)⟩
    have r67 : v154 = 6#64 ∨ v154 = 7#64 := by
      have h := hn17 (mk_g3 hd0W hlt55 hk8); simpa only [Bool.or_eq_true, decide_eq_true_eq] using h
    rw [hv154] at r67
    have idxEq := hn18 (mk_g3_orR _ hd0W hlt55 hk8); rw [hv176, hv12, ← hbBv, hv155] at idxEq
    have call19 := he19 (mk_g3_orR _ hd0W hlt55 hk8); rw [hv154, hv155] at call19
    have even21 := hn21 (mk_g3_orR _ hd0W hlt55 hk8)
    have hb0 : v190.getLsbD 0 = false := by
      have h := congrArg (fun w : BitVec 64 => w.getLsbD 0) even21
      change (maskOf (v190.getLsbD 0)).getLsbD 0 = (0#64 : BitVec 64).getLsbD 0 at h
      rw [maskOf_getLsbD_zero] at h; exact h
    obtain ⟨a0eq, a1eq, a2eq, a3eq⟩ := hn22 (mk_g3_orR _ hd0W hlt55 hk8)
    obtain ⟨b0eq, b1eq, b2eq, b3eq⟩ := hn23 (mk_g3_orR _ hd0W hlt55 hk8)
    have hH0 : readHash4 mem v181 = readHash4 mem v190 :=
      hash256_of_words (eq_of_if_true_both b158 a0eq) (eq_of_if_true_both b158 a1eq)
        (eq_of_if_true_both b158 a2eq) (eq_of_if_true_both b158 a3eq)
    have hH1 : readHash4 mem v182 = readHash4 mem (v190 + 2#64) :=
      hash256_of_words (eq_of_if_true_both b158 b0eq) (eq_of_if_true_both b158 b1eq)
        (eq_of_if_true_both b158 b2eq) (eq_of_if_true_both b158 b3eq)
    rw [hv181, hv190] at hH0
    rw [hv182, hv190] at hH1
    rw [hv190] at hb0
    exact ⟨r67, idxEq, _, _, _, call19, hb0, hH0, hH1⟩
  · -- `kind = 2`:
    have hkNat : (a0 &&& 0xFF#64).toNat = 2 := by rw [hk]; rfl
    have hk8 : v8 = 2#64 := by rwa [hv8]
    have b25 : v25.getLsbD 0 = true := isZeroMask_eq_bit0 hk8
    have b27 : v27.getLsbD 0 = false := isZeroMask_ne_bit0 (by rw [hk8]; decide)
    have b29 : v29.getLsbD 0 = true := by
      change (v25 ||| v27).getLsbD 0 = true; rw [BitVec.getLsbD_or, b25]; rfl
    have hv52 : v52 = ((mem (bundlePtr + 10#64)).1 >>> 24) &&& 0xFF#64 := by
      change muxVal64 v29 v51 v50 = _; rw [mux_true_eq b29]
      change muxVal64 v27 v43 v41 = _; rw [mux_false_eq b27]; rfl
    have hv55 : v55 = ((mem (bundlePtr + 10#64)).2 >>> 32) &&& 0xFFFF#64 := by
      change muxVal64 v29 v54 v53 = _; rw [mux_true_eq b29]
      change muxVal64 v27 v49 v48 = _; rw [mux_false_eq b27]; rfl
    rw [hv52] at hFdWireLt30 hDLeWire hCntLeWire
    rw [hv55] at hCntLeWire hBranchBoth
    simp only [hkNat, ↓reduceIte, reduceCtorEq]
    refine ⟨by decide, hDepthLt30, hFdWireLt30, hDLeWire, hCntLeWire, hBranchBoth, ?_⟩
    intro hdZero hInB
    have hd0W : v10 = 0#64 := by rw [hv10]; exact BitVec.eq_of_toNat_eq hdZero
    have hlt55 : v12.toNat < v55.toNat := by rwa [hv12, hv55]
    have b14 : v14.getLsbD 0 = true := by
      change (isZeroMask64 v10).getLsbD 0 = true; rw [hd0W]; decide
    have b147 : v147.getLsbD 0 = true := ltuMask_bit0_true hlt55
    have b148 : v148.getLsbD 0 = true := by
      change (v14 &&& v147).getLsbD 0 = true; rw [BitVec.getLsbD_and, b14, b147]; rfl
    have b159 : v159.getLsbD 0 = true := by
      change (v148 &&& v25).getLsbD 0 = true; rw [BitVec.getLsbD_and, b148, b25]; rfl
    have hv136 : v136 = (mem (bundlePtr + 11#64)).1 := if_true_eq b14
    have hv146 : v146 = (mem ((mem (bundlePtr + 11#64)).1 + 1#64)).1 := by
      change muxVal64 v29 v145 v144 = _; rw [mux_true_eq b29]
      change muxVal64 v27 v143 v142 = _; rw [mux_false_eq b27]
      change (if v14.getLsbD 0 = true then (mem (v136 + 1#64)).1 else 0#64) = _
      rw [if_true_eq b14, hv136]
    have hv153 : v153 = (mem ((mem (bundlePtr + 11#64)).1 + 1#64)).1 + BitVec.ofNat 64 ((a0 >>> 16) &&& 0xFFFFFFFF#64).toNat := by
      change v146 + v12 = _; rw [hv146, hv12, hbBv]
    have hv154 : v154 = (mem ((mem ((mem (bundlePtr + 11#64)).1 + 1#64)).1 + BitVec.ofNat 64 ((a0 >>> 16) &&& 0xFFFFFFFF#64).toNat)).1 := by
      change (if v148.getLsbD 0 = true then (mem v153).1 else 0#64) = _; rw [if_true_eq b148, hv153]
    have hv155 : v155 = (mem ((mem ((mem (bundlePtr + 11#64)).1 + 1#64)).1 + BitVec.ofNat 64 ((a0 >>> 16) &&& 0xFFFFFFFF#64).toNat)).2 := by
      change (if v148.getLsbD 0 = true then (mem v153).2 else 0#64) = _; rw [if_true_eq b148, hv153]
    have hv255 : v255 = (mem (bundlePtr + 3#64)).1 := if_true_eq b159
    have hv259 : v259 = (mem ((mem (bundlePtr + 3#64)).1 + BitVec.ofNat 64 ((a0 >>> 16) &&& 0xFFFFFFFF#64).toNat)).2 := by
      change (if v159.getLsbD 0 = true then (mem (v255 + v12)).2 else 0#64) = _
      rw [if_true_eq b159, hv255, hv12, hbBv]
    refine ⟨fun h => absurd h (by decide), fun h => absurd h (by decide), fun _ => ?_⟩
    have rFact : v154 = 8#64 ∨ v154 = 9#64 ∨ v154 = 10#64 ∨ v154 = 11#64 ∨ v154 = 14#64 := by
      have hr5 := hn24 (mk_g3 hd0W hlt55 hk8)
      simp only [Bool.or_eq_true, decide_eq_true_eq] at hr5
      rcases hr5 with ((h | h) | (h | h)) | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
    rw [hv154] at rFact
    have call25 := he25 (mk_g3 hd0W hlt55 hk8); rw [hv154, hv155] at call25
    have even27 := hn27 (mk_g3 hd0W hlt55 hk8)
    have hb0 : v259.getLsbD 0 = false := by
      have h := congrArg (fun w : BitVec 64 => w.getLsbD 0) even27
      change (maskOf (v259.getLsbD 0)).getLsbD 0 = (0#64 : BitVec 64).getLsbD 0 at h
      rw [maskOf_getLsbD_zero] at h; exact h
    obtain ⟨a0eq, a1eq, a2eq, a3eq⟩ := hn28 (mk_g3 hd0W hlt55 hk8)
    have hH0 : readHash4 mem v252 = readHash4 mem v259 :=
      hash256_of_words (eq_of_if_true_both b159 a0eq) (eq_of_if_true_both b159 a1eq)
        (eq_of_if_true_both b159 a2eq) (eq_of_if_true_both b159 a3eq)
    rw [hv259] at hH0 hb0
    exact ⟨rFact, _, _, _, call25, hb0, hH0⟩
  · -- `kind = 3`:
    have hkNat : (a0 &&& 0xFF#64).toNat = 3 := by rw [hk]; rfl
    have hk8 : v8 = 3#64 := by rwa [hv8]
    have b27 : v27.getLsbD 0 = true := isZeroMask_eq_bit0 hk8
    have b29 : v29.getLsbD 0 = true := by
      change (v25 ||| v27).getLsbD 0 = true; rw [BitVec.getLsbD_or, b27, Bool.or_true]
    have hv52 : v52 = ((mem (bundlePtr + 10#64)).1 >>> 32) &&& 0xFF#64 := by
      change muxVal64 v29 v51 v50 = _; rw [mux_true_eq b29]
      change muxVal64 v27 v43 v41 = _; rw [mux_true_eq b27]; rfl
    have hv55 : v55 = (mem (bundlePtr + 10#64)).2 >>> 48 := by
      change muxVal64 v29 v54 v53 = _; rw [mux_true_eq b29]
      change muxVal64 v27 v49 v48 = _; rw [mux_true_eq b27]; rfl
    rw [hv52] at hFdWireLt30 hDLeWire hCntLeWire
    rw [hv55] at hCntLeWire hBranchBoth
    simp only [hkNat, ↓reduceIte, reduceCtorEq]
    refine ⟨by decide, hDepthLt30, hFdWireLt30, hDLeWire, hCntLeWire, hBranchBoth, ?_⟩
    intro _ _
    exact ⟨fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide)⟩

def ZkLeanTableSlotCertified (mem : Heap) (bundlePtr : BitVec 64) (CallOk : SRec → Prop)
    (kind cnt idx : Nat) (_ptrVal : BitVec 64) : Prop :=
  idx < cnt →
    let arrsPtr := (mem (bundlePtr + 11#64)).1
    let arr :=
      if kind = 0 then (mem arrsPtr).1
      else if kind = 1 then (mem arrsPtr).2
      else if kind = 2 then (mem (arrsPtr + 1#64)).1
      else (mem (arrsPtr + 1#64)).2
    let (regId, itemPtr) := mem (arr + BitVec.ofNat 64 idx)
    (kind = 0 → regId = 5#64 ∧ ((mem itemPtr).1 &&& 0xFFFFFFFF#64) = BitVec.ofNat 64 idx ∧
      ∃ f1 cp f2, CallOk ⟨regId, itemPtr, bundlePtr, f1, cp, f2, 0#64, []⟩ ∧
      let tabDPtr := (mem ((mem (bundlePtr + 2#64)).1 + BitVec.ofNat 64 idx)).2
      tabDPtr.getLsbD 0 = false ∧
      readHash4 mem (mem cp).1 = readHash4 mem tabDPtr ∧
      readHash4 mem (mem cp).2 = readHash4 mem (tabDPtr + 2#64)) ∧
    (kind = 1 → (regId = 6#64 ∨ regId = 7#64) ∧ ((mem itemPtr).1 &&& 0xFFFFFFFF#64) = BitVec.ofNat 64 idx ∧
      ∃ f1 cp f2, CallOk ⟨regId, itemPtr, bundlePtr, f1, cp, f2, 0#64, []⟩ ∧
      let tabDPtr := (mem ((mem (bundlePtr + 2#64)).2 + BitVec.ofNat 64 idx)).2
      tabDPtr.getLsbD 0 = false ∧
      readHash4 mem (mem cp).1 = readHash4 mem tabDPtr ∧
      readHash4 mem (mem cp).2 = readHash4 mem (tabDPtr + 2#64)) ∧
    (kind = 2 → (regId = 8#64 ∨ regId = 9#64 ∨ regId = 10#64 ∨ regId = 11#64 ∨ regId = 14#64) ∧
      ∃ f1 fp f2, CallOk ⟨regId, itemPtr, bundlePtr, f1, fp, f2, 0#64, []⟩ ∧
      let tabFPtr := (mem ((mem (bundlePtr + 3#64)).1 + BitVec.ofNat 64 idx)).2
      tabFPtr.getLsbD 0 = false ∧
      readHash4 mem fp = readHash4 mem tabFPtr)

/-- Bit `i` of a 64-bit literal below `2 ^ i` is clear. -/
theorem getLsbD_ofNat_false_of_lt {n i : Nat} (hi : i < 64) (h : n < 2 ^ i) :
    (BitVec.ofNat 64 n).getLsbD i = false := by
  rw [BitVec.getLsbD_ofNat]
  simp only [hi, decide_true, Bool.true_and, Nat.testBit_lt_two_pow h]

/-- Bit `i` of the low-`k`-bit mask. -/
theorem getLsbD_mask_pow2 (k i : Nat) (_hk : k ≤ 64) (hi : i < 64) :
    (BitVec.ofNat 64 (2 ^ k - 1)).getLsbD i = decide (i < k) := by
  rw [BitVec.getLsbD_ofNat]
  simp only [hi, decide_true, Bool.true_and, Nat.testBit_two_pow_sub_one]

private theorem pack_kind_depth_base (kind depth baseIdx : Nat)
    (hk : kind < 4) (hd : depth < 30) (hb : baseIdx < 2 ^ 31) :
    let a0 := (BitVec.ofNat 64 kind ||| ((BitVec.ofNat 64 depth) <<< 8)) ||| ((BitVec.ofNat 64 baseIdx) <<< 16)
    (a0 &&& 0xFF#64) = BitVec.ofNat 64 kind ∧
    ((a0 >>> 8) &&& 0xFF#64) = BitVec.ofNat 64 depth ∧
    ((a0 >>> 16) &&& 0xFFFFFFFF#64) = BitVec.ofNat 64 baseIdx := by
  dsimp only
  have hm8 : (0xFF#64 : BitVec 64) = BitVec.ofNat 64 (2 ^ 8 - 1) := by decide
  have hm32 : (0xFFFFFFFF#64 : BitVec 64) = BitVec.ofNat 64 (2 ^ 32 - 1) := by decide
  refine ⟨?_, ?_, ?_⟩
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [hm8]
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
      getLsbD_mask_pow2 8 i (by decide) hi, hi, decide_true, Bool.true_and]
    by_cases h8 : i < 8
    · have h16 : i < 16 := by omega
      simp [h8, h16]
    · have hpow : 4 < 2 ^ i :=
        Nat.lt_of_lt_of_le (by decide : 4 < 2 ^ 8) (Nat.pow_le_pow_right (by decide) (by omega))
      rw [getLsbD_ofNat_false_of_lt hi (Nat.lt_trans hk hpow)]
      simp [h8]
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [hm8]
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_or,
      BitVec.getLsbD_shiftLeft, getLsbD_mask_pow2 8 i (by decide) hi]
    by_cases h8 : i < 8
    · have h8i : 8 + i < 64 := by omega
      have hge8 : ¬ (8 + i < 8) := by omega
      have hlt16 : 8 + i < 16 := by omega
      have hpow8 : 4 < 2 ^ (8 + i) :=
        Nat.lt_of_lt_of_le (by decide : 4 < 2 ^ 8) (Nat.pow_le_pow_right (by decide) (by omega))
      rw [getLsbD_ofNat_false_of_lt h8i (Nat.lt_trans hk hpow8)]
      simp [h8, h8i, hge8, hlt16]
    · have hpow : 30 < 2 ^ i :=
        Nat.lt_of_lt_of_le (by decide : 30 < 2 ^ 8) (Nat.pow_le_pow_right (by decide) (by omega))
      rw [getLsbD_ofNat_false_of_lt hi (Nat.lt_trans hd hpow)]
      simp [h8]
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [hm32]
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_or,
      BitVec.getLsbD_shiftLeft, getLsbD_mask_pow2 32 i (by decide) hi]
    by_cases h32 : i < 32
    · have h16i : 16 + i < 64 := by omega
      have hge8 : ¬ (16 + i < 8) := by omega
      have hge16 : ¬ (16 + i < 16) := by omega
      have hpow16 : 4 < 2 ^ (16 + i) :=
        Nat.lt_of_lt_of_le (by decide : 4 < 2 ^ 16) (Nat.pow_le_pow_right (by decide) (by omega))
      have hpowD : 30 < 2 ^ (8 + i) :=
        Nat.lt_of_lt_of_le (by decide : 30 < 2 ^ 8) (Nat.pow_le_pow_right (by decide) (by omega))
      have hSub8 : 16 + i - 8 = 8 + i := by omega
      rw [getLsbD_ofNat_false_of_lt h16i (Nat.lt_trans hk hpow16), hSub8,
          getLsbD_ofNat_false_of_lt (by omega) (Nat.lt_trans hd hpowD)]
      simp [h32, h16i, hge8, hge16]
    · have hpow : 2 ^ 31 ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (by omega)
      rw [getLsbD_ofNat_false_of_lt hi (Nat.lt_of_lt_of_le hb hpow)]
      simp [h32]

theorem zlBuildTableTree_range_sound
    (mem : Heap) (bundlePtr : BitVec 64) (CallOk : SRec → Prop)
    (hTreeOk : ∀ c : SRec, c.region = 4#64 → c.status = 0#64 → CallOk c →
      ValidBuildTableTree mem c.arg0 c.arg1 CallOk)
    (certArr : BitVec 64) (kind cnt : Nat) (hk : kind < 4) :
    ∀ (depth baseIdx : Nat),
      depth < 30 →
      baseIdx + 2 ^ depth ≤ 2 ^ 30 →
      ValidBuildTableTree mem
        ((BitVec.ofNat 64 kind ||| ((BitVec.ofNat 64 depth) <<< 8)) ||| ((BitVec.ofNat 64 baseIdx) <<< 16))
        bundlePtr CallOk →
      (let countsWord := (mem (bundlePtr + 10#64)).2
       cnt = if kind = 0 then (countsWord &&& 0xFFFF#64).toNat
             else if kind = 1 then ((countsWord >>> 16) &&& 0xFFFF#64).toNat
             else if kind = 2 then ((countsWord >>> 32) &&& 0xFFFF#64).toNat
             else (countsWord >>> 48).toNat) →
      CertifiedTableRange mem certArr baseIdx (baseIdx + 2 ^ depth) cnt
        (ZkLeanTableSlotCertified mem bundlePtr CallOk kind cnt)
  | 0, baseIdx, hd, hbound, hV, hCntEq => by
    have hb31 : baseIdx < 2 ^ 31 :=
      Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_right baseIdx _) hbound) (by decide)
    obtain ⟨pk, pd, pb⟩ := pack_kind_depth_base kind 0 baseIdx hk hd hb31
    dsimp only [ValidBuildTableTree] at hV
    rw [pk, pd, pb] at hV
    have hkNat : (BitVec.ofNat 64 kind).toNat = kind := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hk (by decide))]
    have hdNat : (BitVec.ofNat 64 0).toNat = 0 := rfl
    have hbNat : (BitVec.ofNat 64 baseIdx).toNat = baseIdx := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hb31 (by decide))]
    rw [hkNat, hdNat, hbNat] at hV
    intro idx hlo hhi hltCnt _
    have hIdxEq : idx = baseIdx := by simp [Nat.pow_zero] at hhi; omega
    subst hIdxEq
    have hLeaf := hV.2.2.2.2.2.2 rfl (hCntEq ▸ hltCnt)
    refine ⟨fun hk0 => ?_, fun hk1 => ?_, fun hk2 => ?_⟩
    · obtain ⟨hr, hix, f1, cp, f2, hc, hrest⟩ := hLeaf.1 hk0
      exact ⟨hr, hix, f1, cp, f2, hc, hrest⟩
    · obtain ⟨hr, hix, f1, cp, f2, hc, hrest⟩ := hLeaf.2.1 hk1
      exact ⟨hr, hix, f1, cp, f2, hc, hrest⟩
    · exact hLeaf.2.2 hk2
  | d + 1, baseIdx, hd, hbound, hV, hCntEq => by
    have hb31 : baseIdx < 2 ^ 31 :=
      Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_right baseIdx _) hbound) (by decide)
    obtain ⟨pk, pd, pb⟩ := pack_kind_depth_base kind (d + 1) baseIdx hk hd hb31
    dsimp only [ValidBuildTableTree] at hV
    rw [pk, pd, pb] at hV
    have hkNat : (BitVec.ofNat 64 kind).toNat = kind := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hk (by decide))]
    have hdNat : (BitVec.ofNat 64 (d + 1)).toNat = d + 1 := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hd (by decide))]
    have hbNat : (BitVec.ofNat 64 baseIdx).toNat = baseIdx := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hb31 (by decide))]
    rw [hkNat, hdNat, hbNat] at hV
    simp only [Nat.add_sub_cancel] at hV
    obtain ⟨⟨f1L, retL, f2L, hcL⟩, hRight⟩ := hV.2.2.2.2.2.1 (Nat.succ_pos d)
    have hpow : 2 ^ (d + 1) = 2 * 2 ^ d := by rw [Nat.pow_succ, Nat.mul_comm]
    have hSum64 : baseIdx + 2 ^ d < 2 ^ 64 :=
      Nat.lt_of_le_of_lt (by rw [hpow] at hbound; exact Nat.le_trans (by omega) hbound) (by decide)
    have hrBv : BitVec.ofNat 64 baseIdx + BitVec.ofNat 64 (2 ^ d) = BitVec.ofNat 64 (baseIdx + 2 ^ d) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hSum64),
          Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hSum64),
          Nat.mod_eq_of_lt hSum64]
    rw [hrBv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hSum64, ← hCntEq] at hRight
    have hVL := hTreeOk _ rfl rfl hcL
    have hdLt : d < 30 := Nat.lt_of_succ_lt hd
    have hLBound : baseIdx + 2 ^ d ≤ 2 ^ 30 := by rw [hpow] at hbound; omega
    have hRBound : (baseIdx + 2 ^ d) + 2 ^ d ≤ 2 ^ 30 := by rw [hpow] at hbound; omega
    have ihL := zlBuildTableTree_range_sound mem bundlePtr CallOk hTreeOk certArr kind cnt hk
      d baseIdx hdLt hLBound hVL hCntEq
    have hEnd : (baseIdx + 2 ^ d) + 2 ^ d = baseIdx + 2 * 2 ^ d := by omega
    have hmerge := certifiedTableRange_merge ihL (by
      intro hLive
      obtain ⟨_, _, _, hcR⟩ := hRight (Or.inl hLive)
      rw [← hEnd]
      exact zlBuildTableTree_range_sound mem bundlePtr CallOk hTreeOk certArr kind cnt hk
        d (baseIdx + 2 ^ d) hdLt hRBound (hTreeOk _ rfl rfl hcR) hCntEq)
    rwa [← hpow] at hmerge

theorem zlBuildTableTree_freezes_certifiedTable
    (mem : Heap) (bundlePtr : BitVec 64) (CallOk : SRec → Prop)
    (hTreeOk : ∀ c : SRec, c.region = 4#64 → c.status = 0#64 → CallOk c →
      ValidBuildTableTree mem c.arg0 c.arg1 CallOk)
    (certArr : BitVec 64) (kind : Nat) (hk : kind < 4)
    (depthsWord countsWord : BitVec 64)
    (hBundle10 : mem (bundlePtr + 10#64) = (depthsWord, countsWord))
    (fullDepth cnt : Nat)
    (hFD : fullDepth =
      if kind = 0 then ((depthsWord >>> 8) &&& 0xFF#64).toNat
      else if kind = 1 then ((depthsWord >>> 16) &&& 0xFF#64).toNat
      else if kind = 2 then ((depthsWord >>> 24) &&& 0xFF#64).toNat
      else ((depthsWord >>> 32) &&& 0xFF#64).toNat)
    (hCnt : cnt =
      if kind = 0 then (countsWord &&& 0xFFFF#64).toNat
      else if kind = 1 then ((countsWord >>> 16) &&& 0xFFFF#64).toNat
      else if kind = 2 then ((countsWord >>> 32) &&& 0xFFFF#64).toNat
      else (countsWord >>> 48).toNat)
    (hRoot : ValidBuildTableTree mem (BitVec.ofNat 64 kind ||| ((BitVec.ofNat 64 fullDepth) <<< 8)) bundlePtr CallOk) :
    fullDepth < 30 ∧ cnt ≤ 2 ^ fullDepth ∧
    CertifiedTable mem certArr cnt (ZkLeanTableSlotCertified mem bundlePtr CallOk kind cnt) := by
  have hRoot0 :
      ValidBuildTableTree mem
        ((BitVec.ofNat 64 kind ||| ((BitVec.ofNat 64 fullDepth) <<< 8)) ||| ((BitVec.ofNat 64 0) <<< 16))
        bundlePtr CallOk := by
    simpa using hRoot
  have hpk0Bv : ((BitVec.ofNat 64 kind ||| ((BitVec.ofNat 64 fullDepth) <<< 8)) &&& 0xFF#64) =
      BitVec.ofNat 64 kind := by
    have hm8 : (0xFF#64 : BitVec 64) = BitVec.ofNat 64 (2 ^ 8 - 1) := by decide
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [hm8]
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
      getLsbD_mask_pow2 8 i (by decide) hi, hi, decide_true, Bool.true_and]
    by_cases h8 : i < 8
    · simp [h8]
    · have hpow : 4 < 2 ^ i :=
        Nat.lt_of_lt_of_le (by decide : 4 < 2 ^ 8) (Nat.pow_le_pow_right (by decide) (by omega))
      rw [getLsbD_ofNat_false_of_lt hi (Nat.lt_trans hk hpow)]
      simp [h8]
  have hpk0 : ((BitVec.ofNat 64 kind ||| ((BitVec.ofNat 64 fullDepth) <<< 8)) &&& 0xFF#64).toNat = kind := by
    rw [hpk0Bv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hk (by decide))]
  have hFDLt : fullDepth < 30 := by
    have h3 := hRoot.2.2.1
    rw [hBundle10, hpk0, ← hFD] at h3
    exact h3
  have hCntLe : cnt ≤ 2 ^ fullDepth := by
    have h5 := hRoot.2.2.2.2.1
    rw [hBundle10, hpk0, ← hFD, ← hCnt] at h5
    exact h5
  have hPowLe : 0 + 2 ^ fullDepth ≤ 2 ^ 30 := by
    rw [Nat.zero_add]
    exact Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_of_lt hFDLt)
  have hRange := zlBuildTableTree_range_sound mem bundlePtr CallOk hTreeOk certArr kind cnt hk
    fullDepth 0 hFDLt hPowLe hRoot0 (by rw [hBundle10]; exact hCnt)
  rw [Nat.zero_add] at hRange
  exact ⟨hFDLt, hCntLe, certifiedTable_of_tree_freeze hCntLe hRange⟩

end PanZk.ZkLean.SemVmBookSound

#assert_std_axioms
  PanZk.ZkLean.SemVmBookSound.zlBuildTableTreeSrc_eval_sound
  PanZk.ZkLean.SemVmBookSound.zlBuildTableTree_range_sound
  PanZk.ZkLean.SemVmBookSound.zlBuildTableTree_freezes_certifiedTable
