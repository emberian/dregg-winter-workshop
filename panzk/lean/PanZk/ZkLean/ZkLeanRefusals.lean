import PanZk.ZkLean.ZkLeanStructuralSound
import PanZk.ZkLean.ZkLeanDefeqSound
import PanZk.ZkLean.ZkLeanRegionsCite
import PanZk.ZkLean.ZkLeanRegionsNat

/-!
# `PanZk.ZkLean.ZkLeanRefusals`: malformed rows that trap

Contrapositives of the region contracts. Each statement names a malformed row by what every record its
calls could return looks like: a reflexivity without a typing, conversions that do not meet at one
type or at a sort, an application whose function type is no `Π` or whose argument is at another type,
operations outside their rows, different hashes, an `η` body that is not applied to `bvar 0`, an
import attached to a term that is not the port's variable, and a literal product past 64 bits.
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

section Refusals
variable (mem : Heap) (sponge : SpongeRel) (CallOk : SRec → Prop)
  (advPtr bundlePtr fuelIn : BitVec 64) (rs : List Reply)

local notation "rd" => readHash4 mem
local notation "row" => rowFact mem advPtr

/-- `Refl` whose premise is not a typing of the term at the equation's type. -/
theorem tooth_r9_refl_without_typing_traps
    (hSub : ((mem advPtr).1 &&& 0xFF#64) = 0#64)
    (hNo : ∀ p, PremAt mem CallOk advPtr bundlePtr (mem (advPtr + 2#64)).1 p → ¬ TypesLeft row (rd p))
    (hlog : ∀ qr ∈ (evalSrc zlCheckEqStructSrc advPtr bundlePtr fuelIn [] rs).log,
      EnvLogOk mem sponge CallOk qr) :
    (evalSrc zlCheckEqStructSrc advPtr bundlePtr fuelIn [] rs).status ≠ 0#64 := by
  intro hok
  obtain ⟨_, _, h, _⟩ := zlCheckEqStructSrc_eval_sound mem sponge CallOk advPtr bundlePtr fuelIn rs hok hlog
  obtain ⟨p, q, _, ty, _⟩ := h hSub
  exact hNo p q ty

/-- `Trans` whose two premises are at different types. -/
theorem tooth_r9_trans_type_mismatch_traps
    (hSub : ((mem advPtr).1 &&& 0xFF#64) = 2#64)
    (hNe : ∀ p1 p2, PremAt mem CallOk advPtr bundlePtr (mem (advPtr + 2#64)).1 p1 →
      PremAt mem CallOk advPtr bundlePtr (mem (advPtr + 2#64)).2 p2 → factC (rd p1) ≠ factC (rd p2))
    (hlog : ∀ qr ∈ (evalSrc zlCheckEqStructSrc advPtr bundlePtr fuelIn [] rs).log,
      EnvLogOk mem sponge CallOk qr) :
    (evalSrc zlCheckEqStructSrc advPtr bundlePtr fuelIn [] rs).status ≠ 0#64 := by
  intro hok
  obtain ⟨_, _, _, _, h, _⟩ :=
    zlCheckEqStructSrc_eval_sound mem sponge CallOk advPtr bundlePtr fuelIn rs hok hlog
  obtain ⟨p1, p2, q1, q2, _, _, _, _, _, _, _, _, t1, t2⟩ := h hSub
  exact hNe p1 p2 q1 q2 (t1.symm.trans t2)

/-- `TyConv` (`sub = 3`) or `ConvType` (`sub = 7`) along an equation whose type is not a sort. -/
theorem tooth_r9_conversion_not_at_sort_traps
    (hSub : ((mem advPtr).1 &&& 0xFF#64) = 3#64 ∨ ((mem advPtr).1 &&& 0xFF#64) = 7#64)
    (hNo : ∀ p2 eS, PremAt mem CallOk advPtr bundlePtr (mem (advPtr + 2#64)).2 p2 →
      OpenAt CallOk bundlePtr (factC (rd p2)) eS → entTag (rd eS) ≠ 2#64)
    (hlog : ∀ qr ∈ (evalSrc zlCheckEqStructSrc advPtr bundlePtr fuelIn [] rs).log,
      EnvLogOk mem sponge CallOk qr) :
    (evalSrc zlCheckEqStructSrc advPtr bundlePtr fuelIn [] rs).status ≠ 0#64 := by
  intro hok
  obtain ⟨_, _, _, _, _, h3, _, _, _, h7, _⟩ :=
    zlCheckEqStructSrc_eval_sound mem sponge CallOk advPtr bundlePtr fuelIn rs hok hlog
  rcases hSub with hSub | hSub
  · obtain ⟨p1, p2, eS, _, q2, oS, _, _, _, tS, _⟩ := h3 hSub
    exact hNo p2 eS q2 oS tS
  · obtain ⟨p1, p2, eS, _, q2, oS, _, _, _, tS, _⟩ := h7 hSub
    exact hNo p2 eS q2 oS tS

/-- `R_10` has no congruence for projections: `sub = 1` is not a row. -/
theorem tooth_r10_congProj_traps
    (hSub : ((mem advPtr).1 &&& 0xFF#64) = 1#64)
    (hlog : ∀ qr ∈ (evalSrc zlCheckCongSubstAppSrc advPtr bundlePtr fuelIn [] rs).log,
      EnvLogOk mem sponge CallOk qr) :
    (evalSrc zlCheckCongSubstAppSrc advPtr bundlePtr fuelIn [] rs).status ≠ 0#64 := by
  intro hok
  obtain ⟨⟨_, hne⟩, _⟩ :=
    zlCheckStructuralSrc_eval_sound mem sponge CallOk advPtr bundlePtr fuelIn rs hok hlog
  exact hne hSub

/-- `CongApp` whose functions are equal at a type that is not a `Π`. -/
theorem tooth_r10_congApp_function_type_not_pi_traps
    (hSub : ((mem advPtr).1 &&& 0xFF#64) = 0#64)
    (hNo : ∀ p1 ePi, PremAt mem CallOk advPtr bundlePtr (rowSpec1 mem advPtr) p1 →
      OpenAt CallOk bundlePtr (factC (rd p1)) ePi → entTag (rd ePi) ≠ 6#64)
    (hlog : ∀ qr ∈ (evalSrc zlCheckCongSubstAppSrc advPtr bundlePtr fuelIn [] rs).log,
      EnvLogOk mem sponge CallOk qr) :
    (evalSrc zlCheckCongSubstAppSrc advPtr bundlePtr fuelIn [] rs).status ≠ 0#64 := by
  intro hok
  obtain ⟨_, _, h, _⟩ :=
    zlCheckStructuralSrc_eval_sound mem sponge CallOk advPtr bundlePtr fuelIn rs hok hlog
  obtain ⟨_, _, p1, _, ePi, _, _, _, q1, _, oPi, _, _, _, _, _, _, _, _, _, _, _, _, tPi, _⟩ := h hSub
  exact hNo p1 ePi q1 oPi tPi

/-- `CongApp` whose arguments are equal at a type other than the function's domain. -/
theorem tooth_r10_congApp_argument_type_mismatch_traps
    (hSub : ((mem advPtr).1 &&& 0xFF#64) = 0#64)
    (hNe : ∀ p1 p2 ePi, PremAt mem CallOk advPtr bundlePtr (rowSpec1 mem advPtr) p1 →
      PremAt mem CallOk advPtr bundlePtr (rowSpec2 mem advPtr) p2 →
      OpenAt CallOk bundlePtr (factC (rd p1)) ePi → entK1 (rd ePi) ≠ factC (rd p2))
    (hlog : ∀ qr ∈ (evalSrc zlCheckCongSubstAppSrc advPtr bundlePtr fuelIn [] rs).log,
      EnvLogOk mem sponge CallOk qr) :
    (evalSrc zlCheckCongSubstAppSrc advPtr bundlePtr fuelIn [] rs).status ≠ 0#64 := by
  intro hok
  obtain ⟨_, _, h, _⟩ :=
    zlCheckStructuralSrc_eval_sound mem sponge CallOk advPtr bundlePtr fuelIn rs hok hlog
  obtain ⟨_, _, p1, p2, ePi, _, _, _, q1, q2, oPi, _, _, _, _, _, _, _, _, _, _, _, _, _, dom, _⟩ := h hSub
  exact hNe p1 p2 ePi q1 q2 oPi dom

/-- `OpLeaf` with an operation number that is not one of the three. -/
theorem tooth_c04_opTag3_rejected_by_R10
    (hSub8 : ((mem advPtr).1 &&& 0xFF#64) = 8#64)
    (hOpTagGe3 : 3 ≤ (((mem advPtr).2 >>> 24) &&& 0xFF#64).toNat)
    (hlog : ∀ qr ∈ (evalSrc zlCheckCongSubstAppSrc advPtr bundlePtr fuelIn [] rs).log,
      EnvLogOk mem sponge CallOk qr) :
    (evalSrc zlCheckCongSubstAppSrc advPtr bundlePtr fuelIn [] rs).status ≠ 0#64 := by
  intro hok
  obtain ⟨_, _, _, _, _, _, _, _, _, h8, _⟩ :=
    zlCheckStructuralSrc_eval_sound mem sponge CallOk advPtr bundlePtr fuelIn rs hok hlog
  obtain ⟨_, _, _, _, _, hlt, _⟩ := h8 hSub8
  exact absurd hlt (Nat.not_lt.2 hOpTagGe3)

/-- `OpLeaf` on a compound term. -/
theorem tooth_c04_compound_tag_rejected_by_R10
    (hSub8 : ((mem advPtr).1 &&& 0xFF#64) = 8#64)
    (hOpenDet : ∀ e, OpenAt CallOk bundlePtr (factA row) e →
      (entTag (rd e)).toNat ∈ ([4, 5, 6, 7, 9] : List Nat))
    (hlog : ∀ qr ∈ (evalSrc zlCheckCongSubstAppSrc advPtr bundlePtr fuelIn [] rs).log,
      EnvLogOk mem sponge CallOk qr) :
    (evalSrc zlCheckCongSubstAppSrc advPtr bundlePtr fuelIn [] rs).status ≠ 0#64 := by
  intro hok
  obtain ⟨_, _, _, _, _, _, _, _, _, h8, _⟩ :=
    zlCheckStructuralSrc_eval_sound mem sponge CallOk advPtr bundlePtr fuelIn rs hok hlog
  obtain ⟨eL, _, oL, _, _, _, tags, _⟩ := h8 hSub8
  have hCompound := hOpenDet eL oL
  rcases tags with (h | h) | (h | (h | h)) <;> (rw [h] at hCompound; simp at hCompound)

/-- `HashEquiv` between entries with different hashes. -/
theorem tooth_hashEquiv_mismatched_hash_rejected_by_R10
    (hSub10 : ((mem advPtr).1 &&& 0xFF#64) = 10#64)
    (hHashNe : ∀ eL eR, OpenAt CallOk bundlePtr (factA row) eL → OpenAt CallOk bundlePtr (factB row) eR →
      rd (eL + 2#64) ≠ rd (eR + 2#64))
    (hlog : ∀ qr ∈ (evalSrc zlCheckCongSubstAppSrc advPtr bundlePtr fuelIn [] rs).log,
      EnvLogOk mem sponge CallOk qr) :
    (evalSrc zlCheckCongSubstAppSrc advPtr bundlePtr fuelIn [] rs).status ≠ 0#64 := by
  intro hok
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, h10⟩ :=
    zlCheckStructuralSrc_eval_sound mem sponge CallOk advPtr bundlePtr fuelIn rs hok hlog
  obtain ⟨eL, eR, _, oL, oR, _, _, _, hEq⟩ := h10 hSub10
  exact hHashNe eL eR oL oR hEq

/-- `EtaLam` whose body is applied to anything but `bvar 0`. -/
theorem tooth_c03_etaLam_non_bvar0_rejected_by_R11
    (hSub4 : ((mem advPtr).1 &&& 0xFF#64) = 4#64)
    (hNo : ∀ eL eApp eArg, OpenAt CallOk bundlePtr (factA row) eL → OpenAt CallOk bundlePtr (entK2 (rd eL)) eApp →
      OpenAt CallOk bundlePtr (entK2 (rd eApp)) eArg → entTag (rd eArg) ≠ 0#64 ∨ entD1 (rd eArg) ≠ 0#64)
    (hlog : ∀ qr ∈ (evalSrc zlCheckBindIotaSrc advPtr bundlePtr fuelIn [] rs).log,
      EnvLogOk mem sponge CallOk qr) :
    (evalSrc zlCheckBindIotaSrc advPtr bundlePtr fuelIn [] rs).status ≠ 0#64 := by
  intro hok
  obtain ⟨_, _, _, _, _, _, h4, _⟩ :=
    zlCheckDefeqSrc_eval_sound mem sponge CallOk advPtr bundlePtr fuelIn rs hok hlog
  obtain ⟨eL, eApp, _, _, _, eArg, oL, oApp, _, _, _, oArg, _, _, _, t, d, _⟩ := h4 hSub4
  rcases hNo eL eApp eArg oL oApp oArg with h | h
  · exact h t
  · exact h d

/-- `R_8` returns a typing only for an imported hypothesis, and only for the port's own variable. -/
theorem tooth_r8_import_term_not_port_variable_traps (H : Sponge64) (Q : Block64 → Prop)
    (hCls : factCls row = 1#64)
    (hNo : ∀ eA, OpenAt CallOk bundlePtr (factA row) eA →
      entTag (rd eA) ≠ 1#64 ∨ ∀ slot, (mem eA).2 = importFVarBase + slot →
        ¬ ∃ schema h, PortLeaf H Q CallOk mem bundlePtr (domDrgLinkB, 1#64 ||| slot <<< 1, schema, h))
    (hlog : ∀ qr ∈ (evalSrc zlCheckCiteAndCtxSrc advPtr bundlePtr fuelIn [] rs).log,
      EnvLogOk mem (ScopedSemSponge H Q) CallOk qr) :
    (evalSrc zlCheckCiteAndCtxSrc advPtr bundlePtr fuelIn [] rs).status ≠ 0#64 := by
  intro hok
  obtain ⟨_, hrow⟩ := zlCheckCiteAndCtxSrc_eval_sound H Q mem CallOk advPtr bundlePtr fuelIn rs hok hlog
  cases hrow with
  | imported ea eb schema slot cls g openA isFVar var openB leaf =>
    rcases hNo ea openA with h | h
    · exact h isFVar
    · exact h slot var ⟨schema, _, leaf⟩
  | typing _ _ _ _ cls => exact absurd (hCls.symm.trans cls) (by decide)
  | delta _ _ _ _ cls => exact absurd (hCls.symm.trans cls) (by decide)
  | schema _ _ _ _ _ _ cls => exact absurd (hCls.symm.trans cls) (by decide)
  | ctxNil cls => exact absurd (hCls.symm.trans cls) (by decide)
  | ctxDecl _ cls => exact absurd (hCls.symm.trans cls) (by decide)
  | memHere _ cls => exact absurd (hCls.symm.trans cls) (by decide)
  | memThere _ _ cls => exact absurd (hCls.symm.trans cls) (by decide)

/-- A literal product that does not fit 64 bits, whatever its low word. -/
theorem tooth_r14_nat_mul_overflow_traps
    (hNe : (mem ((mem (bundlePtr + 11#64)).2 + 1#64)).2 ≠ (mem ((mem (bundlePtr + 11#64)).2 + 2#64)).1)
    (hBig : ∀ eL e1 eF eA eB, OpenAt CallOk bundlePtr (factA (natFact mem advPtr)) eL →
      OpenAt CallOk bundlePtr (entK1 (rd eL)) e1 → OpenAt CallOk bundlePtr (entK1 (rd e1)) eF →
      OpenAt CallOk bundlePtr (entK2 (rd e1)) eA → OpenAt CallOk bundlePtr (entK2 (rd eL)) eB →
      entD1 (rd eF) = (mem ((mem (bundlePtr + 11#64)).2 + 2#64)).1 ∧ 2 ^ 64 ≤ (mem eA).2.toNat * (mem eB).2.toNat)
    (hlog : ∀ qr ∈ (evalSrc zlCheckNatMulSrc advPtr bundlePtr fuelIn [] rs).log,
      EnvLogOk mem sponge CallOk qr) :
    (evalSrc zlCheckNatMulSrc advPtr bundlePtr fuelIn [] rs).status ≠ 0#64 := by
  intro hok
  obtain ⟨_, hrow⟩ := zlCheckNatMulSrc_row mem sponge CallOk advPtr bundlePtr fuelIn rs hok hlog
  obtain ⟨eL, e1, eF, _, eA, eB, eR, oL, _, o1, _, oF, _, _, _, oA, _, oB, _, _, _, hop⟩ := hrow.shape
  obtain ⟨hF, hle⟩ := hBig eL e1 eF eA eB oL o1 oF oA oB
  rcases hop with ⟨hA, _⟩ | ⟨_, hv⟩
  · exact hNe (hA.symm.trans hF)
  · have := (mem eR).2.isLt
    omega

end Refusals

end PanZk.ZkLean.SemVmBookSound

#assert_std_axioms
  PanZk.ZkLean.SemVmBookSound.tooth_r9_refl_without_typing_traps
  PanZk.ZkLean.SemVmBookSound.tooth_r9_trans_type_mismatch_traps
  PanZk.ZkLean.SemVmBookSound.tooth_r9_conversion_not_at_sort_traps
  PanZk.ZkLean.SemVmBookSound.tooth_r10_congProj_traps
  PanZk.ZkLean.SemVmBookSound.tooth_r10_congApp_function_type_not_pi_traps
  PanZk.ZkLean.SemVmBookSound.tooth_r10_congApp_argument_type_mismatch_traps
  PanZk.ZkLean.SemVmBookSound.tooth_c04_opTag3_rejected_by_R10
  PanZk.ZkLean.SemVmBookSound.tooth_c04_compound_tag_rejected_by_R10
  PanZk.ZkLean.SemVmBookSound.tooth_hashEquiv_mismatched_hash_rejected_by_R10
  PanZk.ZkLean.SemVmBookSound.tooth_c03_etaLam_non_bvar0_rejected_by_R11
  PanZk.ZkLean.SemVmBookSound.tooth_r8_import_term_not_port_variable_traps
  PanZk.ZkLean.SemVmBookSound.tooth_r14_nat_mul_overflow_traps
