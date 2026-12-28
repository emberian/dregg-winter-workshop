-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.AgentFulfilBook
import PanZk.Zkvm.DirectoryWebAttestedChild.JsonAgentKey
import PanZk.Zkvm.SolanaSquaredKvLegBwp
import PanZk.Zkvm.MlDsaBook.Ball

/-! # The four word checks in the installed agent key validator -/

namespace PanZk.Zkvm.SolanaSquared.DirectoryWebChild

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl PanZk.Zkvm.SemBookWP PanZk.Zkvm.SemVmState
open PanZk.Zkvm.SolanaSquared.Book (Word Dg DW)
open PanZk.Zkvm.SolanaSquared.Sovereign.FulfilBook
open PanZk.Zkvm.SolanaSquared.KvLeg (bwp_forIn_range)
open PanZk.Zkvm.MlDsaBook

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

variable {mem : Heap} {sp : SpongeRel} {C : SRec → Prop} {V : Nat → Word}
  {g : W .mask} {gv : Bool} {n : Nat} {es : ESt}

theorem checkKey_bwp {zero tag param : U} {key : DW}
    (hz : zero.id < n) (ht : tag.id < n) (hp : param.id < n) (hk : key.Lt n)
    (z : V zero.id = 0#64) :
    SemBWP mem sp C V g gv n es (checkSegment zero tag param key) (fun _ _ _ =>
      gv = true → V tag.id = 1#64 →
      (V param.id).toNat ≤ 32 ∧ ∀ j, j < 4 →
        KeyWordOk (V param.id).toNat j ((key.v V).words.getD j 0#64)) := by
  unfold checkSegment lit
  mstep one hone
  mstep isKey hk'
  mstep two htwo
  mstep isIdx idx
  mstep any valid
  mstep req accepted
  refine SemBWP.step (P := fun _ _ _ => True) ⟨fun _ _ _ _ _ _ => True.intro⟩ ?_
  intro _ _ _ _ _
  refine bwp_withGuard_tail (by widx) fun _ _ _ _ _ => ?_
  mstep lim hlim
  mstep cap len
  mstep count hc
  refine (bwp_lowW (by decide) (by widx)).step ?_
  intro tail _ _ _ ⟨_, _, ht'⟩
  mstep shift hs
  refine (bwp_powW 6 0 (by widx) (by widx) (by decide)).step ?_
  intro pad n' _ _ ⟨_, _, hpad⟩
  let k := (V param.id).toNat
  have countEq : (V count.id).toNat = k/8 := by
    rw [hc, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; rfl
  have shifted : V pad.id = 1#64 <<< (8*(k%8)) := by
    rw [hpad, hone, hs, BitVec.toNat_shiftLeft, ht', Nat.shiftLeft_eq, Nat.pow_zero,
      Nat.div_one, Nat.mul_one]
    change 1#64 <<< (k % 8 * 8 % 2^64 % 64) = _
    rw [show k % 8 * 8 % 2^64 % 64 = 8*(k%8) by omega]
  have padEq : (V pad.id).toNat = 2 ^ (8*(k%8)) := by
    rw [shifted, BitVec.toNat_shiftLeft,
      Nat.shiftLeft_eq, show (1#64).toNat = 1 from rfl, Nat.one_mul,
      Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) (by omega))]
  let I := fun i (_ : PUnit) (s : Nat) =>
    n' ≤ s ∧ (gv = true → V tag.id = 1#64 → ∀ j, j < i →
      KeyWordOk k j ((key.v V).words.getD j 0#64))
  refine (bwp_forIn_range 0 4 PUnit.unit _ I ⟨Nat.le_refl _, by simp⟩ ?_).step ?_
  · intro j _ s _ _ hj ⟨le, inv⟩
    have wd : (key.wires.getD j zero).id < s ∧
        V (key.wires.getD j zero).id = (key.v V).words.getD j 0#64 := by
      have a := hk.a
      have b := hk.b
      have c := hk.c
      have d := hk.d
      rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by omega) with rfl|rfl|rfl|rfl <;>
        simp [DW.wires, DW.v, Dg.words] <;> omega
    have bound := wd.1
    mstep i hi
    mstep last hl
    refine bwp_withGuard_bind (by widx) fun _ _ _ _ _ => ?_
    refine (SemBWP.of_semWP (wp_requireLtW (by widx) (by widx))).weaken ?_
    intro _ _ _ _ ⟨_, _, lt⟩
    mstep after ha
    refine bwp_withGuard_bind (by widx) fun _ _ _ _ _ => ?_
    refine (SemBWP.of_semWP (wp_requireEqW (by widx) (by widx))).weaken ?_
    intro _ _ _ _ ⟨_, _, eq⟩
    refine .pure fun _ _ _ => ⟨by omega, by omega, fun on tagEq t h => ?_⟩
    by_cases earlier : t < j
    · exact inv on tagEq t earlier
    have e : t = j := by omega
    subst t
    have en : (V isKey.id).getLsbD 0 = true := by
      simp [hk', tagEq, hone]
    have val : (V i.id).toNat = j := by
      rw [hi, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    rw [← wd.2]
    constructor
    · intro e
      rw [← padEq]
      apply lt
      have same : V i.id = V count.id := BitVec.eq_of_toNat_eq (val.trans (e.trans countEq.symm))
      simp [on, en, hl, same]
    · intro e
      rw [← z]
      apply eq
      simp [on, en, ha, val, countEq, e]
  intro _ _ _ _ ⟨_, _, inv⟩
  refine .pure fun _ _ _ on tagEq => ⟨?_, inv on tagEq⟩
  have en : (V isKey.id).getLsbD 0 = true := by simp [hk', tagEq, hone]
  have limit := len (by rw [on, en]; rfl)
  rw [hlim] at limit
  exact limit

#assert_std_axioms checkKey_bwp
#print axioms checkKey_bwp
end PanZk.Zkvm.SolanaSquared.DirectoryWebChild
