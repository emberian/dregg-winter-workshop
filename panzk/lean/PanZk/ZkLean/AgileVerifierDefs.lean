-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.ZkLean.AgileVerifierRecs

/-!
# PanZk.ZkLean.AgileVerifierDefs — each definition under the verifier statements denotes the Lean definition it was exported from

`den` goes through the exported body and Lean's together. Where a body and the definition differ, in one application or in the place of one
variable, it does not close.
-/

namespace PanZk.ZkLean.AgileVerifierModel

open PanZk.ZkLean PanZk.ZkLean.KernelPrelude PanZk.ZkLean.AgileVerifierEnv PanZk.ZkLean.KernelData PanZk.ZkLean.KernelPreludeModel
open PanZk.ZkLean.KernelModel hiding val entries constVal
open PanZk.ZkLean.VaultFloor (Bits)
open PanZk.ZkLean.AgileVerifier (Tm Fm Code Tms Ports Lbls)
open Rep
open PanZk.ZkLean.KernelDen

set_option autoImplicit false

universe w
variable {N : Nat} {M : SetModel.{w} N} {ℓ : Nat → Nat} {ρ : Nat → Pt M} {σ : List (Pt M)}

/-! Where a proposition is taken as an argument there must be a universe above them. -/

theorem d_absurd : V (vals M) ℓ ρ absurdBody σ @AgileVerifier.Absurd := by
  delta absurdBody AgileVerifier.Absurd; den
theorem d_either (hN : 0 < N) : V (vals M) ℓ ρ eitherBody σ @AgileVerifier.Either := by
  delta eitherBody AgileVerifier.Either; den
theorem d_memL (hN : 0 < N) : V (vals M) ℓ ρ memLBody σ @AgileVerifier.MemL := by
  delta memLBody AgileVerifier.MemL; den
theorem d_within : V (vals M) ℓ ρ withinBody σ @AgileVerifier.Within := by
  delta withinBody AgileVerifier.Within; den
theorem d_lt : V (vals M) ℓ ρ ltBody σ @AgileVerifier.Lt := by
  delta ltBody AgileVerifier.Lt; den
theorem d_pow2 : V (vals M) ℓ ρ pow2Body σ @AgileVerifier.pow2 := by
  delta pow2Body AgileVerifier.pow2; den
theorem d_sixtyFour : V (vals M) ℓ ρ sixtyFourBody σ @AgileVerifier.sixtyFour := by
  delta sixtyFourBody AgileVerifier.sixtyFour; den
theorem d_two64 : V (vals M) ℓ ρ two64Body σ @AgileVerifier.two64 := by
  delta two64Body AgileVerifier.two64; den
theorem d_mul : V (vals M) ℓ ρ mulBody σ @VkRefinement.mul := by
  delta mulBody VkRefinement.mul; den
theorem d_le : V (vals M) ℓ ρ leBody σ @AgileVerifier.Le := by
  delta leBody AgileVerifier.Le; den
theorem d_arith : V (vals M) ℓ ρ arithBody σ @AgileVerifier.Arith := by
  delta arithBody AgileVerifier.Arith; den
theorem d_bitwise : V (vals M) ℓ ρ bitwiseBody σ @AgileVerifier.Bitwise := by
  delta bitwiseBody AgileVerifier.Bitwise; den
theorem d_shifts : V (vals M) ℓ ρ shiftsBody σ @AgileVerifier.Shifts := by
  delta shiftsBody AgileVerifier.Shifts; den
theorem d_cyclic : V (vals M) ℓ ρ cyclicBody σ @AgileVerifier.Cyclic := by
  delta cyclicBody AgileVerifier.Cyclic; den
theorem d_carryless : V (vals M) ℓ ρ carrylessBody σ @AgileVerifier.Carryless := by
  delta carrylessBody AgileVerifier.Carryless; den
theorem d_lawful : V (vals M) ℓ ρ lawfulBody σ @AgileVerifier.Lawful := by
  delta lawfulBody AgileVerifier.Lawful; den
theorem d_pushT : V (vals M) ℓ ρ pushTBody σ @AgileVerifier.pushT := by
  delta pushTBody AgileVerifier.pushT; den
theorem d_tapes : V (vals M) ℓ ρ tapesBody σ @AgileVerifier.tapes := by
  delta tapesBody AgileVerifier.tapes; den
theorem d_zeros : V (vals M) ℓ ρ zerosBody σ @AgileVerifier.zeros := by
  delta zerosBody AgileVerifier.zeros; den
theorem d_noMsgs : V (vals M) ℓ ρ noMsgsBody σ @AgileVerifier.noMsgs := by
  delta noMsgsBody AgileVerifier.noMsgs; den
theorem d_single : V (vals M) ℓ ρ singleBody σ @AgileVerifier.single := by
  delta singleBody AgileVerifier.single; den
theorem d_val : V (vals M) ℓ ρ valBody σ @AgileVerifier.val := by
  delta valBody AgileVerifier.val; den
theorem d_sat (hN : 0 < N) : V (vals M) ℓ ρ satBody σ @AgileVerifier.sat := by
  delta satBody AgileVerifier.sat; den
theorem d_push : V (vals M) ℓ ρ pushBody σ @AgileVerifier.push := by
  delta pushBody AgileVerifier.push; den
theorem d_exec : V (vals M) ℓ ρ execBody σ @AgileVerifier.exec := by
  delta execBody AgileVerifier.exec; den
theorem d_run (hN : 0 < N) : V (vals M) ℓ ρ runBody σ @AgileVerifier.run := by
  delta runBody AgileVerifier.run; den
theorem d_acc : V (vals M) ℓ ρ accBody σ @AgileVerifier.Acc := by
  delta accBody AgileVerifier.Acc; den
theorem d_extOk : V (vals M) ℓ ρ extOkBody σ @AgileVerifier.ExtOk := by
  delta extOkBody AgileVerifier.ExtOk; den
theorem d_holds (hN : 0 < N) : V (vals M) ℓ ρ holdsBody σ @AgileVerifier.Holds := by
  delta holdsBody AgileVerifier.Holds; den
theorem d_tab : V (vals M) ℓ ρ tabBody σ @AgileVerifier.tab := by
  delta tabBody AgileVerifier.tab; den
theorem d_own : V (vals M) ℓ ρ ownBody σ @AgileVerifier.own := by
  delta ownBody AgileVerifier.own; den
theorem d_look : V (vals M) ℓ ρ lookBody σ @AgileVerifier.look := by
  delta lookBody AgileVerifier.look; den
theorem d_invHolds : V (vals M) ℓ ρ invHoldsBody σ @AgileVerifier.holds := by
  delta invHoldsBody AgileVerifier.holds; den
theorem d_distinct : V (vals M) ℓ ρ distinctBody σ @AgileVerifier.Distinct := by
  delta distinctBody AgileVerifier.Distinct; den
theorem d_sound (hN : 0 < N) : V (vals M) ℓ ρ soundBody σ @AgileVerifier.Sound := by
  delta soundBody AgileVerifier.Sound; den
theorem d_head : V (vals M) ℓ ρ headBody σ @AgileVerifier.head := by
  delta headBody AgileVerifier.head; den
theorem d_root : V (vals M) ℓ ρ rootBody σ @AgileVerifier.root := by
  delta rootBody AgileVerifier.root; den
theorem d_signed : V (vals M) ℓ ρ signedBody σ @AgileVerifier.Signed := by
  delta signedBody AgileVerifier.Signed; den
theorem d_kindAt : V (vals M) ℓ ρ kindAtBody σ @AgileVerifier.kindAt := by
  delta kindAtBody AgileVerifier.kindAt; den
theorem d_noneOut : V (vals M) ℓ ρ noneOutBody σ @AgileVerifier.NoneOut := by
  delta noneOutBody AgileVerifier.NoneOut; den
theorem d_floorAt (hN : 0 < N) : V (vals M) ℓ ρ floorAtBody σ @AgileVerifier.FloorAt := by
  delta floorAtBody AgileVerifier.FloorAt; den
theorem d_capAt : V (vals M) ℓ ρ capAtBody σ @AgileVerifier.capAt := by
  delta capAtBody AgileVerifier.capAt; den
theorem d_floor : V (vals M) ℓ ρ floorBody σ @AgileVerifier.Floor := by
  delta floorBody AgileVerifier.Floor; den
theorem d_shift : V (vals M) ℓ ρ shiftBody σ @AgileVerifier.shift := by
  delta shiftBody AgileVerifier.shift; den
theorem d_flows : V (vals M) ℓ ρ flowsBody σ @AgileVerifier.flows := by
  delta flowsBody AgileVerifier.flows; den
theorem d_dig : V (vals M) ℓ ρ digBody σ @AgileVerifier.dig := by
  delta digBody AgileVerifier.dig; den
theorem d_kept : V (vals M) ℓ ρ keptBody σ @AgileVerifier.Kept := by
  delta keptBody AgileVerifier.Kept; den
theorem d_clashAt (hN : 0 < N) : V (vals M) ℓ ρ clashAtBody σ @AgileVerifier.ClashAt := by
  delta clashAtBody AgileVerifier.ClashAt; den
theorem d_clash (hN : 0 < N) : V (vals M) ℓ ρ clashBody σ @AgileVerifier.Clash := by
  delta clashBody AgileVerifier.Clash; den
theorem d_cage : V (vals M) ℓ ρ cageBody σ @AgileVerifier.Cage := by
  delta cageBody AgileVerifier.Cage; den
theorem d_leaves (hN : 0 < N) : V (vals M) ℓ ρ leavesBody σ @AgileVerifier.Leaves := by
  delta leavesBody AgileVerifier.Leaves; den
theorem d_authd (hN : 0 < N) : V (vals M) ℓ ρ authdBody σ @AgileVerifier.Authd := by
  delta authdBody AgileVerifier.Authd; den
theorem d_wins (hN : 0 < N) : V (vals M) ℓ ρ winsBody σ @AgileVerifier.Wins := by
  delta winsBody AgileVerifier.Wins; den
theorem d_fireExit : V (vals M) ℓ ρ fireExitBody σ @AgileVerifier.FireExit := by
  delta fireExitBody AgileVerifier.FireExit; den
theorem d_admitsVerifier : V (vals M) ℓ ρ admitsVerifierBody σ @AgileVerifier.AdmitsVerifier := by
  delta admitsVerifierBody AgileVerifier.AdmitsVerifier; den
theorem d_cagedVerifier : V (vals M) ℓ ρ cagedVerifierBody σ @AgileVerifier.CagedVerifier := by
  delta cagedVerifierBody AgileVerifier.CagedVerifier; den
theorem d_refines : V (vals M) ℓ ρ refinesBody σ @AgileVerifier.Refines := by
  delta refinesBody AgileVerifier.Refines; den
theorem d_pair : V (vals M) ℓ ρ pairBody σ @AgileVerifier.pair := by
  delta pairBody AgileVerifier.pair; den
theorem d_carried : V (vals M) ℓ ρ carriedBody σ @AgileVerifier.Carried := by
  delta carriedBody AgileVerifier.Carried; den
theorem d_migrates : V (vals M) ℓ ρ migratesBody σ @AgileVerifier.Migrates := by
  delta migratesBody AgileVerifier.Migrates; den
theorem d_resigned (hN : 0 < N) : V (vals M) ℓ ρ resignedBody σ @AgileVerifier.Resigned := by
  delta resignedBody AgileVerifier.Resigned; den
theorem d_seen : V (vals M) ℓ ρ seenBody σ @AgileVerifier.seen := by
  delta seenBody AgileVerifier.seen; den
theorem d_landed : V (vals M) ℓ ρ landedBody σ @AgileVerifier.landed := by
  delta landedBody AgileVerifier.landed; den
theorem d_follows : V (vals M) ℓ ρ followsBody σ @AgileVerifier.Follows := by
  delta followsBody AgileVerifier.Follows; den
theorem d_paretoEquiv : V (vals M) ℓ ρ paretoEquivBody σ @AgileVerifier.ParetoEquiv := by
  delta paretoEquivBody AgileVerifier.ParetoEquiv; den

#assert_std_axioms d_clashAt d_follows d_paretoEquiv

end PanZk.ZkLean.AgileVerifierModel
