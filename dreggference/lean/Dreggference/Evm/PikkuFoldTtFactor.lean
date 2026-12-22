-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.PikkuFoldTtClip
import Dreggference.Evm.PikkuFoldTtSigned
import Dreggference.Evm.PikkuFoldTtStart
import Dreggference.Evm.PikkuFoldTermPi

/-! Certify the paired signed factor and multiply an arbitrary pi row by it. -/

namespace Dreggference.Evm.PikkuFoldSeam.Reference.Stream
open Dreggference.Evm.PikkuFoldSeam.Reference.C80
open Jaune Dreggference.Evm EvmDsl Straight
open Dreggference.Evm.Tactics (EvmHoare hoare_seq hoare_weaken hoare_skip)
open Dreggference.Evm.ViewCall (rd upd rd_upd_same HaltOk)
set_option autoImplicit false
set_option maxRecDepth 5500
set_option maxHeartbeats 550000


def groupFactor (ps : Array Vec) (seed s j : Nat) :=
  ttFactor ps (hashLE (maskMsg false seed j)) s (coreSize ps s)
def groupPi (ps : Array Vec) (seed s j : Nat) :=
  (List.range s).foldl (fun v i => Reference.mul v (groupFactor ps seed i j)) Reference.one

def FactorKeep (F G : Mem) :=
  ∀ i, TerminalSlot i → i ≠ 24 → i ≠ 25 → i ≠ 474 → i ≠ 475 → reg G i = reg F i
def factorOps := clipOps ++ [signedHalf 0,signedHalf 1]
def groupArg (i : Nat) := eMload (eAdd (pushNat (32*i)) (eShl (getVar 27) (pushNat 6)))
def groupMul := mulArgs (groupArg 538) (groupArg 539) (getVar 474) (getVar 475)
def groupStores := [
  mstore (eAdd (pushNat 0x4340) (eShl (getVar 27) (pushNat 6))) (getVar 46),
  mstore (eAdd (pushNat 0x4360) (eShl (getVar 27) (pushNat 6))) (getVar 47),
  setVar 27 (eAdd (getVar 27) (pushNat 1))]
def groupBody := seqList (factorOps ++ (groupMul :: groupStores))

variable {F G : Mem} {ps : Array Vec} {seed s n j : Nat}

theorem groupPi_next (ps : Array Vec) (seed s j : Nat) :
    groupPi ps seed (s+1) j = Reference.mul (groupPi ps seed s j) (groupFactor ps seed s j) := by
  simp only [groupPi,List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil]

theorem groupPi_small (ps : Array Vec) (seed s j : Nat) : Small (groupPi ps seed s j) := by
  cases s with
  | zero => exact one_small
  | succ s => rw [groupPi_next];exact mul_small _ _

theorem groupPi_eq (ps : Array Vec) (seed j : Nat) :
    groupPi ps seed ((ps.size+3)/4) j = piValue seed ps j := by
  unfold groupPi groupFactor ttFactor ttNeg maskedWeight ttWeight maskMsg maskDomain coreSize
  rfl

theorem EqTable.select (a : EqTable ps s n F) (hn : n ≤ 4)
    (f : ∀ i, 572 ≤ i → i < 604 → reg G i = reg F i) : Interpolants ps s n G := by
  have l : 2^n ≤ 16 := Nat.pow_le_pow_right (by decide) hn
  intro i hi
  rw [f _ (by unfold eqBase;omega) (by unfold eqBase;omega),
    f _ (by unfold eqBase;omega) (by unfold eqBase;omega)]
  exact a i hi

theorem factor_run (e : Env) (hr : 3 < e.rank)
    (hs : s < 5) (hj : j < 17) (p : Digests false seed 17 F)
    (q : reg F 22 = s) (l : reg F 26 = 2^coreSize ps s) (r : reg F 27 = j)
    (a : EqTable ps s (coreSize ps s) F) :
    From e F (fun H => FactorKeep F H ∧ AtK H 474 (groupFactor ps seed s j))
      (seqList factorOps) := by
  have hn : coreSize ps s ≤ 4 := Nat.min_le_left _ _
  refine chain (xs := clipOps) (y := signedHalf 0) (ys := [signedHalf 1])
    (clip_run e hs hn hj p q l r) ?_
  apply C80.start
  rintro G ⟨g,m⟩
  have ag : Interpolants ps s (coreSize ps s) G := a.select hn (fun _ l _ => g _ (by omega) (by omega))
  refine hoare_cons (signed_half e hr ag m hn (by decide : 0 < 2)) ?_
  apply C80.start
  rintro H ⟨h,lo⟩
  have ah : Interpolants ps s (coreSize ps s) H :=
    a.select hn fun i u v => (h i (.inr (.inr (by omega))) (by unfold traceSlot;omega)).trans
      (g i (by omega) (by omega))
  have mh := (h 24 (by decide) (by decide)).trans m
  refine hoare_weaken (fun _ x => x) (imply ?_) (fun _ x => x)
    (signed_half e hr ah mh hn (by decide : 1 < 2))
  rintro K ⟨k,hi⟩
  exact ⟨fun i z b c d l => (k i z l).trans ((h i z d).trans (g i b c)),
    AtK.ofHalves ((k 474 (by decide) (by decide)).trans lo) hi⟩

theorem group_arg (e : Env) {i x : Nat} (hi : i = 538 ∨ i = 539)
    (hj : j < 17) (q : reg F 27 = j) (v : reg F (i+2*j) = x) : CallArg e F (groupArg i) x := by
  intro G k
  rw [← v,← k.low _ (.inr (by omega))]
  exact loadAt (plusPush (constPush _ (by omega)) (timesPow
    (regPush ((k.low 27 (by decide)).trans q) (by decide)) 6 (by decide) (by omega))
    (by omega)) (by omega) []

theorem group_mul (e : Env) (hr : 5 < e.rank) (hj : j < 17) (q : reg F 27 = j)
    (v : AtK F (piBase+2*j) (groupPi ps seed s j)) (z : AtK F 474 (groupFactor ps seed s j)) :
    From e F (Output F (groupPi ps seed (s+1) j)) groupMul := by
  have h : reg F (539+2*j) = half (groupPi ps seed s j) 4 := by
    rw [show 539+2*j = piBase+2*j+1 by unfold piBase;omega]
    exact v.hi
  rw [groupPi_next]
  exact mul_args e hr (groupPi_small _ _ _ _) (b := groupFactor ps seed s j) (sub_small _ _)
    (group_arg e (i := 538) (by decide) hj q v.lo) (group_arg e (by decide) hj q h)
    (term_arg e (by decide) z.lo) (term_arg e (by decide) z.hi)

end Dreggference.Evm.PikkuFoldSeam.Reference.Stream

#assert_std_axioms
  Dreggference.Evm.PikkuFoldSeam.Reference.Stream.groupPi_eq
  Dreggference.Evm.PikkuFoldSeam.Reference.Stream.factor_run
  Dreggference.Evm.PikkuFoldSeam.Reference.Stream.group_mul
