-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.PikkuFoldScRead
import Dreggference.Evm.PikkuFoldScReduction

/-! Round absorb, extension challenge and point append within the slot view. -/

namespace Dreggference.Evm.PikkuFoldSeam.Reference.Stream
open Dreggference.Evm.PikkuFoldSeam.Reference.C80
open Jaune Dreggference.Evm EvmDsl Straight
open Dreggference.Evm.Tactics (EvmHoare hoare_seq hoare_weaken hoare_skip)
open Dreggference.Evm.ViewCall (rd upd rd_upd_same HaltOk)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 750000


variable {F G : Mem} {cd : Bytes} {v : Slots} {k n : Nat} {s : FsTranscript} {r : Vec}

def withState (v : Slots) (s : FsTranscript) := setv (setv v 128 s.lo) 129 s.hi
def withPoint (v : Slots) (s : FsTranscript) (n : Nat) (r : Vec) :=
  setPair (withState v s) (pointIdx n) r

theorem View.afterAbsorb (h : View v F) (p : FsFrame F G) (q : FsTranscript.read G = s) :
    View (withState v s) G := by
  intro j hj
  by_cases eq : j = 129
  · subst j;rw [withState,setv_same];exact congrArg FsTranscript.hi q
  by_cases e : j = 128
  · subst j;rw [withState,setv_ne _ _ eq,setv_same];exact congrArg FsTranscript.lo q
  rw [withState,setv_ne _ _ eq,setv_ne _ _ e,← h _ hj]
  unfold Visible at hj
  apply val_congr
  intro a ha h'
  exact p _ (by unfold lam memFsScratch at *;omega)

theorem View.afterK (h : View v F) (p : FrameK F G) : View v G := by
  intro j hj
  rw [← h _ hj]
  apply val_congr
  intro a ha h'
  exact p _ (by unfold Visible lam at hj;unfold memFsSt0 ctr memFsCtr;omega)

def writePoint := [
  mstore (eAdd (pushNat rBase) (eShl (getVar 22) (pushNat 6))) (getVar 46),
  mstore (eAdd (pushNat (rBase+32)) (eShl (getVar 22) (pushNat 6))) (getVar 47)]

theorem point_store (e : Env) (p : View v F) (idx : v 22 = n) (hn : n < 20)
    (small : Small r) (out : (reg F 46,reg F 47) = packK r) :
    From e F (View (setPair v (pointIdx n) r)) (seqList writePoint) := by
  have l : reg F 46 = half r 0 := congrArg Prod.fst out
  have h : reg F 47 = half r 4 := congrArg Prod.snd out
  let A := put F (pointIdx n) (half r 0)
  have va : View (setv v (pointIdx n) (half r 0)) A := p.set _ (pack_lt small 0)
  have eq : reg F 22 = n := (p _ (by decide)).trans idx
  have eq' : reg A 22 = n := (other _ _ (by unfold pointIdx pointSlot; omega)).trans eq
  have high : reg A 47 = half r 4 := (other _ _ (by unfold pointIdx pointSlot; omega)).trans h
  have ad : 32*pointIdx n = wadd rBase ((reg F 22 <<< 6)%2^256) := by
    rw [eq,Nat.shiftLeft_eq]; unfold pointIdx pointSlot rBase wadd;omega
  have ad' : 32*(pointIdx n+1) = wadd (rBase+32) ((reg A 22 <<< 6)%2^256) := by
    rw [eq',Nat.shiftLeft_eq]; unfold pointIdx pointSlot rBase wadd;omega
  refine hoare_seq (exactStep (G := A) ?_) ?_
  · unfold A put; rw [ad,← l];rfl
  refine doneWith (exactStep (G := put A (pointIdx n+1) (half r 4)) ?_) (va.set _ (pack_lt small 4))
  unfold put
  change _ = some (upd A (32*(pointIdx n+1)) (word (half r 4)),[])
  rw [ad',← high];rfl

def scAbsorb := fsAbsorbCalldata 0x20 (getVar 23) (pushNat 98)
def drawCode := scAbsorb :: EvmStmt.callFn 9 :: writePoint

theorem draw_run (e : Env) (hr : 9 < e.rank) (hn : n < 20) (idx : v 22 = n)
    (p : View v F) (off : v 23 = roundOffset e.ctx.calldata k n)
    (st : StateWords s F) :
    From e F (fun g => ∃ r, draws (absorbRound e.ctx.calldata k n s) 8 = some r ∧ Small r ∧
      View (withPoint v (absorbRound e.ctx.calldata k n s) n r) g) (seqList drawCode) := by
  have x := (p _ (by decide : Visible 23)).trans off
  unfold drawCode
  refine hoare_cons (calldata_op e (by omega) 32 (by decide)
    (roundOffset e.ctx.calldata k n) (getVar 23) (fun _ => by rw [← x]; rfl)
    (by decide : 55+98 < 2^256) st) ?_
  apply C80.start
  intro g h
  let z := absorbRound e.ctx.calldata k n s
  have eq : FsTranscript.read g = z := h.2
  have vg := p.afterAbsorb h.1 eq
  refine hoare_cons (k8_after_absorb e hr eq rfl rfl) ?_
  apply C80.start
  intro m ⟨frame,a,d,small,_,out⟩
  have vm := vg.afterK frame
  have y : withState v z 22 = n := by
    rw [withState,setv_ne _ _ (by decide),setv_ne _ _ (by decide),idx]
  exact hoare_weaken (fun _ l => l) (imply fun _ p => ⟨a,d,small,p⟩)
    (fun _ l => l) (point_store e vm y hn small out)

end Dreggference.Evm.PikkuFoldSeam.Reference.Stream

#assert_std_axioms
  Dreggference.Evm.PikkuFoldSeam.Reference.Stream.draw_run
  Dreggference.Evm.PikkuFoldSeam.Reference.Stream.point_store
