-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.PikkuFoldTermWords

/-! Stage one equality-table split. Save the old word pair and compute both byte offsets before multiplying. -/

namespace Dreggference.Evm.PikkuFoldSeam.Reference.Stream
open Dreggference.Evm.PikkuFoldSeam.Reference.C80
open Jaune Dreggference.Evm EvmDsl Straight
open Dreggference.Evm.Tactics (EvmHoare hoare_seq hoare_weaken hoare_skip)
open Dreggference.Evm.ViewCall (rd upd rd_upd_same HaltOk)
set_option autoImplicit false
set_option maxRecDepth 5500
set_option maxHeartbeats 550000


abbrev eqSlot : Nat := 572
def eqRead (p k : Nat) := eMload (eAdd (pushNat (32*p)) (getVar k))
def eqLoadOps := [
  setVar 136 (eShl (getVar 135) (pushNat 6)),
  setVar 137 (eShl (eAdd (getVar 135) (getVar 26)) (pushNat 6)),
  setVar 478 (eqRead eqSlot 136),
  setVar 479 (eqRead (eqSlot+1) 136)]
def eqMul := mulArgs (getVar 478) (getVar 479) (getVar 474) (getVar 475)

def EqKept (F G : Mem) :=
  ∀ i, TerminalSlot i → i ≠ 136 → i ≠ 137 → i ≠ 478 → i ≠ 479 → reg G i = reg F i

structure EqLoaded (base : Mem) (j n : Nat) (v r : Vec) (F : Mem) : Prop where
  frame : EqKept base F
  lo : reg F 136 = j*64
  hi : reg F 137 = (j+n)*64
  old : AtK F 478 v
  point : AtK F 474 r

variable {F G base : Mem} {j n i : Nat} {v r : Vec}

theorem EqKept.write (k : EqKept base F) (x : Nat) (hi : i = 136 ∨ i = 137 ∨ i = 478 ∨ i = 479) :
    EqKept base (put F i x) := fun u a b c d e =>
  (other _ _ (by omega)).trans (k _ a b c d e)

theorem eqReadPush {p k x : Nat} {cd : Bytes} (hp : p ≤ 2000) (hk : k < 2300)
    (hj : j < 32) (q : reg F k = j*64) (z : reg F (p+2*j) = x) :
    Pushes cd F (eqRead p k) x := by
  have l : Pushes cd F (getVar k) (j*64) := by rw [← q];exact readWord hk
  rw [← z]
  exact loadAt (plusPush (constPush _ (by omega)) l (by omega)) (by omega)

theorem eq_load (e : Env) (hn : n ≤ 8) (hj : j < n)
    (q : reg F 135 = j) (t : reg F 26 = n) (a : AtK F (eqSlot+2*j) v) (b : AtK F 474 r) :
    From e F (EqLoaded F j n v r) (seqList eqLoadOps) := by
  have k : EqKept F F := fun _ _ _ _ _ _ => rfl
  have q0 : Pushes e.ctx.calldata F (getVar 135) j := by rw [← q];exact readWord (by decide)
  unfold eqLoadOps
  refine hoare_cons (putWord e (by decide : 136 < 2300) (timesPow q0 6 (by decide) (by omega))) ?_
  let A := put F 136 (j*64)
  have ka : EqKept F A := k.write _ (by decide)
  have qa : reg A 135 = j := (other _ _ (by decide : 135 ≠ 136)).trans q
  have ta : reg A 26 = n := (other _ _ (by decide : 26 ≠ 136)).trans t
  have q1 : Pushes e.ctx.calldata A (getVar 135) j := by rw [← qa];exact readWord (by decide)
  refine hoare_cons (putWord e (by decide : 137 < 2300) (timesPow
    (plusPush q1 (regPush ta (by decide)) (by omega)) 6 (by decide) (by omega))) ?_
  let B := put A 137 ((j+n)*64)
  have kb : EqKept F B := ka.write _ (by decide)
  have l : reg B 136 = j*64 := (other _ _ (by decide : 136 ≠ 137)).trans (same _ _ (by omega))
  have u : reg B 137 = (j+n)*64 := same _ _ (by omega)
  have bl : reg B (eqSlot+2*j) = half v 0 := by
    unfold eqSlot at *
    exact (kb _ (.inr (.inr (by omega))) (by omega) (by omega) (by omega) (by omega)).trans a.lo
  refine hoare_cons (putWord e (by decide : 478 < 2300)
    (eqReadPush (by decide) (by decide) (by omega) l bl)) ?_
  let C := put B 478 (half v 0)
  have kc : EqKept F C := kb.write _ (by decide)
  have cl : reg C 136 = j*64 := (other _ _ (by decide : 136 ≠ 478)).trans l
  have ch : reg C (eqSlot+1+2*j) = half v 4 := by
    rw [show eqSlot+1+2*j = eqSlot+2*j+1 by omega]
    unfold eqSlot at *
    exact (kc _ (.inr (.inr (by omega))) (by omega) (by omega) (by omega) (by omega)).trans a.hi
  refine doneWith (putWord e (by decide : 479 < 2300)
    (eqReadPush (by decide) (by decide) (by omega) cl ch)) ?_
  let D := put C 479 (half v 4)
  have kd : EqKept F D := kc.write _ (by decide)
  have hv : half v 0 < 2^256 := by rw [← bl];exact reg_lt _ _
  have hw : half v 4 < 2^256 := by rw [← ch];exact reg_lt _ _
  exact ⟨kd,(other _ _ (by decide)).trans cl,(other _ _ (by decide)).trans
    ((other _ _ (by decide)).trans u),AtK.ofHalves
      ((other _ _ (by decide)).trans (same _ _ hv)) (same _ _ hw),
    b.move (kd _ (by decide) (by decide) (by decide) (by decide) (by decide))
      (kd _ (by decide) (by decide) (by decide) (by decide) (by decide))⟩

theorem term_arg (e : Env) {x : Nat} (hi : TerminalSlot i) (p : reg F i = x) :
    CallArg e F (getVar i) x := by
  intro G h
  rw [← p,← h.weak.term hi]
  exact readWord (by unfold TerminalSlot at hi;omega) []

theorem eq_multiply (e : Env) (hr : 5 < e.rank) (a : Small v) (b : Small r) :
    Exec e (EqLoaded base j n v r)
      (fun G => EqLoaded base j n v r G ∧ AtK G 46 (Reference.mul v r)) eqMul := by
  apply C80.start
  intro F p
  refine hoare_weaken (fun _ z => z) (imply ?_) (fun _ z => z)
    (mul_args e hr a b (term_arg e (by decide) p.old.lo) (term_arg e (by decide) p.old.hi)
      (term_arg e (by decide) p.point.lo) (term_arg e (by decide) p.point.hi))
  rintro G ⟨g,q⟩
  exact ⟨⟨fun i l m t w y => (g.term l).trans (p.frame i l m t w y),
    (g.term (by decide)).trans p.lo,(g.term (by decide)).trans p.hi,
    p.old.move (g.term (by decide)) (g.term (by decide)),
    p.point.move (g.term (by decide)) (g.term (by decide))⟩,q⟩

end Dreggference.Evm.PikkuFoldSeam.Reference.Stream

#assert_std_axioms
  Dreggference.Evm.PikkuFoldSeam.Reference.Stream.eq_load
  Dreggference.Evm.PikkuFoldSeam.Reference.Stream.eq_multiply
