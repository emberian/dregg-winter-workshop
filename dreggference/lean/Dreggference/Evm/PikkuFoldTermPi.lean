-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.PikkuFoldTermDot
import Dreggference.Evm.PikkuFoldMaskLoop

/-! Accumulate the seventeen scaled pi values into the first trace pair, preserving the live masks and coordinate tables. -/

namespace Dreggference.Evm.PikkuFoldSeam.Reference.Stream
open Dreggference.Evm.PikkuFoldSeam.Reference.C80
open Jaune Dreggference.Evm EvmDsl Straight
open Dreggference.Evm.Tactics (EvmHoare hoare_seq hoare_weaken hoare_skip)
open Dreggference.Evm.ViewCall (rd upd rd_upd_same HaltOk)
set_option autoImplicit false
set_option maxRecDepth 5500
set_option maxHeartbeats 550000


def piSrc (p : Nat) := eMload (eAdd (pushNat (32*p)) (eShl (getVar 23) (pushNat 6)))
def piWeight := eMload (eAdd (pushNat 0x1640)
    (eShl (eAdd (eMul (getVar 22) (pushNat 17)) (getVar 23)) (pushNat 5)))
def scaleArgs (l r x : EvmStmt) :=
  seqList [setVar 32 l,setVar 33 r,setVar 34 x,.callFn 4]
def piScale := scaleArgs (piSrc 538) (piSrc 539) piWeight
def piBody := seqList (piScale :: (addCodePair 474 474 ++
    [setVar 23 (eAdd (getVar 23) (pushNat 1))]))
def piOps := [setVar 474 (pushNat 0),setVar 475 (pushNat 0),setVar 23 (pushNat 0),
  whileDo (eLt (getVar 23) (pushNat 17)) piBody]

def PiWords (v : Nat → Vec) (F : Mem) :=
  ∀ i, i < 17 → Small (v i) ∧ AtK F (piBase+2*i) (v i)
def LamWords (w : Vec) (F : Mem) :=
  ∀ t, t < 6 → ∀ i, i < 17 → reg F (178+17*t+i) = get w (49*t+i)
def piTerm (v : Nat → Vec) (w : Vec) (t i : Nat) := scale (v i) (get w (49*t+i))
def PiKeep (F G : Mem) :=
  ∀ i, TerminalSlot i → i ≠ 23 → i ≠ 474 → i ≠ 475 → reg G i = reg F i
def PiState (base : Mem) (v : Nat → Vec) (w : Vec) (t n : Nat) (F : Mem) :=
  PiKeep base F ∧ AtK F 474 (sumK n (piTerm v w t))

variable {F G base : Mem} {a w : Vec} {x j t : Nat} {v : Nat → Vec}

theorem scale_args (e : Env) (hr : 4 < e.rank) (ha : Small a) (hx : x < 2^256)
    {l r z : EvmStmt} (al : CallArg e F l (half a 0)) (ah : CallArg e F r (half a 4))
    (ax : CallArg e F z x) : From e F (Output F (scale a x)) (scaleArgs l r z) := by
  let A := put F 32 (half a 0)
  let B := put A 33 (half a 4)
  let C := put B 34 x
  have fa : InputsKept F A := (InputsKept.refl _).tmp _ (by decide)
  have fb : InputsKept F B := fa.tmp _ (by decide)
  have fc : InputsKept F C := fb.tmp _ (by decide)
  have l : reg C 32 = half a 0 := (other _ _ (by decide : 32 ≠ 34)).trans
    ((other _ _ (by decide : 32 ≠ 33)).trans (same _ _ (pack_lt ha 0)))
  have h : reg C 33 = half a 4 :=
    (other _ _ (by decide : 33 ≠ 34)).trans (same _ _ (pack_lt ha 4))
  unfold scaleArgs
  refine hoare_cons (assign e F (by decide) _ (al _ (.refl _))) ?_
  refine hoare_cons (assign e A (by decide) _ (ah _ fa)) ?_
  refine hoare_cons (assign e B (by decide) _ (ax _ fb)) ?_
  exact hoare_weaken (fun _ z => z) (imply fun _ p => ⟨fc.weak.trans p.1,p.2⟩)
    (fun _ z => z) (scale_call e hr ha l h (same _ _ hx))

theorem pi_arg (e : Env) {p : Nat} (hp : p = 538 ∨ p = 539) (hj : j < 17)
    (q : reg F 23 = j) (h : reg F (p+2*j) = x) : CallArg e F (piSrc p) x := by
  intro G k
  rw [← h,← k.low _ (.inr (by omega))]
  exact loadAt (plusPush (constPush _ (by omega)) (timesPow
    (regPush ((k.low 23 (by decide)).trans q) (by decide)) 6 (by decide) (by omega))
    (by omega)) (by omega) []

theorem weight_arg (e : Env) (ht : t < 6) (hj : j < 17)
    (p : reg F 22 = t) (q : reg F 23 = j) (h : reg F (178+17*t+j) = x) :
    CallArg e F piWeight x := by
  intro G k
  have m := product (cd := e.ctx.calldata)
    (regPush ((k.low 22 (by decide)).trans p) (by decide)) (constPush 17 (by decide))
  rw [wmul_small (by omega)] at m
  rw [← h,← k.low _ (.inr (by omega))]
  exact loadAt (plusPush (constPush 0x1640 (by decide)) (timesPow
    (plusPush m (regPush ((k.low 23 (by decide)).trans q) (by decide)) (by omega))
    5 (by decide) (by omega)) (by omega)) (by omega) []

theorem pi_step (e : Env) (hr : 4 < e.rank) (ht : t < 6) (q : reg base 22 = t)
    (v0 : PiWords v base) (w0 : LamWords w base) (hj : j < 17)
    (idx : reg F 23 = j) (p : PiState base v w t j F) :
    From e F (fun H => reg H 23 = j+1 ∧ PiState base v w t (j+1) H) piBody := by
  have r := (p.1 22 (by decide) (by decide) (by decide) (by decide)).trans q
  obtain ⟨sv,u⟩ := v0 j hj
  have pl : reg F (538+2*j) = half (v j) 0 :=
    (p.1 _ (.inr (.inr (by omega))) (by omega) (by omega) (by omega)).trans u.lo
  have ph : reg F (539+2*j) = half (v j) 4 := by
    rw [show 539+2*j = 538+2*j+1 by omega]
    exact (p.1 _ (.inr (.inr (by omega))) (by omega) (by omega) (by omega)).trans u.hi
  have wl : reg F (178+17*t+j) = get w (49*t+j) :=
    (p.1 _ (.inr (.inr (by omega))) (by omega) (by omega) (by omega)).trans (w0 t ht j hj)
  have hx : get w (49*t+j) < 2^256 := by rw [← wl];exact reg_lt _ _
  have h : From e F (Output F (piTerm v w t j)) piScale :=
    scale_args e hr sv hx (pi_arg e (by decide) hj idx pl) (pi_arg e (by decide) hj idx ph)
      (weight_arg e ht hj r idx wl)
  unfold piBody
  refine hoare_cons h ?_
  apply C80.start
  rintro G ⟨k,res⟩
  have a := p.2.move (k.term (by decide)) (k.term (by decide))
  refine chain (xs := addCodePair 474 474) (y := setVar 23 (eAdd (getVar 23) (pushNat 1)))
    (ys := []) (plusK e (by omega) (sum_small _ _) (b := piTerm v w t j)
      (scale_small _ _) (by decide) (by decide) a res) ?_
  apply C80.start
  rintro H ⟨l,z⟩
  have qh := (l 23 (by decide) (by decide) (by decide)).trans ((k.term (by decide)).trans idx)
  refine doneWith (assignP e 23 (by decide)
    (plusPush (regPush qh (by decide)) (constPush 1 (by decide)) (by omega))) ?_
  refine ⟨same _ _ (by omega),fun i hi b c d => (other _ _ b).trans
    ((l i hi c d).trans ((k.term hi).trans (p.1 i hi b c d))),?_⟩
  rw [sum_step]
  exact z.move (other _ _ (by decide)) (other _ _ (by decide))


theorem pi_clear (F : Mem) :
    let G := put (put (put F 474 0) 475 0) 23 0
    PiKeep F G ∧ reg G 474 = 0 ∧ reg G 475 = 0 := by
  let G := put (put (put F 474 0) 475 0) 23 0
  have k : PiKeep F G := fun i _ a b c =>
    (other _ _ a).trans ((other _ _ c).trans (other _ _ b))
  have a : reg G 474 = 0 := (other _ _ (by decide : 474 ≠ 23)).trans
    ((other _ _ (by decide : 474 ≠ 475)).trans (same _ _ (by decide)))
  have b : reg G 475 = 0 :=
    (other _ _ (by decide : 475 ≠ 23)).trans (same _ _ (by decide))
  exact ⟨k,a,b⟩

theorem pi_start (F : Mem) (v : Nat → Vec) (w : Vec) (t : Nat) :
    PiState F v w t 0 (put (put (put F 474 0) 475 0) 23 0) := by
  obtain ⟨k,a,b⟩ := pi_clear F
  exact ⟨k,zero_pair a b⟩

theorem pi_run (e : Env) (hr : 4 < e.rank) (ht : t < 6) (q : reg F 22 = t)
    (v0 : PiWords v F) (w0 : LamWords w F) :
    From e F (fun G => reg G 23 = 17 ∧ PiState F v w t 17 G) (seqList piOps) := by
  unfold piOps
  refine hoare_cons (putWord e (F := F) (by decide : 474 < 2300) (constPush 0 (by decide))) ?_
  refine hoare_cons (putWord e (by decide : 475 < 2300) (constPush 0 (by decide))) ?_
  refine hoare_cons (assignP e 23 (by decide) (constPush 0 (by decide))) ?_
  exact counted (PiState F v w t) 23 17 (by decide) (by decide)
    (fun _ l _ ix u => pi_step e hr ht q v0 w0 l ix u) (same _ _ (by decide)) (pi_start F v w t)

end Dreggference.Evm.PikkuFoldSeam.Reference.Stream

#assert_std_axioms
  Dreggference.Evm.PikkuFoldSeam.Reference.Stream.scale_args
  Dreggference.Evm.PikkuFoldSeam.Reference.Stream.pi_step
  Dreggference.Evm.PikkuFoldSeam.Reference.Stream.pi_run
