-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.PikkuFoldGammaBank

/-! Build the six-term initial claim, preserving all weight, trace and gamma records and the draw position. -/

namespace Dreggference.Evm.PikkuFoldSeam.Reference.Stream
open Dreggference.Evm.PikkuFoldSeam.Reference.C80
open Jaune Dreggference.Evm EvmDsl Straight
open Dreggference.Evm.Tactics (EvmHoare hoare_seq hoare_weaken hoare_skip)
open Dreggference.Evm.ViewCall (rd upd rd_upd_same HaltOk)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 750000


variable {F G H : Mem} {cd : Bytes} {k n t j : Nat} {a b : Vec}

def GammaInv (cd : Bytes) (k : Nat) (F : Mem) :=
  ∃ a t j, t ≤ 6 ∧ Gamma cd k a t j F
def GammaEnd (cd : Bytes) (k : Nat) (F : Mem) :=
  ∃ a j, Gamma cd k a 6 j F

def productCode := timesTrace :: addClaim
def nextTrace := setVar 22 (eAdd (getVar 22) (pushNat 1))
def gammaBody := EvmStmt.callFn 9 :: (gammaWrites ++ (productCode ++ [nextTrace]))
def gammaLoop := whileDo (eLt (getVar 22) (pushNat 6)) (seqList gammaBody)

theorem contribution (e : Env) (hr : 5 < e.rank) (ht : t < 6)
    (ha : Small a) (hb : Small b) (idx : reg F 22 = t)
    (left : claim F = packK a) (right : (reg F 46,reg F 47) = packK b)
    (tr : Traces cd k 6 F) :
    From e F (fun g => Live F g ∧ claim g = packK
      (Reference.add a (Reference.mul b (msgK cd k t)))) (seqList productCode) := by
  refine hoare_seq (times_trace e hr ht hb right idx tr) ?_
  apply C80.start
  intro g ⟨frame,product⟩
  have l : claim g = packK a := by
    rw [claim,frame.low _ (by decide),frame.low _ (by decide)]
    exact left
  exact hoare_weaken (fun _ p => p)
    (imply fun _ q => ⟨(Live.of_mul frame).trans q.1,q.2⟩) (fun _ p => p)
    (accumulate e (by omega) ha (mul_small b (msgK cd k t)) l product)

theorem increment_trace (e : Env) (ht : t < 6)
    (p : Archive cd k a (t+1) F) (ha : Small a) (size : a.size = 8*(t+1))
    (h : collect (gammaState cd k) 0 (8*(t+1)) = some (a,j))
    (u : At (gammaState cd k) j F) (idx : reg F 22 = t)
    (left : claim F = packK (gammaSum cd k a (t+1))) :
    From e F (GammaInv cd k) nextTrace := by
  refine doneWith (assign e F (by decide) (t+1) ?_) ?_
  · have eq : t+1 = wadd (reg F 22) 1 := by rw [idx,wadd_small (by omega)]
    rw [eq];rfl
  · refine ⟨a,t+1,j,ht,p.put _ _ (by decide),size,ha,h,
      u.move (sameState_put _ _ _ (by decide)),same _ _ (by omega),?_⟩
    rw [claim,other _ _ (by decide),other _ _ (by decide)]
    exact left

theorem gamma_step (e : Env) (hr : 9 < e.rank) (ht : t < 6) (p : Gamma cd k a t j F) :
    From e F (GammaInv cd k) (seqList gammaBody) := by
  refine hoare_cons (k8_call e hr p.cursor) ?_
  apply C80.start
  intro g ⟨fg,b,u,r,cu,hb,sz,vals⟩
  have g22 : reg g 22 = t := (fg.low _ (by decide)).trans p.index
  let D := cacheGamma g t
  have d : Archive cd k (a++b) (t+1) D := gamma_store (p.past.fq fg) p.size sz vals
  have d22 : reg D 22 = t := (gamma_preserve g t _ (by decide)).trans g22
  have dval : (reg D 46,reg D 47) = packK b := by
    unfold D
    rw [gamma_preserve _ _ _ (by decide),gamma_preserve _ _ _ (by decide),vals]
  have dclaim : claim D = packK (gammaSum cd k a t) := by
    unfold claim D
    rw [gamma_preserve _ _ _ (by decide),gamma_preserve _ _ _ (by decide),
        fg.low _ (by decide),fg.low _ (by decide)]
    exact p.acc
  have joint : collect (gammaState cd k) 0 (8*(t+1)) = some (a++b,u) := by
    rw [Nat.mul_succ]; exact collect_join p.got r
  have len : (a++b).size = 8*(t+1) := by rw [Array.size_append,p.size,sz];omega
  refine chain (xs := gammaWrites) (y := timesTrace) (ys := addClaim ++ [nextTrace])
    (gamma_writes e ht g22) ?_
  refine chain (xs := productCode) (y := nextTrace) (ys := [])
    (contribution e (by omega) ht (a := gammaSum cd k a t) (sum_small _ _) hb d22 dclaim dval d.traces) ?_
  apply C80.start
  intro m ⟨dm,out⟩
  exact increment_trace e ht (d.live dm) (join_small p.small hb) len joint
    ((gamma_cursor t cu).live dm) ((dm.1 _ (.inr rfl)).trans d22)
    (by rw [sum_new p.size sz]; exact out)

theorem gamma_loop (e : Env) (hr : 9 < e.rank) :
    Exec e (GammaInv cd k) (GammaEnd cd k) gammaLoop := by
  refine loop (fun f => wlt (reg f 22) 6) (fun _ _ => rfl) ?_ ?_
  · apply C80.start
    intro f ⟨⟨v,l,u,_,p⟩,c⟩
    rw [wlt_eq,ite01_ne_zero,p.index] at c
    exact gamma_step e hr c p
  · intro f inv c
    obtain ⟨v,l,u,lt,p⟩ := inv
    rw [wlt_eq,ite01_eq_zero,p.index] at c
    have eq : l = 6 := by omega
    rw [eq] at p
    exact ⟨v,u,p⟩

def beginGamma := [setVar 17 (pushNat 0),setVar 18 (pushNat 0),setVar 22 (pushNat 0),gammaLoop]

theorem packed_zero (cd : Bytes) (k : Nat) (xs : Vec) :
    packK (gammaSum cd k xs 0) = (0,0) := by
  have empty (f : Nat → Vec) : sumK 0 f = Reference.zero := rfl
  rw [gammaSum,empty]
  decide +kernel

theorem begin_gamma (e : Env) (hr : 9 < e.rank) :
    Exec e (BeforeGamma cd k) (GammaEnd cd k) (seqList beginGamma) := by
  apply C80.start
  intro f ⟨p,st,tr,w⟩
  let A := put f 17 0
  let B := put A 18 0
  let C := put B 22 0
  have a : Archive cd k #[] 0 f := ⟨p,w,tr,fun i hi => by omega⟩
  have c : Archive cd k #[] 0 C :=
    ((a.put 17 0 (by decide)).put 18 0 (by decide)).put 22 0 (by decide)
  have u := at_zero _ _ st rfl rfl
  have d : At (gammaState cd k) 0 C :=
    ((u.move (sameState_put f 17 0 (by decide))).move
      (sameState_put A 18 0 (by decide))).move (sameState_put B 22 0 (by decide))
  have eq : claim C = (0,0) := by
    unfold claim C B A
    rw [other _ _ (by decide : 17 ≠ 22),other _ _ (by decide : 18 ≠ 22),
      other _ _ (by decide : 17 ≠ 18),same _ _ (by decide),same _ _ (by decide)]
  have inv : GammaInv cd k C :=
    ⟨#[],0,0,by decide,c,rfl,empty_small,collect_zero _ _,d,same _ _ (by decide),
      eq.trans (packed_zero cd k #[]).symm⟩
  unfold beginGamma
  refine hoare_cons (assign e f (by decide) 0 rfl) ?_
  refine hoare_cons (assign e A (by decide) 0 rfl) ?_
  exact hoare_seq (assign e B (by decide) 0 rfl) (enter inv (gamma_loop e hr))

end Dreggference.Evm.PikkuFoldSeam.Reference.Stream

#assert_std_axioms
  Dreggference.Evm.PikkuFoldSeam.Reference.Stream.contribution
  Dreggference.Evm.PikkuFoldSeam.Reference.Stream.gamma_step
  Dreggference.Evm.PikkuFoldSeam.Reference.Stream.begin_gamma
