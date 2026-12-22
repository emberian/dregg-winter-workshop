-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.PikkuFoldDftStep

/-! Compose disjoint butterfly pairs into the actual unrolled four-stage transform in function 12. -/

namespace Dreggference.Evm.PikkuFoldSeam.Reference.Stream
open Dreggference.Evm.PikkuFoldSeam.Reference.C80
open Jaune Dreggference.Evm EvmDsl Straight
open Dreggference.Evm.Tactics (EvmHoare hoare_seq hoare_weaken hoare_skip)
open Dreggference.Evm.ViewCall (rd upd rd_upd_same HaltOk)
set_option autoImplicit false
set_option maxRecDepth 5500
set_option maxHeartbeats 550000


def wireNo (s k : Nat) := k/(2*2^s)*2^s+k%2^s
def DftRows (d : Bool) (v : Nat → Nat) (s : Nat) (F : Mem) :=
  ∀ k, k < 16 → reg F (dftBase+k) = dft d v s k

structure DftState (base : Mem) (d : Bool) (v : Nat → Nat) (s : Nat) (F : Mem) : Prop where
  kept : DftKeep base F
  tw : TwOK F
  ptr : reg F 32 = 32*twStart d
  rows : DftRows d v s F

def DftPartial (base : Mem) (d : Bool) (v : Nat → Nat) (s n : Nat) (F : Mem) :=
  DftKeep base F ∧ TwOK F ∧ reg F 32 = 32*twStart d ∧
    ∀ k, k < 16 → reg F (dftBase+k) = if wireNo s k < n then dft d v (s+1) k else dft d v s k

variable {base F : Mem} {d : Bool} {v : Nat → Nat} {s i : Nat}

theorem dft_next (e : Env) (hs : s < 4) (hi : i < 8) :
    Exec e (DftPartial base d v s i) (DftPartial base d v s (i+1)) (dftPair s i) := by
  apply start
  rintro F ⟨frame,tw,t,row⟩
  obtain ⟨ha,hb,_,route⟩ : Route s i := routes ⟨s,hs⟩ ⟨i,hi⟩
  have wa : wireNo s (firstLane s i) = i := (route ⟨_,ha⟩).mp (.inl rfl)
  have wb : wireNo s (secondLane s i) = i := (route ⟨_,hb⟩).mp (.inr rfl)
  have l := row _ ha
  have r := row _ hb
  rw [wa,ite_eq_right (Nat.lt_irrefl _)] at l
  rw [wb,ite_eq_right (Nat.lt_irrefl _)] at r
  have p := dft_step e tw t hs hi (x := dft d v s (firstLane s i))
    (y := dft d v s (secondLane s i)) (lin_lt _ _ _) (lin_lt _ _ _) l r
  refine hoare_weaken (fun _ z => z) (imply ?_) (fun _ z => z) p
  rintro G ⟨a,b,keep⟩
  have f : DftKeep F G := by
    intro j n1 n2 h
    unfold dftBase powBase at *
    exact keep j n1 n2 (by omega) (by omega)
  refine ⟨fun j n m h => (f j n m h).trans (frame j n m h),
    tw.move (fun j l _ => f j (by unfold twBase at l;omega) (by unfold twBase at l;omega)
      (.inr (by unfold twBase at l;unfold powBase;omega))),
    (f _ (by decide) (by decide) (.inl (by decide))).trans t,?_⟩
  intro k hk
  by_cases h : wireNo s k = i
  · rw [ite_eq_left (by omega)]
    rcases (route ⟨k,hk⟩).mpr h with hl|hr
    · change k = _ at hl
      rw [hl,(butterfly d v hs hi).1]
      exact a
    · change k = _ at hr
      rw [hr,(butterfly d v hs hi).2]
      exact b
  · rw [keep _ (by unfold dftBase;omega) (by unfold dftBase;omega)
      (fun eq => h ((route ⟨k,hk⟩).mp (.inl (Nat.add_left_cancel eq))))
      (fun eq => h ((route ⟨k,hk⟩).mp (.inr (Nat.add_left_cancel eq)))),row k hk]
    split <;> split <;> first | rfl | omega

def dftStage (s : Nat) := (List.range 8).map (dftPair s)

theorem dft_stage (e : Env) (hs : s < 4) :
    Exec e (DftState base d v s) (DftState base d v (s+1)) (seqList (dftStage s)) := by
  have stage : Exec e (DftPartial base d v s 0) (DftPartial base d v s 8)
      (seqList (dftStage s)) := by
    unfold dftStage
    refine hoare_cons (dft_next e hs (by decide : 0 < 8)) ?_
    refine hoare_cons (dft_next e hs (by decide : 1 < 8)) ?_
    refine hoare_cons (dft_next e hs (by decide : 2 < 8)) ?_
    refine hoare_cons (dft_next e hs (by decide : 3 < 8)) ?_
    refine hoare_cons (dft_next e hs (by decide : 4 < 8)) ?_
    refine hoare_cons (dft_next e hs (by decide : 5 < 8)) ?_
    refine hoare_cons (dft_next e hs (by decide : 6 < 8)) ?_
    exact dft_next e hs (by decide : 7 < 8)
  refine hoare_weaken (imply ?_) (imply ?_) (fun _ z => z) stage
  · intro F p
    exact ⟨p.kept,p.tw,p.ptr,fun j l => by rw [ite_eq_right (by omega), p.rows j l]⟩
  · rintro F ⟨k,t,r,w⟩
    refine ⟨k,t,r,fun j l => ?_⟩
    rw [w j l,ite_eq_left (show wireNo s j < 8 from phases ⟨s,hs⟩ ⟨j,l⟩)]

theorem dft_body (e : Env) :
    Exec e (DftState base d v 0) (DftState base d v 4) pkfFnDft16.body := by
  change Exec e _ _ (seqList (dftStage 0 ++ (dftStage 1 ++ (dftStage 2 ++ dftStage 3))))
  refine chain (xs := dftStage 0) (y := dftPair 1 0)
    (ys := (dftStage 1).tail ++ dftStage 2 ++ dftStage 3) (dft_stage e (by decide : 0 < 4)) ?_
  refine chain (xs := dftStage 1) (y := dftPair 2 0)
    (ys := (dftStage 2).tail ++ dftStage 3) (dft_stage e (by decide : 1 < 4)) ?_
  refine chain (xs := dftStage 2) (y := dftPair 3 0)
    (ys := (dftStage 3).tail) (dft_stage e (by decide : 2 < 4)) ?_
  exact dft_stage e (by decide : 3 < 4)

theorem dft_call (e : Env) (hr : 12 < e.rank) (h : TwOK F)
    (p : reg F 32 = 32*twStart d) (l : DftRows d v 0 F) :
    From e F (DftState F d v 4) (.callFn 12) :=
  invoke e (fn := pkfFnDft16) hr rfl fun _ =>
    enter ⟨fun _ _ _ _ => rfl,h,p,l⟩ (dft_body _)

end Dreggference.Evm.PikkuFoldSeam.Reference.Stream

#assert_std_axioms
  Dreggference.Evm.PikkuFoldSeam.Reference.Stream.dft_next
  Dreggference.Evm.PikkuFoldSeam.Reference.Stream.dft_call
