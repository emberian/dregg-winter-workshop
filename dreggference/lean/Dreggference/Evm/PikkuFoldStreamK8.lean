-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.PikkuFoldStreamPack

/-! Complete function 9: eight field draws, four in each returned word. -/

namespace Dreggference.Evm.PikkuFoldSeam.Reference.Stream
open Dreggference.Evm.PikkuFoldSeam.Reference.C80
open Jaune Dreggference.Evm EvmDsl Straight
open Dreggference.Evm.Tactics (EvmHoare hoare_seq hoare_weaken hoare_skip)
open Dreggference.Evm.ViewCall (rd upd rd_upd_same HaltOk)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 750000


variable {F G base : Mem} {s : FsTranscript} {i j : Nat}

def pushChoice := ifThenElse (eLt (getVar 32) (pushNat 4)) (putLane false) (putLane true)
def pushLoop := whileDo (eLt (getVar 32) (pushNat 8)) (seqList [.callFn 8,pushChoice,increment])
def Full (base : Mem) (s : FsTranscript) (i : Nat) (F : Mem) :=
  ∃ a j, Pack base s i a j F ∧ a.size = 8

def GotK (s : FsTranscript) (i : Nat) (base F : Mem) :=
  FrameK base F ∧ ∃ a j, collect s i 8 = some (a,j) ∧ At s j F ∧
    Small a ∧ a.size = 8 ∧ (reg F 46, reg F 47) = packK a

private theorem choose (e : Env) {a : Vec} {x : Nat} (h : Adding base s i a x j F) :
    From e F (Wrote base s i) pushChoice := by
  refine enter h ?_
  refine hoare_seq (condRule e _ (fun g => wlt (reg g 32) 4) (fun _ _ => rfl)) ?_
  refine hoare_if (accepts_haltOk _) (stable _ _) (C80.start ?_) (C80.start ?_)
  · intro g ⟨p,c⟩
    rw [wlt_eq,ite01_ne_zero,p.index] at c
    exact lower_run e p c
  · intro g ⟨p,c⟩
    rw [wlt_eq,ite01_eq_zero,p.index] at c
    exact upper_run e p (Nat.le_of_not_lt c)

private theorem increment_step (e : Env) :
    Exec e (Wrote base s i) (Packing base s i) increment := by
  apply C80.start
  intro g ⟨a,n,k,u,c,r,lt,eq,l,h⟩
  have small : a.size < 2^256 := by omega
  refine doneWith (assign e g (by decide) a.size ?_) ?_
  · have req : a.size = wadd (reg g 32) 1 := by rw [wadd_small (by omega),eq]
    rw [req]; rfl
  · exact ⟨a,n,k.tmp _ (by decide),u.move (sameState_put _ _ _ (by decide)),c,r,lt,
      same _ _ small,(val_upd_apart _ _ (word_length _) (.inr (by decide))).trans l,
      (val_upd_apart _ _ (word_length _) (.inr (by decide))).trans h⟩

private theorem push_loop (e : Env) (hr : 8 < e.rank) :
    Exec e (Packing base s i) (Full base s i) pushLoop := by
  refine loop (fun g => wlt (reg g 32) 8) (fun _ _ => rfl) ?_ ?_
  · apply C80.start
    intro f ⟨⟨a,n,p⟩,hc⟩
    rw [wlt_eq,ite01_ne_zero,p.index] at hc
    refine hoare_cons (fq_call e hr p.cursor) ?_
    apply C80.start
    intro g h
    obtain ⟨j,q⟩ := added p hc h
    exact hoare_seq (choose e q) (increment_step e)
  · intro g h hc
    obtain ⟨a,n,p⟩ := h
    rw [wlt_eq,ite01_eq_zero,p.index] at hc
    exact ⟨a,n,p,Nat.le_antisymm p.size (Nat.le_of_not_lt hc)⟩

theorem k8_call (e : Env) (hr : 9 < e.rank) (u : At s i F) :
    From e F (GotK s i F) (.callFn 9) := by
  refine invoke e (fn := pkfFnFsChalK8) hr rfl fun d => ?_
  let inner : Env := ⟨e.ctx,e.w,d,9⟩
  let A := store F lo 0
  let B := store A hi 0
  let C := put B 32 0
  have k0 : FrameK F F := fun _ _ => rfl
  have k : FrameK F C := ((k0.buffer 0 (.inl rfl)).buffer 0 (.inr rfl)).tmp 0 (by decide)
  have h : At s i C :=
    ((u.buffer 0 (.inl rfl)).buffer 0 (.inr rfl)).move (sameState_put _ _ _ (by decide))
  have p : Packing F s i C := by
    refine ⟨#[],i,k,h,empty_small,rfl,by decide,same _ _ (by decide),?_,?_⟩
    · unfold C B A store put
      rw [val_upd_apart _ _ (word_length _) (.inr (by decide)),
        val_upd_apart _ _ (word_length _) (.inl (by decide)),val_word _ _ (by decide)]; rfl
    · unfold C B store put
      rw [val_upd_apart _ _ (word_length _) (.inr (by decide)),val_word _ _ (by decide)]; rfl
  change From inner F _ (seqList [mstore (pushNat lo) (pushNat 0),
    mstore (pushNat hi) (pushNat 0),setVar 32 (pushNat 0),pushLoop,
    setVar 46 (eMload (pushNat lo)),setVar 47 (eMload (pushNat hi))])
  refine hoare_cons (exactStep (G := A) rfl) ?_
  refine hoare_cons (exactStep (G := B) rfl) ?_
  refine hoare_cons (assign inner B (by decide) 0 rfl) ?_
  refine hoare_cons (enter p (push_loop inner (by decide : 8 < 9))) ?_
  apply C80.start
  intro g ⟨a,n,q,sz⟩
  let D := put g 46 (half a 0)
  have hh : val D hi = half a 4 :=
    (val_upd_apart _ _ (word_length _) (.inr (by decide))).trans q.high
  refine hoare_cons (assign inner g (by decide) (half a 0) (by rw [← q.low]; rfl)) ?_
  refine doneWith (assign inner D (by decide) (half a 4) (by rw [← hh]; rfl)) ?_
  refine ⟨(q.frame.tmp (k := 46) (half a 0) (by decide)).tmp _ (by decide),a,n,
    by rw [← sz]; exact q.done,
    (q.cursor.move (sameState_put _ 46 (half a 0) (by decide))).move (sameState_put _ _ _ (by decide)),
    q.canon,sz,?_⟩
  exact Prod.ext ((other _ _ (by decide)).trans (same _ _ (pack_lt q.canon 0)))
    (same _ _ (pack_lt q.canon 4))

theorem k8_after_absorb (e : Env) (hr : 9 < e.rank)
    (h : FsTranscript.read F = s) (c : s.counter = 0) (u : s.used = 32) :
    From e F (fun g => FrameK F g ∧ ∃ a, draws s 8 = some a ∧ Small a ∧
      a.size = 8 ∧ (reg g 46,reg g 47) = packK a) (.callFn 9) := by
  refine hoare_weaken (fun _ a => a) (imply ?_) (fun _ a => a)
    (k8_call e hr (at_zero _ _ h c u))
  intro g ⟨k,a,n,r,_,small,size,words⟩
  exact ⟨k,a, by rw [collect_draws,r]; rfl,small,size,words⟩

end Dreggference.Evm.PikkuFoldSeam.Reference.Stream

#assert_std_axioms
  Dreggference.Evm.PikkuFoldSeam.Reference.Stream.k8_call
  Dreggference.Evm.PikkuFoldSeam.Reference.Stream.k8_after_absorb
