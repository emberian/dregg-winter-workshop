-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.PikkuFoldStreamNext

/-! Rejection in function 8 is the first admissible field draw. Its frame preserves the extension-field packing loop. -/

namespace Dreggference.Evm.PikkuFoldSeam.Reference.Stream
open Dreggference.Evm.PikkuFoldSeam.Reference.C80
open Jaune Dreggference.Evm EvmDsl Straight
open Dreggference.Evm.Tactics (EvmHoare hoare_seq hoare_weaken hoare_skip)
open Dreggference.Evm.ViewCall (rd upd rd_upd_same HaltOk)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 750000


def FrameFq (F G : Mem) :=
  ∀ j, j < 32*35 ∨ memFsSt0 ≤ j ∧ j < ctr ∨ 0x10a0 ≤ j → G j = F j

variable {F G H : Mem} {s : FsTranscript} {i j : Nat}

theorem FrameFq.trans (a : FrameFq F G) (b : FrameFq G H) : FrameFq F H :=
  fun k h => (b k h).trans (a k h)

theorem FrameFq.tmp (h : FrameFq F G) {k : Nat} (x : Nat) (hk : 35 ≤ k ∧ k < 48) :
    FrameFq F (put G k x) := by
  intro a ha
  exact (upd_apart _ _ _ (by rw [word_length]; unfold memFsSt0 at ha; omega)).trans (h a ha)

theorem FrameFq.low (h : FrameFq F G) (k : Nat) (hk : k < 35) : reg G k = reg F k :=
  val_congr fun a _ _ => h _ (.inl (by omega))

theorem FrameFq.read (h : FrameFq F G) (a : Nat) (ha : 0x10a0 ≤ a) : val G a = val F a :=
  val_congr fun k _ _ => h _ (.inr (.inr (by omega)))

theorem Keeps.fq (h : Keeps F G) : FrameFq F G :=
  fun k hk => h _ (by unfold Protected; omega)

def picked (s : FsTranscript) (i : Nat) := firstBelow (fqCandidate s) pkfQ49 i periodF

def Got (s : FsTranscript) (i : Nat) (F G : Mem) :=
  FrameFq F G ∧ ∃ n, picked s i = some (reg G 47,n) ∧ At s n G

private def Waiting (s : FsTranscript) (i j : Nat) :=
  i ≤ j ∧ ∀ k, i ≤ k → k < j → pkfQ49 ≤ fqCandidate s k

private def Poll (s : FsTranscript) (i : Nat) (F G : Mem) :=
  (reg G 35 = 1 ∧ FrameFq F G ∧ ∃ j, Waiting s i j ∧ At s j G) ∨
  (reg G 35 = 0 ∧ Got s i F G)

private def Probe (s : FsTranscript) (i : Nat) (F G : Mem) :=
  reg G 35 = 1 ∧ FrameFq F G ∧
  ∃ j, Waiting s i j ∧ At s (j+1) G ∧ reg G 47 = fqCandidate s j

def maskOp := setVar 47 (eAnd (getVar 47) (pushNat pkfQ49Mask))
def successOp := whenDo (eLt (getVar 47) (pushNat pkfQ49)) (setVar 35 (pushNat 0))

theorem got_after_test (k : FrameFq F G) (u : At s (j+1) G)
    (r : reg G 47 = fqCandidate s j) (hit : Hit (fqCandidate s) pkfQ49 i j) :
    Got s i F (put G 35 0) := by
  refine ⟨k.tmp _ (by decide),j+1,?_,u.move (sameState_put _ _ _ (by decide))⟩
  rw [other _ _ (by decide),r]
  exact fq_hit hit

private theorem check_fq (e : Env) :
    Exec e (Probe s i F) (Poll s i F) successOp := by
  refine branch (fun g => wlt (reg g 47) pkfQ49) (fun _ _ => rfl) ?_ ?_
  · apply C80.start
    intro g ⟨⟨_,k,j,q,u,r⟩,h⟩
    rw [wlt_eq,ite01_ne_zero,r] at h
    exact doneWith (assign e g (by decide) 0 rfl)
      (.inr ⟨same _ _ (by decide),got_after_test k u r ⟨q.1,q.2,h⟩⟩)
  · intro g p h
    obtain ⟨flag,k,j,q,u,r⟩ := p
    rw [wlt_eq,ite01_eq_zero,r] at h
    refine .inl ⟨flag,k,j+1,⟨by have := q.1; omega,?_⟩,u⟩
    intro a ha ha'
    by_cases e : a = j
    · subst a; omega
    · exact q.2 a ha (by omega)

private theorem poll_step (e : Env) (hr : 7 < e.rank) :
    Exec e (fun g => Poll s i F g ∧ reg g 35 ≠ 0) (Poll s i F)
      (seqList [.callFn 7,maskOp,successOp]) := by
  apply C80.start
  intro g ⟨p,ne⟩
  obtain ⟨flag,k,j,q,u⟩ := p.resolve_right (fun z => ne z.1)
  refine hoare_cons (next_call e hr u) ?_
  apply C80.start
  intro f ⟨keep,n,_,x⟩
  refine hoare_cons (assign e f (by decide) (fqCandidate s j) (by rw [← x]; rfl)) ?_
  refine enter ?_ (check_fq e)
  have lt : fqCandidate s j < 2^256 :=
    Nat.lt_trans (show fqCandidate s j < 2^49 from Nat.mod_lt _ (by decide)) (by decide)
  exact ⟨(other _ _ (by decide)).trans ((keep.low _ (by decide)).trans flag),
    (k.trans keep.fq).tmp _ (by decide),j,q,n.move (sameState_put _ _ _ (by decide)),same _ _ lt⟩

theorem fq_call (e : Env) (hr : 8 < e.rank) (u : At s i F) :
    From e F (Got s i F) (.callFn 8) := by
  refine invoke e (fn := pkfFnFsChalFq) hr rfl fun d => ?_
  let inner : Env := ⟨e.ctx,e.w,d,8⟩
  refine hoare_seq (assign inner F (by decide) 1 rfl) ?_
  have init : Poll s i F (put F 35 1) := .inl ⟨same _ _ (by decide),
    FrameFq.tmp (F := F) (G := F) (fun _ _ => rfl) _ (by decide),i,
    ⟨Nat.le_refl _,fun _ h l => False.elim (Nat.not_lt_of_ge h l)⟩,u.move (sameState_put _ _ _ (by decide))⟩
  refine enter init (loop (fun g => reg g 35) (fun _ _ => rfl)
    (poll_step inner (by decide : 7 < 8)) ?_)
  intro g p h
  exact (p.resolve_left (fun z => by have := z.1; omega)).2

end Dreggference.Evm.PikkuFoldSeam.Reference.Stream

#assert_std_axioms
  Dreggference.Evm.PikkuFoldSeam.Reference.Stream.fq_call
