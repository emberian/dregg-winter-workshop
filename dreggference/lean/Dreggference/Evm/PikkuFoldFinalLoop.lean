-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.PikkuFoldFinalProduct

/-! The six trace terms accumulate at words 19 and 20 without changing the returned claim, seed, nonce or cosine table. -/

namespace Dreggference.Evm.PikkuFoldSeam.Reference.Stream
open Dreggference.Evm.PikkuFoldSeam.Reference.C80
open Jaune Dreggference.Evm EvmDsl Straight
open Dreggference.Evm.Tactics (EvmHoare hoare_seq hoare_weaken hoare_skip)
open Dreggference.Evm.ViewCall (rd upd rd_upd_same HaltOk)
set_option autoImplicit false
set_option maxRecDepth 5500
set_option maxHeartbeats 550000


def TermState (base : Mem) (v : Nat → Vec) (t : Nat) (F : Mem) :=
  FinalKeep base F ∧ AtK F 19 (sumK t v)

variable {base F G : Mem} {ps : Array Vec} {u w g : Vec} {seed t : Nat}

theorem finish_step (e : Env) (hr : 2 < e.rank) {v : Nat → Vec} (ht : t < 6)
    (hv : Small (v t)) (s : TermState base v t F) :
    Exec e (ProductOut F t (v t)) (fun G => reg G 22 = t+1 ∧ TermState base v (t+1) G)
      (seqList (addCodePair 19 19 ++ [bump22])) := by
  apply C80.start
  rintro G ⟨k,left,right,idx,z⟩
  have a : AtK G 19 (sumK t v) := by
    exact s.2.move left right
  refine chain (xs := addCodePair 19 19) (y := bump22) (ys := [])
    (plusK e hr (sum_small _ _) hv (by decide) (by decide) a z) ?_
  apply C80.start
  rintro H ⟨l,y⟩
  have q := (l 22 (by decide) (by decide) (by decide)).trans idx
  refine doneWith (assignP e 22 (by decide)
    (plusPush (regPush q (by decide)) (constPush 1 (by decide)) (by omega))) ?_
  refine ⟨same _ _ (by omega),?_,?_⟩
  · intro i h
    have hi := h
    unfold FinalKey at hi
    exact (other _ _ (by omega)).trans ((l _ h.term (by omega) (by omega)).trans
      ((k i h).trans (s.1 i h)))
  · rw [sum_step]
    exact y.move (other _ _ (by decide)) (other _ _ (by decide))

theorem term_step (e : Env) (hr : 16 < e.rank) (p : TraceRows ps u w g seed base)
    (ht : t < 6) (ix : reg F 22 = t) (s : TermState base (traceTerm ps u w g seed) t F) :
    From e F (fun G => reg G 22 = t+1 ∧ TermState base (traceTerm ps u w g seed) (t+1) G)
      termBody := by
  have v : Small (traceTerm ps u w g seed t) := mul_small _ _
  exact chain (xs := evalOps) (y := call4 false (getVar 19) (getVar 46))
    (ys := (addCodePair 19 19).tail ++ [bump22])
    (eval_term e hr ht ix (p.move s.1)) (finish_step e (by omega) ht v s)

theorem terms_start (F : Mem) (v : Nat → Vec) :
    TermState F v 0 (put (put (put F 19 0) 20 0) 22 0) := by
  let B := put (put (put F 19 0) 20 0) 22 0
  have k : FinalKeep F B := by
    intro i h
    unfold FinalKey at h
    exact (other _ _ (by omega)).trans ((other _ _ (by omega)).trans (other _ _ (by omega)))
  have l : reg B 19 = 0 := (other _ _ (by decide : 19 ≠ 22)).trans
    ((other _ _ (by decide : 19 ≠ 20)).trans (same _ _ (by decide)))
  have h : reg B 20 = 0 :=
    (other _ _ (by decide : 20 ≠ 22)).trans (same _ _ (by decide))
  exact ⟨k,zero_pair l h⟩

theorem six_terms_run (e : Env) (hr : 16 < e.rank) (p : TraceRows ps u w g seed F) :
    From e F (TermState F (traceTerm ps u w g seed) 6) traceEnd := by
  rw [end_code]
  unfold termOps
  refine hoare_cons (assignP e 19 (by decide) (F := F) (constPush 0 (by decide))) ?_
  refine hoare_cons (assignP e 20 (by decide) (constPush 0 (by decide))) ?_
  refine hoare_cons (assignP e 22 (by decide) (constPush 0 (by decide))) ?_
  exact hoare_weaken (fun _ z => z) (imply fun _ z => z.2) (fun _ z => z)
    (counted (TermState F (traceTerm ps u w g seed)) 22 6 (by decide) (by decide)
      (fun _ t _ ix s => term_step e hr p t ix s) (same _ _ (by decide)) (terms_start F _))

end Dreggference.Evm.PikkuFoldSeam.Reference.Stream

#assert_std_axioms
  Dreggference.Evm.PikkuFoldSeam.Reference.Stream.six_terms_run
