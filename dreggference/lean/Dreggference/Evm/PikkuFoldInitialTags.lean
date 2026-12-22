-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.PikkuFoldInitialZeros

/-! Rank-selected digest, bFresh in little-endian order and the descriptor payload. -/

namespace Dreggference.Evm.PikkuFoldSeam.Reference.Stream
open Dreggference.Evm.PikkuFoldSeam.Reference.C80
open Jaune Dreggference.Evm EvmDsl Straight
open Dreggference.Evm.Tactics (EvmHoare hoare_seq hoare_weaken hoare_skip)
open Dreggference.Evm.ViewCall (rd upd rd_upd_same HaltOk)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 750000


abbrev Word256 := Dreggference.Evm.Word
variable {F G : Mem} {k : Nat} {s : FsTranscript} {cd : Bytes}

def zeroDigest (k : Nat) :=
  if k = 4 then pkfZeroCmAccDigK4 else if k = 5 then pkfZeroCmAccDigK5 else pkfZeroCmAccDigK6

def chooseDigest := ifThenElse (eEq (getVar 7) (pushNat 4))
    (setVar 22 (pushWord pkfZeroCmAccDigK4))
    (ifThenElse (eEq (getVar 7) (pushNat 5))
      (setVar 22 (pushWord pkfZeroCmAccDigK5))
      (setVar 22 (pushWord pkfZeroCmAccDigK6)))

private theorem put_digest {P : Mem → Prop} (e : Env) (x : Word256)
    (test : ∀ f, P f → PreparedState cd k s f ∧ x = zeroDigest k) :
    Exec e P (fun f => PreparedState cd k s f ∧ reg f 22 = (zeroDigest k).toNat)
      (setVar 22 (pushWord x)) := by
  apply C80.start
  intro f p
  obtain ⟨h,eq⟩ := test f p
  exact doneWith (assign e f (by decide) _ (push_const _ _ _))
    ⟨h.put _ (by decide),(same _ _ x.isLt).trans (congrArg BitVec.toNat eq)⟩

theorem choose_digest (e : Env) :
    Exec e (PreparedState cd k s) (fun f => PreparedState cd k s f ∧ reg f 22 = (zeroDigest k).toNat)
      chooseDigest := by
  refine hoare_seq (condRule e _ (fun f => weq (reg f 7) 4) (fun _ _ => rfl)) ?_
  refine hoare_if (accepts_haltOk _) (stable _ _) (put_digest e _ ?_) ?_
  · intro f ⟨h,c⟩
    rw [weq_eq,ite01_ne_zero,h.1.1.1.2.2.2.2.2.1] at c
    exact ⟨h,by rw [zeroDigest,ite_eq_left c]⟩
  refine hoare_seq (condRule e _ (fun f => weq (reg f 7) 5) (fun _ _ => rfl)) ?_
  refine hoare_if (accepts_haltOk _) (stable _ _) (put_digest e _ ?_) (put_digest e _ ?_)
  · intro f ⟨⟨h,_⟩,c⟩
    rw [weq_eq,ite01_ne_zero,h.1.1.1.2.2.2.2.2.1] at c
    exact ⟨h,by rw [zeroDigest,ite_eq_right (by omega),ite_eq_left c]⟩
  · intro f ⟨⟨h,c⟩,d⟩
    rw [weq_eq,ite01_eq_zero,h.1.1.1.2.2.2.2.2.1] at c d
    exact ⟨h,by rw [zeroDigest,ite_eq_right c,ite_eq_right d]⟩

def firstTag := writeDescriptor16 payload (getVar 5) (getVar 6) (getVar 7) (getVar 24) ::
  setArgs 1 (pushNat 16)

theorem first_tag (e : Env) (hr : 6 < e.rank) (s : FsTranscript) (k : Nat) :
    Exec e (PreparedState e.ctx.calldata k s)
      (PreparedState e.ctx.calldata k (s.absorb 1 (descriptor e.ctx.calldata k))) (seqList firstTag) := by
  apply C80.start
  intro f h
  refine hoare_seq (descriptor_run e (by omega) h.1) ?_
  apply C80.start
  intro g p
  exact simple_op e hr (t := 1) (by decide) _ (show (descriptor e.ctx.calldata k).length = 16 by
    simp [descriptor,leBytes]) (by decide) h p

def freshTag := [callBswap64 (getVar 8),
  mstore (pushNat payload) (eShl (getVar 43) (pushNat 192))] ++ setArgs 9 (pushNat 8)

theorem fresh_tag (e : Env) (hr : 6 < e.rank) (s : FsTranscript) (k : Nat) :
    Exec e (PreparedState e.ctx.calldata k s)
      (PreparedState e.ctx.calldata k (s.absorb 9 (leBytes 8 (bFreshOf e.ctx.calldata k))))
      (seqList freshTag) := by
  apply C80.start
  intro f h
  let x := reg f 8
  have eq : x = bFreshOf e.ctx.calldata k := h.1.1.1.2.2.2.2.2.2.2.2.1
  unfold freshTag
  simp only [List.cons_append,List.nil_append]
  refine hoare_cons (swap64 e (by omega) f (reg_lt f 8) rfl) ?_
  apply C80.start
  intro g ⟨fr,v⟩
  let A := store g payload (topCounter x)
  have sameMem : SamePayload f g := by
    intro j hj
    exact fr j (by unfold memFsSt0 at hj; omega)
  have len : (leBytes 8 x).length = 8 := by simp [leBytes]
  refine hoare_cons (exactStep (G := A) ?_) ?_
  · unfold A store topCounter x
    rw [← v]; rfl
  · rw [← eq]
    refine simple_op e hr (t := 9) (by decide) _ len (by decide) h
      ⟨sameMem.write _ (by unfold payload; omega),?_⟩
    rw [len,write_take _ _ _ _ (by decide),counter_bytes]

theorem absorb_word (e : Env) (hr : 6 < e.rank) (s : FsTranscript) (k t : Nat)
    (ht : t < 256) (x : Nat) (src : EvmStmt)
    (run : ∀ f, Sections e.ctx.calldata k (reg f) →
      prun e.ctx.calldata src (f,[]) = some (f,[x])) :
    Exec e (PreparedState e.ctx.calldata k s)
      (PreparedState e.ctx.calldata k (s.absorb (UInt8.ofNat t) (word x)))
      (fsAbsorbWord32 t src) := by
  apply C80.start
  intro f h
  exact hoare_weaken (fun _ p => p) (imply (fun _ h' => h.after h')) (fun _ p => p)
    (word_op e hr t ht x src (run _ h.1) h.2)

end Dreggference.Evm.PikkuFoldSeam.Reference.Stream

#assert_std_axioms
  Dreggference.Evm.PikkuFoldSeam.Reference.Stream.choose_digest
  Dreggference.Evm.PikkuFoldSeam.Reference.Stream.first_tag
  Dreggference.Evm.PikkuFoldSeam.Reference.Stream.fresh_tag
  Dreggference.Evm.PikkuFoldSeam.Reference.Stream.absorb_word
