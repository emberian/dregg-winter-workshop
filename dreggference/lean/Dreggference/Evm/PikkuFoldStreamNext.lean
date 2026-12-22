-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.PikkuFoldStreamRefill

/-! The u64 call reads exactly the requested chunk. Its writes preserve every draw client below register 36 and above the stream state. -/

namespace Dreggference.Evm.PikkuFoldSeam.Reference.Stream
open Dreggference.Evm.PikkuFoldSeam.Reference.C80
open Jaune Dreggference.Evm EvmDsl Straight
open Dreggference.Evm.Tactics (EvmHoare hoare_seq hoare_weaken hoare_skip)
open Dreggference.Evm.ViewCall (rd upd rd_upd_same HaltOk)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 750000


variable {F G : Mem} {s : FsTranscript} {b o i : Nat}

def SameState (F G : Mem) := ∀ a, memFsSt0 ≤ a → G a = F a

theorem SameState.read (h : SameState F G) (a : Nat) (ha : memFsSt0 ≤ a) :
    val G a = val F a := val_congr fun j _ _ => h _ (by omega)

theorem sameState_put (F : Mem) (i x : Nat) (hi : i < 48) : SameState F (put F i x) := by
  intro a h
  unfold memFsSt0 at h
  exact upd_apart _ _ _ (.inr (by rw [word_length]; omega))

theorem At.move (h : At s i F) (e : SameState F G) : At s i G := by
  obtain ⟨b,o,eq,ho,u⟩ := h
  refine ⟨b,o,eq,ho,?_⟩
  unfold Empty Loaded StateWords
  rw [e.read _ (by decide),e.read _ (by decide),e.read _ (by decide),
      e.read _ (by decide),e.read _ (by decide)]
  exact u

def streamWord (s : FsTranscript) (i : Nat) :=
  (hashLE (streamMsg s (i/4)) >>> (64*(i%4))) % 2^64

def Next (s : FsTranscript) (i : Nat) (base G : Mem) :=
  Keeps base G ∧ At s (i+1) G ∧ reg G 47 = streamWord s i ∧
    reg G 47 &&& pkfQ49Mask = fqCandidate s i

def nextTail := [
  setVar 36 (eMload (pushNat used)),
  setVar 37 (eAnd (eShr (eMload (pushNat buf))
    (eSub (pushNat 192) (eShl (getVar 36) (pushNat 3)))) (pushNat pkfMask64)),
  mstore (pushNat used) (eAdd (getVar 36) (pushNat 8)),
  callBswap64 (getVar 37),
  setVar 47 (getVar 43)]

theorem advance {B : Mem} (h : Loaded s b o F) (ho : o < 4) (ss : SameState F B) :
    At s (4*b+o+1) (store B used (8*(o+1))) := by
  let D := store B used (8*(o+1))
  have keep : Keeps B D := (Keeps.refl B).write _ (by decide)
  have words : StateWords s B := by
    unfold StateWords
    rw [ss.read _ (by decide),ss.read _ (by decide)]
    exact h.1
  have ct : val D ctr = (b+1)%2^256 := by
    unfold D store
    rw [val_upd_apart _ _ (word_length _) (by decide),ss.read _ (by decide),h.2.1]
  have u : val D used = 8*(o+1) := val_word _ _ (by omega)
  by_cases e : o = 3
  · exact ⟨b+1,0,by omega,by decide,.inl ⟨rfl,words.move keep,ct,by rw [u,e]⟩⟩
  · refine ⟨b,o+1,by omega,by omega,.inr ⟨words.move keep,ct,?_,u⟩⟩
    unfold store
    rw [val_upd_apart _ _ (word_length _) (by decide),ss.read _ (by decide),h.2.2.1]

theorem tail_run (e : Env) (hr : 0 < e.rank) (base : Mem)
    (h : CanRead base s i F) : From e F (Next s i base) (seqList nextTail) := by
  obtain ⟨keep,b,o,rfl,ho,l⟩ := h
  let z := chunk (blockDigest s b) o
  let A := put F 36 (8*o)
  let B := put A 37 z
  let D := store B used (8*(o+1))
  have sa : SameState F A := sameState_put _ _ _ (by decide)
  have sb : SameState F B := fun j hj => (sameState_put A 37 z (by decide) j hj).trans (sa j hj)
  have kd : Keeps base D := ((keep.tmp (i := 36) (8*o) (by decide)).tmp
      (i := 37) z (by decide)).write _ (by decide)
  have atD : At s (4*b+o+1) D := advance l ho sb
  have load : val A buf = blockDigest s b := (sa.read _ (by decide)).trans l.2.2.1
  have a36 : reg A 36 = 8*o := same _ _ (by omega)
  have b37 : reg B 37 = z := same _ _ (chunk_lt _ _)
  have d37 : reg D 37 = z := (reg_store _ _ (by decide)).trans b37
  unfold nextTail
  refine hoare_cons (assign e F (by decide) (8*o) ?_) ?_
  · rw [← l.2.2.2]; rfl
  refine hoare_cons (assign e A (by decide) z ?_) ?_
  · have sh : 192-64*o = (2^256+192-((reg A 36 <<< 3)%2^256))%2^256 := by
      rw [a36,Nat.shiftLeft_eq]; omega
    unfold z chunk
    rw [← load,sh]; rfl
  refine hoare_cons (exactStep (G := D) ?_) ?_
  · have u : reg B 36 = 8*o := (other _ _ (by decide)).trans a36
    have sh : 8*(o+1) = wadd (reg B 36) 8 := by rw [u,wadd_small (by omega)]; omega
    unfold D store
    rw [sh]; rfl
  refine hoare_cons (swap64 e hr D (show z < 2^256 from chunk_lt _ _) (by rw [← d37]; rfl)) ?_
  apply C80.start
  intro g ⟨fr,g43⟩
  have ss : SameState D g := fun j hj => fr j (.inr (by unfold memFsSt0 at hj; omega))
  have kg : Keeps base g := kd.trans (fun j hj => fr j (by
    unfold Protected memFsSt0 at hj; omega))
  refine doneWith (assign e g (by decide) (bsw z) (by rw [← g43]; rfl)) ?_
  refine ⟨kg.tmp _ (by decide),(atD.move ss).move (sameState_put _ _ _ (by decide)),?_⟩
  rw [same _ _ (Nat.lt_trans (bsw_lt z) (by decide))]
  refine ⟨?_, candidate ho⟩
  rw [streamWord,show (4*b+o)/4 = b by omega, show (4*b+o)%4 = o by omega]
  exact chunk_read _ _ ho

theorem next_call (e : Env) (hr : 7 < e.rank) (h : At s i F) :
    From e F (Next s i F) (.callFn 7) := by
  refine invoke e (fn := pkfFnFsNextU64) hr rfl fun d => ?_
  let inner : Env := ⟨e.ctx,e.w,d,7⟩
  change From inner F (Next s i F) (seqList (fillOp :: nextTail))
  exact hoare_seq (fill_run inner (by decide : 0 < 7) h)
    (C80.start fun _ p => tail_run inner (by decide : 0 < 7) F p)

end Dreggference.Evm.PikkuFoldSeam.Reference.Stream

#assert_std_axioms
  Dreggference.Evm.PikkuFoldSeam.Reference.Stream.next_call
