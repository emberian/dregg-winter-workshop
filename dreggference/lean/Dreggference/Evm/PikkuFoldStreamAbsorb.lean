-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.PikkuFoldDomainSeed

/-! Framed transcript calls for calldata sections and single words. -/

namespace Dreggference.Evm.PikkuFoldSeam.Reference.Stream
open Dreggference.Evm.PikkuFoldSeam.Reference.C80
open Jaune Dreggference.Evm EvmDsl Straight
open Dreggference.Evm.Tactics (EvmHoare hoare_seq hoare_weaken hoare_skip)
open Dreggference.Evm.ViewCall (rd upd rd_upd_same HaltOk)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 750000


variable {F G H : Mem} {i n : Nat} {s : FsTranscript} {d : Bytes}

def SamePayload (F G : Mem) :=
  ∀ a, a < 32*32 ∨ memFsSt0 ≤ a ∧ a < memFsScratch → G a = F a

theorem SamePayload.refl (F : Mem) : SamePayload F F := fun _ _ => rfl

theorem SamePayload.keep (h : SamePayload F G) : FsFrame F G :=
  fun a ha => h _ (by unfold memFsSt0; omega)

theorem SamePayload.low (h : SamePayload F G) (i : Nat) (hi : i < 32) :
    reg G i = reg F i :=
  val_congr fun _ _ _ => h _ (.inl (by omega))

theorem SamePayload.tmp (h : SamePayload F G) (x : Nat) (hi : 32 ≤ i ∧ i < 48) :
    SamePayload F (put G i x) := by
  intro j hj
  have : j < 32*i ∨ 32*i+32 ≤ j := by unfold memFsSt0 at hj; omega
  exact (upd_apart _ _ _ this).trans (h j hj)

theorem SamePayload.write (h : SamePayload F G) (bs : Bytes) (hi : memFsScratch ≤ i) :
    SamePayload F (upd G i bs) := fun j hj =>
  (upd_apart _ _ _ (.inl (by unfold memFsScratch at *; omega))).trans (h j hj)

theorem SamePayload.state (h : SamePayload F G) (p : StateWords s F) :
    StateWords s G := by
  have same (a : Nat) (ha : memFsSt0 ≤ a ∧ a+32 ≤ memFsScratch) : val G a = val F a :=
    val_congr fun _ _ _ => h _ (.inr (by omega))
  exact ⟨(same _ (by decide)).trans p.1,(same _ (by decide)).trans p.2⟩

def Absorbed (F : Mem) (s : FsTranscript) (t : Nat) (bs : Bytes) (G : Mem) :=
  FsFrame F G ∧ FsTranscript.read G = s.absorb (UInt8.ofNat t) bs

theorem absorbed_of_call {t : Nat} {bs : Bytes} (k : SamePayload F G) (state : StateWords s F)
    (tag : val G (32*32) = t) (frame : FsFrame G H)
    (eq : FsTranscript.read H = (FsTranscript.read G).absorb (UInt8.ofNat (val G (32*32))) bs) :
    Absorbed F s t bs H := by
  refine ⟨k.keep.trans frame,?_⟩
  rw [eq,tag]
  have m := k.state state
  simp only [FsTranscript.absorb,FsTranscript.message,FsTranscript.state,FsTranscript.read,m.1,m.2]

def payload := memFsScratch + 55

theorem absorb_op (e : Env) (hr : 6 < e.rank) (t : Nat) (ht : t < 256) (bs : Bytes)
    (nexpr : EvmStmt) (hf : SamePayload F G) (state : StateWords s F)
    (bound : 55+bs.length < 2^256) (data : rd G payload bs.length = bs)
    (expr : prun e.ctx.calldata nexpr (put G 32 t,[]) = some (put G 32 t,[bs.length])) :
    From e G (Absorbed F s t bs)
      (seqList [setVar 32 (pushNat t),setVar 33 nexpr,.callFn 6]) := by
  let A := put G 32 t
  let B := put A 33 bs.length
  have k : SamePayload F B := (hf.tmp (i := 32) t (by decide)).tmp bs.length (by decide)
  have n : val B (32*33) = bs.length := same _ _ (by omega)
  have tag : val B (32*32) = t := (other _ _ (by decide)).trans (same _ _ (by omega))
  have data' : rd B payload bs.length = bs := by
    unfold B A put
    rw [rd_upd_apart _ _ _ _ _ (.inr (by rw [word_length]; decide)),
        rd_upd_apart _ _ _ _ _ (.inr (by rw [word_length]; decide)),data]
  refine hoare_cons (assign e G (by decide) t ?_) ?_
  · rw [prun_pushNat,Nat.mod_eq_of_lt (by omega)]
  refine hoare_cons (assign e A (by decide) bs.length expr) ?_
  refine invoke e (fn := pkfFnFsAbsorb) hr rfl fun _ => ?_
  refine hoare_weaken (fun _ h => h) ?_ (fun _ h => h)
    (fs_absorb_framed (rejects_accepts False) B bs n bound data')
  intro u ⟨M,eq,frame,l⟩
  exact ⟨M,absorbed_of_call k state tag frame eq,l⟩

theorem calldata_op (e : Env) (hr : 6 < e.rank) (t : Nat) (ht : t < 256) (a : Nat)
    (src : EvmStmt) (hsrc : ∀ stack, prun e.ctx.calldata src (F,stack) = some (F,a::stack))
    (hn : 55+n < 2^256) (state : StateWords s F) :
    From e F (Absorbed F s t (e.ctx.calldata.sliceD a n 0))
      (fsAbsorbCalldata t src (pushNat n)) := by
  let bs := e.ctx.calldata.sliceD a n 0
  have len : bs.length = n := by simp [bs,List.sliceD]
  let G := upd F payload bs
  have hold : SamePayload F G := (SamePayload.refl F).write _ (by unfold payload; omega)
  unfold fsAbsorbCalldata
  refine hoare_cons (exactStep (G := G) ?_) ?_
  · simp only [calldataCopy,seqList,prun,prun_pushNat,Option.bind_some,hsrc]
    rw [Nat.mod_eq_of_lt (show n < 2^256 by omega)]
    rfl
  refine absorb_op e hr t ht bs _ hold state (by rw [len]; exact hn)
    (rd_upd_same _ _ _) ?_
  rw [prun_pushNat,len,Nat.mod_eq_of_lt (by omega)]

theorem word_op (e : Env) (hr : 6 < e.rank) (t : Nat) (ht : t < 256) (x : Nat)
    (src : EvmStmt) (hsrc : prun e.ctx.calldata src (F,[]) = some (F,[x]))
    (state : StateWords s F) :
    From e F (Absorbed F s t (word x)) (fsAbsorbWord32 t src) := by
  let G := store F payload x
  have hold : SamePayload F G := (SamePayload.refl F).write _ (by unfold payload; omega)
  unfold fsAbsorbWord32
  refine hoare_cons (exactStep (G := G) ?_) ?_
  · simp only [mstore,seqList,prun,hsrc,Option.bind_some]; rfl
  exact absorb_op e hr _ ht _ _ hold state (by rw [word_length]; decide) (rd_upd_same _ _ _) rfl

end Dreggference.Evm.PikkuFoldSeam.Reference.Stream

#assert_std_axioms
  Dreggference.Evm.PikkuFoldSeam.Reference.Stream.word_op
  Dreggference.Evm.PikkuFoldSeam.Reference.Stream.calldata_op
