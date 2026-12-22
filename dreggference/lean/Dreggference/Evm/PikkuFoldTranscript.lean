-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.PikkuFoldBodySound

/-!
## Dual Keccak absorb

The main memory contract here begins after the payload and lane-zero
header have been laid out. It derives the second hash preimage from the
first, checks the 384-bit state update, and proves both cursor resets.
-/

namespace Dreggference.Evm.PikkuFoldSeam
open Jaune Dreggference.Evm EvmDsl Straight
open Dreggference.Evm.Tactics (EvmHoare hoare_seq hoare_weaken)
open Dreggference.Evm.ViewCall (HaltOk upd)
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

open Dreggference.Evm.ViewCall (rd)

structure FsTranscript where
  lo : Nat
  hi : Nat
  counter : Nat
  used : Nat

def FsTranscript.initial : FsTranscript :=
  ⟨pkfFsInitH0Word.toNat, pkfFsInitH1Top16Word.toNat, 0, 32⟩

def leBytes (width n : Nat) : Bytes :=
  (List.range width).map fun i => UInt8.ofNat (n >>> (8*i))

def FsTranscript.state (s : FsTranscript) := word s.lo ++ (word s.hi).take 16

def FsTranscript.message (s : FsTranscript) (tag lane : UInt8) (payload : Bytes) :=
  [0x41,tag,lane] ++ (s.state ++ leBytes 4 payload.length ++ payload)

def high128 (a : Nat) := ((a >>> 128) <<< 128) % 2^256

def FsTranscript.absorb (s : FsTranscript) (tag : UInt8) (data : Bytes) : FsTranscript :=
  ⟨(Bytes.keccak (s.message tag 0 data)).toNat,
    high128 (Bytes.keccak (s.message tag 1 data)).toNat, 0, 32⟩

def FsTranscript.read (F : Nat → UInt8) : FsTranscript :=
  ⟨val F memFsSt0, val F memFsSt1, val F memFsCtr, val F memFsUsed⟩

theorem fs_message_len (s : FsTranscript) (tag lane : UInt8) (p : Bytes) :
    (s.message tag lane p).length = 55 + p.length := by
  simp only [FsTranscript.message, FsTranscript.state, List.length_append, word_length,
    List.length_take, leBytes, List.length_map, List.length_range, List.length_cons, List.length_nil]
  omega

private theorem rd_cons (F : Nat → UInt8) (a n : Nat) :
    rd F a (n+1) = F a :: rd F (a+1) n := by
  apply List.ext_getElem
  · rw [rd_length,List.length_cons,rd_length]
  · intro i hi hi'
    cases i with
    | zero => simp [rd]
    | succ k =>
      rw [List.getElem_cons_succ]
      simp only [rd, List.getElem_map, List.getElem_range]
      congr 1; omega

private theorem lane_one (F : Nat → UInt8) (a n : Nat) (tag : UInt8) (rest : Bytes)
    (h : rd F a (3+n) = [0x41,tag,0] ++ rest) :
    rd (upd F (a+2) [1]) a (3+n) = [0x41,tag,1] ++ rest := by
  rw [Nat.add_comm 3 n, rd_cons, rd_cons, rd_cons] at h ⊢
  simp only [List.cons_append,List.nil_append,List.cons.injEq] at h
  rw [upd_apart _ _ _ (.inl (by omega)), upd_apart _ _ _ (.inl (by omega)),
      rd_upd_apart _ _ _ _ _ (.inr (by simp)), h.1,h.2.1,h.2.2.2]
  have : upd F (a+2) [1] (a+1+1) = 1 := by simp [upd, List.getD]
  rw [this]
  rfl

private def saveHashes (F : Nat → UInt8) (a b : Nat) :=
  let G := upd F memFsSt0 (word a)
  let H := upd G memFsSt1 (word (high128 b))
  upd (upd H memFsCtr (word 0)) memFsUsed (word 32)

private theorem saved (F : Nat → UInt8) (a b : Nat) (ha : a < 2^256) :
    FsTranscript.read (saveHashes F a b) = ⟨a, high128 b, 0, 32⟩ := by
  unfold saveHashes FsTranscript.read
  rw [FsTranscript.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [val_upd_apart _ _ (word_length _) (by decide), val_upd_apart _ _ (word_length _) (by decide),
      val_upd_apart _ _ (word_length _) (by decide), val_word _ _ ha]
  · rw [val_upd_apart _ _ (word_length _) (by decide), val_upd_apart _ _ (word_length _) (by decide),
      val_word _ _ (show high128 b < 2^256 from Nat.mod_lt _ (by decide))]
  · rw [val_upd_apart _ _ (word_length _) (by decide), val_word _ _ (by decide)]
  · rw [val_word _ _ (by decide)]

private def scratch1 (F : Nat → UInt8) (a : Nat) :=
  upd (upd F (32*39) (word a)) (memFsScratch+2) [1]

private def scratch2 (F : Nat → UInt8) (a b : Nat) :=
  upd (scratch1 F a) (32*40) (word b)

private theorem second_input (F : Nat → UInt8) (a : Nat) (s : FsTranscript) (t : UInt8) (p : Bytes)
    (h : rd F memFsScratch (55+p.length) = s.message t 0 p) :
    rd (scratch1 F a) memFsScratch (55+p.length) = s.message t 1 p := by
  unfold scratch1
  rw [show 55+p.length = 3+(52+p.length) by omega]
  apply lane_one
  rw [rd_upd_apart _ _ _ _ _ (.inr (by rw [word_length]; decide)),
    show 3+(52+p.length) = 55+p.length by omega]
  exact h

/-- Registers below the call arguments and the six trace tables through
    the JL cache survive all transcript operations. -/
def FsFrame (F G : Nat → UInt8) : Prop :=
  ∀ j, j < 32*32 ∨ 0x10e0 ≤ j ∧ j < memFsScratch → G j = F j

theorem FsFrame.refl (F : Nat → UInt8) : FsFrame F F := fun _ _ => rfl

theorem FsFrame.trans {F G H : Nat → UInt8} (p : FsFrame F G) (q : FsFrame G H) :
    FsFrame F H := fun j h => (q j h).trans (p j h)

theorem FsFrame.write {F G : Nat → UInt8} (p : FsFrame F G) {a : Nat} {bs : Bytes}
    (h : (32*32 ≤ a ∧ a+bs.length ≤ 0x10e0) ∨ memFsScratch ≤ a) :
    FsFrame F (upd G a bs) := by
  intro j hj
  exact (upd_apart _ _ _ (by unfold memFsScratch at *; omega)).trans (p j hj)

private theorem saveFrame (F : Nat → UInt8) (a b : Nat) :
    FsFrame F (saveHashes (scratch2 F a b) a b) := by
  unfold saveHashes scratch2 scratch1
  repeat first
    | exact FsFrame.refl _
    | refine FsFrame.write ?_ (Or.inl (by rw [word_length]; decide))
    | refine FsFrame.write ?_ (Or.inr (by decide))

private theorem commit_prun (cd : Bytes) (F : Nat → UInt8) (s : FsTranscript) (t : UInt8) (p : Bytes)
    (hlen : val F (32*38) = 55+p.length)
    (hmsg : rd F memFsScratch (55+p.length) = s.message t 0 p) :
    ∃ G, prun cd pkfFsCommit (F,[]) = some (G,[]) ∧
      FsTranscript.read G = s.absorb t p ∧ FsFrame F G := by
  let a := (Bytes.keccak (s.message t 0 p)).toNat
  let b := (Bytes.keccak (s.message t 1 p)).toNat
  have ha : a < 2^256 := U256.toNat_lt _
  have hb : b < 2^256 := U256.toNat_lt _
  have e1 : prun cd (seqList [
      setVar 39 (eKeccakMem (pushNat memFsScratch) (getVar 38)),
      mstore8 (pushNat (memFsScratch+2)) (pushNat 1)]) (F,[]) = some (scratch1 F a,[]) := by
    have eq : a = (Bytes.keccak (rd F memFsScratch (val F (32*38)))).toNat := by
      rw [hlen,hmsg]
    rw [eq]
    rfl
  have len1 : val (scratch1 F a) (32*38) = 55+p.length := by
    unfold scratch1 val
    rw [rd_upd_apart _ _ _ _ _ (.inl (by decide)), rd_upd_apart _ _ _ _ _ (.inl (by decide))]
    exact hlen
  have e2 : prun cd (setVar 40 (eKeccakMem (pushNat memFsScratch) (getVar 38)))
      (scratch1 F a,[]) = some (scratch2 F a b,[]) := by
    have eq : b = (Bytes.keccak (rd (scratch1 F a) memFsScratch
        (val (scratch1 F a) (32*38)))).toNat := by
      rw [len1, second_input F a s t p hmsg]
    rw [eq]
    rfl
  have e39 : val (scratch2 F a b) (32*39) = a := by
    unfold scratch2 scratch1
    rw [val_upd_apart _ _ (word_length _) (.inl (by decide))]
    unfold val
    rw [rd_upd_apart _ _ _ _ _ (.inl (by decide))]
    exact val_word _ _ ha
  have e40 : val (upd (scratch2 F a b) memFsSt0 (word a)) (32*40) = b := by
    rw [val_upd_apart _ _ (word_length _) (.inl (by decide))]
    exact val_word _ _ hb
  let H := scratch2 F a b
  have storeLo (G : Nat → UInt8) :
      prun cd (mstore (pushNat memFsSt0) (getVar 39)) (G,[]) =
        some (upd G memFsSt0 (word (val G (32*39))),[]) := rfl
  have storeHi (G : Nat → UInt8) :
      prun cd (mstore (pushNat memFsSt1) (eShl (eShr (getVar 40) (pushNat 128)) (pushNat 128)))
        (G,[]) = some (upd G memFsSt1 (word (high128 (val G (32*40)))),[]) := rfl
  refine ⟨saveHashes H a b, ?_, saved H a b ha, saveFrame F a b⟩
  have join (x y z : EvmStmt) (σ : PS) : prun cd (.seq x (.seq y z)) σ =
      (prun cd (.seq x y) σ).bind (prun cd z) := by
    simp only [prun]; cases prun cd x σ <;> rfl
  unfold pkfFsCommit
  simp only [seqList] at e1 ⊢
  rw [join,e1,Option.bind_some,prun,e2,Option.bind_some,
    prun,storeLo,e39,Option.bind_some,prun,storeHi,e40,Option.bind_some]
  rfl

/-- A prepared absorb message commits exactly both lanes and invalidates
    the entire previous squeeze buffer. -/
theorem fs_commit {ctx : CallContext} {rank hidden : Nat} {w : World} {fns : Array EvmFn}
    {R : Except Fault Frame.Exit → Prop} (hR : HaltOk R)
    (F : Nat → UInt8) (s : FsTranscript) (t : UInt8) (p : Bytes)
    (hlen : val F (32*38) = 55+p.length)
    (hmsg : rd F memFsScratch (55+p.length) = s.message t 0 p) :
    EvmHoare fns ctx rank hidden (Line w F [])
      (fun u => ∃ G, FsTranscript.read G = s.absorb t p ∧ Line w G [] u) R pkfFsCommit := by
  obtain ⟨G,run,eq,_⟩ := commit_prun ctx.calldata F s t p hlen hmsg
  exact hoare_weaken (fun _ h => h) (fun _ h => ⟨G,eq,h⟩) (fun _ h => h)
    (prun_sound hR _ run)

theorem fs_commit_frame {ctx : CallContext} {rank hidden : Nat} {w : World} {fns : Array EvmFn}
    {R : Except Fault Frame.Exit → Prop} (hR : HaltOk R)
    (F : Nat → UInt8) (s : FsTranscript) (t : UInt8) (p : Bytes)
    (hlen : val F (32*38) = 55+p.length)
    (hmsg : rd F memFsScratch (55+p.length) = s.message t 0 p) :
    EvmHoare fns ctx rank hidden (Line w F [])
      (fun u => ∃ G, FsTranscript.read G = s.absorb t p ∧ FsFrame F G ∧ Line w G [] u) R pkfFsCommit := by
  obtain ⟨G,run,eq,frame⟩ := commit_prun ctx.calldata F s t p hlen hmsg
  exact hoare_weaken (fun _ h => h) (fun _ h => ⟨G,eq,frame,h⟩) (fun _ h => h)
    (prun_sound hR _ run)

end Dreggference.Evm.PikkuFoldSeam

#assert_std_axioms
  Dreggference.Evm.PikkuFoldSeam.fs_message_len
  Dreggference.Evm.PikkuFoldSeam.fs_commit
  Dreggference.Evm.PikkuFoldSeam.fs_commit_frame
