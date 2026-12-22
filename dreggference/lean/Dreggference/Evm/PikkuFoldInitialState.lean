-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.PikkuFoldStreamAbsorb
import Dreggference.Evm.LowerKeccak

/-! The four initial stores and a stable relation between header registers and the transcript state. -/

namespace Dreggference.Evm.PikkuFoldSeam.Reference.Stream
open Dreggference.Evm.PikkuFoldSeam.Reference.C80
open Jaune Dreggference.Evm EvmDsl Straight
open Dreggference.Evm.Tactics (EvmHoare hoare_seq hoare_weaken hoare_skip)
open Dreggference.Evm.ViewCall (rd upd rd_upd_same HaltOk)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 750000


variable {F G : Mem} {k i j : Nat} {cd : Bytes} {s : FsTranscript}

def PreparedState (cd : Bytes) (k : Nat) (s : FsTranscript) (F : Mem) :=
  Sections cd k (reg F) ∧ StateWords s F

def Base (F G : Mem) := ∀ j, j < 32 → j ≠ 22 → j ≠ 23 → reg G j = reg F j

theorem Base.sections (h : Base F G) (p : Sections cd k (reg F)) : Sections cd k (reg G) := by
  unfold Sections Inputs HK
  rw [h 1 (by decide) (by decide) (by decide),h 2 (by decide) (by decide) (by decide),
      h 3 (by decide) (by decide) (by decide),h 5 (by decide) (by decide) (by decide),
      h 6 (by decide) (by decide) (by decide),h 7 (by decide) (by decide) (by decide),
      h 8 (by decide) (by decide) (by decide),h 9 (by decide) (by decide) (by decide),
      h 10 (by decide) (by decide) (by decide),h 11 (by decide) (by decide) (by decide),
      h 12 (by decide) (by decide) (by decide),h 13 (by decide) (by decide) (by decide),
      h 14 (by decide) (by decide) (by decide),h 15 (by decide) (by decide) (by decide),
      h 24 (by decide) (by decide) (by decide),h 26 (by decide) (by decide) (by decide)]
  exact p

theorem base_frame (h : FsFrame F G) : Base F G :=
  fun _ hi _ _ => val_congr (fun _ _ _ => h _ (.inl (by omega)))

theorem base_write (F : Mem) (x : Nat) (hi : i = 22 ∨ i = 23 ∨ 32 ≤ i) :
    Base F (put F i x) := fun j hj a b => other _ _ (by omega)

theorem PreparedState.put (p : PreparedState cd k s F) (x : Nat)
    (h : (i = 22 ∨ i = 23 ∨ 32 ≤ i) ∧ i < 48) : PreparedState cd k s (C80.put F i x) := by
  have q := sameState_put F i x h.2
  exact ⟨(base_write _ _ h.1).sections p.1,(q.read _ (by decide)).trans p.2.1,
    (q.read _ (by decide)).trans p.2.2⟩

theorem PreparedState.after (p : PreparedState cd k s F) {tag : Nat} {bs : Bytes}
    (h : Absorbed F s tag bs G) :
    PreparedState cd k (s.absorb (UInt8.ofNat tag) bs) G :=
  ⟨(base_frame h.1).sections p.1,congrArg FsTranscript.lo h.2,congrArg FsTranscript.hi h.2⟩

theorem push_const (cd : Bytes) (F : Mem) (x : Dreggference.Evm.Word) :
    prun cd (pushWord x) (F,[]) = some (F,[x.toNat]) := by
  have eq := prun_pushNat cd x.toNat F []
  rw [pushNat,BitVec.ofNat_toNat,Nat.mod_eq_of_lt x.isLt] at eq
  exact eq

theorem save_const (e : Env) (F : Mem) (a : Nat) (ha : a < 2^256) (v : Dreggference.Evm.Word) :
    Step e F (store F a v.toNat) (mstore (pushNat a) (pushWord v)) := by
  apply exactStep
  simp only [mstore,seqList,prun,push_const,Option.bind_some,prun_pushNat,Nat.mod_eq_of_lt ha]
  rfl

def setupCode := [
  mstore (pushNat memFsSt0) (pushWord pkfFsInitH0Word),
  mstore (pushNat memFsSt1) (pushWord pkfFsInitH1Top16Word),
  mstore (pushNat ctr) (pushNat 0),
  mstore (pushNat used) (pushNat 32)]

theorem setup_run (e : Env) (p : Sections cd k (reg F)) :
    From e F (PreparedState cd k FsTranscript.initial) (seqList setupCode) := by
  let A := store F memFsSt0 pkfFsInitH0Word.toNat
  let B := store A memFsSt1 pkfFsInitH1Top16Word.toNat
  let C := store B ctr 0
  let D := store C used 32
  have h : Base F D := by
    intro j hj _ _
    unfold D C B A
    rw [reg_store _ _ (by unfold used memFsUsed; omega),reg_store _ _ (by unfold ctr memFsCtr; omega),
      reg_store _ _ (by unfold memFsSt1; omega),reg_store _ _ (by unfold memFsSt0; omega)]
  unfold setupCode
  refine hoare_cons (save_const e F _ (by decide) _) ?_
  refine hoare_cons (save_const e A _ (by decide) _) ?_
  refine hoare_cons (exactStep (G := C) rfl) ?_
  refine doneWith (exactStep (G := D) rfl) ⟨h.sections p,?_,?_⟩
  · unfold D C B A store
    rw [val_upd_apart _ _ (word_length _) (by decide),val_upd_apart _ _ (word_length _) (by decide),
      val_upd_apart _ _ (word_length _) (by decide)]
    exact val_word _ _ pkfFsInitH0Word.isLt
  · unfold D C B store
    rw [val_upd_apart _ _ (word_length _) (by decide),val_upd_apart _ _ (word_length _) (by decide)]
    exact val_word _ _ pkfFsInitH1Top16Word.isLt

theorem read_word (cd : Bytes) (a : Nat) : word (cdw cd a) = cd.sliceD a 32 0 := by
  have l : (cd.sliceD a 32 0).length = 32 := by simp [List.sliceD]
  have eq : Nat.toU256 (cdw cd a) = Bytes.toU256 (cd.sliceD a 32 0) := by
    apply U256.toNat_inj
    rw [U256.toNat_toU256_of_lt (cdw_lt _ _),Sym.Bytes.toU256_toNat _ (by omega)]
    rfl
  rw [word,eq,Sym.toBytes_toU256 _ l]

end Dreggference.Evm.PikkuFoldSeam.Reference.Stream

#assert_std_axioms
  Dreggference.Evm.PikkuFoldSeam.Reference.Stream.setup_run
  Dreggference.Evm.PikkuFoldSeam.Reference.Stream.read_word
