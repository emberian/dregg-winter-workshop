-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.PikkuFoldStreamMessage

/-! When the u64 buffer is exhausted, hash the squeeze packet, advance the encoded counter and expose all four fresh lanes. -/

namespace Dreggference.Evm.PikkuFoldSeam.Reference.Stream
open Dreggference.Evm.PikkuFoldSeam.Reference.C80
open Jaune Dreggference.Evm EvmDsl Straight
open Dreggference.Evm.Tactics (EvmHoare hoare_seq hoare_weaken hoare_skip)
open Dreggference.Evm.ViewCall (rd upd rd_upd_same HaltOk)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 750000


variable {F G : Mem} {s : FsTranscript} {b o i : Nat}

def refillCode := [mstore8 (pushNat 0x600) (pushNat 0x53)] ++ stateCode 1 ++ [
  mstore (pushNat buf) (eKeccakMem (pushNat 0x600) (pushNat 57)),
  mstore (pushNat ctr) (eAdd (eMload (pushNat ctr)) (pushNat 1)),
  mstore (pushNat used) (pushNat 0)]

def fillOp := whenDo (eGe (eMload (pushNat used)) (pushNat 32)) (seqList refillCode)

def CanRead (F : Mem) (s : FsTranscript) (j : Nat) (G : Mem) :=
  Keeps F G ∧ ∃ b o, j = 4*b+o ∧ o < 4 ∧ Loaded s b o G

def saveBlock (G : Mem) (s : FsTranscript) (b : Nat) :=
  store (store (store G buf (blockDigest s b)) ctr ((b+1)%2^256)) used 0

theorem save_loaded (h : Empty s b F) (p : Scratch F G) :
    Keeps F (saveBlock G s b) ∧ Loaded s b 0 (saveBlock G s b) := by
  have frame : Keeps F (saveBlock G s b) :=
    ((p.keep.write (a := buf) (blockDigest s b) (by decide)).write
      (a := ctr) ((b+1)%2^256) (by decide)).write _ (by decide)
  refine ⟨frame, h.1.move frame,?_,?_,val_word _ _ (by decide)⟩
  · unfold saveBlock store
    rw [val_upd_apart _ _ (word_length _) (by decide),val_word _ _ (Nat.mod_lt _ (by decide))]
  · unfold saveBlock store
    rw [val_upd_apart _ _ (word_length _) (by decide),
      val_upd_apart _ _ (word_length _) (by decide),val_word _ _ (show blockDigest s b < 2^256 from digest_lt _)]

theorem readable_after_refill (h : Empty s b F) (p : Scratch F G) :
    CanRead F s (4*b+0) (saveBlock G s b) := by
  obtain ⟨k,l⟩ := save_loaded h p
  exact ⟨k,b,0,rfl,by decide,l⟩

theorem refill_run (e : Env) (hr : 0 < e.rank) (h : Empty s b F) :
    From e F (CanRead F s (4*b+0)) (seqList refillCode) := by
  let A := byte F 0x600 0x53
  have frame : Scratch F A := by
    intro j hj
    exact byte_ne _ _ (by omega)
  have prefixEq : rd A 0x600 1 = [0x53] := rd_upd_same _ _ _
  let save := mstore (pushNat buf) (eKeccakMem (pushNat 0x600) (pushNat 57))
  unfold refillCode
  rw [List.append_assoc,List.singleton_append]
  refine hoare_cons (exactStep (G := A) rfl) ?_
  refine chain (xs := stateCode 1) (y := save) (ys := [
    mstore (pushNat ctr) (eAdd (eMload (pushNat ctr)) (pushNat 1)),
    mstore (pushNat used) (pushNat 0)])
    (state_run e hr 1 (by decide) [0x53] (b%2^256) frame prefixEq h.1 h.2.1) ?_
  apply C80.start
  intro g hg
  have msg : rd g 0x600 57 = streamMsg s b := by
    rw [← stream_mod s b]
    exact hg.message
  let B := store g buf (blockDigest s b)
  have cg : val B ctr = b%2^256 := by
    unfold B store
    rw [val_upd_apart _ _ (word_length _) (by decide),hg.held.read _ (by decide)]
    exact h.2.1
  let C := store B ctr ((b+1)%2^256)
  refine hoare_cons (exactStep (G := B) ?_) ?_
  · unfold B store blockDigest
    rw [← msg]; rfl
  refine hoare_cons (exactStep (G := C) ?_) ?_
  · have eq : (b+1)%2^256 = wadd (val B ctr) 1 := by rw [cg]; unfold wadd; omega
    unfold C store
    rw [eq]; rfl
  exact doneWith (exactStep (G := saveBlock g s b) rfl) (readable_after_refill h hg.held)

theorem fill_run (e : Env) (hr : 0 < e.rank) (h : At s i F) :
    From e F (CanRead F s i) fillOp := by
  obtain ⟨b,o,rfl,ho,c⟩ := h
  let P := fun g : Mem => g = F
  refine enter (P := P) rfl ?_
  refine branch (fun g => wz (wlt (val g used) 32)) (fun _ _ => rfl) ?_ ?_
  · apply C80.start
    intro g ⟨eg,hc⟩
    change g = F at eg
    subst g
    rw [wz_wlt,ite01_ne_zero] at hc
    rcases c with ⟨rfl,h⟩ | l
    · exact refill_run e hr h
    · have := l.2.2.2; omega
  · intro g eg hc
    change g = F at eg
    subst g
    rw [wz_wlt,ite01_eq_zero] at hc
    rcases c with ⟨_,empty⟩|l
    · have := empty.2.2; omega
    · exact ⟨Keeps.refl _,b,o,rfl,ho,l⟩

end Dreggference.Evm.PikkuFoldSeam.Reference.Stream

#assert_std_axioms
  Dreggference.Evm.PikkuFoldSeam.Reference.Stream.fill_run
