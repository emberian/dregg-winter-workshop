-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.PikkuFoldStreamState

/-! The shared 48-byte duplex state and eight-byte counter after either domain prefix. -/

namespace Dreggference.Evm.PikkuFoldSeam.Reference.Stream
open Dreggference.Evm.PikkuFoldSeam.Reference.C80
open Jaune Dreggference.Evm EvmDsl Straight
open Dreggference.Evm.Tactics (EvmHoare hoare_seq hoare_weaken hoare_skip)
open Dreggference.Evm.ViewCall (rd upd rd_upd_same HaltOk)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 750000


open Dreggference.Evm.P3OrdinaryRun (rd_split rd_congr)

def Scratch (F G : Mem) : Prop := ∀ j, j < 32*36 ∨ 0x1000 ≤ j → G j = F j

variable {F G H : Mem} {a : Nat} {s : FsTranscript}

theorem Scratch.keep (h : Scratch F G) : Keeps F G := by
  intro j hj
  unfold Protected memFsSt0 at hj
  exact h _ (by omega)
theorem Scratch.read (h : Scratch F G) (a : Nat) (ha : 0x1000 ≤ a) :
    val G a = val F a := val_congr fun j _ _ => h _ (.inr (by omega))
theorem Scratch.write (h : Scratch F G) (x : Nat)
    (ha : 0x600 ≤ a ∧ a+32 ≤ 0x1000) : Scratch F (store G a x) := by
  intro j hj
  exact (upd_apart _ _ _ (by rw [word_length]; omega)).trans (h j hj)
theorem Scratch.swap (h : Scratch F G) (k : Apart G H) : Scratch F H :=
  fun j hj => (k _ (by omega)).trans (h _ hj)

theorem write_take (F : Mem) (a n x : Nat) (hn : n ≤ 32) :
    rd (store F a x) a n = (word x).take n := by
  have eq : rd (store F a x) a 32 = word x := rd_upd_same _ _ _
  rw [← eq]
  simp only [rd, ← List.map_take,List.take_range,Nat.min_eq_left hn]

theorem append_take (F : Mem) (n m x : Nat) (hm : m ≤ 32) :
    rd (store F (0x600+n) x) 0x600 (n+m) =
      rd F 0x600 n ++ (word x).take m := by
  rw [rd_split,write_take _ _ _ _ hm,store,rd_upd_apart _ _ _ _ _ (.inl (by omega))]

def stateCode (n : Nat) := [
  mstore (pushNat (0x600+n)) (eMload (pushNat memFsSt0)),
  mstore (pushNat (0x600+n+32)) (eMload (pushNat memFsSt1)),
  callBswap64 (eMload (pushNat ctr)),
  mstore (pushNat (0x600+n+48)) (eShl (getVar 43) (pushNat 192))]

structure Prepared (base : Mem) (n : Nat) (msg : Bytes) (H : Mem) : Prop where
  held : Scratch base H
  message : rd H 0x600 n = msg

theorem state_run (e : Env) (hr : 0 < e.rank) (n : Nat) (hn : n ≤ 32) (prefixBytes : Bytes)
    (b : Nat) (hf : Scratch F G) (head : rd G 0x600 n = prefixBytes)
    (st : StateWords s F) (hc : val F ctr = b) :
    From e G (Prepared F (n+56) (prefixBytes ++ s.state ++ leBytes 8 b))
      (seqList (stateCode n)) := by
  let A := store G (0x600+n) s.lo
  let B := store A (0x600+n+32) s.hi
  have ha : Scratch F A := hf.write _ (by omega)
  have hb : Scratch F B := ha.write _ (by omega)
  have lo : val G memFsSt0 = s.lo := (hf.read _ (by decide)).trans st.1
  have hi : val A memFsSt1 = s.hi := (ha.read _ (by decide)).trans st.2
  have count : val B ctr = b := (hb.read _ (by decide)).trans hc
  have block : rd B 0x600 (n+48) = prefixBytes ++ s.state := by
    have left := append_take G n 32 s.lo (by decide)
    rw [head,List.take_of_length_le (by rw [word_length])] at left
    have right := append_take A (n+32) 16 s.hi (by decide)
    rw [Nat.add_assoc n 32 16,← Nat.add_assoc 0x600 n 32] at right
    change rd A 0x600 (n+32) = _ at left
    rw [left,List.append_assoc] at right
    exact right
  unfold stateCode
  refine hoare_cons (exactStep (G := A) ?_) ?_
  · unfold A store
    simp only [mstore,seqList,prun]
    have h (st : List Nat) : prun e.ctx.calldata (eMload (pushNat memFsSt0)) (G,st) =
        some (G,val G memFsSt0::st) := rfl
    rw [h,Option.bind_some,prun_pushNat,Option.bind_some,Nat.mod_eq_of_lt (by omega),lo]; rfl
  refine hoare_cons (exactStep (G := B) ?_) ?_
  · unfold B store
    simp only [mstore,seqList,prun]
    have h (st : List Nat) : prun e.ctx.calldata (eMload (pushNat memFsSt1)) (A,st) =
        some (A,val A memFsSt1::st) := rfl
    rw [h,Option.bind_some,prun_pushNat,Option.bind_some,Nat.mod_eq_of_lt (by omega),hi]; rfl
  have small : b < 2^256 := by rw [← count]; exact val_lt _ _
  refine hoare_cons (swap64 e hr B small (by rw [← count]; rfl)) ?_
  apply C80.start
  intro H ⟨frame,h43⟩
  let D := store H (0x600+n+48) (topCounter b)
  refine doneWith (exactStep (G := D) ?_) ?_
  · have h (st : List Nat) : prun e.ctx.calldata (eShl (getVar 43) (pushNat 192)) (H,st) =
        some (H, topCounter b::st) := by unfold topCounter; rw [← h43]; rfl
    simp only [mstore, seqList,prun,h,Option.bind_some,prun_pushNat]
    rw [Nat.mod_eq_of_lt (by omega)]; rfl
  · refine ⟨(hb.swap frame).write _ (by omega),?_⟩
    have saved : rd H 0x600 (n+48) = rd B 0x600 (n+48) :=
      rd_congr fun i hi _ => frame i (.inr (by omega))
    have tail := append_take H (n+48) 8 (topCounter b) (by decide)
    rw [saved,block,counter_bytes,← Nat.add_assoc 0x600 n 48,Nat.add_assoc n 48 8] at tail
    exact tail

end Dreggference.Evm.PikkuFoldSeam.Reference.Stream

#assert_std_axioms
  Dreggference.Evm.PikkuFoldSeam.Reference.Stream.state_run
