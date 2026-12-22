-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.PikkuFoldGammaEnd

/-! A word view for the sumcheck computation. Track all the working tables and registers except call scratch, preserving the state words for the next absorb. -/

namespace Dreggference.Evm.PikkuFoldSeam.Reference.Stream
open Dreggference.Evm.PikkuFoldSeam.Reference.C80
open Jaune Dreggference.Evm EvmDsl Straight
open Dreggference.Evm.Tactics (EvmHoare hoare_seq hoare_weaken hoare_skip)
open Dreggference.Evm.ViewCall (rd upd rd_upd_same HaltOk)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 750000


abbrev Slots := Nat → Nat
abbrev traceSlot : Nat := 474
abbrev pointSlot : Nat := 498

def Visible (j : Nat) := j < 32 ∨ j = 128 ∨ j = 129 ∨ (lam ≤ 32*j ∧ 32*j < memFsScratch)
def View (v : Slots) (f : Mem) := ∀ j, Visible j → reg f j = v j
def pair (v : Slots) (j : Nat) := (v j,v (j+1))
def setPair (v : Slots) (j : Nat) (a : Vec) := setv (setv v j (half a 0)) (j+1) (half a 4)

def ScPair (v : Slots) (j : Nat) (a : Vec) := (v j,v (j+1)) = packK a

variable {cd : Bytes} {F G : Mem} {v : Slots} {i j x : Nat} {a : Vec}

theorem View.mul (p : View v F) (h : MulFrame F G) : View v G := by
  intro i hi
  rw [← p _ hi]
  rcases hi with l|rfl|rfl|⟨l,_⟩
  · exact h.low i l
  · exact val_congr fun j _ _ => h j (.inr (.inl (by unfold scratchBase;omega)))
  · exact val_congr fun j _ _ => h j (.inr (.inl (by unfold scratchBase;omega)))
  · exact h.data _ l

theorem View.add (p : View v F) (h : AddFrame F G) : View v G := by
  intro i hi
  rw [← p _ hi]
  apply h.low
  unfold Visible lam at hi; omega

theorem View.inputs (p : View v F) (h : InputsKept F G) : View v G := p.mul h.weak

theorem View.set (p : View v F) (j : Nat) (hx : x < 2^256) :
    View (setv v j x) (put F j x) := by
  intro i hi
  by_cases e : i = j
  · subst i; rw [setv_same,same _ _ hx]
  · rw [setv_ne _ _ e,other _ _ e];exact p i hi

theorem View.pair (p : View v F) (h : ScPair v j a) (l : Visible j) (r : Visible (j+1)) :
    (reg F j,reg F (j+1)) = packK a := by rw [p _ l,p _ r]; exact h

def readSlot (i : Nat) : EvmStmt := getVar i
def writeSlot (i : Nat) (expr : EvmStmt) : EvmStmt := setVar i expr

theorem vis_small (h : Visible i) : 32*i < 2^256 := by
  unfold Visible memFsScratch at h
  omega

theorem slot_read (h : View v F) (i : Nat) (hi : Visible i) :
    Pushes cd F (readSlot i) (v i) := by
  rw [← h _ hi]
  exact readAt _ (vis_small hi)

theorem slot_write (e : Env) (F : Mem) (i x : Nat) (hi : Visible i)
    {op : EvmStmt} (p : prun e.ctx.calldata op (F,[]) = some (F,[x])) :
    Step e F (put F i x) (writeSlot i op) := by
  apply exactStep
  simp only [writeSlot,setVar,mstore,seqList,prun,p,Option.bind_some,prun_pushNat,varAddr]
  rw [Nat.mod_eq_of_lt (vis_small hi)]; rfl

def GoodPair (j : Nat) := Visible j ∧ Visible (j+1)
def putResult (j : Nat) := [writeSlot j (getVar 46),writeSlot (j+1) (getVar 47)]

theorem save_result (e : Env) (p : View v F) (h : Small a) (hj : GoodPair j)
    (out : (reg F 46,reg F 47) = packK a) :
    From e F (View (setPair v j a)) (seqList (putResult j)) := by
  have l : reg F 46 = half a 0 := congrArg Prod.fst out
  have r : reg F 47 = half a 4 := congrArg Prod.snd out
  have ne : 47 ≠ j := by have := hj.1;unfold Visible lam at this;omega
  let A := put F j (half a 0)
  have r' : reg A 47 = half a 4 := (other _ _ ne).trans r
  refine hoare_seq (slot_write e F _ (half a 0) hj.1 (by rw [← l];rfl)) ?_
  exact doneWith (slot_write e A _ (half a 4) hj.2 (by rw [← r'];rfl))
    ((p.set j (pack_lt h 0)).set (j+1) (pack_lt h 4))

def scatter (i j : Nat) := [writeSlot j (readSlot i),writeSlot (j+1) (readSlot (i+1))]

theorem copy_pair (e : Env) (ha : Small a) (hi : GoodPair i) (hj : GoodPair j)
    (hne : i+1 ≠ j) (p : ScPair v i a) :
    Exec e (View v) (View (setPair v j a)) (seqList (scatter i j)) := by
  apply C80.start
  intro f h
  have left : v i = half a 0 := congrArg Prod.fst p
  have right : setv v j (half a 0) (i+1) = half a 4 :=
    (setv_ne _ _ hne).trans (congrArg Prod.snd p)
  have h' := h.set j (pack_lt ha 0)
  refine hoare_seq (slot_write e f j (half a 0) hj.1 ?_) ?_
  · rw [← left]; exact slot_read h _ hi.1 []
  refine doneWith (slot_write e _ (j+1) (half a 4) hj.2 ?_) (h'.set _ (pack_lt ha 4))
  rw [← right];exact slot_read h' _ hi.2 []

end Dreggference.Evm.PikkuFoldSeam.Reference.Stream

#assert_std_axioms
  Dreggference.Evm.PikkuFoldSeam.Reference.Stream.copy_pair
  Dreggference.Evm.PikkuFoldSeam.Reference.Stream.save_result
