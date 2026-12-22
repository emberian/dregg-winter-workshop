-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.PikkuFoldRingInputs

/-! The 32 overlapping-window calls store a contiguous array of 256 canonical limbs, in wire order. -/

namespace Dreggference.Evm.PikkuFoldSeam.Reference.Stream
open Dreggference.Evm.PikkuFoldSeam.Reference.C80
open Jaune Dreggference.Evm EvmDsl Straight
open Dreggference.Evm.Tactics (EvmHoare hoare_seq hoare_weaken hoare_skip)
open Dreggference.Evm.ViewCall (rd upd rd_upd_same HaltOk)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 750000


variable {cd : Bytes} {k i n : Nat} {F G : Mem} {w g : Vec} {st : RoundState}

def ringAddr (j : Nat) := ringBase + 32*j
def Ring (cd : Bytes) (k n : Nat) (f : Mem) :=
  ∀ j, j < n → val f (ringAddr j) = freshLimb cd k j ∧ freshLimb cd k j < pkfQ49

structure RingState (cd : Bytes) (k n i : Nat) (F : Mem) : Prop where
  ready : ReadyTerminal cd k F
  dest : reg F 22 = ringAddr (8*n)
  src : reg F 23 = freshOffset cd k+49*n
  data : Ring cd k (8*n+i) F

def RingInv (cd : Bytes) (k : Nat) (F : Mem) := ∃ n, n ≤ 32 ∧ RingState cd k n 0 F
def vectorK (cd : Bytes) (k n : Nat) := readK cd (freshOffset cd k+49*n)
def Unrolling (cd : Bytes) (k n i : Nat) (F : Mem) :=
  RingState cd k n i F ∧ Small (vectorK cd k n) ∧
    (reg F 46,reg F 47) = packK (vectorK cd k n)

theorem Ring.clean (p : Ring cd k i F) (h : Clean F G) : Ring cd k i G := by
  intro j hj
  rw [h.high _ (by unfold ringAddr ringBase; omega)]
  exact p j hj
theorem Ring.put (p : Ring cd k i F) (j x : Nat) (h : j < 48) :
    Ring cd k i (C80.put F j x) := by
  intro l hl
  rw [C80.put,val_upd_apart _ _ (word_length _) (.inr (by unfold ringAddr ringBase; omega))]
  exact p _ hl

theorem ring_keep (hh : HeaderOk cd k) (s : Sealed cd k w g st F) (j x : Nat) :
    Sealed cd k w g st (store F (ringAddr j) x) := by
  have sz : st.2.2.size ≤ 20 := by rw [s.size];exact hh.1.2.2.1.2.2.2.2.2.1
  have l (i : Nat) (h : i ≤ 21) : reg (store F (ringAddr j) x) i = reg F i :=
    reg_store _ _ (by unfold ringAddr ringBase;omega)
  apply s.move _ l
  exact ⟨fun _ hi => l _ (by omega),fun _ _ hi _ =>
    reg_store _ _ (by unfold pointAddr rBase at hi;unfold ringAddr ringBase;omega)⟩

def laneStore (i : Nat) :=
  mstore (eAdd (getVar 22) (pushNat (32*i))) (extract (getVar (46+i/4)) (i%4))

theorem ring_entry (e : Env) (hh : HeaderOk e.ctx.calldata k) (hn : n < 32) (hi : i < 8) :
    Exec e (Unrolling e.ctx.calldata k n i) (Unrolling e.ctx.calldata k n (i+1)) (laneStore i) := by
  apply C80.start
  intro f ⟨p,small,words⟩
  let cd := e.ctx.calldata
  let a := vectorK cd k n
  let j := 8*n+i
  let x := get a i
  let A := store f (ringAddr j) x
  have eq : x = freshLimb cd k j := fresh_read _ _ _ _ hn hi
  have lt : x < pkfQ49 := small i
  have expr : Pushes cd f (extract (getVar (46+i/4)) (i%4)) x := by
    have l : reg f 46 = half a 0 := congrArg Prod.fst words
    have r : reg f 47 = half a 4 := congrArg Prod.snd words
    by_cases h : i < 4
    · have val : Pushes cd f (getVar 46) (half a 0) := l ▸ getAt 46 (by decide)
      have q := extract_push small val i h
      rw [show 46+i/4 = 46 by omega,show i%4 = i by omega]
      simpa only [Nat.zero_add] using q
    · have val : Pushes cd f (getVar 47) (half a 4) := r ▸ getAt 47 (by decide)
      have q := extract_push small val (i%4) (by omega)
      rw [show 4+i%4 = i by omega] at q
      rw [show 46+i/4 = 47 by omega]
      exact q
  have ad : ringAddr j = wadd (reg f 22) (32*i) := by
    rw [p.dest]; unfold ringAddr j wadd ringBase;omega
  have lo (u : Nat) (hu : u < 48) : reg A u = reg f u :=
    reg_store _ _ (by unfold ringAddr ringBase;omega)
  refine doneWith (exactStep (G := A) ?_) ?_
  · have a22 : prun cd (getVar 22) (f,32*i::[x]) = some (f,[reg f 22,32*i,x]) := rfl
    change prun cd _ _ = _
    simp only [laneStore,mstore,eAdd,binOp,seqList,prun,expr [],Option.bind_some,prun_pushNat]
    rw [Nat.mod_eq_of_lt (show 32*i < 2^256 by omega),a22,Option.bind_some]
    unfold A store
    rw [ad];rfl
  · obtain ⟨w,g,st,s⟩ := p.ready
    refine ⟨⟨⟨w,g,st,ring_keep hh s j x⟩,(lo _ (by decide)).trans p.dest,
      (lo _ (by decide)).trans p.src,?_⟩,small,?_⟩
    · intro m hm
      by_cases em : m = j
      · subst m
        unfold A store
        rw [val_word _ _ (Nat.lt_trans lt (by decide)),← eq]
        exact ⟨rfl,lt⟩
      · have l : m < j := by unfold j at *;omega
        unfold A store
        rw [val_upd_apart _ _ (word_length _) (.inl (by unfold ringAddr;omega))]
        exact p.data _ l
    · rw [lo _ (by decide),lo _ (by decide)];exact words

def laneStores := seqList ((List.range 8).map laneStore)

theorem all_entries (e : Env) (hh : HeaderOk e.ctx.calldata k) (hn : n < 32) :
    Exec e (Unrolling e.ctx.calldata k n 0) (Unrolling e.ctx.calldata k n 8) laneStores := by
  unfold laneStores
  refine hoare_cons (ring_entry e hh hn (by decide : 0 < 8)) ?_
  refine hoare_cons (ring_entry e hh hn (by decide : 1 < 8)) ?_
  refine hoare_cons (ring_entry e hh hn (by decide : 2 < 8)) ?_
  refine hoare_cons (ring_entry e hh hn (by decide : 3 < 8)) ?_
  refine hoare_cons (ring_entry e hh hn (by decide : 4 < 8)) ?_
  refine hoare_cons (ring_entry e hh hn (by decide : 5 < 8)) ?_
  refine hoare_cons (ring_entry e hh hn (by decide : 6 < 8)) ?_
  exact ring_entry e hh hn (by decide : 7 < 8)

end Dreggference.Evm.PikkuFoldSeam.Reference.Stream

#assert_std_axioms
  Dreggference.Evm.PikkuFoldSeam.Reference.Stream.ring_entry
  Dreggference.Evm.PikkuFoldSeam.Reference.Stream.all_entries
