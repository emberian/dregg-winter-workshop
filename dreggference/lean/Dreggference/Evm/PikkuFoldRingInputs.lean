-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.PikkuFoldScEnd

/-! The 49-word zero-accumulator check and limb offsets of the 1568-byte fresh ring. -/

namespace Dreggference.Evm.PikkuFoldSeam.Reference.Stream
open Dreggference.Evm.PikkuFoldSeam.Reference.C80
open Jaune Dreggference.Evm EvmDsl Straight
open Dreggference.Evm.Tactics (EvmHoare hoare_seq hoare_weaken hoare_skip)
open Dreggference.Evm.ViewCall (rd upd rd_upd_same HaltOk)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 750000


variable {cd : Bytes} {k i n : Nat} {w g : Vec} {st : RoundState} {F G : Mem}

abbrev ringBase : Nat := 0x53c0
def freshOffset (cd : Bytes) (k : Nat) := jlOffset cd k + 2176 + 1568
def freshLimb (cd : Bytes) (k j : Nat) :=
  (little (cd.sliceD (freshOffset cd k) 1568 0) >>> (49*j)) % 2^49

theorem subwindow (cd : Bytes) (a n j : Nat) (hn : n < 32) (hj : j < 392) :
    (little (cd.sliceD (a+49*n) 49 0)).testBit j =
      (little (cd.sliceD a 1568 0)).testBit (392*n+j) := by
  have h := slice_byte cd (a+49*n) 49 (j/8) (by omega)
  rw [Nat.add_assoc a, ← slice_byte cd a 1568 _ (by omega)] at h
  have e := congrArg (fun x : Nat => x.testBit (j%8)) h
  simp only [show 256 = 2^8 by decide,Nat.testBit_mod_two_pow,Nat.testBit_shiftRight,
    decide_eq_true (show j%8 < 8 by omega),Bool.true_and,
    show 8*(j/8)+j%8 = j by omega,show 8*(49*n+j/8)+j%8 = 392*n+j by omega] at e
  exact e

theorem fresh_read (cd : Bytes) (k n i : Nat) (hn : n < 32) (hi : i < 8) :
    get (readK cd (freshOffset cd k+49*n)) i = freshLimb cd k (8*n+i) := by
  rw [readK,tab_get _ _ _ hi,freshLimb]
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_mod_two_pow,Nat.testBit_mod_two_pow,Nat.testBit_shiftRight,Nat.testBit_shiftRight]
  by_cases h : j < 49
  · rw [subwindow _ _ _ _ hn (by omega),show 392*n+(49*i+j) = 49*(8*n+i)+j by omega]
  · simp [h]

theorem Sealed.move (p : Sealed cd k w g st F) (frame : Held st.2.2.size F G)
    (low : ∀ j, j ≤ 21 → reg G j = reg F j) : Sealed cd k w g st G := by
  refine ⟨p.data.move frame,p.size,p.path,?_,(low _ (by decide)).trans p.seed⟩
  rw [claim,low _ (by decide),low _ (by decide)]
  exact p.acc

theorem Sealed.put (p : Sealed cd k w g st F) (x : Nat) (h : 22 ≤ i ∧ i < 48) :
    Sealed cd k w g st (C80.put F i x) :=
  p.move ⟨fun _ l => other _ _ (by omega),fun _ lo _ _ => other _ _ (by unfold lam at lo;omega)⟩
    (fun _ l => other _ _ (by omega))

theorem Sealed.clean (p : Sealed cd k w g st F) (h : Clean F G) :
    Sealed cd k w g st G :=
  p.move ⟨fun _ l => h.low _ (by omega),fun _ lo _ _ => h.high _ (by unfold lam at lo;omega)⟩
    (fun _ l => h.low _ (by omega))

def zeroAcc := eNe (eCalldataLoad (eAdd (getVar 14) (eShl (getVar 22) (pushNat 5)))) (pushNat 0)
def accLoop := whileDo (eLt (getVar 22) (pushNat 49))
    (seqList [whenDo zeroAcc pkfReturnFalse,nextTrace])
def accCode := [setVar 22 (pushNat 0),accLoop]

def AccInv (cd : Bytes) (k : Nat) (f : Mem) :=
  ReadyTerminal cd k f ∧ reg f 22 ≤ 49 ∧
    ∀ j, j < reg f 22 → cdw cd (jlOffset cd k+2176+32*j) = 0

theorem fresh_small (p : HeaderOk cd k) : freshOffset cd k < 2^33 := by
  have := off_small p
  have := p.1.2.2.1.2.2.2.2.2.1
  unfold freshOffset jlOffset scOffset;omega

theorem acc_run (e : Env) (hh : HeaderOk e.ctx.calldata k) :
    Exec e (ReadyTerminal e.ctx.calldata k)
      (fun f => ReadyTerminal e.ctx.calldata k f ∧
        ∀ j, j < 49 → cdw e.ctx.calldata (jlOffset e.ctx.calldata k+2176+32*j) = 0)
      (seqList accCode) := by
  have h := fresh_small hh
  unfold freshOffset at h
  refine hoare_seq (M := Holds e (AccInv e.ctx.calldata k)) ?_ ?_
  · apply C80.start
    intro f ⟨w,g,st,p⟩
    refine doneWith (assign e f (by decide) 0 rfl)
      ⟨⟨w,g,st,p.put _ (by decide)⟩,?_,?_⟩ <;> rw [same _ _ (by decide)] <;> first | decide | (intro _ x;omega)
  refine loop (fun f => wlt (reg f 22) 49) (fun _ _ => rfl) ?_ ?_
  · apply C80.start
    intro f ⟨⟨⟨w,g,st,p⟩,_,prev⟩,c⟩
    rw [wlt_eq,ite01_ne_zero] at c
    let x := cdw e.ctx.calldata (jlOffset e.ctx.calldata k+2176+32*reg f 22)
    have eq : jlOffset e.ctx.calldata k+2176+32*reg f 22 =
        wadd (reg f 14) ((reg f 22 <<< 5)%2^256) := by
      rw [p.data.pins.offU,Nat.shiftLeft_eq]; unfold wadd;omega
    have test : prun e.ctx.calldata zeroAcc (f,[]) = some (f,[wz (weq x 0)]) := by
      unfold x; rw [eq];rfl
    refine hoare_seq (M := fun u => x = 0 ∧ Line e.w f [] u) ?_ ?_
    · refine hoare_seq (M := Branch (Line e.w f []) (fun u => x = 0 ∧ Line e.w f [] u))
        (hoare_weaken (fun _ r => r) (fun _ r => branch_line (fun _ _ l => l)
          (fun d _ l => ⟨by rw [wz_weq,ite01_eq_zero] at d;simpa using d,l⟩) r)
          (fun _ a => a) (prun_sound (accepts_haltOk _) _ test)) ?_
      exact hoare_if (accepts_haltOk _) (fun _ _ u l z => ⟨u.1,line_stable _ _ _ _ _ u.2 l z⟩)
        (returnFalse_spec (rejects_accepts _) _) (hoare_skip fun _ q => q)
    · apply hoare_assume
      intro good
      refine doneWith (assign e f (by decide) (wadd (reg f 22) 1) rfl)
        ⟨⟨w,g,st,p.put _ (by decide)⟩,?_,?_⟩ <;>
        rw [same _ _ (show wadd (reg f 22) 1 < 2^256 from Nat.mod_lt _ (by decide)),wadd_small (by omega)]
      · omega
      · intro j hj
        by_cases z : j = reg f 22
        · subst j; exact good
        · exact prev _ (by omega)
  · intro f p stop
    rw [wlt_eq,ite01_eq_zero] at stop
    exact ⟨p.1,fun j hj => p.2.2 j (by omega)⟩

end Dreggference.Evm.PikkuFoldSeam.Reference.Stream

#assert_std_axioms
  Dreggference.Evm.PikkuFoldSeam.Reference.Stream.fresh_read
  Dreggference.Evm.PikkuFoldSeam.Reference.Stream.acc_run
