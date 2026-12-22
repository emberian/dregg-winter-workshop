-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.EvmStraight
import Dsig.Tooth
import Dsig.Tactics.StdAxioms

/-!
## Clearing a 64-word work area

CALLDATASIZE is a word, whereas Jaune's input is a list of unbounded length.
A store followed by six doublings clears the region for any input list.
-/
namespace Dreggference.Evm
open Jaune EvmDsl Straight
open Dreggference.Evm.ViewCall (rd upd rd_upd_same)
set_option autoImplicit false

def pkfClear (a : Nat) : Nat → EvmStmt
  | 0 => mstore (pushNat a) (pushNat 0)
  | n+1 =>
    let len := 32 * 2^n
    .seq (pkfClear a n) (mcopy (pushNat (a+len)) (pushNat a) (pushNat len))

namespace PikkuClear

theorem slice_beyond_word (tail : Bytes) (h : tail.length = 2^256) (pre : Bytes)
    (hp : pre.length < 2^256) (n : Nat) :
    (pre ++ tail).sliceD ((pre ++ tail).length % 2^256) n 0 = tail.takeD n 0 := by
  rw [List.sliceD,List.length_append,h,Nat.add_mod_right,Nat.mod_eq_of_lt hp,List.drop_left]

private theorem counter_case (pre rest : Bytes) (hp : pre.length = 20000)
    (hr : rest.length = 2^256-1) :
    ∃ cd : Bytes, cd.length % 2^256 = 20000 ∧
      (cd.sliceD (cd.length % 2^256) 2048 0).head? = some 1 := by
  have ht : ((1:UInt8)::rest).length = 2^256 := by rw [List.length_cons,hr]
  refine ⟨pre ++ 1::rest,?_,?_⟩
  · rw [List.length_append,hp,ht,Nat.add_mod_right]
  · rw [slice_beyond_word _ ht pre (by rw [hp]; decide)]
    rfl

/-- The usual zero-fill shortcut needs a length premise even when the
    length word is positive and fits the receipt. -/
#tooth size_copy_not_zero : ∃ cd : Bytes, cd.length % 2^256 = 20000 ∧
    (cd.sliceD (cd.length % 2^256) 2048 0).head? = some 1 :=
  counter_case (List.replicate 20000 0) (List.replicate (2^256-1) 0)
    List.length_replicate List.length_replicate

private theorem rd_join (F : Nat → UInt8) (a m n : Nat) :
    rd F a (m+n) = rd F a m ++ rd F (a+m) n := by
  simp only [rd,List.range_add,List.map_append,List.map_map]
  congr 1
  apply List.map_congr_left
  intro i _
  simp [Function.comp,Nat.add_assoc]

private theorem rd_before (F : Nat → UInt8) (a n : Nat) (bs : Bytes) :
    rd (upd F (a+n) bs) a n = rd F a n := by
  unfold rd upd
  apply List.map_congr_left
  intro i hi
  rw [List.mem_range] at hi
  rw [ite_eq_right (by omega)]

private theorem double_run (cd : Bytes) (F : Nat → UInt8) (a n : Nat) (h : a+n < 2^256) :
    prun cd (mcopy (pushNat (a+n)) (pushNat a) (pushNat n)) (F,[]) =
    some (upd F (a+n) (rd F a n),[]) := by
  simp only [mcopy,seqList,prun,prun_pushNat,Option.bind_some]
  rw [Nat.mod_eq_of_lt h,Nat.mod_eq_of_lt (show a < 2^256 by omega),
      Nat.mod_eq_of_lt (show n < 2^256 by omega)]
  rfl

theorem clear_run (cd : Bytes) (F : Nat → UInt8) (a n : Nat) (h : a+32*2^n ≤ 2^256) :
    ∃ G, prun cd (pkfClear a n) (F,[]) = some (G,[]) ∧
      rd G a (32*2^n) = List.replicate (32*2^n) 0 ∧
      ∀ i, i < a ∨ a+32*2^n ≤ i → G i = F i := by
  induction n with
  | zero =>
    let w := (Nat.toU256 0).toBytes
    refine ⟨upd F a w,?_,?_,?_⟩
    · simp only [pkfClear,mstore,seqList,prun,prun_pushNat,Option.bind_some]
      rw [Nat.mod_eq_of_lt (show a < 2^256 by omega)]; rfl
    · have hw : rd (upd F a w) a 32 = w := rd_upd_same _ _ _
      exact hw.trans (by decide)
    · intro i hi
      unfold upd
      rw [ite_eq_right (by have hw : w.length = 32 := rfl; omega)]
  | succ n ih =>
    have dbl : 32*2^(n+1) = 32*2^n + 32*2^n := by rw [Nat.pow_succ]; omega
    rw [dbl] at h ⊢
    have pos := Nat.two_pow_pos n
    obtain ⟨G,run,zero,frame⟩ := ih (by omega)
    let m := 32*2^n
    have size : (rd G a m).length = m := by simp [rd]
    refine ⟨upd G (a+m) (rd G a m),?_,?_,?_⟩
    · rw [pkfClear,prun,run,Option.bind_some]; exact double_run _ _ _ _ (by omega)
    · have e := rd_upd_same G (a+m) (rd G a m)
      rw [size] at e
      rw [rd_join,rd_before,e,zero,List.replicate_add]
    · intro i hi
      unfold upd
      rw [ite_eq_right (by unfold m at *; omega),frame i (by omega)]

end PikkuClear
end Dreggference.Evm

#assert_std_axioms
  Dreggference.Evm.PikkuClear.size_copy_not_zero
  Dreggference.Evm.PikkuClear.clear_run
