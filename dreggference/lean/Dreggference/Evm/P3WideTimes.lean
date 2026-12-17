-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.EvmStraight
import Dreggference.Evm.P3WideField

/-!
# `P3Wide.times` multiplies in `P3GateField.F`

`times_rep`: in any program whose subroutine 0 is `P3Wide.productFn` (as in every program built
on `P3Wide.fns`), at any hidden stack depth, if the statement `a` leaves the packed word of `x`
on the stack and `b` then leaves the packed word of `y` above it, `P3Wide.times a b` leaves the
packed word of `x * y` in their place, or halts exceptionally. Memory changes only in its
96 scratch bytes: `[0, 32)` and `[32, 64)` receive the operands and `[64, 96)` the product
(`scratch`, `scratch_frame`); the world is unchanged. No precondition on the table that
`P3Wide.init` builds is needed: the product reads only its operands.

The proof has two halves. `productFn_run` evaluates the routine's 337 instructions with the
interpreter of `EvmStraight` (by `rfl`): it stores `productNat` of the two words it reads.
`P3WideField.product_rep` shows that `productNat` of two packed words is the packed product.
-/

namespace Dreggference.Evm.P3WideTimes
open Jaune Dreggference.Evm Dreggference.Evm.Straight Dreggference.Evm.P3WideField
open Dreggference.Evm.ViewCall (HaltOk rd upd rd_upd_same)
open Dreggference.Evm.Tactics (EvmHoare hoare_seq)
open Dreggference.Evm.P3GateField (F)
open Dsig.Piop CommRingOps
set_option autoImplicit false

/-- The 32 bytes `MSTORE` writes for the natural `v`. -/
def word (v : Nat) : List UInt8 := (Nat.toU256 v).toBytes

theorem word_length (v : Nat) : (word v).length = 32 := rfl

theorem toNat_word {v : Nat} (hv : v < 2 ^ 256) : Bytes.toNat (word v) = v := by
  rw [← Sym.Bytes.toU256_toNat _ (by rw [word_length]), word, U256.toU256_toBytes,
    U256.toNat_toU256_of_lt hv]

theorem rd_upd_word (F : Nat → UInt8) (i v : Nat) : rd (upd F i (word v)) i 32 = word v :=
  rd_upd_same F i (word v)

theorem rd_upd_apart (F : Nat → UInt8) (i j n : Nat) (bs : List UInt8)
    (h : j + n ≤ i ∨ i + bs.length ≤ j) : rd (upd F i bs) j n = rd F j n := by
  unfold rd upd
  apply List.map_congr_left
  intro k hk
  rw [List.mem_range] at hk
  rw [ite_eq_right (by omega)]

set_option maxRecDepth 100000 in
/-- **The routine, instruction by instruction**: `productFn` stores `productNat` of the words
at memory 0 and 32 into memory 64. -/
theorem productFn_run (cd : Bytes) (F : Nat → UInt8) :
    prun cd P3Wide.productFn.body (F, []) =
      some (upd F 64 (word (productNat (Bytes.toNat (rd F 0 32)) (Bytes.toNat (rd F 32 32)))), []) := by
  rfl

/-- Memory after `times`: the operands at 0 and 32, the product at 64. -/
def scratch (F : Nat → UInt8) (x y : Nat) : Nat → UInt8 :=
  upd (upd (upd F 32 (word y)) 0 (word x)) 64 (word (productNat x y))

theorem scratch_frame (F : Nat → UInt8) (x y j : Nat) (hj : 96 ≤ j) : scratch F x y j = F j := by
  unfold scratch upd
  have h1 : ¬ (64 ≤ j ∧ j < 64 + (word (productNat x y)).length) := by rw [word_length]; omega
  have h2 : ¬ (0 ≤ j ∧ j < 0 + (word x).length) := by rw [word_length]; omega
  have h3 : ¬ (32 ≤ j ∧ j < 32 + (word y).length) := by rw [word_length]; omega
  rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3]

theorem mod_lt' (a : Nat) : a % 2 ^ 256 < 2 ^ 256 := Nat.mod_lt _ (Nat.two_pow_pos _)

theorem karat_lt (P0 P1 P2 Q0 Q1 Q2 : Nat) : karat P0 P1 P2 Q0 Q1 Q2 < 2 ^ 256 :=
  Nat.xor_lt_two_pow (Nat.lt_of_le_of_lt Nat.and_le_left (by decide))
    (Nat.xor_lt_two_pow (mod_lt' _) (mod_lt' _))

theorem byCoeff_lt {h : Nat} (hh : h < 2 ^ 256) : byCoeffNat h < 2 ^ 256 :=
  Nat.xor_lt_two_pow (Nat.xor_lt_two_pow (Nat.xor_lt_two_pow (mod_lt' _)
    (Nat.xor_lt_two_pow (mod_lt' _) (mod_lt' _)))
    (Nat.lt_of_le_of_lt (Nat.shiftRight_le _ _) hh)) (mod_lt' _)

theorem productNat_lt (x y : Nat) : productNat x y < 2 ^ 256 :=
  Nat.xor_lt_two_pow (Nat.xor_lt_two_pow (byCoeff_lt (karat_lt ..)) (mod_lt' _)) (karat_lt ..)

variable {fns : Array EvmFn} {ctx : CallContext} {rank hidden : Nat}
  {R : Except Fault Frame.Exit → Prop} {w : World}

theorem line_prefix (hR : HaltOk R) {s X : EvmStmt} {F : Nat → UInt8} {st : List Nat} {σ : PS}
    {Q : Frame.State → Prop} (h : prun ctx.calldata s (F, st) = some σ)
    (hX : EvmHoare fns ctx rank hidden (Line w σ.1 σ.2) Q R X) :
    EvmHoare fns ctx rank hidden (Line w F st) Q R (.seq s X) :=
  hoare_seq (prun_sound hR s h) hX

/-- `times` on words: the tail of `times a b` after its two operands. -/
theorem times_tail (hR : HaltOk R) (hfn : fns[0]? = some P3Wide.productFn) (hrank : 0 < rank)
    {F : Nat → UInt8} {x y : Nat} (hx : x < 2 ^ 256) (hy : y < 2 ^ 256) (st : List Nat) :
    EvmHoare fns ctx rank hidden (Line w F (y :: x :: st))
      (Line w (scratch F x y) (productNat x y :: st)) R
      (EvmDsl.seqList [EvmDsl.pushNat 32, .prim (.coreOp 0x52), EvmDsl.pushNat 0,
        .prim (.coreOp 0x52), .callFn 0, EvmDsl.eMload (EvmDsl.pushNat 64)]) := by
  have F1 : rd (upd (upd F 32 (word y)) 0 (word x)) 0 32 = word x := rd_upd_word _ _ _
  have F2 : rd (upd (upd F 32 (word y)) 0 (word x)) 32 32 = word y := by
    rw [rd_upd_apart _ _ _ _ _ (Or.inr (by rw [word_length])), rd_upd_word]
  refine line_prefix hR (σ := (F, 32 :: y :: x :: st)) rfl ?_
  refine line_prefix hR (σ := (upd F 32 (word y), x :: st)) rfl ?_
  refine line_prefix hR (σ := (upd F 32 (word y), 0 :: x :: st)) rfl ?_
  refine line_prefix hR (σ := (upd (upd F 32 (word y)) 0 (word x), st)) rfl ?_
  refine hoare_seq (hoare_callFn hR hrank hfn (fun h => prun_sound hR _ (productFn_run _ _))) ?_
  rw [F1, F2, toNat_word hx, toNat_word hy]
  have e := prun_sound (fns := fns) (ctx := ctx) (rank := rank) (hidden := hidden) (w := w) hR
    (EvmDsl.eMload (EvmDsl.pushNat 64)) (F := upd (upd (upd F 32 (word y)) 0 (word x)) 64
      (word (productNat x y))) (st := st)
    (σ := (upd (upd (upd F 32 (word y)) 0 (word x)) 64 (word (productNat x y)),
      Bytes.toNat (rd (upd (upd (upd F 32 (word y)) 0 (word x)) 64 (word (productNat x y))) 64 32) :: st))
    rfl
  rwa [rd_upd_word, toNat_word (productNat_lt x y)] at e

/-- `times` on words. -/
theorem times_words (hR : HaltOk R) (hfn : fns[0]? = some P3Wide.productFn) (hrank : 0 < rank)
    {a b : EvmStmt} {P : Frame.State → Prop} {F1 F2 : Nat → UInt8} {x y : Nat}
    (hx : x < 2 ^ 256) (hy : y < 2 ^ 256) {st : List Nat}
    (ha : EvmHoare fns ctx rank hidden P (Line w F1 (x :: st)) R a)
    (hb : EvmHoare fns ctx rank hidden (Line w F1 (x :: st)) (Line w F2 (y :: x :: st)) R b) :
    EvmHoare fns ctx rank hidden P (Line w (scratch F2 x y) (productNat x y :: st)) R
      (P3Wide.times a b) :=
  hoare_seq ha (hoare_seq hb (times_tail hR hfn hrank hx hy st))

/-- **Stage B.** `P3Wide.times a b` multiplies in `F`: from packed words of `x` and `y` left by
`a` and `b` to the packed word of `x * y`, with memory `scratch` (bytes from 96 on kept,
`scratch_frame`). Any exceptional halt is allowed (`HaltOk R`). The hypotheses are discharged
by the caller: `hfn` and `hrank` by its program (`P3Wide.fns` puts `productFn` first and is
called from rank `fns.size`), `ha` and `hb` by the statements it passes. -/
theorem times_rep (hR : HaltOk R) (hfn : fns[0]? = some P3Wide.productFn) (hrank : 0 < rank)
    {a b : EvmStmt} {P : Frame.State → Prop} {F1 F2 : Nat → UInt8} {x y : F} {st : List Nat}
    (ha : EvmHoare fns ctx rank hidden P (Line w F1 (rep x :: st)) R a)
    (hb : EvmHoare fns ctx rank hidden (Line w F1 (rep x :: st)) (Line w F2 (rep y :: rep x :: st)) R b) :
    EvmHoare fns ctx rank hidden P (Line w (scratch F2 (rep x) (rep y)) (rep (mul x y) :: st)) R
      (P3Wide.times a b) := by
  rw [← product_rep]
  exact times_words hR hfn hrank (rep_lt x) (rep_lt y) ha hb

theorem fns_zero : P3Wide.fns[0]? = some P3Wide.productFn := rfl

#assert_std_axioms productFn_run times_words times_rep scratch_frame

end Dreggference.Evm.P3WideTimes
