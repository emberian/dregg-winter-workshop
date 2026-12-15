-- SPDX-License-Identifier: Apache-2.0 OR MIT
import Dreggference.Evm.CompileSound
import Dsig.Tactics.StdAxioms

/-!
Contract 32 base-field symbols against a fixed Ext320 weight vector for each
sampled column. Raw frame: selector of rowFold(), 32 × 40 bytes of weights,
then 1..56 columns of 32 × 8 bytes. Return 40 bytes per column. Every
coefficient uses little-endian wire order. The caller derives and authenticates
the weights and columns. This module computes the field result only.
-/
namespace Dreggference.Evm.RowFold

set_option autoImplicit false
open Dreggference.Evm EvmDsl

private def op (n : Nat) : EvmStmt := .prim (.coreOp (UInt8.ofNat n))
private def dup (n : Nat) := op (0x7f + n)
private def swap (n : Nat) := op (0x8f + n)
private def ld (a : Nat) := eMload (pushNat a)
private def src := 0x2020
private def dst := 0x2040
private def out := 0x2100
private def first := 4 + 32 * 40

-- In the top stack word, exchange all pairs of bits selected by the lower
-- endpoint mask and distance d. Intermediate XOR is held in a stack slot.
private def exchange (d mask : Nat) : EvmStmt := seqList [
  dup 1, pushNat d, op 0x1c, dup 2, op 0x18, pushNat mask, op 0x16,
  dup 1, pushNat d, op 0x1b, op 0x18, op 0x18]

private def lowHalf (d : Nat) := (2^256 - 1) / (2^d + 1)
private def reverseLanes := seqList ([8, 16, 32].map fun d => exchange d (lowHalf d))

-- The initial bit index is 64*(3-r) + (b xor 56). Rotate its top two
-- bits to the bottom by three swaps of adjacent two-bit fields. Undo
-- the byte reversal, giving 4*b + (3-r) for the lookup nibble.
private def transpose : EvmStmt := seqList (
  ([4, 5, 2, 3, 0, 1].map fun k =>
    let d := 2^k
    exchange (3*d) ((lowHalf (4*d)) &&& ((lowHalf d) <<< d))) ++
  ([32, 64, 128].map fun d => exchange d (lowHalf d)))

-- Eight tables of sixteen 64-byte records. Four limbs in the first word,
-- one in the second. Build each subset by adding its highest set bit.
private def tables : EvmStmt := seqList ((List.range 8).map fun g =>
  let base := g * 1024
  -- Odd table lookups see the accumulator pair in reverse order.
  let top := 32 * (g % 2)
  let weight (r : Nat) := 4 + (4*g + 3-r) * 40
  seqList ([mstore (pushNat base) (pushNat 0), mstore (pushNat (base+32)) (pushNat 0)] ++
    (List.range 4).map fun r =>
      let bit := 64 * 2^r
      seqList ([
        eCalldataLoad (pushNat (weight r)), reverseLanes, pushNat (base+bit+top), op 0x52,
        eShr (eCalldataLoad (pushNat (weight r+32))) (pushNat 192), reverseLanes,
        pushNat (base+bit+32-top), op 0x52] ++
        ((List.range (2^r - 1)).flatMap fun j => [0,32].map fun limb =>
          let a := base + limb
          let offset := 64 * (j+1)
          mstore (pushNat (a+bit+offset)) (eXor (ld (a+bit)) (ld (a+offset)))))))

-- Multiply all four lanes by X modulo X^64 + X^4 + X^3 + X + 1.
private def step : EvmStmt :=
  let ones := 1 + 2^64 + 2^128 + 2^192
  seqList [
    dup 1, pushNat 63, op 0x1c, pushNat ones, op 0x16, pushNat 27, op 0x02,
    swap 1, pushNat (ones*(2^63-1)), op 0x16, pushNat 1, op 0x1b, op 0x18]

-- Stack, top first: four-limb accumulator, fifth limb, shift, masks 0..7.
-- Keep the address for the second load. Each subset XOR reverses the
-- accumulator pair, restoring its order after eight iterations.
private def plane (left : Nat := 0) : EvmStmt :=
  seqList ([step, swap 1, step, swap 1] ++
    (List.range 8).map fun g =>
      let shift := if left == 0 then seqList [dup 4, op 0x1c]
                   else seqList [pushNat left, op 0x1b]
      seqList [
        dup (4+g), shift, pushNat 960, op 0x16,
        if g == 0 then .skip else seqList [pushNat (1024*g), op 0x01],
        swap 1, dup 2, op 0x51, op 0x18,
        swap 2, swap 1, pushNat 32, op 0x01, op 0x51, op 0x18])

private def nextPlane := seqList [
  plane, swap 2, pushNat 4, swap 1, op 0x03, swap 2]

private def column : EvmStmt := seqList (
  ((List.range 8).reverse.map fun g => seqList [
    eCalldataLoad (eAdd (ld src) (pushNat (32*g))), transpose]) ++ [
    -- Mask with 960 to obtain the byte offset directly. For planes 1
    -- and 0 the required shift changes direction.
    pushNat 246, pushNat 0, pushNat 0,
    whileDo (seqList [pushNat 6, dup 4, op 0x11]) (seqList (List.replicate 4 nextPlane)),
    nextPlane, plane, plane 2, plane 6,
    reverseLanes, ld dst, op 0x52,
    reverseLanes, pushNat 192, op 0x1b, eAdd (ld dst) (pushNat 32), op 0x52,
    seqList (List.replicate 9 (op 0x50)),
    mstore (pushNat src) (eAdd (ld src) (pushNat 256)),
    mstore (pushNat dst) (eAdd (ld dst) (pushNat 40))])

-- Larger batches amortize a second level of precomputation. Each
-- 256-entry table selects eight weights. Pair adjacent original tables
-- as low and high nibbles, accounting for their opposite limb order.
-- Expanded tables cover [0x2400,0x12400).
private def cursor := 0x2080
private def work := 0x20a0
private def base8 := 0x2400
private def src8 := 0x12600
private def dst8 := 0x12620
private def out8 := 0x12640
private def merge8 : EvmStmt := seqList ((List.range 4).map fun g =>
  let a := 2*g*1024
  let b := a+1024
  seqList [
    mstore (pushNat cursor) (pushNat b),
    mstore (pushNat work) (pushNat (base8+g*16384)),
    whileDo (eLt (ld cursor) (pushNat (b+1024))) (seqList [
      eMload (ld cursor), eMload (eAdd (ld cursor) (pushNat 32)), ld work,
      seqList ((List.range 16).flatMap fun j =>
        let v := fun (k : Nat) =>
          let o := k ^^^ (g%2)
          seqList [dup (2+o),ld (a+64*j+32*o),op 0x18,
            dup 2, pushNat (64*j+32*k),op 0x01,op 0x52]
        [v 0,v 1]),
      pushNat 1024,op 0x01,pushNat work,op 0x52,op 0x50,op 0x50,
      mstore (pushNat cursor) (eAdd (ld cursor) (pushNat 64))])])

-- Input stack top first b,a, two transposed 4-lane groups. Each byte
-- initially holds adjacent bit planes. Pair the low nibbles into one
-- word (even bit planes) and the high nibbles into another (odd).
private def join8 : EvmStmt :=
  let low := lowHalf 4
  let high := (2^256-1)-low
  seqList [
    dup 2, pushNat 4, op 0x1c, pushNat low,op 0x16,
    dup 2,pushNat high,op 0x16,op 0x18,
    swap 2,pushNat low,op 0x16,swap 1,pushNat low,op 0x16,
    pushNat 4,op 0x1b,op 0x18]

private def plane8 (odd : Nat) (left : Bool := false) : EvmStmt :=
  seqList ([step, swap 1, pushNat 1,op 0x1b, swap 1] ++
    (List.range 4).map fun g =>
      let shift := if left then seqList [pushNat 6,op 0x1b]
                   else seqList [dup 4, op 0x1c]
      seqList [
        dup (4+2*g+odd), shift, pushNat (255*64), op 0x16,
        pushNat (base8+16384*g), op 0x01,
        swap 1, dup 2, op 0x51, op 0x18,
        swap 2, swap 1, pushNat 32, op 0x01, op 0x51, op 0x18])

private def next8 := seqList [
  plane8 1, plane8 0, swap 2, pushNat 8, swap 1, op 0x03, swap 2]

-- The fifth limb fits in 127 bits even before reduction. After 64
-- shifts its largest possible exponent is 126. Fold by X^64 = 0x1b
-- twice, leaving at most degree 63. The first four limbs stay packed
-- in one word and must still reduce on every step.
private def finish8 := seqList ((List.replicate 2 (seqList [
  dup 1,pushNat 64,op 0x1c,dup 1,pushNat 1,op 0x1b,op 0x18,
  dup 1,pushNat 3,op 0x1b,op 0x18,swap 1,pushNat (2^64-1),op 0x16,op 0x18])))

private def column8 : EvmStmt := seqList (
  ((List.range 4).reverse.map fun g => seqList [
    eCalldataLoad (eAdd (ld src8) (pushNat (64*g))), transpose,
    eCalldataLoad (eAdd (ld src8) (pushNat (64*g+32))), transpose,
    join8]) ++ [
    -- The two words alternate over bit planes 63,62,..,0. Shift the
    -- selected byte into bits [6,14), giving the scaled offset directly.
    pushNat 242, pushNat 0, pushNat 0,
    whileDo (seqList [pushNat 2, dup 4, op 0x11]) (seqList (List.replicate 2 next8)),
    plane8 1,plane8 0,plane8 1 true,plane8 0 true,
    reverseLanes, ld dst8, op 0x52,
    finish8, reverseLanes, pushNat 192, op 0x1b, eAdd (ld dst8) (pushNat 32), op 0x52,
    seqList (List.replicate 9 (op 0x50)),
    mstore (pushNat src8) (eAdd (ld src8) (pushNat 256)),
    mstore (pushNat dst8) (eAdd (ld dst8) (pushNat 40))])

private def foldWith (init column : EvmStmt) (src dst out : Nat) : EvmStmt :=
  let check (c : EvmStmt) := require c "InvalidRowFold()"
  seqList [
    check (eIsZero eCallvalue),
    check (eGt eCalldataSize (pushNat first)),
    check (eLe eCalldataSize (pushNat (first + 56*256))),
    check (eIsZero (eAnd (eSub eCalldataSize (pushNat first)) (pushNat 255))),
    init, mstore (pushNat src) (pushNat first), mstore (pushNat dst) (pushNat out),
    whileDo (eLt (ld src) eCalldataSize) column,
    eSub (ld dst) (pushNat out), pushNat out, .halt .returnOp]

private def foldRows := foldWith tables column src dst out
private def foldRows8 := foldWith (seqList [tables, merge8]) column8 src8 dst8 out8

def byteProg : EvmProg := {
  fns := #[]
  main := selectorDispatch [("rowFold()", foldRows8)] (revertErr "InvalidRowFold()")
}

def prog : EvmProg := {
  fns := #[]
  main := selectorDispatch [("rowFold()", foldRows)] (revertErr "InvalidRowFold()")
}

#guard match prog.compile with | .ok code => code.size ≤ maxCodeSize | .error _ => false

theorem prog_refines (code : ByteArray) (hComp : prog.compile = .ok code)
    (ctx : Jaune.CallContext) (hCode : ctx.code = code) (s : Jaune.Frame.State)
    (hEmpty : s.machine.stack = []) :
    ExitObsEq (Jaune.Frame.run ⟨0, ctx, s⟩) (prog.eval ctx s) :=
  evmCompile_sound_jaune_exit prog code hComp ctx hCode s hEmpty

theorem byteProg_refines (code : ByteArray) (hComp : byteProg.compile = .ok code)
    (ctx : Jaune.CallContext) (hCode : ctx.code = code) (s : Jaune.Frame.State)
    (hEmpty : s.machine.stack = []) :
    ExitObsEq (Jaune.Frame.run ⟨0, ctx, s⟩) (byteProg.eval ctx s) :=
  evmCompile_sound_jaune_exit byteProg code hComp ctx hCode s hEmpty

#assert_std_axioms prog_refines byteProg_refines

end Dreggference.Evm.RowFold
