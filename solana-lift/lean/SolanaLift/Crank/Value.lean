-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Crank.Layout
import SolanaLift.Crank.Tables

/-!
# Functions on values

A value of `GF(2^192)` is three words. Its products are `Asm.Tower`'s, whose theorem is `SolanaLift.Asm.prod_runs`. Here is what stands around them: the same with the places of the factors in the heap,
for a `Stm` to call; products that are added up; products by a word of the base field, which is the value with two zeros after it; the two maps of the bases; sums of registers.

In every function `r9` is the start of the heap. In one of the machine's `r7` is the operation that runs and `r8` the end of the program. A call keeps `r6` to `r9`. What a function returns is in `r1`; in `r0` is zero,
or the number of the check that failed, which whoever called it returns too (`callC`).
-/

namespace SolanaLift.Crank
open Trjitt.Sbpf SolanaLift.Asm SolanaLift.Vault Kit

set_option autoImplicit false

def i16 (n : Nat) : Int16 := .ofNat n
def i32 (n : Nat) : Int32 := .ofNat n
/-- The word at `x` of the call's numbers. -/
def ldm (d : Reg) (x : Nat) : Insn := ld64 d r9 (i16 (x - heap))
def stm (x : Nat) (s : Reg) : Insn := st64 r9 (i16 (x - heap)) s
def sub (d s : Reg) : Insn := .alu64Reg .sub d s
def or (d s : Reg) : Insn := .alu64Reg .or d s
def mul (d s : Reg) : Insn := .alu64Reg .mul d s
/-- The end of a function that did what it was to do. -/
def fine : List Insn := [movi r0 0]
/-- Call a function that may refuse. -/
def callC (f : Nat) : Code := .seq (.call f) (.guard ⟨.ne, r0, .imm 0⟩ none)
/-- An address at the end of the frame. -/
def frame (d : Reg) (n : Nat) : List Insn := [mov d fp, addi d (-(i32 n))]

/-- Go on only where the condition holds: anywhere else the function returns with the number. -/
def sure (n : Nat) (c : Cond) : Code := match c.not? with
  | some d => .guard d (some (refusal n))
  | none => .unless c (.ret (some (refusal n)))

/-- `d := a + b`, `d := d + a` and `d := a`, of values at addresses; `t` and `u` are free. -/
def xor3 (d a b t u : Reg) : List Insn := [0, 8, 16].flatMap fun i => [ld64 t a i, ld64 u b i, xor t u, st64 d i t]
def acc3 (d a t u : Reg) : List Insn := xor3 d d a t u
def mov3 (d a t : Reg) : List Insn := [0, 8, 16].flatMap fun i => [ld64 t a i, st64 d i t]
def nil3 (d t : Reg) : List Insn := movi t 0 :: [0, 8, 16].map fun i => st64 d i t

/-! ## Products -/

def cookF : Code := Tower.cook
def mulF : Code := Tower.mul
def prodF : Code := Tower.prod fCook fMul

/-- `prodAcc`: to the value at `r3` is added the product of those at `r1` and `r2`. -/
def prodAccF : Code := .all [.ops ([mov r6 r3] ++ frame r3 24), .call fProd, .ops (frame r3 24 ++ acc3 r6 r3 r0 r1)]

def args : List Insn := [const r4 (.ofNat pA), ld64 r1 r4 0, ld64 r2 r4 8, ld64 r3 r4 24]
def mulMF : Code := .all [args, .call fProd, fine]
def mulAccMF : Code := .all [args, .call fProdAcc, fine]
/-- The word at `pS` as a value, the second factor. -/
def scaled (f : Nat) : Code := .seq (.ops <| [const r4 (.ofNat pA), ld64 r1 r4 0, ld64 r0 r4 16, ld64 r3 r4 24] ++ frame r2 24 ++ [st64 r2 0 r0, movi r0 0, st64 r2 8 r0, st64 r2 16 r0]) (.seq (.call f) fine)
def scaleMF : Code := scaled fProd
def scaleAccMF : Code := scaled fProdAcc
def squareMF : Code := .seq [const r4 (.ofNat pA), ld64 r1 r4 0, mov r2 r1, ld64 r3 r4 24] (.seq (.call fProd) fine)
/-- The value at `pA` prepared as the factor of many products, at `cooked`. -/
def cookMF : Code := .seq [const r4 (.ofNat pA), ld64 r1 r4 0, const r2 (.ofNat cooked)] (.seq (.call fCook) fine)

/-! ## The bases -/

/-- `d := ` the image of `x` under the map whose tables are at `b`; `t` is free. -/
def mapped (d x b t : Reg) : List Insn :=
  [mov t x, lsh t 3, andi t 0x7f8, add t b, ld64 d t 0] ++
  (List.range 7).flatMap fun i => [mov t x, rsh t (i32 (8 * i + 5)), andi t 0x7f8, add t b, ld64 t t (i16 (2048 * (i + 1))), xor d t]

def map3 (table : Nat) : Code := .ops <| [const r4 (.ofNat pA), ld64 r1 r4 0, ld64 r3 r4 24, const r2 (.ofNat table)] ++
  [0, 8, 16].flatMap fun i => ld64 r5 r1 i :: mapped r0 r5 r2 r4 ++ [st64 r3 i r0] ++ if i = 16 then fine else []
def toMF : Code := map3 toTower
def fromMF : Code := map3 fromTower
def toWF : Code := .ops <| [const r1 (.ofNat twI), ld64 r5 r1 0, const r2 (.ofNat toTower)] ++ mapped r0 r5 r2 r4 ++ [st64 r1 8 r0] ++ fine

/-! ## Operands and registers -/

/-- `d` is an operand's unit: where its value is, `t` free. A register's place, or a constant's. -/
def operand (d t : Reg) : Code := .all [
  .unless ⟨.lt, d, .imm (i32 constFrom)⟩ (.all [.ops [addi d (-(i32 constFrom)), ldm t mNconsts], sure 760 ⟨.lt, d, .reg t⟩, .ops [muli d 24, ldm t mConsts, add d t]]),
  .unless ⟨.ge, d, .imm (i32 constFrom)⟩ (.all [.ops [ldm t mNregs], sure 761 ⟨.lt, d, .reg t⟩, .ops [muli d 24, ldm t mRegs, add d t]])]

/-- Unit `i` of the operation, and the operand that it is. -/
def unit (d : Reg) (i : Nat) : Insn := ld16 d r7 (i16 (2 * i))
def opnd (d t : Reg) (i : Nat) : Code := .seq [unit d i] (operand d t)

/-- `d` is a register's unit, or none: where a value goes; for none, to `nil_`. -/
def target (d t : Reg) : Code := .all [
  .ops [ldm t mNregs], .unless ⟨.ge, d, .reg t⟩ [muli d 24, ldm t mRegs, add d t],
  .unless ⟨.gt, d, .imm (i32 none_)⟩ (.seq (sure 762 ⟨.eq, d, .imm (i32 none_)⟩) [const d (.ofNat nil_)])]

/-- What went to `d` is zero, if `d` is `nil_`. -/
def zeroed (d : Reg) : Code := .seq [const r0 (.ofNat nil_)] <| .unless ⟨.ne, d, .reg r0⟩ (.seq [ld64 r0 d 0, ld64 r1 d 8, or r0 r1, ld64 r1 d 16, or r0 r1] (sure 763 ⟨.eq, r0, .imm 0⟩))

/-- `r0 := ` where the registers `r .. r + n` are: `r` in `d`, `n` in `n`. -/
def rowC (d n t : Reg) : Code := .all [.ops [mov t d, add t n, ldm r0 mNregs], sure 764 ⟨.le, t, .reg r0⟩, .ops [muli d 24, ldm t mRegs, add d t]]

/-- The operation is `n` units long, all before the program's end, and it is done: `r1` is the next. -/
def nextC (n : Nat) : Code := .seq [mov r1 r7, addi r1 (i32 (2 * n))] (sure 765 ⟨.le, r1, .reg r8⟩)
/-- The first `n` units are there. -/
def unitsC (n : Nat) : Code := nextC n

/-- `r1` is zero, and `body` is done and leaves the next operation in it, if the units suffice for `n`. -/
def takeC (n : Src) (body : Code) : Code :=
  .seq [ldm r0 mLeft, movi r1 0] <| .unless ⟨.lt, r0, n⟩ <| .seq (.ops [match n with | .reg r => sub r0 r | .imm i => addi r0 (-i), stm mLeft r0]) body

/-- `total`: the sum of the operands from `r1` up to `r2`, in `r3`, `r4` and `r5`. -/
def totalF : Code :=
  .seq (.seq [movi r3 0, movi r4 0, movi r5 0, ldm r6 mNregs, ldm r7 mRegs] <| .unless ⟨.eq, r1, .reg r2⟩ <| .loop (.all [
    .ops [ld16 r0 r1 0],
    .unless ⟨.lt, r0, .imm (i32 constFrom)⟩ (.all [.ops [addi r0 (-(i32 constFrom)), ldm r8 mNconsts], sure 766 ⟨.lt, r0, .reg r8⟩, .ops [muli r0 24, ldm r8 mConsts, add r0 r8]]),
    .unless ⟨.ge, r0, .imm (i32 constFrom)⟩ (.seq (sure 767 ⟨.lt, r0, .reg r6⟩) [muli r0 24, add r0 r7]),
    .ops [ld64 r8 r0 0, xor r3 r8, ld64 r8 r0 8, xor r4 r8, ld64 r8 r0 16, xor r5 r8, addi r1 2]]) ⟨.ne, r1, .reg r2⟩) fine
def st3 (d : Reg) (at' : Int16) : List Insn := [st64 d at' r3, st64 d (at' + 8) r4, st64 d (at' + 16) r5]

/-- `oP := ` where the operand `oU` is. -/
def opndMF : Code := .all [.ops [ldm r2 oU], operand r2 r3, .ops [stm oP r2], fine]

/-- `bN := ` how many bits the word `bW`, below `2^32`, has up to its highest. -/
def bitsF : Code := .all [
  .ops [ldm r1 bW, movi r2 0],
  .all <| [16, 8, 4, 2, 1].map fun n => .unless ⟨.lt, r1, .imm (i32 (2 ^ n))⟩ [rsh r1 (i32 n), addi r2 (i32 n)],
  .ops [add r2 r1, stm bN r2], fine]

/-- The value at `saD` is the sum of the values of those after `saX` that the `saN` units at `saL` number. All are before the end of the registers. -/
def sumAtF : Code := .all [
  .ops [ldm r1 saL, ldm r2 saN, ldm r7 saX, ldm r6 mFrob, addi r6 (-24), lsh r2 1, add r2 r1, movi r3 0, movi r4 0, movi r5 0],
  .unless ⟨.eq, r1, .reg r2⟩ <| .loop (.all [.ops [ld16 r0 r1 0, muli r0 24, add r0 r7], sure 768 ⟨.le, r0, .reg r6⟩,
    .ops [ld64 r8 r0 0, xor r3 r8, ld64 r8 r0 8, xor r4 r8, ld64 r8 r0 16, xor r5 r8, addi r1 2]]) ⟨.ne, r1, .reg r2⟩,
  .ops (ldm r1 saD :: st3 r1 0), fine]

/-- The value at `saD` is the sum of those from `saX` on whose bit of the word `saL` is set. -/
def bitSumF : Code := .all [
  .ops [ldm r1 saL, ldm r2 saX, movi r3 0, movi r4 0, movi r5 0],
  .unless ⟨.eq, r1, .imm 0⟩ <| .loop (.all [.ops [mov r0 r1, andi r0 1],
    .unless ⟨.eq, r0, .imm 0⟩ [ld64 r0 r2 0, xor r3 r0, ld64 r0 r2 8, xor r4 r0, ld64 r0 r2 16, xor r5 r0], .ops [rsh r1 1, addi r2 24]]) ⟨.ne, r1, .imm 0⟩,
  .ops (ldm r1 saD :: st3 r1 0), fine]

/-- `read`: the `r3` values of the words from `r1` on, into the registers from `r2` on, if that fits: `r1` says so. -/
def readF : Code := .seq (
  .seq [mov r5 r3, muli r5 (i32 pLoad), addi r5 (i32 pRead), mov r6 r1] <| takeC (.reg r5) <| .all [
    rowC r2 r3 r4, .ops [mov r7 r2, mov r8 r3, const r2 (.ofNat toTower)],
    .unless ⟨.eq, r8, .imm 0⟩ <| .loop (.ops <| ([0, 8, 16].flatMap fun i => ld64 r5 r6 i :: mapped r0 r5 r2 r4 ++ [st64 r7 i r0]) ++ [addi r6 24, addi r7 24, addi r8 (-1)]) ⟨.ne, r8, .imm 0⟩,
    .ops [movi r1 1]]) fine

def sysMemmove : UInt32 := 0x434371f8

/-- `lay`: the values of the `r2` runs `x count` at `r1`, of registers or a constant, `r4` in all, into the registers from `r3` on. -/
def layF : Code := .seq (
  .seq (rowC r3 r4 r5) <| .seq [mov r6 r1, mov r7 r3, mov r8 r2] <| .unless ⟨.eq, r8, .imm 0⟩ <| .loop (.all [
    .ops [ld16 r2 r6 0, ld16 r3 r6 2],
    .unless ⟨.lt, r2, .imm (i32 constFrom)⟩ (sure 769 ⟨.eq, r3, .imm 1⟩),
    .unless ⟨.ge, r2, .imm (i32 constFrom)⟩ (.all [.ops [mov r4 r2, add r4 r3, ldm r0 mNregs], sure 770 ⟨.le, r4, .reg r0⟩]),
    -- A run of none may be at the registers' end.
    .unless ⟨.eq, r3, .imm 0⟩ (.all [operand r2 r4, .ops [mov r1 r7, muli r3 24, add r7 r3, .callSyscall sysMemmove]]),
    .ops [addi r6 4, addi r8 (-1)]]) ⟨.ne, r8, .imm 0⟩) fine

/-! ## The words that a proof has -/

/-- `bN := ` how many pieces are marked, in order from the first, of the marks at `bW`. -/
def marksF : Code :=
  .seq [ldm r1 bW, movi r2 0, movi r3 0] <| .seq (.loop (.all [
      -- `r4` a word of marks, `r5` how many of its lowest are set.
      .ops [ld64 r4 r1 0, movi r5 0],
      .unless ⟨.ne, r4, .imm (-1)⟩ [movi r5 64],
      .unless ⟨.eq, r5, .imm 64⟩ (.all <| [32, 16, 8, 4, 2, 1].map fun n =>
        .seq [mov r0 r4, lsh r0 (i32 (64 - n)), .alu64Imm .arsh r0 (i32 (64 - n))] (.unless ⟨.ne, r0, .imm (-1)⟩ [rsh r4 (i32 n), addi r5 (i32 n)])),
      .ops [add r2 r5, addi r1 8, addi r3 1, mov r0 r3],
      .unless ⟨.eq, r5, .imm 64⟩ [movi r0 8]]) ⟨.lt, r0, .imm 8⟩)
    ([stm bN r2] ++ fine)

/-- Bit `u` of word `k` for bit `k` of word `u`, of the 64 words at `lanes64`. -/
def transposeF : Code :=
  let mask (j : Nat) : UInt64 := .ofNat ((List.range 64).foldl (fun s b => if b / j % 2 = 0 then s + 2 ^ b else s) 0)
  .ops <| const r1 (.ofNat lanes64) :: [32, 16, 8, 4, 2, 1].flatMap fun j => const r2 (mask j) ::
    ((List.range 64).filter fun i => i / j % 2 = 0).flatMap fun i =>
      [ld64 r3 r1 (i16 (8 * i)), ld64 r4 r1 (i16 (8 * (i + j))), mov r5 r3, rsh r5 (i32 j), xor r5 r4, and r5 r2, xor r4 r5, st64 r1 (i16 (8 * (i + j))) r4,
       lsh r5 (i32 j), xor r3 r5, st64 r1 (i16 (8 * i)) r3] ++ if j = 1 ∧ i = 62 then fine else []

end SolanaLift.Crank
