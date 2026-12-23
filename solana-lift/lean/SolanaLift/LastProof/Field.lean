-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Asm.Code
import SolanaLift.LastProof.Plan

/-!
# `SolanaLift.LastProof.Field` — `F_p[X]/(X^6 - 31)` as sBPF, `p = 15 · 2^27 + 1`

A remainder is one instruction of the machine, and four products of residues fit a word, so a product of the field is 36 products of
words and 14 remainders. An element is six little-endian words of 32 bits, each below `p`.

A function that finds the proof wrong ends the program with an access of address `reject`, where nothing is.
-/

namespace SolanaLift.LastProof
open Trjitt.Sbpf SolanaLift.Asm

set_option autoImplicit false

def P : Int32 := 2013265921
def ld32 (d s : Reg) (o : Int16) : Insn := .ldx .b4 d s o
def st32 (d : Reg) (o : Int16) (s : Reg) : Insn := .stx .b4 d s o
def modp (d : Reg) : Insn := .alu64Imm .mod d P
def mul (d s : Reg) : Insn := .alu64Reg .mul d s
def sub (d s : Reg) : Insn := .alu64Reg .sub d s

def rejectAt : UInt64 := 0xdead00000000
def reject : Code := .ops [const r0 rejectAt, ld64 r0 r0 0]
/-- Go on only where `c` holds. -/
def require (c : Cond) : Code := .unless c reject

def i16 (n : Nat) : Int16 := Int16.ofNat n

/-! ## The product -/

/-- Where the first factor's words are. -/
def factor : Nat → Reg
  | 0 => r0
  | i + 1 => UInt8.ofNat (4 + i)

/-- Add to `r9` the products of the pairs, a remainder after each four. `fresh`: `r9` holds nothing yet. -/
def addProducts (fresh : Bool) (ps : List (Nat × Nat)) : List Insn := Id.run do
  let mut out : List Insn := []
  let mut first := fresh
  let mut held := 0
  for (i, j) in ps do
    if held == 4 then out := out ++ [modp r9]; held := 0
    if first then out := out ++ [ld32 r9 r3 (i16 (4 * j)), mul r9 (factor i)]
    else out := out ++ [ld32 r2 r3 (i16 (4 * j)), mul r2 (factor i), add r9 r2]
    first := false
    held := held + 1
  return out

/-- `r1 := r2 · r3`, or `r1 := r1 + r2 · r3`. The result may lie over the first factor, not over the second. -/
def productF (plus : Bool) : Code := .ops <|
  (List.range 6).map (fun i => ld32 (factor i) r2 (i16 (4 * i))) ++
  (List.range 6).flatMap fun k =>
    let high := (List.range 6).filterMap fun i => if k + 6 - i < 6 then some (i, k + 6 - i) else none
    let low := (List.range (k + 1)).map fun i => (i, k - i)
    (if high.isEmpty then [] else addProducts true high ++ [modp r9, muli r9 31]) ++
    addProducts high.isEmpty low ++ (if plus then [ld32 r2 r1 (i16 (4 * k)), add r9 r2] else []) ++
    [modp r9, st32 r1 (i16 (4 * k)) r9]

/-- `r1 := r2 + r3`. -/
def addF : Code := .ops <| (List.range 6).flatMap fun i =>
  let o := i16 (4 * i)
  [ld32 r0 r2 o, ld32 r4 r3 o, add r0 r4, modp r0, st32 r1 o r0]

/-- `r1 := r2 - r3`. -/
def subF : Code := .ops <| (List.range 6).flatMap fun i =>
  let o := i16 (4 * i)
  [ld32 r0 r2 o, ld32 r4 r3 o, addi r0 P, sub r0 r4, modp r0, st32 r1 o r0]

/-! ## Sums of products -/

/-- `r1 := Σ row[i] · table[i]` for the `4 r4` words at `r2`, each found below `p`, and the elements at `r3`. -/
def dotBaseF : Code :=
  let v : Nat → Reg := fun i => UInt8.ofNat (5 + i)
  let acc : Nat → Int16 := fun l => -48 + 8 * i16 l
  .seq (.ops ([movi r0 0] ++ (List.range 6).map fun l => st64 fp (acc l) r0)) <|
  .seq (.loop
    (.seq (.all <| (List.range 4).map fun i => .seq [ld32 (v i) r2 (i16 (4 * i))] (require ⟨.lt, v i, .imm P⟩)) <| .ops <|
      ((List.range 6).flatMap fun l =>
        [ld64 r9 fp (acc l)] ++
        ((List.range 4).flatMap fun i => [ld32 r0 r3 (i16 (24 * i + 4 * l)), mul r0 (v i), add r9 r0]) ++
        [modp r9, st64 fp (acc l) r9]) ++
      [addi r2 16, addi r3 96, addi r4 (-1)])
    ⟨.ne, r4, .imm 0⟩) <|
  .ops <| (List.range 6).flatMap fun l => [ld64 r0 fp (acc l), st32 r1 (i16 (4 * l)) r0]

/-- `r1 := Σ row[i] · table[i]` for `r4` elements at `r2` and at `r3`. -/
def dotExtF (mulAddFn : Nat) : Code :=
  .seq (.ops ([mov r6 r2, mov r7 r3, mov r8 r4, mov r9 r1, movi r0 0] ++ (List.range 3).map fun i => st64 r1 (i16 (8 * i)) r0)) <|
  .loop
    (.seq [mov r1 r9, mov r2 r6, mov r3 r7] <| .seq (.call mulAddFn) [addi r6 24, addi r7 24, addi r8 (-1)])
    ⟨.ne, r8, .imm 0⟩

/-- Every word of the `r3` elements at `r2` is below `p`. -/
def canonF : Code :=
  .loop (.seq (.all <| (List.range 6).map fun i => .seq [ld32 r0 r2 (i16 (4 * i))] (require ⟨.lt, r0, .imm P⟩)) [addi r2 24, addi r3 (-1)])
    ⟨.ne, r3, .imm 0⟩

/-- At `r1` the `2^r3` products of the coordinates at `r2`: with `eq`, `Π (x_i ? r_i : 1 - r_i)`; without, `Π (x_i ? r_i : 1)`. -/
def tableF (eq : Bool) (mulFn subFn : Nat) : Code :=
  -- `r6` the entry, `r7` the coordinate, `r8` the bytes made, `r9` the coordinates left
  .seq (.ops [mov r6 r1, mov r7 r2, mov r9 r3, movi r0 1, st64 r6 0 r0, movi r0 0, st64 r6 8 r0, st64 r6 16 r0, movi r8 24]) <|
  .loop
    (.seq [st64 fp (-8) r8, mov r0 r6, add r0 r8, st64 fp (-16) r0] <|
     .seq (.loop
        (.seq [mov r1 r6, add r1 r8, mov r2 r6, mov r3 r7] <| .seq (.call mulFn) <|
         .seq (if eq then .seq [mov r1 r6, mov r2 r6, mov r3 r6, add r3 r8] (.call subFn) else .ops [])
          [addi r6 24, ld64 r0 fp (-16)])
        ⟨.lt, r6, .reg r0⟩)
      [sub r6 r8, add r8 r8, addi r7 24, addi r9 (-1)])
    ⟨.ne, r9, .imm 0⟩

/-- `r1 := Σ coef[i] y^i` for the `r4` elements at `r2` and the word `y = r3`. -/
def hornerBaseF : Code :=
  .seq (.ops ([mov r5 r4, addi r5 (-1), muli r5 24, add r2 r5] ++
    (List.range 6).flatMap fun l => [ld32 r0 r2 (i16 (4 * l)), st32 r1 (i16 (4 * l)) r0])) <|
  .seq [addi r4 (-1)] <|
  .loop (.ops <| [addi r2 (-24)] ++
      ((List.range 6).flatMap fun l => let o := i16 (4 * l)
        [ld32 r0 r1 o, mul r0 r3, ld32 r5 r2 o, add r0 r5, modp r0, st32 r1 o r0]) ++ [addi r4 (-1)])
    ⟨.ne, r4, .imm 0⟩

/-- `r1 := Π_i ((1 - x_i) + y^(2^i) (2 x_i - 1))` for the word `y = r2`: `eq` of the powers of `y` and of `x`. The first `r3` variables
one by one, from the pairs `(1 - x_i, 2 x_i - 1)` at `r4`; the others three at a time, each three a polynomial of degree 7 in the power of `y`
reached, its eight coefficients at `r5` and on, up to address `ends`. -/
def eqPowersF (mulFn : Nat) (ends : UInt64) : Code :=
  let times : Code := .seq [mov r1 r6, mov r2 r6, mov r3 fp, addi r3 (-24)] (.call mulFn)
  .seq (.ops [mov r6 r1, mov r7 r2, mov r8 r3, mov r9 r4, st64 fp (-32) r5, movi r0 1, st64 r1 0 r0, movi r0 0, st64 r1 8 r0, st64 r1 16 r0]) <|
  .seq (.unless ⟨.eq, r8, .imm 0⟩ <| .loop
    (.seq (.ops <| (List.range 6).flatMap fun l => let o := i16 (4 * l)
        [ld32 r0 r9 (o + 24), mul r0 r7, ld32 r1 r9 o, add r0 r1, modp r0, st32 fp (o - 24) r0]) <|
     .seq times [mul r7 r7, modp r7, addi r9 48, addi r8 (-1)])
    ⟨.ne, r8, .imm 0⟩) <|
  .seq [ld64 r9 fp (-32), const r8 ends] <|
  .loop
    (.seq (.ops <| [mov r2 r7, mul r2 r2, modp r2, mov r3 r2, mul r3 r3, modp r3] ++
      (List.range 6).flatMap fun l =>
        let c (d : Reg) (i : Nat) : Insn := ld32 d r9 (i16 (24 * i + 4 * l))
        -- `(c0 + c1 y) + (c2 + c3 y) y^2`, below `2 p^2 + p`
        let four (d t : Reg) (i : Nat) : List Insn :=
          [c d (i + 1), mul d r7, c r5 i, add d r5, c t (i + 3), mul t r7, c r5 (i + 2), add t r5, modp t, mul t r2, add d t]
        four r0 r1 0 ++ four r4 r1 4 ++ [modp r4, mul r4 r3, modp r0, add r0 r4, modp r0, st32 fp (i16 (4 * l) - 24) r0]) <|
     .seq [mov r0 r3, mul r0 r0, modp r0, mov r7 r0, addi r9 192] times)
    ⟨.ne, r9, .reg r8⟩

end SolanaLift.LastProof
