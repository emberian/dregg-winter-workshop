-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Asm.Code

/-!
# Products of `GF(2^192)` in the tower basis, as sBPF

The field is `T_6[Y] / (Y^3 + Y + 1)` over the binary tower `T_6 = GF(2^64)` of `dsig-solana-wire`'s `field.rs`,
whose limbs are four elements of `T_4 = GF(2^16)`. A product of `T_4` is a sum of logarithms and a read.

The read-only data is two tables: at `0` the logarithms (`log 0 = 0`, `log 1 = 65535`), at `expAt` the powers of the
generator, for two periods and the constant multiples below.

**The fixed factor** is prepared once (`cook`): of its five values (at the points of `GF(4)` and at infinity) the twenty
limbs, each as `expAt + 2 log a`. For a zero limb it is instead `zeros`, an address in the part of the stack that no
frame of this program reaches and that the runtime hands over zeroed: whatever is added to it, zero is read.

**The other factor** is read limb by limb, and a zero limb is passed over. Each of the sixteen products of limbs of a
`T_6` product is added, through reads at constant offsets, to the limbs of the result it goes to (`goes`).

That `mul`, `cook` and `prod` leave the field's product is `SolanaLift.Asm.Product`, `Prod` and `Machine`; that the
bytes of `tables` are the tables those theorems ask for is tested where the program is written (`TableCheck`).
-/

namespace SolanaLift.Asm.Tower
open Trjitt.Sbpf SolanaLift.Asm

set_option autoImplicit false

/-! ## The tables -/

def mulT : Nat → Nat → Nat → Nat
  | 0, a, b => a &&& b &&& 1
  | k + 1, a, b =>
    let n := 2 ^ k
    let a0 := a % 2 ^ n
    let a1 := a / 2 ^ n
    let b0 := b % 2 ^ n
    let b1 := b / 2 ^ n
    let p0 := mulT k a0 b0
    let p1 := mulT k a1 b1
    let pm := mulT k (a0 ^^^ a1) (b0 ^^^ b1)
    let x := if k = 0 then 1 else 2 ^ (2 ^ (k - 1))
    (p0 ^^^ p1) ||| ((pm ^^^ p0 ^^^ p1 ^^^ mulT k p1 x) <<< n)

def expAt : Nat := 131072

/-- A generator of `T_4`'s multiplicative group for which the logarithms of `X_3` and of `1 + X_3^2` are both small, so
that a product times either is read at a constant offset from the product. -/
def gen : Nat := 24541
def logX3 : Nat := 4080
def logX3sq1 : Nat := 225
/-- Two periods, from `gen^0` to the sum of two logarithms, and the multiples by `X_3`. -/
def expLen : Nat := 131071 + logX3

/-- The bytes of the two tables. -/
def tables : ByteArray := Id.run do
  -- `x gen` is linear in `x`: by the two bytes of `x`.
  let col := (Array.range 16).map fun i => mulT 4 (2 ^ i) gen
  let byte (at_ : Nat) := (Array.range 256).map fun b =>
    (List.range 8).foldl (fun s i => if b.testBit i then s ^^^ col[at_ + i]! else s) 0
  let (lo, hi) := (byte 0, byte 8)
  let mut out := ByteArray.mk (Array.replicate (expAt + 2 * expLen + 2) 0)
  let mut x := 1
  for i in [0:expLen] do
    out := out.set! (expAt + 2 * i) (UInt8.ofNat (x % 256)) |>.set! (expAt + 2 * i + 1) (UInt8.ofNat (x / 256))
    if 0 < i ∧ i ≤ 65535 then
      out := out.set! (2 * x) (UInt8.ofNat (i % 256)) |>.set! (2 * x + 1) (UInt8.ofNat (i / 256))
    x := lo[x % 256]! ^^^ hi[x / 256]!
  return out

/-- Zero bytes: the stack from here to its end is past the frames of thirty calls. -/
def zeros : Nat := 0x20001E000

/-! ## The product -/

/-- `X_0` times each limb of `x`, into `x` and `lo` whose sum it is; `m` is left the mask. -/
def timesX0 (x lo m : Reg) : List Insn :=
  [const m 0x5555555555555555, mov lo x, and lo m, rsh x 1, and x m, xor lo x, lsh lo 1]

/-- The five values of the element at `src`: the first and the last are its first and last words, and the others go to
the frame, at `fp + at_`, `+ 8` and `+ 16`. Uses `r0` and `r4` to `r7`. -/
def forms (src : Reg) (at_ : Int16) : List Insn :=
  [ld64 r4 src 0, ld64 r5 src 8, ld64 r6 src 16,
   xor r5 r6, mov r7 r4, xor r7 r5, st64 fp at_ r7,
   xor r4 r6, mov r0 r5] ++ timesX0 r0 r7 r6 ++
  [xor r4 r7, xor r4 r0, st64 fp (at_ + 8) r4, xor r4 r5, st64 fp (at_ + 16) r4]

/-- Where value `k` of the element at `src` is once `forms src at_` has run. -/
def formAt (src : Reg) (at_ : Int16) (k : Nat) : Reg × Int16 :=
  match k with
  | 0 => (src, 0)
  | 4 => (src, 16)
  | k + 1 => (fp, at_ + 8 * Int16.ofNat k)

/-- The limb at `b + o`, prepared, to `r2 + to`. -/
def cookLimb (b : Reg) (o to : Int16) : Code :=
  .seq [ld16 r0 b o, lsh r0 1, ld16 r0 r0 0] <|
  .seq (.unless ⟨.ne, r0, .imm 0⟩ [const r0 (UInt64.ofNat ((zeros - expAt) / 2))])
    [lsh r0 1, addi r0 (Int32.ofNat expAt), st64 r2 to r0]

/-- `cook`: the element at `r1`, prepared as a fixed factor in the 160 bytes at `r2`. -/
def cook : Code :=
  .seq (forms r1 (-24)) <| .all <| (List.range 5).flatMap fun k => (List.range 4).map fun i =>
    let (b, o) := formAt r1 (-24) k
    cookLimb b (o + 2 * Int16.ofNat i) (Int16.ofNat (32 * k + 8 * i))

/-- What a product of limb `i` and limb `j` adds to a product of `T_6`: by the logarithm of a constant, the limbs that
the product times the constant goes to. -/
def goes : Nat → Nat → List (Nat × List Nat)
  | 0, 0 => [(0, [0])]
  | 1, 1 => [(0, [0]), (logX3, [1])]
  | 0, 1 | 1, 0 => [(0, [1])]
  | 2, 2 => [(0, [0, 3])]
  | 3, 3 => [(0, [0]), (logX3, [1, 2]), (logX3sq1, [3])]
  | 2, 3 | 3, 2 => [(0, [1, 2]), (logX3, [3])]
  | 0, 2 | 2, 0 => [(0, [2])]
  | 1, 3 | 3, 1 => [(0, [2]), (logX3, [3])]
  | _, _ => [(0, [3])]

/-- The register of limb `l` of the sum. -/
def limb (l : Nat) : Reg := UInt8.ofNat (4 + l)

/-- The power at `r8`, times constants, into the limbs. The last read may overwrite the address. -/
def spread : List (Nat × List Nat) → List Insn
  | [] => []
  | (c, ls) :: rest =>
    let t := if rest.isEmpty then r8 else r9
    ld16 t r8 (Int16.ofNat (2 * c)) :: ls.map (fun l => xor (limb l) t) ++ spread rest

/-- Add to the limbs in `r4` to `r7` the product of value `k` of the prepared factor at `r1` and the limb at
`src + o`, which is limb `j` of its word. -/
def mulLimb (k j : Nat) (src : Reg) (o : Int16) : Code :=
  .seq [ld16 r0 src o] <|
  .unless ⟨.eq, r0, .imm 0⟩ <| .ops <|
    [lsh r0 1, ld16 r0 r0 0, lsh r0 1] ++
    (List.range 4).flatMap fun i =>
      [ld64 r8 r1 (Int16.ofNat (32 * k + 8 * i)), add r8 r0] ++ spread (goes i j)

/-- Add to the limbs in `r4` to `r7` the product of value `k` of the prepared factor at `r1` and the four limbs at
`src + o`. -/
def mulForm (k : Nat) (src : Reg) (o : Int16) : Code :=
  .all <| (List.range 4).map fun j => mulLimb k j src (o + 2 * Int16.ofNat j)

/-- The four limbs as a word, in `d`. -/
def pack (d : Reg) : List Insn :=
  (if d = r7 then [] else [mov d r7]) ++ [lsh d 16, xor d r6, lsh d 16, xor d r5, lsh d 16, xor d r4]

/-- Add to the sums the product at value `k < 4`, and put the sums so far, as a word, in the frame. -/
def mulStage (k : Nat) : Code :=
  let (b, o) := formAt r2 (-24) k
  .seq (mulForm k b o) (.ops (pack r9 ++ [st64 fp (-56 + 8 * Int16.ofNat k) r9]))

/-- The result, to `r3`, from the sums of the first, of the first two, and so on, of the five products: the last sum
is in `r4` to `r7`, the others in the frame. -/
def mulEnd : List Insn :=
  pack r7 ++
  [ld64 r0 fp (-56), ld64 r6 fp (-48), ld64 r5 fp (-40), ld64 r4 fp (-32),
   mov r8 r4, xor r8 r0, st64 r3 0 r8,
   xor r4 r6, xor r5 r6, xor r5 r0] ++ [mov r0 r4] ++ timesX0 r0 r9 r8 ++
  [xor r5 r0, xor r5 r9, xor r4 r5, st64 r3 8 r4, xor r5 r7, st64 r3 16 r5]

/-- `mul`: the product of the factor prepared at `r1` and the element at `r2`, to `r3`. The five products are summed as
they come: the frame has the sums of the first, of the first two, and so on, of which the result is the same sums. -/
def mul : Code :=
  .seq (forms r2 (-24)) <| .seq [movi r4 0, movi r5 0, movi r6 0, movi r7 0] <|
  .seq (.all <| (List.range 4).map mulStage) <|
  .seq (mulForm 4 r2 16) <| .ops mulEnd

/-- `prod`: the product of the elements at `r1` and `r2`, to `r3`. The first is prepared in this frame. -/
def prod (cookFn mulFn : Nat) : Code :=
  .seq [mov r8 r2, mov r2 fp, addi r2 (-160)] <| .seq (.call cookFn) <| .seq [mov r1 r2, mov r2 r8] (.call mulFn)

/-! ## The table of `eq(x, .)` -/

/-- `eqTable`: at `r1` the `2^n` values of `prod (1 + x_i + b_i)`, by the bits of the index, for the `n > 0` elements
at `r2`, `n` in `r3`. Each coordinate is prepared once and doubles the table: the value `v` at `i` becomes `v + x v`,
and `x v` is that at `i + 2^k`.

Its theorem is owed: that the value at `i` is the product, over the coordinates, of `x_k` where bit `k` of `i` is set
and of `1 + x_k` where it is not. `cook_exec` and `mul_exec` say which bytes they change, which is what its two loops
need of them. -/
def eqTable (cookFn mulFn : Nat) : Code :=
  -- `r6` the table, `r7` the coordinate, `r8` the bytes made, `r9` the coordinates left
  .seq [mov r6 r1, mov r7 r2, mov r9 r3,
        movi r0 1, st64 r6 0 r0, movi r0 0, st64 r6 8 r0, st64 r6 16 r0, movi r8 24] <|
  .loop (.seq [mov r1 r7, mov r2 fp, addi r2 (-160)] <| .seq (.call cookFn) <|
         .seq [st64 fp (-168) r7, st64 fp (-176) r9, mov r7 r6, add r7 r8, mov r9 r7] <|
         -- `r6` a value of the lower half, `r7` its place in the upper, `r9` the end of the lower
         .seq (.loop (.seq [mov r1 fp, addi r1 (-160), mov r2 r6, mov r3 r7] <| .seq (.call mulFn) <| .ops
           ((List.range 3).flatMap (fun i => let o := 8 * Int16.ofNat i
              [ld64 r0 r6 o, ld64 r1 r7 o, xor r0 r1, st64 r6 o r0]) ++ [addi r6 24, addi r7 24]))
           ⟨.lt, r6, .reg r9⟩) <| .ops
         [.alu64Reg .sub r6 r8, add r8 r8, ld64 r7 fp (-168), ld64 r9 fp (-176), addi r7 24, addi r9 (-1)])
    ⟨.ne, r9, .imm 0⟩

/-! ## A program that runs them, to be measured

`bench` is how the functions above are timed beside a compiled program; nothing is proved of it. -/

/-- The account's data in the serialized input of an instruction with one account. -/
def dataAt : Int32 := 0x60

/-- The first word of the account's data is what to do, the second how often or how large; from `+ 64` on are the
operands. 0: nothing. 1: prepare `x` (`+ 64`). 2: `y` (`+ 88`) becomes `x y`, `n` times, `x` prepared once.
3: the table at `+ 1024` of the `n` coordinates from `+ 64` on. 4: `y` becomes `x y`, `n` times, by `prod`. -/
def bench : Code :=
  let when_ (k : Int32) (b : Code) : Code := .unless ⟨.ne, r7, .imm k⟩ b
  let args : List Insn := [mov r1 r6, addi r1 64, mov r2 fp, addi r2 (-160)]
  let mulArgs : List Insn := [mov r1 fp, addi r1 (-160), mov r2 r6, addi r2 88, mov r3 r2]
  .all
  [ .ops [mov r6 r1, addi r6 dataAt, ld64 r7 r6 0, ld64 r8 r6 8],
    when_ 1 (.loop (.seq args (.seq (.call 1) [addi r8 (-1)])) ⟨.ne, r8, .imm 0⟩),
    when_ 2 (.seq args <| .seq (.call 1) <|
      .loop (.seq mulArgs (.seq (.call 2) [addi r8 (-1)])) ⟨.ne, r8, .imm 0⟩),
    when_ 3 (.seq [mov r1 r6, addi r1 1024, mov r2 r6, addi r2 64, mov r3 r8] (.call 3)),
    when_ 4 (.loop (.seq [mov r1 r6, addi r1 64, mov r2 r6, addi r2 88, mov r3 r2] (.seq (.call 4) [addi r8 (-1)]))
      ⟨.ne, r8, .imm 0⟩),
    .ops [movi r0 0] ]

def functions : List Code := [bench, cook, mul, eqTable 1 2, prod 1 2]

end SolanaLift.Asm.Tower
