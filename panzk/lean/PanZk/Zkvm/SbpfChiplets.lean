-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SbpfZkExec

/-!
# `PanZk.Zkvm.SbpfChiplets`: sBPF execution as one region per opcode family

Every static code slot is decoded once, into a cell `(d, imm)` of a decoded table (`R_9`), against
a 256-row public opcode table computed by `ctlOf` (`R_10`). An executed instruction is one lane of
its family's region: it holds the decoded words of its own slot, computes that family's result,
reads the cell of the next slot and calls the region that cell names. No region dispatches on an
opcode, and no lane pays for another family.

A machine state is `arg0` (the cell of the current slot), `arg1` (compute units consumed in the low
half, instructions executed in the high half) and
sixteen carried words: `r0..r10`, the top call frame, the next RAM record, the configuration cell,
and the slot's `d` and `imm`. A lane is committed at a power-of-two stride, so the families are
written to fit 128 words.

`d`: bit 0 a family flag, bits 1..5 the region, 6..9 and 10..13 the indices of the operands `A`
and `B` (index 11 reads `imm`), 14..31 family flags, 32..63 the successor's cell, a branch or call
target's cell, or the signed offset of a memory access.
-/

namespace PanZk.Zkvm.SbpfChiplets

open PanZk.Zkvm.WordCompile
open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SbpfZkExec

set_option autoImplicit false

/-! ## 1. Region numbers and the opcode table -/

def rAlu : Nat := 1
def rShift : Nat := 2
def rCall : Nat := 3
def rMul : Nat := 4
def rMem : Nat := 5
def rDict : Nat := 6
def rCodeHash : Nat := 7
def rBranch : Nat := 8
def rDecode : Nat := 9
def rOpTab : Nat := 10
def rDiv : Nat := 11
def rEndian : Nat := 12
def rMemSplit : Nat := 13
def rRodata : Nat := 14
/-- The first of the syscall regions, `PanZk.Zkvm.SbpfSyscalls`. -/
def rSys : Nat := 15
/-- No region has this number, so a slot decoded to it cannot be executed. -/
def rNone : Nat := 31

/-- The bit `k` of a control word. -/
def b (k : Nat) : Nat := 2 ^ k

/- Decoder fields of a control word (positions `d` fills with something else). -/
def aSrc := b 6        -- operand A is the source register (default: destination)
def aImm := b 7        -- operand A is `imm`
def bSrc := b 8        -- operand B is the source register
def bImm := b 9        -- operand B is `imm` (default: destination)
def iZext := b 32      -- `imm` zero-extended (default: sign-extended)
def iHigh := b 33      -- `imm << 32`
def iLddw := b 34      -- low half here, high half in the next slot
def iZero := b 35
def wDst := b 36       -- writes the destination, which must not be `r10`
def wBump := b 37      -- `r10` allowed when `imm` is a multiple of 64
def needNext := b 38   -- the fall-through slot must exist
def jOff := b 39       -- `d`'s high half is the cell `pc + 1 + off`
def jImm := b 40       -- `d`'s high half is the cell `pc + 1 + imm`
def hOff := b 41       -- `d`'s high half is the signed offset
def srcOne := b 42     -- a call: the source field must be `1`
def srcSys := b 45     -- ... or any other value but `0` too makes it a syscall (v0..v2)
def aImmReg := b 43    -- operand A is the register `imm` names (`CALLX`, v0 and v1)
def aBelow10 := b 44   -- operand A must not be `r10`

/- Family flags. -/
def aluInvA := b 14
def aluInvB := b 15
def aluS0 := b 16
def aluS1 := b 17
def aluLogic := b 18
def alu32 := b 19
def aluSext := b 20

inductive Alu where
  | add | sub | rsub | and | or | xor | mov

def Alu.flags : Alu → Nat
  | .add => 0
  | .sub => aluInvA
  | .rsub => aluInvB
  | .and => aluLogic
  | .or => aluLogic + aluS0
  | .xor => aluLogic + aluS1
  | .mov => aluLogic + aluS1 + aluS0

def reg (r : Nat) : Nat := 2 * r

/-- An ALU row: `isReg` picks operand B, `is32` and `sext` the extension of the result. -/
def alu (op : Alu) (isReg is32 sext : Bool) (imm : Nat := 0) : Nat :=
  reg rAlu + op.flags + (if isReg then bSrc else bImm) + (if is32 then alu32 else 0) +
    (if is32 && sext then aluSext else 0) + imm + wDst + needNext

/- Branch flags: `f0` compares signed. -/
def br32 := b 14
def brSet := b 15
def brLt := b 16
def brNeg := b 17

/-- A conditional branch by its condition nibble. `a > b` is `b < a`: the operands change places. -/
def jcc (hi : Nat) (isReg is32 : Bool) : Nat :=
  let rhs := if isReg then bSrc else bImm
  let rhsA := if isReg then aSrc else aImm
  let base := reg rBranch + (if is32 then br32 else 0) + needNext + jOff
  match hi with
  | 0x1 => base + rhs                          -- a = b
  | 0x5 => base + rhs + brNeg                  -- a ≠ b
  | 0x4 => base + rhs + brSet + brNeg          -- a & b ≠ 0
  | 0xa => base + rhs + brLt                   -- a < b
  | 0x3 => base + rhs + brLt + brNeg           -- a ≥ b
  | 0x2 => base + rhsA + brLt                  -- b < a
  | 0xb => base + rhsA + brLt + brNeg          -- a ≤ b
  | 0xc => base + rhs + brLt + 1
  | 0x7 => base + rhs + brLt + brNeg + 1
  | 0x6 => base + rhsA + brLt + 1
  | 0xd => base + rhsA + brLt + brNeg + 1
  | _ => reg rNone

/- Shift flags. -/
def shLeft := b 14
def sh32 := b 15
def shArith := b 16

def shift (left arith isReg is32 : Bool) : Nat :=
  reg rShift + (if left then shLeft else 0) + (if arith then shArith else 0) +
    (if is32 then sh32 else 0) + (if isReg then bSrc else bImm) + wDst + needNext

/- Multiply and divide flags. -/
def md32 := b 14       -- operands are their low halves
def mdSigned := b 15
def mdOut32 := b 16    -- the result is its low half
def mdSext := b 17     -- ... sign-extended
def mdHigh := b 18     -- the high half of the product; the remainder of a division

def mul (isReg : Bool) (f : Nat) : Nat := reg rMul + f + (if isReg then bSrc else bImm) + wDst + needNext
def div (isReg : Bool) (f : Nat) : Nat := reg rDiv + f + (if isReg then bSrc else bImm) + wDst + needNext

/- Memory flags: bits 14..16 are the width less one, the masks of its alignment. -/
def meStore := b 17

def widthBits (w : Nat) : Nat := b 14 * (w - 1)
/-- A load: `A` is the base, `B` the destination's old value. -/
def ldx (w : Nat) : Nat := reg rMem + widthBits w + aSrc + hOff + wDst + needNext
def stx (w : Nat) : Nat := reg rMem + widthBits w + meStore + bSrc + hOff + needNext
def stImm (w : Nat) : Nat := reg rMem + widthBits w + meStore + bImm + hOff + needNext

/- Call flags. -/
def caExit := b 14
def caReg := b 15

/-- The control word of opcode `opc` in version `ver`, zero-region when the version has no such
instruction (`Trjitt.Sbpf.decodeSlots`, with the arithmetic of `evalAlu64` and `evalAlu32`). -/
def ctlOf (ver opc : Nat) : Nat :=
  let v2 := ver == 2
  let v3 := ver == 3
  let isReg := opc / 8 % 2 == 1
  let hi := opc / 16
  let bad := reg rNone
  match opc % 8 with
  | 4 | 7 =>
    let is32 := opc % 8 == 4
    if v2 && opc == 0x2c then ldx 1 else if v2 && opc == 0x3c then ldx 2
    else if v2 && opc == 0x8c then ldx 4 else if v2 && opc == 0x9c then ldx 8
    else if v2 && opc == 0x27 then stImm 1 else if v2 && opc == 0x37 then stImm 2
    else if v2 && opc == 0x87 then stImm 4 else if v2 && opc == 0x97 then stImm 8
    else if v2 && opc == 0x2f then stx 1 else if v2 && opc == 0x3f then stx 2
    else if v2 && opc == 0x8f then stx 4 else if v2 && opc == 0x9f then stx 8
    else match hi with
    | 0x0 =>
      if opc == 0x07 && (ver == 1 || v2) then alu .add false false false + wBump
      else alu .add isReg is32 (!v2)
    | 0x1 => alu (if v2 && !isReg then .rsub else .sub) isReg is32 (!v2)
    | 0x2 => if v2 then bad else mul isReg (if is32 then md32 + mdOut32 + mdSext else 0)
    | 0x3 => if v2 then bad else div isReg (if is32 then md32 + mdOut32 else 0)
    | 0x9 => if v2 then bad else div isReg (mdHigh + if is32 then md32 + mdOut32 else 0)
    | 0x4 => alu .or isReg is32 false
    | 0x5 => alu .and isReg is32 false
    | 0x6 => shift true false isReg is32
    | 0x7 => shift false false isReg is32
    | 0x8 => if v2 || isReg then bad else alu .rsub false is32 false iZero
    | 0xa => alu .xor isReg is32 false
    | 0xb => alu .mov isReg is32 (v2 && isReg)
    | 0xc => shift false true isReg is32
    | 0xd => if !is32 || (v2 && !isReg) then bad else
        reg rEndian + (if isReg then b 14 else 0) + iZext + wDst + needNext
    | 0xf => if opc == 0xf7 && v2 then alu .or false false false iHigh else bad
    | _ => bad
  | 5 =>
    if opc == 0x05 then reg rBranch + aImm + bImm + jOff
    else if opc == 0x85 then reg rCall + jImm + srcOne + needNext + (if v3 then 0 else srcSys)
    else if opc == 0x8d then
      reg rCall + caReg + aBelow10 + needNext + (if v3 then 0 else if v2 then aSrc else aImmReg)
    else if opc == 0x95 then reg rCall + caExit
    else jcc hi isReg false
  | 6 =>
    if v3 then jcc hi isReg true
    else if !v2 then bad
    else
      let u := if isReg then 0 else iZext
      match hi with
      | 0x3 => mul isReg (mdHigh + u)
      | 0x4 => div isReg (md32 + mdOut32)
      | 0x5 => div isReg u
      | 0x6 => div isReg (mdHigh + md32 + mdOut32)
      | 0x7 => div isReg (mdHigh + u)
      | 0x8 => mul isReg (md32 + mdOut32)
      | 0x9 => mul isReg 0
      | 0xb => mul isReg (mdHigh + mdSigned)
      | 0xc => div isReg (mdSigned + md32 + mdOut32)
      | 0xd => div isReg mdSigned
      | 0xe => div isReg (mdHigh + mdSigned + md32 + mdOut32)
      | 0xf => div isReg (mdHigh + mdSigned)
      | _ => bad
  | 0 => if opc == 0x18 && !v2 then alu .mov false false false iLddw else bad
  | 1 => if v2 then bad else match opc with
      | 0x71 => ldx 1 | 0x69 => ldx 2 | 0x61 => ldx 4 | 0x79 => ldx 8 | _ => bad
  | 2 => if v2 then bad else match opc with
      | 0x72 => stImm 1 | 0x6a => stImm 2 | 0x62 => stImm 4 | 0x7a => stImm 8 | _ => bad
  | _ => if v2 then bad else match opc with
      | 0x73 => stx 1 | 0x6b => stx 2 | 0x63 => stx 4 | 0x7b => stx 8 | _ => bad

/-- Row `opc`: the control words of the four versions. -/
def opTable : List (List (BitVec 64)) :=
  (List.range 256).map fun opc => (List.range 4).map fun ver => BitVec.ofNat 64 (ctlOf ver opc)

/-! ## 2. Shared pieces of a family -/

/-- Bit `k < 63` of a committed word, as a mask: one word. -/
def flagW (d : W .u64) (k : Nat) : SemM (W .mask) := do
  let t ← shlW d (UInt8.ofNat (63 - k))
  let m ← sarW t 63
  return ⟨m.id⟩

structure St where
  cell : W .u64
  step : W .u64
  regs : List (W .u64)
  frame : W .u64
  opPtr : W .u64
  cfg : W .u64
  d : W .u64
  imm : W .u64

def ncarry : Nat := 16

/-- One instruction of one compute unit: `arg1` counts units in its low half and instructions in
its high half. -/
def tick : BitVec 64 := 0x100000001#64

def stateW : SemM St := do
  return { cell := ← arg0W, step := ← arg1W, regs := ← (List.range 11).mapM fun i => carryInW i,
           frame := ← carryInW 11, opPtr := ← carryInW 12, cfg := ← carryInW 13,
           d := ← carryInW 14, imm := ← carryInW 15 }

def idxBits (d : W .u64) (at_ : Nat) : SemM (List (W .mask)) :=
  (List.range 4).mapM fun i => flagW d (at_ + i)

/-- Entry `idx ≤ 11` of `r0..r10, imm`: eleven multiplexers. -/
def pickW (st : St) (bits : List (W .mask)) : SemM (W .u64) := do
  let g := fun i => bits.getD i ⟨0⟩
  let v := fun i => (st.regs ++ [st.imm]).getD i st.imm
  let l1 ← (List.range 6).mapM fun i => muxW (g 0) (v (2 * i + 1)) (v (2 * i))
  let l2 ← (List.range 3).mapM fun i => muxW (g 1) (l1.getD (2 * i + 1) st.imm) (l1.getD (2 * i) st.imm)
  let l3 ← muxW (g 2) (l2.getD 1 st.imm) (l2.getD 0 st.imm)
  muxW (g 3) (l2.getD 2 st.imm) l3

/-- The registers after `delta` is XORed into register `idx ≤ 10`. The difference is routed down
the index bits, one AND per split. -/
def patchW (regs : List (W .u64)) (bits : List (W .mask)) (delta : W .u64) : SemM (List (W .u64)) := do
  let g := fun i => bits.getD i ⟨0⟩
  let split := fun (m : W .mask) (x : W .u64) => do
    let hi ← andW ⟨m.id⟩ x
    let lo ← xorW x hi
    return (lo, hi)
  let (q0, q8) ← split (g 3) delta
  let (q0, q4) ← split (g 2) q0
  let (q0, q2) ← split (g 1) q0
  let (q4, q6) ← split (g 1) q4
  let (q8, q10) ← split (g 1) q8
  let r := fun i => regs.getD i delta
  let mut out : List (W .u64) := []
  for (q, i) in [(q0, 0), (q2, 2), (q4, 4), (q6, 6), (q8, 8)] do
    let odd ← muxW (g 0) (← xorW (r (i + 1)) q) (r (i + 1))
    let moved ← xorW odd (r (i + 1))
    let even ← xorW (← xorW (r i) q) moved
    out := out ++ [even, odd]
  return out ++ [← xorW (r 10) q10]

/-- Call the region the decoded cell `next` names, on the successor state. -/
def goW (next step : W .u64) (regs : List (W .u64)) (frame opPtr cfg : W .u64) : SemM (W .u64) := do
  let (d, imm) ← consReadW next.toConsPtr
  let r ← extractFieldW 1 5 d
  callW r next step (regs ++ [frame, opPtr, cfg, d, imm])

/-- Go on at `next` with `delta` XORed into the register `bits` names. -/
def retireW (st : St) (next : W .u64) (bits : List (W .mask)) (delta : W .u64) : SemM (W .u64) := do
  let regs ← patchW st.regs bits delta
  goW next (← addKW st.step tick) regs st.frame st.opPtr st.cfg

/-- The successor's cell, in the high half of `d`. -/
def succW (st : St) : SemM (W .u64) := shrW st.d 32

/-- `x` itself, or its low half zero- or sign-extended. -/
def extendW (is32 sext : W .mask) (x : W .u64) : SemM (W .u64) := do
  let e ← muxW sext (← sext32W x) (← zext32W x)
  muxW is32 e x

/-! ## 3. The families -/

/-- `R_1`: ADD, SUB, NEG, AND, OR, XOR, MOV, HOR64, LDDW, 64-bit and 32-bit. -/
def aluProg : SemM (W .u64) := do
  let st ← stateW
  let ai ← idxBits st.d 6
  let a ← pickW st ai
  let y ← pickW st (← idxBits st.d 10)
  let invA ← flagW st.d 14
  let invB ← flagW st.d 15
  let s0 ← flagW st.d 16
  let s1 ← flagW st.d 17
  let logic ← flagW st.d 18
  let xa ← (a ^w ⟨invA.id⟩)
  let xb ← (y ^w ⟨invB.id⟩)
  let sum ← (← (← (xa +w xb)) ^w ⟨invA.id⟩) ^w ⟨invB.id⟩
  let both ← (a &&w y)
  let dif ← (a ^w y)
  let andOr ← muxW s0 (← (both ^w dif)) both
  let xorMov ← muxW s0 y dif
  let r ← muxW logic (← muxW s1 xorMov andOr) sum
  let rd ← extendW (← flagW st.d 19) (← flagW st.d 20) r
  retireW st (← succW st) ai (← (rd ^w a))

/-- `R_8`: JA, 64-bit and 32-bit conditional branches. -/
def branchProg : SemM (W .u64) := do
  let st ← stateW
  let a ← pickW st (← idxBits st.d 6)
  let y ← pickW st (← idxBits st.d 10)
  let is32 ← flagW st.d 14
  let isSet ← flagW st.d 15
  let isLt ← flagW st.d 16
  let neg ← flagW st.d 17
  let a' ← muxW is32 (← shlW a 32) a
  let y' ← muxW is32 (← shlW y 32) y
  let sg ← shlW st.d 63
  let lt ← ((← (a' ^w sg)) <w (← (y' ^w sg)))
  let z ← isZeroW (← muxW isSet (← (a' &&w y')) (← (a' ^w y')))
  let c ← (← muxW isLt lt z) ^w neg
  let next ← muxW c (← succW st) (← addKW st.cell 1#64)
  goW next (← addKW st.step tick) st.regs st.frame st.opPtr st.cfg

/-- `R_2`: LSH, RSH, ARSH, 64-bit and 32-bit. An arithmetic shift of a negative value is the
complement of the logical shift of its complement. -/
def shiftProg : SemM (W .u64) := do
  let st ← stateW
  let ai ← idxBits st.d 6
  let a ← pickW st ai
  let y ← pickW st (← idxBits st.d 10)
  let left ← flagW st.d 14
  let is32 ← flagW st.d 15
  let arith ← flagW st.d 16
  let x0 ← extendW is32 arith a
  let top ← sarW x0 63
  let fill ← (top &&w ⟨arith.id⟩)
  let mut x ← (x0 ^w fill)
  for k in List.range 6 do
    let m ← flagW y k
    let m ← if k == 5 then do (m &&w (← ~w is32)) else pure m
    let s := UInt8.ofNat (2 ^ k)
    let x1 ← xorW x (← constW 0#64)
    let moved ← muxW left (← shlW x1 s) (← shrW x1 s)
    x ← muxW m moved x1
  let r ← (x ^w fill)
  let rd ← muxW is32 (← zext32W r) r
  retireW st (← succW st) ai (← (rd ^w a))

/-- `R_12`: LE and BE. `imm` must be 16, 32 or 64. -/
def endianProg : SemM (W .u64) := do
  let st ← stateW
  let ai ← idxBits st.d 6
  let a ← pickW st ai
  let big ← flagW st.d 14
  let is16 ← (st.imm === (← constW 16#64))
  let is32 ← (st.imm === (← constW 32#64))
  let is64 ← (st.imm === (← constW 64#64))
  requireW (← (← (is16 ^w is32)) ^w is64)
  let swap := fun (x : W .u64) (m : BitVec 64) (s : UInt8) => do
    let lo ← (x &&w (← constW m))
    let hi ← ((← shrW x s) &&w (← constW m))
    (← shlW lo s) ^w hi
  let s1 ← swap a 0x00FF00FF00FF00FF#64 8
  let s2 ← swap (← muxW big s1 a) 0x0000FFFF0000FFFF#64 16
  let s2 ← muxW big s2 a
  let s3 ← rotr64W s2 32
  let be1 ← muxW is32 (← shrW s3 32) s3
  let be ← muxW is16 (← shrW s3 48) be1
  let le1 ← muxW is32 (← zext32W a) a
  let le ← muxW is16 (← (a &&w (← constW 0xFFFF#64))) le1
  let rd ← muxW big be le
  retireW st (← succW st) ai (← (rd ^w a))

/-- `|x|` and the sign mask of `x`, when `signed`. -/
def magW (signed : W .mask) (x : W .u64) : SemM (W .u64 × W .u64) := do
  let s ← ((← sarW x 63) &&w ⟨signed.id⟩)
  let f ← (x ^w s)
  return (← (f -w s), s)

/-- `R_4`: the low or high half of a product. The signed high half is the unsigned one less each
operand where the other is negative. -/
def mulProg : SemM (W .u64) := do
  let st ← stateW
  let ai ← idxBits st.d 6
  let a ← pickW st ai
  let y ← pickW st (← idxBits st.d 10)
  let signed ← flagW st.d 15
  let (lo, hi) ← mulLoHiW a y
  let ca ← ((← (← sarW a 63) &&w ⟨signed.id⟩) &&w y)
  let cb ← ((← (← sarW y 63) &&w ⟨signed.id⟩) &&w a)
  let hiS ← ((← (hi -w ca)) -w cb)
  let r ← muxW (← flagW st.d 18) hiS lo
  let rd ← extendW (← flagW st.d 16) (← flagW st.d 17) r
  retireW st (← succW st) ai (← (rd ^w a))

/-- Trap when any word of `xs` is nonzero. -/
def requireZerosW (xs : List (W .u64)) : SemM Unit := do
  let z ← constW 0#64
  let acc ← xs.foldlM (fun acc x => if acc == z then pure x else (acc ||w x)) z
  requireW (← isZeroW acc)

/-- The bit 0 of a mask, as a word to accumulate. -/
def badBit (m : W .mask) : SemM (W .u64) := pure ⟨m.id⟩

/-- `R_11`: quotient and remainder. The hints `(q, r)` satisfy `|b| q + r = |a|` without overflow
and `r < |b|`, so `b` is nonzero. The quotient of the least value by `-1` would have the sign of a
nonnegative one and its top bit set. -/
def divProg : SemM (W .u64) := do
  let st ← stateW
  let ai ← idxBits st.d 6
  let a ← pickW st ai
  let y ← pickW st (← idxBits st.d 10)
  let is32 ← flagW st.d 14
  let signed ← flagW st.d 15
  let isRem ← flagW st.d 18
  let (ma, sa) ← magW signed (← extendW is32 signed a)
  let (mb, sb) ← magW signed (← extendW is32 signed y)
  let (tape, _) ← consReadW (← addKW st.cfg 2#64).toConsPtr
  let (q, r) ← consReadW (← (tape +w (← shrW st.step 32))).toConsPtr
  let (lo, hi) ← mulLoHiW mb q
  let sum ← (lo +w r)
  let sq ← (sa ^w sb)
  let topBit ← muxW is32 (← shrW q 31) (← shrW q 63)
  -- `sq` is set only when `signed` is, so the XOR is "signed and not negative".
  let ovf ← ((← (signed ^w ⟨sq.id⟩)) &&w ⟨topBit.id⟩)
  requireZerosW [hi, ← (sum ^w ma), ← badBit (← (ma <w lo)), ← badBit (← ~w (← (r <w mb))), ⟨ovf.id⟩]
  let mag ← muxW isRem r q
  let s ← muxW isRem sa sq
  let v ← ((← (mag ^w s)) -w s)
  let rd ← muxW (← flagW st.d 16) (← zext32W v) v
  retireW st (← succW st) ai (← (rd ^w a))

/-- `R_3`: CALL_IMM, CALLX, EXIT. A frame is the record `(r10, return cell | depth << 32, previous
frame, saved r6..r9)`; frame `0` is none, and an EXIT there ends the run. `cellOf st isReg dec pc` is the
cell of slot `pc`, the target of a CALLX. -/
def callProgOf (cellOf : St → W .mask → W .u64 → W .u64 → SemM (W .u64)) : SemM (W .u64) := do
  let st ← stateW
  let v ← pickW st (← idxBits st.d 6)
  let isExit ← flagW st.d 14
  let isReg ← flagW st.d 15
  let isCall ← ~w isExit
  let r := fun i => st.regs.getD i st.imm
  let step1 ← addKW st.step tick
  let hasFrame ← neZeroW st.frame
  let (f10, fRet, fPrev, fSaved) ← sem_if hasFrame then hashReadW st.frame.toHashPtr
    else do let z ← constW 0#64; return (z, z, z, z)
  let halt ← (isExit &&w (← ~w hasFrame))
  let pop ← (isExit &&w hasFrame)
  let (s6, s7, s8, s9) ← sem_if pop then hashReadW fSaved.toHashPtr
    else return (r 6, r 7, r 8, r 9)
  let depth1 ← addKW (← shrW fRet 32) 1#64
  let (dec, numSlots) ← consReadW st.cfg.toConsPtr
  let (textV, bump) ← consReadW (← addKW st.cfg 1#64).toConsPtr
  let off ← (v -w textV)
  let pc ← shrW off 3
  let badReg ← ((← ((← (v <w textV)) ||w (← ~w (← (pc <w numSlots))))) &&w isReg)
  let badDepth ← ((← ~w (← (depth1 <w (← constW 64#64)))) &&w isCall)
  requireW (← ~w (← (badReg ||w badDepth)))
  let newFrame ← sem_if isCall then do
      let saved ← hashAllocW (r 6) (r 7) (r 8) (r 9)
      let ret ← addKW st.cell 1#64
      let p ← hashAllocW (r 10) (← ((← shlW depth1 32) ^w ret)) st.frame ⟨saved.id⟩
      return ⟨p.id⟩
    else return fPrev
  let target ← muxW isReg (← cellOf st isReg dec pc) (← succW st)
  let next ← muxW isExit (← zext32W fRet) target
  let r10 ← muxW isExit f10 (← (r 10 +w bump))
  sem_if halt then do
      let h ← hashAllocW (r 0) (← zext32W step1) st.opPtr st.cfg
      return ⟨h.id⟩
    else goW next step1 (st.regs.take 6 ++ [s6, s7, s8, s9, r10]) newFrame st.opPtr st.cfg

/-- `R_3` over a table with a cell for every slot, in order. -/
def callProg : SemM (W .u64) := callProgOf fun _ _ dec pc => (dec +w pc)

/-! ### Memory

Record `i` of the RAM table is two cells: `(addr, after)` and `(prev, next)`. The first records
are the touched words, `after` their value before the run; the others are the accesses in order.
An access names as `prev` the index of an earlier record of the same address whose `next` is the
access's own cell, and reads that record's `after`.

The dictionary admits a word only when all its bytes are mapped, so an access that finds its
records needs no bounds of its own. The input may end inside a word: that word's records have
address `addr + 1`, which `R_5` hands to `R_13`, and `R_13` compares the access with the length. -/

/-- One word access at record cell `own`: the value before it, the value after it (which the caller
checks), and the words that must be zero. -/
def touchW (recBase own addr : W .u64) : SemM (W .u64 × W .u64 × List (W .u64)) := do
  let (addr1, after) ← consReadW own.toConsPtr
  let (prev, _) ← consReadW (← addKW own 1#64).toConsPtr
  let at_ ← (recBase +w (← shlW prev 1))
  let (pAddr, old) ← consReadW at_.toConsPtr
  let (_, pNext) ← consReadW (← addKW at_ 1#64).toConsPtr
  return (old, after, [← (addr1 ^w addr), ← (pAddr ^w addr), ← (pNext ^w own),
    ← badBit (← (at_ <w recBase)), ← badBit (← ~w (← (at_ <w own)))])

/-- The value mask of a width given by its less-one bits at `at_` of `d`. -/
def widthMaskW (d : W .u64) : SemM (W .u64) := do
  let m1 ← ((← flagW d 14) &&w ⟨(← constW 0xFF00#64).id⟩)
  let m2 ← ((← flagW d 15) &&w ⟨(← constW 0xFFFF0000#64).id⟩)
  let m3 ← ((← flagW d 16) &&w ⟨(← constW 0xFFFFFFFF00000000#64).id⟩)
  let c ← constW 0xFF#64
  (← (← (c ^w ⟨m1.id⟩)) ^w ⟨m2.id⟩) ^w ⟨m3.id⟩

/-- `x` rotated right by eight times the three-bit number `bits`, or left. -/
def rotBytesW (left : Bool) (bits : List (W .mask)) (x : W .u64) : SemM (W .u64) := do
  let mut x := x
  for (m, k) in bits.zip [8, 16, 32] do
    x ← muxW m (← rotr64W x (UInt8.ofNat (if left then 64 - k else k))) x
  return x

/-- `R_5`: a naturally aligned access to RAM (`vaddr ≥ 2^33`). Any other access goes on, without
executing, to `R_13` (RAM, not aligned) or `R_14` (below `2^33`). -/
def memProg : SemM (W .u64) := do
  let st ← stateW
  let bi ← idxBits st.d 10
  let base ← pickW st (← idxBits st.d 6)
  let y ← pickW st bi
  let isStore ← flagW st.d 17
  let vaddr ← (base +w (← sarW st.d 32))
  let addr ← (vaddr &&w (← constW (~~~7#64)))
  let low ← (vaddr ^w addr)
  let ro ← isZeroW (← shrW vaddr 33)
  let split ← neZeroW (← (low &&w (← shrW st.d 14)))
  let (ownAddr, _) ← consReadW st.opPtr.toConsPtr
  let slow ← ((← (ro ||w split)) ||w (← flagW ownAddr 0))
  let fast ← ~w slow
  let (_, recBase) ← consReadW (← addKW st.cfg 2#64).toConsPtr
  let sh ← (List.range 3).mapM fun i => flagW vaddr i
  let wm ← widthMaskW st.d
  let delta ← sem_if fast then do
      let (old, after, bad) ← touchW recBase st.opPtr addr
      let c ← rotBytesW false sh old
      let v ← (c &&w wm)
      let put ← ((← ((← (c ^w y)) &&w wm)) &&w ⟨isStore.id⟩)
      let want ← (old ^w (← rotBytesW true sh put))
      requireZerosW (bad ++ [← (after ^w want)])
      (← (v ^w y)) &&w ⟨(← ~w isStore).id⟩
    else constW 0#64
  let next ← muxW fast (← addKW st.cell 1#64) st.cell
  let step ← muxW fast (← addKW st.step tick) st.step
  let op ← muxW fast (← addKW st.opPtr 2#64) st.opPtr
  let regs ← patchW st.regs bi (← (delta &&w ⟨fast.id⟩))
  let (d, imm) ← consReadW next.toConsPtr
  let there ← muxW ro (← constW (BitVec.ofNat 64 rRodata)) (← constW (BitVec.ofNat 64 rMemSplit))
  let r ← muxW fast (← extractFieldW 1 5 d) there
  callW r next step (regs ++ [st.frame, op, st.cfg, d, imm])

/-- `R_13`: a RAM access that is not naturally aligned, over one word or two. `H` marks the bytes
of the first word at or above the access; the bytes below it belong to the second word. -/
def memSplitProg : SemM (W .u64) := do
  let st ← stateW
  let bi ← idxBits st.d 10
  let base ← pickW st (← idxBits st.d 6)
  let y ← pickW st bi
  let isStore ← flagW st.d 17
  let vaddr ← (base +w (← sarW st.d 32))
  let addr ← (vaddr &&w (← constW (~~~7#64)))
  let low ← (vaddr ^w addr)
  let (_, recBase) ← consReadW (← addKW st.cfg 2#64).toConsPtr
  let sh ← (List.range 3).mapM fun i => flagW vaddr i
  let wm ← widthMaskW st.d
  let less1 ← ((← shrW st.d 14) &&w (← constW 7#64))
  let reach ← (low +w less1)
  let two ← flagW reach 3
  let mut h ← constW (BitVec.allOnes 64)
  for (m, k) in sh.zip [8, 16, 32] do
    h ← muxW m (← shlW h (UInt8.ofNat k)) h
  -- A record with a tagged address: the access must end within the input.
  let bit0 ← constW 1#64
  let own1 ← addKW st.opPtr 2#64
  let (tag0, _) ← consReadW st.opPtr.toConsPtr
  let (tag1, _) ← withGuard two (consReadW own1.toConsPtr)
  let t0 ← (tag0 &&w bit0)
  let t1 ← (tag1 &&w bit0)
  let (_, inputLen) ← consReadW (← constW (sbpfCfgCell + 2#64)).toConsPtr
  let last ← (← (vaddr -w (← constW 0x400000000#64))) +w less1
  let past ← ((← neZeroW (← (t0 ||w t1))) &&w (← ~w (← (last <w inputLen))))
  requireW (← ~w past)
  let (old0, after0, bad0) ← touchW recBase st.opPtr (← (addr ^w t0))
  -- With one word, the second one's reads are off and return zero.
  let (old1, after1, bad1) ← withGuard two (do touchW recBase own1 (← ((← addKW addr 8#64) ^w t1)))
  let z ← (old1 ^w (← (h &&w (← (old0 ^w old1)))))
  let c ← rotBytesW false sh z
  let v ← (c &&w wm)
  let put ← ((← ((← (c ^w y)) &&w wm)) &&w ⟨isStore.id⟩)
  let chg ← rotBytesW true sh put
  let chg0 ← (h &&w chg)
  let want0 ← (old0 ^w chg0)
  let want1 ← (← (old1 ^w chg)) ^w chg0
  let ro ← isZeroW (← shrW vaddr 33)
  requireZerosW (bad0 ++ [← (after0 ^w want0), ← badBit ro])
  let miss1 ← (after1 ^w want1)
  whenW two (requireZerosW (bad1 ++ [miss1]))
  let delta ← ((← (v ^w y)) &&w ⟨(← ~w isStore).id⟩)
  let regs ← patchW st.regs bi delta
  let op ← muxW two (← addKW st.opPtr 4#64) own1
  goW (← addKW st.cell 1#64) (← addKW st.step tick) regs st.frame op st.cfg

/-- `R_14`: a load from the program's read-only bytes. -/
def rodataProg : SemM (W .u64) := do
  let st ← stateW
  let bi ← idxBits st.d 10
  let base ← pickW st (← idxBits st.d 6)
  let y ← pickW st bi
  requireW (← ~w (← flagW st.d 17))
  let vaddr ← (base +w (← sarW st.d 32))
  let (roBase, roLen) ← consReadW (← addKW st.cfg 3#64).toConsPtr
  let (roVaddr, _) ← consReadW (← addKW st.cfg 4#64).toConsPtr
  let off ← (vaddr -w roVaddr)
  let less1 ← ((← shrW st.d 14) &&w (← constW 7#64))
  let last ← (off +w less1)
  requireW (← ((← (off <w roLen)) &&w (← (last <w roLen))))
  let word := fun (o : W .u64) => do
    let (w0, w1) ← consReadW (← (roBase +w (← shrW o 4))).toConsPtr
    muxW (← flagW o 3) w1 w0
  let w0 ← word off
  let w1 ← word (← addKW off 8#64)
  let sh ← (List.range 3).mapM fun i => flagW off i
  let mut h ← constW (BitVec.allOnes 64)
  for (m, k) in sh.zip [8, 16, 32] do
    h ← muxW m (← shlW h (UInt8.ofNat k)) h
  let z ← (w1 ^w (← (h &&w (← (w0 ^w w1)))))
  let v ← ((← rotBytesW false sh z) &&w (← widthMaskW st.d))
  let regs ← patchW st.regs bi (← (v ^w y))
  goW (← addKW st.cell 1#64) (← addKW st.step tick) regs st.frame st.opPtr st.cfg

/-! ## 4. The tables: opcodes, decoded slots, the program's digest, the RAM words -/

/-- `R_10`: row `i` holds cell `i` of the opcode table in the arena to row `i` of `opTable`, at the
version `arg1`. The chain starts at row `0` and ends at row `255`. -/
def opTabProg : SemM (W .u64) := do
  let i ← arg0W
  let ver ← arg1W
  let tab ← carryInW 0
  let row ← treadW i opTable (.shift 0) 4
  let z ← constW 0#64
  let v0 ← flagW ver 0
  let v1 ← flagW ver 1
  let lo ← muxW v0 (row.getD 1 z) (row.getD 0 z)
  let hi ← muxW v0 (row.getD 3 z) (row.getD 2 z)
  let ctl ← muxW v1 hi lo
  let (have_, _) ← consReadW (← (tab +w i)).toConsPtr
  requireEqW have_ ctl
  let more ← (i <w (← constW 255#64))
  sem_if more then callNextW (← constW (BitVec.ofNat 64 rOpTab)) (← addKW i 1#64) ver [tab]
  else constW 0#64

/-- Slot `j` of the code: two slots to a cell. -/
def slotW (codeBase j : W .u64) : SemM (W .u64) := do
  let (w0, w1) ← consReadW (← (codeBase +w (← shrW j 1))).toConsPtr
  muxW (← flagW j 0) w1 w0

/-- The operand fields of a slot at bits 6..9: the destination, the source, the register `imm`
names, the register operand `A` names, and operands `A` and `B`. -/
def fieldsW (ctl raw : W .u64) : SemM (W .u64 × W .u64 × W .u64 × W .u64 × W .u64) := do
  let kA ← constW 0x3C0#64
  let dst ← ((← shrW raw 2) &&w kA)
  let sr ← ((← shrW raw 6) &&w kA)
  let ir ← ((← shrW raw 26) &&w kA)
  let imm11 ← constW 0x2C0#64
  let aReg ← muxW (← flagW ctl 6) sr (← muxW (← flagW ctl 43) ir dst)
  let a ← muxW (← flagW ctl 7) imm11 aReg
  let y ← muxW (← flagW ctl 9) imm11 (← muxW (← flagW ctl 8) sr dst)
  return (dst, sr, aReg, a, y)

/-- The immediate, in the form the control word asks for. -/
def immW (ctl raw raw2 : W .u64) : SemM (W .u64) := do
  let hiMask ← constW 0xFFFFFFFF00000000#64
  let zx ← shrW raw 32
  let e ← muxW (← flagW ctl 32) zx (← sarW raw 32)
  let e ← muxW (← flagW ctl 33) (← (raw &&w hiMask)) e
  let e ← muxW (← flagW ctl 34) (← (zx ^w (← (raw2 &&w hiMask)))) e
  muxW (← flagW ctl 35) (← constW 0#64) e

/-- The fall-through slot, the jump target and whether there is a jump, and `d`'s high half. -/
def targetW (ctl raw i dec : W .u64) : SemM (W .u64 × W .u64 × W .mask × W .u64) := do
  let i1 ← addKW i 1#64
  let fall ← muxW (← flagW ctl 34) (← addKW i 2#64) i1
  let off ← sarW (← shlW raw 32) 48
  let jImm ← flagW ctl 40
  let jumps ← ((← flagW ctl 39) ||w jImm)
  let to ← (i1 +w (← muxW jImm (← sarW raw 32) off))
  let cell ← (dec +w (← muxW jumps to fall))
  let hi ← muxW (← flagW ctl 41) off cell
  return (fall, to, jumps, hi)

/-- Set when no program may execute the slot. -/
def badSlotW (ctl raw raw2 dst sr aReg fall to n : W .u64) (jumps : W .mask) : SemM (W .mask) := do
  let zx ← shrW raw 32
  let ten ← constW 0x280#64
  let eleven ← constW 0x2C0#64
  let badDst ← ~w (← (dst <w eleven))
  let badSrc ← ~w (← (sr <w eleven))
  let bump ← ((← flagW ctl 37) &&w (← isZeroW (← (zx &&w (← constW 63#64)))))
  let badR10 ← ((← ((← flagW ctl 36) &&w (← (dst === ten)))) &&w (← ~w bump))
  let badFall ← ((← flagW ctl 38) &&w (← ~w (← (fall <w n))))
  let badJump ← (jumps &&w (← ~w (← (to <w n))))
  let badLddw ← ((← flagW ctl 34) &&w (← neZeroW (← (raw2 &&w (← constW 0xFF#64)))))
  let badCall ← ((← flagW ctl 42) &&w (← ~w (← (sr === (← constW 0x40#64)))))
  let badA ← ((← flagW ctl 44) &&w (← ~w (← (aReg <w ten))))
  let badImm ← ((← flagW ctl 43) &&w (← ~w (← (zx <w (← constW 16#64)))))
  let b1 ← ((← (badDst ||w badSrc)) ||w (← (badR10 ||w badFall)))
  let b2 ← ((← (badJump ||w badLddw)) ||w (← (badCall ||w badA)))
  (← (b1 ||w b2)) ||w badImm

/-- The decoded cell of slot `i`, from its word, the next one and the opcode's control word. -/
def buildW (ctl raw raw2 i n dec : W .u64) : SemM (W .u64 × W .u64) := do
  let (dst, sr, aReg, a, y) ← fieldsW ctl raw
  let imm ← immW ctl raw raw2
  let (fall, to, jumps, hi) ← targetW ctl raw i dec
  let bad ← badSlotW ctl raw raw2 dst sr aReg fall to n jumps
  let keep ← (ctl &&w (← constW 0xFFFFC03F#64))
  let good ← (← (← (keep ^w a)) ^w (← shlW y 4)) ^w (← shlW hi 32)
  let d ← muxW bad (← constW (BitVec.ofNat 64 (reg rNone))) good
  return (d, imm)

/-- `i + 1`, the control word of slot `i`'s opcode, the slot's word and the next slot's. -/
def fetchW (codeBase tab i : W .u64) : SemM (W .u64 × W .u64 × W .u64 × W .u64) := do
  let i1 ← addKW i 1#64
  let raw ← slotW codeBase i
  let raw2 ← slotW codeBase i1
  let (ctl, _) ← consReadW (← (tab +w (← (raw &&w (← constW 0xFF#64))))).toConsPtr
  return (i1, ctl, raw, raw2)

/-- The control word of a syscall: `imm` is its number. -/
def ctlSys : Nat := reg rSys + iZext + needNext

/-- A call opcode whose source field is `0`, or in v0..v2 anything but `1`, is a syscall. -/
def routeW (ctl raw : W .u64) : SemM (W .u64) := do
  let sr ← ((← shrW raw 12) &&w (← constW 15#64))
  let one ← (sr === (← constW 1#64))
  let other ← ((← isZeroW sr) ||w (← flagW ctl 45))
  let sys ← ((← ((← flagW ctl 42) &&w (← ~w one))) &&w other)
  muxW sys (← constW (BitVec.ofNat 64 ctlSys)) ctl

/-- `R_9`: slot `i` of the code and cell `i` of the decoded table. A slot that no program may
execute decodes to `rNone`. -/
def decodeProg : SemM (W .u64) := do
  let i ← arg0W
  let n ← arg1W
  let codeBase ← carryInW 0
  let tab ← carryInW 1
  let dec ← carryInW 2
  let (i1, ctl0, raw, raw2) ← fetchW codeBase tab i
  let ctl ← routeW ctl0 raw
  let (d, imm) ← buildW ctl raw raw2 i n dec
  let (d1, imm1) ← consReadW (← (dec +w i)).toConsPtr
  requireEqW d d1
  requireEqW imm imm1
  let more ← (i1 <w n)
  sem_if more then callNextW (← constW (BitVec.ofNat 64 rDecode)) i1 n [codeBase, tab, dec]
  else constW 0#64

/-- `R_6`: touched word `idx`. Its record holds the value before the run and names its last
access, a record of the same address with no successor, whose value is the value after the run.
Addresses increase, so each word has one record. The digests and the products of the boundary
argument are `sbpfRamDictRowSrc`'s. -/
def dictSrc : SemSrc := SP.regionC rDict "sbpf_ram_dict" 1 22 do
  let one ← SP.const 1#64
  let z ← SP.const 0#64
  let idx ← SP.arg0
  let nDict ← SP.arg1
  let prevAddr ← SP.carryIn 0
  let preDig ← (List.range 4).mapM fun k => SP.carryIn (1 + k)
  let postDig ← (List.range 4).mapM fun k => SP.carryIn (5 + k)
  let preProdW ← (List.range 5).mapM fun k => SP.carryIn (9 + k)
  let postProdW ← (List.range 5).mapM fun k => SP.carryIn (14 + k)
  let recBase ← SP.carryIn 19
  let pChal ← SP.carryIn 20
  let recEnd ← SP.carryIn 21
  let sw ← readCellsSP one (← SP.add recBase (← SP.shl idx 1)) 2
  let recAddr := sw.getD 0 z
  let addr ← SP.and recAddr (← SP.const (~~~7#64))
  let preV := sw.getD 1 z
  let lastAt ← SP.add recBase (← SP.shl (sw.getD 2 z) 1)
  let lw ← readCellsSP one lastAt 2
  let postV := lw.getD 1 z
  -- The word is mapped: whole within its region, or, tagged, cut by the end of the input. The
  -- digests and the order of the rows are over the address without its tag.
  let lay ← readCellsSP one (← SP.const (sbpfCfgCell + 1#64)) 2
  let gapped ← SP.bit0 (lay.getD 0 z)
  let hi ← SP.shr addr 32
  let lo ← SP.and addr (← SP.const 0xFFFFFFF8#64)
  let is := fun (k : BitVec 64) => do SP.isZero (← SP.xor hi (← SP.const k))
  let inStack ← is 2#64
  let inHeap ← is 3#64
  let inInput ← is 4#64
  let gap ← SP.and inStack gapped
  let len0 ← SP.mux inStack (lay.getD 1 z) (← SP.mux inHeap (lay.getD 2 z) (lay.getD 3 z))
  let len ← SP.mux gap (← SP.shl (lay.getD 1 z) 1) len0
  let tag ← SP.bit0 recAddr
  let whole ← SP.ltu (← SP.addK lo 7#64) len
  let unmapped ← orAllSP [
    ← SP.isZero (← SP.or (← SP.or inStack inHeap) inInput),
    ← SP.isZero (← SP.xor whole tag),
    ← SP.isZero (← SP.ltu lo len),
    ← SP.and gap (← SP.neZero (← SP.and lo (← SP.const 4096#64))),
    ← SP.and tag (← SP.not inInput),
    ← SP.neZero (← SP.and recAddr (← SP.const 6#64))]
  SP.trapIf (← orAllSP [unmapped,
    ← SP.and (← SP.neZero idx) (← SP.isZero (← SP.ltu prevAddr addr)),
    ← SP.ltu lastAt recBase, ← SP.isZero (← SP.ltu lastAt recEnd),
    ← neqWordsSP [lw.getD 0 z, lw.getD 3 z] [recAddr, z]])
  let cw ← readCellsSP one pChal 5
  let alpha ← SP.extFromWords (cw.take 5)
  let gamma ← SP.extFromWords ((cw.drop 5).take 5)
  let alpha2 ← SP.extMul alpha alpha
  let nPreP ← SP.extToWords (← SP.extMul (← SP.extFromWords preProdW) (← ramFactorSbpfSP alpha alpha2 gamma addr preV))
  let nPostP ← SP.extToWords (← SP.extMul (← SP.extFromWords postProdW) (← ramFactorSbpfSP alpha alpha2 gamma addr postV))
  let nPreD ← ts12SP one (preDig.getD 0 z) (preDig.getD 1 z) (preDig.getD 2 z) (preDig.getD 3 z) addr preV idx one
  let nPostD ← ts12SP one (postDig.getD 0 z) (postDig.getD 1 z) (postDig.getD 2 z) (postDig.getD 3 z) addr postV idx (← SP.const 2#64)
  let idx1 ← SP.addK idx 1#64
  let more ← SP.ltu idx1 nDict
  let fin ← SP.isZero more
  let r ← SP.callNext more (← SP.const (BitVec.ofNat 64 rDict)) idx1 nDict
    ([addr] ++ nPreD ++ nPostD ++ nPreP ++ nPostP ++ [recBase, pChal, recEnd])
  let pD ← SP.consAlloc fin (← SP.hashAlloc fin (nPreD.getD 0 z) (nPreD.getD 1 z) (nPreD.getD 2 z) (nPreD.getD 3 z))
    (← SP.hashAlloc fin (nPostD.getD 0 z) (nPostD.getD 1 z) (nPostD.getD 2 z) (nPostD.getD 3 z))
  let pP ← SP.consAlloc fin (← packExt5SP fin nPreP) (← packExt5SP fin nPostP)
  SP.mux more r (← SP.consAlloc fin pD pP)

/-- The header cell of the run's call records (`PanZk.Zkvm.SbpfWordSem.tapeCells`): `(first cell, number
of cells)`. -/
def callTapeCell : BitVec 64 := 22#64

/-- `PanZk.Zkvm.SbpfWordSem.domCalls`. -/
def domSbpfCalls : BitVec 64 := 0x5342504643414C4C#64

/-- `R_0`: the statement. The program digest covers the version, the entry, the code words and
the read-only bytes. -/
def entrySrc : SemSrc := SP.region 0 "sbpf_entry" 3 do
  let one ← SP.const 1#64
  let z ← SP.const 0#64
  let h0 ← readCellsSP one z 4
  let shardIdx := h0.getD 0 z
  let sbfVer := h0.getD 1 z
  let entryPc := h0.getD 2 z
  let numSlots := h0.getD 3 z
  let codeBase := h0.getD 4 z
  let roBase := h0.getD 5 z
  let roLen := h0.getD 6 z
  let tapeBase := h0.getD 7 z
  let initRegs ← readCellsSP one (← SP.const 4#64) 5
  let h9 ← readCellsSP one (← SP.const 9#64) 4
  let nDict := h9.getD 0 z
  let recBase := h9.getD 1 z
  let nOps := h9.getD 2 z
  let dec := h9.getD 3 z
  let pChal := h9.getD 4 z
  let pAcc := h9.getD 5 z
  let fuelBudget := h9.getD 6 z
  let tab := h9.getD 7 z
  let salt ← readCellsSP one (← SP.const 13#64) 2
  let claimedBus48 ← readCellsSP one (← SP.const 15#64) 3
  let lay ← readCellsSP one (← SP.const sbpfCfgCell) 3
  let textVaddr := lay.getD 0 z
  let roVaddr := lay.getD 1 z
  let gaps := lay.getD 2 z
  let stackLen := lay.getD 3 z
  let heapLen := lay.getD 4 z
  let inputLen := lay.getD 5 z

  -- Every pointer and count is below 2^31, so no cell address of a table wraps or leaves the
  -- 32 bits a decoded slot holds.
  -- The RAM table lies past the header, so its records are its own and a cell number of one is not `0`.
  -- The depth `sol_get_stack_height` answers is part of the entry state.
  let height := (← readCellsSP one (← SP.const 21#64) 1).getD 0 z
  let calls ← readCellsSP one (← SP.const callTapeCell) 1
  let callTape := calls.getD 0 z
  let callCells := calls.getD 1 z
  let big ← orAllSP [entryPc, numSlots, codeBase, roBase, roLen, tapeBase, nDict, recBase, nOps, dec, tab,
    callTape, callCells]
  let lens ← orAllSP [stackLen, heapLen, inputLen]
  let gapped ← SP.bit0 gaps
  SP.trapIf (← orAllSP [
    ← SP.isZero (← SP.ltu sbfVer (← SP.const 4#64)),
    ← SP.isZero (← SP.ltu entryPc numSlots),
    ← SP.isZero (← SP.ltu gaps (← SP.const 2#64)),
    ← SP.ltu recBase (← SP.const (callTapeCell + 1#64)),
    ← SP.neZero (← SP.shr fuelBudget 31),
    ← SP.neZero (← SP.shr big 31),
    ← SP.neZero (← SP.shr lens 32),
    ← SP.and gapped (← SP.neZero (← SP.and stackLen (← SP.const 0x80000FFF#64))),
    ← SP.isZero (← SP.ltu roVaddr (← SP.const 0x200000000#64)),
    ← SP.ltu (← SP.const 0x200000000#64) (← SP.add roVaddr roLen)])

  -- The read-only bytes follow the code, and one hash chain covers both.
  let codePairs ← SP.shr (← SP.addK numSlots 1#64) 1
  let roPairs ← SP.shr (← SP.addK roLen 15#64) 4
  SP.trapIf (← neqWordsSP [roBase] [← SP.add codeBase codePairs])
  let pSeed ← ts12SP one (← SP.const domSbpfProg) sbfVer numSlots entryPc roLen textVaddr roVaddr gaps
  let (c0, c1, c2, c3) ← SP.hashRead one
    (← SP.callRow0 one rCodeHash z (← SP.add codePairs roPairs) ([codeBase] ++ pSeed))
  let progDig := [c0, c1, c2, c3]

  let _ ← SP.callRow0 one rOpTab z sbfVer [tab]
  let _ ← SP.callRow0 one rDecode z numSlots [codeBase, tab, dec]

  let rg := fun i => initRegs.getD i z
  let rH0 ← ts12SP one (← SP.const domSbpfRegs) (rg 0) (rg 1) (rg 2) (rg 3) (rg 4) (rg 5) (rg 6)
  let rH1 ← ts12SP one (rH0.getD 0 z) (rH0.getD 1 z) (rH0.getD 2 z) (rH0.getD 3 z) (rg 7) (rg 8) (rg 9) z
  let initRegsDig ← ts12SP one (rH1.getD 0 z) (rH1.getD 1 z) (rH1.getD 2 z) (rH1.getD 3 z) stackLen heapLen inputLen height

  let manual ← SP.or (← SP.isZero (← SP.xor sbfVer one)) (← SP.isZero (← SP.xor sbfVer (← SP.const 2#64)))
  let bump ← SP.mux manual z (← SP.mux gapped (← SP.const 8192#64) (← SP.const 4096#64))
  let cfg ← SP.hashAlloc one dec numSlots textVaddr bump
  let cfg1 ← SP.hashAlloc one tapeBase recBase roBase roLen
  let cfg2 ← SP.consAlloc one roVaddr callTape
  -- A pair of cells is allocated at `p` and `p ^ 1`; the configuration is read at `cfg + 1` and `cfg + 3`.
  SP.trapIf (← neqWordsSP [cfg1, cfg2, ← SP.and cfg one] [← SP.addK cfg 2#64, ← SP.addK cfg 4#64, z])

  let opBase ← SP.add recBase (← SP.shl nDict 1)
  let recEnd ← SP.add opBase (← SP.shl nOps 1)
  let first ← SP.add dec entryPc
  let (d, imm) ← SP.consRead one first
  let region ← SP.and (← SP.shr d 1) (← SP.const 31#64)
  let stepOutPtr ← SP.callC one region first z
    ([z] ++ (List.range 10).map rg ++ [z, opBase, cfg, d, imm])
  let (exitCode, cuUsed, finalOp, finalCfg) ← SP.hashRead one stepOutPtr
  -- Every call record was used: the next one is the tape's last cell.
  let (_, nextCall) ← SP.consRead one (← SP.addK finalCfg 4#64)
  SP.trapIf (← orAllSP [← neqWordsSP [finalOp, ← SP.addK nextCall 1#64] [recEnd, ← SP.add callTape callCells],
    ← SP.ltu fuelBudget cuUsed])
  let (t0, t1, t2, t3) ← SP.hashRead one (← SP.callC one (← SP.const (BitVec.ofNat 64 rCodeHash)) z callCells
    [callTape, ← SP.const domSbpfCalls, z, z, z])
  let callsDig ← ts12SP one t0 t1 t2 t3 callCells (← SP.const domSbpfCalls) z z

  let hasDict ← SP.neZero nDict
  let topPtr ← SP.callC hasDict (← SP.const (BitVec.ofNat 64 rDict)) z nDict
    ([z] ++ List.replicate 8 z ++ [one, z, z, z, z, one, z, z, z, z, recBase, pChal, recEnd])
  let (s0, s1, s2, s3) ← SP.hashRead one
    (← settleSP one z shardIdx sbfVer nDict pChal pAcc exitCode cuUsed hasDict topPtr progDig initRegsDig salt claimedBus48)
  let root ← ts12SP one s0 s1 s2 s3 (callsDig.getD 0 z) (callsDig.getD 1 z) (callsDig.getD 2 z) (callsDig.getD 3 z)
  SP.hashAlloc one (root.getD 0 z) (root.getD 1 z) (root.getD 2 z) (root.getD 3 z)

def src (r : Nat) (name : String) (p : SemM (W .u64)) : SemSrc := SemM.regionC r name 1 ncarry p

/-- The book. A family is a region of its own; `sbpfCodeHashSrc` is the hash chain of the code
pairs and of the read-only bytes. -/
def sbpfBook : SemBook :=
  { name := "sbpf_chiplets"
    hashKind := .turboShake12
    rootMode := .arenaHashPtr
    srcs := [ entrySrc, src rAlu "sbpf_alu" aluProg, src rShift "sbpf_shift" shiftProg,
              src rCall "sbpf_call" callProg, src rMul "sbpf_mul" mulProg, src rMem "sbpf_mem" memProg,
              dictSrc, sbpfCodeHashSrc, src rBranch "sbpf_branch" branchProg,
              SemM.regionC rDecode "sbpf_decode" 1 3 decodeProg,
              SemM.regionC rOpTab "sbpf_op_table" 1 1 opTabProg,
              src rDiv "sbpf_div" divProg, src rEndian "sbpf_endian" endianProg,
              src rMemSplit "sbpf_mem_split" memSplitProg, src rRodata "sbpf_rodata" rodataProg ] }

end PanZk.Zkvm.SbpfChiplets
