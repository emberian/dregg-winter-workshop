-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SbpfChiplets
import PanZk.Zkvm.SbpfWordSem

/-!
# `PanZk.Zkvm.SbpfChipletDecode`: the opcode table is the word machine's decoder

`ctlOfInsn` says which region runs an instruction and with which flags, from the instruction of
`SbpfWordSem` alone. `opTable_decodes`: for every version and every opcode byte, the table's
control word is that of the instruction `SbpfWordSem.decode` gives, and the empty region exactly
where it gives none.
-/

namespace PanZk.Zkvm.SbpfChipletDecode

open PanZk.Zkvm.SbpfChiplets
open PanZk.Zkvm.SbpfWordSem

set_option autoImplicit false

/-- Region and flags of an ALU operation. `res32` marks a 32-bit result, `sx` its sign extension. -/
def aluFamily (ver : Version) (op : AluOp) (is32 isImm : Bool) : Nat :=
  let v2 := ver == .v2
  let w := if is32 then alu32 else 0
  let sx := if is32 && !v2 then aluSext else 0
  let m := if is32 then md32 + mdOut32 else 0
  let u := if isImm && v2 && !is32 then iZext else 0
  match op with
  | .add => reg rAlu + w + sx
  | .sub => reg rAlu + (if isImm && v2 then aluInvB else aluInvA) + w + sx
  | .neg => reg rAlu + aluInvB + iZero + w
  | .or => reg rAlu + aluLogic + aluS0 + w
  | .and => reg rAlu + aluLogic + w
  | .xor => reg rAlu + aluLogic + aluS1 + w
  | .mov => reg rAlu + aluLogic + aluS1 + aluS0 + w + (if is32 && v2 && !isImm then aluSext else 0)
  | .hor64 => reg rAlu + aluLogic + aluS0 + iHigh
  | .lsh => reg rShift + shLeft + (if is32 then sh32 else 0)
  | .rsh => reg rShift + (if is32 then sh32 else 0)
  | .arsh => reg rShift + shArith + (if is32 then sh32 else 0)
  | .mul => reg rMul + m + (if is32 && !v2 then mdSext else 0)
  | .uhmul => reg rMul + mdHigh + u
  | .shmul => reg rMul + mdHigh + mdSigned
  | .div => reg rDiv + m + u
  | .mod => reg rDiv + mdHigh + m + u
  | .sdiv => reg rDiv + mdSigned + m
  | .smod => reg rDiv + mdHigh + mdSigned + m

/-- `a ⋈ b` as `x < y`, `x = y` or `x & y`, negated or not: the flags and whether the operands
change places. -/
def condFamily : JmpCond → Nat × Bool
  | .eq => (0, false)
  | .ne => (brNeg, false)
  | .set => (brSet + brNeg, false)
  | .lt => (brLt, false)
  | .ge => (brLt + brNeg, false)
  | .gt => (brLt, true)
  | .le => (brLt + brNeg, true)
  | .slt => (brLt + 1, false)
  | .sge => (brLt + brNeg + 1, false)
  | .sgt => (brLt + 1, true)
  | .sle => (brLt + brNeg + 1, true)

def branchFamily (c : JmpCond) (is32 isImm : Bool) : Nat :=
  let (f, swap) := condFamily c
  reg rBranch + f + (if is32 then br32 else 0) + needNext + jOff +
    (match swap, isImm with
     | false, true => bImm
     | false, false => bSrc
     | true, true => aImm
     | true, false => aSrc)

def ctlOfInsn (ver : Version) : Insn → Nat
  | .alu64Imm .add _ _ => aluFamily ver .add false true + bImm + wDst + needNext +
      (if ver.manualStackFrameBump then wBump else 0)
  | .alu64Imm op _ _ => aluFamily ver op false true + bImm + wDst + needNext
  | .alu64Reg op _ _ => aluFamily ver op false false + bSrc + wDst + needNext
  | .alu32Imm op _ _ => aluFamily ver op true true + bImm + wDst + needNext
  | .alu32Reg op _ _ => aluFamily ver op true false + bSrc + wDst + needNext
  | .endian k _ => reg rEndian + iZext + wDst + needNext +
      (match k with | .be16 | .be32 | .be64 => b 14 | _ => 0)
  | .lddw _ _ => reg rAlu + aluLogic + aluS1 + aluS0 + bImm + iLddw + wDst + needNext
  | .ldx w _ _ _ => reg rMem + b 14 * (w.bytes - 1) + aSrc + hOff + wDst + needNext
  | .stx w _ _ _ => reg rMem + b 14 * (w.bytes - 1) + meStore + bSrc + hOff + needNext
  | .stImm w _ _ _ => reg rMem + b 14 * (w.bytes - 1) + meStore + bImm + hOff + needNext
  | .ja _ => reg rBranch + aImm + bImm + jOff
  | .jcc64Imm c _ _ _ => branchFamily c false true
  | .jcc64Reg c _ _ _ => branchFamily c false false
  | .jcc32Imm c _ _ _ => branchFamily c true true
  | .jcc32Reg c _ _ _ => branchFamily c true false
  | .callImm _ => reg rCall + jImm + srcOne + needNext + (if ver.staticSyscalls then 0 else srcSys)
  | .callReg _ => reg rCall + caReg + aBelow10 + needNext +
      (if ver.callxUsesDst then 0 else if ver.callxUsesSrc then aSrc else aImmReg)
  | .callSyscall _ => ctlSys
  | .exit => reg rCall + caExit

/-- A slot word with opcode `opc`, registers 2 and `src`, offset 1 and an immediate every opcode
accepts. -/
def probe (opc : Nat) : Word :=
  BitVec.ofNat 64 (opc + 2 * 2 ^ 8 + (if opc = 0x85 then 1 else 3) * 2 ^ 12 + 2 ^ 16 +
    (if opc = 0xd4 ∨ opc = 0xdc then 16 else 4) * 2 ^ 32)

def versions : List Version := [.v0, .v1, .v2, .v3]

/-- **The opcode table is the decoder.** -/
theorem opTable_decodes : ∀ opc < 256, ∀ v < 4,
    ctlOf v opc = match decode (versions.getD v .v0) 100#64 0#64 (probe opc) 0#64 with
      | some i => ctlOfInsn (versions.getD v .v0) i
      | none => reg rNone := by
  decide +kernel

end PanZk.Zkvm.SbpfChipletDecode

#assert_std_axioms PanZk.Zkvm.SbpfChipletDecode.opTable_decodes
