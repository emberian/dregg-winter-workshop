-- SPDX-License-Identifier: AGPL-3.0-or-later

/-!
# sBPF v0..v3 on 64-bit words

The sBPF machine as the execution books see it: registers, program counter and call frames are
64-bit words, an instruction is decoded from the 8-byte slot word it sits in, and memory is bytes
addressed by guest virtual address. Nothing here mentions a circuit, and nothing here mentions
`Trjitt`: this file has no imports.

* `decode` reads an instruction out of a slot word (and the next one, for `lddw`), per version.
* `exec` runs one decoded instruction; `step` fetches, decodes and runs; `run` iterates to the
  top-level `exit`.
* `load` and `store` are the memory accesses: an access is served when all its bytes lie in the
  stack, the heap or the input (and, for loads, the read-only data), and is refused otherwise.

Every function returns `none` where the reference machine halts with an error (division by zero,
an access outside the mapped regions, a call past the depth limit, an undecodable slot, an
exhausted budget). A book that proves a run therefore proves a run that ends in a clean `exit`.

`SolanaLift.SbpfZkExecRefine` proves that `step` is `Trjitt.Sbpf.stepInsn` and `run` is
`Trjitt.Sbpf.runFuel` on related states. `PanZk.Zkvm.SbpfZkExecSound` proves that the regions of
the execution book compute `step`.
-/

namespace PanZk.Zkvm.SbpfWordSem

set_option autoImplicit false

abbrev Word := BitVec 64

/-! ## Versions -/

inductive Version where
  | v0 | v1 | v2 | v3
  deriving DecidableEq, Repr, Inhabited

/-- The version word of the books (`e_flags`). -/
def Version.toWord : Version → Word
  | .v0 => 0#64 | .v1 => 1#64 | .v2 => 2#64 | .v3 => 3#64

def Version.ofWord (w : Word) : Option Version :=
  if w = 0#64 then some .v0 else if w = 1#64 then some .v1
  else if w = 2#64 then some .v2 else if w = 3#64 then some .v3 else none

def Version.manualStackFrameBump : Version → Bool | .v1 | .v2 => true | _ => false
def Version.enablePqr : Version → Bool | .v2 => true | _ => false
def Version.explicitSignExt : Version → Bool | .v2 => true | _ => false
def Version.swapSubImm : Version → Bool | .v2 => true | _ => false
def Version.disableNeg : Version → Bool | .v2 => true | _ => false
def Version.disableLddw : Version → Bool | .v2 => true | _ => false
def Version.disableLe : Version → Bool | .v2 => true | _ => false
def Version.moveMemClasses : Version → Bool | .v2 => true | _ => false
def Version.staticSyscalls : Version → Bool | .v3 => true | _ => false
def Version.enableJmp32 : Version → Bool | .v3 => true | _ => false
def Version.callxUsesSrc : Version → Bool | .v2 => true | _ => false
def Version.callxUsesDst : Version → Bool | .v3 => true | _ => false

/-! ## Instructions -/

inductive MemWidth where
  | b1 | b2 | b4 | b8
  deriving DecidableEq, Repr, Inhabited

def MemWidth.bytes : MemWidth → Nat
  | .b1 => 1 | .b2 => 2 | .b4 => 4 | .b8 => 8

inductive AluOp where
  | add | sub | mul | div | or | and | lsh | rsh | neg | mod | xor | mov | arsh
  | sdiv | smod | uhmul | shmul | hor64
  deriving DecidableEq, Repr, Inhabited

inductive EndianKind where
  | le16 | le32 | le64 | be16 | be32 | be64
  deriving DecidableEq, Repr, Inhabited

inductive JmpCond where
  | eq | gt | ge | set | ne | sgt | sge | lt | le | slt | sle
  deriving DecidableEq, Repr, Inhabited

/-- A decoded instruction. Registers are the 4-bit fields of the slot word as numbers; `callImm`
holds the target slot `pc + 1 + imm`. -/
inductive Insn where
  | alu64Imm    (op : AluOp) (dst : Nat) (imm : BitVec 32)
  | alu64Reg    (op : AluOp) (dst src : Nat)
  | alu32Imm    (op : AluOp) (dst : Nat) (imm : BitVec 32)
  | alu32Reg    (op : AluOp) (dst src : Nat)
  | endian      (kind : EndianKind) (dst : Nat)
  | lddw        (dst : Nat) (imm : Word)
  | ldx         (w : MemWidth) (dst src : Nat) (off : BitVec 16)
  | stx         (w : MemWidth) (dst src : Nat) (off : BitVec 16)
  | stImm       (w : MemWidth) (dst : Nat) (off : BitVec 16) (imm : BitVec 32)
  | ja          (off : BitVec 16)
  | jcc64Imm    (cond : JmpCond) (dst : Nat) (off : BitVec 16) (imm : BitVec 32)
  | jcc64Reg    (cond : JmpCond) (dst src : Nat) (off : BitVec 16)
  | jcc32Imm    (cond : JmpCond) (dst : Nat) (off : BitVec 16) (imm : BitVec 32)
  | jcc32Reg    (cond : JmpCond) (dst src : Nat) (off : BitVec 16)
  | callImm     (target : Word)
  | callSyscall (hash : BitVec 32)
  | callReg     (reg : Nat)
  | exit
  deriving DecidableEq, Repr, Inhabited

/-! ## Decoding a slot word -/

/-- The fields of a slot word: opcode byte, `dst` and `src` nibbles, 16-bit offset, 32-bit
immediate. -/
structure Fields where
  opc : Nat
  dst : Nat
  src : Nat
  off : BitVec 16
  imm : BitVec 32
  deriving DecidableEq, Repr

def fields (raw : Word) : Fields where
  opc := (raw.extractLsb' 0 8).toNat
  dst := (raw.extractLsb' 8 4).toNat
  src := (raw.extractLsb' 12 4).toNat
  off := raw.extractLsb' 16 16
  imm := raw.extractLsb' 32 32

def sext32 (x : BitVec 32) : Word := x.signExtend 64
def sext16 (x : BitVec 16) : Word := x.signExtend 64
def zext32 (x : Word) : Word := x &&& 0xFFFFFFFF#64

/-- `lddw`: the low half is the first slot's immediate, the high half the second slot's. -/
def lddwImm (raw raw2 : Word) : Word :=
  (raw >>> 32) ||| (raw2 &&& 0xFFFFFFFF00000000#64)

/-- The instruction in slot `pc`, whose word is `raw`; `raw2` is the word of slot `pc + 1`.
`none` where the verifier of the reference machine refuses the opcode for the version, and where
the machine halts on decoding: a second half of `lddw` (opcode byte `0`), an `lddw` in the last
slot, a `callx` register field of 16 or more. -/
def decode (ver : Version) (numSlots pc raw raw2 : Word) : Option Insn :=
  let f := fields raw
  let d := f.dst
  let s := f.src
  let o := f.off
  let i := f.imm
  let mem (x : Insn) : Option Insn := if ver.moveMemClasses then none else some x
  let pqrOrJ (pq j : Insn) : Option Insn :=
    if ver.enablePqr then some pq else if ver.enableJmp32 then some j else none
  let j32 (j : Insn) : Option Insn := if ver.enableJmp32 then some j else none
  let pqr (x : Insn) : Option Insn := if ver.enablePqr then some x else none
  let endian (k16 k32 k64 : EndianKind) : Option Insn :=
    if i = 16#32 then some (.endian k16 d) else if i = 32#32 then some (.endian k32 d)
    else if i = 64#32 then some (.endian k64 d) else none
  match f.opc with
  | 0x18 =>
    if ver.disableLddw then none
    else if pc + 1#64 < numSlots ∧ (fields raw2).opc = 0 then some (.lddw d (lddwImm raw raw2))
    else none
  | 0x71 => mem (.ldx .b1 d s o)
  | 0x69 => mem (.ldx .b2 d s o)
  | 0x61 => mem (.ldx .b4 d s o)
  | 0x79 => mem (.ldx .b8 d s o)
  | 0x73 => mem (.stx .b1 d s o)
  | 0x6b => mem (.stx .b2 d s o)
  | 0x63 => mem (.stx .b4 d s o)
  | 0x7b => mem (.stx .b8 d s o)
  | 0x72 => mem (.stImm .b1 d o i)
  | 0x6a => mem (.stImm .b2 d o i)
  | 0x62 => mem (.stImm .b4 d o i)
  | 0x7a => mem (.stImm .b8 d o i)
  | 0x04 => some (.alu32Imm .add d i)
  | 0x14 => some (.alu32Imm .sub d i)
  | 0x24 => if ver.enablePqr then none else some (.alu32Imm .mul d i)
  | 0x34 => if ver.enablePqr then none else some (.alu32Imm .div d i)
  | 0x44 => some (.alu32Imm .or d i)
  | 0x54 => some (.alu32Imm .and d i)
  | 0x64 => some (.alu32Imm .lsh d i)
  | 0x74 => some (.alu32Imm .rsh d i)
  | 0x84 => if ver.disableNeg then none else some (.alu32Imm .neg d 0#32)
  | 0x94 => if ver.enablePqr then none else some (.alu32Imm .mod d i)
  | 0xa4 => some (.alu32Imm .xor d i)
  | 0xb4 => some (.alu32Imm .mov d i)
  | 0xc4 => some (.alu32Imm .arsh d i)
  | 0x0c => some (.alu32Reg .add d s)
  | 0x1c => some (.alu32Reg .sub d s)
  | 0x2c => if ver.moveMemClasses then some (.ldx .b1 d s o) else some (.alu32Reg .mul d s)
  | 0x3c => if ver.moveMemClasses then some (.ldx .b2 d s o) else some (.alu32Reg .div d s)
  | 0x4c => some (.alu32Reg .or d s)
  | 0x5c => some (.alu32Reg .and d s)
  | 0x6c => some (.alu32Reg .lsh d s)
  | 0x7c => some (.alu32Reg .rsh d s)
  | 0x8c => if ver.moveMemClasses then some (.ldx .b4 d s o) else none
  | 0x9c => if ver.moveMemClasses then some (.ldx .b8 d s o) else some (.alu32Reg .mod d s)
  | 0xac => some (.alu32Reg .xor d s)
  | 0xbc => some (.alu32Reg .mov d s)
  | 0xcc => some (.alu32Reg .arsh d s)
  | 0x07 => some (.alu64Imm .add d i)
  | 0x17 => some (.alu64Imm .sub d i)
  | 0x27 => if ver.moveMemClasses then some (.stImm .b1 d o i) else some (.alu64Imm .mul d i)
  | 0x37 => if ver.moveMemClasses then some (.stImm .b2 d o i) else some (.alu64Imm .div d i)
  | 0x47 => some (.alu64Imm .or d i)
  | 0x57 => some (.alu64Imm .and d i)
  | 0x67 => some (.alu64Imm .lsh d i)
  | 0x77 => some (.alu64Imm .rsh d i)
  | 0x87 => if ver.moveMemClasses then some (.stImm .b4 d o i) else some (.alu64Imm .neg d 0#32)
  | 0x97 => if ver.moveMemClasses then some (.stImm .b8 d o i) else some (.alu64Imm .mod d i)
  | 0xa7 => some (.alu64Imm .xor d i)
  | 0xb7 => some (.alu64Imm .mov d i)
  | 0xc7 => some (.alu64Imm .arsh d i)
  | 0xf7 => if ver.disableLddw then some (.alu64Imm .hor64 d i) else none
  | 0x0f => some (.alu64Reg .add d s)
  | 0x1f => some (.alu64Reg .sub d s)
  | 0x2f => if ver.moveMemClasses then some (.stx .b1 d s o) else some (.alu64Reg .mul d s)
  | 0x3f => if ver.moveMemClasses then some (.stx .b2 d s o) else some (.alu64Reg .div d s)
  | 0x4f => some (.alu64Reg .or d s)
  | 0x5f => some (.alu64Reg .and d s)
  | 0x6f => some (.alu64Reg .lsh d s)
  | 0x7f => some (.alu64Reg .rsh d s)
  | 0x8f => if ver.moveMemClasses then some (.stx .b4 d s o) else none
  | 0x9f => if ver.moveMemClasses then some (.stx .b8 d s o) else some (.alu64Reg .mod d s)
  | 0xaf => some (.alu64Reg .xor d s)
  | 0xbf => some (.alu64Reg .mov d s)
  | 0xcf => some (.alu64Reg .arsh d s)
  | 0x16 => j32 (.jcc32Imm .eq d o i)
  | 0x1e => j32 (.jcc32Reg .eq d s o)
  | 0x26 => j32 (.jcc32Imm .gt d o i)
  | 0x2e => j32 (.jcc32Reg .gt d s o)
  | 0x36 => pqrOrJ (.alu64Imm .uhmul d i) (.jcc32Imm .ge d o i)
  | 0x3e => pqrOrJ (.alu64Reg .uhmul d s) (.jcc32Reg .ge d s o)
  | 0x46 => pqrOrJ (.alu32Imm .div d i) (.jcc32Imm .set d o i)
  | 0x4e => pqrOrJ (.alu32Reg .div d s) (.jcc32Reg .set d s o)
  | 0x56 => pqrOrJ (.alu64Imm .div d i) (.jcc32Imm .ne d o i)
  | 0x5e => pqrOrJ (.alu64Reg .div d s) (.jcc32Reg .ne d s o)
  | 0x66 => pqrOrJ (.alu32Imm .mod d i) (.jcc32Imm .sgt d o i)
  | 0x6e => pqrOrJ (.alu32Reg .mod d s) (.jcc32Reg .sgt d s o)
  | 0x76 => pqrOrJ (.alu64Imm .mod d i) (.jcc32Imm .sge d o i)
  | 0x7e => pqrOrJ (.alu64Reg .mod d s) (.jcc32Reg .sge d s o)
  | 0x86 => pqr (.alu32Imm .mul d i)
  | 0x8e => pqr (.alu32Reg .mul d s)
  | 0x96 => pqr (.alu64Imm .mul d i)
  | 0x9e => pqr (.alu64Reg .mul d s)
  | 0xa6 => j32 (.jcc32Imm .lt d o i)
  | 0xae => j32 (.jcc32Reg .lt d s o)
  | 0xb6 => pqrOrJ (.alu64Imm .shmul d i) (.jcc32Imm .le d o i)
  | 0xbe => pqrOrJ (.alu64Reg .shmul d s) (.jcc32Reg .le d s o)
  | 0xc6 => pqrOrJ (.alu32Imm .sdiv d i) (.jcc32Imm .slt d o i)
  | 0xce => pqrOrJ (.alu32Reg .sdiv d s) (.jcc32Reg .slt d s o)
  | 0xd6 => pqrOrJ (.alu64Imm .sdiv d i) (.jcc32Imm .sle d o i)
  | 0xde => pqrOrJ (.alu64Reg .sdiv d s) (.jcc32Reg .sle d s o)
  | 0xe6 => pqr (.alu32Imm .smod d i)
  | 0xee => pqr (.alu32Reg .smod d s)
  | 0xf6 => pqr (.alu64Imm .smod d i)
  | 0xfe => pqr (.alu64Reg .smod d s)
  | 0xd4 => if ver.disableLe then none else endian .le16 .le32 .le64
  | 0xdc => endian .be16 .be32 .be64
  | 0x05 => some (.ja o)
  | 0x15 => some (.jcc64Imm .eq d o i)
  | 0x25 => some (.jcc64Imm .gt d o i)
  | 0x35 => some (.jcc64Imm .ge d o i)
  | 0x45 => some (.jcc64Imm .set d o i)
  | 0x55 => some (.jcc64Imm .ne d o i)
  | 0x65 => some (.jcc64Imm .sgt d o i)
  | 0x75 => some (.jcc64Imm .sge d o i)
  | 0xa5 => some (.jcc64Imm .lt d o i)
  | 0xb5 => some (.jcc64Imm .le d o i)
  | 0xc5 => some (.jcc64Imm .slt d o i)
  | 0xd5 => some (.jcc64Imm .sle d o i)
  | 0x1d => some (.jcc64Reg .eq d s o)
  | 0x2d => some (.jcc64Reg .gt d s o)
  | 0x3d => some (.jcc64Reg .ge d s o)
  | 0x4d => some (.jcc64Reg .set d s o)
  | 0x5d => some (.jcc64Reg .ne d s o)
  | 0x6d => some (.jcc64Reg .sgt d s o)
  | 0x7d => some (.jcc64Reg .sge d s o)
  | 0xad => some (.jcc64Reg .lt d s o)
  | 0xbd => some (.jcc64Reg .le d s o)
  | 0xcd => some (.jcc64Reg .slt d s o)
  | 0xdd => some (.jcc64Reg .sle d s o)
  | 0x85 =>
    if s = 1 then
      if pc + 1#64 + sext32 i < numSlots then some (.callImm (pc + 1#64 + sext32 i)) else none
    else if s = 0 ∨ !ver.staticSyscalls then some (.callSyscall i)
    else none
  | 0x8d =>
    if ver.callxUsesDst then some (.callReg d)
    else if ver.callxUsesSrc then some (.callReg s)
    else if i < 16#32 then some (.callReg i.toNat) else none
  | 0x95 => some .exit
  | _ => none

/-! ## Arithmetic -/

def evalAlu64 (ver : Version) (op : AluOp) (isImm : Bool) (a b : Word) : Option Word :=
  match op with
  | .add   => some (a + b)
  | .sub   => if isImm && ver.swapSubImm then some (b - a) else some (a - b)
  | .mul   => some (a * b)
  | .div   =>
    let d := if isImm && ver.enablePqr then zext32 b else b
    if d = 0#64 then none else some (a / d)
  | .mod   =>
    let d := if isImm && ver.enablePqr then zext32 b else b
    if d = 0#64 then none else some (a % d)
  | .sdiv  =>
    if b = 0#64 ∨ (a = BitVec.intMin 64 ∧ b = BitVec.allOnes 64) then none else some (a.sdiv b)
  | .smod  =>
    if b = 0#64 ∨ (a = BitVec.intMin 64 ∧ b = BitVec.allOnes 64) then none else some (a.srem b)
  | .or    => some (a ||| b)
  | .and   => some (a &&& b)
  | .lsh   => some (a <<< (b &&& 63#64))
  | .rsh   => some (a >>> (b &&& 63#64))
  | .neg   => some (0#64 - a)
  | .xor   => some (a ^^^ b)
  | .mov   => some b
  | .arsh  => some (a.sshiftRight' (b &&& 63#64))
  | .uhmul =>
    let d := if isImm then zext32 b else b
    some (BitVec.ofNat 64 (a.toNat * d.toNat / 2 ^ 64))
  | .shmul => some (BitVec.ofInt 64 (a.toInt * b.toInt / 2 ^ 64))
  | .hor64 => some (a ||| (zext32 b <<< 32))

def evalAlu32 (ver : Version) (op : AluOp) (isImm : Bool) (a b : Word) : Option Word :=
  let a32 : BitVec 32 := a.setWidth 32
  let b32 : BitVec 32 := b.setWidth 32
  let z (r : BitVec 32) : Word := r.setWidth 64
  let ext (r : BitVec 32) : Word := if ver.explicitSignExt then z r else r.signExtend 64
  match op with
  | .add  => some (ext (a32 + b32))
  | .sub  => some (ext (if isImm && ver.swapSubImm then b32 - a32 else a32 - b32))
  | .mul  => if ver.enablePqr then some (z (a32 * b32)) else some (ext (a32 * b32))
  | .div  => if b32 = 0#32 then none else some (z (a32 / b32))
  | .mod  => if b32 = 0#32 then none else some (z (a32 % b32))
  | .sdiv =>
    if b32 = 0#32 ∨ (a32 = BitVec.intMin 32 ∧ b32 = BitVec.allOnes 32) then none
    else some (z (a32.sdiv b32))
  | .smod =>
    if b32 = 0#32 ∨ (a32 = BitVec.intMin 32 ∧ b32 = BitVec.allOnes 32) then none
    else some (z (a32.srem b32))
  | .or   => some (z (a32 ||| b32))
  | .and  => some (z (a32 &&& b32))
  | .lsh  => some (z (a32 <<< (b32 &&& 31#32)))
  | .rsh  => some (z (a32 >>> (b32 &&& 31#32)))
  | .neg  => some (z (0#32 - a32))
  | .xor  => some (z (a32 ^^^ b32))
  | .mov  => if !isImm && ver.explicitSignExt then some (b32.signExtend 64) else some (z b32)
  | .arsh => some (z (a32.sshiftRight' (b32 &&& 31#32)))
  | .uhmul | .shmul | .hor64 => none

def bswap16 (x : Word) : Word :=
  ((x &&& 0x00FF#64) <<< 8) ||| ((x &&& 0xFF00#64) >>> 8)

def bswap32 (x : Word) : Word :=
  ((x &&& 0x000000FF#64) <<< 24) ||| ((x &&& 0x0000FF00#64) <<< 8) |||
  ((x &&& 0x00FF0000#64) >>> 8) ||| ((x &&& 0xFF000000#64) >>> 24)

def bswap64 (x : Word) : Word :=
  (bswap32 (x &&& 0xFFFFFFFF#64) <<< 32) ||| bswap32 (x >>> 32)

def evalEndian (k : EndianKind) (x : Word) : Word :=
  match k with
  | .le16 => x &&& 0xFFFF#64
  | .le32 => x &&& 0xFFFFFFFF#64
  | .le64 => x
  | .be16 => bswap16 x
  | .be32 => bswap32 x
  | .be64 => bswap64 x

def evalJcc {w : Nat} (c : JmpCond) (a b : BitVec w) : Bool :=
  match c with
  | .eq  => a == b
  | .gt  => b.ult a
  | .ge  => b.ule a
  | .set => (a &&& b) != 0
  | .ne  => a != b
  | .sgt => b.slt a
  | .sge => b.sle a
  | .lt  => a.ult b
  | .le  => a.ule b
  | .slt => a.slt b
  | .sle => a.sle b

def evalJcc64 (c : JmpCond) (a b : Word) : Bool := evalJcc c a b
def evalJcc32 (c : JmpCond) (a b : Word) : Bool := evalJcc c (a.setWidth 32) (b.setWidth 32)

/-! ## Memory -/

def stackBase : Word := 0x200000000#64
def heapBase  : Word := 0x300000000#64
def inputBase : Word := 0x400000000#64
def frameSize : Nat := 4096
def maxCallDepth : Nat := 64

/-- What a run is configured with. `textVaddr` is the address `callx` counts slots from; `gaps`
says the stack has an unmapped frame after every frame (sBPF v0 without address-space
adjustments); `roVaddr`, `roLen` place the read-only data; the three lengths are the byte sizes of
the stack, the heap and the input; `budget` is the compute-unit limit. -/
structure Cfg where
  ver : Version
  numSlots : Word
  textVaddr : Word
  gaps : Bool
  roVaddr : Word
  roLen : Word
  stackLen : Word
  heapLen : Word
  inputLen : Word
  budget : Word

/-- `[va, va + n)` lies in the `len` bytes from `base`. -/
def inRegion (base : Word) (len : Nat) (va : Word) (n : Nat) : Bool :=
  decide (base ≤ va) && decide ((va - base).toNat + n ≤ len)

/-- `[va, va + n)` lies in the stack. With gaps, virtual frame `2k` is physical frame `k`, odd
virtual frames are unmapped and an access may not cross a frame's end. -/
def inStack (cfg : Cfg) (va : Word) (n : Nat) : Bool :=
  if cfg.gaps then
    decide (stackBase ≤ va) &&
      (let off := (va - stackBase).toNat
       decide (off / frameSize % 2 = 0) && decide (off % frameSize + n ≤ frameSize) &&
         decide (off / frameSize / 2 * frameSize + off % frameSize + n ≤ cfg.stackLen.toNat))
  else inRegion stackBase cfg.stackLen.toNat va n

/-- `[va, va + n)` lies in writable memory. -/
def ramOk (cfg : Cfg) (va : Word) (n : Nat) : Bool :=
  inStack cfg va n || inRegion inputBase cfg.inputLen.toNat va n ||
    inRegion heapBase cfg.heapLen.toNat va n

/-- `[va, va + n)` lies in the read-only data. -/
def roOk (cfg : Cfg) (va : Word) (n : Nat) : Bool :=
  inRegion cfg.roVaddr cfg.roLen.toNat va n

abbrev Bytes := Word → BitVec 8

/-- `n` bytes from `va`, little-endian. -/
def readLE (m : Bytes) (va : Word) : Nat → Word
  | 0 => 0#64
  | n + 1 => (m va).setWidth 64 ||| (readLE m (va + 1#64) n <<< 8)

/-- `m` with the low `n` bytes of `v` written from `va`, little-endian. -/
def writeLE (m : Bytes) (va : Word) (n : Nat) (v : Word) : Bytes := fun a =>
  if (a - va).toNat < n then (v >>> (8 * (a - va).toNat)).setWidth 8 else m a

def load (cfg : Cfg) (mem ro : Bytes) (w : MemWidth) (va : Word) : Option Word :=
  if ramOk cfg va w.bytes then some (readLE mem va w.bytes)
  else if roOk cfg va w.bytes then some (readLE ro va w.bytes)
  else none

def store (cfg : Cfg) (mem : Bytes) (w : MemWidth) (va v : Word) : Option Bytes :=
  if ramOk cfg va w.bytes then some (writeLE mem va w.bytes v) else none

/-! ## The machine -/

structure Frame where
  r6 : Word
  r7 : Word
  r8 : Word
  r9 : Word
  r10 : Word
  retPc : Word

/-- `cu` counts the compute units consumed so far; `frames` has the innermost call first; `mem`
holds the stack, heap and input bytes at their addresses; `retData` is the return data last set
and `retProg` the program it is attributed to. -/
structure St where
  regs : Nat → Word
  pc : Word
  cu : Word
  frames : List Frame
  mem : Bytes
  retData : List (BitVec 8) := []
  retProg : List (BitVec 8) := []

def St.setReg (s : St) (r : Nat) (v : Word) : St :=
  { s with regs := fun i => if i = r then v else s.regs i }

/-- The frame pointer's advance on a call. -/
def callBump (cfg : Cfg) : Word :=
  if cfg.ver.manualStackFrameBump then 0#64
  else if cfg.gaps then BitVec.ofNat 64 (2 * frameSize) else BitVec.ofNat 64 frameSize

def pushFrame (cfg : Cfg) (s : St) (retPc target : Word) : St :=
  { s.setReg 10 (s.regs 10 + callBump cfg) with
    frames := ⟨s.regs 6, s.regs 7, s.regs 8, s.regs 9, s.regs 10, retPc⟩ :: s.frames
    pc := target }

def popFrame (s : St) (f : Frame) (rest : List Frame) : St :=
  { ((((s.setReg 6 f.r6).setReg 7 f.r7).setReg 8 f.r8).setReg 9 f.r9).setReg 10 f.r10 with
    frames := rest, pc := f.retPc }

inductive Out where
  | cont (s : St)
  | exit (s : St)

/-- A syscall: from the state after the call instruction's own unit and with `pc` already past
it, the state it leaves, or `none` where it fails. -/
abbrev Sys := BitVec 32 → St → Option St

/-- Run one decoded instruction from `s`. One unit is consumed first. -/
def exec (cfg : Cfg) (ro : Bytes) (sys : Sys) (i : Insn) (s : St) : Option Out :=
  let s := { s with cu := s.cu + 1#64 }
  let next := s.pc + 1#64
  let jump (taken : Bool) (off : BitVec 16) : Option Out :=
    some (.cont { s with pc := if taken then next + sext16 off else next })
  match i with
  | .alu64Imm op dst imm =>
    (evalAlu64 cfg.ver op true (s.regs dst) (sext32 imm)).map fun v =>
      .cont { s.setReg dst v with pc := next }
  | .alu64Reg op dst src =>
    (evalAlu64 cfg.ver op false (s.regs dst) (s.regs src)).map fun v =>
      .cont { s.setReg dst v with pc := next }
  | .alu32Imm op dst imm =>
    (evalAlu32 cfg.ver op true (s.regs dst) (sext32 imm)).map fun v =>
      .cont { s.setReg dst v with pc := next }
  | .alu32Reg op dst src =>
    (evalAlu32 cfg.ver op false (s.regs dst) (s.regs src)).map fun v =>
      .cont { s.setReg dst v with pc := next }
  | .endian k dst => some (.cont { s.setReg dst (evalEndian k (s.regs dst)) with pc := next })
  | .lddw dst imm => some (.cont { s.setReg dst imm with pc := s.pc + 2#64 })
  | .ldx w dst src off =>
    (load cfg s.mem ro w (s.regs src + sext16 off)).map fun v =>
      .cont { s.setReg dst v with pc := next }
  | .stx w dst src off =>
    (store cfg s.mem w (s.regs dst + sext16 off) (s.regs src)).map fun m =>
      .cont { s with mem := m, pc := next }
  | .stImm w dst off imm =>
    (store cfg s.mem w (s.regs dst + sext16 off) (sext32 imm)).map fun m =>
      .cont { s with mem := m, pc := next }
  | .ja off => jump true off
  | .jcc64Imm c dst off imm => jump (evalJcc64 c (s.regs dst) (sext32 imm)) off
  | .jcc64Reg c dst src off => jump (evalJcc64 c (s.regs dst) (s.regs src)) off
  | .jcc32Imm c dst off imm => jump (evalJcc32 c (s.regs dst) (sext32 imm)) off
  | .jcc32Reg c dst src off => jump (evalJcc32 c (s.regs dst) (s.regs src)) off
  | .callImm target =>
    if target < cfg.numSlots ∧ s.frames.length + 1 < maxCallDepth then
      some (.cont (pushFrame cfg s next target))
    else none
  | .callSyscall hash => (sys hash { s with pc := next }).map .cont
  | .callReg r =>
    let v := s.regs r
    if s.frames.length + 1 < maxCallDepth ∧ cfg.textVaddr ≤ v ∧
        (v - cfg.textVaddr) >>> 3 < cfg.numSlots then
      some (.cont (pushFrame cfg s next ((v - cfg.textVaddr) >>> 3)))
    else none
  | .exit =>
    match s.frames with
    | [] => some (.exit s)
    | f :: rest => some (.cont (popFrame s f rest))

/-- Fetch, decode and run the instruction at `s.pc`. `code` gives each slot's word. -/
def step (cfg : Cfg) (code : Word → Word) (ro : Bytes) (sys : Sys) (s : St) : Option Out :=
  if s.cu < cfg.budget ∧ s.pc < cfg.numSlots then
    (decode cfg.ver cfg.numSlots s.pc (code s.pc) (code (s.pc + 1#64))).bind fun i =>
      exec cfg ro sys i s
  else none

/-- The state at the top-level `exit`, reached in at most `fuel` steps. -/
def run (cfg : Cfg) (code : Word → Word) (ro : Bytes) (sys : Sys) : Nat → St → Option St
  | 0, _ => none
  | fuel + 1, s =>
    match step cfg code ro sys s with
    | some (.cont s') => run cfg code ro sys fuel s'
    | some (.exit s') => some s'
    | none => none

end PanZk.Zkvm.SbpfWordSem
