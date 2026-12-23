-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SbpfChipletSound.Statement
import PanZk.Zkvm.SbpfChipletSound.Div

/-!
# `PanZk.Zkvm.SbpfChipletSound.Slot`: a decoded slot is the word machine's instruction

`kindOf` is `SbpfWordSem.decode` without the operands: the kind of instruction an opcode is in a version.
`decode_kind`: `decode` is `kindOf`, then `Kind.build`, which fills in the operands and refuses what no slot
of the kind may hold. `ctlOf_kind`: the opcode table has that kind's control word.

`SlotFacts`: what `slotD` says of its cell when the region it names exists, field by field: the flags, the
operand indices, the immediate, the successor and the bounds that were checked.
-/

namespace PanZk.Zkvm.SbpfChipletSound

open PanZk.Zkvm.SbpfChiplets (ctlOf ctlSys reg rNone rAlu rShift rMul rDiv rBranch rCall rMem rEndian rSys b)
open PanZk.Zkvm.SbpfChipletDecode
open PanZk.Zkvm.SbpfWordSem

set_option autoImplicit false
set_option maxRecDepth 4000

/-! ## Kinds -/

inductive Kind where
  | alu (is32 isImm : Bool) (op : AluOp)
  | endian (big : Bool)
  | lddw
  | ldx (w : MemWidth)
  | stx (w : MemWidth)
  | stImm (w : MemWidth)
  | ja
  | jcc (is32 isImm : Bool) (c : JmpCond)
  | call
  | callx
  | exit
  deriving DecidableEq, Repr

/-- The kind of instruction opcode `opc` is in version `ver`. -/
def kindOf (ver : Version) (opc : Nat) : Option Kind :=
  let mem (x : Kind) : Option Kind := if ver.moveMemClasses then none else some x
  let pqrOrJ (pq j : Kind) : Option Kind :=
    if ver.enablePqr then some pq else if ver.enableJmp32 then some j else none
  let j32 (j : Kind) : Option Kind := if ver.enableJmp32 then some j else none
  let pqr (x : Kind) : Option Kind := if ver.enablePqr then some x else none
  match opc with
  | 0x18 =>
    if ver.disableLddw then none else some .lddw
  | 0x71 => mem (.ldx .b1)
  | 0x69 => mem (.ldx .b2)
  | 0x61 => mem (.ldx .b4)
  | 0x79 => mem (.ldx .b8)
  | 0x73 => mem (.stx .b1)
  | 0x6b => mem (.stx .b2)
  | 0x63 => mem (.stx .b4)
  | 0x7b => mem (.stx .b8)
  | 0x72 => mem (.stImm .b1)
  | 0x6a => mem (.stImm .b2)
  | 0x62 => mem (.stImm .b4)
  | 0x7a => mem (.stImm .b8)
  | 0x04 => some (.alu true true .add)
  | 0x14 => some (.alu true true .sub)
  | 0x24 => if ver.enablePqr then none else some (.alu true true .mul)
  | 0x34 => if ver.enablePqr then none else some (.alu true true .div)
  | 0x44 => some (.alu true true .or)
  | 0x54 => some (.alu true true .and)
  | 0x64 => some (.alu true true .lsh)
  | 0x74 => some (.alu true true .rsh)
  | 0x84 => if ver.disableNeg then none else some (.alu true true .neg)
  | 0x94 => if ver.enablePqr then none else some (.alu true true .mod)
  | 0xa4 => some (.alu true true .xor)
  | 0xb4 => some (.alu true true .mov)
  | 0xc4 => some (.alu true true .arsh)
  | 0x0c => some (.alu true false .add)
  | 0x1c => some (.alu true false .sub)
  | 0x2c => if ver.moveMemClasses then some (.ldx .b1) else some (.alu true false .mul)
  | 0x3c => if ver.moveMemClasses then some (.ldx .b2) else some (.alu true false .div)
  | 0x4c => some (.alu true false .or)
  | 0x5c => some (.alu true false .and)
  | 0x6c => some (.alu true false .lsh)
  | 0x7c => some (.alu true false .rsh)
  | 0x8c => if ver.moveMemClasses then some (.ldx .b4) else none
  | 0x9c => if ver.moveMemClasses then some (.ldx .b8) else some (.alu true false .mod)
  | 0xac => some (.alu true false .xor)
  | 0xbc => some (.alu true false .mov)
  | 0xcc => some (.alu true false .arsh)
  | 0x07 => some (.alu false true .add)
  | 0x17 => some (.alu false true .sub)
  | 0x27 => if ver.moveMemClasses then some (.stImm .b1) else some (.alu false true .mul)
  | 0x37 => if ver.moveMemClasses then some (.stImm .b2) else some (.alu false true .div)
  | 0x47 => some (.alu false true .or)
  | 0x57 => some (.alu false true .and)
  | 0x67 => some (.alu false true .lsh)
  | 0x77 => some (.alu false true .rsh)
  | 0x87 => if ver.moveMemClasses then some (.stImm .b4) else some (.alu false true .neg)
  | 0x97 => if ver.moveMemClasses then some (.stImm .b8) else some (.alu false true .mod)
  | 0xa7 => some (.alu false true .xor)
  | 0xb7 => some (.alu false true .mov)
  | 0xc7 => some (.alu false true .arsh)
  | 0xf7 => if ver.disableLddw then some (.alu false true .hor64) else none
  | 0x0f => some (.alu false false .add)
  | 0x1f => some (.alu false false .sub)
  | 0x2f => if ver.moveMemClasses then some (.stx .b1) else some (.alu false false .mul)
  | 0x3f => if ver.moveMemClasses then some (.stx .b2) else some (.alu false false .div)
  | 0x4f => some (.alu false false .or)
  | 0x5f => some (.alu false false .and)
  | 0x6f => some (.alu false false .lsh)
  | 0x7f => some (.alu false false .rsh)
  | 0x8f => if ver.moveMemClasses then some (.stx .b4) else none
  | 0x9f => if ver.moveMemClasses then some (.stx .b8) else some (.alu false false .mod)
  | 0xaf => some (.alu false false .xor)
  | 0xbf => some (.alu false false .mov)
  | 0xcf => some (.alu false false .arsh)
  | 0x16 => j32 (.jcc true true .eq)
  | 0x1e => j32 (.jcc true false .eq)
  | 0x26 => j32 (.jcc true true .gt)
  | 0x2e => j32 (.jcc true false .gt)
  | 0x36 => pqrOrJ (.alu false true .uhmul) (.jcc true true .ge)
  | 0x3e => pqrOrJ (.alu false false .uhmul) (.jcc true false .ge)
  | 0x46 => pqrOrJ (.alu true true .div) (.jcc true true .set)
  | 0x4e => pqrOrJ (.alu true false .div) (.jcc true false .set)
  | 0x56 => pqrOrJ (.alu false true .div) (.jcc true true .ne)
  | 0x5e => pqrOrJ (.alu false false .div) (.jcc true false .ne)
  | 0x66 => pqrOrJ (.alu true true .mod) (.jcc true true .sgt)
  | 0x6e => pqrOrJ (.alu true false .mod) (.jcc true false .sgt)
  | 0x76 => pqrOrJ (.alu false true .mod) (.jcc true true .sge)
  | 0x7e => pqrOrJ (.alu false false .mod) (.jcc true false .sge)
  | 0x86 => pqr (.alu true true .mul)
  | 0x8e => pqr (.alu true false .mul)
  | 0x96 => pqr (.alu false true .mul)
  | 0x9e => pqr (.alu false false .mul)
  | 0xa6 => j32 (.jcc true true .lt)
  | 0xae => j32 (.jcc true false .lt)
  | 0xb6 => pqrOrJ (.alu false true .shmul) (.jcc true true .le)
  | 0xbe => pqrOrJ (.alu false false .shmul) (.jcc true false .le)
  | 0xc6 => pqrOrJ (.alu true true .sdiv) (.jcc true true .slt)
  | 0xce => pqrOrJ (.alu true false .sdiv) (.jcc true false .slt)
  | 0xd6 => pqrOrJ (.alu false true .sdiv) (.jcc true true .sle)
  | 0xde => pqrOrJ (.alu false false .sdiv) (.jcc true false .sle)
  | 0xe6 => pqr (.alu true true .smod)
  | 0xee => pqr (.alu true false .smod)
  | 0xf6 => pqr (.alu false true .smod)
  | 0xfe => pqr (.alu false false .smod)
  | 0xd4 => if ver.disableLe then none else some (.endian false)
  | 0xdc => some (.endian true)
  | 0x05 => some .ja
  | 0x15 => some (.jcc false true .eq)
  | 0x25 => some (.jcc false true .gt)
  | 0x35 => some (.jcc false true .ge)
  | 0x45 => some (.jcc false true .set)
  | 0x55 => some (.jcc false true .ne)
  | 0x65 => some (.jcc false true .sgt)
  | 0x75 => some (.jcc false true .sge)
  | 0xa5 => some (.jcc false true .lt)
  | 0xb5 => some (.jcc false true .le)
  | 0xc5 => some (.jcc false true .slt)
  | 0xd5 => some (.jcc false true .sle)
  | 0x1d => some (.jcc false false .eq)
  | 0x2d => some (.jcc false false .gt)
  | 0x3d => some (.jcc false false .ge)
  | 0x4d => some (.jcc false false .set)
  | 0x5d => some (.jcc false false .ne)
  | 0x6d => some (.jcc false false .sgt)
  | 0x7d => some (.jcc false false .sge)
  | 0xad => some (.jcc false false .lt)
  | 0xbd => some (.jcc false false .le)
  | 0xcd => some (.jcc false false .slt)
  | 0xdd => some (.jcc false false .sle)
  | 0x85 => some .call
  | 0x8d => some .callx
  | 0x95 => some .exit
  | _ => none

/-- The instruction of a kind in a slot with the fields `f`; `none` where no slot of the kind may hold them. -/
def Kind.build (ver : Version) (n pc raw raw2 : Word) (f : Fields) : Kind → Option Insn
  | .alu false true op => some (.alu64Imm op f.dst (if op = .neg then 0#32 else f.imm))
  | .alu false false op => some (.alu64Reg op f.dst f.src)
  | .alu true true op => some (.alu32Imm op f.dst (if op = .neg then 0#32 else f.imm))
  | .alu true false op => some (.alu32Reg op f.dst f.src)
  | .endian big =>
    if f.imm = 16#32 then some (.endian (if big then .be16 else .le16) f.dst)
    else if f.imm = 32#32 then some (.endian (if big then .be32 else .le32) f.dst)
    else if f.imm = 64#32 then some (.endian (if big then .be64 else .le64) f.dst) else none
  | .lddw => if pc + 1#64 < n ∧ (fields raw2).opc = 0 then some (.lddw f.dst (lddwImm raw raw2)) else none
  | .ldx w => some (.ldx w f.dst f.src f.off)
  | .stx w => some (.stx w f.dst f.src f.off)
  | .stImm w => some (.stImm w f.dst f.off f.imm)
  | .ja => some (.ja f.off)
  | .jcc false true c => some (.jcc64Imm c f.dst f.off f.imm)
  | .jcc false false c => some (.jcc64Reg c f.dst f.src f.off)
  | .jcc true true c => some (.jcc32Imm c f.dst f.off f.imm)
  | .jcc true false c => some (.jcc32Reg c f.dst f.src f.off)
  | .call =>
    if f.src = 1 then
      if pc + 1#64 + sext32 f.imm < n then some (.callImm (pc + 1#64 + sext32 f.imm)) else none
    else if f.src = 0 ∨ !ver.staticSyscalls then some (.callSyscall f.imm)
    else none
  | .callx =>
    if ver.callxUsesDst then some (.callReg f.dst)
    else if ver.callxUsesSrc then some (.callReg f.src)
    else if f.imm < 16#32 then some (.callReg f.imm.toNat) else none
  | .exit => some .exit

theorem forall_lt256 {P : Nat → Prop} (h : ∀ a < 16, ∀ b < 16, P (16 * a + b)) (i : Nat) (hi : i < 256) : P i := by
  have := h (i / 16) (by omega) (i % 16) (by omega)
  rwa [Nat.div_add_mod] at this

theorem forall_lt16 {P : Nat → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) (h4 : P 4) (h5 : P 5) (h6 : P 6)
    (h7 : P 7) (h8 : P 8) (h9 : P 9) (h10 : P 10) (h11 : P 11) (h12 : P 12) (h13 : P 13) (h14 : P 14) (h15 : P 15) :
    ∀ k < 16, P k
  | 0, _ => h0 | 1, _ => h1 | 2, _ => h2 | 3, _ => h3 | 4, _ => h4 | 5, _ => h5 | 6, _ => h6 | 7, _ => h7
  | 8, _ => h8 | 9, _ => h9 | 10, _ => h10 | 11, _ => h11 | 12, _ => h12 | 13, _ => h13 | 14, _ => h14 | 15, _ => h15
  | _ + 16, h => absurd h (by omega)

theorem fields_opc_lt (raw : Word) : (fields raw).opc < 256 := (raw.extractLsb' 0 8).isLt

/-- **`decode` is the kind, then its operands.** -/
theorem decode_kind (ver : Version) (n pc raw raw2 : Word) :
    decode ver n pc raw raw2 = (kindOf ver (fields raw).opc).bind (Kind.build ver n pc raw raw2 (fields raw)) := by
  unfold decode
  have h := fields_opc_lt raw
  generalize fields raw = f at h ⊢
  obtain ⟨opc, dst, sr, off, imm⟩ := f
  dsimp only at h ⊢
  revert opc
  refine forall_lt256 ?_
  refine forall_lt16 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    refine forall_lt16 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> cases ver <;> rfl

/-! ## Control words -/

/-- An instruction of the kind: the control word does not depend on the operands. -/
def Kind.rep : Kind → Insn
  | .alu false true op => .alu64Imm op 0 0#32
  | .alu false false op => .alu64Reg op 0 0
  | .alu true true op => .alu32Imm op 0 0#32
  | .alu true false op => .alu32Reg op 0 0
  | .endian big => .endian (if big then .be16 else .le16) 0
  | .lddw => .lddw 0 0#64
  | .ldx w => .ldx w 0 0 0#16
  | .stx w => .stx w 0 0 0#16
  | .stImm w => .stImm w 0 0#16 0#32
  | .ja => .ja 0#16
  | .jcc false true c => .jcc64Imm c 0 0#16 0#32
  | .jcc false false c => .jcc64Reg c 0 0 0#16
  | .jcc true true c => .jcc32Imm c 0 0#16 0#32
  | .jcc true false c => .jcc32Reg c 0 0 0#16
  | .call => .callImm 0#64
  | .callx => .callReg 0
  | .exit => .exit

def Kind.ctl (ver : Version) (k : Kind) : Word := BitVec.ofNat 64 (ctlOfInsn ver k.rep)

/-- The region of an ALU operation. -/
def aluRegion : AluOp → Nat
  | .add | .sub | .neg | .or | .and | .xor | .mov | .hor64 => rAlu
  | .lsh | .rsh | .arsh => rShift
  | .mul | .uhmul | .shmul => rMul
  | .div | .mod | .sdiv | .smod => rDiv

def Kind.region : Kind → Nat
  | .alu _ _ op => aluRegion op
  | .endian _ => rEndian
  | .lddw => rAlu
  | .ldx _ | .stx _ | .stImm _ => rMem
  | .ja | .jcc .. => rBranch
  | .call | .callx | .exit => rCall

/-- What the control word of a kind asks of the decoder, bits 6 to 9 and 32 to 45. -/
structure Asks where
  aSrc : Bool := false
  aImm : Bool := false
  bSrc : Bool := false
  bImm : Bool := false
  iZext : Bool := false
  iHigh : Bool := false
  iLddw : Bool := false
  iZero : Bool := false
  needNext : Bool := true
  jOff : Bool := false
  jImm : Bool := false
  hOff : Bool := false
  srcOne : Bool := false
  aImmReg : Bool := false
  aBelow10 : Bool := false
  srcSys : Bool := false
  deriving DecidableEq

def asks (c : Word) : Asks where
  aSrc := c.getLsbD 6
  aImm := c.getLsbD 7
  bSrc := c.getLsbD 8
  bImm := c.getLsbD 9
  iZext := c.getLsbD 32
  iHigh := c.getLsbD 33
  iLddw := c.getLsbD 34
  iZero := c.getLsbD 35
  needNext := c.getLsbD 38
  jOff := c.getLsbD 39
  jImm := c.getLsbD 40
  hOff := c.getLsbD 41
  srcOne := c.getLsbD 42
  aImmReg := c.getLsbD 43
  aBelow10 := c.getLsbD 44
  srcSys := c.getLsbD 45

def Kind.asks (ver : Version) : Kind → Asks
  | .alu is32 isImm op =>
    { bSrc := !isImm, bImm := isImm, iZext := (aluFamily ver op is32 isImm).testBit 32, iHigh := op == .hor64, iZero := op == .neg }
  | .endian _ => { iZext := true }
  | .lddw => { bImm := true, iLddw := true }
  | .ldx _ => { aSrc := true, hOff := true }
  | .stx _ => { bSrc := true, hOff := true }
  | .stImm _ => { bImm := true, hOff := true }
  | .ja => { aImm := true, bImm := true, needNext := false, jOff := true }
  | .jcc _ isImm c =>
    let swap := (condFamily c).2
    { aSrc := swap && !isImm, aImm := swap && isImm, bSrc := !swap && !isImm, bImm := !swap && isImm, jOff := true }
  | .call => { jImm := true, srcOne := true, srcSys := !ver.staticSyscalls }
  | .callx => { aSrc := ver.callxUsesSrc, aImmReg := !ver.callxUsesDst && !ver.callxUsesSrc, aBelow10 := true }
  | .exit => { needNext := false }

/-- The combinations of width, operand and operation the opcodes have. -/
def aluOk (ver : Version) (is32 isImm : Bool) (op : AluOp) : Bool :=
  (op != .neg || isImm) && (op != .hor64 || (isImm && !is32)) && ((op != .uhmul && op != .shmul) || !is32) &&
    ((aluFamily ver op is32 isImm).testBit 32 == (op == .uhmul && isImm) ||
      (op == .div || op == .mod) && ((aluFamily ver op is32 isImm).testBit 32 == (isImm && ver.enablePqr && !is32)))

def Kind.check (ver : Version) (k : Kind) : Bool :=
  decide (SbpfChipletSound.asks (k.ctl ver) = k.asks ver) &&
    decide ((k.ctl ver >>> 1 &&& 31#64) = BitVec.ofNat 64 k.region) &&
    (match k with
     | .alu is32 isImm op => aluOk ver is32 isImm op &&
        (List.range 7).all fun i => (k.ctl ver).getLsbD (14 + i) == (BitVec.ofNat 64 (aluFamily ver op is32 isImm)).getLsbD (14 + i)
     | .lddw => (List.range 7).all fun i => (k.ctl ver).getLsbD (14 + i) == (BitVec.ofNat 64 (aluFamily ver .mov false true)).getLsbD (14 + i)
     | .endian big => (k.ctl ver).getLsbD 14 == big
     | _ => true)

/-- The opcode table at one version and opcode: the kind's control word, which passes `Kind.check`. -/
def tableOk (v : Version) (opc : Nat) : Bool :=
  match kindOf v opc with
  | some k => decide (BitVec.ofNat 64 (ctlOf v.toWord.toNat opc) = k.ctl v) && k.check v
  | none => decide (BitVec.ofNat 64 (ctlOf v.toWord.toNat opc) = BitVec.ofNat 64 (reg rNone))

theorem table_ok : ∀ v ∈ versions, ∀ opc < 256, tableOk v opc = true := by decide +kernel

/-- **The opcode table has the kind's control word**, and that word asks what `Kind.asks` says. -/
theorem ctlOf_kind (v : Version) {opc : Nat} (h : opc < 256) :
    (∀ k, kindOf v opc = some k → BitVec.ofNat 64 (ctlOf v.toWord.toNat opc) = k.ctl v ∧ k.check v = true) ∧
    (kindOf v opc = none → BitVec.ofNat 64 (ctlOf v.toWord.toNat opc) = BitVec.ofNat 64 (reg rNone)) := by
  have := table_ok v (by cases v <;> simp [versions]) opc h
  unfold tableOk at this
  constructor
  · intro k hk; rw [hk] at this
    simpa only [Bool.and_eq_true, decide_eq_true_eq] using this
  · intro hk; rw [hk] at this
    simpa only [decide_eq_true_eq] using this

theorem ctl_build {ver : Version} {n pc raw raw2 : Word} {f : Fields} {k : Kind} {i : Insn}
    (h : k.build ver n pc raw raw2 f = some i) (hk : k ≠ .call) : BitVec.ofNat 64 (ctlOfInsn ver i) = k.ctl ver := by
  unfold Kind.ctl
  cases k with
  | alu a c op => cases a <;> cases c <;> cases h <;> cases op <;> rfl
  | jcc a c cond => cases a <;> cases c <;> cases h <;> rfl
  | endian big =>
    simp only [Kind.build] at h
    split at h
    · cases h; cases big <;> rfl
    · split at h
      · cases h; cases big <;> rfl
      · split at h
        · cases h; cases big <;> rfl
        · cases h
  | lddw => simp only [Kind.build] at h; split at h <;> cases h; rfl
  | call => exact absurd rfl hk
  | callx =>
    simp only [Kind.build] at h
    split at h
    · cases h; rfl
    · split at h
      · cases h; rfl
      · split at h <;> cases h; rfl
  | _ => cases h; rfl

/-! ## The bits of a decoded cell -/

private theorem fldMask_bit : ∀ i < 64, (0x3C0#64).getLsbD i = decide (6 ≤ i ∧ i < 10) := by decide
private theorem keepMask_bit : ∀ i < 64, (0xFFFFC03F#64).getLsbD i = decide (i < 6 ∨ 14 ≤ i ∧ i < 32) := by decide
private theorem mask15_bit : ∀ i < 64, (15#64).getLsbD i = decide (i < 4) := by decide
private theorem mask31_bit : ∀ i < 64, (31#64).getLsbD i = decide (i < 5) := by decide

/-- An operand field: a register number at bits 6 to 9. -/
def fldW (raw : Word) (s : Nat) : Word := raw >>> s &&& 0x3C0#64

theorem fldW_eq (raw : Word) (s : Nat) : fldW raw s = ((raw.extractLsb' (s + 6) 4).setWidth 64) <<< 6 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  unfold fldW
  rw [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, fldMask_bit i hi, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_extractLsb']
  by_cases h6 : 6 ≤ i
  · by_cases h10 : i < 10
    · simp [h6, h10, hi, show ¬ i < 6 by omega, show i - 6 < 4 by omega, show i - 6 < 64 by omega,
        show s + 6 + (i - 6) = s + i by omega]
    · simp [h10, show ¬ i - 6 < 4 by omega]
  · simp [h6, show i < 6 by omega]

theorem fldW_nat (raw : Word) (s : Nat) : (fldW raw s).toNat = 64 * (raw.extractLsb' (s + 6) 4).toNat := by
  rw [fldW_eq, BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, Nat.shiftLeft_eq]
  have := (raw.extractLsb' (s + 6) 4).isLt
  omega

/-- A number at bits 6 to 9. -/
def IsFld (a : Word) : Prop := ∀ i < 64, a.getLsbD i = true → 6 ≤ i ∧ i < 10

theorem isFld_fldW (raw : Word) (s : Nat) : IsFld (fldW raw s) := by
  intro i hi h
  unfold fldW at h
  rw [BitVec.getLsbD_and, fldMask_bit i hi, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.2

theorem isFld_imm : IsFld 0x2C0#64 := by unfold IsFld; decide

/-- The flag word of a slot. -/
def flagD (c a y hi : Word) : Word := (c &&& 0xFFFFC03F#64) ^^^ a ^^^ y <<< 4 ^^^ hi <<< 32

theorem flagD_bit (c hi : Word) {a y : Word} (ha : IsFld a) (hy : IsFld y) {i : Nat} (h : i < 64) :
    (flagD c a y hi).getLsbD i =
      if i < 6 then c.getLsbD i else if i < 10 then a.getLsbD i else if i < 14 then y.getLsbD (i - 4)
      else if i < 32 then c.getLsbD i else hi.getLsbD (i - 32) := by
  unfold flagD
  rw [BitVec.getLsbD_xor, BitVec.getLsbD_xor, BitVec.getLsbD_xor, BitVec.getLsbD_and, keepMask_bit i h,
    BitVec.getLsbD_shiftLeft, BitVec.getLsbD_shiftLeft]
  have na : ¬ (6 ≤ i ∧ i < 10) → a.getLsbD i = false := fun hn => by
    cases e : a.getLsbD i
    · rfl
    · exact absurd (ha i h e) hn
  have ny : ¬ (10 ≤ i ∧ i < 14) → 4 ≤ i → y.getLsbD (i - 4) = false := fun hn h4 => by
    cases e : y.getLsbD (i - 4)
    · rfl
    · have := hy (i - 4) (by omega) e; omega
  by_cases h1 : i < 6
  · rw [na (by omega)]
    by_cases h4 : i < 4
    · simp [h, h1, h4, show i < 32 by omega]
    · rw [ny (by omega) (by omega)]; simp [h, h1, h4, show i < 32 by omega]
  · by_cases h2 : i < 10
    · rw [ny (by omega) (by omega)]; simp [h, h1, h2, show i < 32 by omega, show ¬ 14 ≤ i by omega]
    · rw [na (by omega)]
      by_cases h3 : i < 14
      · simp [h, h1, h2, h3, show i < 32 by omega, show ¬ 14 ≤ i by omega, show ¬ i < 4 by omega]
      · rw [ny (by omega) (by omega)]
        by_cases h5 : i < 32
        · simp [h, h1, h2, h3, h5, show 14 ≤ i by omega]
        · simp [h, h1, h2, h3, h5]

section
variable (c hi : Word) {a y : Word} (ha : IsFld a) (hy : IsFld y)
include ha hy

theorem flagD_region : flagD c a y hi >>> 1 &&& 31#64 = c >>> 1 &&& 31#64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i h
  rw [BitVec.getLsbD_and, BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_ushiftRight, mask31_bit i h]
  by_cases h5 : i < 5
  · rw [flagD_bit c hi ha hy (by omega)]; simp [show 1 + i < 6 by omega]
  · simp [h5]

theorem flagD_idx6 : 64 * (flagD c a y hi >>> 6 &&& 15#64).toNat = a.toNat := by
  have : a = (flagD c a y hi >>> 6 &&& 15#64) <<< 6 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i h
    rw [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight]
    by_cases h6 : 6 ≤ i ∧ i < 10
    · rw [mask15_bit _ (by omega), flagD_bit c hi ha hy (by omega), show 6 + (i - 6) = i by omega]
      simp [h, h6.2, show ¬ i < 6 by omega, show i - 6 < 4 by omega]
    · have e : a.getLsbD i = false := by
        cases e : a.getLsbD i
        · rfl
        · exact absurd (ha i h e) h6
      rw [e]
      by_cases h7 : i < 6
      · simp [h7]
      · rw [mask15_bit _ (by omega)]; simp [show ¬ i - 6 < 4 by omega]
  have h15 : (flagD c a y hi >>> 6 &&& 15#64).toNat < 16 := by
    rw [BitVec.toNat_and]; exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
  have e := congrArg BitVec.toNat this
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq] at e
  omega

theorem flagD_idx10 : 64 * (flagD c a y hi >>> 10 &&& 15#64).toNat = y.toNat := by
  have : y = (flagD c a y hi >>> 10 &&& 15#64) <<< 6 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i h
    rw [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight]
    by_cases h6 : 6 ≤ i ∧ i < 10
    · rw [mask15_bit _ (by omega), flagD_bit c hi ha hy (by omega), show 10 + (i - 6) - 4 = i by omega]
      simp [h, show ¬ i < 6 by omega, show i - 6 < 4 by omega, show ¬ 10 + (i - 6) < 6 by omega, show ¬ 10 + (i - 6) < 10 by omega,
        show 10 + (i - 6) < 14 by omega]
    · have e : y.getLsbD i = false := by
        cases e : y.getLsbD i
        · rfl
        · exact absurd (hy i h e) h6
      rw [e]
      by_cases h7 : i < 6
      · simp [h7]
      · rw [mask15_bit _ (by omega)]; simp [show ¬ i - 6 < 4 by omega]
  have h15 : (flagD c a y hi >>> 10 &&& 15#64).toNat < 16 := by
    rw [BitVec.toNat_and]; exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
  have e := congrArg BitVec.toNat this
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq] at e
  omega

theorem flagD_high (h32 : hi.toNat < 2 ^ 32) : flagD c a y hi >>> 32 = hi := by
  apply BitVec.eq_of_getLsbD_eq
  intro i h
  rw [BitVec.getLsbD_ushiftRight]
  by_cases h5 : i < 32
  · rw [flagD_bit c hi ha hy (by omega)]
    simp [show ¬ 32 + i < 6 by omega, show ¬ 32 + i < 10 by omega, show ¬ 32 + i < 14 by omega, show ¬ 32 + i < 32 by omega]
  · rw [BitVec.getLsbD_of_ge (flagD c a y hi) (32 + i) (by omega)]
    rw [← BitVec.testBit_toNat]
    exact (Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h32 (Nat.pow_le_pow_right (by decide) (by omega)))).symm

/-- A signed half word in the high half comes back by an arithmetic shift. -/
theorem flagD_off (o : BitVec 16) (e : hi = sext16 o) : (flagD c a y hi).sshiftRight 32 = sext16 o := by
  apply BitVec.eq_of_getLsbD_eq
  intro i h
  rw [BitVec.getLsbD_sshiftRight, BitVec.msb_eq_getLsbD_last]
  have hb : ∀ j < 64, hi.getLsbD j = if j < 16 then o.getLsbD j else o.msb := fun j hj => by
    rw [e]; unfold sext16; rw [BitVec.getLsbD_signExtend]; simp [hj]
  rw [← e, hb i h]
  by_cases h5 : 32 + i < 64
  · rw [flagD_bit c hi ha hy h5]
    simp only [show ¬ 32 + i < 6 by omega, show ¬ 32 + i < 10 by omega, show ¬ 32 + i < 14 by omega,
      show ¬ 32 + i < 32 by omega, ↓reduceIte, show 32 + i - 32 = i by omega, h5]
    rw [hb i h]
    simp [show ¬ 64 ≤ i by omega]
  · rw [ite_eq_right h5, flagD_bit c hi ha hy (show 64 - 1 < 64 by omega)]
    simp only [show ¬ (64 - 1 < 6) by omega, show ¬ (64 - 1 < 10) by omega, show ¬ (64 - 1 < 14) by omega,
      show ¬ (64 - 1 < 32) by omega, ↓reduceIte, show 64 - 1 - 32 = 31 by omega]
    rw [hb 31 (by omega)]
    simp [show ¬ 64 ≤ i by omega, show ¬ i < 16 by omega]

end

/-! ## The immediate -/

theorem imm_zext (raw : Word) : raw >>> 32 = (fields raw).imm.setWidth 64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i h
  show _ = ((raw.extractLsb' 32 32).setWidth 64).getLsbD i
  rw [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb']
  by_cases h5 : i < 32
  · simp [h, h5]
  · simp [h5]; exact BitVec.getLsbD_of_ge _ _ (by omega)

theorem imm_sext (raw : Word) : raw.sshiftRight 32 = sext32 (fields raw).imm := by
  apply BitVec.eq_of_getLsbD_eq
  intro i h
  show _ = ((raw.extractLsb' 32 32).signExtend 64).getLsbD i
  rw [BitVec.getLsbD_sshiftRight, BitVec.getLsbD_signExtend, BitVec.msb_eq_getLsbD_last, BitVec.msb_eq_getLsbD_last,
    BitVec.getLsbD_extractLsb', BitVec.getLsbD_extractLsb']
  by_cases h5 : i < 32
  · simp [h, h5, show ¬ 64 ≤ i by omega, show 32 + i < 64 by omega]
  · simp [h, h5, show ¬ 64 ≤ i by omega, show ¬ 32 + i < 64 by omega]

theorem off_sext (raw : Word) : (raw <<< 32).sshiftRight 48 = sext16 (fields raw).off := by
  apply BitVec.eq_of_getLsbD_eq
  intro i h
  show _ = ((raw.extractLsb' 16 16).signExtend 64).getLsbD i
  rw [BitVec.getLsbD_sshiftRight, BitVec.getLsbD_signExtend, BitVec.msb_eq_getLsbD_last, BitVec.msb_eq_getLsbD_last,
    BitVec.getLsbD_extractLsb', BitVec.getLsbD_extractLsb', BitVec.getLsbD_shiftLeft, BitVec.getLsbD_shiftLeft]
  by_cases h5 : i < 16
  · simp [h, h5, show ¬ 64 ≤ i by omega, show 48 + i < 64 by omega, show ¬ 48 + i < 32 by omega,
      show 48 + i - 32 = 16 + i by omega]
  · simp [h, h5, show ¬ 64 ≤ i by omega, show ¬ 48 + i < 64 by omega]

private theorem highMask_bit : ∀ i < 64, (0xFFFFFFFF00000000#64).getLsbD i = decide (32 ≤ i) := by decide

theorem imm_high (raw : Word) : raw &&& 0xFFFFFFFF00000000#64 = zext32 (sext32 (fields raw).imm) <<< 32 := by
  rw [zext32_sext32, ← imm_zext]
  apply BitVec.eq_of_getLsbD_eq
  intro i h
  rw [BitVec.getLsbD_and, highMask_bit i h, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight]
  by_cases h5 : 32 ≤ i
  · simp [h, h5, show ¬ i < 32 by omega, show 32 + (i - 32) = i by omega]
  · simp [h5, show i < 32 by omega]

theorem imm_lddw (raw raw2 : Word) : raw >>> 32 ^^^ (raw2 &&& 0xFFFFFFFF00000000#64) = lddwImm raw raw2 := by
  unfold lddwImm
  apply BitVec.eq_of_getLsbD_eq
  intro i h
  rw [BitVec.getLsbD_xor, BitVec.getLsbD_or, BitVec.getLsbD_and, highMask_bit i h, BitVec.getLsbD_ushiftRight]
  by_cases h5 : 32 ≤ i
  · rw [BitVec.getLsbD_of_ge raw (32 + i) (by omega)]; simp
  · simp [h5]

/-- The immediate of a decoded slot. -/
theorem immD_eq (c raw raw2 : Word) : immD c raw raw2 =
    let q := asks c
    let y := sext32 (fields raw).imm
    if q.iZero then 0#64 else if q.iLddw then lddwImm raw raw2 else if q.iHigh then zext32 y <<< 32
    else if q.iZext then zext32 y else y := by
  unfold immD asks
  rw [imm_lddw, imm_high, imm_zext, imm_sext, zext32_sext32]
  dsimp only
  rw [zext32_sext32]

/-! ## The slot -/

/-- What a decoded cell `d` of slot `i` says when it does not name the empty region: `c` is the control
word, `raw` and `raw2` the words of the slot and the next. -/
structure SlotFacts (c raw raw2 i n : Word) (loc : Loc) (d : Word) : Prop where
  flag : ∀ k, 14 ≤ k → k < 32 → d.getLsbD k = c.getLsbD k
  bit0 : d.getLsbD 0 = c.getLsbD 0
  region : d >>> 1 &&& 31#64 = c >>> 1 &&& 31#64
  a : (d >>> 6 &&& 15#64).toNat = if (asks c).aImm then 11 else if (asks c).aSrc then (fields raw).src
    else if (asks c).aImmReg then (fields raw).imm.toNat % 16 else (fields raw).dst
  y : (d >>> 10 &&& 15#64).toNat = if (asks c).bImm then 11 else if (asks c).bSrc then (fields raw).src else (fields raw).dst
  dst : (fields raw).dst ≤ 10
  src : (fields raw).src ≤ 10
  next : (asks c).needNext = true → i + 1#64 < n
  next2 : (asks c).iLddw = true → (asks c).needNext = true → i + 2#64 < n
  jump : ((asks c).jOff || (asks c).jImm) = true →
    i + 1#64 + (if (asks c).jImm then sext32 (fields raw).imm else sext16 (fields raw).off) < n
  one : (asks c).srcOne = true → (fields raw).src = 1
  below : (asks c).aBelow10 = true → (if (asks c).aSrc then (fields raw).src
    else if (asks c).aImmReg then (fields raw).imm.toNat % 16 else (fields raw).dst) < 10
  immReg : (asks c).aImmReg = true → (fields raw).imm < 16#32
  lddw : (asks c).iLddw = true → (fields raw2).opc = 0
  succ : (asks c).hOff = false → ((asks c).jOff || (asks c).jImm) = true →
    loc.At (d >>> 32) (i + 1#64 + (if (asks c).jImm then sext32 (fields raw).imm else sext16 (fields raw).off))
  fall : (asks c).hOff = false → ((asks c).jOff || (asks c).jImm) = false → (asks c).needNext = true →
    loc.At (d >>> 32) (if (asks c).iLddw then i + 2#64 else i + 1#64)
  off : (asks c).hOff = true → d.sshiftRight 32 = sext16 (fields raw).off

theorem opc_low (raw : Word) : (raw &&& 0xFF#64).toNat = (fields raw).opc := by
  show _ = (raw.extractLsb' 0 8).toNat
  rw [BitVec.toNat_and, BitVec.extractLsb'_toNat, Nat.shiftRight_zero]
  exact Nat.and_two_pow_sub_one_eq_mod raw.toNat 8

theorem slot_facts {c raw raw2 i n dec d : Word} (hb : dec.toNat + n.toNat < 2 ^ 32) (hi : i < n)
    (h : d = (slotD c raw raw2 i n dec).1) (hr : d >>> 1 &&& 31#64 ≠ 31#64) : SlotFacts c raw raw2 i n (.whole dec) d := by
  have hi' : i.toNat < n.toNat := hi
  unfold slotD at h
  dsimp only at h
  cases hbad : badD c raw raw2 n (flds c raw) (tgt c raw i dec) with
  | true => rw [hbad] at h; rw [h, ite_eq_left rfl] at hr; exact absurd (by decide) hr
  | false =>
  rw [hbad] at h
  simp only [Bool.false_eq_true, ↓reduceIte] at h
  change d = flagD c (flds c raw).a (flds c raw).y (tgt c raw i dec).hi at h
  have edst : (flds c raw).dst = fldW raw 2 := rfl
  have esr : (flds c raw).sr = fldW raw 6 := rfl
  have ea : (flds c raw).aReg = if (asks c).aSrc then fldW raw 6 else if (asks c).aImmReg then fldW raw 26 else fldW raw 2 := rfl
  have eA : (flds c raw).a = if (asks c).aImm then 0x2C0#64 else (flds c raw).aReg := rfl
  have eY : (flds c raw).y = if (asks c).bImm then 0x2C0#64 else if (asks c).bSrc then fldW raw 6 else fldW raw 2 := rfl
  have ndst : (fldW raw 2).toNat = 64 * (fields raw).dst := fldW_nat raw 2
  have nsr : (fldW raw 6).toNat = 64 * (fields raw).src := fldW_nat raw 6
  have nir : (fldW raw 26).toNat = 64 * ((fields raw).imm.toNat % 16) := by
    rw [fldW_nat]
    show 64 * (raw.extractLsb' 32 4).toNat = 64 * ((raw.extractLsb' 32 32).toNat % 16)
    rw [BitVec.extractLsb'_toNat, BitVec.extractLsb'_toNat]; omega
  have fr : IsFld (flds c raw).aReg := by
    rw [ea]; split
    · exact isFld_fldW _ _
    · split <;> exact isFld_fldW _ _
  have fa : IsFld (flds c raw).a := by
    rw [eA]; split
    · exact isFld_imm
    · exact fr
  have fy : IsFld (flds c raw).y := by
    rw [eY]; split
    · exact isFld_imm
    · split <;> exact isFld_fldW _ _
  have naReg : (flds c raw).aReg.toNat = 64 * (if (asks c).aSrc then (fields raw).src
      else if (asks c).aImmReg then (fields raw).imm.toNat % 16 else (fields raw).dst) := by
    rw [ea]; split
    · exact nsr
    · split
      · exact nir
      · exact ndst
  have ejump : (tgt c raw i dec).jumps = ((asks c).jOff || (asks c).jImm) := rfl
  have eto : (tgt c raw i dec).to = i + 1#64 + (if (asks c).jImm then sext32 (fields raw).imm else sext16 (fields raw).off) := by
    rw [← imm_sext, ← off_sext]; rfl
  have efall : (tgt c raw i dec).fall = if (asks c).iLddw then i + 2#64 else i + 1#64 := rfl
  have ehi : (tgt c raw i dec).hi = if (asks c).hOff then sext16 (fields raw).off
      else dec + if (tgt c raw i dec).jumps then (tgt c raw i dec).to else (tgt c raw i dec).fall := by
    rw [← off_sext]; rfl
  unfold badD at hbad
  dsimp only at hbad
  simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff, Bool.not_eq_false', decide_eq_true_eq] at hbad
  obtain ⟨⟨⟨⟨b1, b2⟩, _, b4⟩, ⟨b5, b6⟩, b7, b8⟩, b9⟩ := hbad
  change (asks c).needNext = false ∨ _ at b4
  change (asks c).iLddw = false ∨ _ at b6
  change (asks c).srcOne = false ∨ _ at b7
  change (asks c).aBelow10 = false ∨ _ at b8
  change (asks c).aImmReg = false ∨ _ at b9
  rw [edst, ndst, show (0x2C0#64 : Word).toNat = 704 from rfl] at b1
  rw [esr, nsr, show (0x2C0#64 : Word).toNat = 704 from rfl] at b2
  have lt : ∀ {t : Word}, t.toNat < n.toNat → (dec + t).toNat < 2 ^ 32 := fun {t} ht => by
    rw [BitVec.toNat_add]; omega
  have i1 : (i + 1#64).toNat = i.toNat + 1 := by rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
  have i2 : (i + 2#64).toNat = i.toNat + 2 := by rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
  have hnext : (asks c).needNext = true → (tgt c raw i dec).fall.toNat < n.toNat := fun hn =>
    b4.resolve_left (by rw [hn]; decide)
  refine
    { flag := fun k h1 h2 => ?_, bit0 := ?_, region := ?_, a := ?_, y := ?_, dst := by omega, src := by omega, next := fun hn => ?_, next2 := fun ho hn => ?_,
      jump := fun hj => ?_, one := fun ho => ?_, below := fun ho => ?_, immReg := fun ho => ?_, lddw := fun ho => ?_,
      succ := fun ho hj => ?_, fall := fun ho hj hn => ?_, off := fun ho => ?_ }
  · rw [h, flagD_bit c _ fa fy (by omega)]
    simp [show ¬ k < 6 by omega, show ¬ k < 10 by omega, show ¬ k < 14 by omega, h2]
  · rw [h, flagD_bit c _ fa fy (by omega)]; simp
  · rw [h]; exact flagD_region c _ fa fy
  · have e := flagD_idx6 c (tgt c raw i dec).hi fa fy
    rw [← h, eA] at e
    split
    · rename_i q; rw [q] at e; simp only [↓reduceIte, BitVec.toNat_ofNat] at e; omega
    · rename_i q; simp only [q, Bool.false_eq_true, ↓reduceIte] at e; rw [naReg] at e; omega
  · have e := flagD_idx10 c (tgt c raw i dec).hi fa fy
    rw [← h, eY] at e
    split
    · rename_i q; rw [q] at e; simp only [↓reduceIte, BitVec.toNat_ofNat] at e; omega
    · rename_i q
      simp only [q, Bool.false_eq_true, ↓reduceIte] at e
      split
      · rename_i q; simp only [q, ↓reduceIte] at e; omega
      · rename_i q; simp only [q, Bool.false_eq_true, ↓reduceIte] at e; omega
  · have := hnext hn
    rw [efall] at this
    show (i + 1#64).toNat < n.toNat
    split at this <;> omega
  · have := hnext hn
    rw [efall, ite_eq_left ho] at this
    exact this
  · have := b5.resolve_left (by rw [ejump, hj]; decide)
    rw [eto] at this
    exact this
  · have := b7.resolve_left (by rw [ho]; decide)
    rw [esr] at this
    have := congrArg BitVec.toNat this
    rw [nsr, BitVec.toNat_ofNat] at this
    omega
  · have := b8.resolve_left (by rw [ho]; decide)
    rw [naReg, show (0x280#64 : Word).toNat = 640 from rfl] at this
    omega
  · have := b9.resolve_left (by rw [ho]; decide)
    rw [imm_zext, BitVec.toNat_setWidth, show (16#64 : Word).toNat = 16 from rfl] at this
    show (fields raw).imm.toNat < (16#32).toNat
    have := (fields raw).imm.isLt
    simp only [BitVec.toNat_ofNat]
    omega
  · have := b6.resolve_left (by rw [ho]; decide)
    rw [← opc_low]
    simp only [ne_eq, decide_eq_false_iff_not, Decidable.not_not] at this
    rw [this]; rfl
  · have := b5.resolve_left (by rw [ejump, hj]; decide)
    show d >>> 32 = dec + _
    rw [h, flagD_high c _ fa fy]
    · rw [ehi, ho, ejump, hj, eto]; rfl
    · rw [ehi, ho, ejump, hj]; exact lt this
  · have := hnext hn
    show d >>> 32 = dec + _
    rw [h, flagD_high c _ fa fy]
    · rw [ehi, ho, ejump, hj, efall]; rfl
    · rw [ehi, ho, ejump, hj]; exact lt this
  · rw [h]; exact flagD_off c _ fa fy _ (by rw [ehi, ho]; rfl)

/-! ## The instruction in a slot -/

theorem src_bits (raw : Word) {k : Nat} (hk : k < 16) : raw >>> 12 &&& 15#64 = BitVec.ofNat 64 k ↔ (fields raw).src = k := by
  have e : (raw >>> 12 &&& 15#64).toNat = (fields raw).src := by
    show _ = (raw.extractLsb' 12 4).toNat
    rw [BitVec.toNat_and, BitVec.extractLsb'_toNat, BitVec.toNat_ushiftRight]
    exact Nat.and_two_pow_sub_one_eq_mod _ 4
  rw [← e, ← BitVec.toNat_inj, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

/-- What a slot whose cell names a region holds: a syscall, or an instruction of a kind `k` with `SlotFacts` at
`k`'s control word. -/
inductive SlotIs (ver : Version) (raw raw2 i n : Word) (loc : Loc) (d imm : Word) : Prop
  | sys (kind : kindOf ver (fields raw).opc = some .call) (src : (fields raw).src ≠ 1)
      (route : (fields raw).src = 0 ∨ !ver.staticSyscalls) (region : d >>> 1 &&& 31#64 = BitVec.ofNat 64 rSys)
      (hash : imm = (fields raw).imm.setWidth 64) (next : i + 1#64 < n) (succ : loc.At (d >>> 32) (i + 1#64))
  | insn (k : Kind) (kind : kindOf ver (fields raw).opc = some k) (check : k.check ver = true)
      (facts : SlotFacts (k.ctl ver) raw raw2 i n loc d) (region : d >>> 1 &&& 31#64 = BitVec.ofNat 64 k.region)
      (imm_eq : imm = immD (k.ctl ver) raw raw2) (one : k = .call → (fields raw).src = 1)

/-- **A decoded slot is an instruction.** -/
theorem slot_is {ver : Version} {raw raw2 i n dec d imm : Word} (hb : dec.toNat + n.toNat < 2 ^ 32) (hi : i < n)
    (h : (d, imm) = slotD (routeD (BitVec.ofNat 64 (ctlOf ver.toWord.toNat (raw &&& 0xFF#64).toNat)) raw) raw raw2 i n dec)
    (hr : d >>> 1 &&& 31#64 ≠ 31#64) : SlotIs ver raw raw2 i n (.whole dec) d imm := by
  obtain ⟨hd, him⟩ := Prod.mk.inj h
  rw [opc_low] at hd him
  have hf := slot_facts hb hi hd hr
  replace him : imm = immD _ raw raw2 := him
  obtain ⟨hs, hn⟩ := ctlOf_kind ver (fields_opc_lt raw)
  cases hk : kindOf ver (fields raw).opc with
  | none =>
    have hreg := hf.region
    have e : routeD (BitVec.ofNat 64 (reg rNone)) raw = BitVec.ofNat 64 (reg rNone) := by
      unfold routeD
      rw [show (BitVec.ofNat 64 (reg rNone)).getLsbD 42 = false by decide]; rfl
    rw [hn hk, e] at hreg
    exact absurd hreg hr
  | some k =>
    obtain ⟨hc, hchk⟩ := hs k hk
    rw [hc] at hf him
    have hchk' := hchk
    unfold Kind.check at hchk'
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk'
    obtain ⟨⟨hask, hreg⟩, _⟩ := hchk'
    have b42 : (k.ctl ver).getLsbD 42 = (k.asks ver).srcOne := by rw [← hask]; rfl
    have b45 : (k.ctl ver).getLsbD 45 = (k.asks ver).srcSys := by rw [← hask]; rfl
    by_cases hcall : k = .call
    · subst hcall
      by_cases h1 : (fields raw).src = 1
      · have e : routeD (Kind.call.ctl ver) raw = Kind.call.ctl ver := by
          unfold routeD
          dsimp only
          rw [(src_bits raw (k := 1) (by decide)).2 h1]; simp
        rw [e] at hf him
        exact .insn _ hk hchk hf (hf.region.trans hreg) him fun _ => h1
      · have n1 : ¬ raw >>> 12 &&& 15#64 = 1#64 := fun h => h1 ((src_bits raw (k := 1) (by decide)).1 h)
        by_cases h0 : (fields raw).src = 0 ∨ (!ver.staticSyscalls) = true
        · have e : routeD (Kind.call.ctl ver) raw = BitVec.ofNat 64 ctlSys := by
            unfold routeD
            dsimp only
            rw [ite_eq_left]
            simp only [n1, decide_false, Bool.not_false, Bool.and_true, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
            exact ⟨b42, h0.imp (src_bits raw (k := 0) (by decide)).2 fun h => b45.trans h⟩
          rw [e] at hf him
          refine .sys hk h1 h0 (hf.region.trans (by decide)) ?_ (hf.next (by decide)) (hf.fall (by decide) (by decide) (by decide))
          rw [him, immD_eq, show (asks (BitVec.ofNat 64 ctlSys)) = { iZext := true } by decide, ← zext32_sext32]
          rfl
        · have e : routeD (Kind.call.ctl ver) raw = Kind.call.ctl ver := by
            unfold routeD
            dsimp only
            rw [ite_eq_right]
            simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, not_and]
            intro _ h
            exact h0 (h.imp (src_bits raw (k := 0) (by decide)).1 fun h => b45.symm.trans h)
          rw [e] at hf
          exact absurd (hf.one (by rw [hask]; rfl)) h1
    · have e : routeD (k.ctl ver) raw = k.ctl ver := by
        unfold routeD
        rw [b42, show (k.asks ver).srcOne = false by cases k <;> first | rfl | exact absurd rfl hcall]; rfl
      rw [e] at hf him
      exact .insn k hk hchk hf (hf.region.trans hreg) him fun h => absurd h hcall

end PanZk.Zkvm.SbpfChipletSound

#assert_std_axioms
  PanZk.Zkvm.SbpfChipletSound.decode_kind
  PanZk.Zkvm.SbpfChipletSound.ctlOf_kind
  PanZk.Zkvm.SbpfChipletSound.slot_facts
  PanZk.Zkvm.SbpfChipletSound.slot_is
