import RvLift.Isa.Instr

/-!
# One instruction's meaning as data

`sem i : Sem` is what instruction `i` does, as a value: the register it writes and the term it
writes there, the store it makes (width, address term, value term), and how control continues
(fall through, jump to a term, branch on a condition to a term, the environment call, the
breakpoint). Every term reads the machine state at the instruction's entry (`Term.eval`), so the
writes happen in parallel. A term is a register, the pc, a constant, an operator applied to terms,
or a load at a term's address. Operator families are one node each whose meaning is the
semantics' own function (`ROp.eval`, `IOp.eval`, `SOp.eval`, `SOp.evalW`, `RWOp.eval`,
`addiwEval`, `MOp.eval`, `MWOp.eval`, `LOp.load`, `BOp.cond`), so the table has one entry per
constructor of `Instr` (`utype` splits on `lui`/`auipc` inside its entry).

`Sem.run` is the interpreter of the datum, and the machine's step is defined by it:
`RvLift.Isa.exec i s := (sem i).run s`. So the table is the only statement of what an
instruction does, as the manual describes it:

* A taken jump or branch whose target is odd stops the machine
  (`Fault.jumpMisaligned`) before any write: the EF standard maps the
  instruction-address-misaligned exception to abnormal termination. As in the manual, a
  misaligned JAL/JALR does not write `rd`.
* EBREAK stops the machine.
* FENCE does nothing but advance the pc (one hart, no caches).
* ECALL is the environment port `ecallExec` (below).

## The ECALL interface

The call number is `a7` (`x17`), the arguments `a0 a1 a2` (`x10 x11 x12`), with Linux's
RISC-V numbering so that the EF standard's C interface (`read_input`, `write_output`,
termination by exit code) maps onto calls a libc already makes. ZisK also halts with
`a7 = 93`; SP1 and RISC Zero select calls through `t0`.

* `a7 = 93`, exit: halt with exit code `a0` (0 is success, anything else is abnormal
  termination with that code).
* `a7 = 64`, write: with `a0 = 1`, append the `a2` bytes at `a1` to the public output.
  Repeated writes concatenate (EF `write_output`). No register changes: a guest may keep
  `a0 = 1` live across the call (as the census guests' `asm!` declares).
* `a7 = 63`, read: with `a0 = 0`, copy the next `min a2 r` bytes of the private input
  (`r` bytes remain) to memory at `a1` and set `a0` to that count; reading at the end
  of the input copies nothing and returns 0. EF `read_input` is a guest runtime that
  reads the whole input once into a buffer.
* `a7 = 0x100`: a marker that guests use to delimit measured regions; it does nothing.
* Any other `a7`, or another file descriptor, stops the machine (`Fault.ecall`).

Every call but exit advances the pc by 4 (ECALL has no compressed form). Exit leaves the pc at the
ECALL.

## The instruction's length

`Sem.len` is where control falls through to, `pc + len`: 4 for a 32-bit instruction, 2 for a
compressed one. `semAt len i` is the table, `sem i = semAt 4 i`; the length enters a meaning in two
places, the fall-through and the link value of JAL and JALR. A compressed form is its base
instruction (`RvLift.Isa.decode16`) at length 2.

## Reads and writes

From the datum, as functions of it: the registers a meaning reads (`Sem.readRegs`, in the order
the lifter forces them), whether it reads the pc, the loads it makes (`Term.loads`), the register
it writes (`Sem.writeReg`). `Term.eval_congr`: a term's value depends only on the registers it
reads, the pc when it reads it, and the bytes its loads read. `Sem.run_frame`: a meaning that
falls through, jumps or branches changes no register but the one it writes, no byte but the
ones its store writes, and neither the input nor the output.

The datum is RISC-V's (`Reg`, `Word`, the operator families of `RvLift.Isa`); the shape
(cells at entry, operator nodes evaluated by the semantics' functions, parallel writes, stores,
continuation, an environment port) is what a second machine instantiates.
-/

namespace RvLift.Isa

/-- An address an instruction may start at (IALIGN = 16: compressed instructions are enabled). -/
def aligned2 (a : Word) : Bool := a.extractLsb' 0 1 == 0

/-- A 4-byte aligned address. -/
def aligned4 (a : Word) : Bool := a.extractLsb' 0 2 == 0

theorem aligned2_of_aligned4 {a : Word} (h : aligned4 a = true) : aligned2 a = true := by
  simp only [aligned4, aligned2, beq_iff_eq] at h ⊢
  have h' := congrArg BitVec.toNat h
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_zero, BitVec.ofNat_eq_ofNat, BitVec.toNat_ofNat, Nat.reducePow] at h' ⊢
  omega

namespace ABI
def regA0 : Reg := 10
def regA1 : Reg := 11
def regA2 : Reg := 12
def regA7 : Reg := 17
def callExit : Word := 93
def callWrite : Word := 64
def callRead : Word := 63
def callMarker : Word := 0x100
/-- The initial stack pointer: guests whose `_start` does not set `sp` find it here. -/
def initialSp : Word := 0x7ff00000
end ABI

open ABI in
/-- The ECALL interface (module doc). -/
def ecallExec (s : State) : State :=
  let a7 := s.reg regA7
  let a0 := s.reg regA0
  let a1 := s.reg regA1
  let a2 := s.reg regA2
  if a7 = callExit then { s with status := .halted a0 }
  else if a7 = callWrite then
    if a0 = 1 then
      { s with output := s.output ++ s.mem.readBytes a1 a2.toNat }.nextPc
    else s.stop (.ecall s.pc a7 a0)
  else if a7 = callRead then
    if a0 = 0 then
      let bytes := s.input.take a2.toNat
      ({ s with mem := s.mem.writeBytes a1 bytes, input := s.input.drop a2.toNat }.setReg
        regA0 (BitVec.ofNat 64 bytes.length)).nextPc
    else s.stop (.ecall s.pc a7 a0)
  else if a7 = callMarker then s.nextPc
  else s.stop (.ecall s.pc a7 a0)

/-- The bytes a store of this width writes. -/
def SWidth.bytes : SWidth → Nat
  | .sb => 1 | .sh => 2 | .sw => 4 | .sd => 8

/-- The store width of a load. -/
def LOp.width : LOp → SWidth
  | .lb | .lbu => .sb | .lh | .lhu => .sh | .lw | .lwu => .sw | .ld => .sd

/-- A one-operand operator with its immediate: the I-type and shift-immediate families. -/
inductive Op1 where
  | i (op : IOp) (imm : BitVec 12)
  | s (op : SOp) (sh : BitVec 6)
  | sw (op : SOp) (sh : BitVec 5)
  | addiw (imm : BitVec 12)
  deriving DecidableEq, Repr

/-- A two-operand operator: OP, OP-32 and the M extension. -/
inductive Op2 where
  | r (op : ROp)
  | rw (op : RWOp)
  | m (op : MOp)
  | mw (op : MWOp)
  deriving DecidableEq, Repr

def Op1.eval : Op1 → Word → Word
  | .i op imm, a => op.eval a imm
  | .s op sh, a => op.eval a sh
  | .sw op sh, a => op.evalW a sh
  | .addiw imm, a => addiwEval a imm

def Op2.eval : Op2 → Word → Word → Word
  | .r op => op.eval
  | .rw op => op.eval
  | .m op => op.eval
  | .mw op => op.eval

/-- A value computed from the machine state at an instruction's entry. -/
inductive Term where
  | reg (r : Reg)
  | pc
  | imm (c : Word)
  | un (f : Op1) (a : Term)
  | bin (f : Op2) (a b : Term)
  /-- The value a load of `op` writes, from the memory at the address `a` names. -/
  | load (op : LOp) (a : Term)
  deriving DecidableEq, Repr

def Term.eval (s : State) : Term → Word
  | .reg r => s.reg r
  | .pc => s.pc
  | .imm c => c
  | .un f a => f.eval (a.eval s)
  | .bin f a b => f.eval (a.eval s) (b.eval s)
  | .load op a => op.load s.mem (a.eval s)

/-- How control continues. -/
inductive Next where
  | fall
  | jump (t : Term)
  /-- To `t` when `op.cond a b`, else fall through. -/
  | branch (op : BOp) (a b t : Term)
  /-- The environment call: `ecallExec`. -/
  | ecall
  | ebreak
  deriving DecidableEq, Repr

/-- One instruction's meaning. -/
structure Sem where
  write : Option (Reg × Term) := none
  store : Option (SWidth × Term × Term) := none
  next : Next := .fall
  /-- The instruction's length in bytes: control falls through to `pc + len`. -/
  len : Word := 4
  deriving DecidableEq, Repr

/-- The store, then the register write, every term read at the entry state `s`. -/
def Sem.apply (m : Sem) (s : State) : State :=
  let s1 := match m.store with
    | some (w, a, v) => { s with mem := w.store s.mem (a.eval s) (v.eval s) }
    | none => s
  match m.write with
  | some (rd, t) => s1.setReg rd (t.eval s)
  | none => s1

/-- Apply the writes and continue at `t`; a misaligned target stops the machine before them. -/
def Sem.jumpTo (m : Sem) (s : State) (t : Word) : State :=
  if aligned2 t then (m.apply s).setPc t else s.stop (.jumpMisaligned s.pc t)

/-- **The concrete interpreter of a meaning.** -/
def Sem.run (m : Sem) (s : State) : State :=
  match m.next with
  | .fall => (m.apply s).nextPc m.len
  | .jump t => m.jumpTo s (t.eval s)
  | .branch op a b t => if op.cond (a.eval s) (b.eval s) then m.jumpTo s (t.eval s)
    else (m.apply s).nextPc m.len
  | .ecall => ecallExec s
  | .ebreak => s.stop (.ebreak s.pc)

/-- `pc + c`. -/
def Term.pcPlus (c : Word) : Term := .bin (.r .add) .pc (.imm c)

/-- `rs1 + sext(imm)`: an I-type or S-type address. -/
def Term.addr (rs1 : Reg) (imm : BitVec 12) : Term := .un (.i .addi imm) (.reg rs1)

theorem Term.eval_pcPlus (s : State) (c : Word) : (Term.pcPlus c).eval s = s.pc + c := rfl

theorem Term.eval_addr (s : State) (rs1 : Reg) (imm : BitVec 12) :
    (Term.addr rs1 imm).eval s = s.reg rs1 + imm.signExtend 64 := rfl

/-- **The table**, for an instruction of `len` bytes: one entry per constructor of `Instr`. -/
def semAt (len : Word) : Instr → Sem
  | .rtype op rd rs1 rs2 => { write := some (rd, .bin (.r op) (.reg rs1) (.reg rs2)), len }
  | .itype op rd rs1 imm => { write := some (rd, .un (.i op imm) (.reg rs1)), len }
  | .shiftiop op rd rs1 sh => { write := some (rd, .un (.s op sh) (.reg rs1)), len }
  | .rtypew op rd rs1 rs2 => { write := some (rd, .bin (.rw op) (.reg rs1) (.reg rs2)), len }
  | .shiftiwop op rd rs1 sh => { write := some (rd, .un (.sw op sh) (.reg rs1)), len }
  | .addiw rd rs1 imm => { write := some (rd, .un (.addiw imm) (.reg rs1)), len }
  | .utype op rd imm => { write := some (rd, match op with
      | .lui => .imm (uimm imm)
      | .auipc => .pcPlus (uimm imm)), len }
  | .jal rd imm => { write := some (rd, .pcPlus len), next := .jump (.pcPlus (imm.signExtend 64)), len }
  | .jalr rd rs1 imm =>
    { write := some (rd, .pcPlus len), next := .jump (.bin (.r .and) (.addr rs1 imm) (.imm (~~~1))), len }
  | .branch op rs1 rs2 imm =>
    { next := .branch op (.reg rs1) (.reg rs2) (.pcPlus (imm.signExtend 64)), len }
  | .load op rd rs1 imm => { write := some (rd, .load op (.addr rs1 imm)), len }
  | .store op rs1 rs2 imm => { store := some (op, .addr rs1 imm, .reg rs2), len }
  | .mul op rd rs1 rs2 => { write := some (rd, .bin (.m op) (.reg rs1) (.reg rs2)), len }
  | .mulw op rd rs1 rs2 => { write := some (rd, .bin (.mw op) (.reg rs1) (.reg rs2)), len }
  | .fence => { len }
  | .ecall => { next := .ecall, len }
  | .ebreak => { next := .ebreak, len }

/-- The table for 32-bit instructions. -/
abbrev sem (i : Instr) : Sem := semAt 4 i

theorem semAt_len (len : Word) (i : Instr) : (semAt len i).len = len := by cases i <;> rfl

/-! ## Reads and writes, from the datum -/

/-- The registers a term reads, left to right. -/
def Term.regs : Term → List Reg
  | .reg r => [r]
  | .pc | .imm _ => []
  | .un _ a | .load _ a => a.regs
  | .bin _ a b => a.regs ++ b.regs

/-- The term reads the pc. -/
def Term.readsPc : Term → Bool
  | .pc => true
  | .reg _ | .imm _ => false
  | .un _ a | .load _ a => a.readsPc
  | .bin _ a b => a.readsPc || b.readsPc

/-- The bytes a term's loads read at the state `s`. -/
def Term.bytes (s : State) : Term → List Word
  | .reg _ | .pc | .imm _ => []
  | .un _ a => a.bytes s
  | .bin _ a b => a.bytes s ++ b.bytes s
  | .load op a => a.bytes s ++ (List.range op.width.bytes).map fun j => a.eval s + BitVec.ofNat 64 j

/-- The loads a term makes: each one's width and address term. -/
def Term.loads : Term → List (LOp × Term)
  | .reg _ | .pc | .imm _ => []
  | .un _ a => a.loads
  | .bin _ a b => a.loads ++ b.loads
  | .load op a => a.loads ++ [(op, a)]

/-- The terms of a meaning, in the order the lifter evaluates them: the written value, the
store's address and value, then the continuation's terms. -/
def Sem.terms (m : Sem) : List Term :=
  (match m.write with | some (_, t) => [t] | none => []) ++
  (match m.store with | some (_, a, v) => [a, v] | none => []) ++
  match m.next with
  | .jump t => [t]
  | .branch _ a b t => [a, b, t]
  | _ => []

/-- The registers a meaning reads (the environment call's are its port's, not listed). -/
def Sem.readRegs (m : Sem) : List Reg := m.terms.flatMap Term.regs

/-- The register a meaning writes. -/
def Sem.writeReg (m : Sem) : Option Reg := m.write.map (·.1)

/-- The bytes a meaning's store writes at `s`. -/
def Sem.storeBytes (m : Sem) (s : State) : List Word :=
  match m.store with
  | some (w, a, _) => (List.range w.bytes).map fun j => a.eval s + BitVec.ofNat 64 j
  | none => []

theorem load_congr' (op : LOp) {m m' : Mem} {a : Word}
    (h : ∀ j < op.width.bytes, m (a + BitVec.ofNat 64 j) = m' (a + BitVec.ofNat 64 j)) :
    op.load m a = op.load m' a := by
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have h3 := h 3
  have h4 := h 4
  have h5 := h 5
  have h6 := h 6
  have h7 := h 7
  cases op <;> simp only [LOp.width, SWidth.bytes] at h0 h1 h2 h3 h4 h5 h6 h7 <;>
    simp only [LOp.load, Mem.read8, Mem.read16, Mem.read32, Mem.read64, BitVec.ofNat] at * <;>
    simp_all [BitVec.add_assoc]

/-- **A term's value depends only on what it reads**: the registers it names, the pc when it
reads it, and the bytes its loads read. -/
theorem Term.eval_congr {s s' : State} : ∀ (t : Term), (∀ r ∈ t.regs, s.reg r = s'.reg r) →
    (t.readsPc = true → s.pc = s'.pc) → (∀ x ∈ t.bytes s, s.mem x = s'.mem x) → t.eval s = t.eval s'
  | .reg r, hr, _, _ => hr r (by simp [Term.regs])
  | .pc, _, hp, _ => hp rfl
  | .imm _, _, _, _ => rfl
  | .un f a, hr, hp, hb => by
    simp only [Term.eval]
    rw [Term.eval_congr a (fun r h => hr r h) (fun h => hp h) (fun x h => hb x h)]
  | .bin f a b, hr, hp, hb => by
    simp only [Term.eval]
    rw [Term.eval_congr a (fun r h => hr r (List.mem_append_left _ h))
        (fun h => hp (by simp [Term.readsPc, h])) (fun x h => hb x (List.mem_append_left _ h)),
      Term.eval_congr b (fun r h => hr r (List.mem_append_right _ h))
        (fun h => hp (by simp [Term.readsPc, h])) (fun x h => hb x (List.mem_append_right _ h))]
  | .load op a, hr, hp, hb => by
    simp only [Term.eval]
    have ha := Term.eval_congr a (fun r h => hr r h) (fun h => hp h)
      (fun x h => hb x (List.mem_append_left _ h))
    rw [← ha]
    exact load_congr' op fun j hj => hb _ (List.mem_append_right _ (List.mem_map.2 ⟨j, List.mem_range.2 hj, rfl⟩))

theorem setReg_reg_other (s : State) {rd r : Reg} (v : Word) (h : r ≠ rd) : (s.setReg rd v).reg r = s.reg r := by
  unfold State.setReg
  split
  · rfl
  · simp [State.reg, h]

theorem setReg_mem (s : State) (rd : Reg) (v : Word) : (s.setReg rd v).mem = s.mem := by
  unfold State.setReg; split <;> rfl
theorem setReg_input (s : State) (rd : Reg) (v : Word) : (s.setReg rd v).input = s.input := by
  unfold State.setReg; split <;> rfl
theorem setReg_output (s : State) (rd : Reg) (v : Word) : (s.setReg rd v).output = s.output := by
  unfold State.setReg; split <;> rfl

theorem store_other (w : SWidth) (m : Mem) (a v x : Word)
    (h : ∀ j < w.bytes, x ≠ a + BitVec.ofNat 64 j) : w.store m a v x = m x := by
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have h3 := h 3
  have h4 := h 4
  have h5 := h 5
  have h6 := h 6
  have h7 := h 7
  cases w <;> simp only [SWidth.bytes] at h0 h1 h2 h3 h4 h5 h6 h7 <;>
    simp only [SWidth.store, Mem.write8, Mem.write16, Mem.write32, Mem.write64] <;>
    simp_all [BitVec.add_assoc]

/-- What `Sem.apply` keeps. -/
theorem Sem.apply_frame (m : Sem) (s : State) :
    (∀ r, m.writeReg ≠ some r → (m.apply s).reg r = s.reg r) ∧
    (∀ x ∉ m.storeBytes s, (m.apply s).mem x = s.mem x) ∧
    (m.apply s).input = s.input ∧ (m.apply s).output = s.output := by
  unfold Sem.apply Sem.writeReg Sem.storeBytes
  -- the state after the store
  have hs1 : ∀ x ∉ (match m.store with
      | some (w, a, _) => (List.range w.bytes).map fun j => a.eval s + BitVec.ofNat 64 j
      | none => []),
      (match m.store with
        | some (w, a, v) => { s with mem := w.store s.mem (a.eval s) (v.eval s) }
        | none => s : State).mem x = s.mem x := by
    intro x hx
    split
    · rename_i w a v hst
      rw [hst] at hx
      exact store_other _ _ _ _ _ fun j hj h => hx (List.mem_map.2 ⟨j, List.mem_range.2 hj, h.symm⟩)
    · rfl
  have hio : (match m.store with
        | some (w, a, v) => { s with mem := w.store s.mem (a.eval s) (v.eval s) }
        | none => s : State).input = s.input ∧
      (match m.store with
        | some (w, a, v) => { s with mem := w.store s.mem (a.eval s) (v.eval s) }
        | none => s : State).output = s.output ∧
      ∀ r, (match m.store with
        | some (w, a, v) => { s with mem := w.store s.mem (a.eval s) (v.eval s) }
        | none => s : State).reg r = s.reg r := by
    split <;> exact ⟨rfl, rfl, fun _ => rfl⟩
  dsimp only
  split
  · rename_i rd t hw
    refine ⟨fun r hr => ?_, fun x hx => ?_, ?_, ?_⟩
    · rw [setReg_reg_other _ _ fun h => hr (by rw [hw, h]; rfl)]; exact hio.2.2 r
    · rw [setReg_mem]; exact hs1 x hx
    · rw [setReg_input]; exact hio.1
    · rw [setReg_output]; exact hio.2.1
  · exact ⟨fun r _ => hio.2.2 r, hs1, hio.1, hio.2.1⟩

/-- **A meaning changes only what it writes.** For a meaning that falls through, jumps or
branches, and every state: every register but the written one, every byte but the store's,
the input and the output are as they were. -/
theorem Sem.run_frame (m : Sem) (hn : m.next ≠ .ecall ∧ m.next ≠ .ebreak) (s : State) :
    (∀ r, m.writeReg ≠ some r → (m.run s).reg r = s.reg r) ∧
    (∀ x ∉ m.storeBytes s, (m.run s).mem x = s.mem x) ∧
    (m.run s).input = s.input ∧ (m.run s).output = s.output := by
  obtain ⟨h1, h2, h3, h4⟩ := m.apply_frame s
  have hn' : ∀ u : State, (∀ r, m.writeReg ≠ some r → u.reg r = s.reg r) ∧
      (∀ x ∉ m.storeBytes s, u.mem x = s.mem x) ∧ u.input = s.input ∧ u.output = s.output →
      ∀ pc, (∀ r, m.writeReg ≠ some r → { u with pc := pc }.reg r = s.reg r) ∧
        (∀ x ∉ m.storeBytes s, { u with pc := pc }.mem x = s.mem x) ∧
        { u with pc := pc }.input = s.input ∧ { u with pc := pc }.output = s.output :=
    fun u h _ => h
  have hj : ∀ t, (∀ r, m.writeReg ≠ some r → (m.jumpTo s t).reg r = s.reg r) ∧
      (∀ x ∉ m.storeBytes s, (m.jumpTo s t).mem x = s.mem x) ∧
      (m.jumpTo s t).input = s.input ∧ (m.jumpTo s t).output = s.output := by
    intro t
    unfold Sem.jumpTo
    split
    · exact hn' _ ⟨h1, h2, h3, h4⟩ t
    · exact ⟨fun _ _ => rfl, fun _ _ => rfl, rfl, rfl⟩
  unfold Sem.run
  split
  · exact hn' _ ⟨h1, h2, h3, h4⟩ _
  · exact hj _
  · split
    · exact hj _
    · exact hn' _ ⟨h1, h2, h3, h4⟩ _
  · exact absurd ‹m.next = .ecall› hn.1
  · exact absurd ‹m.next = .ebreak› hn.2

end RvLift.Isa
