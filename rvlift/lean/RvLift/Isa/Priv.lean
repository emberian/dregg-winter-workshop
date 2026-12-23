import RvLift.Isa.Exec

/-!
# The machine in machine mode

`MState` is the user machine `State` with a privilege mode and the control cells of machine mode; `MState.step` is one step of a
hart: the interrupt lines, then either the entry of a taken interrupt or one instruction, which is a user
instruction (`execLen`, unchanged), a CSR instruction, `mret`, or a trap.

What a cell becomes is data. `PTerm` is a term over the cells at the step's start; a `Writes` is a list of
(cell, term). `PrivTable` holds the ones the architecture fixes: the interrupt lines, the entry of a trap,
`mret`, and each CSR's read and its (legalized) write. A table is an argument of `MState.step`; what this module fixes
itself is the encoding of `mret` and of the CSR forms, the CLINT's two addresses (`clintCell`), and which bits of
`mip` a write reaches. The one derived from the official Sail model is `RvLift.SailBridge.machineTable`
(`rvlift/sail-bridge`), and `mstep_is_sail` there says that `MState.step machineTable` is Sail's step.
-/

namespace RvLift.Isa

inductive Priv where
  | U | S | M | VU | VS
  deriving DecidableEq, Repr

/-- The registers of machine mode, its counters, and the platform's timer and interrupt lines. -/
inductive Cell where
  | mstatus | misa | mie | mip | mtvec | mepc | mcause | mtval | mtval2 | mtinst | mscratch | mhartid
  | mcycle | minstret
  /-- the timer, its compare register and the software interrupt register (CLINT) -/
  | mtime | mtimecmp | msip
  /-- the external and software interrupt lines from outside the hart: 0 or 1 -/
  | meiLine | msiLine
  deriving DecidableEq, Repr

structure MState where
  u : State
  priv : Priv
  cell : Cell → Word

/-- A word computed from the state at a step's start. `arg` is the operand of the operation the term belongs to (the
value a CSR instruction writes, a trap's value). -/
inductive PTerm where
  | cell (c : Cell)
  | pc
  | arg
  | imm (w : Word)
  /-- bits `hi..lo`, zero-extended -/
  | ext (hi lo : Nat) (a : PTerm)
  /-- `a` with its bits `hi..lo` replaced by the low bits of `v` -/
  | ins (hi lo : Nat) (a v : PTerm)
  | bin (f : Op2) (a b : PTerm)
  /-- `a ≤ b` unsigned, as a bit -/
  | leu (a b : PTerm)
  /-- `a` when `c ≠ 0`, else `b` -/
  | sel (c a b : PTerm)
  deriving DecidableEq, Repr

def bits (hi lo : Nat) (a : Word) : Word := (a >>> lo) &&& BitVec.ofNat 64 (2 ^ (hi - lo + 1) - 1)
def setBits (hi lo : Nat) (a v : Word) : Word :=
  let mask := BitVec.ofNat 64 (2 ^ (hi - lo + 1) - 1)
  (a &&& ~~~(mask <<< lo)) ||| ((v &&& mask) <<< lo)

def PTerm.eval (m : MState) (x : Word) : PTerm → Word
  | .cell c => m.cell c
  | .pc => m.u.pc
  | .arg => x
  | .imm w => w
  | .ext hi lo a => bits hi lo (a.eval m x)
  | .ins hi lo a v => setBits hi lo (a.eval m x) (v.eval m x)
  | .bin f a b => f.eval (a.eval m x) (b.eval m x)
  | .leu a b => bit (!(b.eval m x).ult (a.eval m x))
  | .sel c a b => if c.eval m x = 0 then b.eval m x else a.eval m x

abbrev Writes := List (Cell × PTerm)

/-- Every term read at `m`, then every cell written. -/
def Writes.run (w : Writes) (m : MState) (x : Word) : MState :=
  { m with cell := fun c => match w.lookup c with | some t => t.eval m x | none => m.cell c }

/-- A transfer of control between modes: the cells written, the pc, and the mode (a term whose bits 1..0 are
the mode's code and bit 2 its virtualisation). -/
structure Transfer where
  writes : Writes
  pc : PTerm
  priv : PTerm
  deriving Repr

def Priv.ofWord (w : Word) : Priv :=
  if w = 0 then .U else if w = 1 then .S else if w = 4 then .VU else if w = 5 then .VS else .M

def Transfer.run (t : Transfer) (m : MState) (x : Word) : MState :=
  let m' := t.writes.run m x
  { m' with u := m.u.setPc (t.pc.eval m x), priv := .ofWord (t.priv.eval m x) }

/-- The causes a machine-mode program meets. -/
inductive Cause where
  | illegal | ebreak | ecallM
  /-- an interrupt, by its code: 3 software, 7 timer, 11 external -/
  | irq (code : BitVec 6)
  deriving DecidableEq, Repr

/-- What the architecture fixes about the cells. -/
structure PrivTable where
  /-- at the start of every step: the interrupt lines move into `mip` -/
  lines : Writes
  /-- the interrupts that machine mode may take, a set by code (`mstatus.MIE` apart) -/
  pending : PTerm
  /-- interrupt codes, the highest priority first -/
  order : List (BitVec 6)
  /-- the entry of a trap to machine mode; `arg` is the instruction word (an illegal instruction's `mtval`) -/
  trap : Cause → Transfer
  mret : Transfer
  /-- the CSRs of the machine by number: what a read returns, and what a write of `arg` does if it is one this
  machine covers -/
  csr : BitVec 12 → Option (PTerm × Option Writes)

inductive CsrOp where
  | rw | rs | rc
  deriving DecidableEq, Repr

inductive MInstr where
  /-- a user instruction and its length in bytes -/
  | user (i : Instr) (len : Word)
  | csr (op : CsrOp) (rd : Reg) (src : Reg ⊕ BitVec 5) (num : BitVec 12)
  | mret
  /-- a word no RISC-V encoding of this hart uses -/
  | illegal
  deriving DecidableEq, Repr

/-- The major opcodes the hart has no instruction for: the custom ones, OP-V and the reserved ones, and the
prefixes of longer encodings. -/
def noOpcode (w : BitVec 32) : Bool :=
  (opcode w).toNat ∈ [0x0b, 0x2b, 0x5b, 0x7b, 0x57, 0x6b, 0x77, 0x1f, 0x3f, 0x5f, 0x7f]

/-- The instruction that starts at the 32 bits `w` at the pc of a machine-mode program; `none`: a word this machine does not cover. -/
def decodeM (w : BitVec 32) : Option MInstr :=
  match decodeWord w with
  | some (i, len) => some (.user i len)
  | none =>
    if !isWide (w.setWidth 16) then none
    else if w = 0x30200073 then some .mret
    else if noOpcode w then some .illegal
    else if (opcode w).toNat = 0x73 then
      let rd := (rdF w).toFin
      let num := w.extractLsb' 20 12
      match (funct3 w).toNat with
      | 1 => some (.csr .rw rd (.inl (rs1F w).toFin) num)
      | 2 => some (.csr .rs rd (.inl (rs1F w).toFin) num)
      | 3 => some (.csr .rc rd (.inl (rs1F w).toFin) num)
      | 5 => some (.csr .rw rd (.inr (rs1F w)) num)
      | 6 => some (.csr .rs rd (.inr (rs1F w)) num)
      | 7 => some (.csr .rc rd (.inr (rs1F w)) num)
      | _ => none
    else none

/-- The CLINT's registers that a program loads and stores as 8-byte words. -/
def clintCell (a : Word) : Option Cell :=
  if a = 0x2004000 then some .mtimecmp else if a = 0x200bff8 then some .mtime else none

/-- Whether a CSR instruction writes: CSRRW always, the others unless their source field is zero. -/
def csrWrites (op : CsrOp) (src : Reg ⊕ BitVec 5) : Bool :=
  match op, src with
  | .rw, _ => true
  | _, .inl r => r != 0
  | _, .inr i => i != 0

/-- A CSR number whose two top bits are set is read-only. -/
def csrReadOnly (num : BitVec 12) : Bool := num.extractLsb' 10 2 == 3

namespace MState

def withU (m : MState) (u : State) : MState := { m with u := u }

/-- The instruction retired: `minstret` counts it. -/
def retire (m : MState) : MState :=
  { m with cell := fun c => if c = .minstret then m.cell .minstret + 1 else m.cell c }

/-- The interrupt this step takes, if any: in machine mode, enabled by `mstatus.MIE`. -/
def interrupt (T : PrivTable) (m : MState) : Option (BitVec 6) :=
  if m.priv = .M ∧ bits 3 3 (m.cell .mstatus) = 0 then none
  else T.order.find? fun i => (T.pending.eval m 0).getLsbD i.toNat

def illegal (T : PrivTable) (w : BitVec 32) (m : MState) : MState := (T.trap .illegal).run m (w.setWidth 64)

/-- A CSR instruction. Writing a read-only number is illegal. A write to `minstret` stands: this instruction is
not counted over it. A number outside the table, or a write the table does not have, is not covered. -/
def csrStep (T : PrivTable) (op : CsrOp) (rd : Reg) (src : Reg ⊕ BitVec 5) (num : BitVec 12) (w : BitVec 32) (m : MState) :
    MState :=
  let writes := csrWrites op src
  let v := match src with | .inl r => m.u.reg r | .inr i => i.setWidth 64
  if writes && csrReadOnly num then m.illegal T w
  else match T.csr num with
    | none => m
    | some (rd', wr) =>
      let old := rd'.eval m 0
      let new := match op with | .rw => v | .rs => old ||| v | .rc => old &&& ~~~v
      -- `mip` reads with the external line in
      let dest := if num = 0x344 then old ||| (m.cell .meiLine <<< 11) else old
      let m1 := if writes then match wr with | some ws => ws.run m new | none => m else m
      let m2 := m1.withU (m.u.setReg rd dest).nextPc
      if writes && num == 0xb02 then m2 else m2.retire

/-- A user instruction; an 8-byte load or store at a CLINT register reads or writes its cell. -/
def userStep (T : PrivTable) (i : Instr) (len : Word) (m : MState) : MState :=
  match i with
  | .ecall => (T.trap .ecallM).run m 0
  | .ebreak => (T.trap .ebreak).run m 0
  | .load .ld rd rs1 imm =>
    match clintCell (m.u.reg rs1 + imm.signExtend 64) with
    | some c => (m.withU ((m.u.setReg rd (m.cell c)).nextPc len)).retire
    | none => (m.withU (execLen len i m.u)).retire
  | .store .sd rs1 rs2 imm =>
    match clintCell (m.u.reg rs1 + imm.signExtend 64) with
    | some c => { m with u := m.u.nextPc len, cell := fun c' => if c' = c then m.u.reg rs2 else m.cell c' }.retire
    | none => (m.withU (execLen len i m.u)).retire
  | i => (m.withU (execLen len i m.u)).retire

/-- **One step of the hart.** A state whose word this machine does not cover stays as it is. -/
def step (T : PrivTable) (m0 : MState) : MState :=
  let m := T.lines.run m0 0
  match m.interrupt T with
  | some i => (T.trap (.irq i)).run m 0
  | none =>
    let w := fetch m.u
    match decodeM w with
    | some (.user i len) => m.userStep T i len
    | some (.csr op rd src num) => m.csrStep T op rd src num w
    | some .mret => (T.mret.run m 0).retire
    | some .illegal => m.illegal T w
    | none => m

end MState

/-- What the environment does between two steps: some ticks of the clock, then the level of the two lines. -/
structure Inputs where
  ticks : Nat
  mei : Bool
  msi : Bool

def MState.input (m : MState) (e : Inputs) : MState :=
  { m with cell := fun
      | .mtime => m.cell .mtime + BitVec.ofNat 64 e.ticks
      | .mcycle => m.cell .mcycle + BitVec.ofNat 64 e.ticks
      | .meiLine => bit e.mei
      | .msiLine => bit e.msi
      | c => m.cell c }

/-- `k` steps; the environment's inputs `e j` come before step `j`. -/
def MState.steps (T : PrivTable) (e : Nat → Inputs) : Nat → MState → MState
  | 0, m => m
  | k + 1, m => ((MState.steps T e k m).input (e k)).step T

end RvLift.Isa
