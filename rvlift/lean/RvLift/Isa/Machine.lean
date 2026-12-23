/-!
# The RV64IM machine state

The unprivileged RV64I base with the M extension (RISC-V ISA Manual, Volume I), as the
Ethereum Foundation's zkVM standard v0 fixes it: RV64IM + Zicclsm, so loads and stores
at any alignment are performed byte by byte. XLEN = 64, IALIGN = 16: compressed instructions (Zca) are
executed as the base instructions they stand for (`RvLift.Isa.decode16`).

* `pc : BitVec 64`, the integer registers `x : Fin 32 → BitVec 64`; `x0` reads zero
  (`State.reg`) and writes to it are discarded (`State.setReg`).
* Memory is total and byte-addressed: `BitVec 64 → BitVec 8`, little-endian.
* The environment of a zkVM guest: the private input bytes not yet read, the public
  output bytes committed so far, and whether the machine runs, halted with an exit
  code, or stopped at a fault (abnormal termination, `RvLift.Isa.Fault`).

The ECALL interface is `ecallExec`, in `RvLift.Isa.Sem`.
-/

namespace RvLift.Isa

/-- A register index `x0 … x31`. -/
abbrev Reg := Fin 32

/-- An XLEN = 64 value. -/
abbrev Word := BitVec 64

/-- Byte-addressed memory over the whole 64-bit address space. -/
abbrev Mem := Word → BitVec 8

namespace Mem

/-- Little-endian reads: the byte at the lowest address is the least significant. -/
def read8 (m : Mem) (a : Word) : BitVec 8 := m a
def read16 (m : Mem) (a : Word) : BitVec 16 := m (a + 1) ++ m a
def read32 (m : Mem) (a : Word) : BitVec 32 := read16 m (a + 2) ++ read16 m a
def read64 (m : Mem) (a : Word) : BitVec 64 := read32 m (a + 4) ++ read32 m a

def write8 (m : Mem) (a : Word) (v : BitVec 8) : Mem := fun b => if b = a then v else m b
def write16 (m : Mem) (a : Word) (v : BitVec 16) : Mem :=
  write8 (write8 m a (v.extractLsb' 0 8)) (a + 1) (v.extractLsb' 8 8)
def write32 (m : Mem) (a : Word) (v : BitVec 32) : Mem :=
  write16 (write16 m a (v.extractLsb' 0 16)) (a + 2) (v.extractLsb' 16 16)
def write64 (m : Mem) (a : Word) (v : BitVec 64) : Mem :=
  write32 (write32 m a (v.extractLsb' 0 32)) (a + 4) (v.extractLsb' 32 32)

/-- Write a list of bytes at consecutive addresses from `a`. -/
def writeBytes (m : Mem) (a : Word) : List (BitVec 8) → Mem
  | [] => m
  | b :: bs => writeBytes (write8 m a b) (a + 1) bs

/-- The `n` bytes at consecutive addresses from `a`. -/
def readBytes (m : Mem) (a : Word) : Nat → List (BitVec 8)
  | 0 => []
  | n + 1 => m a :: readBytes m (a + 1) n

end Mem

/-- Why the machine stopped abnormally. -/
inductive Fault where
  /-- The pc is odd at fetch. -/
  | fetchMisaligned (pc : Word)
  /-- A taken jump or branch whose target is odd (reported on the
  jump, as the manual's instruction-address-misaligned exception). -/
  | jumpMisaligned (pc target : Word)
  /-- Neither the 16-bit parcel nor the 32-bit word at the pc is an instruction; `w` is that word. -/
  | illegal (pc : Word) (w : BitVec 32)
  | ebreak (pc : Word)
  /-- An ECALL outside the interface of `RvLift.Isa.Sem` (the call number `a7` or a
  file descriptor it does not define). -/
  | ecall (pc a7 a0 : Word)
  deriving DecidableEq, Repr

inductive Status where
  | running
  /-- Halted through the exit call with this code; 0 is success. -/
  | halted (code : Word)
  | fault (f : Fault)
  deriving DecidableEq, Repr

structure State where
  pc : Word
  x : Reg → Word
  mem : Mem
  /-- Private input bytes not yet read. -/
  input : List (BitVec 8)
  /-- Public output committed so far, in order. -/
  output : List (BitVec 8)
  status : Status

namespace State

/-- Read a register; `x0` reads zero. -/
def reg (s : State) (r : Reg) : Word := if r = 0 then 0 else s.x r

/-- Write a register; a write to `x0` is discarded. -/
def setReg (s : State) (r : Reg) (v : Word) : State :=
  if r = 0 then s else { s with x := fun i => if i = r then v else s.x i }

def setPc (s : State) (pc : Word) : State := { s with pc := pc }

/-- Fall through an instruction of `len` bytes. -/
def nextPc (s : State) (len : Word := 4) : State := { s with pc := s.pc + len }

def stop (s : State) (f : Fault) : State := { s with status := .fault f }

end State

/-- Sign-extend a 32-bit result to XLEN (the W instructions, LW, LUI). -/
abbrev sext32 (v : BitVec 32) : Word := v.signExtend 64

/-- The low 32 bits of a register (the operand of a W instruction). -/
abbrev lo32 (v : Word) : BitVec 32 := v.setWidth 32

end RvLift.Isa
