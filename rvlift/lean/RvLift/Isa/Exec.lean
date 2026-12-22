import RvLift.Isa.Decode16
import RvLift.Isa.Sem

/-!
# Executing RV64IMC (Zca)

`execLen len i s` is the effect of one instruction of `len` bytes: the interpreter `Sem.run` of the
table entry `semAt len i` (`RvLift.Isa.Sem`, which states what each instruction does, the faults and
the ECALL interface); `exec i s` is the 32-bit case. `step` fetches at the pc, decodes and executes;
`run fuel` steps until the machine stops or the fuel runs out, counting executed instructions.

* Fetch (`decodeAt`) reads the 16-bit parcel at the pc. If its low two bits are not `11` it is a
  compressed instruction, executed as its base form over 2 bytes. Otherwise the instruction is the
  32-bit little-endian word at the pc, whose second parcel may lie in the next page.
* An odd pc at fetch stops the machine (`Fault.fetchMisaligned`).
* An illegal encoding stops the machine (`Fault.illegal`).
-/

namespace RvLift.Isa

/-- The effect of an instruction of `len` bytes on a running machine: its table entry, run. -/
def execLen (len : Word) (i : Instr) (s : State) : State := (semAt len i).run s

/-- One 32-bit instruction's effect on a running machine. -/
def exec (i : Instr) (s : State) : State := (sem i).run s

theorem execLen_four (i : Instr) (s : State) : execLen 4 i s = exec i s := rfl

/-- The 16-bit parcel at the pc. -/
def parcel (s : State) : BitVec 16 := s.mem.read16 s.pc

/-- The 32-bit word at the pc. -/
def fetch (s : State) : BitVec 32 := s.mem.read32 s.pc

/-- The instruction at the pc and its length in bytes. -/
def decodeAt (s : State) : Option (Instr × Word) :=
  if isWide (parcel s) then (decode (fetch s)).map (·, 4) else (decode16 (parcel s)).map (·, 2)

/-- The instruction that starts at the 32 bits `w`, and its length in bytes. -/
def decodeWord (w : BitVec 32) : Option (Instr × Word) :=
  if isWide (w.setWidth 16) then (decode w).map (·, 4) else (decode16 (w.setWidth 16)).map (·, 2)

theorem parcel_eq (s : State) : parcel s = (fetch s).setWidth 16 := by
  simp only [parcel, fetch, Mem.read32, BitVec.setWidth_append]
  simp

/-- The instruction at the pc is a function of the 32 bits there. -/
theorem decodeAt_eq (s : State) : decodeAt s = decodeWord (fetch s) := by
  simp only [decodeAt, decodeWord, parcel_eq]

/-- A word that `decode` accepts is a 32-bit instruction. -/
theorem decodeWord_of_decode {w : BitVec 32} {i : Instr} (h : decode w = some i) :
    decodeWord w = some (i, 4) := by
  simp only [decodeWord, isWide_of_decode h, h, ite_true, Option.map_some]

theorem decodeAt_of_decode {s : State} {i : Instr} (h : decode (fetch s) = some i) :
    decodeAt s = some (i, 4) := (decodeAt_eq s).trans (decodeWord_of_decode h)

/-- One step: a machine that is not running stays as it is. -/
def step (s : State) : State :=
  match s.status with
  | .running =>
    if aligned2 s.pc then
      match decodeAt s with
      | some (i, len) => execLen len i s
      | none => s.stop (.illegal s.pc (fetch s))
    else s.stop (.fetchMisaligned s.pc)
  | _ => s

/-- Step at most `fuel` times, stopping when the machine stops running; `k` counts the
instructions executed (the one that halts or faults included). -/
def runFrom : Nat → Nat → State → Nat × State
  | 0, k, s => (k, s)
  | n + 1, k, s =>
    match s.status with
    | .running => runFrom n (k + 1) (step s)
    | _ => (k, s)

/-- Run from `s` for at most `fuel` instructions: (instructions executed, final state). -/
def run (fuel : Nat) (s : State) : Nat × State := runFrom fuel 0 s

end RvLift.Isa
