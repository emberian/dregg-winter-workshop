import RvLift.Isa.Decode
import RvLift.Isa.Sem

/-!
# Executing RV64IM

`exec i s` is the effect of one instruction: the interpreter `Sem.run` of the table entry
`sem i` (`RvLift.Isa.Sem`, which states what each instruction does, the faults and the
ECALL interface). `step` fetches the 32-bit little-endian word at the pc, decodes it and
executes it; `run fuel` steps until the machine stops or the fuel runs out, counting
executed instructions.

* A pc that is not a multiple of 4 at fetch stops the machine (`Fault.fetchMisaligned`).
* An illegal encoding stops the machine (`Fault.illegal`).
-/

namespace RvLift.Isa

/-- One instruction's effect on a running machine: its table entry, run. -/
def exec (i : Instr) (s : State) : State := (sem i).run s

/-- The instruction word at the pc. -/
def fetch (s : State) : BitVec 32 := s.mem.read32 s.pc

/-- One step: a machine that is not running stays as it is. -/
def step (s : State) : State :=
  match s.status with
  | .running =>
    if aligned4 s.pc then
      match decode (fetch s) with
      | some i => exec i s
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
