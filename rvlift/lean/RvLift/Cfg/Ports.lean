-- SPDX-License-Identifier: AGPL-3.0-or-later
import RvLift.Cfg.Gates
import RvLift.Cfg.SymMem

namespace RvLift.Cfg.Gate
open RvLift.Isa

/-- On an enabled load the lookup and the RAM key set are disjoint.
On a store only RAM is admissible. One clock tick per actual RAM link. -/
def cell (active store base bits payload : Wire) : Build Wire := do
  let rd ← fresh fun f =>
    let k := f.atW base
    f.cells[k]?.getD (f.elf.cell k)
  let rom ← fresh fun f =>
    bit (f.atW active == 1 && f.atW store == 0 && !f.elf.portKey (f.atW base))
  boolean rom
  same (← band active rom) rom
  same (← band store rom) zero
  let ram ← bx active rom
  let wr ← bx rd (← band bits (← bx rd payload))
  let clock := (← get).clock
  let next ← add clock ram true
  modify fun g => {g with
    clock := next
    rom := g.rom.push [rom,en,base,rd]
    mem := g.mem.push [ram,clock,base,rd,wr]}
  act fun f =>
    if f.atW ram == 0 then f else
    let k := f.atW base
    let v := f.atW wr
    {f with
      bad := f.bad || !f.elf.portKey k
      cells := f.cells.insert k v
      trace := f.trace.push ⟨k,f.atW rd,v⟩}
  return rd

/-- An access has a byte mask of its *unshifted* width. invOff is taken
modulo 8. In particular offset zero must explicitly kill the high mask.
Full-width loads return the assembled word, narrower loads still need ext. -/
def access (active store addr width value : Wire) (known : Option Nat := none) :
    Build Wire := do
  let base ← mask addr (~~~7)
  let off ← mask addr 7
  let wrMask ← gated store width
  let move := fun (op : SOp) (x : Wire) =>
    match known with
    | some d => shift op x (8*d)
    | none => barrel op x off 3 8
  let lo ← cell active store base (← move .slli wrMask) (← move .slli value)
  let a ← move .srli lo
  if let some d := known then
    -- A known offset is supplied only for statically single-cell accesses.
    same off (← lit (BitVec.ofNat 64 d))
    return a
  let invOff ← neg off
  let shifted ← barrel .srli width invOff 3 8
  let crosses ← band (← nz off) (← nz shifted)
  let base1 ← add base (← left crosses 3)
  let hiMask ← gated (← band crosses store) shifted
  let hi ← cell active store base1 hiMask (← barrel .srli value invOff 3 8)
  bx a (← gated crosses (← barrel .slli hi invOff 3 8))

def address : SymAddr → Build Wire
  | .const c => lit c
  | .dyn i => pure i
  | .based i d => do add i (← lit d)

def single (addr : SymAddr) (n : Nat) : Option Nat :=
  match addr with
  | .const c => if byteOff c + n ≤ 8 then some (byteOff c) else none
  | _ => none

abbrev Buffer := List (SRec Wire)

def flush (log : Buffer) (active := en) : Build Unit := do
  for r in log do
    let n := r.width.bytes
    let _ ← access active active (← address r.addr) (← lit (widthMask n)) r.val (single r.addr n)

def spill (log : Buffer) (r : SRec Wire) (active := en) : Build Buffer := do
  if !allKnownOffsets log r.addr then
    flush log active
    return [r]
  return symPushOverwrite log r

def reload (log : Buffer) (op : LOp) (addr : SymAddr) (active := en) : Build (Wire × Buffer) := do
  let mut keep := log
  match symForwardLoad log op addr with
  | .hit r off => return (← ext op (← right r.val (8*off)), log)
  | .mustFlush =>
    flush log active
    keep := []
  | .bypass => pure ()
  let n := op.width.bytes
  let raw ← access active zero (← address addr) (← lit (widthMask n)) zero (single addr n)
  return (← ext op raw, keep)

/-- This checks the actual emission path, including the port list. -/
theorem reload_sp24_no_ports :
    ((reload [⟨.based 3 24, .sd, 5⟩] .ld (.based 3 24)).run {}).2.mem.size = 0 := by
  rfl

#assert_std_axioms reload_sp24_no_ports

end RvLift.Cfg.Gate
