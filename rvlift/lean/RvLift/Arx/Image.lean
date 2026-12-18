import RvLift.Elf
import RvLift.Arx.Lift

/-!
# The code and read-only bytes of an ELF, for the lifter

`Elf.codeWord` is the 32-bit word at an address of the loaded image and `Elf.romByte` a byte of a
segment that is not writable (text and read-only data, zero-filled to its memory size), `none`
elsewhere. `Elf.cfgOf` is the lifter's configuration for a region of that program. A region's
receiver computes the same configuration from the ELF.
-/

namespace RvLift
open RvLift.Isa RvLift.Arx

/-- Byte `a` of a segment's image, if the segment holds it. -/
def Segment.byteAt (seg : Segment) (a : Word) : Option (BitVec 8) :=
  if seg.vaddr.toNat ≤ a.toNat ∧ a.toNat < seg.vaddr.toNat + seg.memsz.toNat then
    let o := a.toNat - seg.vaddr.toNat
    some (if o < seg.data.size then (seg.data.get! o).toBitVec else 0)
  else none

/-- A byte of a segment that is not writable. -/
def Elf.romByte (e : Elf) (a : Word) : Option (BitVec 8) :=
  (e.segments.filter fun s => s.flags &&& PF_W == 0).findSome? (·.byteAt a)

/-- The instruction word at `a` in the read-only segments (zero elsewhere). -/
def Elf.codeWord (e : Elf) (a : Word) : BitVec 32 :=
  Mem.read32 (fun x => (e.romByte x).getD 0) a

/-- The lifter's configuration for a region of `e` with inputs `srcs` and known registers. -/
def Elf.cfgOf (e : Elf) (srcs : List Src) (known : List (Reg × Word)) : Cfg :=
  { code := e.codeWord, rom := e.romByte, srcs, known }

end RvLift
