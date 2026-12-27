-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.TrjittBatch.Lower

/-! One translation for the original byte range. Split at the aligned-cell
boundary using a barrel shifter. The same gates produce K1 (dummy values)
and W1 (values read from the chronological cell map). -/
namespace SolanaLift.TrjittBatch.Emit.Static
open Trjitt.Sbpf Dsig.Compiler.SlabCircuit Cfg
set_option autoImplicit false

private def band (x y : Nat) := gate (.word x) (.word y)
private def bxor (x y : Nat) := linear ((SlabLin.word x).xor (.word y))

/-- Produce exactly one tape entry when enabled. Guest accesses must also
hit the permission table. Saved frames have dedicated addresses beyond
the guest stack and cannot be named by a translated guest access. -/
private def recordCell (en addr rd wr : Nat) (frame := false) : M Unit := do
  let i := (← get).cursor
  let cursor ← add i en true
  let port := fun b => #[b,i,addr,rd,wr]
  if frame then
    modify fun s => {s with stackPorts := s.stackPorts.push (port en)}
  else
    let tag ← linear (.shift addr (.srl 32))
    let stack ← band en (← isZero (← bxor tag (← lit 2)))
    let heap ← band en (← isZero (← bxor tag (← lit 3)))
    let input ← sub (← sub en stack true) heap true
    modify fun s => {s with
      stackPorts := s.stackPorts.push (port stack)
      heapPorts := s.heapPorts.push (port heap)
      mapped := s.mapped.push (port input)}
  modify fun s => {s with cursor}
  if (← val en) == 1 then
    let a ← val addr
    let old ← val rd
    let value ← val wr
    modify fun s => {s with cells := s.cells.insert a value, ops := s.ops.push (a,old,value)}

private def readCell (addr : Nat) : M Nat := do
  let a ← val addr
  wire ((← get).cells.getD a 0)

def frameCell (depth offset en : Nat) (save : Option Nat) : M Nat := do
  let addr ← add (← linear (.shift depth (.sll 6))) (← lit (0x200040000 + 8*offset.toUInt64))
  let rd ← readCell addr
  recordCell en addr rd (save.getD rd) true
  return rd

private def part (im : LoadedElf) (addr ram ro : Nat)
    (write : Option (Nat × Nat)) : M Nat := do
  let rd ← readCell addr
  let mut wr := rd
  if let some (bits,src) := write then
    wr ← bxor rd (← band bits (← bxor rd src))
  recordCell ram addr rd wr
  if write.isSome then return rd
  let va ← val addr
  let base := if im.version.lowerRodataVaddr then 0 else im.rodataVaddr
  let off := (va-base).toNat
  let mut v := 0
  for j in [:8] do
    if off+j < im.rodata.size then
      v := v ||| (im.rodata[off+j]!.toUInt64 <<< (8*j).toUInt64)
  let data ← wire v
  modify fun s => {s with roPorts := s.roPorts.push #[ro,addr,data]}
  selectWire ro data rd

def access (im : LoadedElf) (r : Reg) (off : Int16) (w : MemWidth)
    (write : Option Nat := none) : M Nat := do
  let a ← add (← reg r) (← lit (sextInt64 off.toInt))
  let n := w.bytes.toNat
  let width ← lit n.toUInt64
  let mut ro := 20
  if write.isNone then
    ro ← ltWire a (← lit 0x200000000)
    let base := if im.version.lowerRodataVaddr then 0 else im.rodataVaddr
    eq (← band ro (← ltWire a (← lit base))) 20
    let top ← lit (base+im.rodata.size.toUInt64)
    eq (← band ro (← ltWire top (← add a width true))) 20
  let ram ← sub 0 ro true
  modify fun s => {s with access := s.access.push #[ram,a,width,if write.isSome then 0 else 20]}
  let addr ← gate (.word a) (.const (ones-7).toBitVec)
  let offset ← mask a 3
  let spill ← ltWire (← lit (8-n).toUInt64) offset
  let shift ← linear (.shift offset (.sll 3))
  let inv ← sub 20 shift
  let mut lowWrite := none
  let mut highWrite := none
  if let some x := write then
    let bits ← lit (2^(8*n)-1 : Nat).toUInt64
    lowWrite := some (← barrelShift bits shift 6 .sll, ← barrelShift x shift 6 .sll)
    highWrite := some (← barrelShift bits inv 6 .srl, ← barrelShift x inv 6 .srl)
  let lo ← part im addr ram ro lowWrite
  let hi ← part im (← add addr (← lit 8)) (← band ram spill) (← band ro spill) highWrite
  if write.isSome then return 20
  let low ← barrelShift lo shift 6 .srl
  let high ← selectWire spill (← barrelShift hi inv 6 .sll) 20
  mask (← bxor low high) (8*n)

end SolanaLift.TrjittBatch.Emit.Static
