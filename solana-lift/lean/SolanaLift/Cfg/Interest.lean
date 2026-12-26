-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Cfg.Codec
import SolanaLift.Path.RunDump
import Dsig.Compiler.SlabGadgets

/-! Static regions for the v3 fixed-point accrual guest in sbpf_cfg_cost.
Register only this exact relocated text. The input contains principal and
iteration count. The loop stores the principal at [r10-8] and immediately
reloads it into r4. Forward the reload from the store, keeping the store
visible to Twist. All visits share one loop circuit. -/
namespace SolanaLift.Cfg.Interest
open Trjitt.Sbpf SolanaLift.Path.RunDump Dsig.Compiler.SlabCircuit Dsig.Compiler.SlabGadgets
set_option autoImplicit false

def slots : Array UInt64 :=
  #[0x1279, 0x81379, 0xfff82a7b, 0x6100000227, 0x1000000277, 0xfff8a479,
    0x420f, 0xffffffff00000307, 0xfff90355, 0x217b, 0xb7, 0x95]

private def constant (i : Nat) (x : UInt64) : SlabAndRow :=
  ⟨.word 19, .const x.toBitVec, .word i⟩

private def literals (pc count : Nat) : Array UInt64 := Id.run do
  let mut xs := #[]
  for j in [pc:pc+count] do xs := xs.push j.toUInt64 |>.push slots[j]!
  return xs

-- 0..18 entry, 19 broadcast enable, 20 zero, 21 next step, 22 mem+1,
-- 23 remaining units, 24 charge, 25 width. Each region's own words and
-- then (pc, opcode) pairs follow.
private def circuit (pc cost first : Nat) (extra : List SlabAndRow)
    (muls : List SlabMul64Row := []) : SlabCircuit :=
  let n := first + 2 * cost
  let lit := literals pc cost
  { numWords := n, pubIoWords := [], mulRows := muls
    andRows :=
      [⟨.word 0, .const 1, .word 0⟩, .eqLin (.word 20) .zero, addCarryRow 0 19 20,
       constant 5 pc.toUInt64, constant 24 cost.toUInt64, constant 25 8] ++
      addNoOverflowRows 1 0 21 ++ addNoOverflowRows 2 0 22 ++ addNoOverflowRows 23 24 7 ++
      ((List.range n).map fun i => ⟨(SlabLin.word 19).not, .word i, .zero⟩) ++
      ((List.range lit.size).map fun j => constant (first+j) lit[j]!) ++ extra }

private def load : SlabCircuit :=
  circuit 0 2 31 ([constant 28 0x400000008, constant 29 2] ++ addNoOverflowRows 22 0 30)

-- product (27,28), increment 29, new balance 30, decremented count 31,
-- zero test 32, nonzero 33, remainder 34, -zero 35, target 36.
private def loopBody : SlabCircuit :=
  circuit 2 7 38
    ([constant 26 97, .eqLin (.word 29) (.shift 27 (.srl 16)), addCarryRow 10 29 30,
      addCarryRow 32 35 20, ⟨.word 31, .word 35, .zero⟩,
      ⟨.word 35, .const 11, (.word 36 : SlabLin).xor (.word 5)⟩,
      constant 37 0x200000ff8] ++
      addNoOverflowRows 31 0 11 ++ addNoOverflowRows 32 33 0 ++ addNoOverflowRows 33 34 31)
    [⟨.word 10, .word 26, .word 27, .word 28⟩]

private def finish : SlabCircuit := circuit 9 3 27 [.eqLin (.word 11) .zero]

private def record (id pc cost first : Nat) (c : SlabCircuit) (next : Array Nat) : Codec.Region :=
  { id, pc := pc.toUInt64, kind := 0, insnCount := cost, slbc := encodeSlabCircuitSlbc c
    entry := (List.range 19).toArray, next
    text := (Array.range cost).map fun j => #[0,first+2*j,first+2*j+1]
    haltWire := if id == 2 then 0 else 20
    exitWire := 20 }

def regions : Array Codec.Region :=
  #[{ (record 0 0 2 31 load #[0,21,30,3,4,29,6,23,8,9,26,27,12,13,14,15,16,17,18]) with
        input := #[#[0,2,9,26,26], #[0,22,28,27,27]]
        access := #[#[0,9,25,20], #[0,28,25,20]] },
    { (record 1 2 7 38 loopBody #[0,21,22,3,4,36,6,23,8,9,30,31,10,13,14,15,16,17,18]) with
        stack := #[#[0,2,37,12,10]]
        access := #[#[0,37,25,0], #[0,37,25,20]] },
    { (record 2 9 3 27 finish #[20,21,22,3,4,5,6,23,20,9,10,11,12,13,14,15,16,17,18]) with
        input := #[#[0,2,9,26,10]]
        access := #[#[0,9,25,0]] }]

def key (elf : ByteArray) (im : LoadedElf) (p : VerifiedProgram) : Except String Codec.Key := do
  unless p.version == .v3 && p.entryPc == 0 && im.text.size == slots.size * 8 &&
      (Array.range slots.size).all (fun i => readU64LE im.text (8*i) == slots[i]!) do
    throw "not the v3 fixed-point accrual program"
  return { elf, version := 3, entryPc := 0, text := slots, rodataVaddr := 0, rodata := im.rodata, regions }

private def lane (step cursor pc cu cost x y z fp r2 : UInt64) : Array UInt64 :=
  #[1,step,cursor,0,1,pc,0,cu,0,0x400000000,x,y,z,0,0,0,0,0,fp,
    0xffffffffffffffff,0,step+1,cursor+1,cu-cost,cost,8] |>.set! 10 (if pc == 0 then r2 else x)

def witness (k : Codec.Key) (d : Run) : Except String Codec.Witness := do
  let some a := d.input[0]? | throw "missing principal and iteration count"
  let some (0,after) := d.final[0]? | throw "missing final balance"
  let fp : UInt64 := 0x200001000
  unless d.vasAdjust && d.version == 3 && d.entryPc == 0 && d.sys.isEmpty &&
      d.status == 0 && d.r0 == 0 && d.cu < 2^63 && d.heapSize == 32768 && d.stackSize ≥ 4096 &&
      d.input.size == 1 && a.off == 0 && a.data.size == 16 && a.writable && d.final.size == 1 &&
      d.regs.size ≥ 11 && d.regs.extract 0 11 == #[(0 : UInt64),0x400000000,d.regs[2]!,0,0,0,0,0,0,0,fp] do
    throw "unexpected entry, mapping or completion"
  let r2 := d.regs[2]!
  let initial := readU64LE a.data 0
  let n := readU64LE a.data 8
  let used := 5 + 7 * n.toNat
  unless n > 0 && n.toNat ≤ 2^20 && used == d.steps && d.cuLeft + used == d.cu do
    throw "invalid iteration or unit count"
  let start := lane 0 0 0 d.cu.toUInt64 2 0 0 0 fp r2 ++
    #[initial,n,0x400000008,2,2] ++ literals 0 2
  let mut ops : Array (UInt64 × UInt64 × UInt64) := #[(0x400000000,initial,initial),(0x400000008,n,n)]
  let mut body := #[]
  let mut x := initial
  let mut spill : UInt64 := 0
  for i in [:n.toNat] do
    let prod := x.toNat * 97
    let lo := prod.toUInt64
    let inc := lo >>> 16
    let y := n - i.toUInt64
    let z : UInt64 := if y == 1 then 1 else 0
    let row := lane (1+i.toUInt64) (2+i.toUInt64) 2 (d.cu-2-7*i).toUInt64 7 x y spill fp r2
    body := body.push (row ++ #[97,lo,(prod / 2^64).toUInt64,inc,x+inc,y-1,z,1-z,
      y-1-(1-z),0-z,if z == 1 then 9 else 2,0x200000ff8] ++ literals 2 7)
    ops := ops.push (0x200000ff8,spill,x)
    spill := x
    x := x + inc
  let last := lane (n+1) (n+2) 9 (d.cuLeft+3).toUInt64 3 x 0 spill fp r2 ++ #[initial] ++ literals 9 3
  unless after.size == 16 && readU64LE after 0 == x && readU64LE after 8 == n do
    throw "wrong final balance or iteration count"
  return { key := k.encode, budget := d.cu.toUInt64, used := used.toUInt64, exitCode := 0
           heapSize := d.heapSize.toUInt64, initialR2 := r2
           accounts := #[⟨0x400000000,true,a.data,after⟩]
           memory := ops.push (0x400000000,initial,x)
           groups := #[⟨0,35,#[start]⟩,⟨1,52,body⟩,⟨2,33,#[last]⟩] }

end SolanaLift.Cfg.Interest
