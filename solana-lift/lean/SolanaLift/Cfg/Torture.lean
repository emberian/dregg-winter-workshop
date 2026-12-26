-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Cfg.Codec
import SolanaLift.Path.RunDump
import Dsig.Compiler.SlabGadgets

/-! A static registration for the mapped v3 guest in sbpf_cfg_cost.
The input is a runtime loop count and a second, initially zero region.
Specialize the literal stores and in-line the leaf call. On loop fallthrough
switch permanently to a one-instruction dispatcher for the remaining PCs.
The key is independent of the count, the second region's size and the budget. -/
namespace SolanaLift.Cfg.Torture
open Trjitt.Sbpf SolanaLift.Path.RunDump Dsig.Compiler.SlabCircuit Dsig.Compiler.SlabGadgets
set_option autoImplicit false

def slots : Array UInt64 :=
  #[0x1679, 0x17bf, 0x8000000707, 0x2b7, 0x2479, 0x818,
    0x300000000, 0xffe74a73, 0xffe7a571, 0xffe74a6b, 0xffe7a569, 0xffe74a63,
    0xffe7a561, 0xffe74a7b, 0xffe7a479, 0x74873, 0x78571, 0x7486b,
    0x78569, 0x74863, 0x78561, 0x7487b, 0x78479, 0x74773,
    0x77571, 0x7476b, 0x77569, 0x74763, 0x77561, 0x7477b,
    0x77479, 0xe00001085, 0xffffffff00000607, 0xfffd0655, 0x18000000518, 0x100000000,
    0x58d, 0x7487b, 0x71bf, 0x1700000107, 0x82bf, 0x700000207,
    0x8000003b7, 0x717cc4a300000085, 0xb7, 0x95, 0x100000407, 0x95,
    0x55000004a7, 0x95]

private def pat : UInt64 := 0x0102030405060708
private def heap : UInt64 := 0x300000000
private def inp : UInt64 := 0x400000000
private def dst : UInt64 := inp + 128
private def fp : UInt64 := 0x200001000
private def funPtr : UInt64 := 0x100000180
private def copyKey : UInt64 := 0x717cc4a3
private def ones : UInt64 := 0xffffffffffffffff
private def entry := Array.range 19
private abbrev Op := UInt64 × UInt64 × UInt64

private def constant (mask i : Nat) (x : UInt64) : SlabAndRow :=
  ⟨.word mask, .const x.toBitVec, .word i⟩

private def slab (mask zero n : Nat) (rows : List SlabAndRow) : ByteArray :=
  encodeSlabCircuitSlbc {
    numWords := n, pubIoWords := []
    andRows := [⟨.word 0,.const 1,.word 0⟩, .eqLin (.word zero) .zero, addCarryRow 0 mask zero] ++
      ((List.range n).map fun i => ⟨(SlabLin.word mask).not,.word i,.zero⟩) ++ rows }

private def literals (mask base : Nat) (v : Array UInt64) : List SlabAndRow :=
  (List.range v.size).map fun i => constant mask (base+i) v[i]!

private def textValues (pcs : Array Nat) : Array UInt64 :=
  pcs.foldl (fun a pc => (a.push pc.toUInt64).push slots[pc]!) #[]

private def textPorts (base n : Nat) :=
  (Array.range n).map fun i => #[0, base+2*i, base+2*i+1]

-- An unaligned access starts at byte seven of the first cell. Each store
-- replaces the low bytes of the pattern and preserves the other bytes.
private def area (base : UInt64) : Array Op := Id.run do
  let lo := pat <<< 56
  let mut prev : UInt64 := 0
  let mut ops := #[(base,0,lo),(base,lo,lo)]
  for high in [pat >>> 8 &&& 255, pat >>> 8 &&& 0xffffff, pat >>> 8] do
    ops := ops ++ #[(base,lo,lo),(base+8,prev,high),(base,lo,lo),(base+8,high,high)]
    prev := high
  return ops

private def bases := #[fp-32,heap,dst]
private def stores := bases.foldl (fun a b => a ++ area b) #[]
private def initValues : Array UInt64 := Id.run do
  let mut a := #[43,31,pat,pat &&& 0xffffffff,dst,heap,8] ++ textValues (Array.range 31)
  for (addr,old,new) in stores, i in [:stores.size] do
    a := a ++ #[(i+1).toUInt64,addr,old,new]
  for base in bases do a := a ++ #[base+7,1,2,4,8]
  return a

private def initPorts (offset : Nat) := (Array.range 14).map fun i =>
  let p := 93 + 4 * (offset+i)
  #[0,p,p+1,p+2,p+3]

private def initRegion : Codec.Region := Id.run do
  let mut access := #[#[0,9,30,20]]
  for i in [:3] do
    let p := 93 + 4 * stores.size + i * 5
    for j in [1:5] do access := access ++ #[#[0,p,p+j,0],#[0,p,p+j,20]]
  return {
    id := 0, kind := 2, pc := 0, insnCount := 30, entry
    slbc := slab 19 20 (24+initValues.size) ([constant 19 5 0, constant 19 21 30] ++
      addNoOverflowRows 21 22 7 ++ literals 19 24 initValues)
    next := #[0,0,24,3,4,25,6,22,8,9,20,11,26,27,23,28,29,17,18]
    text := textPorts 31 31, ro := #[#[0,20,26]], access
    stack := initPorts 0, heap := initPorts 14, input := #[#[0,2,9,23,23]] ++ initPorts 28
    haltWire := 20, exitWire := 20 }

-- A call of the leaf at 46 changes only r4, and returns to 32. The branch
-- tests the decremented r6. A miss enters the base book at 34 with mode=1.
private def loopText := textValues #[31,46,47,32,33]
private def loopRegion : Codec.Region := {
  id := 1, kind := 2, pc := 31, insnCount := 5, entry
  slbc := slab 19 20 41 ([constant 19 5 31, constant 19 21 5, addCarryRow 12 0 24,
    addCarryRow 26 29 20, ⟨.word 25,.word 29,.zero⟩,
    ⟨.word 29,.const 61,(.word 30 : SlabLin).xor (.word 5)⟩] ++
    addNoOverflowRows 21 22 7 ++ addNoOverflowRows 1 0 23 ++ addNoOverflowRows 25 0 14 ++
    addNoOverflowRows 26 27 0 ++ addNoOverflowRows 27 28 25 ++ literals 19 31 loopText)
  next := #[0,23,2,3,26,30,6,22,8,9,10,11,24,13,25,15,16,17,18]
  text := textPorts 31 5, haltWire := 20, exitWire := 20 }

-- One base lane per instruction. Its selector must name the current pc,
-- so two different selectors cannot both be set. All register values
-- except r4 are known at these PCs. Keep the data path for r4 dynamic.
private def pcs := #[34,36,48,49,37,38,39,40,41,42,43,44,45]

private def state (i : Nat) (step cu value : UInt64) : Array UInt64 :=
  let inside := i == 2 || i == 3
  let mem := if i < 5 then 43 else if i < 11 then 45 else 49
  let a := if i < 6 then inp else if i == 6 then dst else dst+23
  let b := if i < 8 then 0 else if i == 8 then heap else heap+7
  #[if i == 13 then 0 else 1,step,mem,if i < 11 then 0 else 1,1,
    (pcs[i]?.getD 45).toUInt64,if inside then 1 else 0,cu,
    0,a,b,if i < 10 then 0 else 8,value,if i == 0 then 0x05060708 else funPtr,
    0,dst,heap,0,if inside then fp + 4096 else fp]

private def charge (i : Nat) : UInt64 := if i == 10 then 11 else 1
private def constants : Array UInt64 :=
  #[35,slots[35]!,copyKey,10,8,heap,heap+8,dst+16,dst+24,pat <<< 56,pat >>> 8,
    43,44,45,46,47,48,heap+7,dst+23]

private def dispatcher : ByteArray := Id.run do
  let mut rows := addNoOverflowRows 1 0 20 ++ addNoOverflowRows 26 40 7 ++
    [.eqLin (.word 41) (.shift 12 (.sll 56)),.eqLin (.word 42) (.shift 12 (.srl 8))]
  let mut any := SlabLin.zero
  for i in [:13] do
    let flag := 45+i
    let mask := 58+i
    any := any.xor (.word flag)
    let want := state i 0 0 0 ++ state (i+1) 0 0 0
    rows := [⟨.word flag,.const 1,.word flag⟩,addCarryRow flag mask 39] ++ rows
    for j in [:38] do
      unless [1,7,12,20,26,31].contains j do
        rows := ⟨.word mask,(SlabLin.word j).xor (.const want[j]!.toBitVec),.zero⟩ :: rows
    for (j,x) in [(40,charge i),(43,slots[pcs[i]!]!),(44,if i == 12 then (1 : UInt64) else 0)] do
      rows := ⟨.word mask,(SlabLin.word j).xor (.const x.toBitVec),.zero⟩ :: rows
  return slab 38 39 (71+constants.size) ([.eqLin any (.word 0),
    ⟨.word 60,.const 0x55,(SlabLin.word 31).xor (.word 12)⟩] ++ literals 38 71 constants ++ rows)

private def baseRegion : Codec.Region := {
  id := 2, kind := 1, pc := 34, insnCount := 1, entry, slbc := dispatcher
  next := (Array.range 19).map fun i => i+19
  text := #[#[0,5,43],#[45,71,72]]
  heap := #[#[49,82,76,80,41],#[49,83,77,81,42]]
  span := #[#[55,84,76,41,41],#[55,85,77,42,42],#[55,86,78,39,41],#[55,87,79,39,42]]
  access := #[#[49,88,75,0],#[55,88,75,39],#[55,89,75,0]]
  call := #[#[55,39,73,9,10,11,12,13,39,74]]
  haltWire := 44, exitWire := 27 }

def key (elf : ByteArray) (im : LoadedElf) (p : VerifiedProgram) : Except String Codec.Key := do
  unless p.version == .v3 && p.entryPc == 0 && im.text.size == slots.size*8 &&
      im.rodata.size == 8 && readU64LE im.rodata 0 == pat &&
      (Array.range slots.size).all (fun i => readU64LE im.text (8*i) == slots[i]!) do
    throw "not the mapped v3 call and memory guest"
  return {elf, version := 3, entryPc := 0, text := slots, rodataVaddr := 0, rodata := im.rodata
          regions := #[initRegion,loopRegion,baseRegion]}

private def tailRows (n cu : UInt64) : Array (Array UInt64) := Id.run do
  let mut rows := #[]
  let mut left := cu
  let mut x := pat + n
  for i in [:13] do
    let step := n+1+i.toUInt64
    let y := if i == 2 then x ^^^ 0x55 else x
    let flags := (Array.range 13).map fun j => if j == i then (1 : UInt64) else 0
    let row := state i step left x ++ state (i+1) (step+1) (left-charge i) y ++
      #[ones,0,charge i,x <<< 56,x >>> 8,slots[pcs[i]!]!,if i == 12 then 1 else 0] ++
      flags ++ flags.map (fun b => 0-b) ++ constants
    rows := rows.push row
    x := y
    left := left - charge i
  return rows

def witness (k : Codec.Key) (d : Run) : Except String Codec.Witness := do
  let #[a,b] := d.input | throw "two mapped regions expected"
  let #[(0,first),(1,after)] := d.final | throw "two final regions expected"
  let #[sys] := d.sys | throw "one memcpy expected"
  let n := readU64LE a.data 0
  let x := (pat+n) ^^^ 0x55
  let used := 53+5*n.toNat
  let bytes := pushU64LE .empty x.toBitVec
  unless d.vasAdjust && d.version == 3 && d.entryPc == 0 && d.status == 0 && d.r0 == 0 &&
      d.cu < 2^63 && d.heapSize == 32768 && d.stackSize ≥ 8192 && n > 0 && n.toNat ≤ 65536 &&
      d.cuLeft + used == d.cu && d.steps+10 == used && a.off == 0 && a.data.size == 8 &&
      !a.writable && first == a.data && b.off == 128 && b.writable && b.data.size ≥ 31 &&
      b.data.data.all (· == 0) && d.regs.extract 0 11 == #[(0 : UInt64),inp,0,0,0,0,0,0,0,0,fp] do
    throw "unexpected memory, registers or execution counts"
  let expected := b.data.extract 0 7 ++ pushU64LE .empty pat.toBitVec ++ b.data.extract 15 23 ++
    bytes ++ b.data.extract 31 b.data.size
  let args := #[dst+23,heap+7,8,x,funPtr]
  unless expected == after && sys.key.toUInt64 == copyKey && sys.pc == 43 && sys.args == args &&
      sys.cuBefore == d.cuLeft+12 && sys.cuAfter == d.cuLeft+2 && sys.r0 == 0 &&
      sys.status == 0 && sys.callee.isNone && sys.changes == #[(dst+23,bytes)] do
    throw "unexpected memcpy record or output"
  let cu := d.cu.toUInt64
  let start := #[(1 : UInt64),0,0,0,0,0,0,cu,0,inp,0,0,0,0,0,0,0,0,fp,ones,0,30,cu-30,n] ++ initValues
  let mut body := #[]
  for i in [:n.toNat] do
    let j := i.toUInt64
    let r := n-j-1
    let z : UInt64 := if r == 0 then 1 else 0
    let left := cu-30-5*j
    body := body.push (#[(1 : UInt64),1+j,43,0,0,31,0,left,0,inp,0,0,pat+j,0x05060708,n-j,dst,heap,0,fp,
      ones,0,5,left-5,j+2,pat+j+1,r,z,1-z,r-(1-z),0-z,if z == 1 then 34 else 31] ++ loopText)
  let lo := x <<< 56
  let hi := x >>> 8
  let memory := #[(inp,n,n)] ++ stores ++ #[(heap,pat <<< 56,lo),(heap+8,pat >>> 8,hi),
    (heap,lo,lo),(heap+8,hi,hi),(dst+16,0,lo),(dst+24,0,hi)]
  return {key := k.encode, budget := cu, used := used.toUInt64, exitCode := 0
          heapSize := d.heapSize.toUInt64, initialR2 := 0, memory
          accounts := #[⟨inp,false,a.data,first⟩,⟨dst,true,b.data,after⟩]
          calls := #[⟨copyKey,args,0,10,#[(heap+7,bytes)],#[(dst+23,bytes)]⟩]
          groups := #[⟨0,start.size,#[start]⟩,⟨1,41,body⟩,⟨2,90,tailRows n (cu-30-5*n)⟩]}

end SolanaLift.Cfg.Torture
