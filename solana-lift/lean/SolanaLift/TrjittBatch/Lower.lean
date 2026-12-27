-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.TrjittBatch.Gadgets
import Trjitt.Ir.FastFrontend
import Trjitt.Ir.Lower
import Trjitt.Decompile.Udiv128Cert

/-! Specialize the control edges and effective addresses. These are
registration data. Every path choice and every address depending on a
lane is constrained. All scalar ALU ops (including unsigned/signed div/mod,
dynamic shifts, shmul and hor64) lower to dynamic wire gadgets with zero
operand freezing. -/
namespace SolanaLift.TrjittBatch.Emit
open Trjitt Trjitt.Ir Trjitt.Sbpf Trjitt.Backend SolanaLift.Path.RunDump
open Dsig.Compiler.SlabCircuit Cfg
set_option autoImplicit false

def mask (a : Nat) (bits : Nat) : M Nat := do
  if bits == 64 then return a
  gate (.word a) (.const (BitVec.ofNat 64 (2^bits-1)))

def signExtend (a : Nat) (bits : Nat) : M Nat := do
  let k := (64-bits).toUInt8
  let t ← linear (.shift a (.sll k))
  linear (.shift t (.sar k))

def alu (v : Version) (small imm : Bool) (op : AluOp) (a b : Nat) : M Nat := do
  let x ← if op == .mov then pure a else mask a (if small then 32 else 64)
  let y ← mask b (if small then 32 else 64)
  let z ← match op with
    | .mov => pure y
    | .add => add x y
    | .sub => if imm && v.swapSubImm then sub y x else sub x y
    | .neg => sub 20 x
    | .and => gate (.word x) (.word y)
    | .or => do
      let t ← gate (.word x) (.word y)
      linear (((SlabLin.word x).xor (.word y)).xor (.word t))
    | .xor => linear ((SlabLin.word x).xor (.word y))
    | .mul => Prod.fst <$> mul64 x y
    | .uhmul => do
      if small then throw "32-bit uhmul"
      let d ← if imm then mask y 32 else pure y
      Prod.snd <$> mul64 x d
    | .shmul => do
      if small then throw "32-bit shmul"
      shmul64 x y
    | .hor64 => do
      if small then throw "32-bit hor64"
      let hi ← linear (.shift y (.sll 32))
      let t ← gate (.word x) (.word hi)
      linear (((SlabLin.word x).xor (.word hi)).xor (.word t))
    | .div => do
      let d ← if !small && imm && v.enablePqr then mask y 32 else pure y
      Prod.fst <$> div64 x d
    | .mod => do
      let d ← if !small && imm && v.enablePqr then mask y 32 else pure y
      Prod.snd <$> div64 x d
    | .sdiv => do
      let sx ← if small then signExtend x 32 else pure x
      let sy ← if small then signExtend y 32 else pure y
      Prod.fst <$> sdiv64 small sx sy
    | .smod => do
      let sx ← if small then signExtend x 32 else pure x
      let sy ← if small then signExtend y 32 else pure y
      Prod.snd <$> sdiv64 small sx sy
    | .lsh | .rsh | .arsh => do
      let t ← if small && op == .arsh then signExtend x 32 else pure x
      let mkOp : UInt8 → SlabShiftOp :=
        if op == .lsh then .sll else if op == .rsh then .srl else .sar
      if imm then
        let k := ((← val y) &&& (if small then 31 else 63)).toUInt8
        linear (.shift t (mkOp k))
      else
        barrelShift t y (if small then 5 else 6) mkOp
  unless small do return z
  let signed := match op with
    | .add | .sub => !v.explicitSignExt
    | .mul => !v.explicitSignExt && !v.enablePqr
    | .mov => !imm && v.explicitSignExt
    | _ => false
  if signed then signExtend z 32 else mask z 32

def test (small : Bool) (c : JmpCond) (a b : Nat) : M Nat := do
  let signed := [JmpCond.slt,.sle,.sgt,.sge].contains c
  let bits := if small then 32 else 64
  let operand (i : Nat) : M Nat := do
    let x ← mask i bits
    if signed then linear ((SlabLin.word x).xor (.word (← lit (1 <<< (bits-1).toUInt64))))
    else return x
  let x ← operand a
  let y ← operand b
  match c with
  | .eq | .ne =>
    let z ← isZero (← linear ((SlabLin.word x).xor (.word y)))
    if c == .eq then return z else sub 0 z true
  | .set => sub 0 (← isZero (← gate (.word x) (.word y))) true
  | .lt | .slt => ltWire x y
  | .gt | .sgt => ltWire y x
  | .le | .sle => sub 0 (← ltWire y x) true
  | .ge | .sge => sub 0 (← ltWire x y) true

def branch (small : Bool) (c : JmpCond) (a b : Nat) : M Unit := do
  let bit ← test small c a b
  eq bit (if (← val bit) == 1 then 0 else 20)

def image (d : Run) : Except String Cells := do
  let mut cells : Cells := {}
  let mut endOff := 0
  for r in d.input do
    unless endOff ≤ r.off && r.off < 2^32 && r.off + r.data.size ≤ 2^32 do
      throw "invalid direct mapping"
    endOff := r.off + r.data.size
    for i in [:r.data.size] do
      let a := Path.inputBase + (r.off+i).toUInt64
      let b := a &&& (ones-7)
      cells := cells.insert b (cells.getD b 0 ||| (r.data[i]!.toUInt64 <<< (8*(a%8))))
  return cells

/-- Stack and heap are local wires. Input accesses, including a store's
previous value, become chronological aligned operations. -/
def cell (addr : UInt64) (write : Option Nat := none) : M Nat := do
  if addr < Path.inputBase then
    if write.isNone && (← get).clobberedCells.contains addr then
      throw "read of helper-clobbered stack cell"
    let j := (← get).localCells.getD addr 20
    if let some w := write then
      modify fun s => {s with
        localCells := s.localCells.insert addr w
        clobberedCells := s.clobberedCells.erase addr}
    else if j != 20 then
      modify fun s => {s with forwarded := s.forwarded+1}
    return j
  let old := (← get).cells.getD addr 0
  let rd ← wire old
  let wr := write.getD rd
  let value ← val wr
  let idx ← lit (← get).ops.size.toUInt64
  let a ← lit addr
  modify fun s => {s with
    cells := s.cells.insert addr value
    ops := s.ops.push (addr,old,value), mapped := s.mapped.push #[0,idx,a,rd,wr]}
  return rd

def permit (addr : UInt64) (size : Nat) (wr : Bool) : M Unit := do
  let va ← lit addr
  let n ← lit size.toUInt64
  modify fun s => {s with access := s.access.push #[0,va,n,if wr then 0 else 20]}

def enterSlice (m : GuestMem) (gs : List WindowGuardPlan) : M Unit := do
  modify fun s => {s with guards := []}
  for g in gs do
    let base ← reg g.baseReg
    let v ← val base
    let n := g.span.toNat
    let lo := v + sextInt64 g.minOff.toInt
    let ext := m.extRegions.any fun r =>
      (!g.writable || r.writable) && (r.offsetOf lo g.span.toUInt64).isSome
    if n > 0 && n ≤ 256 && ((checkWindow m g.baseReg v g.minOff.toInt n g.writable).isSome || ext) then
      if lo ≥ 0x200000000 && lo.toNat+n ≤ 0x500000000 then
        freeze base
        -- Decompose for the existing byte-port codec. The physical
        -- translation was checked once for the entire slice above.
        let mut offset := 0
        for width in [8,4,2,1] do
          for _ in [:(n-offset)/width] do
            permit (lo+offset.toUInt64) width g.writable
            offset := offset+width
        modify fun s => {s with guards := (lo,n,g.writable) :: s.guards}

def address (base : Reg) (off : Int) (n : Nat) (wr : Bool) : M UInt64 := do
  let x ← reg base
  let addr := (← val x) + sextInt64 off
  freeze x
  if addr ≥ 0x200000000 then
    if (← get).guards.any fun (lo,k,w) =>
        (!wr || w) && lo ≤ addr && addr.toNat+n ≤ lo.toNat+k then
      modify fun s => {s with guarded := s.guarded+1}
    else permit addr n wr
  return addr

def load (m : GuestMem) (base : Reg) (off : Int) (w : MemWidth) : M Nat := do
  let n := w.bytes.toNat
  let a ← address base off n false
  if a < 0x200000000 then
    let some v := m.load w a | throw "constant read outside rodata"
    return ← lit v
  let j := a &&& (ones-7)
  let k := (8*(a%8)).toUInt8
  let lo ← cell j
  if k == 0 then return ← mask lo (8*n)
  let low := SlabLin.shift lo (.srl k)
  if k.toNat + 8*n ≤ 64 then return ← mask (← linear low) (8*n)
  let hi ← cell (j+8)
  mask (← linear (low.xor (.shift hi (.sll (64-k))))) (8*n)

def storeAt (a : UInt64) (n x : Nat) : M Unit := do
  unless a ≥ 0x200000000 do throw "write to immutable image"
  let j := a &&& (ones-7)
  let shift := (a%8).toNat*8
  if shift == 0 && n == 8 then
    let _ ← cell j (some x)
    return
  for part in [:if shift+8*n > 64 then 2 else 1] do
    let addr := j+8*part.toUInt64
    let before ← cell addr
    let first := if part == 0 then shift else 0
    let count := if part == 0 then min (64-shift) (8*n) else shift+8*n-64
    let bits := ((2^count-1 : Nat) <<< first).toUInt64
    let keep ← gate (.word before) (.const (~~~bits).toBitVec)
    let src := if part == 0 then SlabLin.shift x (.sll shift.toUInt8)
               else SlabLin.shift x (.srl (64-shift).toUInt8)
    let piece ← gate src (.const bits.toBitVec)
    let _ ← cell addr (some (← linear ((SlabLin.word keep).xor (.word piece))))

def store (base : Reg) (off : Int) (w : MemWidth) (x : Nat) : M Unit := do
  let addr ← address base off w.bytes.toNat true
  storeAt addr w.bytes.toNat x

def host (e : Sys) : M Unit := do
  let k ← lit e.key.toUInt64
  let idx ← lit (← get).calls.size.toUInt64
  let args ← #[1,2,3,4,5].mapM fun (r : Reg) => reg r
  let ws := (← get).ws
  unless args.map (fun i => ws[i]!) == e.args do throw "syscall argument mismatch"
  let r ← lit e.r0
  let price := (e.cuBefore-e.cuAfter).toUInt64
  let cost ← lit price
  for (va,b) in e.changes do
    for i in [:b.size] do
      permit (va+i.toUInt64) 1 true
      storeAt (va+i.toUInt64) 1 (← lit b[i]!.toUInt64)
  let record : Codec.Call := ⟨e.key.toUInt64,e.args,e.r0,price,#[],e.changes⟩
  modify fun s => {s with
    calls := s.calls.push record
    call := s.call.push (#[0,idx,k] ++ args ++ #[r,cost])}
  put 0 r

end SolanaLift.TrjittBatch.Emit
