-- SPDX-License-Identifier: AGPL-3.0-or-later
import RvLift.Arx.KeyFile
import Dsig.Compiler.ArxEncode
import Dsig.Compiler.SlabDsl
import Dsig.Compiler.SlabRun

/-!
# Word-only keys for straight-line RV64 guests

For a receiver with no ARX or multiplication coprocessor. Keep the
guest's original words, public indices and checks. Replace each family
of calls by a uniform block over its existing affine ports and a fresh
disjoint scratch range per instance. The order takes the original SLCL
witness as its inputs. Those words are private except at public indices.
The output constraints recheck them even though the order already has
their values.
-/

namespace RvLift.Arx.WordRows

open Dsig.Compiler Dsig.Compiler.SlabCircuit Dsig.Compiler.SlabCall
open Dsig.Compiler.SlabKey

set_option autoImplicit false

private structure Lane where
  ports : Nat
  rows : Array SlabAndRow := #[]
  carry : Array Bool := #[]

private abbrev Build := StateM Lane

/-- One extra word per defining row. Output checks come afterwards. -/
private def fresh (row : Nat → SlabAndRow) (carry := false) : Build Nat := do
  let s ← get
  let i := s.ports + s.rows.size
  set { s with rows := s.rows.push (row i), carry := s.carry.push carry }
  return i

private def single (x : SlabLin) : Build Nat := do
  if let [(i, .id)] := x.terms then
    if x.constWord == 0 then return i
  fresh fun i => .eqLin x (.word i)

private def shift (x : SlabLin) (op : SlabShiftOp) : Build SlabLin := do
  if op == .id then return x
  if x.terms.isEmpty then return .const (op.eval x.constWord)
  return .shift (← single x) op

private def both (a b : SlabLin) : Build SlabLin := do
  return .word (← fresh fun i => ⟨a, b, .word i⟩)

/-- The shifted carries are the third XOR operand of the sum.
Subtraction and unsigned comparison share the carry-in-one row. -/
private def add (a b : SlabLin) (borrow := false) : Build (SlabLin × SlabLin) := do
  let cin := SlabLin.const (if borrow then 1#64 else 0#64)
  let y := if borrow then b.not else b
  let c ← fresh (SlabDsl.carryRow a y cin) true
  return ((a.xor y).xor ((SlabLin.shift c (.sll 1)).xor cin), .shift c (.srl 63))

/-- After i iterations, hi is floor(((a mod 2^i) * b) / 2^i).
The discarded low bits enter lo at the top, one per iteration. The
65th bit of the sum becomes the new high bit of hi. -/
private def product (a b : SlabLin) : Build (SlabLin × SlabLin) := do
  let mut lo := SlabLin.zero
  let mut hi := SlabLin.zero
  for i in [0:64] do
    let bit ← shift a (.sll (UInt8.ofNat (63-i)))
    let term ← both (← shift bit (.sar 63)) b
    let (sum, carry) ← add hi term
    let s ← single sum
    lo := (← shift lo (.srl 1)).xor (.shift s (.sll 63))
    hi := (SlabLin.shift s (.srl 1)).xor (← shift carry (.sll 63))
  return (lo, hi)

private def sh : Dsig.Compiler.Arx.Sh → SlabShiftOp
  | .id => .id
  | .rotr k => .rotr64 (UInt8.ofNat k)
  | .shr k => .srl (UInt8.ofNat k)
  | .shl k => .sll (UInt8.ofNat k)

private def compile (p : Dsig.Compiler.Arx.Prog 64) : Build (List SlabAndRow) := do
  let mut regs := (List.range p.inputs).toArray.map SlabLin.word
  let mut prev : Option (Nat × Nat × SlabLin) := none
  for op in p.ops do
    let r := fun i => regs.getD i SlabLin.zero
    let v ← match op with
      | .lin c ts => ts.foldlM (fun a t => do pure (a.xor (← shift (r t.1) (sh t.2)))) (.const c)
      | .copy i => pure (r i)
      | .andc i c => both (r i) (.const c)
      | .sar i n => shift (r i) (.sar (UInt8.ofNat n))
      | .andx i j k => do pure ((← both (r i) (r j)).xor (r k))
      | .add i j => do pure (← add (r i) (r j)).1
      | .addc i c => do pure (← add (r i) (.const c)).1
      | .sub i j => do pure (← add (r i) (r j) true).1
      | .ltu i j => do pure ((← add (r i) (r j) true).2.xor (.const 1#64))
      | .mul i j => do
        let (l,h) ← product (r i) (r j)
        prev := some (i,j,h)
        pure l
      | .mulhi i j => do
        if let some (a,b,h) := prev then
          if a == i && b == j then pure h else pure (← product (r i) (r j)).2
        else pure (← product (r i) (r j)).2
    -- Limit expression growth when a register feeds many later uses.
    let v ← if v.terms.length > 3 then do pure (SlabLin.word (← single v)) else pure v
    regs := regs.push v
  return p.outputs.zipIdx.map fun (i,j) => .eqLin (regs.getD i .zero) (.word (p.inputs+j))

def lower (key : Key) (ts : Array (Dsig.Compiler.Arx.Prog 64 × Nat)) :
    Except String (SlabCircuit × ByteArray) := do
  let base := key.base
  unless base.blocks.isEmpty && base.mulRows.isEmpty && base.shoutTables.isEmpty && base.shoutReads.isEmpty do
    throw "expected flat base rows without coprocessors"
  let programs := ts.map fun (p,_) => ((Dsig.Compiler.Arx.encode p).data.toList, p)
  let mut blocks := #[]
  let mut defs : Array Def := #[]
  let mut loops := ByteArray.empty
  let mut loopCount := 0
  let mut next := base.numWords
  -- Align the low seven bits of the local words with the local rows
  -- on large circuits. No row references a padding word. The order
  -- treats these holes as inputs so runOkFast also checks coverage.
  let align := if base.numWords ≥ 128 then 128 else 1
  let mut padding := #[]
  for call in key.calls do
    let some (_,p) := programs.find? (fun (bs,_) => call.tag == "arx" && bs == call.params)
      | throw "call has no registered RV64 template"
    -- Ensures all shifts fit, every register is already defined, and
    -- the parameter bytes select this program unambiguously.
    unless p.fits do throw "malformed RV64 template"
    unless p.inputs == call.ins && p.outputs.length == call.outs do throw "wrong guest ports"
    let ports := call.ins + call.outs
    let (checks, lane) := (compile p).run { ports }
    let width := lane.rows.size
    let rows := lane.rows.toList ++ checks
    for f in call.families do
      unless f.ins.length == call.ins && f.outs.length == call.outs do throw "wrong family ports"
      let args := (f.ins ++ f.outs).map fun (off, stride) => BlockRef.affine off stride
      let first := (next + align - 1) / align * align
      let stride := (width + align - 1) / align * align
      for j in [next:first] do padding := padding.push j
      let localRefs := (List.range width).map fun j => BlockRef.affine (first+j) stride
      let index := blocks.size
      blocks := blocks.push ({count := f.count, idxBase := 0, refs := args ++ localRefs,
                              templateAndRows := rows} : UniformRowBlock)
      -- Each family has a common schedule. Encode its first instance
      -- and the exact destination stride, including alignment padding.
      -- The kernel checker below still sees every expanded definition.
      if f.count > 0 && width > 0 then
        loops := [15, index, 0, f.count, stride, width].foldl pushU32LE loops
        for j in [0:width] do
          let op := if lane.carry[j]?.getD false then 4 else 3
          loops := [op, first+j, j].foldl pushU32LE loops
        loopCount := loopCount + 1
      for i in [0:f.count] do
        for j in [0:width] do
          let dst := first + i*stride + j
          defs := defs.push (if lane.carry[j]?.getD false then .bcarry dst index i j else .brow dst index i j)
        for j in [width:stride] do padding := padding.push (first + i*stride + j)
      next := first + stride*f.count
  let c := { base with numWords := next, blocks := blocks.toList }
  let circuit : Circuit := ⟨c, []⟩
  let inputs := (List.range base.numWords) ++ padding.toList
  let order := defs.toList
  unless circuit.runOkFast (fun _ => none) inputs order do throw "invalid word-only witness order"
  let ports := (List.range base.numWords).map fun i => (i,i)
  -- Keep the ordinary order for small guests, including gen_art_move.
  if align == 1 then return (c, encodeRun circuit ports order)
  unless next < 2^32 && blocks.size < 2^32 do throw "word guest exceeds SLRN v1"
  let mut hdr := pushU32LE (pushU32LE (ByteArray.mk #[0x53, 0x4C, 0x52, 0x4E]) 1) ports.length
  for (dst, src) in ports do hdr := pushU32LE (pushU32LE hdr dst) src
  return (c, pushU32LE hdr loopCount ++ loops)

end RvLift.Arx.WordRows
