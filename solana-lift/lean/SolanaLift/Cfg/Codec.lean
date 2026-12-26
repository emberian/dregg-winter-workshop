-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Compiler.MosaicVk

/-! SBPCFGK1 registration and SBPCFGW1 witness. Lengths and port indices
are little-endian u32, machine words are little-endian u64. The static
descriptor covers the entire key, independently of invocation capacities. -/

namespace SolanaLift.Cfg.Codec
open Dsig.Compiler.SlabCircuit Dsig.Compiler.MosaicVk Dsig.Piop.MosaicGbf2Acc

set_option autoImplicit false

structure Region where
  id : Nat
  kind : Nat
  pc : UInt64
  insnCount : Nat
  slbc : ByteArray
  entry : Array Nat
  next : Array Nat
  text : Array (Array Nat) := #[]
  ro : Array (Array Nat) := #[]
  stack : Array (Array Nat) := #[]
  heap : Array (Array Nat) := #[]
  input : Array (Array Nat) := #[]
  span : Array (Array Nat) := #[]
  call : Array (Array Nat) := #[]
  access : Array (Array Nat) := #[]
  haltWire : Nat
  exitWire : Nat
  deriving Inhabited

structure Key where
  elf : ByteArray
  version : Nat
  entryPc : UInt64
  text : Array UInt64
  rodataVaddr : UInt64
  rodata : ByteArray
  regions : Array Region
  deriving Inhabited

structure Account where
  va : UInt64
  writable : Bool
  before : ByteArray
  after : ByteArray
  deriving Inhabited

structure Call where
  key : UInt64
  args : Array UInt64
  result : UInt64
  cost : UInt64
  reads : Array (UInt64 × ByteArray) := #[]
  writes : Array (UInt64 × ByteArray) := #[]
  deriving Inhabited

structure Group where
  id : Nat
  nWires : Nat
  lanes : Array (Array UInt64)
  deriving Inhabited

structure Witness where
  key : ByteArray
  budget : UInt64
  used : UInt64
  exitCode : UInt64
  heapSize : UInt64
  initialR2 : UInt64
  ix : ByteArray := .empty
  accounts : Array Account
  calls : Array Call := #[]
  memory : Array (UInt64 × UInt64 × UInt64) := #[]
  groups : Array Group
  deriving Inhabited

private def blob (b bs : ByteArray) := pushU32LE b bs.size ++ bs
private def word (b : ByteArray) (w : UInt64) := pushU64LE b w.toBitVec

private def widths : List Nat := [19, 19, 3, 3, 5, 5, 5, 5, 10, 4]

def Key.encode (k : Key) : ByteArray := Id.run do
  let mut b := blob "SBPCFGK1".toUTF8 k.elf
  b := word (pushU32LE (pushU32LE b k.version) 1) k.entryPc
  b := k.text.foldl word (pushU32LE b k.text.size)
  b := blob (word b k.rodataVaddr) k.rodata
  b := pushU32LE b k.regions.size
  for r in k.regions do
    b := word (pushU32LE (pushU32LE b r.id) r.kind) r.pc
    b := blob (pushU32LE b r.insnCount) r.slbc
    for ps in [#[r.entry], #[r.next], r.text, r.ro, r.stack, r.heap, r.input, r.span, r.call, r.access],
        n in widths do
      b := pushU32LE b ps.size
      for p in ps do
        unless p.size == n do return .empty
        b := p.foldl pushU32LE b
    b := pushU32LE (pushU32LE b r.haltWire) r.exitWire
  return b

private def chunks (xs : Array (UInt64 × ByteArray)) : ByteArray :=
  xs.foldl (fun b x => blob (word b x.1) x.2) (pushU32LE .empty xs.size)

def Witness.encode (w : Witness) : ByteArray := Id.run do
  let mut b := blob "SBPCFGW1".toUTF8 w.key
  b := [w.budget, w.used, w.exitCode, w.heapSize, w.initialR2].foldl word b
  b := pushU32LE (blob b w.ix) w.accounts.size
  for a in w.accounts do
    b := pushU32LE (word b a.va) (if a.writable then 1 else 0)
    b := blob (blob b a.before) a.after
  b := pushU32LE b w.calls.size
  for c in w.calls do
    unless c.args.size == 5 do return .empty
    b := c.args.foldl word (word b c.key)
    b := word (word b c.result) c.cost
    b := blob (blob b (chunks c.reads)) (chunks c.writes)
  b := pushU32LE b w.memory.size
  for (va, rd, wr) in w.memory do b := word (word (word b va) rd) wr
  b := pushU32LE b w.groups.size
  for g in w.groups do
    b := pushU32LE (pushU32LE (pushU32LE b g.id) g.nWires) g.lanes.size
    for lane in g.lanes do
      unless lane.size == g.nWires do return .empty
      b := lane.foldl word b
  return b

private def countAt (b : ByteArray) (pos : Nat) : Option Nat := do
  guard (pos + 4 ≤ b.size)
  return (List.range 4).foldl (fun x i => x + (b.get! (pos+i)).toNat * 256^i) 0

/-- Extract only the table sizes. Rust checks the full SLBCs and port indices. -/
def staticLayout? (key : ByteArray) : Option MosaicSubcubeDesc := do
  guard (key.extract 0 8 == "SBPCFGK1".toUTF8)
  let elf ← countAt key 8
  let text ← countAt key (28 + elf)
  let p := 40 + elf + 8 * text
  let ro ← countAt key p
  let n ← countAt key (p + 4 + ro)
  guard (n > 0)
  let mut pos := p + 8 + ro
  let mut specs := #[]
  for i in [:n] do
    guard ((← countAt key pos) == i)
    let len ← countAt key (pos + 20)
    guard (len ≥ 32)
    let wires ← countAt key (pos + 32)
    specs := specs.push (i, subcubeLogBits wires)
    pos := pos + 24 + len
    for w in widths do
      let m ← countAt key pos
      pos := pos + 4 + 4 * m * w
    pos := pos + 8
  guard (pos == key.size)
  return packMosaicLayout (specs.toList ++
    [(n, subcubeLogBits (4 * max 2 text)), (n+1, subcubeLogBits (4 * max 2 ((ro+7)/8)))])

def mosvk? (key : ByteArray) : Option ByteArray := do
  let desc ← staticLayout? key
  guard (desc.valid && desc.fitsWire)
  let root := Dsig.Emit.turboShake256List (ssqGbfStructTag ++ key.data.toList) 0x1F 32
  return ByteArray.mk (encodeMosVkArtifact ⟨desc, root, deriveMosaicVk desc root⟩).toArray

end SolanaLift.Cfg.Codec
