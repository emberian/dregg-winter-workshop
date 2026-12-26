-- SPDX-License-Identifier: AGPL-3.0-or-later
import RvLift.Cfg.Book
import RvLift.Cfg.Mosaic
import RvLift.Arx.PortArg
import RvLift.Sha256

/-! Little-endian RVCFGK01 and RVCFGW01. A trusted registration commits to
the complete ELF, both public tables, the initial image, and every circuit
and link index. The prover rederives that registration before opening input. -/
namespace RvLift.Cfg
open RvLift.Isa Dsig.Compiler.SlabCircuit

private def part (b x : ByteArray) : ByteArray := pushU32LE b x.size ++ x
private def count64 (b : ByteArray) (n : Nat) := pushU64LE b (BitVec.ofNat 64 n)

def keyBytes (file : ByteArray) (book : CfgBook) : ByteArray := Id.run do
  let mut b := "RVCFGK01".toUTF8 ++ Sha256.hash file
  b := pushU64LE (pushU64LE b book.elf.entry.toBitVec) ABI.initialSp
  b := pushU32LE (pushU32LE b book.nets.size) book.blocks.size
  b := pushU32LE b book.text.length
  for t in book.text do b := t.words.foldl pushU64LE b
  let rom := elfRomTable book.elf
  b := pushU32LE b rom.length
  for r in rom do b := pushU64LE (pushU64LE b r.base) r.word
  b := part b ⟨(Arx.memParams book.elf).toArray⟩
  for i in [:book.nets.size] do
    let some g := book.nets[i]? | return .empty
    b := pushU32LE b i
    match book.blocks[i]? with
    | some s => b := pushU32LE (pushU64LE (b.push 0) s.leader) s.count
    | none => b := pushU32LE (pushU64LE (b.push 1) 0) 1
    b := part b (encodeSlabCircuitSlbc g.circuit)
    for ps in [g.text,g.rom,g.mem,g.ins,g.outs] do
      b := pushU32LE b ps.size
      for p in ps do b := p.foldl pushU32LE b
  return b

structure Registration where
  book : CfgBook
  key : ByteArray
  mosvk : ByteArray
  vk : ByteArray

def register (file : ByteArray) : Except String Registration := do
  let e ← Elf.parse file
  unless e.is64 do throw "expected ELF64"
  let book := partitionElf e
  unless book.fetch.contains e.entry.toBitVec do throw "undecodable entry"
  let key := keyBytes file book
  let (mosvk, vk) := mosaic key
  unless vk.size == 32 do throw "invalid Mosaic dimensions"
  return ⟨book,key,mosvk,vk⟩

structure Trace where
  steps : Nat
  lanes : Array (Nat × ByteArray)
  memory : Array Arx.PW
  output : ByteArray
  visits : List Visit

def witnessBytes (r : Registration) (input : ByteArray) (t : Trace) : ByteArray := Id.run do
  let mut b := count64 (count64 ("RVCFGW01".toUTF8 ++ r.vk) t.steps) t.memory.size
  b := count64 b input.size ++ input
  b := count64 b t.output.size ++ t.output
  b := count64 b t.memory.size
  for o in t.memory do b := pushU64LE (pushU64LE (pushU64LE b o.key) o.rd) o.wr
  b := pushU32LE b t.lanes.size
  for i in [:t.lanes.size] do
    let some g := r.book.nets[i]? | return .empty
    let (n,bs) := t.lanes[i]!
    b := pushU32LE (pushU32LE (pushU32LE b i) g.size) n ++ bs
  return b

/-- Check internal witnesses before exporting a lane. Link targets are
external to SLBC. Their memory/stream checks run in the Rust receiver. -/
def Net.valid (g : Net) (ws : Array Word) : Bool :=
  let v := fun i => ws[i]!
  ws.size == g.size &&
  g.rows.all (fun r => (r.a.eval v &&& r.b.eval v) == r.c.eval v) &&
  g.muls.all (fun r => (r.lhs.eval v).toNat * (r.rhs.eval v).toNat ==
    (r.lo.eval v).toNat + 2^64 * (r.hi.eval v).toNat)

def initial (e : Elf) (n : Nat) : Array Word :=
  let a := Array.replicate 81 (0#64)
  (((a.set! 0 1).set! 1 e.entry.toBitVec).set! 3 ABI.initialSp).set! 38 (BitVec.ofNat 64 n)

def runBook (book : CfgBook) (input : ByteArray) (limit := 2^24) : Except String Trace := do
  let mut f : Frame := ⟨book.elf,input,#[],initial book.elf input.size,∅,#[],.empty,false,false⟩
  let mut visits := []
  let mut lanes : Array (Nat × ByteArray) := Array.replicate book.nets.size (0,.empty)
  for j in [:limit] do
    let pc := f.atW 1
    let some t := book.fetch[pc]? | throw s!"outside registered text at {pc}"
    let i := book.hot[pc]?.getD book.blocks.size
    let some g := book.nets[i]? | throw "unknown region"
    f := g.execute {f with text := t.words, taken := false}
    if f.bad then throw s!"store to read-only cell in region {i} at {pc}"
    unless g.valid f.words do throw s!"invalid lane {j} in region {i} at {pc}"
    lanes := lanes.modify i (fun (n,bs) => (n+1, f.words.foldl pushU64LE bs))
    if i < book.blocks.size then
      visits := Visit.fast i f.taken :: visits
    else if f.atW 76 == 0 then
      visits := Visit.one pc :: visits
    if f.atW 80 == 1 then
      if f.atW 79 != 0 then throw s!"exit {f.atW 79}"
      return ⟨j+1,lanes,f.trace,f.output,visits.reverse⟩
    f := {f with words := f.words.extract 39 78 ++ Array.replicate 42 0}
  throw "lane budget exhausted"

def certify (r : Registration) (input : ByteArray) (t : Trace) : Except String ByteArray :=
  if accepts r.book input.data.toList t.output.data.toList t.visits then
    .ok (witnessBytes r input t)
  else .error "CFG path or output disagrees with the RV64IMC machine"

def proveInput (r : Registration) (input : ByteArray) : Except String (ByteArray × ByteArray) := do
  let t ← runBook r.book input
  return (← certify r input t, t.output)

end RvLift.Cfg
