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
def count64 (b : ByteArray) (n : Nat) := pushU64LE b (BitVec.ofNat 64 n)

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

/-- Remaining lanes, written in increasing index order. Refuse a lane
without a corresponding network, as in the key writer. -/
def writeLanes (r : Registration) (t : Trace) : Nat → Nat → ByteArray → ByteArray
  | 0, _, b => b
  | n+1, i, b =>
    match r.book.nets[i]? with
    | none => .empty
    | some g =>
      let (count,bs) := t.lanes[i]!
      writeLanes r t n (i+1) (pushU32LE (pushU32LE (pushU32LE b i) g.size) count ++ bs)

def witnessBytes (r : Registration) (input : ByteArray) (t : Trace) : ByteArray :=
  let b := count64 (count64 ("RVCFGW01".toUTF8 ++ r.vk) t.steps) t.memory.size
  let b := count64 b input.size ++ input
  let b := count64 b t.output.size ++ t.output
  let b := t.memory.foldl (fun b o => pushU64LE (pushU64LE (pushU64LE b o.key) o.rd) o.wr)
    (count64 b t.memory.size)
  writeLanes r t t.lanes.size 0 (pushU32LE b t.lanes.size)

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

def firstFrame (book : CfgBook) (input : ByteArray) : Frame :=
  ⟨book.elf,input,#[],initial book.elf input.size,∅,#[],.empty,false,false⟩

def Frame.advance (f : Frame) : Frame :=
  {f with words := f.words.extract 39 78 ++ Array.replicate 42 0}

def regionAt (book : CfgBook) (pc : Word) : Nat :=
  book.hot[pc]?.getD book.blocks.size

/-- The fallback may need several lanes for one read or write. The
architectural visit is recorded when the syscall count returns to zero. -/
def recordVisit (book : CfgBook) (i : Nat) (pc : Word) (q : Frame) (vs : List Visit) : List Visit :=
  if i < book.blocks.size then .fast i q.taken :: vs
  else if q.atW 76 == 0 then .one pc :: vs else vs

abbrev LaneBytes := Array (Nat × ByteArray)

def putLane (lanes : LaneBytes) (i : Nat) (q : Frame) : LaneBytes :=
  lanes.modify i (fun (n,bs) => (n+1, q.words.foldl pushU64LE bs))

/-- Tail recursion exposes the exact fuel consumed by each lane. -/
def runLanes (book : CfgBook) : Nat → Nat → Frame → LaneBytes → List Visit → Except String Trace
  | 0, _, _, _, _ => .error "lane budget exhausted"
  | fuel+1, j, f, lanes, visits =>
    let pc := f.atW 1
    match book.fetch[pc]? with
    | none => .error s!"outside registered text at {pc}"
    | some t =>
      let i := regionAt book pc
      match book.nets[i]? with
      | none => .error "unknown region"
      | some g =>
        let q := g.execute {f with text := t.words, taken := false}
        if q.bad then .error s!"store to read-only cell in region {i} at {pc}"
        else if g.valid q.words then
          let lanes := putLane lanes i q
          let visits := recordVisit book i pc q visits
          if q.atW 80 == 1 then
            if q.atW 79 != 0 then .error s!"exit {q.atW 79}"
            else .ok ⟨j+1,lanes,q.trace,q.output,visits.reverse⟩
          else runLanes book fuel (j+1) q.advance lanes visits
        else .error s!"invalid lane {j} in region {i} at {pc}"

/-- Single-instruction (`R_step`) lane runner: emits every executed step in the fallback region
`book.blocks.size`, producing a canonical `RVCFGW01` witness accepted directly by
`SolanaSquared.RvCfgLeg` (`ClosingBook` child). -/
def runStepLanes (book : CfgBook) : Nat → Nat → Frame → LaneBytes → List Visit → Except String Trace
  | 0, _, _, _, _ => .error "lane budget exhausted"
  | fuel+1, j, f, lanes, visits =>
    let pc := f.atW 1
    match book.fetch[pc]? with
    | none => .error s!"outside registered text at {pc}"
    | some t =>
      let i := book.blocks.size
      match book.nets[i]? with
      | none => .error "missing fallback region"
      | some g =>
        let q := g.execute {f with text := t.words, taken := false}
        if q.bad then .error s!"store to read-only cell in fallback at {pc}"
        else if g.valid q.words then
          let lanes := putLane lanes i q
          let visits := recordVisit book i pc q visits
          if q.atW 80 == 1 then
            if q.atW 79 != 0 then .error s!"exit {q.atW 79}"
            else .ok ⟨j+1,lanes,q.trace,q.output,visits.reverse⟩
          else runStepLanes book fuel (j+1) q.advance lanes visits
        else .error s!"invalid fallback lane {j} at {pc}"

def runBook (book : CfgBook) (input : ByteArray) (limit := 2^24) : Except String Trace :=
  runLanes book limit 0 (firstFrame book input) (Array.replicate book.nets.size (0,.empty)) []

def runStepsBook (book : CfgBook) (input : ByteArray) (limit := 2^24) : Except String Trace :=
  runStepLanes book limit 0 (firstFrame book input) (Array.replicate book.nets.size (0,.empty)) []

def certify (r : Registration) (input : ByteArray) (t : Trace) : Except String ByteArray :=
  if accepts r.book input.data.toList t.output.data.toList t.visits then
    .ok (witnessBytes r input t)
  else .error "CFG path or output disagrees with the RV64IMC machine"

def proveInput (r : Registration) (input : ByteArray) : Except String (ByteArray × ByteArray) := do
  let t ← runBook r.book input
  return (← certify r input t, t.output)

def proveStepsInput (r : Registration) (input : ByteArray) : Except String (ByteArray × ByteArray) := do
  let t ← runStepsBook r.book input
  return (← certify r input t, t.output)

end RvLift.Cfg
