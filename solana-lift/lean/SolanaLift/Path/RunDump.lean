import Trjitt.MainnetInputs
import Std.Data.HashMap
import Std.Data.HashSet

/-!
# Runs of a real transaction, replayed on trjitt's machine and cut into templates

`svm-test dump-tx` (ar-lean-svm, branch `svmexec/trace-stats`) writes each run of the
interpreter that one transaction of a captured block makes: the program's ELF, the entry
machine with every input region the runtime mapped, each syscall with the bytes of VM
memory its handler changed, and the exit. This module reads those records (`Run.parse`),
replays each run on trjitt's machine (`Trjitt.Sbpf.stepInsn`, the input regions as
`GuestMem.input` and `extRegions`) with each syscall's recorded effect in place of a
handler (`replay`), and checks that the replay ends where the runtime did: same exit, r0,
units left, and every writable region's bytes.

While it replays, it cuts the run three ways and counts what each cut costs a prover
that proves each piece as a lane of a template:

* `whole`: one activation per run, keyed by the program and the hash of its segments;
* `fn`: one activation per function call (the callee's instructions belong to the
  callee), keyed by program, entry pc and the hash of its own segments;
* `seg`: one activation per straight-line segment (up to and including the next jump,
  branch, call, syscall or exit), keyed by program and start pc.

Per activation: its instructions, the registers it reads before writing them (live in)
and the registers it writes (live out), which are the words its lane hands off; and its
memory traffic as a read/write table would see it: a load is a table read when some byte
it reads was last written by another activation (a syscall's write included), and a store
is a table write when a later activation reads one of its bytes or it is in an input
region at the end. Loads of bytes of the input as it was at entry are counted apart
(the lane reads them as input words); loads of the read-only image and of stack or heap
bytes never written are constants of the template.

These are counts of the replayed runs, not of lowered circuits.

The program is verified with `AgaveConfig.forElf image vasAdjust`: the runtime gives sBPF v0
programs stack frame gaps only while feature `virtual_address_space_adjustments` is off (Svm
`Program.stackGaps`), and it is on for current mainnet, so a v0 program there calls with a 4 KiB
frame bump.

Stack ranges in a record are at `0x200000000` plus the offset in the stack's bytes as the
runtime stores them (frames packed, without the gaps of sBPF v0's address space), which is
how trjitt's `GuestMem.stack` stores them too.
-/

namespace SolanaLift.Path
open Trjitt Trjitt.Sbpf Trjitt.MainnetBench

/-- Where the runtime maps the input. -/
def inputBase : UInt64 := 0x400000000

/-- One input region: its offset from `inputBase`, its size and whether it is writable. -/
structure RegionShape where
  off : Nat
  size : Nat
  writable : Bool
  deriving Repr, DecidableEq, Inhabited

/-- What of a run's entry machine a path fixes: the registers, the stack and heap sizes, and
the input regions (the first is `GuestMem.input`, the rest `extRegions`). -/
structure RunShape where
  regs : Array UInt64
  stack : Nat
  heap : Nat
  regions : Array RegionShape
  deriving Repr, DecidableEq, Inhabited

def RunShape.first (sh : RunShape) : RegionShape := sh.regions.getD 0 default

def RunShape.rest (sh : RunShape) : Array RegionShape := sh.regions.extract 1 sh.regions.size

/-- A region of the input space: its bytes are the space's at its offsets. -/
def regionOf (space : ByteArray) (r : RegionShape) : MemRegion :=
  { vaddr := inputBase + r.off.toUInt64, data := space.extract r.off (r.off + r.size),
    writable := r.writable }

/-- trjitt's machine entering a run of shape `sh` on the input space `space` (the bytes at each
offset from `inputBase`) with `cu` units: `scenarioVm`'s read-only image, the shape's registers,
zero stack and heap of its sizes, and its regions of the space. -/
def spaceVm (image : LoadedElf) (prog : VerifiedProgram) (sh : RunShape) (space : ByteArray)
    (cu : Int64) : VmState :=
  let base := scenarioVm image prog ByteArray.empty cu
  { base with
    regs := sh.regs
    mem := { base.mem with
      input := regionOf space sh.first
      extRegions := sh.rest.map (regionOf space)
      stack := { base.mem.stack with data := zeroByteArray sh.stack }
      heap := { base.mem.heap with data := zeroByteArray sh.heap } } }

end SolanaLift.Path

namespace SolanaLift.Path.RunDump
open Trjitt Trjitt.Sbpf Trjitt.MainnetBench

structure Region where
  off : Nat
  reserved : Nat
  writable : Bool
  hostBase : Nat
  data : ByteArray
  deriving Inhabited

structure Sys where
  key : UInt32
  pc : Nat
  args : Array UInt64
  cuBefore : Nat
  cuAfter : Nat
  r0 : UInt64
  status : Nat
  callee : Option Nat
  changes : Array (UInt64 × ByteArray)
  sizes : Array Nat
  deriving Inhabited

structure Run where
  index : Nat
  depth : Nat
  parent : Option (Nat × Nat)
  tx : Nat
  version : Nat
  entryPc : Nat
  textOff : Nat
  textHash : UInt64
  textWords : Nat
  /-- Feature `virtual_address_space_adjustments`: sBPF v0 then runs without stack frame gaps. -/
  vasAdjust : Bool
  elf : ByteArray
  regs : Array UInt64
  cu : Nat
  heapSize : Nat
  stackSize : Nat
  input : Array Region
  sys : Array Sys
  status : Nat
  steps : Nat
  r0 : UInt64
  cuLeft : Nat
  final : Array (Nat × ByteArray)
  deriving Inhabited

/-! ## Reading a record -/

abbrev P := StateT Nat (Except String)

def none64 : Nat := 2 ^ 64 - 1

def u64 (b : ByteArray) : P Nat := do
  let p ← get
  if p + 8 > b.size then throw s!"record ends at {b.size}, a word was expected at {p}"
  let mut x := 0
  for i in [0:8] do
    x := x + (b.get! (p + i)).toNat <<< (8 * i)
  set (p + 8)
  return x

def bytes (b : ByteArray) : P ByteArray := do
  let n ← u64 b
  let p ← get
  if p + n > b.size then throw s!"record ends at {b.size}, {n} bytes were expected at {p}"
  set (p + n)
  return b.extract p (p + n)

def many {α} (b : ByteArray) (f : P α) : P (Array α) := do
  let n ← u64 b
  let mut out := Array.mkEmpty n
  for _ in [0:n] do
    out := out.push (← f)
  return out

def opt (x : Nat) : Option Nat := if x == none64 then none else some x

def parseRun (b : ByteArray) : P Run := do
  let p ← get
  unless b.extract p (p + 8) == "SVMRUN02".toUTF8 do throw "not a run record (SVMRUN02)"
  set (p + 8)
  let index ← u64 b
  let depth ← u64 b
  let pr ← u64 b
  let ps ← u64 b
  let tx ← u64 b
  let version ← u64 b
  let entryPc ← u64 b
  let textOff ← u64 b
  let textHash ← u64 b
  let textWords ← u64 b
  let vasAdjust := (← u64 b) == 1
  let elf ← bytes b
  let regs ← many b (do return (← u64 b).toUInt64)
  let cu ← u64 b
  let heapSize ← u64 b
  let stackSize ← u64 b
  let input ← many b do
    let off ← u64 b
    let reserved ← u64 b
    let w ← u64 b
    let hostBase ← u64 b
    let data ← bytes b
    return { off, reserved, writable := w == 1, hostBase, data }
  let sys ← many b do
    let key ← u64 b
    let pc ← u64 b
    let mut args := #[]
    for _ in [0:5] do args := args.push (← u64 b).toUInt64
    let cuBefore ← u64 b
    let cuAfter ← u64 b
    let r0 ← u64 b
    let status ← u64 b
    let callee ← u64 b
    let changes ← many b do
      let va ← u64 b
      return (va.toUInt64, ← bytes b)
    let sizes ← many b (u64 b)
    return { key := key.toUInt32, pc, args, cuBefore, cuAfter, r0 := r0.toUInt64, status,
             callee := opt callee, changes, sizes }
  let status ← u64 b
  let steps ← u64 b
  let r0 ← u64 b
  let cuLeft ← u64 b
  let final ← many b do
    let i ← u64 b
    return (i, ← bytes b)
  return { index, depth, parent := (opt pr).bind fun p => (opt ps).map fun j => (p, j), tx,
           version, entryPc, textOff, textHash := textHash.toUInt64, textWords, vasAdjust, elf, regs, cu,
           heapSize, stackSize, input, sys, status, steps, r0 := r0.toUInt64, cuLeft, final }

def Run.parse (b : ByteArray) : Except String Run := do
  let (r, p) ← (parseRun b).run 0
  unless p == b.size do throw s!"{b.size - p} bytes after the record"
  return r

/-! ## The machine a run starts in -/

/-- The shape of a recorded run: its registers, the stack and heap it was given (at least
`scenarioVm`'s), and its input regions. -/
def Run.shape (image : LoadedElf) (prog : VerifiedProgram) (d : Run) : RunShape :=
  let base := scenarioVm image prog ByteArray.empty 0
  { regs := d.regs.extract 0 11
    stack := max d.stackSize base.mem.stack.data.size
    heap := max d.heapSize base.mem.heap.data.size
    regions := d.input.map fun r => { off := r.off, size := r.data.size, writable := r.writable } }

/-- The input space of a recorded run: each region's bytes at its offset, zero elsewhere. -/
def Run.space (d : Run) : ByteArray :=
  let n := d.input.foldl (fun m r => max m (r.off + r.data.size)) 0
  d.input.foldl (fun s r => r.data.copySlice 0 s r.off r.data.size) (zeroByteArray n)

/-- trjitt's machine for the run: `spaceVm` of its shape and space (`SolanaLift.Path.RunLift`
proves paths from it), the first region as `GuestMem.input`, the rest as `extRegions`. -/
def entryVm (image : LoadedElf) (prog : VerifiedProgram) (d : Run) : VmState :=
  spaceVm image prog (d.shape image prog) d.space (Int64.ofNat d.cu)

/-- Write recorded bytes at a virtual address: the stack and heap by offset in their bytes,
an input region by its address. -/
def applyChange (m : GuestMem) (va : UInt64) (b : ByteArray) : Except String GuestMem := do
  let put (r : MemRegion) (off : Nat) : Except String MemRegion :=
    if off + b.size ≤ r.data.size then
      .ok { r with data := b.copySlice 0 r.data off b.size }
    else .error s!"a syscall wrote {b.size} bytes at {va}, past the region's {r.data.size}"
  if va ≥ 0x200000000 && va < 0x300000000 then
    return { m with stack := ← put m.stack (va - 0x200000000).toNat }
  if va ≥ 0x300000000 && va < 0x400000000 then
    return { m with heap := ← put m.heap (va - 0x300000000).toNat }
  if va ≥ m.input.vaddr && va < m.input.vaddr + m.input.data.size.toUInt64 then
    return { m with input := ← put m.input (va - m.input.vaddr).toNat }
  match m.extRegions.findIdx? fun r => r.vaddr ≤ va && va < r.vaddr + r.data.size.toUInt64 with
  | some i =>
    let r := m.extRegions[i]!
    return { m with extRegions := m.extRegions.set! i (← put r (va - r.vaddr).toNat) }
  | none => throw s!"a syscall wrote at {va}, outside every region"

/-- Give the input regions the sizes a syscall left them with: cut, or extended by zero bytes
(the bytes the syscall wrote there come with its changes). -/
def resize (m : GuestMem) (sizes : Array Nat) : Except String GuestMem := do
  let rs := #[m.input] ++ m.extRegions
  unless rs.size == sizes.size do
    throw s!"a syscall left {sizes.size} input regions, the machine has {rs.size}"
  let rs := (rs.zip sizes).map fun (r, n) =>
    if r.data.size == n then r
    else if n < r.data.size then { r with data := r.data.extract 0 n }
    else { r with data := r.data ++ zeroByteArray (n - r.data.size) }
  return { m with input := rs[0]!, extRegions := rs.extract 1 rs.size }

/-! ## Cutting a run into activations -/

@[inline] def mix (h x : UInt64) : UInt64 := (h ^^^ x) * 0x100000001b3

def bit (r : Reg) : UInt32 := (1 : UInt32) <<< r.toUInt32

def argRegs : UInt32 := 0b111110
def retRegs : UInt32 := 0b111111

/-- Registers an instruction reads and writes (a call passes r1 to r5 and r10 and gets
r0 to r5 back; a syscall reads r1 to r5 and writes r0). -/
def regUse : Insn → UInt32 × UInt32
  | .alu64Imm op d _ | .alu32Imm op d _ => (if op == .mov then 0 else bit d, bit d)
  | .alu64Reg op d s | .alu32Reg op d s => ((if op == .mov then 0 else bit d) ||| bit s, bit d)
  | .endian _ d => (bit d, bit d)
  | .lddw d _ => (0, bit d)
  | .ldx _ d s _ => (bit s, bit d)
  | .stx _ d s _ => (bit d ||| bit s, 0)
  | .stImm _ d _ _ => (bit d, 0)
  | .ja _ => (0, 0)
  | .jcc64Imm _ d _ _ | .jcc32Imm _ d _ _ => (bit d, 0)
  | .jcc64Reg _ d s _ | .jcc32Reg _ d s _ => (bit d ||| bit s, 0)
  | .callImm _ => (argRegs ||| bit 10, retRegs)
  | .callReg r => (argRegs ||| bit 10 ||| bit r, retRegs)
  | .callSyscall _ => (argRegs, bit 0)
  | .exit => (bit 0, 0)

def endsSegment : Insn → Bool
  | .ja _ | .jcc64Imm .. | .jcc64Reg .. | .jcc32Imm .. | .jcc32Reg .. | .callImm _
  | .callReg _ | .callSyscall _ | .exit => true
  | _ => false

def isMul : Insn → Bool
  | .alu64Imm op .. | .alu64Reg op .. | .alu32Imm op .. | .alu32Reg op .. =>
    op == .mul || op == .div || op == .mod || op == .sdiv || op == .smod || op == .uhmul ||
      op == .shmul
  | _ => false

def popCount (x : UInt32) : Nat := Id.run do
  let mut n := 0
  for i in [0:32] do
    if (x >>> i.toUInt32) &&& 1 == 1 then n := n + 1
  return n

/-- One activation while it runs. -/
structure Act where
  id : Nat
  /-- Template key: program, entry pc, and (for whole and fn) the hash of its segments. -/
  entry : Nat
  hash : UInt64 := 0xcbf29ce484222325
  insns : Nat := 0
  liveIn : UInt32 := 0
  written : UInt32 := 0
  deriving Inhabited

/-- What one granularity has counted so far. -/
structure Cut where
  name : String
  nextId : Nat := 1
  /-- template key -> activations, instructions of the last one. -/
  templates : Std.HashMap (UInt64 × Nat × UInt64) (Nat × Nat) := {}
  activations : Nat := 0
  handoff : Nat := 0
  tableReads : Nat := 0
  inputReads : Nat := 0
  stores : Nat := 0
  /-- byte address -> (writer activation, store id). -/
  cells : Std.HashMap UInt64 (Nat × Nat) := {}
  crossed : Std.HashSet Nat := {}
  nextStore : Nat := 1
  deriving Inhabited

def Cut.close (c : Cut) (prog : UInt64) (a : Act) (keyHash : Bool) : Cut :=
  if a.insns == 0 then c else
  let key := (prog, a.entry, if keyHash then a.hash else 0)
  { c with
    templates := c.templates.alter key fun
      | none => some (1, a.insns)
      | some (n, _) => some (n + 1, a.insns)
    activations := c.activations + 1
    handoff := c.handoff + popCount a.liveIn + popCount a.written }

/-- A load of `n` bytes at `va` by activation `a`. -/
def Cut.load (c : Cut) (a : Nat) (va : UInt64) (n : Nat) (input : UInt64 → Bool) : Cut := Id.run do
  if va < 0x200000000 then return c
  let mut crossing := false
  let mut fromInput := false
  let mut crossed := c.crossed
  for i in [0:n] do
    let x := va + i.toUInt64
    match c.cells.get? x with
    | some (w, s) =>
      if w != a then
        crossing := true
        crossed := crossed.insert s
    | none => if input x then fromInput := true
  { c with crossed,
           tableReads := c.tableReads + (if crossing then 1 else 0)
           inputReads := c.inputReads + (if !crossing && fromInput then 1 else 0) }

def Cut.store (c : Cut) (a : Nat) (va : UInt64) (n : Nat) : Cut := Id.run do
  let s := c.nextStore
  let mut cells := c.cells
  for i in [0:n] do
    cells := cells.insert (va + i.toUInt64) (a, s)
  { c with cells, nextStore := s + 1, stores := c.stores + 1 }

/-- Table writes: stores some other activation read, and stores whose bytes are in an input
region at the end (the run's output). -/
def Cut.tableWrites (c : Cut) : Nat := Id.run do
  let mut out : Std.HashSet Nat := c.crossed
  for (x, (_, s)) in c.cells.toList do
    if x ≥ inputBase then out := out.insert s
  return out.size

structure Replay where
  steps : Nat := 0
  muls : Nat := 0
  syscalls : Nat := 0
  syscallBytes : Nat := 0
  whole : Cut := { name := "whole" }
  fn : Cut := { name := "fn" }
  seg : Cut := { name := "seg" }
  deriving Inhabited

def sext16 (off : Int16) : UInt64 := Int64.toUInt64 (Int64.ofInt off.toInt)

def memAccess : Insn → VmState → Option (Bool × UInt64 × Nat)
  | .ldx w _ s off, st => some (false, st.getReg s + sext16 off, w.bytes.toNat)
  | .stx w d _ off, st => some (true, st.getReg d + sext16 off, w.bytes.toNat)
  | .stImm w d off _, st => some (true, st.getReg d + sext16 off, w.bytes.toNat)
  | _, _ => none

/-- An activation reads `r` (live in unless already written) or writes it. -/
def Act.use (a : Act) (rd wr : UInt32) : Act :=
  { a with liveIn := a.liveIn ||| (rd &&& ~~~a.written), written := a.written ||| wr,
           insns := a.insns + 1 }

/-- Replay `d` on trjitt's machine, counting the three cuts into `acc` (whose cuts carry
the memory written by earlier runs of the transaction). Returns the final machine and
how it ended. -/
partial def replay (image : LoadedElf) (prog : VerifiedProgram) (d : Run) (acc : Replay) :
    Except String (VmState × ExitCode × Replay) := do
  let ph := d.textHash
  let input (x : UInt64) : Bool := x ≥ inputBase
  let st0 := entryVm image prog d
  let rec go (st : VmState) (si : Nat) (r : Replay) (whole : Act) (fns : List Act) (seg : Act) :
      Except String (VmState × ExitCode × Replay) := do
    let some (some i) := prog.insns[st.pc]? | throw s!"run {d.index}: no instruction at pc {st.pc}"
    let fn := fns.head!
    let (rd, wr) := regUse i
    -- segment start: hash the start pc into the whole and fn paths
    let (whole, fn) := if seg.insns == 0 then
        ({ whole with hash := mix whole.hash st.pc.toUInt64 }, { fn with hash := mix fn.hash st.pc.toUInt64 })
      else (whole, fn)
    let whole := whole.use rd wr
    let fn := fn.use rd wr
    let seg := (if seg.insns == 0 then { seg with entry := st.pc } else seg).use rd wr
    let mut r := { r with steps := r.steps + 1, muls := r.muls + (if isMul i then 1 else 0) }
    if let some (isStore, va, n) := memAccess i st then
      if isStore then
        r := { r with whole := r.whole.store whole.id va n, fn := r.fn.store fn.id va n,
                      seg := r.seg.store seg.id va n }
      else
        r := { r with whole := r.whole.load whole.id va n input, fn := r.fn.load fn.id va n input,
                      seg := r.seg.load seg.id va n input }
    -- close the segment after a control transfer
    let closeSeg (r : Replay) (seg : Act) : Replay × Act :=
      if endsSegment i then
        let segCut := r.seg.close ph seg false
        ({ r with seg := { segCut with nextId := segCut.nextId + 1 } },
          { id := segCut.nextId, entry := 0 })
      else (r, seg)
    match i with
    | .callSyscall key =>
      let some e := d.sys[si]? | throw s!"run {d.index}: syscall {key} at pc {st.pc} was not recorded"
      unless e.key == key do throw s!"run {d.index}: syscall {key} at pc {st.pc}, recorded {e.key}"
      for j in [0:5] do
        unless st.getReg (j + 1).toUInt8 == e.args[j]! do
          throw s!"run {d.index}: syscall {si} argument r{j + 1} is {st.getReg (j + 1).toUInt8}, recorded {e.args[j]!}"
      -- a CPI may resize the caller's account regions (realloc in the callee)
      let mut m ← resize st.mem e.sizes
      -- the syscall writes as its own activation, numbered apart from every cut's
      let sid := 2 ^ 40 + r.syscalls
      let mut rr := { r with syscalls := r.syscalls + 1 }
      for (va, b) in e.changes do
        m ← applyChange m va b
        rr := { rr with syscallBytes := rr.syscallBytes + b.size,
                        whole := rr.whole.store sid va b.size, fn := rr.fn.store sid va b.size,
                        seg := rr.seg.store sid va b.size }
      let st' := { (st.setReg 0 e.r0) with mem := m, cu := Int64.ofNat e.cuAfter, pc := st.pc + 1 }
      let (r2, seg) := closeSeg rr seg
      if e.status != 0 then
        return (st', .syscallAbort, r2)
      go st' (si + 1) r2 whole (fn :: fns.tail) seg
    | _ =>
      match stepInsn prog (fun _ s => .halt .syscallAbort s) st with
      | .halt c st' =>
        let (r3, seg) := closeSeg r seg
        let r3 := { r3 with seg := r3.seg.close ph seg false }
        let r3 := fns.foldl (init := { r3 with fn := r3.fn.close ph fn true }) fun q f =>
          if f.id == fn.id then q else { q with fn := q.fn.close ph f true }
        return (st', c, { r3 with whole := r3.whole.close ph whole true })
      | .cont st' =>
        let (r4, seg) := closeSeg r seg
        match i with
        | .callImm _ | .callReg _ =>
          if st'.frames.size > st.frames.size then
            let callee : Act := { id := r4.fn.nextId, entry := st'.pc }
            go st' si { r4 with fn := { r4.fn with nextId := r4.fn.nextId + 1 } } whole
              (callee :: fn :: fns.tail) seg
          else go st' si r4 whole (fn :: fns.tail) seg
        | .exit =>
          go st' si { r4 with fn := r4.fn.close ph fn true } whole fns.tail seg
        | _ => go st' si r4 whole (fn :: fns.tail) seg
  let wholeId := acc.whole.nextId
  let fnId := acc.fn.nextId
  let segId := acc.seg.nextId
  let acc := { acc with whole := { acc.whole with nextId := wholeId + 1 },
                        fn := { acc.fn with nextId := fnId + 1 },
                        seg := { acc.seg with nextId := segId + 1 } }
  go st0 0 acc { id := wholeId, entry := d.entryPc } [{ id := fnId, entry := d.entryPc }]
    { id := segId, entry := 0 }

/-! ## The sysvar bytes a run read -/

/-- The sysvar bytes a recorded run read: for each sysvar getter that returned 0, the sysvar's
id, the offset its bytes start at, and the bytes the runtime served. The run is replayed with the
recorded syscall effects (as `replay`), and the served bytes are read from the destination after
the effect, since a record keeps only the bytes a syscall changed. `sol_get_sysvar` names its
sysvar by the 32 bytes at `r1`; the typed getters name theirs (`sol_get_rent_sysvar` serves the
17 bytes of the encoding before the struct's padding). -/
partial def sysvarReads (prog : VerifiedProgram) (image : LoadedElf) (d : Run) :
    Except String (List (ByteArray × Nat × ByteArray)) := do
  let cfg := prog.cfg
  let rec go (st : VmState) (si : Nat) (acc : List (ByteArray × Nat × ByteArray)) :
      Except String (List (ByteArray × Nat × ByteArray)) := do
    let some (some i) := prog.insns[st.pc]? | throw s!"run {d.index}: no instruction at pc {st.pc}"
    match i with
    | .callSyscall key =>
      let some e := d.sys[si]? | throw s!"run {d.index}: syscall {key} at pc {st.pc} was not recorded"
      let mut m ← resize st.mem e.sizes
      for (va, b) in e.changes do
        m ← applyChange m va b
      let served (dst : UInt64) (n : Nat) : Except String ByteArray :=
        match SvmSyscalls.readGuestSlice cfg m dst n.toUInt64 with
        | some b => .ok b
        | none => .error s!"run {d.index}: sysvar destination {dst} unreadable"
      let mut acc := acc
      if e.status == 0 && e.r0 == 0 then
        if key == SvmSyscalls.SYS_SOL_GET_CLOCK_SYSVAR then
          acc := (SvmSyscalls.SYSVAR_CLOCK_ID, 0, ← served (st.getReg 1) 40) :: acc
        else if key == SvmSyscalls.SYS_SOL_GET_RENT_SYSVAR then
          acc := (SvmSyscalls.SYSVAR_RENT_ID, 0, ← served (st.getReg 1) 17) :: acc
        else if key == SvmSyscalls.SYS_SOL_GET_SYSVAR then
          let some id := SvmSyscalls.readGuestSlice cfg st.mem (st.getReg 1) 32
            | throw s!"run {d.index}: sysvar id at {st.getReg 1} unreadable"
          acc := (id, (st.getReg 3).toNat, ← served (st.getReg 2) (st.getReg 4).toNat) :: acc
      let st' := { (st.setReg 0 e.r0) with mem := m, cu := Int64.ofNat e.cuAfter, pc := st.pc + 1 }
      if e.status != 0 then return acc.reverse
      go st' (si + 1) acc
    | _ =>
      match stepInsn prog (fun _ s => .halt .syscallAbort s) st with
      | .halt _ _ => return acc.reverse
      | .cont st' => go st' si acc
  go (entryVm image prog d) 0 []

/-- Load and verify a run's program the way the runtime runs it. -/
def program (d : Run) : Except String (LoadedElf × VerifiedProgram) := do
  let image ← match parseElf d.elf with
    | .ok i => pure i
    | .error e => throw s!"run {d.index}: ELF relocation failed: {reprStr e}"
  -- the runtime's stack has gaps only for sBPF v0 without `virtual_address_space_adjustments`
  let cfg := AgaveConfig.forElf image d.vasAdjust
  let prog ← match verifyProgramWithConfig image.version image.text image.entryPc cfg with
    | .ok p => pure p
    | .error _ => throw s!"run {d.index}: sBPF verification failed"
  return (image, prog)

/-- Compare the replay's end with the record: exit, r0, units left, writable regions. -/
def check (d : Run) (st : VmState) (c : ExitCode) : List String := Id.run do
  let mut out := []
  let code := if d.status == 0 then ExitCode.ok else if d.status == 2 then .syscallAbort else .accessViolation
  -- the record says only that the runtime faulted, not how
  if d.status == 1 then
    if c == .ok then out := out ++ [s!"the runtime faulted, the replay exited"]
    else if st.cu.toInt != (d.cuLeft : Int) then
      out := out ++ [s!"both faulted (replay {reprStr c}); units left {st.cu.toInt}, recorded {d.cuLeft}"]
  else if c != code then out := out ++ [s!"exit {reprStr c}, recorded status {d.status}"]
  if d.status == 0 then
    if st.getReg 0 != d.r0 then out := out ++ [s!"r0 {st.getReg 0}, recorded {d.r0}"]
    if st.cu.toInt != (d.cuLeft : Int) then out := out ++ [s!"units left {st.cu.toInt}, recorded {d.cuLeft}"]
  let rs := #[st.mem.input] ++ st.mem.extRegions
  for (i, b) in d.final do
    match rs[i]? with
    | none => out := out ++ [s!"region {i} missing"]
    | some r =>
      unless r.data == b do
        let k := (List.range (min r.data.size b.size)).find? fun j => r.data.get! j != b.get! j
        out := out ++ [s!"region {i} differs (sizes {r.data.size}/{b.size}, first byte {k})"]
  return out

end SolanaLift.Path.RunDump
