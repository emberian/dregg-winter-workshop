import SolanaLift.Path.RunDump
import SolanaLift.Path.Shape

/-!
# What the syscall slices of recorded runs look like

`census` replays a recorded run (`RunDump.Run`) on trjitt's machine with its recorded syscall
effects, as `RunDump.replay` does, and lists every slice a syscall reads or writes: the
memory syscalls' operands, the log, hash and program-address inputs (each element of a
descriptor array as its own slice), the sysvar, return-data and address outputs, and the bytes a
cross-program invocation changed. For each slice: its kind, whether it is written, address,
length, region, alignment, whether a read slice's bytes are unwritten by the run before the call
(or read-only data), whether a written slice starts where the run's previous written slice ended,
and whether its address and length are literals as the symbolic executor sees them. For each
written slice, at the run's end: how many of its bytes later loads read, and whether a later
syscall read a slice of it.

A value is a literal when it is computed from immediates, the entry registers, read-only data,
the layout bytes of the input space the lift fixes (`Shape.known`), and memory last written with
such values; a load takes the literalness of the bytes it reads, a syscall's result and the bytes
it writes are data (a copy's take its source's, a fill's its byte). This is the executor's
constant folding (`Sym.mkAlu`, `Sym.St.load`) without its guessed addresses, so it can mark as
data an address the executor would follow by a guess.
-/

namespace SolanaLift.Path.SliceCensus
open Trjitt Trjitt.Sbpf SolanaLift.Path.RunDump

def u64At (b : ByteArray) (o : Nat) : Nat :=
  (List.range 8).foldl (fun x i => x + (b.get! (o + i)).toNat <<< (8 * i)) 0

/-- The layout shape of a run's input space: the aligned serialization, read across the
address space (each account's data in its own region at the offset the layout gives it). -/
def layoutOf (space : ByteArray) : Except String SolanaLift.Path.Shape := do
  let n := u64At space 0
  let mut pos := 8
  let mut accts : Array Pos := #[]
  for _ in [0:n] do
    let m := space.get! pos
    let p : Pos := if m == 255 then
        .acct (space.get! (pos + 1) != 0) (space.get! (pos + 2) != 0) (space.get! (pos + 3) != 0)
          (u64At space (pos + 80))
      else .dup m.toNat
    accts := accts.push p
    pos := pos + p.size
  let base : SolanaLift.Path.Shape := { accounts := accts.toList, ixLen := u64At space pos, pointers := false }
  let ptrs := { base with pointers := true }
  if space.size == ptrs.size then return ptrs
  if space.size == base.size then return base
  throw s!"the space has {space.size} bytes; the layout gives {base.size}, or {ptrs.size} with account pointers"

/-- One slice a syscall reads or writes, as the call found it. -/
structure Slice where
  kind : String
  write : Bool
  va : UInt64
  len : Nat
  litAddr : Bool
  litLen : Bool
  deriving Inhabited

/-- A written slice and what the rest of the run did with its bytes. -/
structure Dest where
  s : Slice
  key : UInt32
  region : String
  adjacent : Bool
  loads : Nat := 0
  sliceRead : Bool := false
  deriving Inhabited

structure CState where
  lit : Array Bool := Array.replicate 11 true
  frames : List (Array Bool) := []
  /-- Bytes whose literalness a store or syscall set. -/
  over : Std.HashMap UInt64 Bool := {}
  written : Std.HashSet UInt64 := {}
  /-- The written slice that last wrote each byte, while no store has overwritten it. -/
  owner : Std.HashMap UInt64 Nat := {}
  dests : Array Dest := #[]
  lastEnd : Option UInt64 := none
  reads : Array String := #[]
  steps : Nat := 0

def name : UInt32 → String
  | 0x717cc4a3 => "memcpy" | 1128493560 => "memmove" | 930151202 => "memset"
  | 1608310321 => "memcmp" | 0x207559bd => "log" | 2129692874 => "log_pubkey"
  | 1930933300 => "log_data" | 301243782 => "sha256" | 3615046331 => "keccak256"
  | 2474062396 => "create_program_address" | 1213221432 => "try_find_program_address"
  | 331461893 => "get_sysvar" | 3580583913 => "get_clock_sysvar"
  | 3211888886 => "get_rent_sysvar" | 411697201 => "get_last_restart_slot"
  | 2720453611 => "set_return_data" | 1562527204 => "get_return_data"
  | 2720767109 => "invoke_signed_c" | 3611594898 => "invoke_signed_rust"
  | 1546269048 => "log_64" | 1387942038 => "log_compute_units"
  | 2236820884 => "get_stack_height"
  | k => s!"syscall_{k}"

def regionName (d : Run) (va : UInt64) : String :=
  if va < 0x200000000 then "rodata"
  else if va < 0x300000000 then "stack"
  else if va < 0x400000000 then "heap"
  else
    let o := (va - 0x400000000).toNat
    match d.input.findIdx? fun r => r.off ≤ o && o < r.off + max r.data.size 1 with
    | some i => s!"input{i}"
    | none => "input?"

/-- Whether the byte at `va` holds a literal for the executor. -/
def byteLit (known : Std.HashSet Nat) (c : CState) (va : UInt64) : Bool :=
  match c.over[va]? with
  | some b => b
  | none => if va ≥ 0x400000000 then known.contains (va - 0x400000000).toNat else true

def rangeLit (known : Std.HashSet Nat) (c : CState) (va : UInt64) (n : Nat) : Bool := Id.run do
  for i in [0:n] do
    unless byteLit known c (va + i.toUInt64) do return false
  return true

def u64Le (b : ByteArray) (o : Nat) : UInt64 := (u64At b o).toUInt64

/-- The slices of a syscall about to run in `st`, with the literalness `lit` of the registers. -/
def slicesOf (cfg : AgaveConfig) (known : Std.HashSet Nat) (c : CState) (key : UInt32)
    (st : VmState) : Array Slice := Id.run do
  let r (i : Nat) : UInt64 := st.getReg i.toUInt8
  let l (i : Nat) : Bool := c.lit[i]!
  let mk (kind : String) (w : Bool) (ai : Nat) (len : Nat) (li : Option Nat) : Slice :=
    { kind := kind, write := w, va := r ai, len := len, litAddr := l ai,
      litLen := match li with | some k => l k | none => true }
  -- a descriptor array of (pointer, length) pairs at register `ai`, `ni` of them
  let descs (kind : String) (ai ni : Nat) : Array Slice := Id.run do
    let n := min (r ni).toNat 256
    let mut out := #[mk s!"{kind}.descs" false ai (16 * n) (some ni)]
    if let some arr := SvmSyscalls.readGuestSlice cfg st.mem (r ai) (16 * n).toUInt64 then
      for k in [0:n] do
        let base := r ai + (16 * k).toUInt64
        out := out.push (Slice.mk kind false (u64Le arr (16 * k)) (u64At arr (16 * k + 8))
          (rangeLit known c base 8) (rangeLit known c (base + 8) 8))
    return out
  let nm := name key
  match nm with
  | "memcpy" | "memmove" =>
    #[mk s!"{nm}.dst" true 1 (r 3).toNat (some 3), mk s!"{nm}.src" false 2 (r 3).toNat (some 3)]
  | "memset" => #[mk "memset.dst" true 1 (r 3).toNat (some 3)]
  | "memcmp" =>
    #[mk "memcmp.a" false 1 (r 3).toNat (some 3), mk "memcmp.b" false 2 (r 3).toNat (some 3),
      mk "memcmp.out" true 4 4 none]
  | "log" => #[mk "log" false 1 (r 2).toNat (some 2)]
  | "log_pubkey" => #[mk "log_pubkey" false 1 32 none]
  | "set_return_data" => #[mk "set_return_data" false 1 (r 2).toNat (some 2)]
  | "get_return_data" =>
    #[mk "get_return_data.dst" true 1 (r 2).toNat (some 2), mk "get_return_data.pid" true 3 32 none]
  | "log_data" => descs "log_data" 1 2
  | "sha256" | "keccak256" => descs nm 1 2 |>.push (mk s!"{nm}.out" true 3 32 none)
  | "create_program_address" =>
    descs "pda.seed" 1 2 |>.push (mk "pda.program" false 3 32 none) |>.push (mk "pda.out" true 4 32 none)
  | "try_find_program_address" =>
    descs "pda.seed" 1 2 |>.push (mk "pda.program" false 3 32 none)
      |>.push (mk "pda.out" true 4 32 none) |>.push (mk "pda.bump" true 5 1 none)
  | "get_sysvar" => #[mk "get_sysvar.id" false 1 32 none, mk "get_sysvar.dst" true 2 (r 4).toNat (some 4)]
  | "get_clock_sysvar" => #[mk "clock.dst" true 1 40 none]
  | "get_rent_sysvar" => #[mk "rent.dst" true 1 17 none]
  | "get_last_restart_slot" => #[mk "last_restart_slot.dst" true 1 8 none]
  | _ => #[]

def b2s (b : Bool) : String := if b then "1" else "0"

/-- A read slice: its line, and the written slices it reads marked. -/
def readSlice (d : Run) (known : Std.HashSet Nat) (c : CState) (key : UInt32) (s : Slice) :
    CState := Id.run do
  let mut c := c
  let mut ro := decide (s.va < 0x200000000)
  if !ro then
    ro := true
    for i in [0:s.len] do
      if c.written.contains (s.va + i.toUInt64) then ro := false; break
  for i in [0:s.len] do
    if let some o := c.owner[s.va + i.toUInt64]? then
      c := { c with dests := c.dests.modify o fun x => { x with sliceRead := true } }
  let lit := rangeLit known c s.va s.len
  let line := s!"{d.tx}\t{d.index}\t{name key}\t{s.kind}\tr\t{s.va}\t{s.len}\t{regionName d s.va}\t{b2s ro}\t-\t{s.va % 8}\t{s.len % 8}\t{b2s s.litAddr}\t{b2s s.litLen}\t{b2s lit}\t-\t-"
  return { c with reads := c.reads.push line }

/-- A written slice: its bytes now belong to it, with the literalness `lit` gives each. -/
def writeSlice (d : Run) (c : CState) (key : UInt32) (s : Slice) (lit : Nat → Bool) : CState := Id.run do
  let idx := c.dests.size
  let adj := c.lastEnd == some s.va
  let mut c := { c with dests := c.dests.push { s := s, key := key, region := regionName d s.va, adjacent := adj },
                        lastEnd := some (s.va + s.len.toUInt64) }
  for i in [0:s.len] do
    let a := s.va + i.toUInt64
    c := { c with written := c.written.insert a, owner := c.owner.insert a idx,
                  over := c.over.insert a (lit i) }
  return c

def lineOf (d : Run) (x : Dest) : String :=
  s!"{d.tx}\t{d.index}\t{name x.key}\t{x.s.kind}\tw\t{x.s.va}\t{x.s.len}\t{x.region}\t-\t{b2s x.adjacent}\t{x.s.va % 8}\t{x.s.len % 8}\t{b2s x.s.litAddr}\t{b2s x.s.litLen}\t-\t{x.loads}\t{b2s x.sliceRead}"

/-- The census of one run: one line per slice, then a line `RUN tx run steps writes regions`. -/
partial def census (d : Run) : Except String (Array String) := do
  let (image, prog) ← program d
  let known : Std.HashSet Nat := match layoutOf d.space with
    | .ok sh => sh.known.foldl (fun s (j, _) => s.insert j) {}
    | .error _ => {}
  let cfg := prog.cfg
  let rec go (st : VmState) (si : Nat) (c : CState) : Except String CState := do
    let some (some i) := prog.insns[st.pc]? | throw s!"run {d.index}: no instruction at pc {st.pc}"
    let c := { c with steps := c.steps + 1 }
    match i with
    | .callSyscall key =>
      let some e := d.sys[si]? | throw s!"run {d.index}: syscall {key} at pc {st.pc} was not recorded"
      let sl := slicesOf cfg known c key st
      let mut c := c
      for s in sl do
        unless s.write do c := readSlice d known c key s
      let nm := name key
      let srcLit : Nat → Bool :=
        if nm == "memcpy" || nm == "memmove" then
          let src := st.getReg 2
          let c0 := c
          fun k => byteLit known c0 (src + k.toUInt64)
        else if nm == "memset" then fun _ => c.lit[2]!
        else fun _ => false
      if e.status == 0 then
        for s in sl do
          if s.write then c := writeSlice d c key s srcLit
      let mut m ← resize st.mem e.sizes
      for (va, b) in e.changes do
        m ← applyChange m va b
        -- bytes a syscall changed outside its declared slices (a CPI's account updates)
        if sl.all (fun s => !s.write) && b.size > 0 then
          c := writeSlice d c key (Slice.mk s!"{nm}.changes" true va b.size false false) (fun _ => false)
      let lit0 := nm == "memcpy" || nm == "memmove" || nm == "memset" || nm == "memcmp" ||
        nm.startsWith "log"
      c := { c with lit := c.lit.set! 0 lit0 }
      let st' := { (st.setReg 0 e.r0) with mem := m, cu := Int64.ofNat e.cuAfter, pc := st.pc + 1 }
      if e.status != 0 then return c
      go st' (si + 1) c
    | _ =>
      let mut c := c
      -- memory and register literalness of this instruction
      match i with
      | .ldx w dr sr off =>
        let a := st.getReg sr + sext16 off
        let n := w.bytes.toNat
        for k in [0:n] do
          if let some o := c.owner[a + k.toUInt64]? then
            c := { c with dests := c.dests.modify o fun x => { x with loads := x.loads + 1 } }
        c := { c with lit := c.lit.set! dr.toNat (rangeLit known c a n) }
      | .stx w dr sr off =>
        let a := st.getReg dr + sext16 off
        let v := c.lit[sr.toNat]!
        for k in [0:w.bytes.toNat] do
          let b := a + k.toUInt64
          c := { c with written := c.written.insert b, owner := c.owner.erase b, over := c.over.insert b v }
      | .stImm w dr off _ =>
        let a := st.getReg dr + sext16 off
        for k in [0:w.bytes.toNat] do
          let b := a + k.toUInt64
          c := { c with written := c.written.insert b, owner := c.owner.erase b, over := c.over.insert b true }
      | .callImm _ | .callReg _ =>
        c := { c with frames := (c.lit.extract 6 11) :: c.frames }
      | .exit =>
        match c.frames with
        | f :: rest =>
          let mut l := c.lit
          for k in [0:5] do l := l.set! (6 + k) f[k]!
          c := { c with lit := l, frames := rest }
        | [] => pure ()
      | _ =>
        let (rd, wr) := regUse i
        let v := (List.range 11).all fun k => (rd >>> k.toUInt32) &&& 1 == 0 || c.lit[k]!
        let mut l := c.lit
        for k in [0:11] do
          if (wr >>> k.toUInt32) &&& 1 == 1 then l := l.set! k v
        c := { c with lit := l }
      match stepInsn prog (fun _ s => .halt .syscallAbort s) st with
      | .halt _ _ => return c
      | .cont st' => go st' si c
  let c ← go (entryVm image prog d) 0 {}
  let regions := (c.dests.foldl (fun (s : Std.HashSet String) x => s.insert x.region) {}).size
  return c.reads ++ c.dests.map (lineOf d) |>.push
    s!"RUN\t{d.tx}\t{d.index}\t{c.steps}\t{c.dests.size}\t{regions}"

end SolanaLift.Path.SliceCensus
