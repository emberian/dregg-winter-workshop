import RvLift.Run.Machine

/-!
# Loading a RISC-V ELF executable

Per the EF zkVM standard "ELF Loading and Validation": the initial state is a function
of the program headers and `e_entry` alone. `parse` reads an ELF32 or ELF64 file and
rejects it unless it is little-endian, `EM_RISCV`, `ET_EXEC`, its `PT_LOAD` segments lie
inside the file with `p_filesz ≤ p_memsz`, none is both writable and executable, no two
overlap, and the entry point is 4-byte aligned inside an executable segment. Section
headers are not read. `parse_imageOk`: the segments of a parsed file fit the address space
and do not overlap (`imageOk`), which is what the lifter's theorems ask of an image.

`Elf.initState` is the specification's initial state: every `PT_LOAD` segment's file
bytes at `p_vaddr`, then zeros up to `p_memsz`, over an all-zero memory; pc = `e_entry`;
every register zero but `sp = ABI.initialSp`; the private input given; no output yet.
The RV64 machine runs only ELF64 files (`Elf.is64`); ELF32 files parse, for an RV32
machine.

A program's identity for a receiver is the SHA-256 of its ELF file's bytes
(`RvLift.Sha256`).
-/

namespace RvLift
open RvLift.Isa RvLift.Run

structure Segment where
  vaddr : UInt64
  /-- `p_filesz` bytes from the file. -/
  data : ByteArray
  memsz : UInt64
  flags : UInt32

/-- The segment's image: its file bytes, then zeros up to `p_memsz`. -/
def Segment.image (seg : Segment) : List UInt8 :=
  seg.data.toList ++ List.replicate (seg.memsz.toNat - seg.data.size) 0

/-- A segment's bytes fit the address space and its file bytes fit its memory size. -/
def Segment.fits (s : Segment) : Bool := s.data.size ≤ s.memsz.toNat && s.vaddr.toNat + s.memsz.toNat ≤ 2 ^ 64

def Segment.apart (s t : Segment) : Bool :=
  s.vaddr.toNat + s.memsz.toNat ≤ t.vaddr.toNat || t.vaddr.toNat + t.memsz.toNat ≤ s.vaddr.toNat

structure Elf where
  is64 : Bool
  entry : UInt64
  segments : List Segment

namespace Elf

def le (b : ByteArray) (o n : Nat) : UInt64 := Id.run do
  let mut v : UInt64 := 0
  for i in [0:n] do
    v := v ||| ((b[o + i]!).toUInt64 <<< (8 * i).toUInt64)
  return v

def PT_LOAD : UInt64 := 1
def PF_X : UInt32 := 1
def PF_W : UInt32 := 2

/-- The segments fit and no two overlap. -/
def imageOk (e : Elf) : Bool := e.segments.all Segment.fits && e.segments.Pairwise (fun s t => s.apart t)

/-- The file's program headers and entry point, each header checked by itself. -/
def parseHeaders (b : ByteArray) : Except String Elf := do
  if b.size < 52 then throw "too short for an ELF header"
  unless b[0]! == 0x7f && b[1]! == 0x45 && b[2]! == 0x4c && b[3]! == 0x46 do throw "not an ELF file"
  let is64 ← match b[4]! with
    | 1 => pure false
    | 2 => pure true
    | c => throw s!"ELF class {c}"
  unless b[5]! == 1 do throw "not little-endian"
  unless le b 16 2 == 2 do throw "not ET_EXEC"
  unless le b 18 2 == 243 do throw "not EM_RISCV"
  if is64 && b.size < 64 then throw "too short for an ELF64 header"
  let w := if is64 then 8 else 4
  let entry := le b 24 w
  let phoff := (if is64 then le b 32 8 else le b 28 4).toNat
  let phentsize := (le b (if is64 then 54 else 42) 2).toNat
  let phnum := (le b (if is64 then 56 else 44) 2).toNat
  let mut segs : Array Segment := #[]
  for i in [0:phnum] do
    let p := phoff + i * phentsize
    if p + phentsize > b.size || phentsize < (if is64 then 56 else 32) then
      throw s!"program header {i} outside the file"
    if le b p 4 != PT_LOAD then continue
    let (flags, off, vaddr, filesz, memsz) :=
      if is64 then (le b (p + 4) 4, le b (p + 8) 8, le b (p + 16) 8, le b (p + 32) 8, le b (p + 40) 8)
      else (le b (p + 24) 4, le b (p + 4) 4, le b (p + 8) 4, le b (p + 16) 4, le b (p + 20) 4)
    if off.toNat + filesz.toNat > b.size then throw s!"segment {i} outside the file"
    let flags := flags.toUInt32
    if flags &&& PF_W != 0 && flags &&& PF_X != 0 then throw s!"segment {i} is writable and executable"
    if vaddr.toNat + memsz.toNat > (if is64 then 2 ^ 64 else 2 ^ 32) then
      throw s!"segment {i} outside the address space"
    segs := segs.push ⟨vaddr, b.extract off.toNat (off.toNat + filesz.toNat), memsz, flags⟩
  unless entry &&& 3 == 0 do throw "entry point not 4-byte aligned"
  unless segs.any (fun s => s.flags &&& PF_X != 0 && s.vaddr ≤ entry && entry.toNat < s.vaddr.toNat + s.memsz.toNat) do
    throw "entry point outside the executable segments"
  return ⟨is64, entry, segs.toList⟩

/-- A RISC-V executable whose segments fit and do not overlap. -/
def parse (b : ByteArray) : Except String Elf :=
  (parseHeaders b).bind fun e =>
    if e.imageOk then .ok e else .error "two segments overlap, or one has p_filesz > p_memsz"

theorem parse_imageOk {b : ByteArray} {e : Elf} (h : parse b = .ok e) : e.imageOk = true := by
  unfold parse at h
  cases hp : parseHeaders b with
  | error _ => rw [hp] at h; cases h
  | ok e' =>
    rw [hp] at h
    simp only [Except.bind] at h
    split at h
    · rename_i hk; cases h; exact hk
    · cases h

/-- The specification's initial memory: the segments' images over zeros. -/
def initMem (e : Elf) : Mem :=
  e.segments.foldl (fun m seg => m.writeBytes seg.vaddr.toBitVec (seg.image.map UInt8.toBitVec))
    (fun _ => 0)

/-- The specification's initial state for private input `input`. -/
def initState (e : Elf) (input : List (BitVec 8)) : State where
  pc := e.entry.toBitVec
  x := fun i => if i = 2 then ABI.initialSp else 0
  mem := e.initMem
  input := input
  output := []
  status := .running

def initPMem (e : Elf) : PMem :=
  e.segments.foldl (fun m seg => m.writeList seg.vaddr seg.image) PMem.empty

/-- The runner's initial state. -/
def initI (e : Elf) (input : List UInt8) : IState where
  pc := e.entry
  regs := (Vector.replicate 32 0).set 2 0x7ff00000
  mem := e.initPMem
  input := input
  output := #[]
  status := .running

/-- The decode cache over the executable segments of the loaded image. -/
def codeCache (e : Elf) (m : PMem) : DCache :=
  let xs := e.segments.filter fun seg => seg.flags &&& PF_X != 0
  match xs with
  | [] => DCache.empty
  | seg :: rest =>
    let lo := rest.foldl (fun a s => min a s.vaddr) seg.vaddr
    let hi := rest.foldl (fun a s => max a (s.vaddr + s.memsz)) (seg.vaddr + seg.memsz)
    DCache.build m lo ((hi - lo).toNat / 2)

theorem abs_empty : PMem.empty.abs = fun _ => 0 := by
  funext a
  simp only [PMem.abs, PMem.get, PMem.pageAt, PMem.empty, Std.HashMap.getD_empty]
  rw [getElem!_pos _ _ (by simp only [zeroPage, ByteArray.size, Array.size_replicate]; exact PMem.offOf_lt _)]
  simp [zeroPage, ByteArray.getElem_eq_getElem_data]

theorem abs_initPMem (e : Elf) : e.initPMem.abs = e.initMem := by
  simp only [initPMem, initMem]
  generalize hm : PMem.empty = m0
  have h0 : m0.abs = fun _ => 0 := hm ▸ abs_empty
  rw [← h0]
  clear hm h0
  induction e.segments generalizing m0 with
  | nil => rfl
  | cons seg segs ih => simp only [List.foldl_cons, ih, PMem.abs_writeList]

/-- The runner starts from the specification's initial state. -/
theorem abs_initI (e : Elf) (input : List UInt8) :
    (e.initI input).abs = e.initState (input.map UInt8.toBitVec) := by
  simp only [initI, initState, IState.abs, abs_initPMem, State.mk.injEq, and_true, true_and]
  constructor
  · funext i
    rw [Vector.getElem_set]
    by_cases h : i = 2
    · subst h; rfl
    · have : (2 : Nat) ≠ i.1 := fun e => h (Fin.ext e.symm)
      simp [h, this]
  · rfl

end Elf

end RvLift
