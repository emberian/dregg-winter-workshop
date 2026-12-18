import RvLift

/-!
`rv-arx PROGRAM.elf PC N OUT.arxp`: run the program until it first reaches `PC`, lift the region of
`N` instructions it executes from there into an `Arx.Prog 64` (`RvLift.Arx.lift`, proved by
`RvLift.Arx.lift_sound`), write its `ARXP` bytes (`Dsig.Compiler.Arx.encode`) to `OUT.arxp`, and
print its counts: inputs, ops by kind, advice words, outputs, condition registers, and advice
words per executed instruction, and the chain links of a loop body.

The run chooses what `lift` is given (`RvLift.Elf.cfgOf`): the directions of the branches on the
path, the stack pointer at `PC` as a known register, the registers read before the path writes
them, and the eight bytes at each load address that the path reads before storing there and that
are not read-only. `lift` checks every use.
-/

open RvLift RvLift.Isa RvLift.Arx RvLift.Run
open Dsig.Compiler.Arx (Op Prog encode)

/-- The register an instruction writes. -/
def writes : Instr → Option Reg
  | .rtype _ d _ _ | .itype _ d _ _ | .shiftiop _ d _ _ | .rtypew _ d _ _ | .shiftiwop _ d _ _ | .addiw d _ _
  | .utype _ d _ | .jal d _ | .jalr d _ _ | .load _ d _ _ | .mul _ d _ _ | .mulw _ d _ _ => some d
  | _ => none

structure Walk where
  srcs : Array Src := #[]
  written : Array Reg := #[]
  stored : Std.HashSet UInt64 := {}
  dirs : Array Bool := #[]

/-- Run `n` instructions from `s`, collecting the region's inputs and branch directions: registers
that are not `known` read before the region writes them, and the eight bytes at each load address
the region reads before storing there unless every byte it reads is one of the constant bytes `rom`. -/
def walk (e : Elf) (c : DCache) (known : Reg → Bool) (rom : UInt64 → Bool) :
    Nat → IState → Walk → Except String (Walk × IState)
  | 0, s, w => .ok (w, s)
  | n + 1, s, w => do
    unless s.status == .running do throw s!"the machine stopped before the region's end at {s.pc}"
    let some i := decode (e.codeWord s.pc.toBitVec) | throw s!"no instruction at {s.pc}"
    let mut w := w
    for r in instrReads i do
      if r != 0 && !known r && !w.written.contains r && !w.srcs.contains (.reg r) then
        w := { w with srcs := w.srcs.push (.reg r) }
    match i with
    | .load op _ rs1 imm =>
      let a := s.reg rs1 + UInt64.ofBitVec (imm.signExtend 64)
      let bytes := (List.range op.width.bytes).map fun k => a + k.toUInt64
      let rom := bytes.all rom
      if !rom && bytes.any (!w.stored.contains ·) && !w.srcs.contains (.mem a.toBitVec) then
        w := { w with srcs := w.srcs.push (.mem a.toBitVec) }
    | .store sw rs1 _ imm =>
      let a := s.reg rs1 + UInt64.ofBitVec (imm.signExtend 64)
      for k in List.range sw.bytes do w := { w with stored := w.stored.insert (a + k.toUInt64) }
    | _ => pure ()
    if let some d := writes i then
      unless w.written.contains d do w := { w with written := w.written.push d }
    let s' := stepI c s
    if let .branch .. := i then w := { w with dirs := w.dirs.push (s'.pc != s.pc + 4) }
    walk e c known rom n s' w

/-- Run from the start until the pc is `pc`. -/
def runTo (c : DCache) (pc : UInt64) : Nat → IState → Option IState
  | 0, _ => none
  | n + 1, s => if s.pc == pc then some s else if s.status != .running then none else runTo c pc n (stepI c s)

def hexWord (s : String) : Option Word :=
  let t := if s.startsWith "0x" then s.drop 2 else s
  t.foldl (fun acc c => acc.bind fun a =>
    let d := if c.isDigit then some (c.toNat - '0'.toNat)
      else if 'a' ≤ c ∧ c ≤ 'f' then some (c.toNat - 'a'.toNat + 10)
      else if 'A' ≤ c ∧ c ≤ 'F' then some (c.toNat - 'A'.toNat + 10) else none
    d.map fun d => a * 16 + d) (some 0) |>.map (BitVec.ofNat 64)

def opKind : Op 64 → String
  | .add .. => "add" | .addc .. => "addc" | .lin .. => "lin" | .andx .. => "andx" | .mul .. => "mul"
  | .mulhi .. => "mulhi" | .copy .. => "copy" | .sub .. => "sub" | .ltu .. => "ltu" | .andc .. => "andc"
  | .sar .. => "sar"

/-! ## The whole run: `rv-arx whole PROGRAM.elf OUTDIR [--unroll K] [--target T]` -/

/-- The pcs of every instruction the run executes before its exit call, then the exit call's pc,
and the state at the exit call. -/
def traceRun (c : DCache) (s0 : IState) (fuel : Nat) : Except String (Array UInt64 × IState) := Id.run do
  let mut s := s0
  let mut pcs : Array UInt64 := #[]
  for _ in [0:fuel] do
    if s.status != .running then return .error s!"the run stopped at {s.pc} without the exit call"
    if c.decodeAt s.pc (fetchI s) == some .ecall && s.regs[17] == 93 then
      return .ok (pcs.push s.pc, s)
    pcs := pcs.push s.pc
    s := stepI c s
  return .error "fuel exhausted"

/-- A region of the run: `reps` instances in a row, each `n` instructions, from trace position `start`. -/
structure Region where
  start : Nat
  n : Nat
  reps : Nat
  deriving Repr

/-- Two stretches of the trace of `n` instructions (and the pc after them) are the same path. -/
def samePath (pcs : Array UInt64) (a b n : Nat) : Bool :=
  (List.range (n + 1)).all fun i => pcs[a + i]! == pcs[b + i]!

/-- Cut the run (`pcs`, the exit call's pc last) into regions. A loop head is a pc that a backward
transfer reaches twice or more; the run is cut at every visit of a loop head into pieces; a run of
`m` equal pieces of `p` instructions, `m * p > big`, becomes `m / k` instances of the piece repeated
`k` times (`k = unroll`, or the least `k` with `k * p ≥ target`); the rest is joined into single
instances. -/
def cutRegions (pcs : Array UInt64) (unroll : Option Nat) (target big : Nat) : Array Region := Id.run do
  let len := pcs.size - 1
  let mut back : Std.HashMap UInt64 Nat := {}
  for t in [0:len] do
    let a := pcs[t]!
    let b := pcs[t + 1]!
    if b ≤ a then back := back.insert b (back.getD b 0 + 1)
  let isHead (x : UInt64) : Bool := back.getD x 0 ≥ 2
  let mut cuts : Array Nat := #[0]
  for t in [1:len] do
    if isHead pcs[t]! then cuts := cuts.push t
  cuts := cuts.push len
  -- groups of equal consecutive pieces: (start, piece length, count)
  let mut groups : Array (Nat × Nat × Nat) := #[]
  for j in [0:cuts.size - 1] do
    let st := cuts[j]!
    let p := cuts[j + 1]! - st
    match groups.back? with
    | some (gs, gp, gm) =>
      if gp == p && samePath pcs (gs + (gm - 1) * gp) st p then
        groups := groups.pop.push (gs, gp, gm + 1)
      else groups := groups.push (st, p, 1)
    | none => groups := groups.push (st, p, 1)
  let mut out : Array Region := #[]
  let mut cur := 0
  for (st, p, m) in groups do
    if m ≥ 2 && m * p > big then
      let k := unroll.getD (max 1 ((target + p - 1) / p))
      let q := m / k
      if q ≥ 1 then
        if st > cur then out := out.push ⟨cur, st - cur, 1⟩
        out := out.push ⟨st, k * p, q⟩
        cur := st + q * k * p
  if len > cur then out := out.push ⟨cur, len - cur, 1⟩
  return out

/-- The branch directions of `n` instructions from trace position `t`. -/
def dirsAt (c : DCache) (mem : RvLift.Run.PMem) (pcs : Array UInt64) (t n : Nat) : List Bool := Id.run do
  let mut ds : Array Bool := #[]
  for i in [t:t + n] do
    let pc := pcs[i]!
    if let some (.branch ..) := c.decodeAt pc (mem.read32F pc).toUInt32 then
      ds := ds.push (pcs[i + 1]! != pc + 4)
  return ds.toList

/-- The state at each of the (increasing) trace positions `ts`. -/
def statesAt (c : DCache) (s0 : IState) (ts : Array Nat) : Array IState := Id.run do
  let mut s := s0
  let mut t := 0
  let mut out := #[]
  for target in ts do
    while t < target do
      s := stepI c s
      t := t + 1
    out := out.push s
  return out

/-- One step of the abstract state through `reps` instances of `L` from instance `k`: the state
after them, or the registers and bytes on which an instance's state disagrees with the constants
`L` was lifted with, or why the instances cannot be expanded. -/
def tryReps (e : Elf) (pub : List (BitVec 8)) (g : Seg) (cfg : Cfg) (L : Lifted) :
    Nat → Nat → AState → Array Inst → Except String (Sum (List Reg × List Word) (AState × Array Inst))
  | 0, _, A, acc => .ok (.inr (A, acc))
  | r + 1, k, A, acc => do
    if A.pc != g.pc then throw s!"instance {k}: the abstract pc {A.pc.toHex} is not the region's {g.pc.toHex}"
    let badR := cfg.known.filterMap fun p => if A.reg p.1 == .const p.2 then none else some p.1
    -- `A.byteC` read off the stores' table (`byteC_map`)
    let M := recMap A.log
    let badB := L.fin.roms.toList.filter fun x =>
      (match M[x.toNat]? with | some v => v | none => some (e.imageByte x)) != cfg.rom x
    if !badR.isEmpty || !badB.isEmpty then return .inl (badR, badB.eraseDups)
    unless A.check e cfg L g.pc do throw s!"instance {k}: a store covers the region's code"
    let some ls := A.links e g.srcs | throw s!"instance {k}: an input word has no source"
    let some ps := A.pins L pub | throw s!"instance {k}: an output byte is not the public output's"
    let some A' := A.next L k | throw s!"instance {k}: a value of the final state is not known to the receiver"
    tryReps e pub g cfg L r (k + 1) A' (acc.push ⟨0, L.prog, ls, ps⟩)

/-- The segment for a region whose first instance starts in abstract state `A` and machine state
`s`: every register and byte `A` knows is taken as a constant, except those on which a later
instance disagrees (`tryReps`), found by lifting again. -/
partial def segOf (e : Elf) (c : DCache) (pub : List (BitVec 8)) (A : AState) (s : IState)
    (pc : Word) (n reps : Nat) (dirs : List Bool) (k : Nat) (dReg : List Reg) (dByte : List Word) :
    Except String (Seg × Lifted × AState × Array Inst) := do
  let known := (List.finRange 32).filterMap fun r =>
    if r.val ≠ 0 && !dReg.contains r then match A.reg r with
      | .const v => some (r, v)
      | _ => none
    else none
  let rom (x : UInt64) : Bool := !dByte.contains x.toBitVec && (A.byteC e x.toBitVec).isSome
  let (w, _) ← walk e c (fun r => known.any (·.1 == r)) rom n s {}
  unless w.dirs.toList == dirs do throw s!"region {pc.toHex}: the walk's branch directions differ from the trace's"
  let g : Seg := { pc, n, dirs, reps, srcs := w.srcs.toList, known, drop := dByte }
  let cfg := segCfg e A g
  let some L := lift cfg pc n dirs
    | throw s!"region {pc.toHex} ({n} instructions) does not lift (an instruction or operand the lifter does not take)"
  let L := L.flat
  match ← tryReps e pub g cfg L reps k A #[] with
  | .inr (A', insts) => return (g, L, A', insts)
  | .inl (rs, bs) => segOf e c pub A s pc n reps dirs k (dReg ++ rs) (dByte ++ bs)

def hex2 (n : Nat) : String :=
  let d := "0123456789abcdef".toList
  String.ofList [d[n / 16 % 16]!, d[n % 16]!]

def avalStr : AVal → String
  | .const c => s!"c:{c.toHex}"
  | .out k q => s!"o:{k}:{q}"

def srcStr : Src → String
  | .reg r => s!"r{r.val}"
  | .mem a => s!"m{a.toHex}"

def whole (path outDir : String) (unroll : Option Nat) (target : Nat) : IO UInt32 := do
  let bytes ← IO.FS.readBinFile path
  let elf ← match Elf.parse bytes with
    | .ok e => pure e
    | .error e => IO.eprintln s!"{path}: {e}"; return 2
  let s0 := elf.initI []
  let cache := elf.codeCache s0.mem
  let t0 ← IO.monoMsNow
  let (pcs, sEnd) ← match traceRun cache s0 10_000_000_000 with
    | .ok r => pure r
    | .error e => IO.eprintln e; return 1
  unless sEnd.regs[10] == 0 do IO.eprintln s!"the run exits with code {sEnd.regs[10]}"; return 1
  let pub := sEnd.output.toList.map UInt8.toBitVec
  let t1 ← IO.monoMsNow
  let regions := cutRegions pcs unroll target 4096
  let t2 ← IO.monoMsNow
  let states := statesAt cache s0 (regions.map (·.start))
  let t3 ← IO.monoMsNow
  IO.FS.createDirAll outDir
  let mut A := AState.init elf
  let mut k := 0
  let mut plan : Array String := #[s!"elf {Sha256.hex (Sha256.hash bytes)}",
    s!"output {String.join (pub.map fun b => hex2 b.toNat)}"]
  let mut summary : Array String := #[]
  let mut total := 0
  let mut segs : Array Seg := #[]
  for h : gi in [0:regions.size] do
    let rg := regions[gi]
    let pc := (pcs[rg.start]!).toBitVec
    let dirs := dirsAt cache s0.mem pcs rg.start rg.n
    let some st := states[gi]? | IO.eprintln "no state"; return 1
    let (g, L, A', insts) ← match segOf elf cache pub A st pc rg.n rg.reps dirs k [] [] with
      | .ok r => pure r
      | .error e => IO.eprintln e; return 1
    let p := L.prog
    let empty := p.inputs == 0 && p.ops.isEmpty && p.outputs.isEmpty
    let file := s!"seg{gi}.arxp"
    unless empty do IO.FS.writeBinFile (outDir ++ "/" ++ file) (encode p)
    let dirStr := String.ofList (dirs.map fun d => if d then '1' else '0')
    plan := plan.push s!"seg {gi} pc {pc.toHex} n {rg.n} reps {rg.reps} dirs {dirStr} known {",".intercalate (g.known.map fun (r, v) => s!"{r.val}={v.toHex}")} srcs {",".intercalate (g.srcs.map srcStr)} drop {",".intercalate (g.drop.map (·.toHex))} prog {if empty then "none" else file} inputs {p.inputs} advice {p.adviceWords} outputs {p.outputs.length} conds {L.fin.conds.size}"
    for j in [0:insts.size] do
      let ins := insts[j]!
      plan := plan.push s!"inst {k + j} seg {gi} links {" ".intercalate (ins.links.map avalStr)} pins {" ".intercalate (ins.pins.map fun (q, v) => s!"{q}={v.toHex}")}"
    -- the strided chain of a repeated segment, for `arx_floor_bench`: input `j` of instance
    -- `i + 1` is output `q` of instance `i`
    let chain := if insts.size ≥ 2 then
        (insts[1]!.links.zipIdx).filterMap fun (l, j) => match l with
          | .out k' q => if k' == k then some s!"{q}:{j}" else none
          | _ => none
      else []
    let init := match insts[0]? with
      | some ins => ins.links.map fun | .const c => s!"{c.toNat}" | _ => "0"
      | none => []
    summary := summary.push s!"seg {gi} pc {pc.toHex} {rg.n} instructions x {rg.reps}: inputs {p.inputs} (memory {(g.srcs.filter fun | .mem _ => true | _ => false).length}), advice {p.adviceWords}, outputs {p.outputs.length} (conditions {L.fin.conds.size}), committed {p.inputs + p.adviceWords + p.outputs.length}{if empty then " (constant: nothing to prove)" else ""}; known {g.known.length} drop {g.drop.length}; chain {",".intercalate chain} ones {L.fin.conds.size} init {",".intercalate init}"
    total := total + rg.n * rg.reps
    segs := segs.push g
    k := k + insts.size
    A := A'
  let t4 ← IO.monoMsNow
  unless A.exits elf pub do IO.eprintln "the plan's final state is not the exit call with code 0 and the whole output"; return 1
  -- the receiver's computation from the ELF and the plan gives the same instances
  match expand elf pub segs.toList with
  | some (_, insts, A'') =>
    unless insts.size == k && A'' == A do IO.eprintln "expand disagrees with the emitter"; return 1
  | none => IO.eprintln "expand fails on the plan"; return 1
  let t5 ← IO.monoMsNow
  IO.FS.writeFile (outDir ++ "/plan.txt") ("\n".intercalate plan.toList ++ "\n")
  for l in summary do IO.println l
  IO.println s!"run: {pcs.size} instructions with the exit call, {total} in {regions.size} segments and {k} instances; output {pub.length} bytes"
  IO.println s!"emitter ms: run {t1 - t0}, cut {t2 - t1}, states {t3 - t2}, segments {t4 - t3}, receiver's expand {t5 - t4}"
  return 0

def main (args : List String) : IO UInt32 := do
  if let "whole" :: path :: outDir :: rest := args then
    let rec opts : List String → Option Nat → Nat → Option (Option Nat × Nat)
      | [], u, t => some (u, t)
      | "--unroll" :: v :: r, _, t => v.toNat?.bind fun k => opts r (some k) t
      | "--target" :: v :: r, u, _ => v.toNat?.bind fun t => opts r u t
      | _, _, _ => none
    let some (u, t) := opts rest none 370 | IO.eprintln "usage: rv-arx whole PROGRAM.elf OUTDIR [--unroll K] [--target T]"; return 2
    return ← whole path outDir u t
  let [path, pcS, nS, out] := args
    | IO.eprintln "usage: rv-arx PROGRAM.elf PC N OUT.arxp | rv-arx whole PROGRAM.elf OUTDIR [--unroll K] [--target T]"; return 2
  let some pc := hexWord pcS | IO.eprintln s!"PC {pcS}"; return 2
  let some n := nS.toNat? | IO.eprintln s!"N {nS}"; return 2
  let elf ← match Elf.parse (← IO.FS.readBinFile path) with
    | .ok e => pure e
    | .error e => IO.eprintln s!"{path}: {e}"; return 2
  let s0 := elf.initI []
  let cache := elf.codeCache s0.mem
  let some s := runTo cache (UInt64.ofBitVec pc) 100000000 s0
    | IO.eprintln s!"the program does not reach {pc.toHex}"; return 1
  let (w, _) ← match walk elf cache (· == 2) (fun x => (elf.romByte x.toBitVec).isSome) n s {} with
    | .ok r => pure r
    | .error e => IO.eprintln e; return 1
  let dirs := w.dirs.toList
  let cfg := elf.cfgOf w.srcs.toList [(2, (s.reg 2).toBitVec)]
  let some L := lift cfg pc n dirs
    | IO.eprintln "the region does not lift (an instruction or operand the lifter does not take)"; return 1
  let p := L.prog
  IO.FS.writeBinFile out (encode p)
  let kinds := ["add", "addc", "sub", "ltu", "andx", "lin", "andc", "sar", "mul", "mulhi", "copy"]
  let counts := kinds.map fun k => s!"{k} {(p.ops.filter (opKind · == k)).length}"
  let adv := p.adviceWords
  IO.println s!"region {pc.toHex} instructions {n} exit {L.fin.pc.toHex} branches {dirs.length}"
  IO.println s!"inputs {p.inputs} (registers {(w.srcs.toList.filter fun | .reg _ => true | _ => false).length}, memory words {(w.srcs.toList.filter fun | .mem _ => true | _ => false).length})"
  IO.println s!"ops {p.ops.length}: {", ".intercalate counts}"
  IO.println s!"advice words {adv}, outputs {p.outputs.length} (conditions {L.fin.conds.size}), committed words {p.inputs + adv + p.outputs.length}"
  IO.println s!"advice words per instruction {adv * 1000 / n} / 1000, committed words per instruction {(p.inputs + adv + p.outputs.length) * 1000 / n} / 1000"
  -- The chain links of a loop body: input `j` is next fed by the output carrying the value of its
  -- register, or of the newest eight-byte store at its address.
  let outIdx (y : Sym) : Option Nat := match y with
    | .reg i _ => if i ∈ p.outputs then some (p.outputs.idxOf i) else none
    | _ => none
  let links := (w.srcs.toList.zipIdx).filterMap fun (src, j) => match src with
    | .reg r => (outIdx (L.fin.rd r)).map fun q => s!"{q}:{j}"
    | .mem a => match L.fin.log.reverse.find? (fun r => r.a == a && r.w == .sd) with
      | some r => (outIdx r.y).map fun q => s!"{q}:{j}"
      | none => none
  IO.println s!"chain {",".intercalate links} ones {L.fin.conds.size}"
  IO.println s!"wrote {out} ({(encode p).size} bytes)"
  return 0
