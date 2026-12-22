import RvLift
import RvLift.Arx.PlanFile

/-!
`rv-arx whole PROGRAM.elf OUTDIR [--unroll K] [--target T]`: run the guest from its ELF's entry to
its exit call, cut the run into segments (`cutRange`: runs of equal loop turns longer than 4,096
instructions become instances of the turn unrolled `K` times, or enough times to reach `T` instructions,
of a loop nest the loop that leaves the least program text; everything else joins into single instances),
lift each segment's region into an `Arx.Prog 64` (`RvLift.Arx.lift`, with every register and byte
the abstract state knows as a constant: `RvLift.Arx.segCfg`), and write `OUTDIR/seg<i>.arxp` and
`OUTDIR/plan.txt`, the plan the receiver reads (`RvLift.Arx.PlanFile`: the ELF's SHA-256, the public
output and per segment the fields of its `Seg`, no instance), and the expansion the proof check reads
(`OUTDIR/insts.txt` and `OUTDIR/seg<i>.arxp`: per segment its program, per instance its links and pins).
The expansion written is the receiver's own computation (`RvLift.Arx.PlanFile.expandBy`, `Tier.expand` of
the segment tier), checked to agree byte for byte with the instances the emitter computed while cutting;
`rv-recv` writes the same files from the ELF and `plan.txt` alone. When the plan makes port accesses or divisions the
prover's `OUTDIR/free.txt` has a line `free <instance> <hex,…>` per instance: the values of the program's
inputs after its links, in input order (`freeWords`). It checks that the run
ends at the exit call with code `0` and the whole output (`RvLift.Arx.AState.exits`), which is what
`RvLift.Arx.plan_sound` and `RvLift.Arx.whole_received` need.
-/

open RvLift RvLift.Isa RvLift.Arx RvLift.Run
open Dsig.Compiler.Arx (Op Prog encode)
open Dsig.Compiler.SlabPlan (AVal Inst Tier)
open RvLift.Arx.PlanFile (planText expandBy expansionFiles writeExpansion)

structure Walk where
  srcs : Array Src := #[]
  written : Array Reg := #[]
  stored : Std.HashSet UInt64 := {}
  dirs : Array Bool := #[]

/-- Run `n` instructions from `s`, collecting the region's inputs and branch directions: registers
that are not `known` read before the region writes them, and for each load that reads a byte the
region has not stored, unless every byte it reads is one of the constant bytes `rom`, the eight bytes
that hold it (`word` of its first such byte's address, and of each further one that word leaves out). -/
def walk (e : Elf) (c : DCache) (known : Reg → Bool) (rom : UInt64 → Bool) (word : UInt64 → UInt64) :
    Nat → IState → Walk → Except String (Walk × IState)
  | 0, s, w => .ok (w, s)
  | n + 1, s, w => do
    unless s.status == .running do throw s!"the machine stopped before the region's end at {s.pc}"
    let some (i, len) := decodeWord (e.codeWord s.pc.toBitVec) | throw s!"no instruction at {s.pc}"
    let mut w := w
    for r in instrReads i do
      if r != 0 && !known r && !w.written.contains r && !w.srcs.contains (.reg r) then
        w := { w with srcs := w.srcs.push (.reg r) }
    match i with
    | .load op _ rs1 imm =>
      let a := s.reg rs1 + UInt64.ofBitVec (imm.signExtend 64)
      let bytes := (List.range op.width.bytes).map fun k => a + k.toUInt64
      if !bytes.all rom then
        for x in bytes do
          if !w.stored.contains x && !w.srcs.any (fun | .mem m => (x.toBitVec - m).toNat < 8 | _ => false) then
            w := { w with srcs := w.srcs.push (.mem (word x).toBitVec) }
    | .store sw rs1 _ imm =>
      let a := s.reg rs1 + UInt64.ofBitVec (imm.signExtend 64)
      for k in List.range sw.bytes do w := { w with stored := w.stored.insert (a + k.toUInt64) }
    | _ => pure ()
    if let some d := (sem i).writeReg then
      unless w.written.contains d do w := { w with written := w.written.push d }
    let s' := stepI c s
    if let .branch .. := i then w := { w with dirs := w.dirs.push (s'.pc != s.pc + ⟨len⟩) }
    walk e c known rom word n s' w

/-! ## The whole run: `rv-arx whole PROGRAM.elf OUTDIR [--unroll K] [--target T]` -/

/-- The pcs of every instruction the run executes before its exit call, then the exit call's pc,
and the state at the exit call. -/
def traceRun (c : DCache) (s0 : IState) (fuel : Nat) : Except String (Array UInt64 × IState) := Id.run do
  let mut s := s0
  let mut pcs : Array UInt64 := #[]
  for _ in [0:fuel] do
    if s.status != .running then return .error s!"the run stopped at {s.pc} without the exit call"
    if (c.decodeAt s.pc (fetchI s)).map (·.1) == some .ecall && s.regs[17] == 93 then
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
def samePath (pcs : Array UInt64) (a b n : Nat) : Bool := Id.run do
  for i in [0:n + 1] do
    if pcs[a + i]! != pcs[b + i]! then return false
  return true

/-- Hashes of the trace's stretches: `pre[i]` of its first `i` pcs, `pow[i]` the `i`-th power of the
base. Equal stretches have equal hashes (`PathHash.of`); a run found by them is checked (`samePath`). -/
structure PathHash where
  pre : Array UInt64
  pow : Array UInt64

def PathHash.build (pcs : Array UInt64) : PathHash := Id.run do
  let mut pre : Array UInt64 := Array.emptyWithCapacity (pcs.size + 1)
  let mut pow : Array UInt64 := Array.emptyWithCapacity (pcs.size + 1)
  pre := pre.push 0
  pow := pow.push 1
  for x in pcs do
    pre := pre.push ((pre.back! : UInt64) * (0x9E3779B97F4A7C15 : UInt64) + (x ^^^ (x >>> 29)) * (0xBF58476D1CE4E5B9 : UInt64))
    pow := pow.push ((pow.back! : UInt64) * (0x9E3779B97F4A7C15 : UInt64))
  return ⟨pre, pow⟩

def PathHash.of (h : PathHash) (a n : Nat) : UInt64 := h.pre[a + n]! - h.pre[a]! * h.pow[n]!

/-- The runs of equal consecutive turns of one loop head in the trace positions `lo … hi`, its visits
`vs` in order: (start, turn length, count), of at least two turns and more than `big` instructions. -/
def runsOfHead (pcs : Array UInt64) (h : PathHash) (vs : Array Nat) (lo hi big : Nat) : Array (Nat × Nat × Nat) := Id.run do
  let mut out := #[]
  let mut cur : Option (Nat × Nat × Nat × UInt64) := none
  let mut prev : Option Nat := none
  let keep (o : Array (Nat × Nat × Nat)) : Option (Nat × Nat × Nat × UInt64) → Array (Nat × Nat × Nat)
    | some (s, p, m, _) => if m ≥ 2 && m * p > big && (List.range (m - 1)).all (fun i => samePath pcs s (s + (i + 1) * p) p)
        then o.push (s, p, m) else o
    | none => o
  for v in vs do
    if v < lo || v > hi then continue
    if let some u := prev then
      let p := v - u
      let x := h.of u p
      match cur with
      | some (s, q, m, y) =>
        if q == p && x == y then cur := some (s, q, m + 1, y)
        else
          out := keep out cur
          cur := some (u, p, 1, x)
      | none => cur := some (u, p, 1, x)
    prev := some v
  return keep out cur

/-- Cut the trace positions `lo … hi` into regions. A loop head is a pc a backward transfer reaches
twice or more; a run of `m` equal turns of `p` instructions from a head's visit to its next,
`m * p > big`, becomes `m / k` instances of the turn repeated `k` times (`k = unroll`, or the least
`k` with `k * p ≥ target`). Of a loop nest the head taken is the one whose runs leave the least
program text (the instances' lengths once per run, and what no run covers); the stretches between its
runs are cut the same way, and one with no run is a single instance. -/
partial def cutRange (pcs : Array UInt64) (h : PathHash) (heads : Array (Array Nat)) (unroll : Option Nat)
    (target big lo hi : Nat) : Array Region := Id.run do
  if hi ≤ lo then return #[]
  let turns (p : Nat) : Nat := unroll.getD (max 1 ((target + p - 1) / p))
  let mut best : Nat × Array (Nat × Nat × Nat) := (hi - lo, #[])
  if hi - lo > big then
    for vs in heads do
      let runs := (runsOfHead pcs h vs lo hi big).filter fun (_, p, m) => m / turns p ≥ 1
      let text := runs.foldl (fun t (_, p, m) => t + turns p * p - (m / turns p) * turns p * p) (hi - lo)
      if text < best.1 then best := (text, runs)
  if best.2.isEmpty then return #[⟨lo, hi - lo, 1⟩]
  let mut out := #[]
  let mut cur := lo
  for (s, p, m) in best.2 do
    let k := turns p
    out := out ++ cutRange pcs h heads unroll target big cur s
    out := out.push ⟨s, k * p, m / k⟩
    cur := s + (m / k) * k * p
  return out ++ cutRange pcs h heads unroll target big cur hi

/-- Cut the run (`pcs`, the exit call's pc last) into regions (`cutRange`). -/
def cutRegions (pcs : Array UInt64) (unroll : Option Nat) (target big : Nat) : Array Region := Id.run do
  let len := pcs.size - 1
  let mut back : Std.HashMap UInt64 Nat := {}
  for t in [0:len] do
    let b := pcs[t + 1]!
    if b ≤ pcs[t]! then back := back.insert b (back.getD b 0 + 1)
  let mut at_ : Std.HashMap UInt64 Nat := {}
  let mut heads : Array (Array Nat) := #[]
  for t in [0:len + 1] do
    let x := pcs[t]!
    match at_[x]? with
    | some i => heads := heads.modify i (·.push t)
    | none =>
      if back.getD x 0 ≥ 2 then
        at_ := at_.insert x heads.size
        heads := heads.push #[t]
  return cutRange pcs (PathHash.build pcs) heads unroll target big 0 len

/-- The branch directions of `n` instructions from trace position `t`. -/
def dirsAt (c : DCache) (mem : RvLift.Run.PMem) (pcs : Array UInt64) (t n : Nat) : List Bool := Id.run do
  let mut ds : Array Bool := #[]
  for i in [t:t + n] do
    let pc := pcs[i]!
    if let some (.branch .., len) := c.decodeAt pc (mem.read32F pc).toUInt32 then
      ds := ds.push (pcs[i + 1]! != pc + len)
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

/-- Where the instances of a segment stop agreeing with the program they were lifted to: the
registers and bytes on which an instance's state disagrees with the program's constants, the store
records no carried range holds, and the input words with no source; with the abstract state before
that instance and the instances up to it. -/
structure Clash where
  regs : List Reg := []
  bytes : List Word := []
  carry : List (Word × SWidth) := []
  srcs : List Src := []
  at_ : AState
  insts : Array (Inst (Prog 64 × Nat))

/-- One step of the abstract state through `reps` instances of `L` from instance `k`: the state
after them and the instances, or the first instance that does not agree with `L` (`Clash`), or why
the instances cannot be expanded. -/
def tryReps (e : Elf) (pub : List (BitVec 8)) (g : Seg) (cfg : Cfg) (L : Lifted) :
    Nat → Nat → AState → Array (Inst (Prog 64 × Nat)) →
      Except String (Sum Clash (AState × Array (Inst (Prog 64 × Nat))))
  | 0, _, A, acc => .ok (.inr (A, acc))
  | r + 1, k, A, acc => do
    if A.pc != g.pc then throw s!"instance {k}: the abstract pc {A.pc.toHex} is not the region's {g.pc.toHex}"
    let badR := cfg.known.filterMap fun p => if A.reg p.1 == .const p.2 then none else some p.1
    -- `A.byteC` read off the stores' table (`byteC_map`)
    let M := recMap A.log
    let badB := L.fin.roms.toList.filter fun x =>
      (match M[x.toNat]? with | some v => v | none => A.imageC e x) != cfg.rom x
    let badC := if L.fin.flushed then (A.log.filter fun r => !cfg.carry.any (carries r)).map fun r => (r.a, r.w)
      else []
    let badS := g.srcs.filter fun x => (A.srcOf e x).isNone
    if !badR.isEmpty || !badB.isEmpty || !badC.isEmpty || !badS.isEmpty then
      return .inl { regs := badR, bytes := badB.eraseDups, carry := badC, srcs := badS, at_ := A, insts := acc }
    unless A.check e cfg L g.pc do throw s!"instance {k}: a store covers the region's code, or the code is not in a non-writable segment"
    let some ls := A.links e g.srcs | throw s!"instance {k}: an input word has no source"
    let some ps := A.pins L pub | throw s!"instance {k}: an output byte is not the public output's"
    let some A' := A.next L k | throw s!"instance {k}: a value of the final state is not known to the receiver"
    tryReps e pub g cfg L r (k + 1) A' (acc.push ⟨(L.prog, g.nport), ls, ps⟩)

/-- The first instruction of a region the lifter refuses, found by bisecting on the prefix that
lifts: its index, pc and decoding. `none` when every instruction lifts and the region's end does
not. -/
def firstRefusal (cfg : Cfg) (pc : Word) (n : Nat) (dirs : List Bool) : Option (Nat × Word × Option Instr) :=
  Id.run do
    let ok (k : Nat) : Bool := (liftN cfg k (St.start cfg pc) dirs).isSome
    if ok n then return none
    let mut lo := 0
    let mut hi := n
    for _ in [0:64] do
      if hi - lo ≤ 1 then break
      let mid := (lo + hi) / 2
      if ok mid then lo := mid else hi := mid
    match liftN cfg lo (St.start cfg pc) dirs with
    | some (σ, _) => return some (lo, σ.pc, (decodeWord (cfg.code σ.pc)).map (·.1))
    | none => return none

/-- What `segOf` gives for a region: its segment, lifted program, the abstract state after it, its instances. -/
abbrev Cut := Seg × Lifted × AState × Array (Inst (Prog 64 × Nat))

/-- The segment for a region whose first instance starts in abstract state `A` and machine state
`s`: every register and byte `A` knows is taken as a constant, except those on which a later
instance disagrees (`tryReps`), found by lifting again; an input word with no source in a later
instance is read through the port instead. Where no one program serves all `reps` instances the
segment is the longest prefix found that one does (`best`), and the caller plans the rest from the
state after it: the first turn of a loop writes the stores before the loop into the port, and the
later turns find them there. -/
partial def segOf (e : Elf) (c' : DCache) (pub : List (BitVec 8)) (A : AState) (s : IState)
    (pc : Word) (n reps : Nat) (dirs : List Bool) (k : Nat) (dReg : List Reg) (dByte : List Word)
    (cr : List (Word × SWidth)) (dSrc : List Src) (best : Option Cut) : Except String Cut := do
  let known := (List.finRange 32).filterMap fun r =>
    if r.val ≠ 0 && !dReg.contains r then match A.reg r with
      | .const v => some (r, v)
      | _ => none
    else none
  let rom (x : UInt64) : Bool := !dByte.contains x.toBitVec && (A.byteC e x.toBitVec).isSome
  -- the eight bytes that hold a byte: those the newest store of a whole word wrote, else its cell
  let word (x : UInt64) : UInt64 := match A.log.reverse.find? (·.covers x.toBitVec) with
    | some r => if r.w == .sd then UInt64.ofBitVec r.a else x &&& ~~~7
    | none => x &&& ~~~7
  let (w, _) ← walk e c' (fun r => known.any (·.1 == r)) rom word n s {}
  unless w.dirs.toList == dirs do throw s!"region {pc.toHex}: the walk's branch directions differ from the trace's"
  let g0 : Seg := { pc, n, dirs, reps, srcs := w.srcs.toList, known, drop := dByte }
  let refusal (cfg : Cfg) : String :=
    match firstRefusal cfg pc n dirs with
    | some (k, p, i) => s!"region {pc.toHex} ({n} instructions) does not lift: instruction {k} at {p.toHex}, {repr i}, is one the lifter does not take with these operands"
    | none => s!"region {pc.toHex} ({n} instructions) does not lift: every instruction lifts, the region's end does not (pending conditions or a store over its code)"
  -- without the port first: a region that lifts so is planned as before
  let lifted : Except String (Seg × Lifted) := match lift (segCfg e A g0) pc n dirs, cr.isEmpty && dSrc.isEmpty with
    | some L, true => pure (g0, L)
    | _, _ => do
      -- with the port: the carried ranges, their entry words as inputs, every input linkable
      let carry := ((A.log.map fun r => (r.a, r.w)) ++ cr).eraseDups
      let cfg0 := segCfg e A g0
      let extra := carry.filterMap fun (a, wd) =>
        if (List.range wd.bytes).all (fun i => (cfg0.rom (a + BitVec.ofNat 64 i)).isSome) then none else some (Src.mem a)
      let linked (xs : List Src) := xs.eraseDups.filter fun x => !dSrc.contains x && (A.srcOf e x).isSome
      let srcs := linked (g0.srcs ++ extra)
      let g1 : Seg := { g0 with srcs, carry, nport := 4 * n + 2 * carry.length + 64 }
      match lift (segCfg e A g1) pc n dirs with
      | none => throw (refusal (segCfg e A g1))
      | some L1 =>
        -- the free words are the port reads and the quotients; a region that never wrote its stores
        -- into the port (it divides, and forwards every load) carries none
        let nport := L1.fin.acc.size + L1.fin.b.quos.size
        let g2 : Seg := if L1.fin.flushed then { g1 with nport } else { g0 with srcs := linked g0.srcs, nport }
        match lift (segCfg e A g2) pc n dirs with
        | some L2 => pure (g2, L2)
        | none => throw s!"region {pc.toHex}: lifts with {g1.nport} free words but not with the {g2.nport} it uses"
  match lifted, best with
  | .error m, none => throw m
  | .error _, some b => return b
  | .ok (g, L), _ =>
    let L := L.flat
    match ← tryReps e pub g (segCfg e A g) L reps k A #[] with
    | .inr (A', insts) => return (g, L, A', insts)
    | .inl c =>
      let i := c.insts.size
      -- of two prefixes of one length the later one: it made more of its accesses through the port, so the
      -- instances after it find the stores there
      let best := if i > 0 && i ≥ (best.elim 0 fun b => b.1.reps) then some ({ g with reps := i }, L, c.at_, c.insts) else best
      -- what a clash says of memory was found with the registers taken as constants (a store through a
      -- constant pointer has an address to carry), so it is dropped when one of them no longer is
      if c.regs.isEmpty then
        segOf e c' pub A s pc n reps dirs k dReg (dByte ++ c.bytes) (cr ++ c.carry) (dSrc ++ c.srcs) best
      else segOf e c' pub A s pc n reps dirs k (dReg ++ c.regs) [] [] [] best

/-! ## The free words' values, for the prover -/

/-- An op's value on the registers in an array: `evalOp` (`evalOpA_eq`), each read in constant time. -/
def evalOpA (vs : Array Word) : Op 64 → Word
  | .add i j => vs.getD i 0 + vs.getD j 0
  | .addc i c => vs.getD i 0 + c
  | .lin c ts => ts.foldl (fun acc t => acc ^^^ t.2.eval (vs.getD t.1 0)) c
  | .andx i j k => (vs.getD i 0 &&& vs.getD j 0) ^^^ vs.getD k 0
  | .mul i j => vs.getD i 0 * vs.getD j 0
  | .mulhi i j => Dsig.Compiler.Arx.mulHigh (vs.getD i 0) (vs.getD j 0)
  | .copy i => vs.getD i 0
  | .sub i j => vs.getD i 0 - vs.getD j 0
  | .ltu i j => Dsig.Compiler.Arx.ltWord (vs.getD i 0) (vs.getD j 0)
  | .andc i c => vs.getD i 0 &&& c
  | .sar i k => (vs.getD i 0).sshiftRight k

theorem evalOpA_eq (vs : Array Word) (op : Op 64) : evalOpA vs op = Dsig.Compiler.Arx.evalOp vs.toList op := by
  have h (i : Nat) : vs.getD i 0 = vs.toList.getD i 0 := by
    simp [Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD]
  cases op <;> simp only [evalOpA, Dsig.Compiler.Arx.evalOp, Dsig.Compiler.Arx.linVal, h]

/-- The words of every instance's free inputs, its port reads and quotients: each instance's program run
on its links' values, a quotient computed when its operands are (`B.quos`), an
access reading its cell (the image's, `Elf.cell`, until an access writes it) as soon as its key is
computed and the accesses before it have written. A pinned output word that does not get its pinned
value is an error. -/
def freeWords (e : Elf) (segs : Array (Prog 64 × Nat × Array PA × Array Quo)) (groups : Array (List (Inst (Prog 64 × Nat)))) :
    Except String (Array (Array Word)) := do
  let mut cells : Std.HashMap Nat Word := {}
  let mut outs : Array (Array Word) := #[]
  let mut frees : Array (Array Word) := #[]
  for ((p, nl, acc, quos), xs) in segs.toList.zip groups.toList do
    let ops := p.ops.toArray
    for x in xs do
      let k := outs.size
      let mut vs : Array Word := (x.links.map fun | .const c => c | .out k q => (outs.getD k #[]).getD q 0).toArray
      vs := vs ++ Array.replicate (p.inputs - nl) (0 : Word)
      let mut j := 0
      let mut read := false
      for t in [0:ops.size + 1] do
        -- the accesses whose words are computed by now
        for _ in [0:2 * acc.size] do
          let some a := acc[j]? | break
          let key := vs.getD a.key 0
          if !read then
            if a.key ≥ vs.size then break
            vs := vs.set! a.rd (cells.getD key.toNat (e.cell key))
            read := true
          else
            if let some w := a.wr then
              if w ≥ vs.size then break
              cells := cells.insert key.toNat (vs.getD w 0)
            read := false
            j := j + 1
        for u in quos do
          if u.pos == t then
            let val : Sym → Word := fun | .const c => c | .reg r _ => vs.getD r 0 | _ => 0
            let d := val u.den
            vs := vs.set! u.q (if d == 0 then 0 else val u.num / d)
        if let some op := ops[t]? then vs := vs.push (evalOpA vs op)
      if j != acc.size then throw s!"instance {k}: port access {j} has no key or written word"
      let out := p.outputs.toArray.map fun r => vs.getD r 0
      for (q, v) in x.pins do
        if out.getD q 0 != v then throw s!"instance {k}: output {q} is {(out.getD q 0).toHex}, pinned to {v.toHex}"
      outs := outs.push out
      frees := frees.push (vs.extract nl p.inputs)
  return frees

/-- How a region's loads were answered: from the stores of the region or its input words, from
constant bytes only, and through the port. -/
structure Loads where
  fwd : Nat := 0
  image : Nat := 0
  port : Nat := 0

/-- Count a lifted region's loads by running the lifter over it once more. -/
def loadsOf (cfg : Cfg) (pc : Word) (n : Nat) (dirs : List Bool) : Loads := Id.run do
  let mut σ := St.start cfg pc
  let mut dirs := dirs
  let mut r : Loads := {}
  for _ in [0:n] do
    let a := regArr σ.regs
    σ := { σ with regs := fun r => a[r.val]! }
    let some (σ', dirs') := liftOne cfg σ dirs | return r
    if let some (.load op _ rs1 imm, _) := decodeWord (cfg.code σ.pc) then
      if σ'.acc.size - σ'.nflr > σ.acc.size - σ.nflr then r := { r with port := r.port + 1 }
      else match σ.rd rs1 with
        | .const x =>
          let a := x + imm.signExtend 64
          if σ'.roms.size > σ.roms.size && !σ'.log.any (·.overlaps a op.width.bytes) then r := { r with image := r.image + 1 }
          else r := { r with fwd := r.fwd + 1 }
        | _ => r := { r with image := r.image + 1 } -- `St.lookup`: a read-only table
    σ := σ'
    dirs := dirs'
  return r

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
  let mut summary : Array String := #[]
  let mut total := 0
  let mut nacc := 0
  let mut nfl := 0
  let mut nflr := 0
  let mut segs : Array Seg := #[]
  let mut groups : Array (List (Inst (Prog 64 × Nat))) := #[]
  let mut loads : Loads := {}
  let mut progs : Array (Prog 64 × Nat × Array PA × Array Quo) := #[]
  let mut nquo := 0
  for h : gi in [0:regions.size] do
    let rg := regions[gi]
    let pc := (pcs[rg.start]!).toBitVec
    let dirs := dirsAt cache s0.mem pcs rg.start rg.n
    let some st0 := states[gi]? | IO.eprintln "no state"; return 1
    let mut st := st0
    let mut left := rg.reps
    -- a region is one segment, or several in a row where its instances do not all agree
    while left > 0 do
      let (g, L, A', insts) ← match segOf elf cache pub A st pc rg.n left dirs k [] [] [] [] none with
        | .ok r => pure r
        | .error e => IO.eprintln e; return 1
      let ld := loadsOf (segCfg elf A g) pc rg.n dirs
      let p := L.prog
      let empty := p.inputs == 0 && p.ops.isEmpty && p.outputs.isEmpty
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
      summary := summary.push s!"seg {segs.size} pc {pc.toHex} {rg.n} instructions x {g.reps}: inputs {p.inputs} (memory {(g.srcs.filter fun | .mem _ => true | _ => false).length}), advice {p.adviceWords}, outputs {p.outputs.length} (conditions {L.fin.conds.size}), committed {p.inputs + p.adviceWords + p.outputs.length}{if empty then " (constant: nothing to prove)" else ""}; known {g.known.length} drop {g.drop.length}; chain {",".intercalate chain} ones {L.fin.conds.size} init {",".intercalate init}{if g.nport == 0 then "" else s!"; port: accesses {L.fin.acc.size} per instance ({L.fin.acc.size - L.fin.nflr} by instructions, {L.fin.nflr} records in {L.fin.nfl} flushes), carried ranges {g.carry.length}"}; loads: forwarded {ld.fwd}, image {ld.image}, port {ld.port}"
      total := total + rg.n * g.reps
      nacc := nacc + L.fin.acc.size * g.reps
      nfl := nfl + L.fin.nfl * g.reps
      loads := ⟨loads.fwd + ld.fwd * g.reps, loads.image + ld.image * g.reps, loads.port + ld.port * g.reps⟩
      nflr := nflr + L.fin.nflr * g.reps
      segs := segs.push g
      progs := progs.push (p, g.srcs.length, L.fin.acc, L.fin.b.quos)
      nquo := nquo + L.fin.b.quos.size * g.reps
      groups := groups.push insts.toList
      k := k + insts.size
      A := A'
      left := left - g.reps
      if left > 0 then
        for _ in [0:rg.n * g.reps] do st := stepI cache st
  let t4 ← IO.monoMsNow
  unless A.exits elf pub do IO.eprintln "the plan's final state is not the exit call with code 0 and the whole output"; return 1
  -- the receiver's computation from the ELF and the plan (`expandBy`, the segment tier's
  -- `Tier.expand`) gives, byte for byte, the expansion of the instances computed while cutting
  let some (Af, yss) := expandBy elf pub (AState.init elf) 0 segs.toList
    | IO.eprintln "the receiver's expansion fails on the plan"; return 1
  let t5 ← IO.monoMsNow
  let own := expansionFiles segs.toList groups.toList A
  let recv := expansionFiles segs.toList yss Af
  unless Af == A && own.1 == recv.1 && own.2.map (fun (f, b) => (f, b.data)) == recv.2.map (fun (f, b) => (f, b.data)) do
    IO.eprintln "the receiver's expansion disagrees with the emitter's instances"; return 1
  IO.FS.writeFile (outDir ++ "/plan.txt") (planText ⟨Sha256.hex (Sha256.hash bytes), pub, segs.toList⟩)
  writeExpansion outDir segs.toList yss Af
  if nacc + nquo > 0 then
    match freeWords elf progs groups with
    | .error m => IO.eprintln m; return 1
    | .ok fs => IO.FS.writeFile (outDir ++ "/free.txt") ("".intercalate (fs.toList.zipIdx.map fun (f, k) =>
        s!"free {k} {PlanFile.listStr (f.toList.map (·.toHex))}\n"))
  let t6 ← IO.monoMsNow
  for l in summary do IO.println l
  IO.println s!"run: {pcs.size} instructions with the exit call, {total} in {segs.size} segments and {k} instances; output {pub.length} bytes"
  IO.println s!"port: {nacc} accesses ({nacc - nflr} by instructions, {nflr} records in {nfl} flushes), {if total == 0 then 0 else nacc * 1000 / total} per 1000 instructions"
  IO.println s!"divisions: {nquo}"
  IO.println s!"loads: forwarded {loads.fwd}, image {loads.image}, port {loads.port}"
  IO.println s!"emitter ms: run {t1 - t0}, cut {t2 - t1}, states {t3 - t2}, segments {t4 - t3}, receiver's expand {t5 - t4}, compare and write {t6 - t5}"
  return 0

def main (args : List String) : IO UInt32 := do
  let usage := "usage: rv-arx whole PROGRAM.elf OUTDIR [--unroll K] [--target T]"
  let "whole" :: path :: outDir :: rest := args | IO.eprintln usage; return 2
  let rec opts : List String → Option Nat → Nat → Option (Option Nat × Nat)
    | [], u, t => some (u, t)
    | "--unroll" :: v :: r, _, t => v.toNat?.bind fun k => opts r (some k) t
    | "--target" :: v :: r, u, _ => v.toNat?.bind fun t => opts r u t
    | _, _, _ => none
  let some (u, t) := opts rest none 370 | IO.eprintln usage; return 2
  whole path outDir u t
