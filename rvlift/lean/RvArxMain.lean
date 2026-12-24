import RvLift
import RvLift.Arx.PlanFile
import RvLift.Arx.Free

/-!
`rv-arx whole PROGRAM.elf OUTDIR [--unroll K] [--target T] [--input FILE] [--no-port] [--forks N]`: run the guest on the private
input `FILE` (empty unless given) from its ELF's entry to its exit call, cut the run into segments (`cutRange`: runs of equal loop turns longer than 4,096
instructions become instances of the turn unrolled `K` times, or enough times to reach `T` instructions,
of a loop nest the loop that leaves the least program text; everything else joins into single instances),
lift each segment's region into an `Arx.Prog 64` (`RvLift.Arx.lift`, with every register and byte
the abstract state knows as a constant: `RvLift.Arx.segCfg`), and write `OUTDIR/seg<i>.arxp` and
`OUTDIR/plan.txt`, the plan the receiver reads (`RvLift.Arx.PlanFile`: the ELF's SHA-256 and per region
the fields of its `Seg`, or a read of the input; no instance, no byte of the input or the output), and the expansion the proof check reads
(`OUTDIR/insts.txt` and `OUTDIR/seg<i>.arxp`: per segment its program, per instance its links and pins).
The expansion written is the receiver's own computation (`RvLift.Arx.PlanFile.expandBy`, `Tier.expand` of
the segment tier), checked to agree byte for byte with the instances the emitter computed while cutting;
`rv-recv` writes the same files from the ELF and `plan.txt` alone. A `read` of the input
is a region of its own. With `--forks N` a forward branch whose two ways meet again after at most `N` steps each
is one step of a region (`forkTable`, `RvLift.Arx.liftFork`): the run is cut as if both ways were one path, the
program computes both and selects, and a branch the lifter cannot take so is left on the run's path. The plan is of the run's control path: another input whose run takes the same
path has the same plan, and `rv-wit` computes its free words. It checks that the run
ends at the exit call with code `0` (`RvLift.Arx.AState.exits`), which is what
`RvLift.Arx.plan_sound` and `RvLift.Arx.whole_received` need.
-/

open RvLift RvLift.Isa RvLift.Arx RvLift.Run
open Dsig.Compiler.Arx (Op Prog encode)
open Dsig.Compiler.SlabPlan (AVal Inst Tier)
open RvLift.Arx.PlanFile (planText expandBy expansionFiles writeExpansion)

/-! ## Forks -/

/-- The branches taken with both arms, by pc. -/
abbrev Forks := Std.HashMap UInt64 Fork

def instrAt (c : DCache) (mem : RvLift.Run.PMem) (pc : UInt64) : Option (Instr × UInt64) :=
  c.decodeAt pc (mem.read32F pc).toUInt32

/-- The pcs of the steps from `pc` that go one way whatever the machine holds, `most + 1` at most: straight on,
through forward jumps, and over a branch the table has as a fork (`T`: with the pc where its arms meet). -/
def oneWay (c : DCache) (mem : RvLift.Run.PMem) (T : Std.HashMap UInt64 (Fork × UInt64)) (most : Nat) (pc : UInt64) :
    Array UInt64 := Id.run do
  let mut out := #[]
  let mut pc := pc
  for _ in [0:most + 1] do
    out := out.push pc
    let some (i, len) := instrAt c mem pc | return out
    match i with
    | .branch .. => match T[pc]? with
      | some (_, j) => pc := j
      | none => return out
    | .jal rd imm =>
      let t := pc + UInt64.ofBitVec (imm.signExtend 64)
      if rd == 0 && pc < t then pc := t else return out
    | .jalr .. | .ecall | .ebreak => return out
    | _ => pc := pc + len
  return out

/-- Every forward branch whose two ways meet within `most` steps, except those in `off`. Built from the last
address down, so a branch inside an arm is known when the arm is walked. -/
def forkTable (c : DCache) (mem : RvLift.Run.PMem) (most : Nat) (off : Std.HashSet UInt64) : Forks := Id.run do
  let mut T : Std.HashMap UInt64 (Fork × UInt64) := {}
  if most == 0 then return {}
  for k in [0:c.arr.size] do
    let pc := c.base + 2 * (c.arr.size - 1 - k).toUInt64
    if off.contains pc then continue
    let some (.branch _ _ _ imm, len) := instrAt c mem pc | continue
    let t := pc + UInt64.ofBitVec (imm.signExtend 64)
    unless pc < t do continue
    let a := oneWay c mem T most (pc + len)
    let b := oneWay c mem T most t
    let some i := a.findIdx? b.contains | continue
    let j := (b.findIdx? (· == a[i]!)).getD 0
    T := T.insert pc (⟨pc.toBitVec, i, j⟩, a[i]!)
  return T.fold (fun m pc x => m.insert pc x.1) {}

/-- One step of the machine as a region counts it, an instruction or a fork with the arm the machine takes, and
how many instructions that was. -/
partial def stepF (c : DCache) (fs : Forks) (s : IState) : IState × Nat := Id.run do
  let s' := stepI c s
  let some k := fs[s.pc]? | return (s', 1)
  let some (_, len) := c.decodeAt s.pc (fetchI s) | return (s', 1)
  let mut s' := s'
  let mut n := 1
  for _ in [0:if s'.pc == s.pc + len then k.fall else k.taken] do
    let (t, m) := stepF c fs s'
    s' := t
    n := n + m
  return (s', n)

/-- Why a region is refused, and the fork to leave out when that may help. -/
structure Refusal where
  msg : String
  fork : Option UInt64 := none
  deriving Inhabited

def refuse {α : Type} (msg : String) : Except Refusal α := .error { msg }

structure Walk where
  srcs : Array Src := #[]
  written : Array Reg := #[]
  stored : Std.HashSet UInt64 := {}
  dirs : Array Bool := #[]

/-- What a region's walk knows: the registers and bytes that are constants, and the eight bytes that hold a byte
(`word`). -/
structure WalkEnv where
  c : DCache
  known : Reg → Bool
  rom : UInt64 → Bool
  word : UInt64 → UInt64
  forks : Forks

def Walk.reads (w : Walk) (v : WalkEnv) (r : Reg) : Walk :=
  if r != 0 && !v.known r && !w.written.contains r && !w.srcs.contains (.reg r) then { w with srcs := w.srcs.push (.reg r) } else w

def Walk.loads (w : Walk) (v : WalkEnv) (x : UInt64) : Walk :=
  if !w.stored.contains x && !w.srcs.any (fun | .mem m => (x.toBitVec - m).toNat < 8 | _ => false) then
    { w with srcs := w.srcs.push (.mem (v.word x).toBitVec) }
  else w

/-- Take one step from `s`, collecting the region's inputs and branch directions: registers
that are not `known` read before the region writes them, and for each load that reads a byte the
region has not stored, unless every byte it reads is one of the constant bytes `rom`, the eight bytes
that hold it (`word` of its first such byte's address, and of each further one that word leaves out). A fork is
walked down both arms, the machine set on each, and what one arm writes and the other does not is an input as well:
where the arms meet the other's value is what was there. -/
partial def walkStep (v : WalkEnv) (s : IState) (w : Walk) : Except Refusal (Walk × IState) := do
  unless s.status == .running do refuse s!"the machine stopped before the region's end at {s.pc}"
  let some (i, len) := decodeWord (instrBits s) | refuse s!"no instruction at {s.pc}"
  let len : UInt64 := ⟨len⟩
  let mut w := (instrReads i).foldl (·.reads v) w
  if let .branch _ _ _ imm := i then
    if let some k := v.forks[s.pc]? then
      let arm (n : Nat) (pc : UInt64) (w : Walk) : Except Refusal Walk := do
        let mut s := { s with pc }
        let mut w := w
        for _ in [0:n] do
          let (w', s') ← walkStep v s w
          w := w'
          s := s'
        unless s.status == .running do refuse s!"an arm stops at {s.pc}"
        return w
      let both : Except Refusal Walk := do
        let w1 ← arm k.fall (s.pc + len) w
        let w2 ← arm k.taken (s.pc + UInt64.ofBitVec (imm.signExtend 64)) { w with srcs := w1.srcs }
        let mut u := { w with srcs := w2.srcs }
        for r in w1.written ++ w2.written do
          unless w1.written.contains r && w2.written.contains r do u := u.reads v r
        let once := (w1.stored.toArray.filter (!w2.stored.contains ·)) ++ w2.stored.toArray.filter (!w1.stored.contains ·)
        for x in once.qsort (· < ·) do
          unless v.rom x do u := u.loads v x
        return { u with written := w2.written.foldl (fun a r => if a.contains r then a else a.push r) w1.written
                        stored := w2.stored.fold (·.insert ·) w1.stored }
      match both with
      | .ok u => return (u, (stepF v.c v.forks s).1)
      | .error e => throw { msg := s!"the fork at {s.pc.toBitVec.toHex}: {e.msg}", fork := some s.pc }
  match i with
  | .load op _ rs1 imm =>
    let a := s.reg rs1 + UInt64.ofBitVec (imm.signExtend 64)
    let bytes := (List.range op.width.bytes).map fun k => a + k.toUInt64
    if !bytes.all v.rom then w := bytes.foldl (·.loads v) w
  | .store sw rs1 _ imm =>
    let a := s.reg rs1 + UInt64.ofBitVec (imm.signExtend 64)
    for k in List.range sw.bytes do w := { w with stored := w.stored.insert (a + k.toUInt64) }
  | .ecall =>
    if s.regs[17] == 64 then
      for k in List.range s.regs[12].toNat do
        let x := s.regs[11] + k.toUInt64
        if !v.rom x then w := w.loads v x
  | _ => pure ()
  if let some d := (sem i).writeReg then
    unless w.written.contains d do w := { w with written := w.written.push d }
  let s' := stepI v.c s
  if let .branch .. := i then w := { w with dirs := w.dirs.push (s'.pc != s.pc + len) }
  return (w, s')
where
  instrBits (s : IState) : BitVec 32 := (fetchI s).toBitVec

/-- `n` steps of `walkStep`. -/
def walk (v : WalkEnv) (n : Nat) (s : IState) : Except Refusal (Walk × IState) := do
  let mut w : Walk := {}
  let mut s := s
  for _ in [0:n] do
    let (w', s') ← walkStep v s w
    w := w'
    s := s'
  return (w, s)

/-- The registers an op reads. -/
def readsOf : Op 64 → List Nat
  | .add i j | .mul i j | .mulhi i j | .sub i j | .ltu i j => [i, j]
  | .addc i _ | .copy i | .andc i _ | .sar i _ => [i]
  | .lin _ ts => ts.map (·.1)
  | .andx i j k => [i, j, k]

/-- The inputs of a lifted region that it does something with: read by an op, checked, stored, written out or
accessed. An input that only stands in the registers at the end is none of these: without it they are as they were. -/
def usedSrcs (g : Seg) (L : Lifted) : List Src := Id.run do
  let mut u : Array Bool := Array.replicate (L.cfg.srcs.length + L.cfg.nport) false
  let touch (u : Array Bool) (i : Nat) : Array Bool := u.setIfInBounds i true
  for op in L.prog.ops do for i in readsOf op do u := touch u i
  for i in L.fin.conds do u := touch u i
  for y in L.fin.log.map (·.y) ++ L.fin.out.toList do if let .reg i _ := y then u := touch u i
  for x in L.fin.acc do for i in x.key :: x.wr.toList do u := touch u i
  return g.srcs.zipIdx.filterMap fun (x, i) => if u.getD i true then some x else none

/-! ## The whole run -/

/-- The pcs of every step the run makes (`stepF`) before its exit call, then the exit call's pc, how many instructions they are,
the trace positions of its reads of the input with their eight-byte words, and the state at the exit call. -/
def traceRun (c : DCache) (fs : Forks) (s0 : IState) (fuel : Nat) : Except String (Array UInt64 × Array (Nat × Nat) × IState × Nat) := Id.run do
  let mut s := s0
  let mut pcs : Array UInt64 := #[]
  let mut reads : Array (Nat × Nat) := #[]
  let mut count := 1
  for _ in [0:fuel] do
    if s.status != .running then return .error s!"the run stopped at {s.pc} without the exit call"
    if (c.decodeAt s.pc (fetchI s)).map (·.1) == some .ecall && s.regs[17] == 93 then
      return .ok (pcs.push s.pc, reads, s, count)
    if (c.decodeAt s.pc (fetchI s)).map (·.1) == some .ecall && s.regs[17] == 63 then
      let n := s.regs[12].toNat
      if n % 8 != 0 then return .error s!"the read at {s.pc} asks for {n} bytes, not whole words"
      if s.input.length < n then return .error s!"the read at {s.pc} asks for {n} bytes and the input has {s.input.length} left"
      reads := reads.push (pcs.size, n / 8)
    pcs := pcs.push s.pc
    let (s', n) := stepF c fs s
    s := s'
    count := count + n
  return .error "fuel exhausted"

/-- A region of the run: `reps` instances in a row, each `n` instructions, from trace position `start`. -/
structure Region where
  start : Nat
  n : Nat
  reps : Nat
  /-- The words of the input the region's one instruction reads. -/
  read : Option Nat := none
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
  if best.2.isEmpty then return #[{ start := lo, n := hi - lo, reps := 1 }]
  let mut out := #[]
  let mut cur := lo
  for (s, p, m) in best.2 do
    let k := turns p
    out := out ++ cutRange pcs h heads unroll target big cur s
    out := out.push { start := s, n := k * p, reps := m / k }
    cur := s + (m / k) * k * p
  return out ++ cutRange pcs h heads unroll target big cur hi

/-- Cut the run (`pcs`, the exit call's pc last) into regions: each read alone, the rest by `cutRange`. -/
def cutRegions (pcs : Array UInt64) (reads : Array (Nat × Nat)) (unroll : Option Nat) (target big : Nat) : Array Region := Id.run do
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
  let h := PathHash.build pcs
  let mut out := #[]
  let mut lo := 0
  for (t, m) in reads do
    out := out ++ cutRange pcs h heads unroll target big lo t
    out := out.push { start := t, n := 1, reps := 1, read := some m }
    lo := t + 1
  return out ++ cutRange pcs h heads unroll target big lo len

/-- The branch directions of `n` steps from trace position `t`. -/
def dirsAt (c : DCache) (fs : Forks) (mem : RvLift.Run.PMem) (pcs : Array UInt64) (t n : Nat) : List Bool := Id.run do
  let mut ds : Array Bool := #[]
  for i in [t:t + n] do
    let pc := pcs[i]!
    if fs.contains pc then continue
    if let some (.branch .., len) := c.decodeAt pc (mem.read32F pc).toUInt32 then
      ds := ds.push (pcs[i + 1]! != pc + len)
  return ds.toList

/-- The state at each of the (increasing) trace positions `ts`. -/
def statesAt (c : DCache) (fs : Forks) (s0 : IState) (ts : Array Nat) : Array IState := Id.run do
  let mut s := s0
  let mut t := 0
  let mut out := #[]
  for target in ts do
    while t < target do
      s := (stepF c fs s).1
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
def tryReps (e : Elf) (g : Seg) (cfg : Cfg) (L : Lifted) :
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
    let some A' := A.next L k | throw s!"instance {k}: a value of the final state is not known to the receiver"
    tryReps e g cfg L r (k + 1) A' (acc.push ⟨(L.prog, g.nport), ls, AState.pins L⟩)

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
later turns find them there. Without `port` no access goes through it: a region whose instances differ in an
address is as many segments. That is the plan of a program whose addresses are all constants, whose stack stays
known. -/
partial def segOf (e : Elf) (c' : DCache) (fs : Forks) (A : AState) (s : IState)
    (pc : Word) (n reps : Nat) (dirs : List Bool) (k : Nat) (dReg : List Reg) (dByte : List Word)
    (cr : List (Word × SWidth)) (dSrc : List Src) (best : Option Cut) (port : Bool) : Except Refusal Cut := do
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
  let (w, _) ← walk ⟨c', fun r => known.any (·.1 == r), rom, word, fs⟩ n s
  unless w.dirs.toList == dirs do refuse s!"region {pc.toHex}: the walk's branch directions differ from the trace's"
  let forks := (fs.toList.map (·.2)).mergeSort (·.pc.toNat ≤ ·.pc.toNat)
  let g0 : Seg := { pc, n, dirs, reps, srcs := w.srcs.toList, known, drop := dByte, forks }
  let refusal (cfg : Cfg) : Refusal :=
    match firstRefusal cfg pc n dirs with
    | some (k, p, i) => { fork := if fs.contains (UInt64.ofBitVec p) then some (UInt64.ofBitVec p) else none, msg := s!"region {pc.toHex} ({n} instructions) does not lift: instruction {k} at {p.toHex}, {repr i}, is one the lifter does not take with these operands" }
    | none => { msg := s!"region {pc.toHex} ({n} instructions) does not lift: every instruction lifts, the region's end does not (pending conditions or a store over its code)" }
  -- without the port first: a region that lifts so is planned as before
  let lifted : Except Refusal (Seg × Lifted) := match lift (segCfg e A g0) pc n dirs, cr.isEmpty && dSrc.isEmpty with
    | some L, true => pure (g0, L)
    | _, _ => do
      unless port do throw (refusal (segCfg e A g0))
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
        | none => refuse s!"region {pc.toHex}: lifts with {g1.nport} free words but not with the {g2.nport} it uses"
  match lifted, best with
  | .error m, none => throw m
  | .error _, some b => return b
  | .ok (g, L), _ =>
    -- an arm's input that the other arm did not need, or that a known condition left out
    let g' := { g with srcs := usedSrcs g L }
    let (g, L) := if forks.isEmpty || g'.srcs.length == g.srcs.length then (g, L)
      else match lift (segCfg e A g') pc n dirs with
        | some L' => (g', L')
        | none => (g, L)
    -- only the forks the region's own code has
    let own := g.forks.filter fun k => L.fin.pcs.contains k.pc
    let g := { g with forks := own }
    let some L := lift (segCfg e A g) pc n dirs | refuse s!"region {pc.toHex}: lifts with every fork but not with its own"
    let L := L.flat
    match ← (tryReps e g (segCfg e A g) L reps k A #[]).mapError ({ msg := · }) with
    | .inr (A', insts) => return (g, L, A', insts)
    | .inl c =>
      let i := c.insts.size
      -- of two prefixes of one length the later one: it made more of its accesses through the port, so the
      -- instances after it find the stores there
      let best := if i > 0 && i ≥ (best.elim 0 fun b => b.1.reps) then some ({ g with reps := i }, L, c.at_, c.insts) else best
      -- what a clash says of memory was found with the registers taken as constants (a store through a
      -- constant pointer has an address to carry), so it is dropped when one of them no longer is
      if c.regs.isEmpty then
        segOf e c' fs A s pc n reps dirs k dReg (dByte ++ c.bytes) (cr ++ c.carry) (dSrc ++ c.srcs) best port
      else segOf e c' fs A s pc n reps dirs k (dReg ++ c.regs) [] [] [] best port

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
    let some (σ', dirs') := liftStep cfg forkDepth σ dirs | return r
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

/-- Plan the run with the forks `fs`, or name one to leave out. -/
def wholeWith (outDir : String) (bytes : ByteArray) (elf : Elf) (input : ByteArray) (unroll : Option Nat) (target : Nat)
    (port : Bool) (cache : DCache) (s0 : IState) (fs : Forks) : IO (Sum UInt64 UInt32) := do
  let t0 ← IO.monoMsNow
  let (pcs, reads, sEnd, count) ← match traceRun cache fs s0 10_000_000_000 with
    | .ok r => pure r
    | .error e => IO.eprintln e; return .inr 1
  unless sEnd.regs[10] == 0 do IO.eprintln s!"the run exits with code {sEnd.regs[10]}"; return .inr 1
  let t1 ← IO.monoMsNow
  let regions := cutRegions pcs reads unroll target 4096
  let t2 ← IO.monoMsNow
  let states := statesAt cache fs s0 (regions.map (·.start))
  let t3 ← IO.monoMsNow
  IO.FS.createDirAll outDir
  let mut A := AState.init elf
  let mut k := 0
  let mut summary : Array String := #[]
  let mut total := 0
  let mut nacc := 0
  let mut nfl := 0
  let mut nflr := 0
  let mut plan : Array Piece := #[]
  let mut groups : Array (List (Inst (Prog 64 × Nat))) := #[]
  let mut loads : Loads := {}
  let mut nquo := 0
  for h : gi in [0:regions.size] do
    let rg := regions[gi]
    let pc := (pcs[rg.start]!).toBitVec
    if let some m := rg.read then
      let some (A', xs) := readNext elf A k m
        | IO.eprintln s!"the read at {pc.toHex}: its buffer or its count is not a constant of the plan"; return .inr 1
      summary := summary.push s!"read {plan.size} pc {pc.toHex}: {m} words of the private input"
      plan := plan.push (.read m)
      groups := groups.push xs
      total := total + 1
      k := k + xs.length
      A := A'
      continue
    let dirs := dirsAt cache fs s0.mem pcs rg.start rg.n
    let some st0 := states[gi]? | IO.eprintln "no state"; return .inr 1
    let mut st := st0
    let mut left := rg.reps
    -- a region is one segment, or several in a row where its instances do not all agree
    while left > 0 do
      let (g, L, A', insts) ← match segOf elf cache fs A st pc rg.n left dirs k [] [] [] [] none port with
        | .ok r => pure r
        | .error e =>
          IO.eprintln e.msg
          return match e.fork with
            | some k => .inl k
            | none => .inr 1
      let ld := loadsOf (segCfg elf A g) pc rg.n dirs
      let p := L.prog
      let empty := p.inputs == 0 && p.ops.isEmpty && p.outputs.isEmpty
      summary := summary.push s!"seg {plan.size} pc {pc.toHex} {rg.n} instructions x {g.reps}: inputs {p.inputs} (memory {(g.srcs.filter fun | .mem _ => true | _ => false).length}), advice {p.adviceWords}, outputs {p.outputs.length} (conditions {L.fin.conds.size}), committed {p.inputs + p.adviceWords + p.outputs.length}{if empty then " (constant: nothing to prove)" else ""}; known {g.known.length} drop {g.drop.length}{if g.nport == 0 then "" else s!"; port: accesses {L.fin.acc.size} per instance ({L.fin.acc.size - L.fin.nflr} by instructions, {L.fin.nflr} records in {L.fin.nfl} flushes), carried ranges {g.carry.length}"}; loads: forwarded {ld.fwd}, image {ld.image}, port {ld.port}"
      total := total + rg.n * g.reps
      nacc := nacc + L.fin.acc.size * g.reps
      nfl := nfl + L.fin.nfl * g.reps
      loads := ⟨loads.fwd + ld.fwd * g.reps, loads.image + ld.image * g.reps, loads.port + ld.port * g.reps⟩
      nflr := nflr + L.fin.nflr * g.reps
      plan := plan.push (.seg g)
      nquo := nquo + L.fin.b.quos.size * g.reps
      groups := groups.push insts.toList
      k := k + insts.size
      A := A'
      left := left - g.reps
      if left > 0 then
        for _ in [0:rg.n * g.reps] do st := (stepF cache fs st).1
  let t4 ← IO.monoMsNow
  unless A.exits elf do IO.eprintln "the plan's final state is not the exit call with code 0"; return .inr 1
  -- the receiver's computation from the ELF and the plan (`expandBy`, the segment tier's
  -- `Tier.expand`) gives, byte for byte, the expansion of the instances computed while cutting
  let some (Af, yss) := expandBy elf (AState.init elf) 0 plan.toList
    | IO.eprintln "the receiver's expansion fails on the plan"; return .inr 1
  let t5 ← IO.monoMsNow
  let own := expansionFiles plan.toList groups.toList A
  let recv := expansionFiles plan.toList yss Af
  unless Af == A && own.1 == recv.1 && own.2.map (fun (f, b) => (f, b.data)) == recv.2.map (fun (f, b) => (f, b.data)) do
    IO.eprintln "the receiver's expansion disagrees with the emitter's instances"; return .inr 1
  IO.FS.writeFile (outDir ++ "/plan.txt") (planText ⟨Sha256.hex (Sha256.hash bytes), plan.toList⟩)
  writeExpansion outDir plan.toList yss Af
  -- the plan's free words on this input give the run's own output
  match freeWords elf plan.toList input with
  | .error m => IO.eprintln m; return .inr 1
  | .ok f => unless f.out.data == sEnd.output do IO.eprintln "the plan's words do not write the run's output"; return .inr 1
  let t6 ← IO.monoMsNow
  for l in summary do IO.println l
  IO.println s!"run: {count} instructions with the exit call, {pcs.size} steps, {total} in {plan.size} regions and {k} instances; input {8 * reads.foldl (· + ·.2) 0} bytes, output {sEnd.output.size} bytes"
  IO.println s!"port: {nacc} accesses ({nacc - nflr} by instructions, {nflr} records in {nfl} flushes), {nacc * 1000 / count} per 1000 instructions"
  IO.println s!"divisions: {nquo}"
  let used := (plan.toList.flatMap fun | .seg g => g.forks.map (·.pc) | .read _ => []).eraseDups
  IO.println s!"forks: {used.length} branches with both arms, taken {pcs.foldl (fun n p => if fs.contains p then n + 1 else n) 0} times"
  IO.println s!"loads: forwarded {loads.fwd}, image {loads.image}, port {loads.port}"
  IO.println s!"emitter ms: run {t1 - t0}, cut {t2 - t1}, states {t3 - t2}, segments {t4 - t3}, receiver's expand {t5 - t4}, free words, compare and write {t6 - t5}"
  return .inr 0

/-- Plan the run, leaving out one by one the forks the lifter refuses. -/
def whole (path outDir : String) (unroll : Option Nat) (target : Nat) (input : Option String) (port : Bool) (most : Nat) :
    IO UInt32 := do
  let bytes ← IO.FS.readBinFile path
  let elf ← match Elf.parse bytes with
    | .ok e => pure e
    | .error e => IO.eprintln s!"{path}: {e}"; return 2
  let input ← match input with
    | some f => IO.FS.readBinFile f
    | none => pure .empty
  let s0 := elf.initI input.toList
  let cache := elf.codeCache s0.mem
  let mut off : Std.HashSet UInt64 := {}
  repeat
    match ← wholeWith outDir bytes elf input unroll target port cache s0 (forkTable cache s0.mem most off) with
    | .inr code => return code
    | .inl k =>
      if off.contains k then return 1
      off := off.insert k
  return 1

def main (args : List String) : IO UInt32 := do
  let usage := "usage: rv-arx whole PROGRAM.elf OUTDIR [--unroll K] [--target T] [--input FILE] [--no-port] [--forks N]"
  let "whole" :: path :: outDir :: rest := args | IO.eprintln usage; return 2
  let rec opts : List String → Option Nat → Nat → Option String → Bool → Nat → Option (Option Nat × Nat × Option String × Bool × Nat)
    | [], u, t, i, p, k => some (u, t, i, p, k)
    | "--unroll" :: v :: r, _, t, i, p, k => v.toNat?.bind fun u => opts r (some u) t i p k
    | "--target" :: v :: r, u, _, i, p, k => v.toNat?.bind fun t => opts r u t i p k
    | "--input" :: f :: r, u, t, _, p, k => opts r u t (some f) p k
    | "--no-port" :: r, u, t, i, _, k => opts r u t i false k
    | "--forks" :: v :: r, u, t, i, p, _ => v.toNat?.bind fun k => opts r u t i p k
    | _, _, _, _, _, _ => none
  let some (u, t, i, p, k) := opts rest none 370 none true 0 | IO.eprintln usage; return 2
  whole path outDir u t i p k
