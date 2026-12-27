-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.TrjittBatch.Lower
import SolanaLift.Cfg.Book
import SolanaLift.Cfg.Fallback

/-!
Produce a registered circuit for a public control and address schedule.
Reusing it for other account contents requires exactly the same key.
The public syscall tape is an input, subject to the handler check in
SolanaLift.TrjittBatch.Sound. The optimized machine supplies witnesses,
and we cross-check all live register values after every packed op.
-/
namespace SolanaLift.TrjittBatch.Emit
open Trjitt Trjitt.Ir Trjitt.Sbpf Trjitt.Backend SolanaLift.Path.RunDump
open Dsig.Compiler.SlabCircuit Cfg
set_option autoImplicit false

def windows (plan : MachPlan) : Std.HashMap Nat (Nat × List WindowGuardPlan) := Id.run do
  let mut out : Std.HashMap Nat (Nat × List WindowGuardPlan) := {}
  for b in plan.blocks do
    for s in b.slices do
      let gs := match s.kind with
        | .plain => []
        | .guarded1 g => [g]
        | .guarded2 g h => [g,h]
      out := Std.HashMap.insert out s.startPc.toNat (s.endPc.toNat,gs)
  return out

def fetch (im : LoadedElf) (pc n : Nat) : M Unit := do
  for j in [pc:pc+n] do
    if (← get).fetched.contains j then continue
    let i ← lit j.toUInt64
    let w ← lit (readU64LE im.text (8*j))
    modify fun s => {s with text := s.text.push #[0,i,w], fetched := s.fetched.insert j}

def pushFrame (p : PackedIrProg) : M Unit := do
  let frame ← #[6,7,8,9,10].mapM fun (r : Reg) => reg r
  modify fun s => {s with saved := frame :: s.saved}
  put 10 (← add (← reg 10) (← lit (callFrameBump p.version p.cfg)))

def popFrame : M Unit := do
  if let f::fs := (← get).saved then
    for j in [:5] do put (6+j).toUInt8 f[j]!
    modify fun s => {s with saved := fs}

/-- Lower all 19 `MacroKind`s dynamically with zero operand freezing.
When a conditional macro has branch-dependent CU cost (`ct != ca`), only
its 1-bit path predicate is pinned, matching the fixed-CU path key. -/
def macroGates (ir : PackedIrProg) (vm : VmState) (kind : MacroKind)
    (ct ca : UInt8) (r0 r1 r2 r3 : Reg) (arg0 arg1 : UInt32) : M Unit := do
  match kind with
  | .rot64Imm =>
    let s := ((64 - arg0.toNat % 64) % 64).toUInt8
    put r0 (← linear (.shift (← reg r1) (.rotr64 s)))
  | .rot32Imm =>
    let s := ((32 - arg0.toNat % 32) % 32).toUInt8
    let lo ← mask (← reg r1) 32
    put r0 (← linear (.shift lo (.rotr32 s)))
  | .csel64 =>
    let cond := jmpCondOfU8 (arg0 &&& 0xFF).toUInt8
    let isImmCmp := ((arg0 >>> 8) &&& 1) == 1
    let cmpRhsReg := ((arg0 >>> 16) &&& 0xFF).toUInt8
    let rhs ← if isImmCmp then lit (sext32To64 (.ofUInt32 arg1)) else reg cmpRhsReg
    let t ← test false cond (← reg r1) rhs
    let a ← reg r2
    let b ← reg r3
    let taken := (← val t) == 1
    if ct != ca then
      eq t (if taken then 0 else 20)
      put r0 (if taken then a else b)
    else
      put r0 (← selectWire t a b)
  | .boolCset64 =>
    let cond := jmpCondOfU8 (arg0 &&& 0xFF).toUInt8
    let isImmCmp := ((arg0 >>> 8) &&& 1) == 1
    let invert := ((arg0 >>> 16) &&& 1) == 1
    let rhs ← if isImmCmp then lit (sext32To64 (.ofUInt32 arg1)) else reg r2
    let t ← test false cond (← reg r1) rhs
    if ct != ca then eq t (if (← val t) == 1 then 0 else 20)
    let res ← if invert then sub 0 t true else pure t
    put r0 res
  | .satSub64 =>
    let a ← reg r1
    let b ← reg r2
    let lt ← ltWire a b
    let ge ← sub 0 lt true
    if ct != ca then eq ge (if (← val ge) == 1 then 0 else 20)
    let diff ← sub a b
    put r0 (← selectWire ge diff 20)
  | .uMin64 =>
    let a ← reg r1
    let b ← reg r2
    let lt ← ltWire a b
    if ct != ca then eq lt (if (← val lt) == 1 then 0 else 20)
    put r0 (← selectWire lt a b)
  | .uMax64 =>
    let a ← reg r1
    let b ← reg r2
    let gt ← ltWire b a
    if ct != ca then eq gt (if (← val gt) == 1 then 0 else 20)
    put r0 (← selectWire gt a b)
  | .leaImm64 => put r0 (← add (← reg r1) (← lit (sext32To64 (.ofUInt32 arg0))))
  | .zextShift64 => put r0 (← mask (← reg r1) (if arg0 == 8 then 8 else if arg0 == 16 then 16 else 32))
  | .sextShift64 => put r0 (← signExtend (← reg r1) arg0.toNat)
  | .ubfx64 =>
    let t ← linear (.shift (← reg r1) (.srl (arg0.toNat % 64).toUInt8))
    let m : UInt64 := (1 <<< (arg1.toNat % 64).toUInt64) - 1
    put r0 (← gate (.word t) (.const m.toBitVec))
  | .shiftAdd64 =>
    let s ← linear (.shift (← reg r2) (.sll (arg0.toNat % 64).toUInt8))
    put r0 (← add (← reg r1) s)
  | .u128Add =>
    let aLo ← reg r0
    let aHi ← reg r1
    let bLo ← reg r2
    let bHi ← reg r3
    let newLo ← add aLo bLo
    let carry ← ltWire newLo bLo
    if ct != ca then eq carry (if (← val carry) == 1 then 0 else 20)
    let newHi ← add (← add aHi bHi) carry
    put r0 newLo
    put r1 newHi
  | .u128Sub =>
    let aLo ← reg r0
    let aHi ← reg r1
    let bLo ← reg r2
    let bHi ← reg r3
    let borrow ← ltWire aLo bLo
    if ct != ca then eq borrow (if (← val borrow) == 1 then 0 else 20)
    let newLo ← sub aLo bLo
    let newHi ← sub (← sub aHi bHi) borrow
    put r0 newLo
    put r1 newHi
  | .constUdiv64 =>
    let isMod := (arg0 &&& 1) == 1
    let zextImm := ((arg0 >>> 1) &&& 1) == 1
    let dv : UInt64 := if zextImm then arg1.toUInt64 else sext32To64 (.ofUInt32 arg1)
    let d ← lit dv
    let (q, r) ← div64 (← reg r0) d
    put r0 (if isMod then r else q)
  | .constUdiv32 =>
    let isMod := (arg0 &&& 1) == 1
    let a ← mask (← reg r0) 32
    let d ← lit arg1.toUInt64
    let (q, r) ← div64 a d
    put r0 (if isMod then r else q)
  | .winLoadPair64 =>
    let .fastWinLoad _ .b8 _ base off _ := ir.getSlot (vm.pc+1) | throw "load pair tail"
    let a ← load vm.mem base (off.toInt-8) .b8
    let b ← load vm.mem base off.toInt .b8
    put r1 a
    put r2 b
  | .winStorePair64 =>
    let .fastWinStoreReg _ .b8 base _ off _ := ir.getSlot (vm.pc+1) | throw "store pair tail"
    store base (off.toInt-8) .b8 (← reg r1)
    store base off.toInt .b8 (← reg r2)
  | .pubkeyEqBranch =>
    let .fastWinLoad _ .b8 _ a oa _ := ir.getSlot (vm.pc+3) | throw "pubkey lhs"
    let .fastWinLoad _ .b8 _ b ob _ := ir.getSlot (vm.pc+1) | throw "pubkey rhs"
    for j in [:4] do
      let x ← load vm.mem a (oa.toInt - 8 + 8*j) .b8
      let y ← load vm.mem b (ob.toInt + 8*j) .b8
      branch false .eq x y

def lower (ir : PackedIrProg) (op : IrOpView) (vm : VmState) : M Unit := do
  let v := ir.version
  let imm (x : Int32) := lit (sext32To64 x)
  match lowerOp op with
  | .alu64Imm o d x =>
    let a ← if o == .mov then pure 20 else reg d
    put d (← alu v false true o a (← imm x))
  | .alu64Reg o d r =>
    let a ← if o == .mov then pure 20 else reg d
    put d (← alu v false false o a (← reg r))
  | .alu32Imm o d x =>
    let a ← if o == .mov then pure 20 else reg d
    put d (← alu v true true o a (← imm x))
  | .alu32Reg o d r =>
    let a ← if o == .mov then pure 20 else reg d
    put d (← alu v true false o a (← reg r))
  | .lddw d x => put d (← lit x)
  | .endian k d => put d (← endian k (← reg d))
  | .ldx w d r off => put d (← load vm.mem r off.toInt w)
  | .stx w d r off => store d off.toInt w (← reg r)
  | .stImm w d off x => store d off.toInt w (← imm x)
  | .jcc64Imm c d _ x => branch false c (← reg d) (← imm x)
  | .jcc64Reg c d r _ => branch false c (← reg d) (← reg r)
  | .jcc32Imm c d _ x => branch true c (← reg d) (← imm x)
  | .jcc32Reg c d r _ => branch true c (← reg d) (← reg r)
  | .fusedCmpBranch small isImm o c d r _ x y =>
    let b ← if isImm then imm x else reg r
    let a ← if o == .mov then pure 20 else reg d
    let z ← alu v small isImm o a b
    if fusedWritesDst o then put d z
    branch small c z (← imm y)
  | .callImm _ => pushFrame ir
  | .callReg r =>
    freeze (← reg r)
    pushFrame ir
  | .exit => popFrame
  | .frameBump x => put 10 (← add (← reg 10) (← imm x))
  | .macroOp k _ ct ca r0 r1 r2 r3 x y => macroGates ir vm k ct ca r0 r1 r2 r3 x y
  | .checkedWindow .. | .nop .. | .ja .. => pure ()
  | _ => throw s!"invalid lowered op at {vm.pc}"

def issued (ir : PackedIrProg) (st : PackedIrState) : Except String IrOpView := do
  let pc := st.vm.pc
  if st.coldMidBlock && !ir.isLeader pc then
    let .ok i := decodeAtWithMode ir.version ir.rawText pc ir.version.staticSyscalls
      | throw "invalid cold landing"
    return .ofInsn i
  return ir.getSlot pc

def service (d : Run) (st : PackedIrState) (key : UInt32) : M PackedIrState := do
  let some e := d.sys[(← get).calls.size]? | throw "missing syscall"
  let vm := st.vm
  unless e.key == key && e.pc == vm.pc && e.cuBefore+1 == vm.cu.toInt.toNat &&
      e.cuAfter ≤ e.cuBefore && e.status == 0 && e.sizes == d.input.map (·.data.size) do
    throw "syscall status, meter or layout mismatch"
  host e
  let mut m := vm.mem
  for (a,b) in e.changes do
    m ← liftM (applyChange m a b)
  return {vm := {vm.setReg 0 e.r0 with mem := m, pc := vm.pc+1, cu := Int64.ofNat e.cuAfter}}

private abbrev TermMemo := List (Decompile.Udiv128.T × Nat)

private def evalCostTerm (args : Array Nat) (t : Decompile.Udiv128.T) :
    StateT TermMemo M Nat := do
  if let some w := (← get).lookup t then return w
  let w ← match t with
    | .k c => liftM (lit c)
    | .var i =>
      if 2 ≤ i && i - 2 < args.size then pure args[i - 2]!
      else throw "helper cost term var out of range"
    | .add c a rest => do
      let aw ← evalCostTerm args a
      let tw ← evalCostTerm args rest
      if c == 0 then pure tw
      else if c == 1 then liftM (add aw tw)
      else do
        let cw ← liftM (lit c)
        let scaled ← liftM (Prod.fst <$> mul64 cw aw)
        liftM (add scaled tw)
    | .app f a b _ _ =>
      match f with
      | .low32 => do
        let aw ← evalCostTerm args a
        liftM (mask aw 32)
      | .sext32 => do
        let aw ← evalCostTerm args a
        liftM (signExtend aw 32)
      | .bnot => do
        let aw ← evalCostTerm args a
        liftM (linear ((SlabLin.word aw).xor (.word 19)))
      | .mul => do
        let aw ← evalCostTerm args a
        let bw ← evalCostTerm args b
        liftM (Prod.fst <$> mul64 aw bw)
      | .mulhi => do
        let aw ← evalCostTerm args a
        let bw ← evalCostTerm args b
        liftM (Prod.snd <$> mul64 aw bw)
      | .divu => do
        let aw ← evalCostTerm args a
        let bw ← evalCostTerm args b
        liftM (Prod.fst <$> div64 aw bw)
      | .and => do
        let aw ← evalCostTerm args a
        let bw ← evalCostTerm args b
        liftM (gate (.word aw) (.word bw))
      | .xor => do
        let aw ← evalCostTerm args a
        let bw ← evalCostTerm args b
        liftM (linear ((SlabLin.word aw).xor (.word bw)))
      | .or => do
        let aw ← evalCostTerm args a
        let bw ← evalCostTerm args b
        let t ← liftM (gate (.word aw) (.word bw))
        liftM (linear (((SlabLin.word aw).xor (.word bw)).xor (.word t)))
      | .shl => do
        let aw ← evalCostTerm args a
        match b with
        | .k s => liftM (linear (.shift aw (.sll (s &&& 63).toUInt8)))
        | _ => do
          let bw ← evalCostTerm args b
          liftM (barrelShift aw bw 6 .sll)
      | .shr => do
        let aw ← evalCostTerm args a
        match b with
        | .k s => liftM (linear (.shift aw (.srl (s &&& 63).toUInt8)))
        | _ => do
          let bw ← evalCostTerm args b
          liftM (barrelShift aw bw 6 .srl)
      | .ltu => do
        let aw ← evalCostTerm args a
        let bw ← evalCostTerm args b
        liftM (ltWire aw bw)
      | .eqz => do
        let aw ← evalCostTerm args a
        liftM (isZero aw)
      | _ => throw "unsupported op in helper cost term"
  modify fun m => (t, w) :: m
  return w

/-- Pin only the 1-bit branch predicates in a flat (`way = .done`) helper cost
formula so that the callee's instruction count matches `ticks` for every
witness accepted by the key, without freezing any 64-bit operand values. -/
private def constrainBits (args : Array Nat) : Decompile.Udiv128.Bits → StateT TermMemo M Nat
  | .nil => pure 0
  | .ite c ka a kb b rest => do
    let cw ← evalCostTerm args c
    let z ← liftM (isZero cw)
    let isZ := (← liftM (val z)) == 1
    liftM (eq z (if isZ then 0 else 20))
    let arm ← if isZ then (kb + ·) <$> constrainBits args b
              else (ka + ·) <$> constrainBits args a
    let tail ← constrainBits args rest
    pure (arm + tail)

/-- A registered 128-bit arithmetic specialization summarizes a certified callee
(`__multi3` / flat-cost `__udivti3`) via `product` / `division` without freezing
the dynamic `(a, b)` data operands. Only stack/output pointer addresses (`r10`,
and `r1` when `!spec.regs`) and any 1-bit CU-cost branch predicates in
`spec.cost.w` are constrained; loop-cost helpers (`spec.cost.way ≠ .done`)
decline cleanly and take ordinary unfrozen packed dispatch. -/
def helper (p : VerifiedProgram) (ir : PackedIrProg) (im : LoadedElf)
    (before : PackedIrState) (target : Nat) (spec : Decompile.Udiv128.Spec) :
    M (PackedIrState × Nat) := do
  unless spec.kind == .mul || spec.kind.divides do throw "non-arithmetic call"
  unless spec.cost.way == .done do throw "helper has loop/fork CU cost"
  let .cont start := stepPackedIr ir defaultSyscallHandler before | throw "call fault"
  -- Pin stack frame pointer (and output buffer pointer when results go to stack).
  -- Never freeze data operand registers a or b.
  freeze (← reg 10)
  let ptr := before.vm.getReg 1
  let outWords := if spec.kind == .divmod then 4 else 2
  if !spec.regs then
    freeze (← reg 1)
    unless ptr % 8 == 0 && ptr ≥ 0x200000000 && ptr.toNat + 8 * outWords ≤ 0x200040000 do
      throw "non-stack result buffer"
    -- Verify output buffer is disjoint from the callee's own stack frames (`OffFrames`).
    let spCallee := start.vm.getReg 10
    let bump := callFrameBump p.version p.cfg
    unless 4096 ≤ spCallee.toNat &&
        (ptr.toNat + 8 * outWords ≤ spCallee.toNat - 4096 ||
         spCallee.toNat + spec.depth * bump.toNat ≤ ptr.toNat) do
      throw "result buffer overlaps callee frames"
  -- Fetch all reachable slots of the helper in deterministic PC order so
  -- every invocation sharing this K1 emits identical text ports.
  let (seen, _) := Decompile.Udiv128.dfs p Decompile.Udiv128.reach {} ({}, none) target
  let helperPcs := seen.toList.mergeSort (· ≤ ·)
  for pc in helperPcs do
    let span := (p.insns[pc]?.join.map Insn.slots).getD 1
    fetch im pc span
  let mut touched : Std.HashSet UInt64 := {}
  let mut atState := start
  let mut ticks := 0
  let mut returned := false
  for _ in [:spec.bound] do
    let op ← liftM (issued ir atState)
    let vm := atState.vm
    unless seen.contains vm.pc do fetch im vm.pc op.slotSpan
    let addr ← match lowerOp op with
      | .ldx w _ r off | .stx w r _ off | .stImm w r off _ =>
        pure (some (vm.getReg r + sextInt64 off.toInt,w.bytes.toNat))
      | .macroOp .winLoadPair64 .. | .macroOp .winStorePair64 .. | .macroOp .pubkeyEqBranch .. |
        .callSyscall _ => throw "helper needs ordinary dispatch"
      | _ => pure none
    if let some (a,n) := addr then
      unless a ≥ 0x200000000 && a.toNat+n ≤ 0x200040000 do throw "external helper memory"
      let key := a &&& (ones-7)
      touched := touched.insert key
      if a.toNat%8 + n > 8 then touched := touched.insert (key+8)
    let (next,used) ← match stepPackedIr ir defaultSyscallHandler atState with
      | .cont u => pure (u,1)
      | .contSpan k u _ => pure (u,k+1)
      | _ => throw "no normal helper return"
    ticks := ticks+used
    atState := next
    if next.vm.frames.size == before.vm.frames.size then
      returned := true
      break
  unless returned && ticks ≤ spec.bound && atState.vm.pc == before.vm.pc+1 do
    throw "no bounded helper return"
  -- Confirm caller-saved r6..r10 were preserved identically by exit.
  for i in [6:11] do
    unless atState.vm.getReg i.toUInt8 == before.vm.getReg i.toUInt8 do
      throw "helper altered callee-saved register"
  let arg : Reg := if spec.regs then 1 else 2
  let a := (← reg arg,← reg (arg+1))
  let b := (← reg (arg+2),← reg (arg+3))
  -- Constrain the flat CU cost formula so ticks are sound for all dynamic (a, b).
  let (wTicks, _) ← (constrainBits #[a.1, a.2, b.1, b.2] spec.cost.w).run []
  unless spec.cost.k + wTicks == ticks do
    throw s!"helper cost mismatch ({spec.cost.k}+{wTicks} != {ticks})"
  let result ← if spec.kind == .mul then do
      let w ← product a b
      pure #[w.1,w.2]
    else do
      let mut zero := false
      if (← wideVal b) == 0 then
        let specs := Decompile.Udiv128.scan p
        zero := spec.kind == .divmod && (Decompile.Udiv128.scanZero p specs).contains target &&
          specs.lookup target == some spec
      let (q,r) ← division a b zero
      pure (if spec.kind == .div then #[q.1,q.2] else if spec.kind == .rem then #[r.1,r.2]
            else #[q.1,q.2,r.1,r.2])
  -- Mark callee scratch stack cells (outside the output buffer) as clobbered
  -- rather than freezing or baking literal Run-#0 values.
  let mut outAddrs : Std.HashSet UInt64 := {}
  if !spec.regs then
    for j in [:result.size] do
      outAddrs := outAddrs.insert (ptr + 8 * j.toUInt64)
  for a in touched.toList do
    unless outAddrs.contains a do
      clobberCell a
  -- Keep r6..r10 symbolic; mark caller-saved volatile regs clobbered, then
  -- bind the symbolic output wires.
  for i in [:6] do clobberReg i.toUInt8
  for x in result, j in [:result.size] do
    if spec.regs then
      unless j < 2 && atState.vm.getReg j.toUInt8 == (← val x) do throw "helper ABI"
      put j.toUInt8 x
    else
      let key := ptr + 8*j.toUInt64
      unless touched.contains key && atState.vm.mem.load .b8 key == some (← val x) do throw "helper result"
      modify fun s => {s with
        localCells := s.localCells.insert key x
        clobberedCells := s.clobberedCells.erase key}
  modify fun s => {s with summaries := s.summaries+1, guards := []}
  return (atState,ticks)

def agree (vm : VmState) : M Unit := do
  let s ← get
  for i in [:11] do
    let r := i.toUInt8
    unless s.clobberedRegs.contains r do
      unless s.ws[s.regs[i]!]! == vm.getReg r do
        throw s!"register {i} differs at next PC {vm.pc}"

def execute (optimize : PackedIrProg → PackedIrProg) (d : Run) (im : LoadedElf) (p : VerifiedProgram) : M VmState := do
  let ir := optimize (liftVerifiedProgramWithRaw p im.text)
  let guards := windows (buildMachPlan ir (FastFrontend.buildBlockBoundsCfg ir))
  let mut st : PackedIrState := {vm := entryVm im p d}
  let mut helpers : Std.HashMap Nat (Option Decompile.Udiv128.Spec) := {}
  let mut steps := 0
  let mut sliceEnd := 0
  let mut expectedPc := 0
  for _ in [:d.steps] do
    let pc := st.vm.pc
    if pc != expectedPc || pc ≥ sliceEnd || st.coldMidBlock then
      modify fun s => {s with guards := []}
    if let some (stop,gs) := guards[pc]? then
      sliceEnd := stop
      if !st.coldMidBlock then enterSlice st.vm.mem gs
    let op ← liftM (issued ir st)
    expectedPc := pc + op.slotSpan
    fetch im pc op.slotSpan
    steps := steps+1
    if let .callImm f := op then
      let target := f.toNat
      unless helpers.contains target do
        helpers := helpers.insert target (Decompile.Udiv128.certifyAt p target)
      if let some spec := helpers.getD target none then
        if let .ok ((u,k),s) := (helper p ir im st target spec).run (← get) then
          set s
          agree u.vm
          st := u
          steps := steps+k
          continue
    match op with
    | .callSyscall k =>
      st ← service d st k
      agree st.vm
      modify fun s => {s with guards := []}
    | _ =>
      let (next,halt,extra) ← match stepPackedIr ir defaultSyscallHandler st with
        | .cont u => pure (u,false,0)
        | .contSpan k u _ => pure (u,false,k)
        | .halt .ok vm => pure (PackedIrState.clearWins vm,true,0)
        | .haltSpan k .ok vm _ => pure (PackedIrState.clearWins vm,true,k)
        | _ => throw s!"packed execution fault at {pc}"
      steps := steps+extra
      lower ir op st.vm
      let s ← get
      for i in [:11] do
        let r := i.toUInt8
        unless s.clobberedRegs.contains r do
          unless s.ws[s.regs[i]!]! == next.vm.getReg r do
            throw s!"r{i} differs at {pc} after {reprStr op}"
      if halt then
        unless steps == d.steps && s.saved.isEmpty && s.calls.size == d.sys.size do
          throw s!"instruction, frame or tape mismatch ({steps}/{d.steps})"
        return next.vm
      st := next
  throw "no normal halt"

/-- A missed specialization starts again from the public input. This also
handles indirect landings in blocks not represented by a packed slice.
The generator uses the proved universal instruction dispatcher and the
same cell, syscall and permission ports as the optimized generator. -/
def residual (d : Run) (im : LoadedElf) (p : VerifiedProgram) : M VmState := do
  let plain := liftVerifiedProgramWithRaw p im.text
  let mut vm := entryVm im p d
  modify fun s => {s with residual := true}
  for tick in [:d.steps] do
    let some (some insn) := p.insns[vm.pc]? | throw "no residual instruction"
    let op := IrOpView.ofInsn insn
    fetch im vm.pc op.slotSpan
    match op with
    | .callSyscall k =>
      let next ← service d {vm} k
      agree next.vm
      vm := next.vm
    | _ =>
      let (after,halt) ← match Cfg.R_univ p defaultSyscallHandler vm with
        | .cont next => pure (next,false)
        | .halt .ok next => pure (next,true)
        | _ => throw s!"residual fault at {vm.pc}"
      lower plain op vm
      let s ← get
      for i in [:11] do
        let r := i.toUInt8
        unless s.clobberedRegs.contains r do
          unless s.ws[s.regs[i]!]! == after.getReg r do
            throw s!"residual r{i} mismatch at {vm.pc}"
      if halt then
        unless tick+1 == d.steps && s.saved.isEmpty && s.calls.size == d.sys.size do
          throw "residual frame, meter or tape mismatch"
        return after
      vm := after
  throw "no residual halt"

def finish (d : Run) : M Codec.Region := do
  if (← get).clobberedRegs.contains 0 then
    throw "exit uses helper-clobbered r0"
  let step ← add 1 0 true
  let used ← lit (d.cu-d.cuLeft).toUInt64
  let left ← sub 7 used true
  let mem ← lit (← get).ops.size.toUInt64
  let calls ← lit (← get).calls.size.toUInt64
  let s ← get
  unless valid s do throw "unsatisfied gate"
  return {id := 0, kind := 0, pc := d.entryPc.toUInt64, insnCount := d.steps
          slbc := encodeSlabCircuitSlbc (circuit s), entry := Array.range 19
          next := #[20,step,mem,calls,4,5,6,left] ++ s.regs
          text := s.text, input := s.mapped, call := s.call, access := s.access
          haltWire := 0, exitWire := s.regs[0]!}

def compileOpened (optimize : PackedIrProg → PackedIrProg) (d : Run) :
    Except String (Codec.Key × Codec.Witness × Builder) := do
  let (im,p) ← program d
  let fp : UInt64 := if p.version.manualStackFrameBump then 0x200040000 else 0x200001000
  unless d.vasAdjust && d.status == 0 && d.entryPc == p.entryPc && d.version == versionId p.version &&
      d.cu < 2^63 && d.cuLeft ≤ d.cu && d.steps ≤ d.cu && d.regs.size ≥ 11 &&
      d.regs.extract 0 11 == #[0,Path.inputBase,d.regs[2]!,0,0,0,0,0,0,0,fp] &&
      !d.input.isEmpty && d.input.size ≤ 130 && d.heapSize ≤ 262144 && d.stackSize ≤ 262144 do
    throw "invalid mapped entry"
  let cells ← image d
  let ws := #[(1 : UInt64),0,0,0,1,d.entryPc.toUInt64,0,d.cu.toUInt64] ++ d.regs.extract 0 11 ++ #[ones,0]
  let start : Builder := {ws,cells}
  let (vm,b) ← match (execute optimize d im p).run start with
    | .ok pair => pure pair
    | .error packed =>
      match (residual d im p).run start with
      | .ok pair => pure pair
      | .error plain => throw s!"packed: {packed}, residual: {plain}"
  let errors := check d vm .ok
  unless errors.isEmpty do throw (String.intercalate ", " errors)
  let (r,s) ← (finish d).run b
  let k : Codec.Key := {
    elf := d.elf, version := d.version, entryPc := d.entryPc.toUInt64
    text := (Array.range p.numSlots).map fun i => readU64LE im.text (8*i)
    rodataVaddr := if p.version.lowerRodataVaddr then 0 else im.rodataVaddr
    rodata := im.rodata, regions := #[r]}
  let mut accounts := #[]
  let mut final := d.input.map (·.data)
  let mut seen : Std.HashSet Nat := {}
  for (i,data) in d.final do
    unless i < d.input.size && !seen.contains i do throw "invalid final region index"
    seen := seen.insert i
    final := final.set! i data
  let actual := #[vm.mem.input] ++ vm.mem.extRegions
  unless actual.size == final.size do throw "wrong final region count"
  for r in d.input, after in final, m in actual do
    unless m.data == after do throw "unreported memory change"
    unless r.data.size == after.size && (r.writable || r.data == after) do throw "invalid final window"
    accounts := accounts.push (Codec.Account.mk (Path.inputBase+r.off.toUInt64) r.writable r.data after)
  let tail := d.input.back!
  let mut ix := ByteArray.empty
  if d.regs[2]! ≥ Path.inputBase + tail.off.toUInt64 + 8 then
    let start := d.regs[2]!.toNat - Path.inputBase.toNat - tail.off
    if start+32 ≤ tail.data.size && (readU64LE tail.data (start-8)).toNat + start+32 == tail.data.size then
      ix := tail.data.extract start (tail.data.size-32)
  else if d.regs[2]! == 0 && tail.data.size ≥ 48 then
    -- Direct serialization ends with the last rent epoch, the data
    -- length, the instruction data, then the program id.
    let len := (readU64LE tail.data 8).toNat
    if 16 + len + 32 == tail.data.size then ix := tail.data.extract 16 (16+len)
  return (k,⟨k.encode,d.cu.toUInt64,(d.cu-d.cuLeft).toUInt64,d.r0,d.heapSize.toUInt64,d.regs[2]!,
    ix,accounts,s.calls,s.ops,#[⟨0,s.ws.size,#[s.ws]⟩]⟩,s)

def compileWith (optimize : PackedIrProg → PackedIrProg) (d : Run) : Except String (Codec.Witness × Builder) :=
  Prod.snd <$> compileOpened optimize d

end SolanaLift.TrjittBatch.Emit
