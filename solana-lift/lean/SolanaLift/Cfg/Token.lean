-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Cfg.Codec
import SolanaLift.Path.RunDump
import Dsig.Compiler.SlabGadgets

/-! A registered subgraph of the v0 SPL Token ELF. The static hints are
instruction ranges and guarded effective addresses. No register, balance,
iteration result or account byte from an execution enters registration.
Every range is decoded from the supplied ELF. The branch at the end of
each shared region chooses its successor. Within a trace, a different
branch or address is outside this book and cannot satisfy its gates.
Internal calls in the error trace are inlined through their returns. -/
namespace SolanaLift.Cfg.Token
open Trjitt.Sbpf SolanaLift.Path.RunDump Dsig.Compiler.SlabCircuit Dsig.Compiler.SlabGadgets
set_option autoImplicit false

private def pcs (first last : Nat) : Array Nat :=
  (Array.range (last+1-first)).map (· + first)

private def regions : Array (Array Nat) := #[
  pcs 225 226,
  pcs 336 343 ++ pcs 4281 4288,
  pcs 227 300,
  pcs 4289 4321 ++ pcs 4784 4796 ++ pcs 5180 5190,
  pcs 301 303 ++ pcs 5204 5216 ++ pcs 5443 5454,
  pcs 344 354 ++ pcs 3610 3613 ++ pcs 3702 3703 ++ pcs 3841 3851 ++ pcs 358 372 ++ pcs 3799 3819 ++ pcs 4268 4270 ++ pcs 4272 4273 ++ pcs 4747 4763 ++ pcs 4880 4892,
  pcs 6443 6444 ++ pcs 5078 5080 ++ pcs 7357 7360 ++ pcs 7376 7377 ++ pcs 7432 7435 ++ pcs 7490 7497 ++ pcs 7499 7500 ++ pcs 7502 7505 ++ pcs 7509 7510 ++ pcs 5081 5083 ++ #[3797] ++ pcs 117 121 ++ pcs 135 136 ++ pcs 183 185 ++ #[224],
  #[3798]]

private def addresses : Std.HashMap Nat UInt64 := Std.HashMap.ofList [
  (225,0x400000000), (228,0x400000058), (230,0x400002910), (232,0x400002960),
  (234,0x4000051c8), (236,0x400005218), (238,0x400007ad0), (240,0x400007b20),
  (248,0x40000a330), (252,0x40000a338), (256,0x4000000cc), (259,0x40000528c),
  (268,0x40000a339), (270,0x4000000a0), (273,0x400000060), (274,0x400005220),
  (276,0x400000068), (277,0x400005228), (279,0x2000007e0), (280,0x400000070),
  (281,0x400005230), (283,0x400000078), (284,0x400005238), (286,0x400002918),
  (288,0x400002920), (290,0x400002928), (292,0x400002930), (295,0x400002995),
  (298,0x40000a341), (299,0x400002994), (301,0x400007ad8), (302,0x4000000a8),
  (336,0x400000058), (338,0x400002910), (340,0x400002960), (342,0x400005218),
  (346,0x400000000), (348,0x2000007e8), (349,0x400000058), (358,0x400005268),
  (364,0x400007a78), (366,0x400007a80), (3803,0x2000007f0), (3806,0x400000058),
  (3808,0x4000000cc), (3811,0x4000000cd), (3813,0x4000000a0), (3815,0x4000000e1),
  (3841,0x400002910), (3843,0x2000007f0), (3844,0x400002960), (3848,0x400005218),
  (3850,0x2000007f8), (4269,0x400000080), (4281,0x400005268), (4287,0x400007a78),
  (4289,0x400007a80), (4293,0x4000000cc), (4296,0x4000029d4), (4303,0x400007a81),
  (4305,0x4000000a0), (4307,0x400002968), (4308,0x400000060), (4310,0x400002970),
  (4311,0x400000068), (4313,0x400002978), (4314,0x400000070), (4316,0x400002980),
  (4317,0x400000078), (4319,0x400005220), (4320,0x4000000a8), (4748,0x2000007f8),
  (4749,0x400005220), (4750,0x400000080), (4752,0x400005228), (4753,0x400000088),
  (4756,0x400005230), (4757,0x400000090), (4759,0x400005238), (4760,0x400000098),
  (4762,0x400005268), (4785,0x400000080), (4787,0x400005228), (4788,0x400000088),
  (4790,0x400005230), (4791,0x400000090), (4793,0x400005238), (4794,0x400000098),
  (4880,0x400005219), (4882,0x400000050), (4883,0x400002958), (4885,0x400002958),
  (5180,0x400005219), (5184,0x4000000a0), (5185,0x4000029a8), (5187,0x4000029a8),
  (5189,0x4000000cd), (5205,0x400000080), (5207,0x400007ae0), (5208,0x400000088),
  (5210,0x400007ae8), (5211,0x400000090), (5213,0x400007af0), (5214,0x400000098),
  (5443,0x400007ad1), (5446,0x2000007e0), (5448,0x4000000a0), (5449,0x400005260),
  (5451,0x400005260), (5453,0x4000000cd), (7503,0x100019cc0), (7504,0x100019980)]

private abbrev Op := UInt64 × UInt64 × UInt64
private abbrev Cells := Std.HashMap UInt64 UInt64
private abbrev Ports := Array (Array Nat)
private def ones : UInt64 := 0xffffffffffffffff
private def input : UInt64 := 0x400000000

private structure Builder where
  ws : Array UInt64
  rows : List SlabAndRow := []
  constants : Std.HashMap UInt64 Nat := Std.HashMap.ofList [(0,20),(1,0)]
  regs : Array Nat := (Array.range 11).map (· + 8)
  stack : Ports := #[]
  mapped : Ports := #[]
  span : Ports := #[]
  access : Ports := #[]
  text : Ports := #[]
  ro : Ports := #[]
  call : Ports := #[]
  cells : Cells := {}
  ops : Array Op := #[]
  cursor : Nat := 2
  calls : Nat := 3
  debit : Nat := 0
  target : Nat := 5

private abbrev M := StateT Builder (Except String)
private def val (i : Nat) : M UInt64 := do return (← get).ws[i]!
private def row (r : SlabAndRow) : M Unit := modify fun s => {s with rows := r :: s.rows}
private def wire (x : UInt64) : M Nat := do
  let i := (← get).ws.size
  modify fun s => {s with ws := s.ws.push x}
  return i

private def lit (x : UInt64) : M Nat := do
  if let some i := (← get).constants[x]? then return i
  let i ← wire x
  row ⟨.word 19,.const x.toBitVec,.word i⟩
  modify fun s => {s with constants := s.constants.insert x i}
  return i

private def gate (a b : SlabLin) : M Nat := do
  let ws := (← get).ws
  let w := fun i => ws[i]!.toBitVec
  let i ← wire (UInt64.ofBitVec (a.eval w &&& b.eval w))
  row ⟨a,b,.word i⟩
  return i

private def linear (a : SlabLin) := gate a (.word 19)
private def eq (a b : Nat) := row (.eqLin (.word a) (.word b))
private def reg (r : Reg) : M Nat := do return (← get).regs[r.toNat]!
private def put (r : Reg) (w : Nat) : M Unit :=
  modify fun s => {s with regs := s.regs.set! r.toNat w}

private def add (a b : Nat) (bounded := false) : M Nat := do
  let c ← wire ((← val a)+(← val b))
  row (addCarryRow a b c)
  if bounded then row (addTopRow a b c)
  return c

private def sub (a b : Nat) (bounded := false) : M Nat := do
  let c ← wire ((← val a)-(← val b))
  row (addCarryRow c b a)
  if bounded then row (addTopRow c b a)
  return c

private def alu (op : AluOp) (x y : Nat) (imm : Option Int32) : M Nat := do
  match op with
  | .mov => return y
  | .add => add x y
  | .sub => sub x y
  | .and => gate (.word x) (.word y)
  | .or =>
    let both ← gate (.word x) (.word y)
    linear (((SlabLin.word x).xor (.word y)).xor (.word both))
  | .lsh | .rsh | .arsh =>
    let some n := imm | throw "nonconstant shift"
    unless n.toInt ≥ 0 && n.toInt < 64 do throw "bad shift"
    let k := n.toInt.toNat.toUInt8
    linear (.shift x (if op == .lsh then .sll k else if op == .rsh then .srl k else .sar k))
  | _ => throw "unsupported ALU instruction"

-- c+b=a wraps precisely when a<b. Read the carry out of bit 63.
private def ltWire (a b : Nat) : M Nat := do
  let c ← sub a b
  let k ← gate ((sr63 b).xor (sr63 a)) ((sr63 c).xor (sr63 a))
  linear ((((sr63 b).xor (sr63 a)).xor (sr63 c)).xor (.word k))

private def test (cond : JmpCond) (a b : Nat) : M Nat := do
  match cond with
  | .eq | .ne =>
    let d ← linear ((SlabLin.word a).xor (.word b))
    let z ← wire (if (← val d) == 0 then 1 else 0)
    let nz ← sub 0 z true
    let m ← sub 20 z
    row ⟨.word m,.word d,.zero⟩
    let _ ← sub d nz true
    return if cond == .eq then z else nz
  | .lt => ltWire a b
  | .gt => ltWire b a
  | .sgt | .sle =>
    let sign ← lit 0x8000000000000000
    let x ← linear ((SlabLin.word a).xor (.word sign))
    let y ← linear ((SlabLin.word b).xor (.word sign))
    let gt ← ltWire y x
    if cond == .sgt then return gt else sub 0 gt true
  | _ => throw "unsupported jump"

private def branch (pc : Nat) (off : Int16) (flag : Nat) (next : Option Nat) : M Unit := do
  let fall := pc+1
  let jump := jumpTargetPc pc off
  if let some j := next then
    unless j == fall || j == jump do throw "bad branch edge"
    if jump != fall then eq flag (if j == jump then 0 else 20)
  else
    let mask ← sub 20 flag
    let delta ← gate (.word mask) (.const (fall.toUInt64 ^^^ jump.toUInt64).toBitVec)
    let target ← linear ((SlabLin.word delta).xor (.word (← lit fall.toUInt64)))
    modify fun s => {s with target}

private def immutable (im : LoadedElf) (addr : UInt64) : M Nat := do
  unless addr ≥ im.rodataVaddr && addr%8 == 0 &&
      (addr-im.rodataVaddr).toNat+8 ≤ im.rodata.size do throw "invalid constant read"
  let a ← lit addr
  let v ← lit (readU64LE im.rodata (addr-im.rodataVaddr).toNat)
  modify fun s => {s with ro := s.ro.push #[0,a,v]}
  return v

private def cell (addr : UInt64) (src : Option Nat := none) (span := false) : M Nat := do
  let old := (← get).cells.getD addr 0
  let rd ← wire old
  let wr := src.getD rd
  let v ← val wr
  let a ← lit addr
  let cur := (← get).cursor
  let p := #[0,cur,a,rd,wr]
  let cursor ← add cur 0 true
  modify fun s => {s with cursor, cells := s.cells.insert addr v, ops := s.ops.push (addr,old,v),
                           span := if span then s.span.push p else s.span,
                           stack := if !span && addr >>> 32 == 2 then s.stack.push p else s.stack,
                           mapped := if !span && addr >>> 32 == 4 then s.mapped.push p else s.mapped}
  return rd

private def address (pc : Nat) (base : Reg) (off : Int16) (w : MemWidth) (wr : Bool) : M UInt64 := do
  let some a := addresses[pc]? | throw s!"missing address for {pc}"
  let va ← lit a
  eq va (← add (← reg base) (← lit (sext16 off)))
  if a >>> 32 == 1 then
    unless !wr && w == .b8 && a%8 == 0 do throw "bad constant access"
  else
    unless a >>> 32 == 2 || a >>> 32 == 4 do throw "unregistered area"
    let size ← lit w.bytes.toNat.toUInt64
    modify fun s => {s with access := s.access.push #[0,va,size,if wr then 0 else 20]}
  return a

private def load (im : LoadedElf) (a : UInt64) (w : MemWidth) : M Nat := do
  if a >>> 32 == 1 then return ← immutable im a
  let k := (8*(a%8)).toUInt8
  let lo ← cell (a &&& (ones-7))
  let low := if k == 0 then SlabLin.word lo else SlabLin.shift lo (.srl k)
  if w == .b1 then return ← gate low (.const 255)
  unless w == .b8 do throw "unsupported width"
  if k == 0 then return lo
  let hi ← cell ((a &&& (ones-7))+8)
  linear (low.xor (.shift hi (.sll (64-k))))

private def syscall (im : LoadedElf) (k : UInt32) : M Unit := do
  let cost : UInt64 := if k == 0x3770fb22 then 10 else 100
  if k == 0x3770fb22 then
    eq (← reg 1) (← lit (input+48))
    eq (← reg 2) 20
    eq (← reg 3) (← lit 48)
    for j in [:6] do
      let _ ← cell (input+48+8*j.toUInt64) (some 20) true
  else if k == 0x207559bd then
    -- sol_log_ reads a 48-byte literal and has no mutable memory effects.
    eq (← reg 1) (← lit 4295071881)
    eq (← reg 2) (← lit 48)
    for j in [:7] do
      let _ ← immutable im (4295071880+8*j.toUInt64)
  else throw "unknown syscall"
  let key ← lit k.toUInt64
  let charge ← lit cost
  let cursor := (← get).calls
  let calls ← add cursor 0 true
  let args := (← get).regs.extract 1 6
  modify fun s => {s with calls, debit := s.debit+cost.toNat,
                            call := s.call.push (#[0,cursor,key] ++ args ++ #[20,charge])}
  put 0 20

private def imm64 (x : Int32) : UInt64 := Int64.toUInt64 (Int64.ofInt x.toInt)

private def lower (im : LoadedElf) (p : VerifiedProgram) (id : Nat) : M Unit := do
  let path := regions[id]!
  eq 5 (← lit path[0]!.toUInt64)
  let mut frames : List (Nat × Array Nat) := []
  for pc in path, i in [:path.size] do
    let some (some ins) := p.insns[pc]? | throw "invalid instruction"
    for j in [pc:pc+ins.slots] do
      let index ← lit j.toUInt64
      let op ← lit (readU64LE im.text (8*j))
      modify fun s => {s with text := s.text.push #[0,index,op]}
    let next := path[i+1]?
    let mut dst := pc+ins.slots
    match ins with
    | .alu64Imm op d x => put d (← alu op (← reg d) (← lit (imm64 x)) (some x))
    | .alu64Reg op d r => put d (← alu op (← reg d) (← reg r) none)
    | .lddw d x => put d (← lit x)
    | .ldx w d r off => put d (← load im (← address pc r off w false) w)
    | .stx w d r off =>
      let addr ← address pc d off w true
      unless w == .b8 && addr%8 == 0 do throw "unaligned store"
      let _ ← cell addr (some (← reg r))
    | .ja off => dst := jumpTargetPc pc off
    | .jcc64Imm c d off x =>
      branch pc off (← test c (← reg d) (← lit (imm64 x))) next
      continue
    | .jcc64Reg c d r off =>
      branch pc off (← test c (← reg d) (← reg r)) next
      continue
    | .callSyscall key => syscall im key
    | .callImm target =>
      unless frames.isEmpty do throw "unexpected nested call"
      frames := [(pc+1,(← get).regs.extract 6 11)]
      put 10 (← add (← reg 10) (← lit 4096))
      dst := target
    | .exit =>
      match frames with
      | [] =>
        unless id == 7 && next.isNone do throw "unexpected halt"
        continue
      | (ret,saved)::rest =>
        for j in [:5] do put (6+j).toUInt8 saved[j]!
        dst := ret
        frames := rest
    | _ => throw s!"unsupported opcode at {pc}"
    if let some j := next then
      unless j == dst do throw s!"bad edge at {pc}"
    else
      let target ← lit dst.toUInt64
      modify fun s => {s with target}
  unless frames.isEmpty do throw "open frame"

private def region (im : LoadedElf) (p : VerifiedProgram) (id : Nat) : M Codec.Region := do
  let path := regions[id]!
  lower im p id
  let step ← add 1 0 true
  let cu ← sub 7 (← lit (path.size+(← get).debit).toUInt64) true
  let s ← get
  let term := id == 7
  let c : SlabCircuit := {
    numWords := s.ws.size, pubIoWords := []
    andRows := [⟨.word 0,.const 1,.word 0⟩,.eqLin (.word 20) .zero,addCarryRow 0 19 20] ++
      ((List.range s.ws.size).map fun i => ⟨(SlabLin.word 19).not,.word i,.zero⟩) ++ s.rows.reverse }
  return {
    id, kind := 0, pc := path[0]!.toUInt64, insnCount := path.size, slbc := encodeSlabCircuitSlbc c
    entry := Array.range 19, next := #[if term then 20 else 0,step,s.cursor,s.calls,4,s.target,6,cu] ++ s.regs
    text := s.text, ro := s.ro, stack := s.stack, input := s.mapped, span := s.span
    call := s.call, access := s.access, haltWire := if term then 0 else 20, exitWire := s.regs[0]! }

def key (elf : ByteArray) (im : LoadedElf) (p : VerifiedProgram) : Except String Codec.Key := do
  unless p.version == .v0 && p.entryPc == 225 && p.numSlots == 12826 && im.text.size == 12826*8 do
    throw "unsupported registered program"
  let mut rs := #[]
  for id in [:regions.size] do
    let (r,_) ← (region im p id).run {ws := Array.replicate 21 0}
    rs := rs.push r
  return {elf, version := 0, entryPc := 225
          text := (Array.range 12826).map fun i => readU64LE im.text (i*8)
          rodataVaddr := im.rodataVaddr, rodata := im.rodata, regions := rs}

-- Match the receiver before assembling aligned cells. Adjacent mappings
-- may share a word but never a byte. Check offset arithmetic before narrowing.
private def image (d : Run) : Except String Cells := do
  let mut cells : Cells := {}
  let mut limit := 0
  for r in d.input do
    unless limit ≤ r.off && r.off < 2^32 && r.off + r.data.size ≤ 2^32 do
      throw "invalid SPL input mapping"
    limit := r.off + r.data.size
    for i in [:r.data.size] do
      let a := input + (r.off+i).toUInt64
      let b := a &&& (ones-7)
      cells := cells.insert b (cells.getD b 0 ||| (r.data[i]!.toUInt64 <<< (8*(a%8))))
  return cells

private def completed (d : Run) (cells : Cells) : Except String (Array Codec.Account) := do
  unless d.final.size == d.input.size do throw "missing final mappings"
  let mut accounts := #[]
  for (j,bytes) in d.final, i in [:d.input.size] do
    let r := d.input[i]!
    unless i == j && bytes.size == r.data.size && (r.writable || bytes == r.data) do
      throw "invalid final region"
    let va := input+r.off.toUInt64
    for k in [:bytes.size] do
      let a := va+k.toUInt64
      unless ((cells.getD (a &&& (ones-7)) 0) >>> (8*(a%8))).toUInt8 == bytes[k]! do
        throw s!"output mismatch at {a}"
    accounts := accounts.push ⟨va,r.writable,r.data,bytes⟩
  return accounts

def witness (k : Codec.Key) (im : LoadedElf) (p : VerifiedProgram) (d : Run) :
    Except String Codec.Witness := do
  unless d.version == 0 && d.vasAdjust && d.entryPc == 225 && d.status == 0 && d.cu < 2^63 &&
      d.stackSize ≥ 8192 && d.heapSize == 32768 &&
      d.regs.extract 0 11 == #[(0 : UInt64),input,0,0,0,0,0,0,0,0,0x200001000] do
    throw "unexpected SPL entry"
  let some tail := d.input.back? | throw "missing instruction"
  unless tail.data.size ≥ 48 do throw "short instruction header"
  let size := tail.data.size-48
  unless readU64LE tail.data 8 == size.toUInt64 do throw "instruction length mismatch"
  let ix := tail.data.extract 16 (16+size)
  let mut state := #[(1 : UInt64),0,0,0,1,225,0,d.cu.toUInt64] ++ d.regs.extract 0 11
  let mut cells ← image d
  let mut memory := #[]
  let mut calls : Array Codec.Call := #[]
  let mut groups := k.regions.map fun r =>
    let width := (r.slbc.get! 8).toNat + 256*(r.slbc.get! 9).toNat
    Codec.Group.mk r.id width #[]
  let mut steps := 0
  -- All registered paths have the same four levels. The entry selects
  -- 1 or 2, which select among 3..6, and 7 returns to the loader.
  for _ in [:4] do
    let some id := k.regions.findIdx? (fun r => r.pc == state[5]!) | throw "unregistered successor"
    let (r,s) ← (region im p id).run {ws := state ++ #[ones,0],cells}
    unless r.slbc == k.regions[id]!.slbc && groups[id]!.lanes.isEmpty &&
        s.ws.size == groups[id]!.nWires do throw "registration mismatch"
    let w := fun i => s.ws[i]!.toBitVec
    for a in s.rows do
      unless a.a.eval w &&& a.b.eval w == a.c.eval w do
        throw s!"region {id}: guard or arithmetic mismatch"
    groups := groups.set! id ⟨id,s.ws.size,#[s.ws]⟩
    steps := steps + r.insnCount
    memory := memory ++ s.ops
    cells := s.cells
    for port in r.call do
      let some sys := d.sys[calls.size]? | throw "missing syscall"
      let args := (port.extract 3 8).map fun v => s.ws[v]!
      let cost := s.ws[port[9]!]!
      unless sys.key.toUInt64 == s.ws[port[2]!]! && sys.args == args && sys.r0 == 0 &&
          sys.status == 0 && sys.cuAfter+cost.toNat == sys.cuBefore && sys.callee.isNone do
        throw "syscall mismatch"
      calls := calls.push ⟨sys.key.toUInt64,args,0,cost,#[],sys.changes⟩
    state := r.next.map fun i => s.ws[i]!
  unless state[0]! == 0 && state[7]!.toNat == d.cuLeft && state[8]! == d.r0 &&
      d.steps == steps && calls.size == d.sys.size && state[2]!.toNat == memory.size do
    throw "execution counts or result mismatch"
  let accounts ← completed d cells
  return {key := k.encode, budget := d.cu.toUInt64, used := (d.cu-d.cuLeft).toUInt64
          exitCode := d.r0, heapSize := d.heapSize.toUInt64, initialR2 := 0
          ix, accounts, calls, memory, groups}

end SolanaLift.Cfg.Token
