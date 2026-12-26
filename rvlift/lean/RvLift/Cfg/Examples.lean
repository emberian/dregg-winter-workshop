-- SPDX-License-Identifier: AGPL-3.0-or-later
import RvLift.Cfg.Sound
import RvLift.Run.Examples

/-! Differential checks on the actual lanes. These execute when this module
is built. Each test checks all SLBC rows as well as architectural effects. -/
namespace RvLift.Cfg.Examples

open RvLift.Isa

private def guest (p : List Instr) : Elf :=
  let bs := ByteArray.mk ((Run.Examples.image p).map UInt8.ofBitVec).toArray
  ⟨true,0x1000,[⟨0x1000,bs,bs.size.toUInt64,5⟩]⟩

private def diamond : Elf := guest ([
    .itype .addi 11 2 0xff8, .itype .addi 12 0 1, .itype .addi 17 0 63, .ecall,
    .load .lbu 5 11 0, .branch .beq 5 0 16,
    .itype .addi 6 0 7, .store .sb 11 6 0, .jal 0 12,
    .itype .addi 6 0 9, .store .sb 11 6 0,
    .itype .addi 17 0 64, .itype .addi 10 0 1, .ecall] ++ Run.Examples.exit0)

/-- Read the little-endian lane words produced by `runBook` and order the
active frames by their step index. No visits enter the frame checks. -/
private def checkTrace (b : CfgBook) (input : List UInt8) (t : Trace) : Bool := Id.run do
  let mut frames : List (Nat × Array Word) := []
  for i in [:t.lanes.size] do
    let some g := b.nets[i]? | return false
    let (count, bytes) := t.lanes[i]!
    unless bytes.size == 8 * count * g.size do return false
    for k in [:count] do
      let ws := (Array.range g.size).map fun j =>
        (Elf.le bytes (8 * (k * g.size + j)) 8).toBitVec
      frames := (i, ws) :: frames
  let fs := frames.mergeSort fun x y => x.2[33]! ≤ y.2[33]!
  let mem := t.memory.toList
  let out := t.output.data.toList
  unless fs.length == t.steps && checksCfgFrames b input out mem fs do return false
  unless checksCfgFrames b input out mem fs [0xff] do return false
  let x :: (i,y) :: rest := fs | return false
  let wrongReg := x :: (i, y.set! 11 (y[11]! ^^^ 1)) :: rest
  return !checksCfgFrames b input out mem wrongReg &&
    !checksCfgFrames b input [0] mem fs &&
    !(input.head?.any fun byte => checksCfgFrames b [byte ^^^ 1] out mem fs) &&
    !checksCfgFrames b input out [] fs

private def bothArms : Bool := Id.run do
  let b := partitionElf diamond
  let some i := b.blocks.findIdx? (·.fork.isSome) | return false
  let some g := b.nets[i]? | return false
  -- The guest requests a byte even at EOF. A nonzero padding byte must
  -- leave the architectural result and the selected branch unchanged.
  let .ok eof := runBook b .empty 40 | return false
  unless eof.output.data == #[9] && checkTrace b [] eof do return false
  for byte in [0,1] do
    let bs : ByteArray := ⟨#[byte]⟩
    let .ok t := runBook b bs 40 | return false
    unless checkTrace b [byte] t do return false
    unless t.output.data == #[if byte == 0 then 9 else 7] &&
        accepts b [byte] t.output.data.toList t.visits do return false
    -- The premise of `cfgBook_complete` on a path through either arm, and on no path through the other.
    let path := fun (x : UInt8) => instructionPath b 40 (diamond.initState [x.toBitVec])
    unless checkLaneBudget b t.output.data.toList 40 (firstFrame b bs) (path byte) &&
      !checkLaneBudget b t.output.data.toList 40 (firstFrame b bs) (path (byte ^^^ 1)) do return false
    unless t.visits.any (fun v => match v with
      | .fast j taken => j == i && taken == (byte == 0)
      | _ => false) do return false
    let flipped := t.visits.map fun v => match v with
      | .fast j taken => Visit.fast j (if j == i then !taken else taken)
      | .one pc => .one pc
    if accepts b [byte] t.output.data.toList flipped then return false
  -- Disabled lanes can carry arbitrary registers. Exercise an independent
  -- branch with no preceding load so the comparison sees nonzero advice.
  let s : Superblock :=
    ⟨0x1000,[⟨0x1000,.branch .beq 5 0 12,4⟩],
      some ⟨[⟨0x1004,.store .sb 2 6 0,4⟩,⟨0x1008,.jal 0 8,4⟩],
        [⟨0x100c,.store .sb 2 7 0,4⟩],0x1010⟩⟩
  let words := (Array.replicate 81 (0#64)).set! (Gate.reg 5) 1
  let f := s.compile.execute {elf := diamond, input := .empty, text := #[], words}
  return f.trace.isEmpty && s.compile.valid f.words && g.valid (Array.replicate g.size 0)

#guard bothArms

private def image : Elf :=
  ⟨true,0x1000,[⟨0x3000,⟨#[0x81,2,3,4,5,6,7,0x98]⟩,8,4⟩]⟩

private def compareStep (ins : Instr) (x y : Word) (len : Word := 4) : Bool := Id.run do
  let t : TextRow := ⟨0x1000,ins,len⟩
  let w := ((initial image 0).set! (Gate.reg 5) x).set! (Gate.reg 6) y
  let f := R_step.execute {elf := image, input := .empty, text := t.words, words := w}
  let s : State := ⟨t.pc,fun i => w[Gate.reg i.val]!,image.imageByte,[],[],.running⟩
  let u := execLen len ins s
  unless !f.bad && R_step.valid f.words && f.atW 40 == u.pc && f.atW 73 == BitVec.ofNat 64 f.trace.size
    do return false
  for i in [1:32] do
    unless f.atW (40+i) == u.reg (Fin.ofNat 32 i) do return false
  for k in [alignBase x, alignBase x + 8] do
    unless f.cells[k]?.getD (image.cell k) == u.mem.read64 k do return false
  return true

private def allWidths : Bool := Id.run do
  for d in [:8] do
    let x := (0xfffffffffffffff8#64) + BitVec.ofNat 64 d
    let y := 0xfe0133456789abcd#64
    for w in [SWidth.sb,.sh,.sw,.sd] do
      unless compareStep (.store w 5 6 0) x y do return false
    for o in [LOp.lb,.lh,.lw,.ld,.lbu,.lhu,.lwu] do
      for base in [0x2ff8,0x3000] do
        unless compareStep (.load o 5 5 0) (base + BitVec.ofNat 64 d) y do return false
  return true

#guard allWidths

private def arithmetic : Bool := Id.run do
  for (x,y) in ([(0,0),(0x8000000000000000,~~~0),(0x80000000,~~~0),
      (~~~0,0),(0x81472536fda97531,0x23562fefeadbcdef),(123,~~~6)] : List (Word × Word)) do
    for o in [MOp.mul,.mulh,.mulhsu,.mulhu,.div,.divu,.rem,.remu] do
      unless compareStep (.mul o 5 5 6) x y do return false
    for o in [MWOp.mulw,.divw,.divuw,.remw,.remuw] do
      unless compareStep (.mulw o 6 5 6) x y do return false
    for o in [ROp.add,.sub,.sll,.slt,.sltu,.xor,.srl,.sra,.or,.and] do
      unless compareStep (.rtype o 6 5 6) x y do return false
    for o in [RWOp.addw,.subw,.sllw,.srlw,.sraw] do
      unless compareStep (.rtypew o 5 5 6) x y do return false
    for o in [BOp.beq,.bne,.blt,.bge,.bltu,.bgeu] do
      unless compareStep (.branch o 5 6 0x1ffa) x y do return false
    unless compareStep (.jalr 5 5 0xfff) x y && compareStep (.jalr 1 5 0) x y 2 do return false
  return true

#guard arithmetic

end RvLift.Cfg.Examples
