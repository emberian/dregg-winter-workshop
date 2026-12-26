-- SPDX-License-Identifier: AGPL-3.0-or-later
import RvLift.Cfg.Ports

/-!
One fallback template for every legal text entry. Tags are indices in ops.
Immediate ALU instructions use x0 as their second source and the ALU reads
rs2 + imm. Branches, stores, jumps and loads keep their own displacement.
The original length remains in the text lookup, including for C.JALR.
-/
namespace RvLift.Cfg
open RvLift.Isa

structure TextRow where
  pc : Word
  ins : Instr
  len : Word
  deriving Repr, DecidableEq

inductive Op where
  | r (op : ROp)
  | rw (op : RWOp)
  | m (op : MOp)
  | mw (op : MWOp)
  | branch (op : BOp)
  | load (op : LOp)
  | store (op : SWidth)
  | lui | auipc | jal | jalr | fence | ecall | ebreak
  deriving Repr, DecidableEq, Inhabited

def ops : List Op :=
  ([.add,.sub,.sll,.slt,.sltu,.xor,.srl,.sra,.or,.and].map Op.r) ++
  ([.addw,.subw,.sllw,.srlw,.sraw].map Op.rw) ++
  ([.mul,.mulh,.mulhsu,.mulhu,.div,.divu,.rem,.remu].map Op.m) ++
  ([.mulw,.divw,.divuw,.remw,.remuw].map Op.mw) ++
  ([.beq,.bne,.blt,.bge,.bltu,.bgeu].map Op.branch) ++
  ([.lb,.lh,.lw,.ld,.lbu,.lhu,.lwu].map Op.load) ++
  ([.sb,.sh,.sw,.sd].map Op.store) ++ [.lui,.auipc,.jal,.jalr,.fence,.ecall,.ebreak]

def Op.tag (op : Op) : Nat := ops.idxOf op + 1

structure Fields where
  op : Op
  rd : Reg := 0
  rs1 : Reg := 0
  rs2 : Reg := 0
  imm : Word := 0

def unpack : Instr → Fields
  | .rtype o d a b => ⟨.r o,d,a,b,0⟩
  | .rtypew o d a b => ⟨.rw o,d,a,b,0⟩
  | .itype o d a i =>
    let r := match o with
      | .addi => ROp.add | .slti => .slt | .sltiu => .sltu
      | .andi => .and | .ori => .or | .xori => .xor
    ⟨.r r,d,a,0,i.signExtend 64⟩
  | .shiftiop o d a i =>
    let r := match o with | .slli => ROp.sll | .srli => .srl | .srai => .sra
    ⟨.r r,d,a,0,i.setWidth 64⟩
  | .shiftiwop o d a i =>
    let r := match o with | .slli => RWOp.sllw | .srli => .srlw | .srai => .sraw
    ⟨.rw r,d,a,0,i.setWidth 64⟩
  | .addiw d a i => ⟨.rw .addw,d,a,0,i.signExtend 64⟩
  | .utype o d i => ⟨if o == .lui then .lui else .auipc,d,0,0,uimm i⟩
  | .jal d i => ⟨.jal,d,0,0,i.signExtend 64⟩
  | .jalr d a i => ⟨.jalr,d,a,0,i.signExtend 64⟩
  | .branch o a b i => ⟨.branch o,0,a,b,i.signExtend 64⟩
  | .load o d a i => ⟨.load o,d,a,0,i.signExtend 64⟩
  | .store o a b i => ⟨.store o,0,a,b,i.signExtend 64⟩
  | .mul o d a b => ⟨.m o,d,a,b,0⟩
  | .mulw o d a b => ⟨.mw o,d,a,b,0⟩
  | .fence => {op := .fence}
  | .ecall => {op := .ecall}
  | .ebreak => {op := .ebreak}

def TextRow.words (t : TextRow) : Array Word :=
  let f := unpack t.ins
  #[t.pc, BitVec.ofNat 64 f.op.tag, BitVec.ofNat 64 f.rd.val, BitVec.ofNat 64 f.rs1.val,
    BitVec.ofNat 64 f.rs2.val, f.imm, t.len]

namespace Gate

def branch (o : BOp) (x y : Wire) : Build Wire := do
  match o with
  | .beq => eq x y
  | .bne => inv (← eq x y)
  | .blt => lt x y true
  | .bge => inv (← lt x y true)
  | .bltu => lt x y
  | .bgeu => inv (← lt x y)

/-- Common ALU for the specialized regions and R_step. M-extension
quotients/remainders are handled together in R_step. -/
def alu (o : Op) (x y : Wire) : Build Wire := do
  match o with
  | .r .add => add x y
  | .r .sub => sub x y
  | .r .and => band x y
  | .r .or => bor x y
  | .r .xor => bx x y
  | .r .slt => lt x y true
  | .r .sltu => lt x y
  | .r .sll => barrel .slli x y
  | .r .srl => barrel .srli x y
  | .r .sra => barrel .srai x y
  | .rw .addw => sext (← add x y) 32
  | .rw .subw => sext (← sub x y) 32
  | .rw .sllw => sext (← barrel .slli x y 5) 32
  | .rw .srlw => sext (← barrel .srli (← mask x 0xffffffff) y 5) 32
  | .rw .sraw => barrel .srai (← sext x 32) y 5
  | .m .mul => return (← mul x y).1
  | .mw .mulw => sext (← mul x y).1 32
  | .m .mulhu => return (← mul x y).2
  | .m .mulh | .m .mulhsu =>
    let hi ← sub (← mul x y).2 (← band (← arith x 63) y)
    if o == .m .mulh then sub hi (← band (← arith y 63) x) else return hi
  | _ => return zero

/-- Dispatch masks, indexed by the low n bits of an authenticated field.
Each mask is either zero or all ones. Disabled lanes get only zeros. -/
def masks (idx : Wire) (n : Nat) : Build (Array Wire) := do
  let mut ms := #[ones]
  for i in [:n] do
    let m ← neg (← mask (← right idx i) 1)
    let mut low := #[]
    let mut high := #[]
    for p in ms do
      let h ← band p m
      high := high.push h
      low := low.push (← bx p h)
    ms := low ++ high
  return ms

def pickReg (idx : Wire) : Build Wire := do
  let ms ← masks idx 5
  let mut v := zero
  for i in [1:32] do v ← bx v (← band ms[i]! (reg i))
  return v

def oneOf (ms : Array Wire) (os : List Op) : Build Wire := do
  let mut m := zero
  for o in os do m ← bx m ms[o.tag]!
  mask m 1

/-- Read and write occupy one lane per byte. Repeat the same authenticated
pc with io_idx+1 until the requested count or EOF. A zero length (or EOF
on entry) completes in one lane without opening memory or either stream. -/
def fallback : Build Unit := do
  start
  let mut fields := #[]
  for j in [1:7] do
    let w ← fresh fun f => f.text[j]!
    fields := fields.push w
  modify fun g => {g with text := g.text.push ([en,en,1] ++ fields.toList)}
  let ms ← masks fields[0]! 6
  let dst ← masks fields[1]! 5
  let x ← pickReg fields[2]!
  let y ← pickReg fields[3]!
  let imm := fields[4]!
  let fall ← add 1 fields[5]!
  let target ← add 1 imm
  let addr ← add x imm
  let operand ← add y imm
  let sys ← oneOf ms [.ecall]
  same (← oneOf ms [.ebreak]) zero
  let halt ← band sys (← eqC (reg 17) ABI.callExit)
  let rd ← band sys (← eqC (reg 17) ABI.callRead)
  let wr ← band sys (← eqC (reg 17) ABI.callWrite)
  let mark ← band sys (← eqC (reg 17) ABI.callMarker)
  same sys (← bx (← bx halt mark) (← bx rd wr))
  same (← gated rd (reg 10)) zero
  same (← gated wr (reg 10)) wr
  same (← gated (← inv (← bx rd wr)) 37) zero
  let want ← lt 37 (reg 12)
  let takeIn ← band rd (← band want (← lt 35 38))
  let putOut ← band wr want
  let io ← bx takeIn putOut
  let doneBytes ← add 37 io true
  let remaining ← lt doneBytes (reg 12)
  let moreIn ← band takeIn (← lt (← add 35 takeIn true) 38)
  let more ← band remaining (← bx moreIn putOut)
  let byte ← fresh fun f => (f.input[(f.atW 35).toNat]?.getD 0).toBitVec.setWidth 64
  modify fun g => {g with ins := g.ins.push [takeIn,35,byte]}
  let mut load := putOut
  let mut store := takeIn
  let mut width ← gated io (← lit 255)
  for o in ops do
    match o with
    | .load l =>
      load ← bx load (← mask ms[o.tag]! 1)
      width ← bx width (← mask ms[o.tag]! (widthMask l.width.bytes))
    | .store s =>
      store ← bx store (← mask ms[o.tag]! 1)
      width ← bx width (← mask ms[o.tag]! (widthMask s.bytes))
    | _ => pure ()
  let ptr ← mux io (← add (reg 11) 37) addr
  let raw ← access (← bx load store) store ptr width (← mux takeIn byte y)
  let out ← mask raw 255
  modify fun g => {g with outs := g.outs.push [putOut,36,out]}
  act fun f => if f.atW putOut == 0 then f else
    {f with output := f.output.push (f.atW out).toNat.toUInt8}
  let signed ← oneOf ms [.m .div,.m .rem,.mw .divw,.mw .remw]
  let narrow ← oneOf ms [.mw .divw,.mw .remw,.mw .divuw,.mw .remuw]
  let rem ← oneOf ms [.m .rem,.m .remu,.mw .remw,.mw .remuw]
  let divResult ← divide x y signed narrow rem
  let mut taken ← oneOf ms [.jal]
  let mut result := zero
  for o in ops do
    let m := ms[o.tag]!
    match o with
    | .branch b => taken ← bx taken (← band m (← branch b x y))
    | .store _ | .fence | .ecall | .ebreak => pure ()
    | _ =>
      let v ← match o with
        | .load l => ext l raw
        | .jal | .jalr => pure fall
        | .lui => pure imm
        | .auipc => pure target
        | .m .div | .m .divu | .m .rem | .m .remu
        | .mw .divw | .mw .divuw | .mw .remw | .mw .remuw => pure divResult
        | _ => alu o x operand
      result ← bx result (← band m v)
  let basePc ← mux taken target fall
  let jumpPc ← mux (← oneOf ms [.jalr]) (← mask addr (~~~1)) basePc
  let next ← mux (← bx more halt) 1 jumpPc
  let mut xs := regs
  for i in [1:32] do
    let v ← bx (reg i) (← band dst[i]! (← bx result (reg i)))
    xs := xs.set! i v
  let finishRead ← band rd (← inv more)
  xs := xs.set! 10 (← mux finishRead doneBytes xs[10]!)
  finish next xs halt (← gated halt (reg 10)) (← gated more doneBytes) takeIn putOut

end Gate

def R_step : Net := (Gate.fallback.run {}).2

end RvLift.Cfg
