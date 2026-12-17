import RvLift.Isa.StepLemmas
import RvLift.Arx.Bits
import Dsig.Compiler.ArxReloc

/-!
# Lifting a straight-line region of RV64IM code into an `Arx.Prog 64`

A **region** is the path the machine takes from a pc through `n` instructions when each
conditional branch on it goes the way a list of directions says (a basic block, or a loop body
unrolled `k` times with its back edge taken). `lift` runs the region symbolically and writes one
straight-line program (`Dsig.Compiler.Arx.Prog 64`) whose inputs are the registers and stack
slots the region reads before it writes them (`Cfg.srcs`) and whose registers carry every value
the region computes. What the lifter knows about each value is a `Sym`:

* `const c`: the value is `c` (immediates, `lui`, `auipc`, link addresses, and every operation
  on constants, folded);
* `frame c`: the stack pointer at entry plus `c` (stack addresses: `x2` at entry is `frame 0`);
* `reg r nz`: program register `r`, whose bits outside the mask `nz` are zero;
* `init r`: machine register `r` as it was at entry, never read by the region.

Loads and stores of eight bytes at stack addresses are **forwarded**: the stack slots the region
writes are a list of (offset, value) and a load reads the last value stored at its offset, or,
for a slot not yet written, an input word. Every offset a region touches is one of `Cfg.slots`,
any two of which are eight bytes apart or equal, so slots never partly overlap.

Each instruction becomes a few ops. XOR, shifts by a constant, the sign extension of the W
instructions, AND with a constant and the OR of operands whose possibly-set bits are disjoint
(the masks: `slli` then `srliw` then `or` is a rotation) are linear and cost no advice word; an
addition, a subtraction, an unsigned comparison and the AND or OR of two registers cost one. A
conditional branch becomes a **condition register**, which must be `1` for the region to go the
listed way. Instructions the lifter does not take (variable shifts, signed comparisons, other
loads and stores, products, `ecall`) end it: `lift` returns `none`.

`RvLift.Arx.Sound` proves that the program's values are the machine's.
-/

namespace RvLift.Arx

open RvLift.Isa
open Dsig.Compiler.Arx (Op Sh Prog)

abbrev AOp := Op 64

/-- What the lifter knows about a value. -/
inductive Sym where
  | const (c : Word)
  | frame (c : Word)
  | reg (r : Nat) (nz : Word)
  | init (r : Reg)
  deriving DecidableEq, Repr, Inhabited

/-- An input word: a machine register at entry, or the eight bytes at `sp + o` at entry. -/
inductive Src where
  | reg (r : Reg)
  | slot (o : Word)
  deriving DecidableEq, Repr, Inhabited

def ones : Word := BitVec.allOnes 64

/-- The ops written so far after `nin` inputs; the next op's register is `nin + ops.size`. -/
structure B where
  nin : Nat
  ops : Array AOp

/-- Append an op; its register. -/
def B.push (b : B) (op : AOp) : B × Nat := (⟨b.nin, b.ops.push op⟩, b.nin + b.ops.size)

/-- Append an op whose register has the bits of `nz` at most. -/
def B.emit (b : B) (op : AOp) (nz : Word) : B × Sym :=
  let (b', r) := b.push op
  (b', .reg r nz)

/-! ## One operation on `Sym`s -/

/-- `x + c` for a constant `c`. -/
def B.addc (b : B) (i : Nat) (m c : Word) : B × Sym :=
  if c = 0 then (b, .reg i m)
  else if m &&& c = 0 then b.emit (.lin c [(i, .id)]) (m ||| c)
  else b.emit (.addc i c) ones

def B.add (b : B) : Sym → Sym → Option (B × Sym)
  | .const x, .const y => some (b, .const (x + y))
  | .frame x, .const y => some (b, .frame (x + y))
  | .const x, .frame y => some (b, .frame (x + y))
  | .reg i m, .const c => some (b.addc i m c)
  | .const c, .reg i m => some (b.addc i m c)
  | .reg i m, .reg j n =>
    if m &&& n = 0 then some (b.emit (.lin 0 [(i, .id), (j, .id)]) (m ||| n))
    else some (b.emit (.add i j) ones)
  | _, _ => none

/-- A register holding the value: itself, or a constant written by a `lin`. -/
def B.asReg (b : B) : Sym → Option (B × Nat)
  | .reg i _ => some (b, i)
  | .const c => some (b.push (.lin c []))
  | _ => none

/-- An advised op on two registers holding the values. -/
def B.op2 (b : B) (x y : Sym) (mk : Nat → Nat → AOp) (nz : Word) : Option (B × Sym) := do
  let (b, i) ← b.asReg x
  let (b, j) ← b.asReg y
  some (b.emit (mk i j) nz)

def B.sub (b : B) : Sym → Sym → Option (B × Sym)
  | .const x, .const y => some (b, .const (x - y))
  | .frame x, .const y => some (b, .frame (x - y))
  | .frame x, .frame y => some (b, .const (x - y))
  | .reg i m, .const c => some (b.addc i m (-c))
  | x, y => b.op2 x y .sub ones

def B.xor (b : B) : Sym → Sym → Option (B × Sym)
  | .const x, .const y => some (b, .const (x ^^^ y))
  | .reg i m, .const c | .const c, .reg i m =>
    if c = 0 then some (b, .reg i m) else some (b.emit (.lin c [(i, .id)]) (m ||| c))
  | .reg i m, .reg j n => some (b.emit (.lin 0 [(i, .id), (j, .id)]) (m ||| n))
  | _, _ => none

/-- `x ∨ c`: `x` itself when `c` is zero, `x ⊕ c` when `x`'s bits avoid `c`, else
`(x ∧ ¬c) ⊕ c`. -/
def B.orc (b : B) (i : Nat) (m c : Word) : B × Sym :=
  if c = 0 then (b, .reg i m)
  else if m &&& c = 0 then b.emit (.lin c [(i, .id)]) (m ||| c)
  else
    let (b, t) := b.push (.andc i (~~~c))
    b.emit (.lin c [(t, .id)]) (m ||| c)

def B.or (b : B) : Sym → Sym → Option (B × Sym)
  | .const x, .const y => some (b, .const (x ||| y))
  | .reg i m, .const c | .const c, .reg i m => some (b.orc i m c)
  | .reg i m, .reg j n =>
    if m &&& n = 0 then some (b.emit (.lin 0 [(i, .id), (j, .id)]) (m ||| n))
    else
      let (b, t) := b.push (.andx i j i)
      some (b.emit (.lin 0 [(t, .id), (j, .id)]) (m ||| n))
  | _, _ => none

/-- `x ∧ c`: zero when `x`'s bits avoid `c`, `x` when they lie inside it, else `andc`. -/
def B.andc (b : B) (i : Nat) (m c : Word) : B × Sym :=
  if m &&& c = 0 then (b, .const 0)
  else if m &&& ~~~c = 0 then (b, .reg i m)
  else b.emit (.andc i c) (m &&& c)

def B.and (b : B) : Sym → Sym → Option (B × Sym)
  | .const x, .const y => some (b, .const (x &&& y))
  | .reg i m, .const c | .const c, .reg i m => some (b.andc i m c)
  | .reg i m, .reg j n =>
    if m &&& n = 0 then some (b, .const 0)
    else
      let (b, z) := b.push (.lin 0 [])
      some (b.emit (.andx i j z) (m &&& n))
  | _, _ => none

/-- `x ≪ k`, `k < 64`. -/
def B.shl (b : B) (k : Nat) : Sym → Option (B × Sym)
  | .const x => some (b, .const (x <<< k))
  | .reg i m => if k = 0 then some (b, .reg i m) else some (b.emit (.lin 0 [(i, .shl k)]) (m <<< k))
  | _ => none

/-- `x ≫ k` (logical), `k < 64`. -/
def B.shr (b : B) (k : Nat) : Sym → Option (B × Sym)
  | .const x => some (b, .const (x >>> k))
  | .reg i m => if k = 0 then some (b, .reg i m) else some (b.emit (.lin 0 [(i, .shr k)]) (m >>> k))
  | _ => none

/-- `x` shifted right arithmetically by `k < 64`. -/
def B.sar (b : B) (k : Nat) : Sym → Option (B × Sym)
  | .const x => some (b, .const (x.sshiftRight k))
  | .reg i m => if k = 0 then some (b, .reg i m) else some (b.emit (.sar i k) (m.sshiftRight k))
  | _ => none

/-- `x ≪ (32 + k)` then shifted right arithmetically by `32 + j`: the W instructions' shapes
(`sext32 (lo32 x)`, `slliw`, `sraiw`), `k, j < 32`. -/
def B.shlSar (b : B) (k j : Nat) : Sym → Option (B × Sym)
  | .const x => some (b, .const ((x <<< (32 + k)).sshiftRight (32 + j)))
  | .reg i m =>
    let (b, t) := b.push (.lin 0 [(i, .shl (32 + k))])
    some (b.emit (.sar t (32 + j)) ((m <<< (32 + k)).sshiftRight (32 + j)))
  | _ => none

/-- `(x ≪ 32) ≫ (32 + k)` (`srliw` for `1 ≤ k < 32`). -/
def B.shlShr (b : B) (k : Nat) : Sym → Option (B × Sym)
  | .const x => some (b, .const ((x <<< 32) >>> (32 + k)))
  | .reg i m =>
    let (b, t) := b.push (.lin 0 [(i, .shl 32)])
    some (b.emit (.lin 0 [(t, .shr (32 + k))]) ((m <<< 32) >>> (32 + k)))
  | _ => none

/-- `1` when `x < y` unsigned, else `0`. -/
def B.ltu (b : B) : Sym → Sym → Option (B × Sym)
  | .const x, .const y => some (b, .const (bit (x.ult y)))
  | x, y => b.op2 x y .ltu 1

/-- `1` when `x ≠ y`, else `0`: `0 < x ⊕ y` unsigned. -/
def B.ne (b : B) (x y : Sym) : Option (B × Sym) := do
  let (b, z) ← b.xor x y
  b.ltu (.const 0) z

/-- `1 ⊕ x` for a value that is `0` or `1`. -/
def B.not1 (b : B) (x : Sym) : Option (B × Sym) := b.xor x (.const 1)

/-- `1` when the branch condition holds, else `0`. -/
def B.cond (b : B) (op : BOp) (x y : Sym) : Option (B × Sym) :=
  match op with
  | .bne => b.ne x y
  | .beq => do let (b, q) ← b.ne x y; b.not1 q
  | .bltu => b.ltu x y
  | .bgeu => do let (b, q) ← b.ltu x y; b.not1 q
  | _ => none

/-! ## The region -/

/-- What the lifter needs besides the code: the program's inputs and every stack offset the
region touches. -/
structure Cfg where
  code : Word → BitVec 32
  srcs : List Src
  slots : List Word

/-- Two eight-byte ranges at `a` and `b` do not overlap (in the ring of addresses). -/
def apartB (a b : Word) : Bool := decide (8 ≤ (a - b).toNat ∧ 8 ≤ (b - a).toNat)

/-- Any two offsets are equal or eight bytes apart. -/
def slotsOk (S : List Word) : Bool := S.all fun a => S.all fun c => a == c || apartB a c

structure St where
  pc : Word
  regs : Reg → Sym
  /-- The stack slots written so far: distinct offsets and their values. -/
  log : List (Word × Sym)
  b : B
  /-- Registers that must be `1`: one per conditional branch. -/
  conds : Array Nat
  /-- The pcs of the instructions lifted, in order. -/
  pcs : Array Word

/-- A register as an operand: `x0` is zero. -/
def St.rd (σ : St) (r : Reg) : Sym := if r = 0 then .const 0 else σ.regs r

/-- Write `rd`; a write to `x0` is dropped. -/
def St.set (σ : St) (rd : Reg) (y : Sym) : St :=
  if rd = 0 then σ else { σ with regs := fun r => if r = rd then y else σ.regs r }

/-- The value stored at offset `o`: the log's, else the input word of that slot. -/
def St.load (σ : St) (srcs : List Src) (o : Word) : Option Sym :=
  match σ.log.find? (·.1 = o) with
  | some e => some e.2
  | none => if Src.slot o ∈ srcs then some (.reg (srcs.idxOf (.slot o)) ones) else none

/-- Store `y` at offset `o`: replace the slot's value, or add the slot. -/
def updLog (log : List (Word × Sym)) (o : Word) (y : Sym) : List (Word × Sym) :=
  if log.any (·.1 = o) then log.map fun e => if e.1 = o then (o, y) else e else log ++ [(o, y)]

/-- An instruction that writes `rd` and falls through (an integer operation, `lui`, `auipc`):
`rd` and the lifted value. `none` for every other instruction and for operations the lifter does
not take. -/
def St.alu (σ : St) : Instr → Option (Reg × B × Sym)
  | .rtype op rd rs1 rs2 =>
    let x := σ.rd rs1
    let y := σ.rd rs2
    (match op with
      | .add => σ.b.add x y
      | .sub => σ.b.sub x y
      | .xor => σ.b.xor x y
      | .or => σ.b.or x y
      | .and => σ.b.and x y
      | .sltu => σ.b.ltu x y
      | _ => none).map fun p => (rd, p)
  | .itype op rd rs1 imm =>
    let x := σ.rd rs1
    let c : Sym := .const (imm.signExtend 64)
    (match op with
      | .addi => σ.b.add x c
      | .xori => σ.b.xor x c
      | .ori => σ.b.or x c
      | .andi => σ.b.and x c
      | .sltiu => σ.b.ltu x c
      | .slti => none).map fun p => (rd, p)
  | .shiftiop op rd rs1 sh =>
    let x := σ.rd rs1
    (match op with
      | .slli => σ.b.shl sh.toNat x
      | .srli => σ.b.shr sh.toNat x
      | .srai => σ.b.sar sh.toNat x).map fun p => (rd, p)
  | .rtypew op rd rs1 rs2 =>
    let x := σ.rd rs1
    let y := σ.rd rs2
    (match op with
      | .addw => (σ.b.add x y).bind fun p => p.1.shlSar 0 0 p.2
      | .subw => (σ.b.sub x y).bind fun p => p.1.shlSar 0 0 p.2
      | _ => none).map fun p => (rd, p)
  | .shiftiwop op rd rs1 sh =>
    let x := σ.rd rs1
    (match op with
      | .slli => σ.b.shlSar sh.toNat 0 x
      | .srli => if sh.toNat = 0 then σ.b.shlSar 0 0 x else σ.b.shlShr sh.toNat x
      | .srai => σ.b.shlSar 0 sh.toNat x).map fun p => (rd, p)
  | .addiw rd rs1 imm =>
    ((σ.b.add (σ.rd rs1) (.const (imm.signExtend 64))).bind fun p => p.1.shlSar 0 0 p.2).map fun p => (rd, p)
  | .utype .lui rd imm => some (rd, σ.b, .const (uimm imm))
  | .utype .auipc rd imm => some (rd, σ.b, .const (σ.pc + uimm imm))
  | _ => none

/-- Write `rd`, then go to `pc'`. -/
def St.wrTo (σ : St) (rd : Reg) (b : B) (y : Sym) (pc' : Word) : St :=
  { ({ σ with b := b }.set rd y) with pc := pc' }

/-- After an instruction that writes `rd` the value `y` and falls through. -/
def St.wr (σ : St) (rd : Reg) (b : B) (y : Sym) : St := σ.wrTo rd b y (σ.pc + 4)

/-- `1` exactly when the branch goes the way `d` says. -/
def B.dirCond (b : B) (op : BOp) (x y : Sym) (d : Bool) : Option (B × Sym) :=
  (b.cond op x y).bind fun p => if d then some p else p.1.not1 p.2

/-- Continue at `pc'` after a branch whose condition register is `p`. -/
def St.branchTo (σ : St) (p : B × Sym) (pc' : Word) : Option St :=
  match p.2 with
  | .const c => if c = 1 then some { σ with b := p.1, pc := pc' } else none
  | .reg r _ => some { σ with b := p.1, pc := pc', conds := σ.conds.push r }
  | _ => none

/-- A conditional branch taken (`d`) or not: its condition register, or nothing when the
condition is a constant that goes that way. -/
def St.branch (σ : St) (op : BOp) (rs1 rs2 : Reg) (imm : BitVec 13) (d : Bool) : Option St :=
  if d && !aligned4 (σ.pc + imm.signExtend 64) then none else
  (σ.b.dirCond op (σ.rd rs1) (σ.rd rs2) d).bind fun p =>
    σ.branchTo p (if d then σ.pc + imm.signExtend 64 else σ.pc + 4)

/-- An instruction's effect on the lifter's state, and the directions left. -/
def liftInstr (cfg : Cfg) (σ : St) (i : Instr) (dirs : List Bool) : Option (St × List Bool) :=
  match i with
  | .jal rd imm =>
    if aligned4 (σ.pc + imm.signExtend 64) then
      some (σ.wrTo rd σ.b (.const (σ.pc + 4)) (σ.pc + imm.signExtend 64), dirs)
    else none
  | .jalr rd rs1 imm =>
    match σ.rd rs1 with
    | .const c =>
      if aligned4 ((c + imm.signExtend 64) &&& ~~~1) then
        some (σ.wrTo rd σ.b (.const (σ.pc + 4)) ((c + imm.signExtend 64) &&& ~~~1), dirs)
      else none
    | _ => none
  | .branch op rs1 rs2 imm =>
    match dirs with
    | [] => none
    | d :: dirs' => (σ.branch op rs1 rs2 imm d).map fun σ' => (σ', dirs')
  | .load .ld rd rs1 imm =>
    match σ.rd rs1 with
    | .frame c =>
      if c + imm.signExtend 64 ∈ cfg.slots then
        (σ.load cfg.srcs (c + imm.signExtend 64)).map fun y => (σ.wr rd σ.b y, dirs)
      else none
    | _ => none
  | .store .sd rs1 rs2 imm =>
    match σ.rd rs1 with
    | .frame c =>
      if c + imm.signExtend 64 ∈ cfg.slots then
        some ({ σ with log := updLog σ.log (c + imm.signExtend 64) (σ.rd rs2), pc := σ.pc + 4 }, dirs)
      else none
    | _ => none
  | .fence => some ({ σ with pc := σ.pc + 4 }, dirs)
  | _ => (σ.alu i).map fun (rd, b, y) => (σ.wr rd b y, dirs)

/-- Fetch, check and lift the instruction at the pc. -/
def liftOne (cfg : Cfg) (σ : St) (dirs : List Bool) : Option (St × List Bool) :=
  if aligned4 σ.pc then
    match decode (cfg.code σ.pc) with
    | some i => liftInstr cfg { σ with pcs := σ.pcs.push σ.pc } i dirs
    | none => none
  else none

/-- `n` instructions from `σ`. -/
def liftN (cfg : Cfg) : Nat → St → List Bool → Option (St × List Bool)
  | 0, σ, dirs => some (σ, dirs)
  | n + 1, σ, dirs => do
    let (σ', dirs') ← liftOne cfg σ dirs
    liftN cfg n σ' dirs'

/-- The lifter's state at the region's start: `x0` is zero, `x2` the frame, each input register
its input word, every other register as it was. -/
def St.start (cfg : Cfg) (pc : Word) : St where
  pc := pc
  regs := fun r =>
    if r = 0 then .const 0
    else if r = 2 then .frame 0
    else if Src.reg r ∈ cfg.srcs then .reg (cfg.srcs.idxOf (.reg r)) ones
    else .init r
  log := []
  b := ⟨cfg.srcs.length, #[]⟩
  conds := #[]
  pcs := #[]

/-- A lifted region. -/
structure Lifted where
  cfg : Cfg
  /-- The lifter's state after the region. -/
  fin : St
  prog : Prog 64

/-- A register's output: the register itself among the program's outputs. -/
def symOut : Sym → List Nat
  | .reg r _ => [r]
  | _ => []

/-- The program's outputs: the condition registers, then each register the region leaves in a
machine register or a stack slot (once). -/
def outputsOf (σ : St) : List Nat :=
  let rs := ((List.finRange 32).flatMap fun r => symOut (σ.rd r)) ++ σ.log.flatMap (fun e => symOut e.2)
  σ.conds.toList ++ rs.eraseDups

/-- Lift `n` instructions from `pc` along `dirs` (every direction used). -/
def lift (cfg : Cfg) (pc : Word) (n : Nat) (dirs : List Bool) : Option Lifted :=
  if slotsOk cfg.slots then
    match liftN cfg n (St.start cfg pc) dirs with
    | some (σ, []) => some ⟨cfg, σ, ⟨cfg.srcs.length, σ.b.ops.toList, outputsOf σ⟩⟩
    | _ => none
  else none

end RvLift.Arx
