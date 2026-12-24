import RvLift.Isa.StepLemmas
import RvLift.Isa.Sem
import RvLift.Arx.Arith
import Dsig.Compiler.ArxReloc
import Std.Data.HashMap

/-!
# Lifting a straight-line region of RV64IM code into an `Arx.Prog 64`

A **region** is the path the machine takes from a pc through `n` steps when each
conditional branch on it goes the way a list of directions says (a basic block, or a loop body
unrolled `k` times with its back edge taken). A step is an instruction, or a branch with both of its arms up to
where they meet (`Cfg.forks`, `liftFork`), which takes no direction. `lift` runs the region symbolically and writes one
straight-line program (`Dsig.Compiler.Arx.Prog 64`) whose inputs are the registers and memory
words the region reads before it writes them (`Cfg.srcs`) and whose registers carry every value
the region computes. Registers whose values at entry are known (`Cfg.known`: the stack pointer,
a return address) start as constants, so stack addresses are constants. What the lifter knows
about each value is a `Sym`:

* `const c`: the value is `c` (immediates, `lui`, `auipc`, link addresses, stack addresses, and
  every operation on constants, folded);
* `reg r nz`: program register `r`, whose bits outside the mask `nz` are zero;
* `init r`: machine register `r` as it was at entry, never read by the region;
* `off r m c w`: register `r` (mask `m`) plus the constant `c`, and when `w` the low 32 bits of
  that sum sign-extended (`offVal`). Adding a constant (`addi`, `addiw`, `mv`) writes no op: the
  sum is written (`B.force`) only where an operation reads it, or at the region's end.

Loads and stores at constant addresses are **forwarded**: the stores the region made are a list
of records (address, width, value), newest last (`St.log`, `Rec`); a store drops the records it
covers. A load whose bytes all lie in
the newest record that shares a byte with it reads that record's value, shifted and extended; a
load that shares no byte with any record reads the program's read-only bytes (`Cfg.rom`, the
ELF's text and data) or the input word that holds its bytes (`Src.mem`, eight bytes of the entry memory). A `write`
call appends the bytes it names, read the same way, to the region's output (`St.out`); a marker
call does nothing.

Each instruction becomes a few ops. XOR, shifts by a constant, the sign extension of the W
instructions, AND with a constant and the OR of operands whose possibly-set bits are disjoint
(the masks: `slli` then `srliw` then `or` is a rotation) are linear and cost no advice word; an
addition, a subtraction, an unsigned comparison and the AND or OR of two registers cost one. A
conditional branch becomes a **condition register**, which must be `1` for the region to go the
listed way. A branch that goes the way of a lazy sum differing from a constant (a counter tested against zero, a
pointer against its end) writes
no op: it is a **pending condition**, on the register that the sum's register is itself a constant more
than (`B.root`), and at the region's end (`St.finish`) the pending
conditions on one register are checked together: the values they exclude form runs, consecutive or
evenly spaced, and one comparison per run (`B.chk`) says the register avoids the whole range.
A loop body unrolled `k` times checks its exit once, not `k`
times. A range is wider than what a spaced run excludes, so a program that skips over an excluded value
does not meet its own check: `rv-arx` runs the plan it wrote and says so. A product (`mul`, `mulhu`, `mulw`) is a `mul`, `mulhi` pair, the one row of the
multiplier that gives both words of the 128-bit product; the low and the high word of the same
operands share it (`B.prodPair`, through `B.find`, the lookup of an op already written); the signed
high words are that row less the operands the signs select (`B.mulhs`). A shift by a register is one
AND per bit of the amount that can be set (`B.barrel`). A division's quotient is a free input word
which two condition registers pin (`B.divide`): one multiplier row. An instruction the lifter does
not take (an access it can neither forward nor make through the port, an `ecall` of other than
constant arguments, `ebreak`) ends it: `lift` returns `none`.

An instruction is lifted from its meaning (`RvLift.Isa.sem`): `Term.sym` evaluates each of its
terms over the lifter's values (operators by `Op1.sym` / `Op2.sym`, the per-operator domain functions;
loads through `St.bytesAt`), and `St.liftSem` writes the result, the store and the continuation.
`liftCore` is `St.liftSem` of the meaning; the operand forcing (`St.forceRegs`) and the lazy
forms (`St.lazy`) stay in front of it. `RvLift.Arx.Sound` proves that the program's values are
the machine's.
-/

namespace RvLift.Arx

open RvLift.Isa
open Dsig.Compiler.Arx (Op Sh Prog)

abbrev AOp := Op 64

/-- What the lifter knows about a value. -/
inductive Sym where
  | const (c : Word)
  | reg (r : Nat) (nz : Word)
  | init (r : Reg)
  | off (r : Nat) (m c : Word) (w : Bool)
  deriving DecidableEq, Repr, Inhabited

/-- The value of `off r m c w` when register `r` holds `v`. -/
def offVal (v c : Word) (w : Bool) : Word := if w then sext32 (lo32 (v + c)) else v + c

/-- `off r m c w`, or the register itself when that adds nothing. -/
def mkOff (r : Nat) (m c : Word) (w : Bool) : Sym := if c = 0 ∧ w = false then .reg r m else .off r m c w

def Sym.isOff : Sym → Bool
  | .off .. => true
  | _ => false

/-- An input word: a machine register at entry, or the eight bytes at address `a` at entry. -/
inductive Src where
  | reg (r : Reg)
  | mem (a : Word)
  deriving DecidableEq, Repr, Inhabited

/-- The value a load writes to `rd` from the bytes it read, zero-extended to `x`. -/
def _root_.RvLift.Isa.LOp.ext : LOp → Word → Word
  | .lb, x => (x.setWidth 8).signExtend 64
  | .lh, x => (x.setWidth 16).signExtend 64
  | .lw, x => (x.setWidth 32).signExtend 64
  | .ld, x => x
  | .lbu, x => (x.setWidth 8).setWidth 64
  | .lhu, x => (x.setWidth 16).setWidth 64
  | .lwu, x => (x.setWidth 32).setWidth 64

/-- Byte `d` of `v`. -/
def byteOf (v : Word) (d : Nat) : BitVec 8 := v.extractLsb' (8 * d) 8

/-- A store: `w` bytes at address `a` of the value of `y`. -/
structure Rec (α : Type) where
  a : Word
  w : SWidth
  y : α
  deriving DecidableEq, Repr

def Rec.covers {α : Type} (r : Rec α) (x : Word) : Bool := (x - r.a).toNat < r.w.bytes

/-- Every byte of `r` is a byte of `r'`. -/
def Rec.within {α β : Type} (r : Rec α) (r' : Rec β) : Bool := (r.a - r'.a).toNat + r.w.bytes ≤ r'.w.bytes

/-- The `n` bytes from `a` may share a byte with the record's. -/
def Rec.overlaps {α : Type} (r : Rec α) (a : Word) (n : Nat) : Bool :=
  (a - r.a).toNat < r.w.bytes || (r.a - a).toNat < n


/-- `(x - y).toNat < n` with no number of 64 bits or more built. -/
def subLt (x y : Word) (n : Nat) : Bool :=
  if y.toNat ≤ x.toNat then x.toNat - y.toNat < n else 2 ^ 64 < n + (y.toNat - x.toNat)

theorem subLt_eq (x y : Word) (n : Nat) : subLt x y n = decide ((x - y).toNat < n) := by
  have hx := x.isLt; have hy := y.isLt
  simp only [subLt, BitVec.toNat_sub]
  split <;> (apply Bool.eq_iff_iff.2; simp only [decide_eq_true_eq]; omega)

def Rec.coversN {α : Type} (r : Rec α) (x : Word) : Bool := subLt x r.a r.w.bytes
def Rec.withinN {α β : Type} (r : Rec α) (r' : Rec β) : Bool :=
  r.w.bytes ≤ r'.w.bytes && subLt r.a r'.a (r'.w.bytes - r.w.bytes + 1)
def Rec.overlapsN {α : Type} (r : Rec α) (a : Word) (n : Nat) : Bool := subLt a r.a r.w.bytes || subLt r.a a n

@[csimp] theorem Rec.covers_eq_N : @Rec.covers = @Rec.coversN := by
  funext α r x; simp only [Rec.covers, Rec.coversN, subLt_eq]
@[csimp] theorem Rec.within_eq_N : @Rec.within = @Rec.withinN := by
  funext α β r r'; simp only [Rec.within, Rec.withinN, subLt_eq]
  apply Bool.eq_iff_iff.2; simp only [decide_eq_true_eq, Bool.and_eq_true]; omega
@[csimp] theorem Rec.overlaps_eq_N : @Rec.overlaps = @Rec.overlapsN := by
  funext α r a n; simp only [Rec.overlaps, Rec.overlapsN, subLt_eq]

def ones : Word := BitVec.allOnes 64

/-- A hash of an op for `B.memo`: its kind and registers (constants and terms only in part; equal
ops have equal hashes, which is all the table needs). -/
def opHash : AOp → UInt64
  | .add i j => mixHash 0 (mixHash (hash i) (hash j))
  | .addc i c => mixHash 1 (mixHash (hash i) (hash c.toNat))
  | .lin c ts => mixHash 2 (mixHash (hash c.toNat) (hash (ts.map (·.1))))
  | .andx i j k => mixHash 3 (mixHash (hash i) (mixHash (hash j) (hash k)))
  | .mul i j => mixHash 4 (mixHash (hash i) (hash j))
  | .mulhi i j => mixHash 5 (mixHash (hash i) (hash j))
  | .copy i => mixHash 6 (hash i)
  | .sub i j => mixHash 7 (mixHash (hash i) (hash j))
  | .ltu i j => mixHash 8 (mixHash (hash i) (hash j))
  | .andc i c => mixHash 9 (mixHash (hash i) (hash c.toNat))
  | .sar i k => mixHash 10 (mixHash (hash i) (hash k))

instance : Hashable AOp := ⟨opHash⟩

/-- A free input word `q` that must be the quotient of `num` by `den`, unsigned (`0` when `den` is
zero): what the prover computes it from once the first `pos` ops have run. -/
structure Quo where
  q : Nat
  pos : Nat
  num : Sym
  den : Sym
  deriving Repr, Inhabited

/-- The ops written so far after `nin` inputs; the next op's register is `nin + ops.size`.
`memo` names, for some ops, a register written earlier with that op: a hint, which `B.find`
checks against `ops` before using it, so nothing is assumed of it. `quos` lists the quotients the
program takes as free input words, for the prover, who has to supply them; `St.divWrite` takes the
next of the instance's free words by their count. -/
structure B where
  nin : Nat
  ops : Array AOp
  memo : Std.HashMap AOp Nat := {}
  quos : Array Quo := #[]

/-- Append an op; its register. -/
def B.push (b : B) (op : AOp) : B × Nat := ({ b with ops := b.ops.push op }, b.nin + b.ops.size)

/-- Register `r` is an op of the program equal to `op`, and `op` reads only registers before
`r`: it holds `op`'s value (`B.holds_get`). -/
def B.holds (b : B) (r : Nat) (op : AOp) : Bool :=
  decide (b.nin ≤ r) && decide (b.ops[r - b.nin]? = some op) && decide (op.WF r)

/-- **An existing op computing the same term**: a register already holding `op`'s value, the
memo's entry for `op` when `B.holds` confirms it. -/
def B.find (b : B) (op : AOp) : Option Nat := b.memo[op]?.filter (b.holds · op)

/-- Record that register `r` holds `op`. -/
def B.note (b : B) (op : AOp) (r : Nat) : B := { b with memo := b.memo.insert op r }

/-- A register holding `op`'s value: an existing one (`B.find`), else `op` appended and noted. -/
def B.share (b : B) (op : AOp) : B × Nat :=
  match b.find op with
  | some r => (b, r)
  | none => let p := b.push op; (p.1.note op p.2, p.2)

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

/-- A register holding an `off` symbol's value: the sum, then for `w` its sign extension. Every
other symbol is its own. -/
def B.force (b : B) : Sym → Option (B × Sym)
  | .off r m c w =>
    let p := b.addc r m c
    if w then p.1.shlSar 0 0 p.2 else some p
  | y => some (b, y)

/-- `1` when `x < y` unsigned, else `0`. -/
def B.ltu (b : B) : Sym → Sym → Option (B × Sym)
  | .const x, .const y => some (b, .const (bit (x.ult y)))
  | x, y => b.op2 x y .ltu 1

/-- `1` when `x < y` signed, else `0`: the unsigned order with the sign bits flipped. -/
def B.slt (b : B) (x y : Sym) : Option (B × Sym) :=
  (b.xor x (.const (BitVec.intMin 64))).bind fun p => (p.1.xor y (.const (BitVec.intMin 64))).bind fun q =>
    q.1.ltu p.2 q.2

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
  | .blt => b.slt x y
  | .bge => do let (b, q) ← b.slt x y; b.not1 q

/-- The value a load writes from the bytes `x` it read (`LOp.ext`): shifts and a mask. -/
def B.ext (b : B) (op : LOp) (x : Sym) : Option (B × Sym) :=
  match op with
  | .ld => some (b, x)
  | .lw => b.shlSar 0 0 x
  | .lh => (b.shl 48 x).bind fun p => p.1.sar 48 p.2
  | .lb => (b.shl 56 x).bind fun p => p.1.sar 56 p.2
  | .lwu => b.and x (.const 0xffffffff)
  | .lhu => b.and x (.const 0xffff)
  | .lbu => b.and x (.const 0xff)

/-! ## The region -/

/-- A conditional branch whose two arms are lifted together (`liftFork`): the branch's pc, and how many steps
each arm takes to the instruction where they meet, after the branch is not taken and after it is. -/
structure Fork where
  pc : Word
  fall : Nat
  taken : Nat
  deriving DecidableEq, Repr, Inhabited

/-- What the lifter needs besides the code: the program's read-only bytes, its inputs, and the
registers whose values at entry are known; the branches lifted with both arms (`forks`); for the memory port, the stores made before the region
that the receiver carries as wiring (`carry`: their addresses and widths), the bytes no store
reaches (`ro`: the ELF's non-writable segments), and how many port reads the program takes as
inputs after `srcs` (`nport`). With `nport = 0` the lifter makes no port access. -/
structure Cfg where
  code : Word → BitVec 32
  rom : Word → Option (BitVec 8)
  srcs : List Src
  known : List (Reg × Word)
  carry : List (Word × SWidth) := []
  ro : Word → Bool := fun _ => false
  nport : Nat := 0
  forks : List Fork := []

/-- The eight read-only bytes from `a` (zero where there are none). -/
def Cfg.romWord (cfg : Cfg) (a : Word) : Word := Mem.read64 (fun x => (cfg.rom x).getD 0) a

/-- An input word holding the `n` bytes from `a`: its address. -/
def Cfg.inputAt (cfg : Cfg) (a : Word) (n : Nat) : Option Word :=
  cfg.srcs.findSome? fun
    | .mem m => if (a - m).toNat + n ≤ 8 then some m else none
    | .reg _ => none

/-! ## The memory port

Loads and stores the lifter cannot forward are **accesses of one memory argument**, the port. Its
cells are aligned eight-byte words; a cell's key is its address. An access at address `base + c`
(a register part and a constant part) has the key `keyOf (base + (c &&& ~~~7))` and the byte offset
`c &&& 7`, which must leave the access inside the cell. The lifter does not check that the base is
aligned: the port holds aligned keys only, so an access whose key is not aligned has no consistent
memory. Each access reads a word (a port-read input of the program, after the inputs `Cfg.srcs`)
and writes one (a register of the program: what a store merges into the cell, or for a load the
word it read). `RvLift.Arx.PortRun` says what the accesses must satisfy. -/

/-- The address translation applied before a cell is taken: the identity. A table of the pages a
region touches (virtual page to physical page, each entry checked once by its walk) is what
replaces it; `B.portKey` is where the lifter applies it. -/
def keyOf (a : Word) : Word := a

/-- A port access as the program holds it: the key's register, the port-read input register, and
the written word's register (`none`: a read, which writes back the word it read). -/
structure PA where
  key : Nat
  rd : Nat
  wr : Option Nat
  deriving DecidableEq, Repr

structure St where
  pc : Word
  regs : Reg → Sym
  /-- The stores made so far, newest last. -/
  log : List (Rec Sym)
  b : B
  /-- Registers that must be `1`: one per conditional branch, and one per run of pending
  conditions (`St.finish`). -/
  conds : Array Nat
  /-- Pending conditions `(r, m, c, w)`: `offVal` of register `r` (mask `m`), `c` and `w` is not
  zero. -/
  pend : List (Nat × Word × Word × Bool)
  /-- The pcs of the instructions lifted, in order. -/
  pcs : Array Word
  /-- The read-only addresses read. -/
  roms : Array Word
  /-- The output bytes written, each the low byte of a word. -/
  out : Array Sym
  /-- The port accesses made so far, in order. -/
  acc : Array PA := #[]
  /-- The stores before the first port access (the carried ones and the region's) have been
  written into the port: memory is then the port's cells under `log`, and only `log` and the
  bytes `Cfg.ro` are forwarded. -/
  flushed : Bool := false
  /-- How many times the log was written into the port, and how many records it held. -/
  nfl : Nat := 0
  nflr : Nat := 0

/-- A register as an operand: `x0` is zero. -/
def St.rd (σ : St) (r : Reg) : Sym := if r = 0 then .const 0 else σ.regs r

/-- Write `rd`; a write to `x0` is dropped. -/
def St.set (σ : St) (rd : Reg) (y : Sym) : St :=
  if rd = 0 then σ else { σ with regs := fun r => if r = rd then y else σ.regs r }

/-- A read-only byte the lifter may take as a constant: one of `Cfg.rom`, and after the stores were
written into the port (`St.flushed`) one no store reaches (`Cfg.ro`). -/
def St.romOk (cfg : Cfg) (σ : St) (x : Word) : Bool := (cfg.rom x).isSome && (!σ.flushed || cfg.ro x)

/-- Byte `d` of `y`'s value (masked) at byte `i` of a word, added to `acc`, which is zero there. -/
def B.mergeByte (b : B) (acc y : Sym) (d i : Nat) : Option (B × Sym) :=
  (b.shr (8 * d) y).bind fun p1 => (p1.1.and p1.2 (.const 0xff)).bind fun p2 =>
    (p2.1.shl (8 * i) p2.2).bind fun p3 => p3.1.xor acc p3.2

/-- The bytes `i, i+1, …` of the `k` bytes at `a + i` put into `acc` at their places, byte by byte:
each from the newest record that covers it (shifted down to the byte, masked, shifted up), else a
read-only constant, else from an input word that holds it. -/
def St.mergeBytes (cfg : Cfg) (a : Word) : Nat → Nat → St → Sym → Option (St × Sym)
  | 0, _, σ, acc => some (σ, acc)
  | k + 1, i, σ, acc =>
    let x := a + BitVec.ofNat 64 i
    match σ.log.reverse.find? (·.covers x) with
    | some r =>
      (σ.b.mergeByte acc r.y (x - r.a).toNat i).bind fun p => St.mergeBytes cfg a k (i + 1) { σ with b := p.1 } p.2
    | none =>
      if σ.romOk cfg x then
        (σ.b.xor acc (.const (((cfg.rom x).getD 0).setWidth 64 <<< (8 * i)))).bind fun p =>
          St.mergeBytes cfg a k (i + 1) { σ with b := p.1, roms := σ.roms.push x } p.2
      else if σ.flushed then none
      else (cfg.inputAt x 1).bind fun m =>
        (σ.b.mergeByte acc (.reg (cfg.srcs.idxOf (.mem m)) ones) (x - m).toNat i).bind fun p =>
          St.mergeBytes cfg a k (i + 1) { σ with b := p.1 } p.2

/-- The `n` bytes at `a` as a word holding them from byte `d` on: the newest record sharing a
byte with them if it holds them all, else (no record shares one) the read-only bytes, else an
input word that holds them (`Cfg.inputAt`), else (records share some of them) the bytes put together
one by one from records, read-only bytes and input words (`St.mergeBytes`). The read-only addresses are noted. After the stores were written
into the port (`St.flushed`) only the log and the bytes no store reaches are forwarded. -/
def St.bytesAt (cfg : Cfg) (σ : St) (a : Word) (n : Nat) : Option (St × Sym × Nat) :=
  match σ.log.reverse.find? (·.overlaps a n) with
  | some r => if (a - r.a).toNat + n ≤ r.w.bytes then some (σ, r.y, (a - r.a).toNat)
    else (St.mergeBytes cfg a n 0 σ (.const 0)).map fun p => (p.1, p.2, 0)
  | none =>
    if (List.range n).all fun i => σ.romOk cfg (a + BitVec.ofNat 64 i) then
      some ({ σ with roms := σ.roms ++ ((List.range n).map fun i => a + BitVec.ofNat 64 i).toArray },
        .const (cfg.romWord a), 0)
    else if σ.flushed then none
    else (cfg.inputAt a n).map fun m => (σ, .reg (cfg.srcs.idxOf (.mem m)) ones, (a - m).toNat)

/-- The `n` bytes at `a` as they were at the region's entry, from byte `0` of a word: read-only
bytes, or an input word. -/
def St.entryVal (cfg : Cfg) (σ : St) (a : Word) (n : Nat) : Option (St × Sym) :=
  if (List.range n).all fun i => (cfg.rom (a + BitVec.ofNat 64 i)).isSome then
    some ({ σ with roms := σ.roms ++ ((List.range n).map fun i => a + BitVec.ofNat 64 i).toArray },
      .const (cfg.romWord a))
  else if Src.mem a ∈ cfg.srcs then some (σ, .reg (cfg.srcs.idxOf (.mem a)) ones)
  else none

/-- Append the byte at `a` to the output. -/
def St.outByte (cfg : Cfg) (σ : St) (a : Word) : Option St :=
  (σ.bytesAt cfg a 1).bind fun (σ, y, d) =>
    ((σ.b.shr (8 * d) y).bind fun p => p.1.and p.2 (.const 0xff)).map fun p =>
      { σ with b := p.1, out := σ.out.push p.2 }

/-- Append the `n` bytes from `a` to the output. -/
def St.writeOut (cfg : Cfg) : St → Word → Nat → Option St
  | σ, _, 0 => some σ
  | σ, a, n + 1 => (σ.outByte cfg a).bind fun σ => σ.writeOut cfg (a + 1) n

/-! ## Port accesses -/

/-- The port's key of the address `base + c` (`c` a multiple of `8`), in a register: `keyOf` of the
address. On a register's value `keyOf` is the identity, so the register is the address's. -/
def B.portKey (b : B) (base : Sym) (c : Word) : Option (B × Nat) :=
  (b.add base (.const c)).bind fun p => match p.2 with
    | .const x => p.1.asReg (.const (keyOf x))
    | y => p.1.asReg y

/-- The mask of the `w` bytes from byte `d` of a word. -/
def cellMask (d : Nat) (w : SWidth) : Word := (BitVec.allOnes 64 >>> (64 - 8 * w.bytes)) <<< (8 * d)

/-- The cell word a store of `w` bytes of `v` at byte `d` leaves when the cell held register
`rd`'s word, in a register: `v` itself for a whole word, else `(rd ∧ ¬mask) ⊕ ((v ≪ 8d) ∧ mask)`. -/
def B.merge (b : B) (rd : Nat) (v : Sym) (d : Nat) (w : SWidth) : Option (B × Nat) :=
  if w = .sd ∧ d = 0 then b.asReg v
  else
    let p1 := b.andc rd ones (~~~(cellMask d w))
    (p1.1.shl (8 * d) v).bind fun p2 => (p2.1.and p2.2 (.const (cellMask d w))).bind fun p3 =>
      (p3.1.xor p1.2 p3.2).bind fun p4 => p4.1.asReg p4.2

/-- A port access is possible: the log is in the port, and an input word is left for its read. -/
def St.portReady (cfg : Cfg) (σ : St) : Bool := σ.flushed && σ.log.isEmpty && decide (σ.acc.size < cfg.nport)

/-- **A load through the port** of `op`'s width at `base + c`: the cell's word is the next port read,
and the load's value is that word shifted down by the byte offset, extended. -/
def St.portLoad (cfg : Cfg) (σ : St) (op : LOp) (base : Sym) (c : Word) : Option (St × Sym) :=
  if σ.portReady cfg && decide ((c &&& 7).toNat + op.width.bytes ≤ 8) then
    (σ.b.portKey base (c &&& ~~~7)).bind fun pk =>
      let rd := cfg.srcs.length + σ.acc.size
      (pk.1.shr (8 * (c &&& 7).toNat) (.reg rd ones)).bind fun p1 => (p1.1.ext op p1.2).map fun p2 =>
        ({ σ with b := p2.1, acc := σ.acc.push ⟨pk.2, rd, none⟩ }, p2.2)
  else none

/-- **A store through the port** of `w` bytes of `v` at `base + c`: the cell's word is the next port
read, and the access writes the cell with the store's bytes merged in. -/
def St.portStore (cfg : Cfg) (σ : St) (base : Sym) (c : Word) (w : SWidth) (v : Sym) : Option St :=
  if σ.portReady cfg && decide ((c &&& 7).toNat + w.bytes ≤ 8) then
    (σ.b.portKey base (c &&& ~~~7)).bind fun pk =>
      let rd := cfg.srcs.length + σ.acc.size
      (pk.1.merge rd v (c &&& 7).toNat w).map fun p =>
        { σ with b := p.1, acc := σ.acc.push ⟨pk.2, rd, some p.2⟩ }
  else none

/-- The cell holding the `w` bytes at `a` holds no byte no store reaches. -/
def cellFree (cfg : Cfg) (a : Word) : Bool :=
  (List.range 8).all fun i => !cfg.ro ((a &&& ~~~7) + BitVec.ofNat 64 i)

/-- Write one store record into the port: the cell holding it is read, and written with the
record's bytes merged in. -/
def St.flushOne (cfg : Cfg) (σ : St) (r : Rec Sym) : Option St :=
  if decide (σ.acc.size < cfg.nport) && decide ((r.a &&& 7).toNat + r.w.bytes ≤ 8) && cellFree cfg r.a then
    (σ.b.portKey (.const (r.a &&& ~~~7)) 0).bind fun pk =>
      let rd := cfg.srcs.length + σ.acc.size
      (pk.1.merge rd r.y (r.a &&& 7).toNat r.w).map fun p =>
        { σ with b := p.1, acc := σ.acc.push ⟨pk.2, rd, some p.2⟩, nflr := σ.nflr + 1 }
  else none

/-- Write the records into the port, oldest first. -/
def St.flushRecs (cfg : Cfg) : List (Rec Sym) → St → Option St
  | [], σ => some σ
  | r :: rs, σ => (σ.flushOne cfg r).bind (St.flushRecs cfg rs)

/-- Write the stores made before the region (`Cfg.carry`) into the port, each with the bytes it
covers at the region's entry. -/
def St.flushCarry (cfg : Cfg) : List (Word × SWidth) → St → Option St
  | [], σ => some σ
  | (a, w) :: rs, σ => (σ.entryVal cfg a w.bytes).bind fun p =>
      (p.1.flushOne cfg ⟨a, w, p.2⟩).bind (St.flushCarry cfg rs)

/-- The register holding `r_i`'s value whole: `r_i` itself when it is an input or a product or copy
register, which the multiplier reads as committed words, else a copy of it (one already written,
`B.share`). -/
def B.whole (b : B) (i : Nat) : B × Nat :=
  if i < b.nin then (b, i)
  else match b.ops[i - b.nin]? with
    | some (.mul ..) | some (.mulhi ..) | some (.copy _) => (b, i)
    | _ => b.share (.copy i)

/-- The adjacent `mul i j`, `mulhi i j` pair the multiplier proves as one row: one already written
(`B.find` of the `mul`, the `mulhi` checked next to it), else appended; the low word's register,
the high word's being the next. -/
def B.prodPair (b : B) (i j : Nat) : B × Nat :=
  match (b.find (.mul i j)).filter fun l => b.holds (l + 1) (.mulhi i j) with
  | some l => (b, l)
  | none =>
    let l := b.push (.mul i j)
    ((l.1.push (.mulhi i j)).1.note (.mul i j) l.2, l.2)

/-- A register holding the value, a constant's `lin` written once (`B.share`), so that two products
by the same constant are on the same registers. -/
def B.asShared (b : B) : Sym → Option (B × Nat)
  | .reg i _ => some (b, i)
  | .const c => some (b.share (.lin c []))
  | _ => none

/-- `x * y` as a `mul`, `mulhi` pair on the operands' whole registers, the lower register first so
that both operand orders find the same pair: the low word's and the high word's registers. -/
def B.mulPair (b : B) (x y : Sym) : Option (B × Nat × Nat) :=
  (b.asShared x).bind fun p => (p.1.asShared y).map fun q =>
    let u := q.1.whole p.2
    let v := u.1.whole q.2
    let w := if u.2 ≤ v.2 then v.1.prodPair u.2 v.2 else v.1.prodPair v.2 u.2
    (w.1, w.2, w.2 + 1)

/-- The low word of `x * y`. -/
def B.mul (b : B) : Sym → Sym → Option (B × Sym)
  | .const x, .const y => some (b, .const (x * y))
  | x, y => (b.mulPair x y).map fun p => (p.1, .reg p.2.1 ones)

/-- The high word of the unsigned `x * y`. -/
def B.mulhu (b : B) : Sym → Sym → Option (B × Sym)
  | .const x, .const y => some (b, .const (MOp.eval .mulhu x y))
  | x, y => (b.mulPair x y).map fun p => (p.1, .reg p.2.2 ones)

/-- `h` less `y` when `x` is negative. -/
def B.subNeg (b : B) (h x y : Sym) : Option (B × Sym) :=
  (b.sar 63 x).bind fun s => (s.1.and s.2 y).bind fun t => t.1.sub h t.2

/-- The high word of the signed `x` times the signed `y` (`both`), or times the unsigned `y`: the
unsigned high word (the multiplier row `mul` has) less `y` when `x` is negative, and for `both`
less `x` when `y` is negative (`mulh_eq`, `mulhsu_eq`). -/
def B.mulhs (b : B) (both : Bool) (x y : Sym) : Option (B × Sym) :=
  (b.mulhu x y).bind fun h => (h.1.subNeg h.2 x y).bind fun p =>
    if both then p.1.subNeg p.2 y x else some p

/-! ## Shifts by a register -/

/-- `x` shifted by the constant `k < 64`. -/
def B.shC (b : B) (op : SOp) (k : Nat) (x : Sym) : Option (B × Sym) :=
  match op with
  | .slli => b.shl k x
  | .srli => b.shr k x
  | .srai => b.sar k x

/-- Bit `k` of register `j` in every bit of a register. No advice. -/
def B.splat (b : B) (j k : Nat) : B × Nat :=
  let p := b.push (.lin 0 [(j, .shl (63 - k))])
  p.1.push (.sar p.2 63)

/-- `y` where register `s` (all ones or zero) is ones, else `x`: one AND. -/
def B.sel (b : B) (s : Nat) (y x : Sym) : Option (B × Sym) :=
  (b.xor x y).bind fun d => (d.1.and d.2 (.reg s ones)).bind fun e => e.1.xor x e.2

/-- `x` shifted by the amount in register `j` (zero outside `m`), over the amount's bits `ks`: for
each that can be set, `x` or `x` shifted by `2^k` (one AND). -/
def B.barrel (b : B) (op : SOp) (j : Nat) (m : Word) : List Nat → Sym → Option (B × Sym)
  | [], x => some (b, x)
  | k :: ks, x =>
    if m.getLsbD k then
      let s := b.splat j k
      (s.1.shC op (2 ^ k) x).bind fun y => (y.1.sel s.2 y.2 x).bind fun z => z.1.barrel op j m ks z.2
    else b.barrel op j m ks x

/-- `x` shifted by the bits `ks` of the value `y`. -/
def B.shR (b : B) (op : SOp) (ks : List Nat) (x y : Sym) : Option (B × Sym) :=
  match y with
  | .const c => b.shC op (amtOf c ks) x
  | .reg j m => b.barrel op j m ks x
  | _ => none

/-- `sllw`, `srlw`, `sraw`: the low word shifted (for the right shifts from the top half), then its
32 bits sign-extended (`sllw_eq`, `srlw_sar`, `sraw_eq`). -/
def B.shRW (b : B) (op : SOp) (x y : Sym) : Option (B × Sym) :=
  match op with
  | .slli => (b.shR .slli [0, 1, 2, 3, 4] x y).bind fun p => p.1.shlSar 0 0 p.2
  | op => (b.shl 32 x).bind fun p => (p.1.shR op [0, 1, 2, 3, 4] p.2 y).bind fun q => q.1.sar 32 q.2

/-! ## Division

A quotient is a **free input word** of the program: one the receiver ties to nothing, taken from the
last of the `Cfg.nport` words the port's reads are taken from the front of. The program's condition
registers say it is the quotient (`udiv_unique`), so no value of it but the right one meets them. -/

/-- A division operator: the remainder or the quotient, signed, on 32-bit words. -/
structure DivOp where
  rem : Bool
  sgn : Bool
  w : Bool
  deriving DecidableEq, Repr

/-- The division an operator node is. -/
def _root_.RvLift.Isa.Op2.divOp : Op2 → Option DivOp
  | .m .div => some ⟨false, true, false⟩
  | .m .divu => some ⟨false, false, false⟩
  | .m .rem => some ⟨true, true, false⟩
  | .m .remu => some ⟨true, false, false⟩
  | .mw .divw => some ⟨false, true, true⟩
  | .mw .divuw => some ⟨false, false, true⟩
  | .mw .remw => some ⟨true, true, true⟩
  | .mw .remuw => some ⟨true, false, true⟩
  | _ => none

/-- Record a quotient for the prover. -/
def B.addQuo (b : B) (u : Quo) : B := { b with quos := b.quos.push u }

/-- `x` negated when `s` is all ones, itself when `s` is zero (`negIf`). -/
def B.negIf (b : B) (s x : Sym) : Option (B × Sym) := (b.xor x s).bind fun p => p.1.sub p.2 s

/-- `x ∨` (all ones when `y` is zero, `zeroV`), from the register or constant `z` that is `1` when `y`
is not zero. -/
def B.orZero (b : B) (x z : Sym) : Option (B × Sym) :=
  (b.not1 z).bind fun n => (n.1.shl 63 n.2).bind fun t => (t.1.sar 63 t.2).bind fun m => m.1.or x m.2

/-- **The unsigned division core**: with `q` the quotient's register, the remainder `a - q * y`, the
value that is `1` when `y` is not zero, and the two values that must be `1`: the product has high
word zero; and the product's low word does not exceed `a` and the remainder is less than `y`
exactly when `y` is not zero. -/
def B.divCore (b : B) (q : Nat) (a y : Sym) : Option (B × Sym × Sym × Sym × Sym) :=
  (b.mulPair (.reg q ones) y).bind fun p =>
  (p.1.sub a (.reg p.2.1 ones)).bind fun r =>
  (r.1.ltu a (.reg p.2.1 ones)).bind fun c =>
  (c.1.ltu r.2 y).bind fun d =>
  (d.1.ltu (.const 0) y).bind fun z =>
  (z.1.shl 1 c.2).bind fun c2 =>
  (c2.1.xor d.2 z.2).bind fun e =>
  (e.1.xor e.2 c2.2).bind fun f =>
  (f.1.not1 f.2).bind fun g =>
  (g.1.not1 (.reg p.2.2 ones)).map fun h => (h.1, r.2, z.2, g.2, h.2)

/-- A division's operand: its low 32 bits extended for a W form, else itself. -/
def B.divArg (b : B) (d : DivOp) (x : Sym) : Option (B × Sym) :=
  if d.w then if d.sgn then b.shlSar 0 0 x else b.and x (.const 0xffffffff) else some (b, x)

/-- An operand's sign (all ones or zero; zero for an unsigned division) and magnitude. -/
def B.signAbs (b : B) (sgn : Bool) (x : Sym) : Option (B × Sym × Sym) :=
  if sgn then (b.sar 63 x).bind fun s => (s.1.negIf s.2 x).map fun a => (a.1, s.2, a.2)
  else some (b, .const 0, x)

/-- **A division**, the quotient's magnitude in the free input register `q`: the core on the
operands' magnitudes, the sign put on the result asked for, all ones for a quotient by zero, and a
W form's result sign-extended. The result, and the two values that must be `1`. -/
def B.divide (b : B) (q : Nat) (d : DivOp) (x y : Sym) : Option (B × Sym × Sym × Sym) :=
  (b.divArg d x).bind fun p1 => (p1.1.divArg d y).bind fun p2 =>
  (p2.1.signAbs d.sgn p1.2).bind fun a => (a.1.signAbs d.sgn p2.2).bind fun c =>
  ((c.1.addQuo ⟨q, c.1.ops.size, a.2.2, c.2.2⟩).divCore q a.2.2 c.2.2).bind fun k =>
  (if d.rem then (if d.sgn then k.1.negIf a.2.1 k.2.1 else some (k.1, k.2.1))
    else (if d.sgn then (k.1.xor a.2.1 c.2.1).bind fun s => s.1.negIf s.2 (.reg q ones)
      else some (k.1, .reg q ones)).bind fun u => u.1.orZero u.2 k.2.2.1).bind fun u =>
  (if d.w then u.1.shlSar 0 0 u.2 else some u).map fun v => (v.1, v.2, k.2.2.2.1, k.2.2.2.2)

/-! ## The operators over the lifter's values

The lifter's value for an operator's result, from its operands' (`RvLift.Isa.Op1`, `Op2`: the
operator nodes of an instruction's meaning). `none` for the divisions, which need a free input word
and condition registers: `St.divWrite`. -/

def _root_.RvLift.Isa.Op1.sym (b : B) : Op1 → Sym → Option (B × Sym)
  | .i op imm, x =>
    let c : Sym := .const (imm.signExtend 64)
    match op with
    | .addi => b.add x c
    | .xori => b.xor x c
    | .ori => b.or x c
    | .andi => b.and x c
    | .sltiu => b.ltu x c
    | .slti => b.slt x c
  | .s op sh, x =>
    match op with
    | .slli => b.shl sh.toNat x
    | .srli => b.shr sh.toNat x
    | .srai => b.sar sh.toNat x
  | .sw op sh, x =>
    match op with
    | .slli => b.shlSar sh.toNat 0 x
    | .srli => if sh.toNat = 0 then b.shlSar 0 0 x else b.shlShr sh.toNat x
    | .srai => b.shlSar 0 sh.toNat x
  | .addiw imm, x => (b.add x (.const (imm.signExtend 64))).bind fun p => p.1.shlSar 0 0 p.2

def _root_.RvLift.Isa.Op2.sym (b : B) : Op2 → Sym → Sym → Option (B × Sym)
  | .r op, x, y =>
    match op with
    | .add => b.add x y
    | .sub => b.sub x y
    | .xor => b.xor x y
    | .or => b.or x y
    | .and => b.and x y
    | .sltu => b.ltu x y
    | .slt => b.slt x y
    | .sll => b.shR .slli [0, 1, 2, 3, 4, 5] x y
    | .srl => b.shR .srli [0, 1, 2, 3, 4, 5] x y
    | .sra => b.shR .srai [0, 1, 2, 3, 4, 5] x y
  | .rw op, x, y =>
    match op with
    | .addw => (b.add x y).bind fun p => p.1.shlSar 0 0 p.2
    | .subw => (b.sub x y).bind fun p => p.1.shlSar 0 0 p.2
    | .sllw => b.shRW .slli x y
    | .srlw => b.shRW .srli x y
    | .sraw => b.shRW .srai x y
  | .m op, x, y =>
    match op with
    | .mul => b.mul x y
    | .mulhu => b.mulhu x y
    | .mulh => b.mulhs true x y
    | .mulhsu => b.mulhs false x y
    | _ => none
  | .mw op, x, y =>
    match op with
    | .mulw => (b.mul x y).bind fun p => p.1.shlSar 0 0 p.2
    | _ => none

/-- Write `rd`, then go to `pc'`. -/
def St.wrTo (σ : St) (rd : Reg) (b : B) (y : Sym) (pc' : Word) : St :=
  { ({ σ with b := b }.set rd y) with pc := pc' }

/-- After an instruction of `len` bytes that writes `rd` the value `y` and falls through. -/
def St.wr (σ : St) (len : Word) (rd : Reg) (b : B) (y : Sym) : St := σ.wrTo rd b y (σ.pc + len)

/-- `1` exactly when the branch goes the way `d` says. -/
def B.dirCond (b : B) (op : BOp) (x y : Sym) (d : Bool) : Option (B × Sym) :=
  (b.cond op x y).bind fun p => if d then some p else p.1.not1 p.2

/-- Continue at `pc'` after a branch whose condition register is `p`. -/
def St.branchTo (σ : St) (p : B × Sym) (pc' : Word) : Option St :=
  match p.2 with
  | .const c => if c = 1 then some { σ with b := p.1, pc := pc' } else none
  | .reg r _ => some { σ with b := p.1, pc := pc', conds := σ.conds.push r }
  | _ => none

/-! ## One instruction, from its meaning -/

/-- **A term's value in the lifter**: registers and the pc as the lifter holds them, an operator on
constants folded (`Op1.eval`, `Op2.eval`), other operators by `Op1.sym` / `Op2.sym`; a load's
address as a value and a constant (the `.addr` shape `rs1 + imm`: the base register and the
immediate), at a constant address through the stores and read-only bytes (`St.bytesAt`), else
through the port (`St.portLoad`). The state changes only in its ops, read-only reads and port
reads. -/
def _root_.RvLift.Isa.Term.sym (cfg : Cfg) : Term → St → Option (St × Sym)
  | .reg r, σ => some (σ, σ.rd r)
  | .pc, σ => some (σ, .const σ.pc)
  | .imm c, σ => some (σ, .const c)
  | .un f a, σ => (a.sym cfg σ).bind fun p =>
      match p.2 with
      | .const x => some (p.1, .const (f.eval x))
      | y => (f.sym p.1.b y).map fun q => ({ p.1 with b := q.1 }, q.2)
  | .bin f a c, σ => (a.sym cfg σ).bind fun p => (c.sym cfg p.1).bind fun p' =>
      match p.2, p'.2 with
      | .const x, .const z => some (p'.1, .const (f.eval x z))
      | y, z => (f.sym p'.1.b y z).map fun q => ({ p'.1 with b := q.1 }, q.2)
  | .load op a, σ =>
    (match a with
      | .un (.i .addi imm) a' => (a'.sym cfg σ).map fun (p : St × Sym) => (p.1, p.2, imm.signExtend 64)
      | a => (a.sym cfg σ).map fun (p : St × Sym) => (p.1, p.2, (0 : Word)) : Option (St × Sym × Word)).bind fun p =>
      match p.2.1 with
      | .const x =>
        match p.1.bytesAt cfg (x + p.2.2) op.width.bytes with
        | some r => ((r.1.b.shr (8 * r.2.2) r.2.1).bind fun q => q.1.ext op q.2).map fun q => ({ r.1 with b := q.1 }, q.2)
        | none => p.1.portLoad cfg op (.const x) p.2.2
      | y => p.1.portLoad cfg op y p.2.2

/-- An address term as a value and a constant, as `Term.sym`'s load case reads it: `rs1 + imm` (the
`.addr` shape) as the base's value and the immediate, any other term as its value and `0`. -/
def _root_.RvLift.Isa.Term.addrSym (cfg : Cfg) (a : Term) (σ : St) : Option (St × Sym × Word) :=
  match a with
  | .un (.i .addi imm) a' => (a'.sym cfg σ).map fun p => (p.1, p.2, imm.signExtend 64)
  | a => (a.sym cfg σ).map fun p => (p.1, p.2, (0 : Word))

/-- The written register and value of a meaning, in the lifter. -/
def St.writeSym (cfg : Cfg) (m : Sem) (σ : St) : Option (St × Option (Reg × Sym)) :=
  match m.write with
  | some (rd, t) => (t.sym cfg σ).map fun p => (p.1, some (rd, p.2))
  | none => some (σ, none)

/-- A meaning's store as the lifter holds it before making it: none, a record at a constant
address, or a store through the port of `w` bytes of `v` at `base + c`. -/
inductive SEff where
  | none
  | record (r : Rec Sym)
  | port (base : Sym) (c : Word) (w : SWidth) (v : Sym)
  deriving Repr

/-- The store of a meaning, in the lifter: at a constant address a record, else a port store. -/
def St.storeSym (cfg : Cfg) (m : Sem) (σ : St) : Option (St × SEff) :=
  match m.store with
  | some (wd, a, v) => (a.addrSym cfg σ).bind fun q =>
      match q.2.1 with
      | .const x => (v.sym cfg q.1).map fun r => (r.1, .record ⟨x + q.2.2, wd, r.2⟩)
      | base => (v.sym cfg q.1).map fun r => (r.1, .port base q.2.2 wd r.2)
  | none => some (σ, .none)

/-- The written value and the store of a meaning, in the lifter. -/
def St.effects (cfg : Cfg) (m : Sem) (σ : St) : Option (St × Option (Reg × Sym) × SEff) :=
  (σ.writeSym cfg m).bind fun p => (p.1.storeSym cfg m).map fun q => (q.1, p.2, q.2)

/-- Make the store once every term of the meaning is read: a record goes to the log at `commit`,
a port store is its access now. -/
def St.storeAct (cfg : Cfg) (σ : St) : SEff → Option (St × Option (Rec Sym))
  | .none => some (σ, none)
  | .record r => some (σ, some r)
  | .port base c w v => (σ.portStore cfg base c w v).map fun σ' => (σ', none)

/-- A store record appended to the log, dropping the records it covers. -/
def St.storeRec (σ : St) : Option (Rec Sym) → St
  | some r => { σ with log := σ.log.filter (fun r' : Rec Sym => !r'.within r) ++ [r] }
  | none => σ

/-- The store, the register write, then the pc. -/
def St.commit (σ : St) (w : Option (Reg × Sym)) (r : Option (Rec Sym)) (pc' : Word) : St :=
  match w with
  | some (rd, y) => { (σ.storeRec r).set rd y with pc := pc' }
  | none => { σ.storeRec r with pc := pc' }

/-- The environment call: a marker does nothing; a `write` of constant arguments appends the bytes
it names to the output. -/
def St.liftEcall (cfg : Cfg) (σ : St) (dirs : List Bool) : Option (St × List Bool) :=
  match σ.rd ABI.regA7 with
  | .const k =>
    if k = ABI.callMarker then some ({ σ with pc := σ.pc + 4 }, dirs)
    else if k = ABI.callWrite then
      match σ.rd ABI.regA0, σ.rd ABI.regA1, σ.rd ABI.regA2 with
      | .const f, .const a, .const n =>
        if f = 1 ∧ n.toNat ≤ 4096 then
          (σ.writeOut cfg a n.toNat).map fun σ' => ({ σ' with pc := σ.pc + 4 }, dirs)
        else none
      | _, _, _ => none
    else none
  | _ => none

/-- **A meaning that writes a division** of two registers and falls through: the program's next free
input word is the quotient (`B.divide`), its two conditions become condition registers, and the
result is written. `none` for every other meaning, when both operands are constants (`Term.sym`
folds them) and when no free word is left. -/
def St.divWrite (cfg : Cfg) (σ : St) (m : Sem) : Option St :=
  match m with
  | ⟨some (rd, .bin f (.reg r1) (.reg r2)), none, .fall, len⟩ =>
    f.divOp.bind fun d =>
      match σ.rd r1, σ.rd r2 with
      | .const _, .const _ => none
      | x, y =>
        if σ.acc.size + σ.b.quos.size < cfg.nport then
          (σ.b.divide (cfg.srcs.length + (cfg.nport - 1 - σ.b.quos.size)) d x y).bind fun p =>
            match p.2.2.1, p.2.2.2 with
            | .reg c1 _, .reg c2 _ =>
              some { σ.wr len rd p.1 p.2.1 with conds := (σ.conds.push c1).push c2 }
            | _, _ => none
        else none
  | _ => none

/-- **A meaning's effect on the lifter's state**, and the directions left: its written value and
store (`St.effects`), then its continuation. A jump's target must be a constant; a conditional
branch takes the next direction, its condition becomes a condition register (`St.branchTo`), and
its target must be a constant, even when taken. -/
def St.liftSem (cfg : Cfg) (σ : St) (m : Sem) (dirs : List Bool) : Option (St × List Bool) :=
  match m.next with
  | .ecall => σ.liftEcall cfg dirs
  | .ebreak => none
  | .fall =>
    match σ.divWrite cfg m with
    | some σ' => some (σ', dirs)
    | none => (σ.effects cfg m).bind fun e => (e.1.storeAct cfg e.2.2).map fun f =>
        (f.1.commit e.2.1 f.2 (σ.pc + m.len), dirs)
  | .jump t => (σ.effects cfg m).bind fun e => (t.sym cfg e.1).bind fun p =>
      match p.2 with
      | .const v => if aligned2 v then (p.1.storeAct cfg e.2.2).map fun f => (f.1.commit e.2.1 f.2 v, dirs)
        else none
      | _ => none
  | .branch op a b t =>
    match dirs with
    | [] => none
    | d :: dirs' => (σ.effects cfg m).bind fun e => (a.sym cfg e.1).bind fun pa =>
        (b.sym cfg pa.1).bind fun pb => (t.sym cfg pb.1).bind fun pt =>
          match pt.2 with
          | .const v =>
            if d && !aligned2 v then none
            else (pt.1.storeAct cfg e.2.2).bind fun f => (f.1.b.dirCond op pa.2 pb.2 d).bind fun q =>
              ((f.1.commit e.2.1 f.2 σ.pc).branchTo q (if d then v else σ.pc + m.len)).map fun σ' => (σ', dirs')
          | _ => none

/-- An instruction's effect on the lifter's state, and the directions left: its meaning's
(`St.liftSem` of `RvLift.Isa.semAt len i`). Every operand is written (`St.forceRegs`) before. -/
def liftCore (cfg : Cfg) (σ : St) (len : Word) (i : Instr) (dirs : List Bool) : Option (St × List Bool) :=
  σ.liftSem cfg (semAt len i) dirs

/-! ## Constants added lazily, conditions checked late -/

/-- Every register and stack slot holding `y` holds `y'` instead. -/
def St.subst (σ : St) (y y' : Sym) : St :=
  { σ with
    regs := fun r => if σ.regs r = y then y' else σ.regs r
    log := σ.log.map fun e => if e.y = y then { e with y := y' } else e
    out := σ.out.map fun z => if z = y then y' else z }

/-- Write the value of an `off` symbol into a register (`B.force`) and use that register wherever
the symbol was. Every other symbol is left as it is. -/
def St.force (σ : St) (y : Sym) : Option St :=
  if y.isOff then (σ.b.force y).map fun p => { σ.subst y p.2 with b := p.1 } else some σ

/-- `St.force` of each register's symbol, in turn. -/
def St.forceRegs (σ : St) : List Reg → Option St
  | [] => some σ
  | r :: rs => (σ.force (σ.rd r)).bind fun σ' => σ'.forceRegs rs

/-- `St.force` of the symbol of each stack slot from the `k`-th, in turn. -/
def St.forceLog (σ : St) : Nat → Nat → Option St
  | 0, _ => some σ
  | n + 1, k =>
    match σ.log[k]? with
    | some e => (σ.force e.y).bind fun σ' => σ'.forceLog n (k + 1)
    | none => some σ

/-- **Write the stores into the port**: every lazy sum of the log written, then (the first time)
the stores made before the region (`St.flushCarry`), then the log, oldest first (`St.flushRecs`);
the log is then empty and memory is the port's cells. -/
def St.flush (cfg : Cfg) (σ : St) : Option St :=
  (σ.forceLog σ.log.length 0).bind fun σ0 =>
    (if σ0.flushed then some σ0 else St.flushCarry cfg cfg.carry σ0).bind fun σ1 =>
      (St.flushRecs cfg σ1.log σ1).map fun σ2 => { σ2 with log := [], flushed := true, nfl := σ2.nfl + 1 }

/-- Registers an instruction reads: its meaning's (`RvLift.Isa.Sem.readRegs`). -/
def instrReads (i : Instr) : List Reg := (sem i).readRegs

/-! ## Loads from a read-only table at a computed address -/

/-- Every list of `k` words that are each `0` or `1`. -/
def bitList : Nat → List (List Word)
  | 0 => [[]]
  | k + 1 => (bitList k).flatMap fun l => [0 :: l, 1 :: l]

/-- The set bit positions of `m`. -/
def posOf (m : Word) : List Nat := (List.range 64).filter (m.getLsbD ·)

/-- The word with bit `p` set where the matching word of `bs` is `1`. -/
def assemble (ps : List Nat) (bs : List Word) : Word :=
  (ps.zip bs).foldl (fun acc pb => acc ||| (pb.2 <<< pb.1)) 0

/-- The bits of a subset `S` of `k` positions, as `k` words `0` or `1`. -/
def subsetBits (k S : Nat) : List Word := (List.range k).map fun j => if S.testBit j then 1 else 0

/-- A block over `k` input bits (registers `0 … k-1`) whose last register is `T` of them: the
algebraic normal form, one `andx` per product of two or more bits, then one `lin` that XORs each
product shifted into the bits of its coefficient. `St.lookup` checks it on every input. -/
def anfBlock (k : Nat) (T : List Word → Word) : List AOp := Id.run do
  let zr := k
  let mut ops : Array AOp := #[.lin 0 []]
  let mut mono : Array Nat := #[0]
  for S in List.range' 1 (2 ^ k - 1) do
    let top := Nat.log2 S
    if S == 2 ^ top then mono := mono.push top
    else
      ops := ops.push (.andx (mono[S - 2 ^ top]!) top zr)
      mono := mono.push (k + ops.size - 1)
  let vals : Array Word := (Array.range (2 ^ k)).map fun U => T (subsetBits k U)
  let coef (S : Nat) : Word :=
    (List.range (2 ^ k)).foldl (fun acc U => if U &&& S == U then acc ^^^ vals[U]! else acc) 0
  let mut terms : Array (Nat × Dsig.Compiler.Arx.Sh) := #[]
  for S in List.range' 1 (2 ^ k - 1) do
    let c := coef S
    for t in List.range 64 do
      if c.getLsbD t then terms := terms.push (mono[S]!, .shl t)
  ops := ops.push (.lin (coef 0) terms.toList)
  return ops.toList

/-- Bit `p` of register `r`, for each `p`: a shift and a mask, no advice. -/
def B.bits (b : B) (r : Nat) : List Nat → B × List Nat
  | [] => (b, [])
  | p :: ps =>
    let p1 := b.push (.lin 0 [(r, .shr p)])
    let p2 := p1.1.push (.andc p1.2 1)
    let p3 := p2.1.bits r ps
    (p3.1, p2.2 :: p3.2)

/-- Append a block written against registers `0 … ins.length - 1`, reading them from `ins`
(`Dsig.Compiler.Arx.relocate`); its last register. -/
def B.block (b : B) (ins : List Nat) (ops : List AOp) : B × Nat :=
  ({ b with ops := b.ops ++ (Dsig.Compiler.Arx.relocate ins (b.nin + b.ops.size) ops).toArray },
    b.nin + b.ops.size + ops.length - 1)

/-- A load of `op`'s width at `base + x`, where register `r` holds `x` and is zero outside the
mask `m` (at most six bits): every such address holds read-only bytes no store has touched, and
the value is computed from the bits of `x` by an `anfBlock` checked on every value of them. -/
def St.lookup (cfg : Cfg) (σ : St) (r : Nat) (m base : Word) (op : LOp) : Option (St × Sym) :=
  let ps := posOf m
  let k := ps.length
  let n := op.width.bytes
  let addr (bs : List Word) : Word := base + assemble ps bs
  let T (bs : List Word) : Word := op.ext (cfg.romWord (addr bs))
  let cands := bitList k
  if k ≤ 6 && cands.all (fun bs => (List.range n).all (fun i => σ.romOk cfg (addr bs + BitVec.ofNat 64 i)) &&
      (σ.log.reverse.find? (·.overlaps (addr bs) n)).isNone) then
    let ops := anfBlock k T
    if decide (Dsig.Compiler.Arx.OpsWF k ops) && !ops.isEmpty &&
        cands.all (fun bs => (Dsig.Compiler.Arx.evalOps bs ops).getD (k + ops.length - 1) 0 == T bs) then
      let p1 := σ.b.bits r ps
      let p2 := p1.1.block p1.2 ops
      some ({ σ with b := p2.1, roms := σ.roms ++ (cands.flatMap fun bs =>
        (List.range n).map fun i => addr bs + BitVec.ofNat 64 i).toArray }, .reg p2.2 ones)
    else none
  else none

/-- A branch that goes the way of `x ≠ y` (`bne` taken, `beq` not taken). -/
def neDir (op : BOp) (d : Bool) : Bool := (op == .bne && d) || (op == .beq && !d)

/-- `x ≠ y` as a lazy sum being nonzero: its register, its constant and its width. -/
def neOff : Sym → Sym → Option (Nat × Word × Bool)
  | .off r _ c w, .const k => if k = 0 then some (r, c, w) else if w then none else some (r, c - k, false)
  | .const k, .off r _ c false => some (r, c - k, false)
  | _, _ => none

/-- The register and constant that `r + c` is after following the constant additions `r` was made by. -/
def B.root (b : B) : Nat → Nat → Word → Nat × Word
  | 0, r, c => (r, c)
  | n + 1, r, c => match b.ops[r - b.nin]? with
    | some (.addc i d) => if b.holds r (.addc i d) then b.root n i (c + d) else (r, c)
    | _ => (r, c)

/-- The instructions that read an `off` symbol without writing it: adding a constant, a load
from a read-only table at a constant plus a register (`St.lookup`), and a branch on its differing from a
constant, which becomes a pending condition. `none` when the instruction or its operand is not of
that kind. -/
def St.lazy (cfg : Cfg) (σ : St) (len : Word) (i : Instr) (dirs : List Bool) : Option (St × List Bool) :=
  match i with
  | .rtype .add rd rs1 rs2 =>
    match σ.rd rs1, σ.rd rs2 with
    | .const c, .reg r m | .reg r m, .const c => some (σ.wr len rd σ.b (mkOff r m c false), dirs)
    | .const c, .off r m c' false | .off r m c' false, .const c =>
      some (σ.wr len rd σ.b (mkOff r m (c' + c) false), dirs)
    | _, _ => none
  | .load op rd rs1 imm =>
    match σ.rd rs1 with
    | .off r m c false =>
      (σ.lookup cfg r m (c + imm.signExtend 64) op).map fun (σ1, y) => (σ1.wr len rd σ1.b y, dirs)
    | _ => none
  | .itype .addi rd rs1 imm =>
    match σ.rd rs1 with
    | .reg r m => some (σ.wr len rd σ.b (mkOff r m (imm.signExtend 64) false), dirs)
    | .off r m c false => some (σ.wr len rd σ.b (mkOff r m (c + imm.signExtend 64) false), dirs)
    | _ => none
  | .addiw rd rs1 imm =>
    match σ.rd rs1 with
    | .reg r m => some (σ.wr len rd σ.b (.off r m (imm.signExtend 64) true), dirs)
    | .off r m c _ => some (σ.wr len rd σ.b (.off r m (c + imm.signExtend 64) true), dirs)
    | _ => none
  | .branch op rs1 rs2 imm =>
    match dirs with
    | d :: dirs' =>
      if neDir op d && (!d || aligned2 (σ.pc + imm.signExtend 64)) then
        (neOff (σ.rd rs1) (σ.rd rs2)).map fun p =>
          let q := σ.b.root σ.b.ops.size p.1 p.2.1
          ({ σ with pc := (if d then σ.pc + imm.signExtend 64 else σ.pc + len),
                    pend := σ.pend ++ [(q.1, ones, q.2, p.2.2)] }, dirs')
      else none
    | [] => none
  | _ => none

/-- An instruction's effect on the lifter's state, and the directions left: lazily, else with its
operands written as its meaning says, else (when it needs the port) after the stores were written
into the port (`St.flush`). -/
def liftInstr (cfg : Cfg) (σ : St) (len : Word) (i : Instr) (dirs : List Bool) : Option (St × List Bool) :=
  match σ.lazy cfg len i dirs with
  | some p => some p
  | none => (σ.forceRegs (instrReads i)).bind fun σ' =>
    match liftCore cfg σ' len i dirs with
    | some p => some p
    | none =>
      if decide (σ'.acc.size < cfg.nport) && !(σ'.flushed && σ'.log.isEmpty) then
        (σ'.flush cfg).bind fun σ'' => liftCore cfg σ'' len i dirs
      else none

/-- Fetch, check and lift the instruction at the pc, 16 or 32 bits long. -/
def liftOne (cfg : Cfg) (σ : St) (dirs : List Bool) : Option (St × List Bool) :=
  if aligned2 σ.pc then
    match decodeWord (cfg.code σ.pc) with
    | some (i, len) => liftInstr cfg { σ with pcs := σ.pcs.push σ.pc } len i dirs
    | none => none
  else none

/-! ## A branch with both arms

A branch on a value only the program's inputs decide has no direction to list. Where both ways meet again after
a few instructions (`Fork`), the lifter runs both arms, each from the state before the branch, and at the
meeting point selects every register and every stored range by the branch's condition (`St.meet`). The program's
text and its control path are then the same whichever way the machine goes.

Running the arm the machine does not take is allowed because nothing it leaves is kept that a selection does not
undo: it adds operations, which are total, and reads of constant bytes; it may add no condition register, pending
condition, port access or output byte (`St.sameEffects`), so a trap, a division, a memory access that is not
forwarded or a `write` in an arm refuses the fork. The values the selection reads are read in each arm's own
memory, before either arm's stores are dropped. -/

/-- The value of `y` where register `m` is all ones, of `x` where it is zero: nothing when they are one symbol,
else at most one AND (`B.sel`). -/
def B.join (b : B) (m : Nat) (x y : Sym) : Option (B × Sym) :=
  if x = y then some (b, x)
  else (b.force x).bind fun p => (p.1.force y).bind fun q => q.1.sel m q.2 p.2

/-- `B.join` of each pair. -/
def B.joins (m : Nat) : List (Sym × Sym) → B → Option (B × List Sym)
  | [], b => some (b, [])
  | p :: ps, b => (b.join m p.1 p.2).bind fun q => (B.joins m ps q.1).map fun r => (r.1, q.2 :: r.2)

/-- A symbol whose low `w` bytes are those at `a`. -/
def St.valAt (cfg : Cfg) (σ : St) (a : Word) (w : SWidth) : Option (St × Sym) :=
  (σ.bytesAt cfg a w.bytes).bind fun r =>
    if r.2.2 = 0 then some (r.1, r.2.1)
    else (r.1.b.force r.2.1).bind fun p => (p.1.shr (8 * r.2.2) p.2).map fun q => ({ r.1 with b := q.1 }, q.2)

/-- The stored ranges `T` as records over both arms: each range's bytes read in either arm's memory, and the
selection of the two. The operations and the read-only addresses go through every read. -/
def St.joinRecs (cfg : Cfg) (m : Nat) (σ1 σ2 : St) :
    List (Word × SWidth) → B → Array Word → Option (B × Array Word × List (Rec Sym))
  | [], b, R => some (b, R, [])
  | (a, w) :: T, b, R =>
    (St.valAt cfg { σ1 with b := b, roms := R } a w).bind fun p1 =>
    (St.valAt cfg { σ2 with b := p1.1.b, roms := p1.1.roms } a w).bind fun p2 =>
    (p2.1.b.join m p1.2 p2.2).bind fun q =>
      (St.joinRecs cfg m σ1 σ2 T q.1 p2.1.roms).map fun r => (r.1, r.2.1, ⟨a, w, q.2⟩ :: r.2.2)

/-- The ranges of the records one log has and the other has not. A guess: `St.meet` checks that the logs
agree on every other record. -/
def touched (l1 l2 : List (Rec Sym)) : List (Word × SWidth) :=
  let table (l : List (Rec Sym)) : Std.HashMap (Nat × Nat) Sym :=
    l.foldl (fun t r => t.insert (r.a.toNat, r.w.bytes) r.y) {}
  let t1 := table l1
  let t2 := table l2
  let only (l : List (Rec Sym)) (t : Std.HashMap (Nat × Nat) Sym) :=
    (l.filter fun r => t[(r.a.toNat, r.w.bytes)]? != some r.y).map fun r => (r.a, r.w)
  (only l1 t2 ++ only l2 t1).eraseDups

/-- The record's range is one of `T`. -/
def Rec.isIn {α : Type} (T : List (Word × SWidth)) (r : Rec α) : Bool := T.contains (r.a, r.w)

/-- **The two arms' states as one**: every register selected, every range that one arm stored and the other did
not (or stored otherwise) selected from the bytes both have there, every other record kept. `σ2`'s operations,
read-only addresses and pcs extend `σ1`'s (`liftFork`). -/
def St.meet (cfg : Cfg) (m : Nat) (σ1 σ2 : St) : Option St :=
  let T := touched σ1.log σ2.log
  let P := σ1.log.filter fun r => !r.isIn T
  if P = σ2.log.filter (fun r => !r.isIn T) then
    (St.joinRecs cfg m σ1 σ2 T σ2.b σ2.roms).bind fun q =>
      (B.joins m ((List.finRange 32).map fun r => (σ1.rd r, σ2.rd r)) q.1).map fun u =>
        let regs := u.2.toArray
        { σ2 with b := u.1, roms := q.2.1, log := P ++ q.2.2, regs := fun r => regs.getD r.val (.const 0) }
  else none

/-- An arm left the machine nothing but operations, constant bytes read, registers and records. (An arm's
condition registers, pending conditions and accesses extend the state's before it, so their numbers say so.) -/
def St.sameEffects (β σ : St) : Bool :=
  σ.conds.size == β.conds.size && σ.pend.length == β.pend.length && σ.acc.size == β.acc.size &&
    σ.out == β.out && σ.flushed == β.flushed

/-- `n` steps of `stp` from `σ`, with no direction to take. -/
def liftArm (stp : St → List Bool → Option (St × List Bool)) : Nat → St → Option St
  | 0, σ => some σ
  | n + 1, σ => (stp σ []).bind fun p => liftArm stp n p.1

/-- **The branch at the pc with both of its arms**, as one step. Its operands are written, its condition is one
register, and that register's bit in every place selects. A condition the lifter knows takes its own arm. -/
def liftFork (cfg : Cfg) (stp : St → List Bool → Option (St × List Bool)) (k : Fork) (σ : St) : Option St :=
  if aligned2 σ.pc then
    match decodeWord (cfg.code σ.pc) with
    | some (.branch op rs1 rs2 imm, len) =>
      (St.forceRegs { σ with pcs := σ.pcs.push σ.pc } [rs1, rs2]).bind fun β =>
      (β.b.cond op (β.rd rs1) (β.rd rs2)).bind fun q =>
        if aligned2 (σ.pc + imm.signExtend 64) then
          match q.2 with
          | .const c =>
            if c = 1 then liftArm stp k.taken { β with b := q.1, pc := σ.pc + imm.signExtend 64 }
            else if c = 0 then liftArm stp k.fall { β with b := q.1, pc := σ.pc + len }
            else none
          | .reg i _ =>
            let s := q.1.splat i 0
            (liftArm stp k.fall { β with b := s.1, pc := σ.pc + len }).bind fun σ1 =>
            (liftArm stp k.taken { β with b := σ1.b, roms := σ1.roms, pcs := σ1.pcs,
                                          pc := σ.pc + imm.signExtend 64 }).bind fun σ2 =>
              if β.sameEffects σ1 && β.sameEffects σ2 && σ1.pc == σ2.pc then St.meet cfg s.2 σ1 σ2 else none
          | _ => none
        else none
    | _ => none
  else none

/-- **One step of a region**: the instruction at the pc (`liftOne`), or the fork there, whose arms may hold
forks `d` deep. -/
def liftStep (cfg : Cfg) : Nat → St → List Bool → Option (St × List Bool)
  | 0, σ, dirs => liftOne cfg σ dirs
  | d + 1, σ, dirs =>
    match cfg.forks.find? (·.pc == σ.pc) with
    | some k => (liftFork cfg (liftStep cfg d) k σ).map (·, dirs)
    | none => liftOne cfg σ dirs

/-- How deep forks nest. -/
def forkDepth : Nat := 8

/-! ## The region's end -/

/-- `32` for a condition on the low 32 bits, else `0`. -/
def shW (w : Bool) : Nat := if w then 32 else 0

/-- A check that register `r` avoids a run of values: `((r - a) ≪ shW w) ≥ K`, where `K` is the
run's length shifted the same way. It implies every pending condition `(r, _, c, w)` whose `-c`
it covers (`Chk.covers`). -/
structure Chk where
  r : Nat
  w : Bool
  a : Word
  K : Word
  deriving Repr

def Chk.covers (k : Chk) (e : Nat × Word × Word × Bool) : Bool :=
  e.1 == k.r && e.2.2.2 == k.w && ((-e.2.2.1 - k.a) <<< shW k.w).ult k.K

/-- The check's register: `1` exactly when `K - 1 < (r - a) ≪ shW w`. -/
def B.chk (b : B) (k : Chk) : B × Nat :=
  let p1 := if k.a = 0 then (b, k.r) else b.push (.addc k.r (-k.a))
  let p2 := if k.w then p1.1.push (.lin 0 [(p1.2, .shl 32)]) else p1
  let p3 := p2.1.push (.lin (k.K - 1) [])
  p3.1.push (.ltu p3.2 p2.2)

def B.chks (b : B) : List Chk → B × List Nat
  | [] => (b, [])
  | k :: ks =>
    let p := b.chk k
    let ps := p.1.chks ks
    (ps.1, p.2 :: ps.2)

/-- Sorted distinct numbers as ranges (first, how many numbers it spans): consecutive ones, or three and
more evenly spaced by at most a page, as one range. -/
def runsOf (ns : List Nat) : List (Nat × Nat) := Id.run do
  let xs := ns.toArray
  let mut out : Array (Nat × Nat) := #[]
  let mut i := 0
  for _ in ns do
    if i ≥ xs.size then break
    let gap := xs.getD (i + 1) 0 - xs[i]!
    let mut j := i
    for _ in ns do
      if j + 1 < xs.size && xs.getD (j + 1) 0 - xs[j]! == gap then j := j + 1 else break
    if j > i && (gap == 1 || (j ≥ i + 2 && gap ≤ 4096)) then
      out := out.push (xs[i]!, xs[j]! - xs[i]! + 1)
      i := j + 1
    else
      out := out.push (xs[i]!, 1)
      i := i + 1
  return out.toList

/-- The checks for the pending conditions: per register and width, one per run of the values the
conditions exclude. `St.finish` checks that they cover every pending condition. -/
def checksOf (pend : List (Nat × Word × Word × Bool)) : List Chk :=
  let keys := (pend.map fun e => (e.1, e.2.2.2)).eraseDups
  keys.flatMap fun (r, w) =>
    let ns := ((pend.filter fun e => e.1 == r && e.2.2.2 == w).map fun e =>
      if w then (-e.2.2.1).toNat % 2 ^ 32 else (-e.2.2.1).toNat).eraseDups.mergeSort
    (runsOf ns).map fun (a, n) => ⟨r, w, BitVec.ofNat 64 a, BitVec.ofNat 64 n <<< shW w⟩

/-- The region's end: one condition register per check of the pending conditions, then every
register and stack slot written out (no `off` symbol left). -/
def St.finish (σ : St) : Option St :=
  let ks := checksOf σ.pend
  if σ.pend.all (fun e => ks.any (·.covers e)) && ks.all (fun k => k.K != 0 && k.r < σ.b.nin + σ.b.ops.size) then
    let ps := σ.b.chks ks
    let σ1 := { σ with b := ps.1, conds := σ.conds ++ ps.2.toArray }
    (σ1.forceRegs (List.finRange 32)).bind fun σ2 =>
      (σ2.forceLog σ2.log.length 0).bind fun σ3 =>
        if (List.finRange 32).all (fun r => !(σ3.rd r).isOff) && σ3.log.all (fun e => !e.y.isOff) &&
            σ3.out.all (fun e => !e.isOff) then
          some σ3
        else none
  else none

/-- `n` steps from `σ`: instructions, or forks with their arms. -/
def liftN (cfg : Cfg) : Nat → St → List Bool → Option (St × List Bool)
  | 0, σ, dirs => some (σ, dirs)
  | n + 1, σ, dirs => do
    let (σ', dirs') ← liftStep cfg forkDepth σ dirs
    liftN cfg n σ' dirs'

/-- The 32 registers' symbols in a table. -/
def regArr (f : Reg → Sym) : Array Sym := (List.finRange 32).toArray.map f

theorem regArr_get (f : Reg → Sym) : (fun r : Reg => (regArr f)[r.val]!) = f := by
  funext r
  have hr := r.isLt
  simp [regArr, getElem!_pos, hr]

/-- `liftN` with the register file read from a table before each instruction (`St.set` adds one
closure per write, so reading a register through the closures costs the region's length). -/
def liftNF (cfg : Cfg) : Nat → St → List Bool → Option (St × List Bool)
  | 0, σ, dirs => some (σ, dirs)
  | n + 1, σ, dirs => do
    let a := regArr σ.regs
    let (σ', dirs') ← liftStep cfg forkDepth { σ with regs := fun r => a[r.val]! } dirs
    liftNF cfg n σ' dirs'

@[csimp] theorem liftN_eq_F : @liftN = @liftNF := by
  funext cfg n
  induction n with
  | zero => rfl
  | succ n ih => funext σ dirs; simp only [liftN, liftNF, regArr_get, ih]

/-- The value at entry of a register `Cfg.known` names. -/
def Cfg.knownOf (cfg : Cfg) (r : Reg) : Option Word := (cfg.known.find? (·.1 = r)).map (·.2)

/-- The lifter's state at the region's start: `x0` is zero, each known register its value, each
input register its input word, every other register as it was. -/
def St.start (cfg : Cfg) (pc : Word) : St where
  pc := pc
  regs := fun r =>
    if r = 0 then .const 0
    else match cfg.knownOf r with
      | some c => .const c
      | none => if Src.reg r ∈ cfg.srcs then .reg (cfg.srcs.idxOf (.reg r)) ones else .init r
  log := []
  b := { nin := cfg.srcs.length + cfg.nport, ops := #[] }
  conds := #[]
  pend := []
  pcs := #[]
  roms := #[]
  out := #[]
  acc := #[]
  flushed := false
  nfl := 0
  nflr := 0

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
machine register or a store, and each output byte (once). -/
def outputsOf (σ : St) : List Nat :=
  let rs := ((List.finRange 32).flatMap fun r => symOut (σ.rd r)) ++ σ.log.flatMap (fun e => symOut e.y) ++
    σ.out.toList.flatMap symOut ++ σ.acc.toList.flatMap fun x => x.key :: x.wr.toList
  σ.conds.toList ++ rs.eraseDups

/-- No store shares a byte with an instruction the region fetched; once the stores went into the port, every
fetched byte is one no store reaches (`Cfg.ro`), so no port write reaches the code either. -/
def codeApart (cfg : Cfg) (σ : St) : Bool :=
  σ.log.all (fun r => σ.pcs.all fun p => !r.overlaps p 4) &&
    (!σ.flushed || σ.pcs.all fun p => (List.range 4).all fun i => cfg.ro (p + BitVec.ofNat 64 i))

/-- Lift `n` steps from `pc` along `dirs` (every direction used). -/
def lift (cfg : Cfg) (pc : Word) (n : Nat) (dirs : List Bool) : Option Lifted :=
  match liftN cfg n (St.start cfg pc) dirs with
  | some (σ, []) =>
    if codeApart cfg σ then σ.finish.map fun σ => ⟨cfg, σ, ⟨cfg.srcs.length + cfg.nport, σ.b.ops.toList, outputsOf σ⟩⟩
    else none
  | _ => none

end RvLift.Arx
