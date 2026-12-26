-- SPDX-License-Identifier: AGPL-3.0-or-later
import RvLift.Arx.Port
import Dsig.Compiler.SlabGadgets

/-!
The lane layout used by dsig_slab::rv_cfg. Build only sees indices. A Frame
is supplied *after* the circuit and the list of ports have been frozen. The
actions compute internal witnesses in allocation order, with RAM writes
interleaved so the second half of a non-crossing store sees the first write.
-/
namespace RvLift.Cfg

open RvLift.Isa Dsig.Compiler.SlabCircuit Dsig.Compiler.SlabGadgets

abbrev Wire := Nat
abbrev Lines := Array (List Wire)

structure Frame where
  elf : Elf
  input : ByteArray
  text : Array Word
  words : Array Word
  cells : Std.HashMap Word Word := ∅
  trace : Array Arx.PW := #[]
  output : ByteArray := .empty
  bad : Bool := false
  taken : Bool := false

def Frame.atW (f : Frame) (i : Wire) : Word := f.words[i]!

structure Net where
  size : Nat := 81
  rows : Array SlabAndRow := #[]
  muls : Array SlabMul64Row := #[]
  actions : Array (Frame → Frame) := #[]
  text : Lines := #[]
  rom : Lines := #[]
  mem : Lines := #[]
  ins : Lines := #[]
  outs : Lines := #[]
  clock : Wire := 34

def Net.circuit (g : Net) : SlabCircuit :=
  { numWords := g.size, pubIoWords := [], andRows := g.rows.toList, mulRows := g.muls.toList }

def Net.execute (g : Net) (f : Frame) : Frame :=
  g.actions.foldl (fun t a => a t) f

abbrev Build := StateM Net

namespace Gate
def en : Wire := 0
def zero : Wire := 81
def ones : Wire := 83
def reg (r : Nat) : Wire := if r == 0 then zero else r + 1
def regs : Array Wire := (Array.range 32).map reg

def act (a : Frame → Frame) : Build Unit :=
  modify fun g => {g with actions := g.actions.push a}

def fresh (compute : Frame → Word) : Build Wire := do
  let i := (← get).size
  modify fun g => {g with size := i+1}
  act fun f => {f with words := f.words.push (compute f)}
  return i

def row (r : SlabAndRow) : Build Unit :=
  modify fun g => {g with rows := g.rows.push r}

def same (a b : Wire) : Build Unit := row (.eqLin (.word a) (.word b))

def pin (dst src : Wire) : Build Unit := do
  same dst src
  act fun f => {f with words := f.words.set! dst (f.atW src)}

def lin (l : SlabLin) : Build Wire := do
  let i ← fresh fun f => l.eval f.atW
  row (.eqLin (.word i) l)
  return i

def sh (x : Wire) (op : SlabShiftOp) : Build Wire := lin (.shift x op)
def left (x : Wire) (k : Nat) := sh x (.sll k.toUInt8)
def right (x : Wire) (k : Nat) := sh x (.srl k.toUInt8)
def arith (x : Wire) (k : Nat) := sh x (.sar k.toUInt8)
def bx (x y : Wire) := lin ((SlabLin.word x).xor (.word y))
def inv (x : Wire) := bx x en
def comp (x : Wire) := bx x ones

def band (x y : Wire) : Build Wire := do
  let z ← fresh fun f => f.atW x &&& f.atW y
  row ⟨.word x, .word y, .word z⟩
  return z

def mask (x : Wire) (c : Word) : Build Wire := do
  let z ← fresh fun f => f.atW x &&& c
  row ⟨.word x, .const c, .word z⟩
  return z

def lit (c : Word) : Build Wire :=
  if c == 0 then pure zero else if c == 1 then pure en else mask ones c

def boolean (x : Wire) : Build Unit := row ⟨.word x, .const 1, .word x⟩

def start : Build Unit := do
  boolean en
  let _ ← lin .zero
  let t ← left en 63
  let _ ← arith t 63

def add (x y : Wire) (checked := false) : Build Wire := do
  let z ← fresh fun f => f.atW x + f.atW y
  row (addCarryRow x y z)
  if checked then row (addTopRow x y z)
  return z

def sub (x y : Wire) : Build Wire := do
  let z ← fresh fun f => f.atW x - f.atW y
  row (addCarryRow y z x)
  return z

def neg (x : Wire) := sub zero x
def bor (x y : Wire) : Build Wire := do bx (← bx x y) (← band x y)
def nz (x : Wire) : Build Wire := do right (← bor x (← neg x)) 63
def eq (x y : Wire) : Build Wire := do inv (← nz (← bx x y))
def eqC (x : Wire) (c : Word) : Build Wire := do eq x (← lit c)

/-- If the signs differ the unsigned comparison is the top bit of y.
Otherwise subtraction cannot overflow the signed range. -/
def lt (x y : Wire) (signed := false) : Build Wire := do
  let d ← sub x y
  let m ← band (← bx x y) (← bx d (if signed then x else y))
  right (← bx d m) 63

def mux (b x y : Wire) : Build Wire := do
  if x == y then return x
  bx y (← band (← neg b) (← bx x y))

def gated (b x : Wire) : Build Wire := do band (← neg b) x

def sext (x : Wire) (n : Nat) : Build Wire := do
  if n == 64 then return x
  arith (← left x (64-n)) (64-n)

def ext (op : LOp) (x : Wire) : Build Wire :=
  match op with
  | .ld => pure x
  | .lbu => mask x 255
  | .lhu => mask x 65535
  | .lwu => mask x 0xffffffff
  | .lb => sext x 8
  | .lh => sext x 16
  | .lw => sext x 32

def shift (op : SOp) (x : Wire) (n : Nat) : Build Wire :=
  match op with
  | .slli => left x n
  | .srli => right x n
  | .srai => arith x n

def barrel (op : SOp) (x amt : Wire) (bits := 6) (scale := 1) : Build Wire := do
  let mut v := x
  for i in [:bits] do
    let b ← mask (← right amt i) 1
    v ← mux b (← shift op v (scale * 2^i)) v
  return v

def mul (x y : Wire) : Build (Wire × Wire) := do
  let lo ← fresh fun f => f.atW x * f.atW y
  let hi ← fresh fun f => MOp.mulhu.eval (f.atW x) (f.atW y)
  let r : SlabMul64Row := ⟨.word x, .word y, .word lo, .word hi⟩
  modify fun g => {g with muls := g.muls.push r}
  return (lo, hi)

/-- Use magnitudes. The zero divisor has q=0 and r=a internally. Its
architectural quotient bypasses the sign correction and is all ones. -/
def divide (x y signed narrow rem : Wire) : Build Wire := do
  let a ← mux narrow (← mask x 0xffffffff) x
  let b ← mux narrow (← mask y 0xffffffff) y
  let sx ← band signed (← right (← mux narrow (← sext a 32) a) 63)
  let sy ← band signed (← right (← mux narrow (← sext b 32) b) 63)
  let u ← mux sx (← neg (← mux narrow (← sext a 32) a)) a
  let v ← mux sy (← neg (← mux narrow (← sext b 32) b)) b
  let q ← fresh fun f => BitVec.ofNat 64 ((f.atW u).toNat / (f.atW v).toNat)
  let r ← fresh fun f => BitVec.ofNat 64 ((f.atW u).toNat % (f.atW v).toNat)
  let (lo,hi) ← mul v q
  same hi zero
  same (← add lo r true) u
  let ok ← nz v
  same (← lt r v) ok
  same (← gated (← inv ok) q) zero
  let quot ← mux ok (← mux (← bx sx sy) (← neg q) q) ones
  let result ← mux rem (← mux sx (← neg r) r) quot
  mux narrow (← sext result 32) result

/-- The step counter includes the terminal lane. Read/write cursors are
advanced by the corresponding Boolean enables. -/
def finish (pc : Wire) (xs : Array Wire) (halt code io read write : Wire) : Build Unit := do
  boolean halt
  same (← band en halt) halt
  pin 39 (← inv halt)
  pin 40 pc
  for r in [1:32] do pin (40+r) xs[r]!
  pin 72 (← add 33 en true)
  pin 73 (← get).clock
  pin 74 (← add 35 read true)
  pin 75 (← add 36 write true)
  pin 76 io
  pin 77 38
  pin 78 halt
  pin 79 code
  pin 80 halt

end Gate
end RvLift.Cfg
