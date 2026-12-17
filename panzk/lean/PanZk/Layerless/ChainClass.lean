import PanZk.Layerless.ChainProg

/-!
# `PanZk.Layerless.ChainClass` — the chain as the cycle registers it

`cls` is the chain's program (`ChainProg.chainProg`) as a class of the kit (`Kit.Class`): fifty-six
state words; each turn publishes the 112 words of its call, seven header words (the 50-byte digest
of the signed call, which no program reads, as for the other classes of the kit) and the refusal
code. Its four hash ports are `ChainProg.ports`. One registration at the constant start of
fifty-six zero words serves every chain: a cell is named by its `open`.

The facts the kit needs of the program are checked here by evaluation: it passes the compiler's
check (`chain_ok`) and no path takes a tick (`chain_ticks`). `block_scoped` (every bound word of
the block reads only slots before its own) is what `ChainWords.bound_sat` needs to read the
block's bound words as equations.

The circuit's counters fitting 32 bits (`progWordCost < 2 ^ 32`, which `Kit.Class.circuit_fits`
and `bytes_sound` take) is not a theorem here: the kernel's evaluation of `progWordCost` for this
program peaks at 2.6 GB, over the module budget, and grows with the block's bound words. The
emitter decodes the bytes it writes and compares their counters with the circuit's
(`ClassEmit.write`); `progWordCost` is 43,264,864.
-/

namespace PanZk.Layerless.ChainProg

open PanZk.Bushel
open PanZk.Bushel.Kit
open PanZk.Zkvm.WordCompile

set_option autoImplicit false

theorem chain_ok : chainProg.ok sg = true := by decide +kernel

/-- The program is straight-line: no path takes a tick. -/
theorem chain_ticks : chainProg.maxTicks ≤ 3 := by decide +kernel

/-- The block's bound words read only slots before their own. -/
theorem block_scoped : ChainWords.Scoped letBase blockP.lets = true := by decide +kernel

/-- The chain as the cycle registers it. -/
def cls : Kit.Class Call St Res Why where
  K := shape
  k := Cell.count_
  hdr := 7
  parms := parms
  arms := arms
  words := Call.w
  ofWords := Call.ofFn
  cells := St.w
  ofCells := St.ofFn
  results := fun r => [r.why]
  after := Res.st
  words_of := fun _ => rfl
  cells_of := fun _ => rfl
  cells_len := St.len
  cells_inj := fun _ _ h => St.ext' h
  env_eq := fun _ _ => rfl
  cells_eq := fun _ => rfl
  run := run_words
  ok := chain_ok
  ticks := chain_ticks
  k_le := by decide
  hdr_le := by decide
  hashes := ports

#assert_std_axioms chain_ok chain_ticks block_scoped

/-! ## The hint recipes as bytes -/

def pushU32 (b : ByteArray) (n : Nat) : ByteArray :=
  (List.range 4).foldl (fun b i => b.push (UInt8.ofNat (n / 2 ^ (8 * i) % 256))) b

def pushU64 (b : ByteArray) (n : Nat) : ByteArray :=
  (List.range 8).foldl (fun b i => b.push (UInt8.ofNat (n / 2 ^ (8 * i) % 256))) b

def binopCode : PanZk.Pancake.Binop → Nat
  | .Add => 0 | .Sub => 1 | .And => 2 | .Or => 3 | .Xor => 4

def cmpCode : PanZk.Pancake.Cmp → Nat
  | .Equal => 0 | .Lower => 1 | .Less => 2 | .Test => 3 | .NotEqual => 4 | .NotLower => 5
  | .NotLess => 6 | .NotTest => 7

def shiftCode : PanZk.Pancake.Shift → Nat
  | .Lsl => 0 | .Lsr => 1 | .Asr => 2 | .Ror => 3

/-- An expression in prefix form: a tag byte, then its fields and operands. -/
def pushExp (b : ByteArray) : BExp → ByteArray
  | .const w => pushU64 (b.push 0) w.toNat
  | .var i => pushU32 (b.push 1) i
  | .op o x y => pushExp (pushExp ((b.push 2).push (UInt8.ofNat (binopCode o))) x) y
  | .mul x y => pushExp (pushExp (b.push 3) x) y
  | .cmp c x y => pushExp (pushExp ((b.push 4).push (UInt8.ofNat (cmpCode c))) x) y
  | .shift s x n => pushExp (pushU32 ((b.push 5).push (UInt8.ofNat (shiftCode s))) n) x

def pushExps (b : ByteArray) (xs : List BExp) : ByteArray :=
  xs.foldl pushExp (pushU32 b xs.length)

/-- `chain_step.hints`: `"CHNH"`, version `2`, the slot of the first bound word (`letBase`), the
block's bound words (a count, then each expression; bound word `j` is slot `letBase + j` and reads
only slots before its own), the number of hints, then for each hint in the order the host fills
them its operand slots (a count, then each slot), the words of its numerator (a count, then each
word's expression, low word first) and those of its divisor (likewise). An expression reads call
and state slots and bound words; the host evaluates the bound words in the call's words as they
stand after the hints before. -/
def hintBytes : ByteArray :=
  let head := pushU32 (pushU32 "CHNH".toUTF8 2) letBase
  let head := pushExps head blockP.lets
  recipes.foldl (fun b r =>
    let b := r.slots.foldl pushU32 (pushU32 b r.slots.length)
    pushExps (pushExps b r.num) r.den) (pushU32 head recipes.length)

/-- `chain_step.layout`: one line `name slot` per word. -/
def layoutText : String := String.join (layout.map fun (n, k) => s!"{n} {k}\n")

end PanZk.Layerless.ChainProg
