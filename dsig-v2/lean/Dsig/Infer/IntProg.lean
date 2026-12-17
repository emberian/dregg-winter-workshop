import Dsig.Hypergraph.Net

/-! # `Dsig.Infer.IntProg`: integer programs, the arithmetic a token certificate is about

The forward pass a proof of inference covers is an integer program: a list of instructions over
registers holding integers, with no floating point and no rounding mode. `Prog.run` is the
canonical computation. A host that holds the program recomputes it bit for bit on any machine,
and `Dsig.Infer.Compile` turns the same program into the circuit a proof is about.

The instructions are the ones fixed-point inference needs:

* `input lo hi`: the next public input, which the receiver has checked lies in `[lo, hi]`.
* `const c`.
* `matvec rows cols m srcs`: `rows` registers, register `i` the dot product of row `i` of the
  row-major integer matrix `m` with the registers `srcs`. Weights are these matrices.
* `mul a b`.
* `shr a s w`: `⌊a / 2^s⌋`, a rescale. `w` is the number of bytes the circuit range-checks the
  result in.
* `clamp a lo n k`: `a` saturated to `[lo, lo + 2^n - 1]`.
* `lut t a`: entry `a` of table `t`. Nonlinear activations are tables over saturated inputs.
* `isqrt a k`: `⌊√a⌋`.
* `divf a b w k`: `⌊a / b⌋` for `a ≥ 0`, `b ≥ 1`.
* `sel f a b`: `b + f (a - b)` for a flag `f ∈ {0, 1}`: `a` when `f = 1`, `b` when `f = 0`.

`Prog.bounds` is an interval analysis. A program that passes it (`Prog.ok`) has every register
inside a fixed interval on every admissible input, every table index in range, and every value
the circuit handles below `2^59` in absolute value, so the field `F_p`, `p = 2^61 - 2^54 + 1`,
never wraps.
-/
namespace Dsig.Infer

set_option autoImplicit false

inductive Instr where
  | input (lo hi : Int)
  | const (c : Int)
  | matvec (rows cols : Nat) (m : List Int) (srcs : List Nat)
  | mul (a b : Nat)
  | shr (a s w : Nat)
  | clamp (a : Nat) (lo : Int) (n k : Nat)
  | lut (t a : Nat)
  | isqrt (a k : Nat)
  | divf (a b w k : Nat)
  | sel (f a b : Nat)
  deriving Repr, DecidableEq, Inhabited

structure Prog where
  tables : List (List Int)
  code : List Instr
  outs : List Nat
  deriving Repr

/-- Registers an instruction defines. -/
def Instr.width : Instr → Nat
  | .matvec r _ _ _ => r
  | _ => 1

def dot : List Int → List Int → Int
  | m :: ms, x :: xs => m * x + dot ms xs
  | _, _ => 0

/-- The first `r` rows of a row-major matrix with `c` columns. -/
def matRows (c : Nat) : Nat → List Int → List (List Int)
  | 0, _ => []
  | r + 1, m => m.take c :: matRows c r (m.drop c)

/-- `⌊√n⌋` for `n < 4^bits`, most significant bit first. -/
def floorSqrtGo (n : Nat) : Nat → Nat → Nat
  | 0, r => r
  | k + 1, r => if (r + 2 ^ k) * (r + 2 ^ k) ≤ n then floorSqrtGo n k (r + 2 ^ k) else floorSqrtGo n k r

def floorSqrt (n : Nat) : Nat := floorSqrtGo n 32 0

def clampInt (lo hi x : Int) : Int := if x < lo then lo else if hi < x then hi else x

/-- One instruction: the registers it appends and the inputs left. -/
def Instr.exec (tabs : List (List Int)) (reg : Array Int) (ins : List Int) : Instr → Array Int × List Int
  | .input _ _ => (reg.push (ins.headD 0), ins.tail)
  | .const c => (reg.push c, ins)
  | .matvec r c m srcs =>
    let xs := srcs.map fun a => reg.getD a 0
    (reg ++ ((matRows c r m).map fun row => dot row xs).toArray, ins)
  | .mul a b => (reg.push (reg.getD a 0 * reg.getD b 0), ins)
  | .shr a s _ => (reg.push (reg.getD a 0 / 2 ^ s), ins)
  | .clamp a lo n _ => (reg.push (clampInt lo (lo + 2 ^ n - 1) (reg.getD a 0)), ins)
  | .lut t a => (reg.push ((tabs.getD t []).getD (reg.getD a 0).toNat 0), ins)
  | .isqrt a _ => (reg.push (floorSqrt (reg.getD a 0).toNat : Nat), ins)
  | .divf a b _ _ => (reg.push (reg.getD a 0 / reg.getD b 0), ins)
  | .sel f a b => (reg.push (reg.getD b 0 + reg.getD f 0 * (reg.getD a 0 - reg.getD b 0)), ins)

def execAll (tabs : List (List Int)) : List Instr → Array Int → List Int → Array Int
  | [], reg, _ => reg
  | i :: is, reg, ins =>
    let r := i.exec tabs reg ins
    execAll tabs is r.1 r.2

/-- Every register of a run on the public inputs `ins`. -/
def Prog.regs (p : Prog) (ins : List Int) : Array Int := execAll p.tables p.code #[] ins

/-- **The canonical computation.** -/
def Prog.run (p : Prog) (ins : List Int) : List Int :=
  let regs := p.regs ins
  p.outs.map fun r => regs.getD r 0

/-! ## Interval analysis -/

abbrev Bnd := Int × Int

/-- Every value the circuit handles stays below this in absolute value. -/
def limit : Int := 2 ^ 59

def inLimit (b : Bnd) : Bool := decide (-limit ≤ b.1) && decide (b.1 ≤ b.2) && decide (b.2 ≤ limit)

def scaleBnd (c : Int) (b : Bnd) : Bnd := if 0 ≤ c then (c * b.1, c * b.2) else (c * b.2, c * b.1)

def addBnd (a b : Bnd) : Bnd := (a.1 + b.1, a.2 + b.2)

def rowBnd : List Int → List Bnd → Bnd
  | m :: ms, b :: bs => addBnd (scaleBnd m b) (rowBnd ms bs)
  | _, _ => (0, 0)

def mulBnd (a b : Bnd) : Bnd :=
  let c := [a.1 * b.1, a.1 * b.2, a.2 * b.1, a.2 * b.2]
  (c.foldl min (a.1 * b.1), c.foldl max (a.1 * b.1))

/-- The interval of `x * x`. -/
def sqBnd (a : Bnd) : Bnd :=
  (if a.1 ≤ 0 ∧ 0 ≤ a.2 then 0 else min (a.1 * a.1) (a.2 * a.2), max (a.1 * a.1) (a.2 * a.2))

def listMin (xs : List Int) : Int := xs.foldl min (xs.headD 0)
def listMax (xs : List Int) : Int := xs.foldl max (xs.headD 0)

/-- The intervals of the registers an instruction defines, or `none` when the instruction's
static requirements fail. -/
def Instr.bounds (tabs : List (List Int)) (b : Array Bnd) : Instr → Option (List Bnd)
  | .input lo hi => if inLimit (lo, hi) then some [(lo, hi)] else none
  | .const c => if inLimit (c, c) then some [(c, c)] else none
  | .matvec r c m srcs =>
    if m.length = r * c ∧ srcs.length = c ∧ srcs.all (· < b.size) then
      let bs := srcs.map fun a => b.getD a (0, 0)
      let rows := (matRows c r m).map fun row => rowBnd row bs
      if rows.all inLimit then some rows else none
    else none
  | .mul x y =>
    if x < b.size ∧ y < b.size then
      let r := if x = y then sqBnd (b.getD x (0, 0)) else mulBnd (b.getD x (0, 0)) (b.getD y (0, 0))
      if inLimit r then some [r] else none
    else none
  | .shr a s w =>
    if a < b.size ∧ 1 ≤ w ∧ 8 * w + s ≤ 58 then
      let ab := b.getD a (0, 0)
      let r : Bnd := (ab.1 / 2 ^ s, ab.2 / 2 ^ s)
      if -(2 ^ (8 * w - 1) : Int) ≤ r.1 ∧ r.2 < 2 ^ (8 * w - 1) then some [r] else none
    else none
  | .clamp a lo n k =>
    if a < b.size ∧ 1 ≤ n ∧ n ≤ 56 ∧ 1 ≤ k ∧ k ≤ 7 then
      let ab := b.getD a (0, 0)
      let hi := lo + 2 ^ n - 1
      if inLimit (lo, hi) ∧ ab.2 - hi ≤ 2 ^ (8 * k) ∧ lo - ab.1 ≤ 2 ^ (8 * k) then some [(lo, hi)] else none
    else none
  | .lut t a =>
    if a < b.size ∧ t < tabs.length then
      let ab := b.getD a (0, 0)
      let tb := tabs.getD t []
      if 0 ≤ ab.1 ∧ ab.2 < tb.length ∧ 0 < tb.length ∧ tb.length ≤ 2 ^ 16 ∧ tb.all (fun v => inLimit (v, v)) then
        some [(listMin tb, listMax tb)]
      else none
    else none
  | .isqrt a k =>
    if a < b.size ∧ 1 ≤ k ∧ k ≤ 3 then
      let ab := b.getD a (0, 0)
      if 0 ≤ ab.1 ∧ ab.2 < 2 ^ (16 * k) then some [((floorSqrt ab.1.toNat : Nat), (floorSqrt ab.2.toNat : Nat))] else none
    else none
  | .divf x y w k =>
    if x < b.size ∧ y < b.size ∧ 1 ≤ w ∧ 1 ≤ k ∧ 8 * w + 8 * k ≤ 58 then
      let xb := b.getD x (0, 0)
      let yb := b.getD y (0, 0)
      if 0 ≤ xb.1 ∧ 1 ≤ yb.1 ∧ yb.2 ≤ 2 ^ (8 * k) ∧ xb.2 / yb.1 < 2 ^ (8 * w) then
        some [(xb.1 / yb.2, xb.2 / yb.1)]
      else none
    else none

  | .sel f x y =>
    if f < b.size ∧ x < b.size ∧ y < b.size then
      let fb := b.getD f (0, 0)
      let xb := b.getD x (0, 0)
      let yb := b.getD y (0, 0)
      if 0 ≤ fb.1 ∧ fb.2 ≤ 1 ∧ inLimit (xb.1 - yb.2, xb.2 - yb.1) then some [(min xb.1 yb.1, max xb.2 yb.2)]
      else none
    else none

def boundsAll (tabs : List (List Int)) : List Instr → Array Bnd → Option (Array Bnd)
  | [], b => some b
  | i :: is, b =>
    match i.bounds tabs b with
    | some bs => boundsAll tabs is (b ++ bs.toArray)
    | none => none

/-- The interval of every register, when every instruction's static requirements hold. -/
def Prog.bounds (p : Prog) : Option (Array Bnd) := boundsAll p.tables p.code #[]

/-- The program passes the interval analysis and its outputs are registers. -/
def Prog.ok (p : Prog) : Bool :=
  match p.bounds with
  | some b => p.outs.all (· < b.size)
  | none => false

/-- The declared intervals of the public inputs, in order. -/
def Prog.inputBounds (p : Prog) : List Bnd :=
  p.code.filterMap fun
    | .input lo hi => some (lo, hi)
    | _ => none

/-- Inputs the receiver admits: one per `input`, each inside its declared interval. -/
def Prog.admits (p : Prog) (ins : List Int) : Prop :=
  ins.length = p.inputBounds.length ∧
    ∀ i (h : i < ins.length) (h' : i < p.inputBounds.length),
      (p.inputBounds[i]).1 ≤ ins[i] ∧ ins[i] ≤ (p.inputBounds[i]).2

end Dsig.Infer
