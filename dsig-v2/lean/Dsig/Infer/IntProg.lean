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
  | matvec (rows cols : Nat) (m : Array Int) (srcs : Array Nat)
  | mul (a b : Nat)
  | shr (a s w : Nat)
  | clamp (a : Nat) (lo : Int) (n k : Nat)
  | lut (t a : Nat)
  | isqrt (a k : Nat)
  | divf (a b w k : Nat)
  | sel (f a b : Nat)
  deriving Repr, DecidableEq, Inhabited, Hashable

structure Prog where
  tables : Array (Array Int)
  code : Array Instr
  outs : Array Nat
  deriving Repr

/-- Registers an instruction defines. -/
def Instr.width : Instr → Nat
  | .matvec r _ _ _ => r
  | _ => 1

/-- Row `i` of the row-major matrix `m` with `c` columns, times the registers `srcs`. -/
def rowDot (m : Array Int) (c i : Nat) (srcs : Array Nat) (reg : Array Int) : Int := Id.run do
  let mut acc : Int := 0
  for j in [0:c] do
    acc := acc + m.getD (i * c + j) 0 * reg.getD (srcs.getD j 0) 0
  return acc

/-- `⌊√n⌋` for `n < 4^bits`, most significant bit first. -/
def floorSqrtGo (n : Nat) : Nat → Nat → Nat
  | 0, r => r
  | k + 1, r => if (r + 2 ^ k) * (r + 2 ^ k) ≤ n then floorSqrtGo n k (r + 2 ^ k) else floorSqrtGo n k r

def floorSqrt (n : Nat) : Nat := floorSqrtGo n 32 0

def clampInt (lo hi x : Int) : Int := if x < lo then lo else if hi < x then hi else x

def Instr.isInput : Instr → Bool
  | .input _ _ => true
  | _ => false

/-- One instruction: the registers with the ones it defines appended. `cur` is the number of
public inputs already read. The register array is extended in place: every value it reads is
computed before the array is touched. -/
def Instr.exec (tabs : Array (Array Int)) (ins : Array Int) (cur : Nat) (reg : Array Int) : Instr → Array Int
  | .input _ _ => reg.push (ins.getD cur 0)
  | .const c => reg.push c
  | .matvec r c m srcs =>
    if r = 1 then
      let v := rowDot m c 0 srcs reg
      reg.push v
    else
      let rows := Array.ofFn (n := r) fun i => rowDot m c i.val srcs reg
      reg ++ rows
  | .mul a b =>
    let v := reg.getD a 0 * reg.getD b 0
    reg.push v
  | .shr a s _ =>
    let v := reg.getD a 0 / 2 ^ s
    reg.push v
  | .clamp a lo n _ =>
    let v := clampInt lo (lo + 2 ^ n - 1) (reg.getD a 0)
    reg.push v
  | .lut t a =>
    let v := (tabs.getD t #[]).getD (reg.getD a 0).toNat 0
    reg.push v
  | .isqrt a _ =>
    let v : Int := (floorSqrt (reg.getD a 0).toNat : Nat)
    reg.push v
  | .divf a b _ _ =>
    let v := reg.getD a 0 / reg.getD b 0
    reg.push v
  | .sel f a b =>
    let v := reg.getD b 0 + reg.getD f 0 * (reg.getD a 0 - reg.getD b 0)
    reg.push v

/-- One instruction of a run: the registers so far and the number of inputs read. -/
def runStep (tabs : Array (Array Int)) (inputs : Array Int) : Array Int × Nat → Instr → Array Int × Nat
  | (reg, cur), i => (i.exec tabs inputs cur reg, if i.isInput then cur + 1 else cur)

/-- Every register of a run on the public inputs `ins`. -/
def Prog.regs (p : Prog) (ins : List Int) : Array Int :=
  (p.code.foldl (runStep p.tables ins.toArray) (Array.mkEmpty p.code.size, 0)).1

/-- **The canonical computation.** -/
def Prog.run (p : Prog) (ins : List Int) : List Int :=
  let regs := p.regs ins
  p.outs.toList.map fun r => regs.getD r 0

/-! ## Interval analysis -/

abbrev Bnd := Int × Int

/-- Every value the circuit handles stays below this in absolute value. -/
def limit : Int := 2 ^ 59

def inLimit (b : Bnd) : Bool := decide (-limit ≤ b.1) && decide (b.1 ≤ b.2) && decide (b.2 ≤ limit)

def scaleBnd (c : Int) (b : Bnd) : Bnd := if 0 ≤ c then (c * b.1, c * b.2) else (c * b.2, c * b.1)

def addBnd (a b : Bnd) : Bnd := (a.1 + b.1, a.2 + b.2)

/-- The interval of row `i` of `m` times registers with the intervals `b`. -/
def rowBnd (m : Array Int) (c i : Nat) (srcs : Array Nat) (b : Array Bnd) : Bnd := Id.run do
  let mut acc : Bnd := (0, 0)
  for j in [0:c] do
    acc := addBnd acc (scaleBnd (m.getD (i * c + j) 0) (b.getD (srcs.getD j 0) (0, 0)))
  return acc

def mulBnd (a b : Bnd) : Bnd :=
  let p1 := a.1 * b.1
  let p2 := a.1 * b.2
  let p3 := a.2 * b.1
  let p4 := a.2 * b.2
  (min (min p1 p2) (min p3 p4), max (max p1 p2) (max p3 p4))

/-- The interval of `x * x`. -/
def sqBnd (a : Bnd) : Bnd :=
  (if a.1 ≤ 0 ∧ 0 ≤ a.2 then 0 else min (a.1 * a.1) (a.2 * a.2), max (a.1 * a.1) (a.2 * a.2))

/-- What the analysis reads of a table: its length, its least and greatest entries, and whether
it has between `1` and `2^16` entries, all within `limit`. Computed once per table. -/
structure TabInfo where
  len : Nat
  lo : Int
  hi : Int
  ok : Bool
  deriving Repr, Inhabited

def tabInfo (t : Array Int) : TabInfo :=
  { len := t.size
    lo := t.foldl min (t.getD 0 0)
    hi := t.foldl max (t.getD 0 0)
    ok := 0 < t.size && t.size ≤ 2 ^ 16 && t.all fun v => inLimit (v, v) }

/-- The intervals of the registers an instruction defines, or `none` when the instruction's
static requirements fail. -/
def Instr.bounds (tabs : Array TabInfo) (b : Array Bnd) : Instr → Option (Array Bnd)
  | .input lo hi => if inLimit (lo, hi) then some #[(lo, hi)] else none
  | .const c => if inLimit (c, c) then some #[(c, c)] else none
  | .matvec r c m srcs =>
    if m.size = r * c ∧ srcs.size = c ∧ srcs.all (· < b.size) then
      let rows := (Array.range r).map fun i => rowBnd m c i srcs b
      if rows.all inLimit then some rows else none
    else none
  | .mul x y =>
    if x < b.size ∧ y < b.size then
      let r := if x = y then sqBnd (b.getD x (0, 0)) else mulBnd (b.getD x (0, 0)) (b.getD y (0, 0))
      if inLimit r then some #[r] else none
    else none
  | .shr a s w =>
    if a < b.size ∧ 1 ≤ w ∧ 8 * w + s ≤ 58 then
      let ab := b.getD a (0, 0)
      let r : Bnd := (ab.1 / 2 ^ s, ab.2 / 2 ^ s)
      if -(2 ^ (8 * w - 1) : Int) ≤ r.1 ∧ r.2 < 2 ^ (8 * w - 1) then some #[r] else none
    else none
  | .clamp a lo n k =>
    if a < b.size ∧ 1 ≤ n ∧ n ≤ 56 ∧ 1 ≤ k ∧ k ≤ 7 then
      let ab := b.getD a (0, 0)
      let hi := lo + 2 ^ n - 1
      if inLimit (lo, hi) ∧ ab.2 - hi ≤ 2 ^ (8 * k) ∧ lo - ab.1 ≤ 2 ^ (8 * k) then some #[(lo, hi)] else none
    else none
  | .lut t a =>
    if a < b.size ∧ t < tabs.size then
      let ab := b.getD a (0, 0)
      let tb := tabs.getD t default
      if 0 ≤ ab.1 ∧ ab.2 < tb.len ∧ tb.ok then some #[(tb.lo, tb.hi)] else none
    else none
  | .isqrt a k =>
    if a < b.size ∧ 1 ≤ k ∧ k ≤ 3 then
      let ab := b.getD a (0, 0)
      if 0 ≤ ab.1 ∧ ab.2 < 2 ^ (16 * k) then some #[((floorSqrt ab.1.toNat : Nat), (floorSqrt ab.2.toNat : Nat))] else none
    else none
  | .divf x y w k =>
    if x < b.size ∧ y < b.size ∧ 1 ≤ w ∧ 1 ≤ k ∧ 8 * w + 8 * k ≤ 58 then
      let xb := b.getD x (0, 0)
      let yb := b.getD y (0, 0)
      if 0 ≤ xb.1 ∧ 1 ≤ yb.1 ∧ yb.2 ≤ 2 ^ (8 * k) ∧ xb.2 / yb.1 < 2 ^ (8 * w) then
        some #[(xb.1 / yb.2, xb.2 / yb.1)]
      else none
    else none
  | .sel f x y =>
    if f < b.size ∧ x < b.size ∧ y < b.size then
      let fb := b.getD f (0, 0)
      let xb := b.getD x (0, 0)
      let yb := b.getD y (0, 0)
      if 0 ≤ fb.1 ∧ fb.2 ≤ 1 ∧ inLimit (xb.1 - yb.2, xb.2 - yb.1) then some #[(min xb.1 yb.1, max xb.2 yb.2)]
      else none
    else none

/-- The interval of every register, when every instruction's static requirements hold. -/
def Prog.bounds (p : Prog) : Option (Array Bnd) := Id.run do
  let tabs := p.tables.map tabInfo
  let mut b : Array Bnd := Array.mkEmpty p.code.size
  for i in p.code do
    match i.bounds tabs b with
    | some bs => b := b ++ bs
    | none => return none
  return some b

/-- The program passes the interval analysis and its outputs are registers. -/
def Prog.ok (p : Prog) : Bool :=
  match p.bounds with
  | some b => p.outs.all (· < b.size)
  | none => false

/-- The declared intervals of the public inputs, in order. -/
def Prog.inputBounds (p : Prog) : List Bnd :=
  p.code.toList.filterMap fun
    | .input lo hi => some (lo, hi)
    | _ => none

/-- Inputs the receiver admits: one per `input`, each inside its declared interval. -/
def Prog.admits (p : Prog) (ins : List Int) : Prop :=
  ins.length = p.inputBounds.length ∧
    ∀ i (h : i < ins.length) (h' : i < p.inputBounds.length),
      (p.inputBounds[i]).1 ≤ ins[i] ∧ ins[i] ≤ (p.inputBounds[i]).2

end Dsig.Infer
