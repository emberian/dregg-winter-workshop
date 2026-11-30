import Dsig.Compiler.RegionDescriptor.WordCells

/-! # `Dsig.Compiler.RegionDescriptor.WordWitness` — the honest witness of a word circuit

`wRowV g V r` is the honest content of row `r` holding gate `g` when the wires carry `V`: the
wire's word `o`, the operand words `x y z`, the auxiliary words `t u`, the carries and the flag.
`wHonestCells` cuts it into the cells of the data columns, and `wWitnessColumns c pin` is the
column list `wColumnsOf` makes of them; `witnessOfW` reads it as a `TableAssignment`.
`wDescriptor_complete`: this witness satisfies the descriptor whenever the public columns hold
the circuit's values. `wDescriptor_valid`: the descriptor passes `validateDescriptor`.

Two sections are generated. `lean/scripts/regiondescriptor/genhonest.py` writes the gate proofs
of `section Honest`, from `wGatesCore` to the doc comment of `wHonest_pub`;
`lean/scripts/regiondescriptor/genvalid.py` writes the last section, `## The descriptor passes the
schema validator`, from the gate and pull lists of `WordDescriptor` and their degrees. Run either
with `--check` to compare the committed text with what it generates. -/

namespace Dsig.Compiler.RegionDescriptor

open Dsig.Piop
open Dsig.Ir
open Dsig.Ir.IntReflect
open Dsig.Compiler.PanCatenaWeld

set_option autoImplicit false

/-- The words and flags of one honest row. -/
structure WRowV where
  o : Nat
  x : Nat
  y : Nat
  z : Nat
  t : Nat
  u : Nat
  v : Nat
  c0 : Nat
  c1 : Nat
  e : Nat

/-- Carry out of the low halves of `a + b`. -/
def carry0 (a b : Nat) : Nat := (a % 4294967296 + b % 4294967296) / 4294967296
/-- Carry out of the high halves of `a + b`. -/
def carry1 (a b : Nat) : Nat := (a / 4294967296 + b / 4294967296 + carry0 a b) / 4294967296

/-- The partial products of the limbs of two words by weight (`1, 2^32, 2^64, 2^96`), as in
`mulP0 .. mulP3`. -/
def mP0 (x y : Nat) : Nat :=
  x % 65536 * (y % 65536) + 65536 * (x % 65536 * (y / 65536 % 65536) + x / 65536 % 65536 * (y % 65536))
def mP1 (x y : Nat) : Nat :=
  x % 65536 * (y / 4294967296 % 65536) + x / 65536 % 65536 * (y / 65536 % 65536) +
    x / 4294967296 % 65536 * (y % 65536) +
  65536 * (x % 65536 * (y / 281474976710656 % 65536) + x / 65536 % 65536 * (y / 4294967296 % 65536) +
    x / 4294967296 % 65536 * (y / 65536 % 65536) + x / 281474976710656 % 65536 * (y % 65536))
def mP2 (x y : Nat) : Nat :=
  x / 65536 % 65536 * (y / 281474976710656 % 65536) + x / 4294967296 % 65536 * (y / 4294967296 % 65536) +
    x / 281474976710656 % 65536 * (y / 65536 % 65536) +
  65536 * (x / 4294967296 % 65536 * (y / 281474976710656 % 65536) +
    x / 281474976710656 % 65536 * (y / 4294967296 % 65536))
def mP3 (x y : Nat) : Nat := x / 281474976710656 % 65536 * (y / 281474976710656 % 65536)

/-- The carries of the honest product rows. -/
def mK1 (x y : Nat) : Nat := mP0 x y / 4294967296
def mK2 (x y : Nat) : Nat := (mP1 x y + mK1 x y) / 4294967296
def mK3 (x y : Nat) : Nat := (mP2 x y + mK2 x y) / 4294967296

/-- The honest row `r` holding gate `g`, given the wire values `V`. -/
def wRowV (g : Option WGate) (V : Nat → Nat) (r : Nat) : WRowV :=
  let o := V r
  let x := V (wxi r g)
  let y := V (wyi r g)
  let z := V (wzi r g)
  match g with
  | some (.add _ _) => { o, x, y, z, t := 0, u := 0, v := 0, c0 := carry0 x y, c1 := carry1 x y, e := 0 }
  | some (.sub _ _) => { o, x, y, z, t := 0, u := 0, v := 0, c0 := carry0 o y, c1 := carry1 o y, e := 0 }
  | some (.ltu _ _) =>
    { o, x, y, z, t := evalBOp .sub x y, u := 0, v := 0, c0 := carry0 (evalBOp .sub x y) y,
      c1 := carry1 (evalBOp .sub x y) y, e := 0 }
  | some (.mul _ _) =>
    { o, x, y, z, t := 0, u := mK1 x y + 4294967296 * mK2 x y, v := 0, c0 := 0, c1 := 0, e := 0 }
  | some (.mulh _ _) =>
    { o, x, y, z, t := x * y % 18446744073709551616, u := mK1 x y + 4294967296 * mK2 x y, v := mK3 x y,
      c0 := 0, c1 := 0, e := 0 }
  | some (.mux _ _ _) =>
    { o, x, y, z, t := z - 1, u := 0, v := 0, c0 := ((z - 1) % 4294967296 + 1) / 4294967296, c1 := 0,
      e := if z = 0 then 1 else 0 }
  | _ => { o, x, y, z, t := 0, u := 0, v := 0, c0 := 0, c1 := 0, e := 0 }

/-- The cells of a row: the 16-bit limbs of its words, its carries and its flag. -/
def WRowV.cell (v : WRowV) : String → Nat
  | "o0" => v.o % 65536
  | "o1" => v.o / 65536 % 65536
  | "o2" => v.o / 4294967296 % 65536
  | "o3" => v.o / 281474976710656 % 65536
  | "t0" => v.t % 65536
  | "t1" => v.t / 65536 % 65536
  | "t2" => v.t / 4294967296 % 65536
  | "t3" => v.t / 281474976710656 % 65536
  | "u0" => v.u % 65536
  | "u1" => v.u / 65536 % 65536
  | "u2" => v.u / 4294967296 % 65536
  | "u3" => v.u / 281474976710656 % 65536
  | "x0" => v.x % 65536
  | "x1" => v.x / 65536 % 65536
  | "x2" => v.x / 4294967296 % 65536
  | "x3" => v.x / 281474976710656 % 65536
  | "y0" => v.y % 65536
  | "y1" => v.y / 65536 % 65536
  | "y2" => v.y / 4294967296 % 65536
  | "y3" => v.y / 281474976710656 % 65536
  | "z0" => v.z % 65536
  | "z1" => v.z / 65536 % 65536
  | "z2" => v.z / 4294967296 % 65536
  | "z3" => v.z / 281474976710656 % 65536
  | "v0" => v.v % 65536
  | "v1" => v.v / 65536 % 65536
  | "xb0" => (v.x % 65536) % 256
  | "xb1" => (v.x / 65536 % 65536) % 256
  | "xb2" => (v.x / 4294967296 % 65536) % 256
  | "xb3" => (v.x / 281474976710656 % 65536) % 256
  | "yb0" => (v.y % 65536) % 256
  | "yb1" => (v.y / 65536 % 65536) % 256
  | "yb2" => (v.y / 4294967296 % 65536) % 256
  | "yb3" => (v.y / 281474976710656 % 65536) % 256
  | "a0" => (v.x % 65536) % 256 &&& (v.y % 65536) % 256
  | "a2" => (v.x / 65536 % 65536) % 256 &&& (v.y / 65536 % 65536) % 256
  | "a4" => (v.x / 4294967296 % 65536) % 256 &&& (v.y / 4294967296 % 65536) % 256
  | "a6" => (v.x / 281474976710656 % 65536) % 256 &&& (v.y / 281474976710656 % 65536) % 256
  | "a1" => (v.x % 65536) / 256 &&& (v.y % 65536) / 256
  | "a3" => (v.x / 65536 % 65536) / 256 &&& (v.y / 65536 % 65536) / 256
  | "a5" => (v.x / 4294967296 % 65536) / 256 &&& (v.y / 4294967296 % 65536) / 256
  | "a7" => (v.x / 281474976710656 % 65536) / 256 &&& (v.y / 281474976710656 % 65536) / 256
  | "c0" => v.c0
  | "c1" => v.c1
  | "e" => v.e
  | _ => 0

theorem WRowV.cell_lt (v : WRowV) (h : v.c0 ≤ 1 ∧ v.c1 ≤ 1 ∧ v.e ≤ 1) (col : String) :
    v.cell col < 65536 := by
  unfold WRowV.cell
  split <;> first | omega | exact Nat.lt_of_le_of_lt Nat.and_le_right (by omega)

/-- The honest data cells of every row on the inputs `pin`. -/
def wHonestCells (c : WCircuit) (pin : Nat → Nat) : Nat → String → Nat :=
  let vals := evalWA pin c.gates
  let gs := c.gates.toArray
  fun r => (wRowV gs[r]? (fun i => vals[i]?.getD 0) r).cell

/-- Every committed column of the honest witness, as `(table, column, values)`. -/
abbrev wWitnessColumns (c : WCircuit) (pin : Nat → Nat) : List (String × String × List Nat) :=
  wColumnsOf c (wHonestCells c pin)

/-- The honest witness: the entries of `wWitnessColumns`. -/
abbrev witnessOfW (c : WCircuit) (pin : Nat → Nat) : TableAssignment :=
  witnessOfCols (wWitnessColumns c pin)

/-- The wire values of the circuit as a function. -/
def wV (c : WCircuit) (pin : Nat → Nat) : Nat → Nat := fun i => (c.eval pin).getD i 0

theorem wVals_eq (c : WCircuit) (pin : Nat → Nat) :
    (fun i => (evalWA pin c.gates)[i]?.getD 0) = wV c pin := by
  funext i; exact evalWA_getD pin c.gates i

theorem wV_lt (c : WCircuit) (pin : Nat → Nat) (i : Nat) : wV c pin i < 18446744073709551616 :=
  evalW_lt pin c.gates i

theorem wHonestCells_eq (c : WCircuit) (pin : Nat → Nat) (r : Nat) :
    wHonestCells c pin r = (wRowV c.gates[r]? (wV c pin) r).cell := by
  simp only [wHonestCells, List.getElem?_toArray, wVals_eq]

/-! ## Arithmetic of halves and limbs -/

theorem limbs_eq (v : Nat) :
    v % 65536 + 65536 * (v / 65536 % 65536) = v % 4294967296 ∧
      v / 4294967296 % 65536 + 65536 * (v / 281474976710656 % 65536) = v / 4294967296 % 4294967296 := by
  constructor <;> omega

/-- `a + b = s + 2^64·carry`, by halves. -/
theorem sum_halves (a b s : Nat) (hs : s = (a + b) % 18446744073709551616)
    (ha : a < 18446744073709551616) (hb : b < 18446744073709551616) :
    a % 4294967296 + b % 4294967296 = s % 4294967296 + 4294967296 * carry0 a b ∧
      a / 4294967296 % 4294967296 + b / 4294967296 % 4294967296 + carry0 a b =
        s / 4294967296 % 4294967296 + 4294967296 * carry1 a b := by
  subst hs
  unfold carry1 carry0
  constructor <;> omega

theorem sub_back (x y o : Nat) (hx : x < 18446744073709551616) (_hy : y < 18446744073709551616)
    (ho : o = (x % 18446744073709551616 + (18446744073709551616 - y % 18446744073709551616)) %
      18446744073709551616) : x = (o + y) % 18446744073709551616 := by
  omega

/-- The carry out of `(x − y) + y` is the borrow of `x − y`. -/
theorem borrow_carry (x y t : Nat) (hx : x < 18446744073709551616) (hy : y < 18446744073709551616)
    (ht : t = (x % 18446744073709551616 + (18446744073709551616 - y % 18446744073709551616)) %
      18446744073709551616) : (x < y → carry1 t y = 1) ∧ (¬ x < y → carry1 t y = 0) := by
  subst ht
  unfold carry1 carry0
  constructor <;> intro h <;> omega

theorem pred_halves (z : Nat) (hz : z ≠ 0) (hlt : z < 18446744073709551616) :
    (z - 1) % 4294967296 + 1 = z % 4294967296 + 4294967296 * (((z - 1) % 4294967296 + 1) / 4294967296) ∧
      (z - 1) / 4294967296 % 4294967296 + ((z - 1) % 4294967296 + 1) / 4294967296 =
        z / 4294967296 % 4294967296 := by
  constructor <;> omega

theorem const_halves (k : Nat) :
    k % 18446744073709551616 % 4294967296 = k % 4294967296 ∧
      k % 18446744073709551616 / 4294967296 % 4294967296 = k / 4294967296 % 4294967296 := by
  constructor <;> omega

/-- The limbs of the product of two words, as natural numbers. -/
theorem mul_limbs_nat (x0 x1 x2 x3 y0 y1 y2 y3 : Nat) :
    (x0 + 65536 * x1 + 4294967296 * (x2 + 65536 * x3)) * (y0 + 65536 * y1 + 4294967296 * (y2 + 65536 * y3)) =
      (x0 * y0 + 65536 * (x0 * y1 + x1 * y0)) +
      4294967296 * (x0 * y2 + x1 * y1 + x2 * y0 + 65536 * (x0 * y3 + x1 * y2 + x2 * y1 + x3 * y0)) +
      18446744073709551616 * (x1 * y3 + x2 * y2 + x3 * y1 + 65536 * (x2 * y3 + x3 * y2)) +
      79228162514264337593543950336 * (x3 * y3) := by
  grind

set_option maxHeartbeats 1000000 in
/-- The carry chain of the honest product rows, and the bounds of its carries. -/
theorem mul_facts (x y : Nat) (hx : x < 18446744073709551616) (hy : y < 18446744073709551616) :
    mP0 x y = x * y % 4294967296 + 4294967296 * mK1 x y ∧
    mP1 x y + mK1 x y = x * y / 4294967296 % 4294967296 + 4294967296 * mK2 x y ∧
    mP2 x y + mK2 x y = x * y / 18446744073709551616 % 4294967296 + 4294967296 * mK3 x y ∧
    mP3 x y + mK3 x y = x * y / 79228162514264337593543950336 ∧
    mK1 x y < 262144 ∧ mK2 x y < 1048576 ∧ mK3 x y < 524288 := by
  have N := mul_limbs_nat (x % 65536) (x / 65536 % 65536) (x / 4294967296 % 65536) (x / 281474976710656 % 65536)
    (y % 65536) (y / 65536 % 65536) (y / 4294967296 % 65536) (y / 281474976710656 % 65536)
  rw [show x % 65536 + 65536 * (x / 65536 % 65536) + 4294967296 * (x / 4294967296 % 65536 + 65536 * (x / 281474976710656 % 65536)) = x by omega,
    show y % 65536 + 65536 * (y / 65536 % 65536) + 4294967296 * (y / 4294967296 % 65536 + 65536 * (y / 281474976710656 % 65536)) = y by omega] at N
  have q00 : x % 65536 * (y % 65536) ≤ 4294836225 :=
    Nat.mul_le_mul (show x % 65536 ≤ 65535 by omega) (show y % 65536 ≤ 65535 by omega)
  have q01 : x % 65536 * (y / 65536 % 65536) ≤ 4294836225 :=
    Nat.mul_le_mul (show x % 65536 ≤ 65535 by omega) (show y / 65536 % 65536 ≤ 65535 by omega)
  have q02 : x % 65536 * (y / 4294967296 % 65536) ≤ 4294836225 :=
    Nat.mul_le_mul (show x % 65536 ≤ 65535 by omega) (show y / 4294967296 % 65536 ≤ 65535 by omega)
  have q03 : x % 65536 * (y / 281474976710656 % 65536) ≤ 4294836225 :=
    Nat.mul_le_mul (show x % 65536 ≤ 65535 by omega) (show y / 281474976710656 % 65536 ≤ 65535 by omega)
  have q10 : x / 65536 % 65536 * (y % 65536) ≤ 4294836225 :=
    Nat.mul_le_mul (show x / 65536 % 65536 ≤ 65535 by omega) (show y % 65536 ≤ 65535 by omega)
  have q11 : x / 65536 % 65536 * (y / 65536 % 65536) ≤ 4294836225 :=
    Nat.mul_le_mul (show x / 65536 % 65536 ≤ 65535 by omega) (show y / 65536 % 65536 ≤ 65535 by omega)
  have q12 : x / 65536 % 65536 * (y / 4294967296 % 65536) ≤ 4294836225 :=
    Nat.mul_le_mul (show x / 65536 % 65536 ≤ 65535 by omega) (show y / 4294967296 % 65536 ≤ 65535 by omega)
  have q13 : x / 65536 % 65536 * (y / 281474976710656 % 65536) ≤ 4294836225 :=
    Nat.mul_le_mul (show x / 65536 % 65536 ≤ 65535 by omega) (show y / 281474976710656 % 65536 ≤ 65535 by omega)
  have q20 : x / 4294967296 % 65536 * (y % 65536) ≤ 4294836225 :=
    Nat.mul_le_mul (show x / 4294967296 % 65536 ≤ 65535 by omega) (show y % 65536 ≤ 65535 by omega)
  have q21 : x / 4294967296 % 65536 * (y / 65536 % 65536) ≤ 4294836225 :=
    Nat.mul_le_mul (show x / 4294967296 % 65536 ≤ 65535 by omega) (show y / 65536 % 65536 ≤ 65535 by omega)
  have q22 : x / 4294967296 % 65536 * (y / 4294967296 % 65536) ≤ 4294836225 :=
    Nat.mul_le_mul (show x / 4294967296 % 65536 ≤ 65535 by omega) (show y / 4294967296 % 65536 ≤ 65535 by omega)
  have q23 : x / 4294967296 % 65536 * (y / 281474976710656 % 65536) ≤ 4294836225 :=
    Nat.mul_le_mul (show x / 4294967296 % 65536 ≤ 65535 by omega) (show y / 281474976710656 % 65536 ≤ 65535 by omega)
  have q30 : x / 281474976710656 % 65536 * (y % 65536) ≤ 4294836225 :=
    Nat.mul_le_mul (show x / 281474976710656 % 65536 ≤ 65535 by omega) (show y % 65536 ≤ 65535 by omega)
  have q31 : x / 281474976710656 % 65536 * (y / 65536 % 65536) ≤ 4294836225 :=
    Nat.mul_le_mul (show x / 281474976710656 % 65536 ≤ 65535 by omega) (show y / 65536 % 65536 ≤ 65535 by omega)
  have q32 : x / 281474976710656 % 65536 * (y / 4294967296 % 65536) ≤ 4294836225 :=
    Nat.mul_le_mul (show x / 281474976710656 % 65536 ≤ 65535 by omega) (show y / 4294967296 % 65536 ≤ 65535 by omega)
  have q33 : x / 281474976710656 % 65536 * (y / 281474976710656 % 65536) ≤ 4294836225 :=
    Nat.mul_le_mul (show x / 281474976710656 % 65536 ≤ 65535 by omega) (show y / 281474976710656 % 65536 ≤ 65535 by omega)
  simp only [mK3, mK2, mK1]
  simp only [mP0, mP1, mP2, mP3] at *
  generalize x * y = n at *
  omega

/-- Bitwise operations on two words act limb by limb. -/
theorem word_bit_limbs (x y : Nat) (hx : x < 18446744073709551616) (hy : y < 18446744073709551616) :
    (x &&& y) = (x % 65536 &&& y % 65536) + 65536 * (x / 65536 % 65536 &&& y / 65536 % 65536) +
      4294967296 * ((x / 4294967296 % 65536 &&& y / 4294967296 % 65536) +
        65536 * (x / 281474976710656 % 65536 &&& y / 281474976710656 % 65536)) ∧
    (x ||| y) = (x % 65536 ||| y % 65536) + 65536 * (x / 65536 % 65536 ||| y / 65536 % 65536) +
      4294967296 * ((x / 4294967296 % 65536 ||| y / 4294967296 % 65536) +
        65536 * (x / 281474976710656 % 65536 ||| y / 281474976710656 % 65536)) ∧
    (x ^^^ y) = (x % 65536 ^^^ y % 65536) + 65536 * (x / 65536 % 65536 ^^^ y / 65536 % 65536) +
      4294967296 * ((x / 4294967296 % 65536 ^^^ y / 4294967296 % 65536) +
        65536 * (x / 281474976710656 % 65536 ^^^ y / 281474976710656 % 65536)) := by
  have ex : x % 65536 + 65536 * (x / 65536 % 65536) + 4294967296 * (x / 4294967296 % 65536 + 65536 * (x / 281474976710656 % 65536)) = x := by omega
  have ey : y % 65536 + 65536 * (y / 65536 % 65536) + 4294967296 * (y / 4294967296 % 65536 + 65536 * (y / 281474976710656 % 65536)) = y := by omega
  have b : ∀ v : Nat, v % 65536 < 65536 ∧ v / 65536 % 65536 < 65536 ∧ v / 4294967296 % 65536 < 65536 :=
    fun v => ⟨by omega, by omega, by omega⟩
  have A := limbs4_and (x % 65536) (x / 65536 % 65536) (x / 4294967296 % 65536) (x / 281474976710656 % 65536)
    (y % 65536) (y / 65536 % 65536) (y / 4294967296 % 65536) (y / 281474976710656 % 65536)
    (b x).1 (b x).2.1 (b x).2.2 (b y).1 (b y).2.1 (b y).2.2
  have O := limbs4_or (x % 65536) (x / 65536 % 65536) (x / 4294967296 % 65536) (x / 281474976710656 % 65536)
    (y % 65536) (y / 65536 % 65536) (y / 4294967296 % 65536) (y / 281474976710656 % 65536)
    (b x).1 (b x).2.1 (b x).2.2 (b y).1 (b y).2.1 (b y).2.2
  have X := limbs4_xor (x % 65536) (x / 65536 % 65536) (x / 4294967296 % 65536) (x / 281474976710656 % 65536)
    (y % 65536) (y / 65536 % 65536) (y / 4294967296 % 65536) (y / 281474976710656 % 65536)
    (b x).1 (b x).2.1 (b x).2.2 (b y).1 (b y).2.1 (b y).2.2
  rw [ex, ey] at A O X
  exact ⟨A, O, X⟩

/-- A limb pair splits into its byte pairs under `and`. -/
theorem limb_bytes (v w : Nat) : (v % 256 &&& w % 256) + 256 * (v / 256 &&& w / 256) = v &&& w := by
  have h := limb_and (v % 256) (w % 256) (v / 256) (w / 256) (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
  rw [show v % 256 + 256 * (v / 256) = v by omega, show w % 256 + 256 * (w / 256) = w by omega] at h
  exact h.symm

set_option maxHeartbeats 1000000 in
/-- The gate identities of an honest `mul` row. -/
theorem mul_row_facts (x y : Nat) (hx : x < 18446744073709551616) (hy : y < 18446744073709551616) :
    mP0 x y = x * y % 18446744073709551616 % 4294967296 +
      4294967296 * ((mK1 x y + 4294967296 * mK2 x y) % 4294967296) ∧
    mP1 x y + (mK1 x y + 4294967296 * mK2 x y) % 4294967296 =
      x * y % 18446744073709551616 / 4294967296 % 4294967296 +
        4294967296 * ((mK1 x y + 4294967296 * mK2 x y) / 4294967296 % 4294967296) := by
  obtain ⟨M1, M2, M3, M4, K1, K2, K3⟩ := mul_facts x y hx hy
  generalize mP0 x y = P0 at *
  generalize mP1 x y = P1 at *
  generalize mP2 x y = P2 at *
  generalize mP3 x y = P3 at *
  generalize x * y = n at *
  omega

set_option maxHeartbeats 1000000 in
/-- The gate identities of an honest `mulh` row. -/
theorem mulh_row_facts (x y : Nat) (hx : x < 18446744073709551616) (hy : y < 18446744073709551616) :
    mP0 x y = x * y % 18446744073709551616 % 4294967296 +
      4294967296 * ((mK1 x y + 4294967296 * mK2 x y) % 4294967296) ∧
    mP1 x y + (mK1 x y + 4294967296 * mK2 x y) % 4294967296 =
      x * y % 18446744073709551616 / 4294967296 % 4294967296 +
        4294967296 * ((mK1 x y + 4294967296 * mK2 x y) / 4294967296 % 4294967296) ∧
    mP2 x y + (mK1 x y + 4294967296 * mK2 x y) / 4294967296 % 4294967296 =
      x * y / 18446744073709551616 % 4294967296 + 4294967296 * (mK3 x y % 4294967296) ∧
    mP3 x y + mK3 x y % 4294967296 = x * y / 18446744073709551616 / 4294967296 % 4294967296 := by
  obtain ⟨M1, M2, M3, M4, K1, K2, K3⟩ := mul_facts x y hx hy
  have hn : x * y < 18446744073709551616 * 18446744073709551616 := Nat.mul_lt_mul'' hx hy
  generalize mP0 x y = P0 at *
  generalize mP1 x y = P1 at *
  generalize mP2 x y = P2 at *
  generalize mP3 x y = P3 at *
  generalize x * y = n at *
  omega

/-- The two halves of a word given by its limbs. -/
theorem halves_of_limbs (W L0 L1 L2 L3 : Nat) (h : W = L0 + 65536 * L1 + 4294967296 * (L2 + 65536 * L3))
    (h0 : L0 < 65536) (h1 : L1 < 65536) (h2 : L2 < 65536) (h3 : L3 < 65536) :
    W % 18446744073709551616 % 4294967296 = L0 + 65536 * L1 ∧
      W % 18446744073709551616 / 4294967296 % 4294967296 = L2 + 65536 * L3 := by
  subst h; omega

theorem halves_of_word (x : Nat) :
    x % 4294967296 = x % 65536 + 65536 * (x / 65536 % 65536) ∧
      x / 4294967296 % 4294967296 = x / 4294967296 % 65536 + 65536 * (x / 281474976710656 % 65536) := by
  omega

/-- The gate identities of honest `and`, `or` and `xor` rows, by halves. -/
theorem bit_row_facts (x y : Nat) (hx : x < 18446744073709551616) (hy : y < 18446744073709551616) :
    (x &&& y) % 18446744073709551616 % 4294967296 = (x % 65536 % 256 &&& y % 65536 % 256) + 256 * (x % 65536 / 256 &&& y % 65536 / 256) + 65536 * ((x / 65536 % 65536 % 256 &&& y / 65536 % 65536 % 256) + 256 * (x / 65536 % 65536 / 256 &&& y / 65536 % 65536 / 256)) ∧
    (x &&& y) % 18446744073709551616 / 4294967296 % 4294967296 = (x / 4294967296 % 65536 % 256 &&& y / 4294967296 % 65536 % 256) + 256 * (x / 4294967296 % 65536 / 256 &&& y / 4294967296 % 65536 / 256) + 65536 * ((x / 281474976710656 % 65536 % 256 &&& y / 281474976710656 % 65536 % 256) + 256 * (x / 281474976710656 % 65536 / 256 &&& y / 281474976710656 % 65536 / 256)) ∧
    (x ||| y) % 18446744073709551616 % 4294967296 + ((x % 65536 % 256 &&& y % 65536 % 256) + 256 * (x % 65536 / 256 &&& y % 65536 / 256) + 65536 * ((x / 65536 % 65536 % 256 &&& y / 65536 % 65536 % 256) + 256 * (x / 65536 % 65536 / 256 &&& y / 65536 % 65536 / 256))) = x % 4294967296 + y % 4294967296 ∧
    (x ||| y) % 18446744073709551616 / 4294967296 % 4294967296 + ((x / 4294967296 % 65536 % 256 &&& y / 4294967296 % 65536 % 256) + 256 * (x / 4294967296 % 65536 / 256 &&& y / 4294967296 % 65536 / 256) + 65536 * ((x / 281474976710656 % 65536 % 256 &&& y / 281474976710656 % 65536 % 256) + 256 * (x / 281474976710656 % 65536 / 256 &&& y / 281474976710656 % 65536 / 256))) =
      x / 4294967296 % 4294967296 + y / 4294967296 % 4294967296 ∧
    (x ^^^ y) % 18446744073709551616 % 4294967296 + 2 * ((x % 65536 % 256 &&& y % 65536 % 256) + 256 * (x % 65536 / 256 &&& y % 65536 / 256) + 65536 * ((x / 65536 % 65536 % 256 &&& y / 65536 % 65536 % 256) + 256 * (x / 65536 % 65536 / 256 &&& y / 65536 % 65536 / 256))) = x % 4294967296 + y % 4294967296 ∧
    (x ^^^ y) % 18446744073709551616 / 4294967296 % 4294967296 + 2 * ((x / 4294967296 % 65536 % 256 &&& y / 4294967296 % 65536 % 256) + 256 * (x / 4294967296 % 65536 / 256 &&& y / 4294967296 % 65536 / 256) + 65536 * ((x / 281474976710656 % 65536 % 256 &&& y / 281474976710656 % 65536 % 256) + 256 * (x / 281474976710656 % 65536 / 256 &&& y / 281474976710656 % 65536 / 256))) =
      x / 4294967296 % 4294967296 + y / 4294967296 % 4294967296 := by
  obtain ⟨WA, WO, WX⟩ := word_bit_limbs x y hx hy
  have b : ∀ v : Nat, v % 65536 < 65536 ∧ v / 65536 % 65536 < 65536 ∧ v / 4294967296 % 65536 < 65536 ∧
      v / 281474976710656 % 65536 < 65536 := fun v => ⟨by omega, by omega, by omega, by omega⟩
  have ha := halves_of_limbs _ _ _ _ _ WA
    (and_lt_65536 _ _ (b y).1)
    (and_lt_65536 _ _ (b y).2.1)
    (and_lt_65536 _ _ (b y).2.2.1)
    (and_lt_65536 _ _ (b y).2.2.2)
  have ho := halves_of_limbs _ _ _ _ _ WO
    (Nat.or_lt_two_pow (n := 16) (b x).1 (b y).1)
    (Nat.or_lt_two_pow (n := 16) (b x).2.1 (b y).2.1)
    (Nat.or_lt_two_pow (n := 16) (b x).2.2.1 (b y).2.2.1)
    (Nat.or_lt_two_pow (n := 16) (b x).2.2.2 (b y).2.2.2)
  have hx' := halves_of_limbs _ _ _ _ _ WX
    (Nat.xor_lt_two_pow (n := 16) (b x).1 (b y).1)
    (Nat.xor_lt_two_pow (n := 16) (b x).2.1 (b y).2.1)
    (Nat.xor_lt_two_pow (n := 16) (b x).2.2.1 (b y).2.2.1)
    (Nat.xor_lt_two_pow (n := 16) (b x).2.2.2 (b y).2.2.2)
  have LB0 := limb_bytes (x % 65536) (y % 65536)
  have LB1 := limb_bytes (x / 65536 % 65536) (y / 65536 % 65536)
  have LB2 := limb_bytes (x / 4294967296 % 65536) (y / 4294967296 % 65536)
  have LB3 := limb_bytes (x / 281474976710656 % 65536) (y / 281474976710656 % 65536)
  have LO0 := or_add_and (x % 65536) (y % 65536)
  have LO1 := or_add_and (x / 65536 % 65536) (y / 65536 % 65536)
  have LO2 := or_add_and (x / 4294967296 % 65536) (y / 4294967296 % 65536)
  have LO3 := or_add_and (x / 281474976710656 % 65536) (y / 281474976710656 % 65536)
  have LX0 := add_eq_xor_and (x % 65536) (y % 65536)
  have LX1 := add_eq_xor_and (x / 65536 % 65536) (y / 65536 % 65536)
  have LX2 := add_eq_xor_and (x / 4294967296 % 65536) (y / 4294967296 % 65536)
  have LX3 := add_eq_xor_and (x / 281474976710656 % 65536) (y / 281474976710656 % 65536)
  have wx := halves_of_word x
  have wy := halves_of_word y
  rw [ha.1, ha.2, ho.1, ho.2, hx'.1, hx'.2, wx.1, wx.2, wy.1, wy.2]
  generalize (x % 65536 % 256 &&& y % 65536 % 256) = B0l at *
  generalize (x % 65536 / 256 &&& y % 65536 / 256) = B0h at *
  generalize (x / 65536 % 65536 % 256 &&& y / 65536 % 65536 % 256) = B1l at *
  generalize (x / 65536 % 65536 / 256 &&& y / 65536 % 65536 / 256) = B1h at *
  generalize (x / 4294967296 % 65536 % 256 &&& y / 4294967296 % 65536 % 256) = B2l at *
  generalize (x / 4294967296 % 65536 / 256 &&& y / 4294967296 % 65536 / 256) = B2h at *
  generalize (x / 281474976710656 % 65536 % 256 &&& y / 281474976710656 % 65536 % 256) = B3l at *
  generalize (x / 281474976710656 % 65536 / 256 &&& y / 281474976710656 % 65536 / 256) = B3h at *
  generalize (x % 65536 &&& y % 65536) = A0 at *
  generalize (x / 65536 % 65536 &&& y / 65536 % 65536) = A1 at *
  generalize (x / 4294967296 % 65536 &&& y / 4294967296 % 65536) = A2 at *
  generalize (x / 281474976710656 % 65536 &&& y / 281474976710656 % 65536) = A3 at *
  generalize (x % 65536 ||| y % 65536) = O0 at *
  generalize (x / 65536 % 65536 ||| y / 65536 % 65536) = O1 at *
  generalize (x / 4294967296 % 65536 ||| y / 4294967296 % 65536) = O2 at *
  generalize (x / 281474976710656 % 65536 ||| y / 281474976710656 % 65536) = O3 at *
  generalize (x % 65536 ^^^ y % 65536) = X0 at *
  generalize (x / 65536 % 65536 ^^^ y / 65536 % 65536) = X1 at *
  generalize (x / 4294967296 % 65536 ^^^ y / 4294967296 % 65536) = X2 at *
  generalize (x / 281474976710656 % 65536 ^^^ y / 281474976710656 % 65536) = X3 at *
  generalize x % 65536 = x0v at *
  generalize x / 65536 % 65536 = x1v at *
  generalize x / 4294967296 % 65536 = x2v at *
  generalize x / 281474976710656 % 65536 = x3v at *
  generalize y % 65536 = y0v at *
  generalize y / 65536 % 65536 = y1v at *
  generalize y / 4294967296 % 65536 = y2v at *
  generalize y / 281474976710656 % 65536 = y3v at *
  clear WA ha WO ho WX hx' wx wy b hx hy
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

section Honest

variable (c : WCircuit) (pin : Nat → Nat) (pub : TableAssignment)

local notation "Z" => rowZ (d := wDescriptor c) pub (witnessOfW c pin) (wTable c)

theorem carry0_le (a b : Nat) : carry0 a b ≤ 1 := by unfold carry0; omega
theorem carry1_le (a b : Nat) (ha : a < 18446744073709551616) (hb : b < 18446744073709551616) :
    carry1 a b ≤ 1 := by unfold carry1 carry0; omega

theorem wRowV_flags (g : Option WGate) (V : Nat → Nat) (hV : ∀ i, V i < 18446744073709551616) (r : Nat) :
    (wRowV g V r).c0 ≤ 1 ∧ (wRowV g V r).c1 ≤ 1 ∧ (wRowV g V r).e ≤ 1 := by
  have hs : ∀ a b, evalBOp .sub a b < 18446744073709551616 := fun a b => evalBOp_lt _ _ _
  rcases g with _ | g
  · exact ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩
  · cases g <;> simp only [wRowV] <;>
      first
        | exact ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩
        | exact ⟨carry0_le _ _, carry1_le _ _ (hV _) (hV _), Nat.zero_le _⟩
        | exact ⟨carry0_le _ _, carry1_le _ _ (hs _ _) (hV _), Nat.zero_le _⟩
        | (refine ⟨?_, Nat.zero_le _, ?_⟩
           · omega
           · split <;> omega)

theorem wRowV_o (g : Option WGate) (V : Nat → Nat) (r : Nat) : (wRowV g V r).o = V r := by
  rcases g with _ | g
  · rfl
  · cases g <;> rfl

theorem wRowV_xyz (g : Option WGate) (V : Nat → Nat) (r : Nat) :
    (wRowV g V r).x = V (wxi r g) ∧ (wRowV g V r).y = V (wyi r g) ∧ (wRowV g V r).z = V (wzi r g) := by
  rcases g with _ | g
  · exact ⟨rfl, rfl, rfl⟩
  · cases g <;> exact ⟨rfl, rfl, rfl⟩

theorem wHonest_lt (r : Nat) (col : String) : wHonestCells c pin r col < 65536 := by
  rw [wHonestCells_eq]
  exact WRowV.cell_lt _ (wRowV_flags c.gates[r]? (wV c pin) (wV_lt c pin) r) col

/-- The data cells of row `r` of the honest witness, as integers. -/
theorem wHonest_Z (r : Nat) (hr : r < wRows c) (col : String) (hcol : col ∈ wDataCols) :
    Z r col = ((wRowV c.gates[r]? (wV c pin) r).cell col : Nat) := by
  rw [wZ_data c (wHonestCells c pin) pub hcol r hr
    (Nat.lt_trans (wHonest_lt c pin r col) (by decide)), wHonestCells_eq]

/-- The gates of `w` other than the two public-row gates. -/
def wGatesCore : List EmitPolyGate :=
  [gBoolC0, gBoolC1, gBoolE, gAddLo, gAddHi, gSubLo, gSubHi, gLtuLo, gLtuHi, gLtuOLo, gLtuOHi, gMulLo, gMulHi, gMulhL0, gMulhL1, gMulhH0, gMulhH1, gAndLo, gAndHi, gOrLo, gOrHi, gXorLo, gXorHi, gMuxZ, gMuxTLo, gMuxTHi, gMuxOLo, gMuxOHi, gConstLo, gConstHi]

theorem wGatesW_eq : wGatesW = wGatesCore ++ [gPubLo, gPubHi] := rfl

theorem lo_limbs (v : Nat) :
    ((v % 65536 : Nat) : Int) + ((65536 : Nat) : Int) * ((v / 65536 % 65536 : Nat) : Int) =
      ((v % 4294967296 : Nat) : Int) := by
  omega
theorem hi_limbs (v : Nat) :
    ((v / 4294967296 % 65536 : Nat) : Int) + ((65536 : Nat) : Int) * ((v / 281474976710656 % 65536 : Nat) : Int) =
      ((v / 4294967296 % 4294967296 : Nat) : Int) := by
  omega

theorem bool_zero (n : Nat) (h : n ≤ 1) : (n : Int) * ((((1 : Nat) : Int) - n) * 1) = 0 := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h with rfl | rfl <;> rfl

set_option hygiene false in
/-- Split on the gate and close the integer identity of each. -/
local macro "wfin" : tactic => `(tactic|
  (rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [gAddLo, gAddHi, gSubLo, gSubHi, gLtuLo, gLtuHi, gLtuOLo, gLtuOHi, gMulLo, gMulHi, gMulhL0, gMulhL1, gMulhH0, gMulhH1, gAndLo, gAndHi, gOrLo, gOrHi, gXorLo, gXorHi, gMuxZ, gMuxTLo, gMuxTHi, gMuxOLo, gMuxOHi, gConstLo, gConstHi, wGate, carryEq, mulP0, mulP1, mulP2, mulP3, andHalf,
      sumEq, lo2, evalZ, evalZAdd, evalZMul, f_o0, f_o1, f_o2, f_o3, f_t0, f_t1, f_t2, f_t3, f_u0, f_u1, f_u2, f_u3, f_v0, f_v1, f_x0, f_x1, f_x2, f_x3, f_y0, f_y1, f_y2, f_y3, f_z0, f_z1, f_z2, f_z3, f_c0, f_c1, f_e, f_xb0, f_xb1, f_xb2, f_xb3, f_yb0, f_yb1, f_yb2, f_yb3, f_a0, f_a1, f_a2, f_a3, f_a4, f_a5, f_a6, f_a7,
      qa, qs, ql, qm, qc, kl, kh, qmu, qmh, qan, qor, qxo, Int.mul_one, Int.add_zero, Int.natCast_zero, Int.zero_mul, lo_limbs, hi_limbs] <;>
    (clear f_o0 f_o1 f_o2 f_o3 f_t0 f_t1 f_t2 f_t3 f_u0 f_u1 f_u2 f_u3 f_v0 f_v1 f_x0 f_x1 f_x2 f_x3 f_y0 f_y1 f_y2 f_y3 f_z0 f_z1 f_z2 f_z3 f_c0 f_c1 f_e f_xb0 f_xb1 f_xb2 f_xb3 f_yb0 f_yb1 f_yb2 f_yb3 f_a0 f_a1 f_a2 f_a3 f_a4 f_a5 f_a6 f_a7 qa qs ql qm qc kl kh qmu qmh qan qor qxo; omega)))

set_option maxHeartbeats 4000000 in
/-- On the honest witness every gate of `w` other than the public-row gates is an integer identity. -/
theorem wHonest_core (hwf : WGatesWF c.gates) (r : Nat) (hr : r < wRows c) :
    ∀ g ∈ wGatesCore, evalZ (Z r) g.expr = 0 := by
  intro g hg
  have hZ := wHonest_Z c pin pub r hr
  have f_o0 := hZ "o0" (by decide)
  have f_o1 := hZ "o1" (by decide)
  have f_o2 := hZ "o2" (by decide)
  have f_o3 := hZ "o3" (by decide)
  have f_t0 := hZ "t0" (by decide)
  have f_t1 := hZ "t1" (by decide)
  have f_t2 := hZ "t2" (by decide)
  have f_t3 := hZ "t3" (by decide)
  have f_u0 := hZ "u0" (by decide)
  have f_u1 := hZ "u1" (by decide)
  have f_u2 := hZ "u2" (by decide)
  have f_u3 := hZ "u3" (by decide)
  have f_v0 := hZ "v0" (by decide)
  have f_v1 := hZ "v1" (by decide)
  have f_x0 := hZ "x0" (by decide)
  have f_x1 := hZ "x1" (by decide)
  have f_x2 := hZ "x2" (by decide)
  have f_x3 := hZ "x3" (by decide)
  have f_y0 := hZ "y0" (by decide)
  have f_y1 := hZ "y1" (by decide)
  have f_y2 := hZ "y2" (by decide)
  have f_y3 := hZ "y3" (by decide)
  have f_z0 := hZ "z0" (by decide)
  have f_z1 := hZ "z1" (by decide)
  have f_z2 := hZ "z2" (by decide)
  have f_z3 := hZ "z3" (by decide)
  have f_c0 := hZ "c0" (by decide)
  have f_c1 := hZ "c1" (by decide)
  have f_e := hZ "e" (by decide)
  have f_xb0 := hZ "xb0" (by decide)
  have f_xb1 := hZ "xb1" (by decide)
  have f_xb2 := hZ "xb2" (by decide)
  have f_xb3 := hZ "xb3" (by decide)
  have f_yb0 := hZ "yb0" (by decide)
  have f_yb1 := hZ "yb1" (by decide)
  have f_yb2 := hZ "yb2" (by decide)
  have f_yb3 := hZ "yb3" (by decide)
  have f_a0 := hZ "a0" (by decide)
  have f_a1 := hZ "a1" (by decide)
  have f_a2 := hZ "a2" (by decide)
  have f_a3 := hZ "a3" (by decide)
  have f_a4 := hZ "a4" (by decide)
  have f_a5 := hZ "a5" (by decide)
  have f_a6 := hZ "a6" (by decide)
  have f_a7 := hZ "a7" (by decide)
  simp only [WRowV.cell] at f_o0 f_o1 f_o2 f_o3 f_t0 f_t1 f_t2 f_t3 f_u0 f_u1 f_u2 f_u3 f_v0 f_v1 f_x0 f_x1 f_x2 f_x3 f_y0 f_y1 f_y2 f_y3 f_z0 f_z1 f_z2 f_z3 f_c0 f_c1 f_e f_xb0 f_xb1 f_xb2 f_xb3 f_yb0 f_yb1 f_yb2 f_yb3 f_a0 f_a1 f_a2 f_a3 f_a4 f_a5 f_a6 f_a7
  obtain ⟨qa, qs, ql, qm, qc, kl, kh, _⟩ := wSel c pub (witnessOfW c pin) r hr
  obtain ⟨qmu, qmh, qan, qor, qxo⟩ := wSel2 c pub (witnessOfW c pin) r hr
  have hb : ∀ i, (evalW pin c.gates).getD i 0 < 18446744073709551616 := evalW_lt pin c.gates
  simp only [wGatesCore, List.mem_cons, List.not_mem_nil, or_false] at hg
  obtain ⟨fl0, fl1, fl2⟩ := wRowV_flags c.gates[r]? (wV c pin) (wV_lt c pin) r
  rcases hg with rfl | rfl | rfl | hg
  · simp only [gBoolC0, mkBoolGate, evalZ, evalZMul, f_c0]
    exact bool_zero _ fl0
  · simp only [gBoolC1, mkBoolGate, evalZ, evalZMul, f_c1]
    exact bool_zero _ fl1
  · simp only [gBoolE, mkBoolGate, evalZ, evalZMul, f_e]
    exact bool_zero _ fl2
  clear fl0 fl1 fl2
  rcases hgr : c.gates[r]? with _ | gt
  · rw [hgr] at f_o0 f_o1 f_o2 f_o3 f_t0 f_t1 f_t2 f_t3 f_u0 f_u1 f_u2 f_u3 f_v0 f_v1 f_x0 f_x1 f_x2 f_x3 f_y0 f_y1 f_y2 f_y3 f_z0 f_z1 f_z2 f_z3 f_c0 f_c1 f_e f_xb0 f_xb1 f_xb2 f_xb3 f_yb0 f_yb1 f_yb2 f_yb3 f_a0 f_a1 f_a2 f_a3 f_a4 f_a5 f_a6 f_a7 qa qs ql qm qc kl kh qmu qmh qan qor qxo
    simp only [wRowV, wqadd, wqsub, wqltu, wqmux, wqconst, wklo, wkhi, wqmul, wqmulh, wqand, wqor, wqxor] at f_o0 f_o1 f_o2 f_o3 f_t0 f_t1 f_t2 f_t3 f_u0 f_u1 f_u2 f_u3 f_v0 f_v1 f_x0 f_x1 f_x2 f_x3 f_y0 f_y1 f_y2 f_y3 f_z0 f_z1 f_z2 f_z3 f_c0 f_c1 f_e f_xb0 f_xb1 f_xb2 f_xb3 f_yb0 f_yb1 f_yb2 f_yb3 f_a0 f_a1 f_a2 f_a3 f_a4 f_a5 f_a6 f_a7 qa qs ql qm qc kl kh qmu qmh qan qor qxo
    wfin
  · obtain ⟨hr', hg'⟩ := List.getElem?_eq_some_iff.mp hgr
    have hw := hwf r hr'
    have hval := evalW_getD pin c.gates r hr'
    rw [hg'] at hw hval
    rw [hgr] at f_o0 f_o1 f_o2 f_o3 f_t0 f_t1 f_t2 f_t3 f_u0 f_u1 f_u2 f_u3 f_v0 f_v1 f_x0 f_x1 f_x2 f_x3 f_y0 f_y1 f_y2 f_y3 f_z0 f_z1 f_z2 f_z3 f_c0 f_c1 f_e f_xb0 f_xb1 f_xb2 f_xb3 f_yb0 f_yb1 f_yb2 f_yb3 f_a0 f_a1 f_a2 f_a3 f_a4 f_a5 f_a6 f_a7 qa qs ql qm qc kl kh qmu qmh qan qor qxo
    have hbr := hb r
    cases gt with
    | inp =>
      simp only [wRowV, wqadd, wqsub, wqltu, wqmux, wqconst, wklo, wkhi, wqmul, wqmulh, wqand, wqor, wqxor] at f_o0 f_o1 f_o2 f_o3 f_t0 f_t1 f_t2 f_t3 f_u0 f_u1 f_u2 f_u3 f_v0 f_v1 f_x0 f_x1 f_x2 f_x3 f_y0 f_y1 f_y2 f_y3 f_z0 f_z1 f_z2 f_z3 f_c0 f_c1 f_e f_xb0 f_xb1 f_xb2 f_xb3 f_yb0 f_yb1 f_yb2 f_yb3 f_a0 f_a1 f_a2 f_a3 f_a4 f_a5 f_a6 f_a7 qa qs ql qm qc kl kh qmu qmh qan qor qxo
      wfin
    | const k =>
      simp only [wRowV, wxi, wyi, wzi, wqadd, wqsub, wqltu, wqmux, wqconst, wklo, wkhi, wqmul, wqmulh, wqand, wqor, wqxor, wV,
        WCircuit.eval, W32] at f_o0 f_o1 f_o2 f_o3 f_t0 f_t1 f_t2 f_t3 f_u0 f_u1 f_u2 f_u3 f_v0 f_v1 f_x0 f_x1 f_x2 f_x3 f_y0 f_y1 f_y2 f_y3 f_z0 f_z1 f_z2 f_z3 f_c0 f_c1 f_e f_xb0 f_xb1 f_xb2 f_xb3 f_yb0 f_yb1 f_yb2 f_yb3 f_a0 f_a1 f_a2 f_a3 f_a4 f_a5 f_a6 f_a7 qa qs ql qm qc kl kh qmu qmh qan qor qxo
      simp only [WGate.val, W64] at hval
      simp only [hval] at f_o0 f_o1 f_o2 f_o3
      have K := const_halves k
      wfin
    | add x y =>
      simp only [wRowV, wxi, wyi, wzi, wqadd, wqsub, wqltu, wqmux, wqconst, wklo, wkhi, wqmul, wqmulh, wqand, wqor, wqxor, wV,
        WCircuit.eval] at f_o0 f_o1 f_o2 f_o3 f_t0 f_t1 f_t2 f_t3 f_u0 f_u1 f_u2 f_u3 f_v0 f_v1 f_x0 f_x1 f_x2 f_x3 f_y0 f_y1 f_y2 f_y3 f_z0 f_z1 f_z2 f_z3 f_c0 f_c1 f_e f_xb0 f_xb1 f_xb2 f_xb3 f_yb0 f_yb1 f_yb2 f_yb3 f_a0 f_a1 f_a2 f_a3 f_a4 f_a5 f_a6 f_a7 qa qs ql qm qc kl kh qmu qmh qan qor qxo
      simp only [WGate.val, take_getD_w _ hw.1, take_getD_w _ hw.2, evalBOp, W64] at hval
      have S := sum_halves _ _ _ hval (hb x) (hb y)
      wfin
    | sub x y =>
      simp only [wRowV, wxi, wyi, wzi, wqadd, wqsub, wqltu, wqmux, wqconst, wklo, wkhi, wqmul, wqmulh, wqand, wqor, wqxor, wV,
        WCircuit.eval] at f_o0 f_o1 f_o2 f_o3 f_t0 f_t1 f_t2 f_t3 f_u0 f_u1 f_u2 f_u3 f_v0 f_v1 f_x0 f_x1 f_x2 f_x3 f_y0 f_y1 f_y2 f_y3 f_z0 f_z1 f_z2 f_z3 f_c0 f_c1 f_e f_xb0 f_xb1 f_xb2 f_xb3 f_yb0 f_yb1 f_yb2 f_yb3 f_a0 f_a1 f_a2 f_a3 f_a4 f_a5 f_a6 f_a7 qa qs ql qm qc kl kh qmu qmh qan qor qxo
      simp only [WGate.val, take_getD_w _ hw.1, take_getD_w _ hw.2, evalBOp, W64] at hval
      have S := sum_halves _ _ _ (sub_back _ _ _ (hb x) (hb y) hval) hbr (hb y)
      wfin
    | ltu x y =>
      simp only [wRowV, wxi, wyi, wzi, wqadd, wqsub, wqltu, wqmux, wqconst, wklo, wkhi, wqmul, wqmulh, wqand, wqor, wqxor, wV,
        WCircuit.eval] at f_o0 f_o1 f_o2 f_o3 f_t0 f_t1 f_t2 f_t3 f_u0 f_u1 f_u2 f_u3 f_v0 f_v1 f_x0 f_x1 f_x2 f_x3 f_y0 f_y1 f_y2 f_y3 f_z0 f_z1 f_z2 f_z3 f_c0 f_c1 f_e f_xb0 f_xb1 f_xb2 f_xb3 f_yb0 f_yb1 f_yb2 f_yb3 f_a0 f_a1 f_a2 f_a3 f_a4 f_a5 f_a6 f_a7 qa qs ql qm qc kl kh qmu qmh qan qor qxo
      simp only [WGate.val, take_getD_w _ hw.1, take_getD_w _ hw.2] at hval
      have hT : evalBOp .sub ((evalW pin c.gates).getD x 0) ((evalW pin c.gates).getD y 0) <
          18446744073709551616 := evalBOp_lt _ _ _
      have hTe : evalBOp .sub ((evalW pin c.gates).getD x 0) ((evalW pin c.gates).getD y 0) =
          ((evalW pin c.gates).getD x 0 % 18446744073709551616 +
            (18446744073709551616 - (evalW pin c.gates).getD y 0 % 18446744073709551616)) %
              18446744073709551616 := rfl
      have S := sum_halves _ _ _ (sub_back _ _ _ (hb x) (hb y) hTe) hT (hb y)
      have B := borrow_carry _ _ _ (hb x) (hb y) hTe
      have hbx := hb x
      have hby := hb y
      simp only [evalBOp, W64] at hval
      by_cases hlt : (evalW pin c.gates).getD x 0 % 18446744073709551616 <
          (evalW pin c.gates).getD y 0 % 18446744073709551616 <;>
        simp only [hlt, ↓reduceIte] at hval <;>
        generalize evalBOp .sub ((evalW pin c.gates).getD x 0) ((evalW pin c.gates).getD y 0) = T at * <;>
        clear hTe <;>
        wfin
    | mul x y =>
      simp only [wRowV, wxi, wyi, wzi, wqadd, wqsub, wqltu, wqmux, wqconst, wklo, wkhi, wqmul, wqmulh, wqand, wqor, wqxor, wV,
        WCircuit.eval] at f_o0 f_o1 f_o2 f_o3 f_t0 f_t1 f_t2 f_t3 f_u0 f_u1 f_u2 f_u3 f_v0 f_v1 f_x0 f_x1 f_x2 f_x3 f_y0 f_y1 f_y2 f_y3 f_z0 f_z1 f_z2 f_z3 f_c0 f_c1 f_e f_xb0 f_xb1 f_xb2 f_xb3 f_yb0 f_yb1 f_yb2 f_yb3 f_a0 f_a1 f_a2 f_a3 f_a4 f_a5 f_a6 f_a7 qa qs ql qm qc kl kh qmu qmh qan qor qxo
      simp only [WGate.val, take_getD_w _ hw.1, take_getD_w _ hw.2, evalBOp, mulHi, W64] at hval
      obtain ⟨G1, G2⟩ := mul_row_facts _ _ (hb x) (hb y)
      simp only [mP0, mP1] at G1 G2
      have C1 := congrArg (fun n : Nat => (n : Int)) G1
      have C2 := congrArg (fun n : Nat => (n : Int)) G2
      simp only [Int.natCast_add, Int.natCast_mul] at C1 C2
      clear G1 G2
      simp only [hval] at f_o0 f_o1 f_o2 f_o3
      wfin
    | mulh x y =>
      simp only [wRowV, wxi, wyi, wzi, wqadd, wqsub, wqltu, wqmux, wqconst, wklo, wkhi, wqmul, wqmulh, wqand, wqor, wqxor, wV,
        WCircuit.eval] at f_o0 f_o1 f_o2 f_o3 f_t0 f_t1 f_t2 f_t3 f_u0 f_u1 f_u2 f_u3 f_v0 f_v1 f_x0 f_x1 f_x2 f_x3 f_y0 f_y1 f_y2 f_y3 f_z0 f_z1 f_z2 f_z3 f_c0 f_c1 f_e f_xb0 f_xb1 f_xb2 f_xb3 f_yb0 f_yb1 f_yb2 f_yb3 f_a0 f_a1 f_a2 f_a3 f_a4 f_a5 f_a6 f_a7 qa qs ql qm qc kl kh qmu qmh qan qor qxo
      simp only [WGate.val, take_getD_w _ hw.1, take_getD_w _ hw.2, evalBOp, mulHi, W64] at hval
      simp only [Nat.mod_eq_of_lt (hb x), Nat.mod_eq_of_lt (hb y)] at hval
      obtain ⟨G1, G2, G3, G4⟩ := mulh_row_facts _ _ (hb x) (hb y)
      simp only [mP0, mP1, mP2, mP3] at G1 G2 G3 G4
      have C1 := congrArg (fun n : Nat => (n : Int)) G1
      have C2 := congrArg (fun n : Nat => (n : Int)) G2
      have C3 := congrArg (fun n : Nat => (n : Int)) G3
      have C4 := congrArg (fun n : Nat => (n : Int)) G4
      simp only [Int.natCast_add, Int.natCast_mul] at C1 C2 C3 C4
      clear G1 G2 G3 G4
      simp only [hval] at f_o0 f_o1 f_o2 f_o3
      wfin
    | and x y =>
      simp only [wRowV, wxi, wyi, wzi, wqadd, wqsub, wqltu, wqmux, wqconst, wklo, wkhi, wqmul, wqmulh, wqand, wqor, wqxor, wV,
        WCircuit.eval] at f_o0 f_o1 f_o2 f_o3 f_t0 f_t1 f_t2 f_t3 f_u0 f_u1 f_u2 f_u3 f_v0 f_v1 f_x0 f_x1 f_x2 f_x3 f_y0 f_y1 f_y2 f_y3 f_z0 f_z1 f_z2 f_z3 f_c0 f_c1 f_e f_xb0 f_xb1 f_xb2 f_xb3 f_yb0 f_yb1 f_yb2 f_yb3 f_a0 f_a1 f_a2 f_a3 f_a4 f_a5 f_a6 f_a7 qa qs ql qm qc kl kh qmu qmh qan qor qxo
      simp only [WGate.val, take_getD_w _ hw.1, take_getD_w _ hw.2, evalBOp, mulHi, W64] at hval
      obtain ⟨G1, G2, G3, G4, G5, G6⟩ := bit_row_facts _ _ (hb x) (hb y)
      have C1 := congrArg (fun n : Nat => (n : Int)) G1
      have C2 := congrArg (fun n : Nat => (n : Int)) G2
      have C3 := congrArg (fun n : Nat => (n : Int)) G3
      have C4 := congrArg (fun n : Nat => (n : Int)) G4
      have C5 := congrArg (fun n : Nat => (n : Int)) G5
      have C6 := congrArg (fun n : Nat => (n : Int)) G6
      simp only [Int.natCast_add, Int.natCast_mul] at C1 C2 C3 C4 C5 C6
      clear G1 G2 G3 G4 G5 G6
      simp only [hval] at f_o0 f_o1 f_o2 f_o3
      wfin
    | or x y =>
      simp only [wRowV, wxi, wyi, wzi, wqadd, wqsub, wqltu, wqmux, wqconst, wklo, wkhi, wqmul, wqmulh, wqand, wqor, wqxor, wV,
        WCircuit.eval] at f_o0 f_o1 f_o2 f_o3 f_t0 f_t1 f_t2 f_t3 f_u0 f_u1 f_u2 f_u3 f_v0 f_v1 f_x0 f_x1 f_x2 f_x3 f_y0 f_y1 f_y2 f_y3 f_z0 f_z1 f_z2 f_z3 f_c0 f_c1 f_e f_xb0 f_xb1 f_xb2 f_xb3 f_yb0 f_yb1 f_yb2 f_yb3 f_a0 f_a1 f_a2 f_a3 f_a4 f_a5 f_a6 f_a7 qa qs ql qm qc kl kh qmu qmh qan qor qxo
      simp only [WGate.val, take_getD_w _ hw.1, take_getD_w _ hw.2, evalBOp, mulHi, W64] at hval
      obtain ⟨G1, G2, G3, G4, G5, G6⟩ := bit_row_facts _ _ (hb x) (hb y)
      have C1 := congrArg (fun n : Nat => (n : Int)) G1
      have C2 := congrArg (fun n : Nat => (n : Int)) G2
      have C3 := congrArg (fun n : Nat => (n : Int)) G3
      have C4 := congrArg (fun n : Nat => (n : Int)) G4
      have C5 := congrArg (fun n : Nat => (n : Int)) G5
      have C6 := congrArg (fun n : Nat => (n : Int)) G6
      simp only [Int.natCast_add, Int.natCast_mul] at C1 C2 C3 C4 C5 C6
      clear G1 G2 G3 G4 G5 G6
      simp only [hval] at f_o0 f_o1 f_o2 f_o3
      wfin
    | xor x y =>
      simp only [wRowV, wxi, wyi, wzi, wqadd, wqsub, wqltu, wqmux, wqconst, wklo, wkhi, wqmul, wqmulh, wqand, wqor, wqxor, wV,
        WCircuit.eval] at f_o0 f_o1 f_o2 f_o3 f_t0 f_t1 f_t2 f_t3 f_u0 f_u1 f_u2 f_u3 f_v0 f_v1 f_x0 f_x1 f_x2 f_x3 f_y0 f_y1 f_y2 f_y3 f_z0 f_z1 f_z2 f_z3 f_c0 f_c1 f_e f_xb0 f_xb1 f_xb2 f_xb3 f_yb0 f_yb1 f_yb2 f_yb3 f_a0 f_a1 f_a2 f_a3 f_a4 f_a5 f_a6 f_a7 qa qs ql qm qc kl kh qmu qmh qan qor qxo
      simp only [WGate.val, take_getD_w _ hw.1, take_getD_w _ hw.2, evalBOp, mulHi, W64] at hval
      obtain ⟨G1, G2, G3, G4, G5, G6⟩ := bit_row_facts _ _ (hb x) (hb y)
      have C1 := congrArg (fun n : Nat => (n : Int)) G1
      have C2 := congrArg (fun n : Nat => (n : Int)) G2
      have C3 := congrArg (fun n : Nat => (n : Int)) G3
      have C4 := congrArg (fun n : Nat => (n : Int)) G4
      have C5 := congrArg (fun n : Nat => (n : Int)) G5
      have C6 := congrArg (fun n : Nat => (n : Int)) G6
      simp only [Int.natCast_add, Int.natCast_mul] at C1 C2 C3 C4 C5 C6
      clear G1 G2 G3 G4 G5 G6
      simp only [hval] at f_o0 f_o1 f_o2 f_o3
      wfin
    | mux z x y =>
      simp only [wRowV, wxi, wyi, wzi, wqadd, wqsub, wqltu, wqmux, wqconst, wklo, wkhi, wqmul, wqmulh, wqand, wqor, wqxor, wV,
        WCircuit.eval] at f_o0 f_o1 f_o2 f_o3 f_t0 f_t1 f_t2 f_t3 f_u0 f_u1 f_u2 f_u3 f_v0 f_v1 f_x0 f_x1 f_x2 f_x3 f_y0 f_y1 f_y2 f_y3 f_z0 f_z1 f_z2 f_z3 f_c0 f_c1 f_e f_xb0 f_xb1 f_xb2 f_xb3 f_yb0 f_yb1 f_yb2 f_yb3 f_a0 f_a1 f_a2 f_a3 f_a4 f_a5 f_a6 f_a7 qa qs ql qm qc kl kh qmu qmh qan qor qxo
      simp only [WGate.val, take_getD_w _ hw.1, take_getD_w _ hw.2.1, take_getD_w _ hw.2.2] at hval
      by_cases hz0 : (evalW pin c.gates).getD z 0 = 0
      · simp only [hz0, ↓reduceIte, ne_eq, not_true_eq_false] at f_e f_t0 f_t1 f_t2 f_t3 f_c0 f_z0 f_z1 f_z2 f_z3 hval
        simp only [hval] at f_o0 f_o1 f_o2 f_o3
        wfin
      · simp only [hz0, ↓reduceIte, ne_eq, not_false_eq_true] at f_e hval
        simp only [hval] at f_o0 f_o1 f_o2 f_o3
        have P := pred_halves _ hz0 (hb z)
        wfin

/-- On the honest witness the public-row gates hold when the public columns hold the values. -/
theorem wHonest_pub (hpub : PubMatchesW c pub (c.eval pin)) (r : Nat) (hr : r < wRows c) :
    evalZ (Z r) gPubLo.expr = 0 ∧ evalZ (Z r) gPubHi.expr = 0 := by
  have hZ := wHonest_Z c pin pub r hr
  have f_o0 := hZ "o0" (by decide)
  have f_o1 := hZ "o1" (by decide)
  have f_o2 := hZ "o2" (by decide)
  have f_o3 := hZ "o3" (by decide)
  simp only [WRowV.cell, wRowV_o] at f_o0 f_o1 f_o2 f_o3
  have qi := (wSel c pub (witnessOfW c pin) r hr).2.2.2.2.2.2.2
  have hb : wV c pin r < 18446744073709551616 := wV_lt c pin r
  rw [wip_eq] at qi
  cases hp : c.isPub r with
  | false =>
    rw [hp] at qi
    simp only [gPubLo, gPubHi, wGate, lo2, evalZ, evalZAdd, evalZMul, qi, Bool.toNat_false]
    constructor <;> omega
  | true =>
    rw [hp] at qi
    obtain ⟨p1, p2⟩ := hpub r hp
    have v1 : Z r "plo" = (wV c pin r % 4294967296 : Nat) :=
      rowZ_of_ofNat (d := wDescriptor c) (pub := pub) (w := witnessOfW c pin) (t := wTable c)
        (col := "plo") p1 (by show _ < 2287828610704211969; omega)
    have v2 : Z r "phi" = (wV c pin r / 4294967296 : Nat) :=
      rowZ_of_ofNat (d := wDescriptor c) (pub := pub) (w := witnessOfW c pin) (t := wTable c)
        (col := "phi") p2 (by show _ < 2287828610704211969; omega)
    simp only [gPubLo, gPubHi, wGate, lo2, evalZ, evalZAdd, evalZMul, qi, Bool.toNat_true, v1, v2,
      f_o0, f_o1, f_o2, f_o3]
    constructor <;> omega

/-- The honest operand copies are the wires they name. -/
theorem wHonest_copy (i : Nat) :
    let cells := wHonestCells c pin
    (cells i "x0" = cells (wxi i c.gates[i]?) "o0" ∧ cells i "x1" = cells (wxi i c.gates[i]?) "o1" ∧
      cells i "x2" = cells (wxi i c.gates[i]?) "o2" ∧ cells i "x3" = cells (wxi i c.gates[i]?) "o3") ∧
    (cells i "y0" = cells (wyi i c.gates[i]?) "o0" ∧ cells i "y1" = cells (wyi i c.gates[i]?) "o1" ∧
      cells i "y2" = cells (wyi i c.gates[i]?) "o2" ∧ cells i "y3" = cells (wyi i c.gates[i]?) "o3") ∧
    (cells i "z0" = cells (wzi i c.gates[i]?) "o0" ∧ cells i "z1" = cells (wzi i c.gates[i]?) "o1" ∧
      cells i "z2" = cells (wzi i c.gates[i]?) "o2" ∧ cells i "z3" = cells (wzi i c.gates[i]?) "o3") := by
  simp only [wHonestCells_eq, WRowV.cell, wRowV_o, (wRowV_xyz _ _ _).1, (wRowV_xyz _ _ _).2.1,
    (wRowV_xyz _ _ _).2.2]
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩ <;> trivial

theorem carry_hi_lt (x y : Nat) (hx : x < 18446744073709551616) (hy : y < 18446744073709551616) :
    (mK1 x y + 4294967296 * mK2 x y) / 65536 % 65536 < 4096 ∧
      (mK1 x y + 4294967296 * mK2 x y) / 281474976710656 % 65536 < 4096 ∧ mK3 x y / 65536 % 65536 < 4096 := by
  obtain ⟨-, -, -, -, K1, K2, K3⟩ := mul_facts x y hx hy
  omega

/-- The high carry limbs of the honest witness stay below `4096`. -/
theorem wHonest_scaled (r : Nat) : ∀ col ∈ ["u1", "u3", "v1"], wHonestCells c pin r col < 4096 := by
  intro col hcol
  rw [wHonestCells_eq]
  have hb : ∀ i, wV c pin i < 18446744073709551616 := wV_lt c pin
  rcases hg : c.gates[r]? with _ | g
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hcol
    rcases hcol with rfl | rfl | rfl <;> simp [wRowV, WRowV.cell]
  · cases g <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hcol <;>
      rcases hcol with rfl | rfl | rfl <;> simp only [wRowV, WRowV.cell] <;>
      first
        | decide
        | exact (carry_hi_lt _ _ (hb _) (hb _)).1
        | exact (carry_hi_lt _ _ (hb _) (hb _)).2.1
        | exact (carry_hi_lt _ _ (hb _) (hb _)).2.2

/-- The honest byte cells are the bytes of the operand limbs. -/
theorem wHonest_bytes (i : Nat) :
    BytesOk (wHonestCells c pin) i "x0" "xb0" "y0" "yb0" "a0" "a1" ∧
      BytesOk (wHonestCells c pin) i "x1" "xb1" "y1" "yb1" "a2" "a3" ∧
      BytesOk (wHonestCells c pin) i "x2" "xb2" "y2" "yb2" "a4" "a5" ∧
      BytesOk (wHonestCells c pin) i "x3" "xb3" "y3" "yb3" "a6" "a7" := by
  simp only [BytesOk, wHonestCells_eq, WRowV.cell, and_true]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> omega

set_option maxRecDepth 8192 in
/-- **Completeness.** When the public columns hold the halves of the circuit's values on the
public rows, the honest witness satisfies the descriptor. -/
theorem wDescriptor_complete (hwf : WGatesWF c.gates) (hfit : c.gates.length ≤ 2 ^ 24)
    (hpub : PubMatchesW c pub (c.eval pin)) :
    Sat (wDescriptor c) pub (witnessOfW c pin) := by
  refine And.intro (fun g hg => ?_) (And.intro (fun p hp => ?_)
    (And.intro (fun b hb => nomatch hb) (fun b hb => nomatch hb)))
  · rcases List.mem_append.mp hg with hg | hg
    · have hg' : g ∈ wGatesCore ++ [gPubLo, gPubHi] := wGatesW_eq ▸ hg
      rcases List.mem_append.mp hg' with h | h
      · have ht : g.table = "w" := by
          simp only [wGatesCore, List.mem_cons, List.not_mem_nil, or_false] at h
          rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
            rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
        exact polyGateSat_of_emod (t := wTable c) (by rw [ht]; exact find_wTable c)
          (fun r hr => by rw [wHonest_core c pin pub hwf r hr g h]; rfl)
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl
        · exact polyGateSat_of_emod (t := wTable c) (find_wTable c)
            (fun r hr => by rw [(wHonest_pub c pin pub hpub r hr).1]; rfl)
        · exact polyGateSat_of_emod (t := wTable c) (find_wTable c)
            (fun r hr => by rw [(wHonest_pub c pin pub hpub r hr).2]; rfl)
    · exact rGates_complete c (wHonestCells c pin) pub g hg
  · rcases List.mem_append.mp hp with h | h
    · rcases List.mem_append.mp h with h | h
      · rcases List.mem_append.mp h with h | h
        · exact wWires_complete c (wHonestCells c pin) pub hwf hfit (fun i _ => wHonest_copy c pin i) p h
        · exact wRanges_complete c (wHonestCells c pin) pub (fun r _ col _ => wHonest_lt c pin r col) p h
      · exact wScaleds_complete c (wHonestCells c pin) pub (fun r _ => wHonest_scaled c pin r) p h
    · exact wAnds_complete c (wHonestCells c pin) pub (fun i _ => wHonest_bytes c pin i) p h

end Honest

/-! ## The descriptor passes the schema validator -/

theorem wColVals_lt (c : WCircuit) (f : Nat → Option WGate → Nat) (B : Nat)
    (h : ∀ r, r < wRows c → f r c.gates[r]? < B) : ∀ x ∈ wColVals c f, x < B := by
  intro x hx
  rw [wColVals_eq_map] at hx
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hx
  exact h r (List.mem_range.mp hr)

section Valid
variable (c : WCircuit)

theorem gBoolC0_table : gBoolC0.table = "w" := rfl
theorem gBoolC0_valid : exprValidOn (wTable c) gBoolC0.expr = true := rfl
theorem gBoolC0_degree : exprDegree gBoolC0.expr = 2 := rfl
theorem gBoolC1_table : gBoolC1.table = "w" := rfl
theorem gBoolC1_valid : exprValidOn (wTable c) gBoolC1.expr = true := rfl
theorem gBoolC1_degree : exprDegree gBoolC1.expr = 2 := rfl
theorem gBoolE_table : gBoolE.table = "w" := rfl
theorem gBoolE_valid : exprValidOn (wTable c) gBoolE.expr = true := rfl
theorem gBoolE_degree : exprDegree gBoolE.expr = 2 := rfl
theorem gAddLo_table : gAddLo.table = "w" := rfl
theorem gAddLo_valid : exprValidOn (wTable c) gAddLo.expr = true := rfl
theorem gAddLo_degree : exprDegree gAddLo.expr = 2 := rfl
theorem gAddHi_table : gAddHi.table = "w" := rfl
theorem gAddHi_valid : exprValidOn (wTable c) gAddHi.expr = true := rfl
theorem gAddHi_degree : exprDegree gAddHi.expr = 2 := rfl
theorem gSubLo_table : gSubLo.table = "w" := rfl
theorem gSubLo_valid : exprValidOn (wTable c) gSubLo.expr = true := rfl
theorem gSubLo_degree : exprDegree gSubLo.expr = 2 := rfl
theorem gSubHi_table : gSubHi.table = "w" := rfl
theorem gSubHi_valid : exprValidOn (wTable c) gSubHi.expr = true := rfl
theorem gSubHi_degree : exprDegree gSubHi.expr = 2 := rfl
theorem gLtuLo_table : gLtuLo.table = "w" := rfl
theorem gLtuLo_valid : exprValidOn (wTable c) gLtuLo.expr = true := rfl
theorem gLtuLo_degree : exprDegree gLtuLo.expr = 2 := rfl
theorem gLtuHi_table : gLtuHi.table = "w" := rfl
theorem gLtuHi_valid : exprValidOn (wTable c) gLtuHi.expr = true := rfl
theorem gLtuHi_degree : exprDegree gLtuHi.expr = 2 := rfl
theorem gLtuOLo_table : gLtuOLo.table = "w" := rfl
theorem gLtuOLo_valid : exprValidOn (wTable c) gLtuOLo.expr = true := rfl
theorem gLtuOLo_degree : exprDegree gLtuOLo.expr = 2 := rfl
theorem gLtuOHi_table : gLtuOHi.table = "w" := rfl
theorem gLtuOHi_valid : exprValidOn (wTable c) gLtuOHi.expr = true := rfl
theorem gLtuOHi_degree : exprDegree gLtuOHi.expr = 2 := rfl
theorem gMulLo_table : gMulLo.table = "w" := rfl
theorem gMulLo_valid : exprValidOn (wTable c) gMulLo.expr = true := rfl
theorem gMulLo_degree : exprDegree gMulLo.expr = 3 := rfl
theorem gMulHi_table : gMulHi.table = "w" := rfl
theorem gMulHi_valid : exprValidOn (wTable c) gMulHi.expr = true := rfl
theorem gMulHi_degree : exprDegree gMulHi.expr = 3 := rfl
theorem gMulhL0_table : gMulhL0.table = "w" := rfl
theorem gMulhL0_valid : exprValidOn (wTable c) gMulhL0.expr = true := rfl
theorem gMulhL0_degree : exprDegree gMulhL0.expr = 3 := rfl
theorem gMulhL1_table : gMulhL1.table = "w" := rfl
theorem gMulhL1_valid : exprValidOn (wTable c) gMulhL1.expr = true := rfl
theorem gMulhL1_degree : exprDegree gMulhL1.expr = 3 := rfl
theorem gMulhH0_table : gMulhH0.table = "w" := rfl
theorem gMulhH0_valid : exprValidOn (wTable c) gMulhH0.expr = true := rfl
theorem gMulhH0_degree : exprDegree gMulhH0.expr = 3 := rfl
theorem gMulhH1_table : gMulhH1.table = "w" := rfl
theorem gMulhH1_valid : exprValidOn (wTable c) gMulhH1.expr = true := rfl
theorem gMulhH1_degree : exprDegree gMulhH1.expr = 3 := rfl
theorem gAndLo_table : gAndLo.table = "w" := rfl
theorem gAndLo_valid : exprValidOn (wTable c) gAndLo.expr = true := rfl
theorem gAndLo_degree : exprDegree gAndLo.expr = 2 := rfl
theorem gAndHi_table : gAndHi.table = "w" := rfl
theorem gAndHi_valid : exprValidOn (wTable c) gAndHi.expr = true := rfl
theorem gAndHi_degree : exprDegree gAndHi.expr = 2 := rfl
theorem gOrLo_table : gOrLo.table = "w" := rfl
theorem gOrLo_valid : exprValidOn (wTable c) gOrLo.expr = true := rfl
theorem gOrLo_degree : exprDegree gOrLo.expr = 2 := rfl
theorem gOrHi_table : gOrHi.table = "w" := rfl
theorem gOrHi_valid : exprValidOn (wTable c) gOrHi.expr = true := rfl
theorem gOrHi_degree : exprDegree gOrHi.expr = 2 := rfl
theorem gXorLo_table : gXorLo.table = "w" := rfl
theorem gXorLo_valid : exprValidOn (wTable c) gXorLo.expr = true := rfl
theorem gXorLo_degree : exprDegree gXorLo.expr = 2 := rfl
theorem gXorHi_table : gXorHi.table = "w" := rfl
theorem gXorHi_valid : exprValidOn (wTable c) gXorHi.expr = true := rfl
theorem gXorHi_degree : exprDegree gXorHi.expr = 2 := rfl
theorem gMuxZ_table : gMuxZ.table = "w" := rfl
theorem gMuxZ_valid : exprValidOn (wTable c) gMuxZ.expr = true := rfl
theorem gMuxZ_degree : exprDegree gMuxZ.expr = 3 := rfl
theorem gMuxTLo_table : gMuxTLo.table = "w" := rfl
theorem gMuxTLo_valid : exprValidOn (wTable c) gMuxTLo.expr = true := rfl
theorem gMuxTLo_degree : exprDegree gMuxTLo.expr = 3 := rfl
theorem gMuxTHi_table : gMuxTHi.table = "w" := rfl
theorem gMuxTHi_valid : exprValidOn (wTable c) gMuxTHi.expr = true := rfl
theorem gMuxTHi_degree : exprDegree gMuxTHi.expr = 3 := rfl
theorem gMuxOLo_table : gMuxOLo.table = "w" := rfl
theorem gMuxOLo_valid : exprValidOn (wTable c) gMuxOLo.expr = true := rfl
theorem gMuxOLo_degree : exprDegree gMuxOLo.expr = 3 := rfl
theorem gMuxOHi_table : gMuxOHi.table = "w" := rfl
theorem gMuxOHi_valid : exprValidOn (wTable c) gMuxOHi.expr = true := rfl
theorem gMuxOHi_degree : exprDegree gMuxOHi.expr = 3 := rfl
theorem gConstLo_table : gConstLo.table = "w" := rfl
theorem gConstLo_valid : exprValidOn (wTable c) gConstLo.expr = true := rfl
theorem gConstLo_degree : exprDegree gConstLo.expr = 2 := rfl
theorem gConstHi_table : gConstHi.table = "w" := rfl
theorem gConstHi_valid : exprValidOn (wTable c) gConstHi.expr = true := rfl
theorem gConstHi_degree : exprDegree gConstHi.expr = 2 := rfl
theorem gPubLo_table : gPubLo.table = "w" := rfl
theorem gPubLo_valid : exprValidOn (wTable c) gPubLo.expr = true := rfl
theorem gPubLo_degree : exprDegree gPubLo.expr = 2 := rfl
theorem gPubHi_table : gPubHi.table = "w" := rfl
theorem gPubHi_valid : exprValidOn (wTable c) gPubHi.expr = true := rfl
theorem gPubHi_degree : exprDegree gPubHi.expr = 2 := rfl
theorem gBoolB0_table : gBoolB0.table = "r" := rfl
theorem gBoolB0_valid : exprValidOn rTable gBoolB0.expr = true := rfl
theorem gBoolB0_degree : exprDegree gBoolB0.expr = 2 := rfl
theorem gBoolB1_table : gBoolB1.table = "r" := rfl
theorem gBoolB1_valid : exprValidOn rTable gBoolB1.expr = true := rfl
theorem gBoolB1_degree : exprDegree gBoolB1.expr = 2 := rfl
theorem gBoolB2_table : gBoolB2.table = "r" := rfl
theorem gBoolB2_valid : exprValidOn rTable gBoolB2.expr = true := rfl
theorem gBoolB2_degree : exprDegree gBoolB2.expr = 2 := rfl
theorem gBoolB3_table : gBoolB3.table = "r" := rfl
theorem gBoolB3_valid : exprValidOn rTable gBoolB3.expr = true := rfl
theorem gBoolB3_degree : exprDegree gBoolB3.expr = 2 := rfl
theorem gBoolB4_table : gBoolB4.table = "r" := rfl
theorem gBoolB4_valid : exprValidOn rTable gBoolB4.expr = true := rfl
theorem gBoolB4_degree : exprDegree gBoolB4.expr = 2 := rfl
theorem gBoolB5_table : gBoolB5.table = "r" := rfl
theorem gBoolB5_valid : exprValidOn rTable gBoolB5.expr = true := rfl
theorem gBoolB5_degree : exprDegree gBoolB5.expr = 2 := rfl
theorem gBoolB6_table : gBoolB6.table = "r" := rfl
theorem gBoolB6_valid : exprValidOn rTable gBoolB6.expr = true := rfl
theorem gBoolB6_degree : exprDegree gBoolB6.expr = 2 := rfl
theorem gBoolB7_table : gBoolB7.table = "r" := rfl
theorem gBoolB7_valid : exprValidOn rTable gBoolB7.expr = true := rfl
theorem gBoolB7_degree : exprDegree gBoolB7.expr = 2 := rfl
theorem gBoolB8_table : gBoolB8.table = "r" := rfl
theorem gBoolB8_valid : exprValidOn rTable gBoolB8.expr = true := rfl
theorem gBoolB8_degree : exprDegree gBoolB8.expr = 2 := rfl
theorem gBoolB9_table : gBoolB9.table = "r" := rfl
theorem gBoolB9_valid : exprValidOn rTable gBoolB9.expr = true := rfl
theorem gBoolB9_degree : exprDegree gBoolB9.expr = 2 := rfl
theorem gBoolB10_table : gBoolB10.table = "r" := rfl
theorem gBoolB10_valid : exprValidOn rTable gBoolB10.expr = true := rfl
theorem gBoolB10_degree : exprDegree gBoolB10.expr = 2 := rfl
theorem gBoolB11_table : gBoolB11.table = "r" := rfl
theorem gBoolB11_valid : exprValidOn rTable gBoolB11.expr = true := rfl
theorem gBoolB11_degree : exprDegree gBoolB11.expr = 2 := rfl
theorem gBoolB12_table : gBoolB12.table = "r" := rfl
theorem gBoolB12_valid : exprValidOn rTable gBoolB12.expr = true := rfl
theorem gBoolB12_degree : exprDegree gBoolB12.expr = 2 := rfl
theorem gBoolB13_table : gBoolB13.table = "r" := rfl
theorem gBoolB13_valid : exprValidOn rTable gBoolB13.expr = true := rfl
theorem gBoolB13_degree : exprDegree gBoolB13.expr = 2 := rfl
theorem gBoolB14_table : gBoolB14.table = "r" := rfl
theorem gBoolB14_valid : exprValidOn rTable gBoolB14.expr = true := rfl
theorem gBoolB14_degree : exprDegree gBoolB14.expr = 2 := rfl
theorem gBoolB15_table : gBoolB15.table = "r" := rfl
theorem gBoolB15_valid : exprValidOn rTable gBoolB15.expr = true := rfl
theorem gBoolB15_degree : exprDegree gBoolB15.expr = 2 := rfl
theorem gAndBits_table : gAndBits.table = "r" := rfl
theorem gAndBits_valid : exprValidOn rTable gAndBits.expr = true := rfl
theorem gAndBits_degree : exprDegree gAndBits.expr = 2 := rfl

theorem wd_tables : (wDescriptor c).tables = [wTable c, rTable] := rfl
theorem wd_gates : (wDescriptor c).polyGates = wGates := rfl
theorem wd_pulls : (wDescriptor c).logupPulls = wPulls := rfl
theorem wd_buses : (wDescriptor c).linmemBuses = [] := rfl
theorem wd_bounds : (wDescriptor c).beforeBounds = [] := rfl
theorem wd_keccak : (wDescriptor c).keccakCalls = [] := rfl
theorem wd_find_w : findTable (wDescriptor c) "w" = some (wTable c) := rfl
theorem wd_find_r : findTable (wDescriptor c) "r" = some rTable := rfl
theorem wTable_name : (wTable c).name = "w" := rfl
theorem wTable_logRows : (wTable c).logRows = rowsLog c.gates.length := rfl
theorem rTable_name : rTable.name = "r" := rfl
theorem rTable_logRows : rTable.logRows = 16 := rfl
set_option linter.unusedSimpArgs false in
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
/-- The descriptor of a well-formed word circuit of at most `2 ^ 24` gates passes
`validateDescriptor`. -/
theorem wDescriptor_valid (hwf : WGatesWF c.gates) (hfit : c.gates.length ≤ 2 ^ 24) :
    validateDescriptor (wDescriptor c) = .ok () := by
  have h1 := one_le_rowsLog c.gates.length
  have h2 := rowsLog_le c.gates.length 24 hfit (by decide)
  have hN := wRows_lt_p61 c hfit
  have h32 : (4294967296 : Nat) < p61 := by decide
  have hlen : ∀ f, (wColVals c f).length = 1 <<< rowsLog c.gates.length := wColVals_length c
  have v1 := eq_true (wColVals_lt c wxi p61 (fun r hr => Nat.lt_trans (wxi_lt c hwf r hr).1 hN))
  have v2 := eq_true (wColVals_lt c wyi p61 (fun r hr => Nat.lt_trans (wxi_lt c hwf r hr).2.1 hN))
  have v3 := eq_true (wColVals_lt c wzi p61 (fun r hr => Nat.lt_trans (wxi_lt c hwf r hr).2.2 hN))
  have v4 := eq_true (wColVals_lt c (wip c.gates.length c.nOut) p61
    (fun r _ => Nat.lt_of_le_of_lt (wip_le _ _ _ _) (by decide)))
  have p0 := eq_true (wColVals_lt c (fun _ g => wklo g) p61 (fun r _ => Nat.lt_trans (wpre_lt_wklo c.gates[r]?) (by decide)))
  have p1 := eq_true (wColVals_lt c (fun _ g => wkhi g) p61 (fun r _ => Nat.lt_trans (wpre_lt_wkhi c.gates[r]?) (by decide)))
  have p2 := eq_true (wColVals_lt c (fun _ g => wqadd g) p61 (fun r _ => Nat.lt_trans (wpre_lt_wqadd c.gates[r]?) (by decide)))
  have p3 := eq_true (wColVals_lt c (fun _ g => wqsub g) p61 (fun r _ => Nat.lt_trans (wpre_lt_wqsub c.gates[r]?) (by decide)))
  have p4 := eq_true (wColVals_lt c (fun _ g => wqltu g) p61 (fun r _ => Nat.lt_trans (wpre_lt_wqltu c.gates[r]?) (by decide)))
  have p5 := eq_true (wColVals_lt c (fun _ g => wqmul g) p61 (fun r _ => Nat.lt_trans (wpre_lt_wqmul c.gates[r]?) (by decide)))
  have p6 := eq_true (wColVals_lt c (fun _ g => wqmulh g) p61 (fun r _ => Nat.lt_trans (wpre_lt_wqmulh c.gates[r]?) (by decide)))
  have p7 := eq_true (wColVals_lt c (fun _ g => wqand g) p61 (fun r _ => Nat.lt_trans (wpre_lt_wqand c.gates[r]?) (by decide)))
  have p8 := eq_true (wColVals_lt c (fun _ g => wqor g) p61 (fun r _ => Nat.lt_trans (wpre_lt_wqor c.gates[r]?) (by decide)))
  have p9 := eq_true (wColVals_lt c (fun _ g => wqxor g) p61 (fun r _ => Nat.lt_trans (wpre_lt_wqxor c.gates[r]?) (by decide)))
  have p10 := eq_true (wColVals_lt c (fun _ g => wqmux g) p61 (fun r _ => Nat.lt_trans (wpre_lt_wqmux c.gates[r]?) (by decide)))
  have p11 := eq_true (wColVals_lt c (fun _ g => wqconst g) p61 (fun r _ => Nat.lt_trans (wpre_lt_wqconst c.gates[r]?) (by decide)))
  simp +decide [validateDescriptor, validateTable, wd_tables, wd_gates, wd_pulls, wd_buses, wd_bounds,
    wd_keccak, wd_find_w, wd_find_r, wTable_name, wTable_logRows, rTable_name, rTable_logRows,
    wTable, rTable, wDataCols, wRangeCols, wScaledCols, rDataCols, rBitCols, rAndMults, EmitColumn.name, h1, h2, hlen, v1, v2, v3, v4, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11,
    wGates, wGatesW, rGates, wPulls, wWirePulls, wAndPulls, wirePull, rangePull, scaledPull, andLoPull,
    andHiPull, lo8, hi8, findColumn, tupleValidOn, affineValidOn,
    isUnitNumerator, gBoolC0_table, gBoolC0_valid, gBoolC0_degree, gBoolC1_table, gBoolC1_valid, gBoolC1_degree, gBoolE_table, gBoolE_valid, gBoolE_degree, gAddLo_table, gAddLo_valid, gAddLo_degree, gAddHi_table, gAddHi_valid, gAddHi_degree, gSubLo_table, gSubLo_valid, gSubLo_degree, gSubHi_table, gSubHi_valid, gSubHi_degree, gLtuLo_table, gLtuLo_valid, gLtuLo_degree, gLtuHi_table, gLtuHi_valid, gLtuHi_degree, gLtuOLo_table, gLtuOLo_valid, gLtuOLo_degree, gLtuOHi_table, gLtuOHi_valid, gLtuOHi_degree, gMulLo_table, gMulLo_valid, gMulLo_degree, gMulHi_table, gMulHi_valid, gMulHi_degree, gMulhL0_table, gMulhL0_valid, gMulhL0_degree, gMulhL1_table, gMulhL1_valid, gMulhL1_degree, gMulhH0_table, gMulhH0_valid, gMulhH0_degree, gMulhH1_table, gMulhH1_valid, gMulhH1_degree, gAndLo_table, gAndLo_valid, gAndLo_degree, gAndHi_table, gAndHi_valid, gAndHi_degree, gOrLo_table, gOrLo_valid, gOrLo_degree, gOrHi_table, gOrHi_valid, gOrHi_degree, gXorLo_table, gXorLo_valid, gXorLo_degree, gXorHi_table, gXorHi_valid, gXorHi_degree, gMuxZ_table, gMuxZ_valid, gMuxZ_degree, gMuxTLo_table, gMuxTLo_valid, gMuxTLo_degree, gMuxTHi_table, gMuxTHi_valid, gMuxTHi_degree, gMuxOLo_table, gMuxOLo_valid, gMuxOLo_degree, gMuxOHi_table, gMuxOHi_valid, gMuxOHi_degree, gConstLo_table, gConstLo_valid, gConstLo_degree, gConstHi_table, gConstHi_valid, gConstHi_degree, gPubLo_table, gPubLo_valid, gPubLo_degree, gPubHi_table, gPubHi_valid, gPubHi_degree, gBoolB0_table, gBoolB0_valid, gBoolB0_degree, gBoolB1_table, gBoolB1_valid, gBoolB1_degree, gBoolB2_table, gBoolB2_valid, gBoolB2_degree, gBoolB3_table, gBoolB3_valid, gBoolB3_degree, gBoolB4_table, gBoolB4_valid, gBoolB4_degree, gBoolB5_table, gBoolB5_valid, gBoolB5_degree, gBoolB6_table, gBoolB6_valid, gBoolB6_degree, gBoolB7_table, gBoolB7_valid, gBoolB7_degree, gBoolB8_table, gBoolB8_valid, gBoolB8_degree, gBoolB9_table, gBoolB9_valid, gBoolB9_degree, gBoolB10_table, gBoolB10_valid, gBoolB10_degree, gBoolB11_table, gBoolB11_valid, gBoolB11_degree, gBoolB12_table, gBoolB12_valid, gBoolB12_degree, gBoolB13_table, gBoolB13_valid, gBoolB13_degree, gBoolB14_table, gBoolB14_valid, gBoolB14_degree, gBoolB15_table, gBoolB15_valid, gBoolB15_degree, gAndBits_table, gAndBits_valid, gAndBits_degree]
  rfl

end Valid

end Dsig.Compiler.RegionDescriptor
