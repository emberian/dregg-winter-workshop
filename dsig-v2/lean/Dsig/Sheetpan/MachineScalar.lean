import Dsig.Sheetpan.Gates

/-!
# Scalar arithmetic of the D12 Machine receiver

A slot holds one coefficient in the parent's field. A cubic value consists of
three such slots, in increasing powers of X modulo X³ + X + 1. A copied word
and every constant have four zero high limbs. The last three words of a slot
are outside the field representation.

Registration supplies six table starts, followed by the field calls in order.
Each call is a parameter address in one of the last five tables. The tables
hold, respectively,

* pairs (source word, destination slot), in copy order,
* pins (destination slot, GF64 value),
* scalar sums (two source slots, destination slot),
* cubic sums (six source slots, first output slot),
* cubic equalities (six source slots),
* cubic products (six source slots, first scratch slot).

The template fixes the subexpressions and every row of each operation. In
particular, a caller of a cubic product cannot choose the six factors, the
reduction, or the placement of the outputs relative to the scratch.
-/

namespace Dsig.Sheetpan.MachineScalar

open Dsig.Sheetpan Dsig.Sheetpan.Gen Dsig.BinField
open Dsig.Sheetpan.Gates (P ofList eqE)

set_option autoImplicit false

def copies : Ex := P 0
def pins : Ex := P 1
def sums : Ex := P 2
def adds : Ex := P 3
def checks : Ex := P 4
def products : Ex := P 5

structure Triple where
  x : Ex
  y : Ex
  z : Ex

def triple (p : Ex) : Triple :=
  ⟨.param p, .param (p + 1), .param (p + 2)⟩

/-- Canonicalization also cancels repeated inputs, including in a square. -/
def form (xs : List Ex) : TLin :=
  { terms := xs.map fun slot => { slot }, sort := true }

def linear (xs : List Ex) : TRow :=
  { start := 0, count := 1, c := form xs }

def product (a b : List Ex) (out : Ex) : TRow :=
  { start := 0, count := 1, a := form a, b := form b, c := form [out] }

def equal (a b : Triple) : List TRow :=
  [linear [a.x, b.x], linear [a.y, b.y], linear [a.z, b.z]]

def add (a b : Triple) (out : Ex) : List TRow :=
  [linear [a.x, b.x, out], linear [a.y, b.y, out + 1], linear [a.z, b.z, out + 2]]

/-- The three diagonal products and the products of the three pairs of
    sums. The last three rows reduce the convolution using X³ = X + 1
    and X⁴ = X² + X. -/
def mul (a b : Triple) (base : Ex) : List TRow :=
  let x := base
  let y := base + 1
  let z := base + 2
  let xy := base + 3
  let xz := base + 4
  let yz := base + 5
  [product [a.x] [b.x] x,
   product [a.y] [b.y] y,
   product [a.z] [b.z] z,
   product [a.x, a.y] [b.x, b.y] xy,
   product [a.x, a.z] [b.x, b.z] xz,
   product [a.y, a.z] [b.y, b.z] yz,
   linear [x, y, z, yz, base + 6],
   linear [x, xy, yz, base + 7],
   linear [x, y, xz, base + 8]]

/-- The field form of a pin has a literal constant. The D12 pins are the
    transcript indices, the public word count, the byte length of the
    wiring description, and the interpolation factor 1 / (X² + X). -/
def literals : List UInt64 :=
  [0, 1, 2, 37, 49 * 8, (GF2_64.inv (GF2_64.ofNat 6)).val.toUInt64]

def pin (slot value : Ex) : Many TRow :=
  literals.foldr (fun c rest =>
    .app (.when (eqE value (.lit c.toNat)) (.one {
      start := 0, count := 1, c := { terms := [{ slot }], const := { c0 := c } } })) rest) .nil

def choose {α : Type} (test : Ex) (yes no : Many α) : Many α :=
  .app (.when test yes) (.when (.ite test 0 1) no)

/-- Dispatch by the address of the arguments. No number of equations or
    linear form is supplied by the caller. -/
def fieldCall (p : Ex) : Many TRow :=
  let a := triple p
  let b := triple (p + 3)
  let dst : Ex := .param (p + 6)
  choose (.lt p sums) (pin a.x a.y) <|
  choose (.lt p adds) (.one (linear [a.x, a.y, a.z])) <|
  choose (.lt p checks) (ofList (add a b dst)) <|
  choose (.lt p products) (ofList (equal a b)) (ofList (mul a b dst))

def fieldRegion : TRegion :=
  { seg := 0, laneVars := 0, slotVars := 17, tailEnd := some 0,
    rows := .range (copies - 6) (.bind (.param (6 + .var 0)) (fieldCall (.var 0))) }

def word (w : Ex) (c : Ex := 0) : TWRow :=
  { start := 0, count := 1, c := { terms := .one { word := w }, const := c } }

def high (dst : Ex) : Many TWRow :=
  ofList [word (dst + 1), word (dst + 2), word (dst + 3), word (dst + 4)]

/-- On the low limb use the canonical order of the two word terms. -/
def copy (src slot : Ex) : Many TWRow :=
  let dst := 8 * slot
  let pair (i j : Ex) : Many TWTerm := .app (.one { word := i }) (.one { word := j })
  let terms := Many.app (.when (.lt src dst) (pair src dst)) (.when (.lt dst src) (pair dst src))
  .app (.one { start := 0, count := 1, c := { terms } }) (high dst)

/-- Other GF64 constants, e.g. independent samples in the bank differential
    test, use the parameterized word form of exactly the same five-limb pin. -/
def wordPin (slot value : Ex) : Many TWRow :=
  let dst := 8 * slot
  let other := literals.foldr (fun c rest => Ex.ite (eqE value (.lit c.toNat)) 0 rest) (1 : Ex)
  .when other (.app (.one (word dst value)) (high dst))

def wordRegion : TWRegion :=
  let w := copies + 2 * Ex.var 0
  let p := pins + 2 * Ex.var 0
  { seg := 0, laneVars := 0, wordVars := 20,
    rows := .app
      (.range ((pins - copies) / 2) (copy (.param w) (.param (w + 1))))
      (.range ((sums - pins) / 2) (wordPin (.param p) (.param (p + 1)))) }

def template : Gen.Tmpl :=
  .app (.one (.region fieldRegion)) (.one (.word wordRegion))

-- Mix all operations out of table order. The repeated scalar argument
-- cancels. Only the non-literal pin contributes to the word region.
private def sample : Piece :=
  template.piece [12, 14, 18, 21, 28, 34, 34, 14, 18, 21, 28, 16,
    5, 20, 21, 37, 22, 23, 3, 3, 23,
    1, 2, 3, 4, 5, 6, 24, 1, 2, 3, 4, 5, 6, 1, 2, 3, 4, 5, 6, 30]

private def slots (i : Nat) := (sample.regions.head!.rows[i]!).c.terms.map Term.slot

#guard sample.regions.head!.rows.length = 17
#guard slots 6 = [30, 31, 32, 35, 36]
#guard slots 7 = [30, 33, 35, 37]
#guard slots 8 = [30, 31, 34, 38]
#guard sample.regions.head!.rows[9]!.c.const.c0 = 37
#guard slots 10 == [23] && slots 13 == [3, 6, 26] && slots 16 == [3, 6]
#guard match sample.items with
  | [.region _, .word w] =>
    w.rows.length == 10 && (w.rows[0]!.c.terms.map WTerm.word == [5, 160]) &&
    (w.rows[4]!.c.terms.map WTerm.word == [164]) && w.rows[5]!.c.const == 23 &&
    (w.rows[9]!.c.terms.map WTerm.word == [180])
  | _ => false

end Dsig.Sheetpan.MachineScalar
