-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.LastProof.KeccakSponge

/-!
# `Dsig.LastProof.Hashed` — the checks of the last proof with its hashing, and what an accepted proof is of

`Dsig.LastProof.Wired` checks a table whose every row is an equation of `K192`. A table that also holds the calls of
`Dsig.LastProof.KeccakSponge` has rows whose own equation is off (fixed cell 7 of word 31), and three more checks.

* **rows**: the summand is `(1 - raw) · rowForm`, of degree four, `raw` the row-off cell at the rows' point (`rowTermsR`).
* **hash**: `Σ_y eq(τ', y) hashDefectL T λ (hCell k y) = 0` over the `2^(11 + k)` cells, a cell's two equations combined by the coin `λ`.
  The index `y` has the row's bits reversed in its low `k` bits, then the word's five, then the place's six (`hCell`), so the sum-check
  binds the row's top bit first. The summand is `hashTerms`: products of `eq`, public tables of the word and the place (`pubAt`), and
  the table at moved cells (`hashReads`). Its last value is `eq(τ', zh) · hashForm` of the public tables at `zh` and the reads at `zh`.
* **columns** (when the circuit names rows `D` and `R`): the 64 by 64 cells of words 0 to 2 of rows `D ..` are those of rows `R ..` with
  row and place exchanged (`Cols`): two linear claims of the table at a point `κ` with one value, and no sum-check.

## The reads of the table (`hashRead`, `hashReads`): 42

A read is the table at the cell `up` rows above, word `word b`, place `place b u`, of the cell `(row, b, u)` the index names
(`Move.app`; a row above the first is the first). `src l = piSrc l` is the lane rho and pi bring to lane `l`, and `rho l u =
rhoSrc (piSrc l) u` the place; `c0 l = l`, `c1 l = chi1 l`, `c2 l = chi2 l` are a lane and the two after it in its plane.

| # | up | word | place | what |
|---|---|---|---|---|
| 0 | 0 | `b` | `u` | the cell |
| 1 | 1 | `b` | `u` | the first state's column, lane `b`; a call's word |
| 2 | 2 | `b` | `u` | the state before; the first state under (sigma) |
| 3 .. 6 | 1 | `b % 5 + 5 y` | `u` | the first state's column, `y = 1 .. 4` |
| 7 | 0 | `10 + b % 5` | `u` | the carry of the column's sum |
| 8 | 0 | `(b + 4) % 5` | `u` | the parity of the column before |
| 9 | 0 | `(b + 1) % 5` | `(u + 63) % 64` | the parity of the column after, one place back |
| 10 | 1 | `5 + b % 5` | `u` | the offset of the lane's column |
| 11, 12, 13 | 1 | `src (c_i (b % 25))` | `rho` | chi's three cells of lane `b % 25`, one row up |
| 14 .. 25 | 1 | `src (c_i (b % 5 + 5 y))` | `rho` | chi's three cells of the column's lanes, `y = 1 .. 4`: read `14 + 3 (y - 1) + i` |
| 26 | 0 | 25 | `u` | lane 0 of the round's input |
| 27 | 0 | 27 | `u` | the constant word: a round's constant, a call's domain byte |
| 28, 29, 30 | 2 | `src (c_i (b % 25))` | `rho` | chi's three cells of lane `b % 25`, two rows up |
| 31 | 1 | 25 | `u` | lane 0 of the round's input, one row up |
| 32 | 0 | 31 | 25 | `fin` |
| 33 | 0 | 31 | `8 + b` | `pd` |
| 34 | 0 | 31 | `32 + b` | `ms` |
| 35 .. 41 | 0 | 31 | 3, 4, 5, 6, 26, 27, 28 | the kinds `theta0`, `sigma0`, `absorb`, `first`, `theta`, `sigma`, `out` |

Reads 26, 27, 31, 32 and 35 to 41 do not depend on the word; 32 to 41 do not depend on the place.

## The public tables (`pubAt`): 11

    0  b < 5      1  5 ≤ b < 10     2  b = 0      3  1 ≤ b < 5     4  b < 25     5  1 ≤ b < 25     6  b = 25
    7  b < 17     8  17 ≤ b < 25    9  b < 17 and u < 8            10  b = 16 and u = 63

## Degrees

A term has at most seven tables and its degree in a variable is at most `hashDeg k`: six in a row's or a word's variable, five in a
place's (`hashTerms_deg`), since a kind's cell does not depend on the word or the place, nor a public table on the row.
-/

namespace Dsig.LastProof

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Dsig.Piop Dsig.Piop.Twist Dsig.Piop.Twist.Shared Dsig.BinField Dsig.Crypto.DovetailBitLift
open CommRingOps LawfulCommRing
open Dsig.Emit
open Dsig.Emit.MlDsa (kn piSrc rhoSrc parB dB thB eB roundB)

/-! ## The index of the hashing's check -/

/-- The `k`-bit reversal. -/
def rev : Nat → Nat → Nat
  | 0, _ => 0
  | k + 1, x => 2 ^ k * (x % 2) + rev k (x / 2)

/-- The row of an index: its low `k` bits, reversed. -/
def hRow (k y : Nat) : Nat := rev k (y % 2 ^ k)

/-- The word of an index: the five bits after the row's. -/
def hWord (k y : Nat) : Nat := y / 2 ^ k % 32

/-- The place of an index: the six bits after the word's. -/
def hPlace (k y : Nat) : Nat := y / 2 ^ k / 32 % 64

/-- The cell an index of the hashing's check names. -/
def hCell (k y : Nat) : Nat := cellAt (hRow k y) (hWord k y) (hPlace k y)

/-! ## The reads -/

/-- A read of the table beside a cell: `up` rows above, word `word b`, place `place b u`. -/
structure Move where
  up : Nat
  word : Nat → Nat
  place : Nat → Nat → Nat
  /-- The read depends on the word. -/
  dw : Bool
  /-- The read depends on the place. -/
  dp : Bool

/-- The cell a move reads beside the cell `x`. -/
def Move.app (m : Move) (x : Nat) : Nat := cellAt (x / 2048 - m.up) (m.word (x % 32)) (m.place (x % 32) (x / 32 % 64))

/-- A lane and the two after it in its plane. -/
def chiLane (i l : Nat) : Nat :=
  match i with
  | 0 => l
  | 1 => chi1 l
  | _ => chi2 l

/-- One of chi's three cells of lane `lane b`, of the state `up` rows above. -/
def chiMove (up : Nat) (lane : Nat → Nat) (i : Nat) : Move :=
  ⟨up, fun b => piSrc (chiLane i (lane b)), fun b u => rhoSrc (piSrc (chiLane i (lane b))) u, true, true⟩

/-- A fixed cell of word 31 of the row. -/
def fixMove (c : Nat) : Move := ⟨0, fun _ => 31, fun _ _ => c, false, false⟩

/-- **The reads of the table**, numbered. -/
def hashRead : Nat → Move
  | 0 => ⟨0, fun b => b, fun _ u => u, true, true⟩
  | 1 => ⟨1, fun b => b, fun _ u => u, true, true⟩
  | 2 => ⟨2, fun b => b, fun _ u => u, true, true⟩
  | 3 => ⟨1, fun b => b % 5 + 5 * 1, fun _ u => u, true, true⟩
  | 4 => ⟨1, fun b => b % 5 + 5 * 2, fun _ u => u, true, true⟩
  | 5 => ⟨1, fun b => b % 5 + 5 * 3, fun _ u => u, true, true⟩
  | 6 => ⟨1, fun b => b % 5 + 5 * 4, fun _ u => u, true, true⟩
  | 7 => ⟨0, fun b => 10 + b % 5, fun _ u => u, true, true⟩
  | 8 => ⟨0, fun b => (b + 4) % 5, fun _ u => u, true, true⟩
  | 9 => ⟨0, fun b => (b + 1) % 5, fun _ u => (u + 63) % 64, true, true⟩
  | 10 => ⟨1, fun b => 5 + b % 5, fun _ u => u, true, true⟩
  | 11 => chiMove 1 (fun b => b % 25) 0
  | 12 => chiMove 1 (fun b => b % 25) 1
  | 13 => chiMove 1 (fun b => b % 25) 2
  | 14 => chiMove 1 (fun b => b % 5 + 5 * 1) 0
  | 15 => chiMove 1 (fun b => b % 5 + 5 * 1) 1
  | 16 => chiMove 1 (fun b => b % 5 + 5 * 1) 2
  | 17 => chiMove 1 (fun b => b % 5 + 5 * 2) 0
  | 18 => chiMove 1 (fun b => b % 5 + 5 * 2) 1
  | 19 => chiMove 1 (fun b => b % 5 + 5 * 2) 2
  | 20 => chiMove 1 (fun b => b % 5 + 5 * 3) 0
  | 21 => chiMove 1 (fun b => b % 5 + 5 * 3) 1
  | 22 => chiMove 1 (fun b => b % 5 + 5 * 3) 2
  | 23 => chiMove 1 (fun b => b % 5 + 5 * 4) 0
  | 24 => chiMove 1 (fun b => b % 5 + 5 * 4) 1
  | 25 => chiMove 1 (fun b => b % 5 + 5 * 4) 2
  | 26 => ⟨0, fun _ => 25, fun _ u => u, false, true⟩
  | 27 => ⟨0, fun _ => 27, fun _ u => u, false, true⟩
  | 28 => chiMove 2 (fun b => b % 25) 0
  | 29 => chiMove 2 (fun b => b % 25) 1
  | 30 => chiMove 2 (fun b => b % 25) 2
  | 31 => ⟨1, fun _ => 25, fun _ u => u, false, true⟩
  | 32 => fixMove 25
  | 33 => ⟨0, fun _ => 31, fun b _ => 8 + b, true, false⟩
  | 34 => ⟨0, fun _ => 31, fun b _ => 32 + b, true, false⟩
  | 35 => fixMove 3
  | 36 => fixMove 4
  | 37 => fixMove 5
  | 38 => fixMove 6
  | 39 => fixMove 26
  | 40 => fixMove 27
  | 41 => fixMove 28
  | _ => ⟨0, fun b => b, fun _ u => u, true, true⟩

/-- How many ways the hashing's check reads the table. -/
def nReads : Nat := 42

/-- The reads, in the order their values are sent and opened. -/
def hashReads : List Move := (List.range nReads).map hashRead

/-! ## The public tables -/

/-- The public tables of the hashing's summand, as functions of the word and the place. -/
def pubAt : Nat → Nat → Nat → Bool
  | 0, b, _ => decide (b < 5)
  | 1, b, _ => decide (5 ≤ b) && decide (b < 10)
  | 2, b, _ => decide (b = 0)
  | 3, b, _ => decide (1 ≤ b) && decide (b < 5)
  | 4, b, _ => decide (b < 25)
  | 5, b, _ => decide (1 ≤ b) && decide (b < 25)
  | 6, b, _ => decide (b = 25)
  | 7, b, _ => decide (b < 17)
  | 8, b, _ => decide (17 ≤ b) && decide (b < 25)
  | 9, b, u => decide (b < 17) && decide (u < 8)
  | _, b, u => decide (b = 16) && decide (u = 63)

/-- How many public tables the summand has. -/
def nPubs : Nat := 11

/-! ## The summand's form, over any ring -/

section Form

variable {α : Type} [CommRingOps α]

/-- `x xor y` on bits. -/
def xorG (x y : α) : α := sub (add x y) (mul (natToRing 2) (mul x y))

/-- Chi on bits. -/
def chiG (b0 b1 b2 : α) : α := xorG b0 (sub b2 (mul b1 b2))

/-- `x (x - 1)`. -/
def bitG (x : α) : α := mul x (sub x one)

/-- (theta) of a row of offsets, by the public tables' values `w` and the reads' `v`. -/
def thetaForm (w v : Nat → α) : α := mul (w 1) (sub (v 0) (xorG (v 8) (v 9)))

/-- The pad of a first state. -/
def padForm (w v : Nat → α) : α := add (mul (w 9) (mul (v 33) (v 27))) (mul (w 10) (v 32))

/-- A cell's equation in a `theta0` row. -/
def theta0Form (w v : Nat → α) : α :=
  add (mul (w 0) (sub (add (v 0) (mul (natToRing 2) (v 7))) (add (add (add (add (add zero (v 1)) (v 3)) (v 4)) (v 5)) (v 6))))
    (thetaForm w v)

/-- A cell's equation in a `sigma0` row. -/
def sigma0Form (w v : Nat → α) : α := mul (w 4) (sub (v 0) (xorG (v 2) (v 10)))

/-- A cell's equation in an `absorb` row. -/
def absorbForm (w v : Nat → α) : α :=
  add (add (mul (w 7) (sub (add (v 0) (mul (natToRing 2) (mul (v 2) (mul (v 34) (v 1))))) (add (v 2) (mul (v 34) (v 1)))))
      (mul (sub (mul (natToRing 2) (v 2)) one) (padForm w v)))
    (mul (w 8) (sub (v 0) (v 2)))

/-- A cell's equation in a `first` row. -/
def firstForm (w v : Nat → α) : α :=
  add (sub (mul (w 7) (mul (sub one (v 34)) (v 0))) (mul (sub one (v 34)) (padForm w v))) (mul (w 8) (v 0))

/-- A cell's equation in a `theta` row. -/
def thetaRowForm (w v : Nat → α) : α :=
  add (add (sub (sub (sub (mul (w 0) (add (v 0) (mul (natToRing 2) (v 7)))) (mul (w 2) (v 26))) (mul (w 3) (chiG (v 11) (v 12) (v 13))))
        (mul (w 0) (add (add (add (chiG (v 14) (v 15) (v 16)) (chiG (v 17) (v 18) (v 19))) (chiG (v 20) (v 21) (v 22)))
          (chiG (v 23) (v 24) (v 25)))))
      (thetaForm w v))
    (mul (w 6) (sub (v 0) (xorG (chiG (v 11) (v 12) (v 13)) (v 27))))

/-- A cell's equation in a `sigma` row. -/
def sigmaForm (w v : Nat → α) : α :=
  add (mul (w 5) (sub (v 0) (xorG (chiG (v 28) (v 29) (v 30)) (v 10)))) (mul (w 2) (sub (v 0) (xorG (v 31) (v 10))))

/-- A cell's equation in an `out` row. -/
def outForm (w v : Nat → α) : α :=
  add (mul (w 5) (sub (v 0) (chiG (v 11) (v 12) (v 13)))) (mul (w 2) (sub (v 0) (xorG (chiG (v 11) (v 12) (v 13)) (v 27))))

/-- A cell's first equation, by the public tables' values `w` and the reads' `v`: each kind's cell by its kind's equation. -/
def hashFormA (w v : Nat → α) : α :=
  add (add (add (add (add (add
    (mul (v 35) (theta0Form w v))
    (mul (v 36) (sigma0Form w v)))
    (mul (v 37) (absorbForm w v)))
    (mul (v 38) (firstForm w v)))
    (mul (v 39) (thetaRowForm w v)))
    (mul (v 40) (sigmaForm w v)))
    (mul (v 41) (outForm w v))

/-- A cell's second equation: a bit in a column's parity and in a first state. -/
def hashFormB (w v : Nat → α) : α :=
  add (mul (add (v 35) (v 39)) (mul (w 0) (bitG (v 0)))) (mul (add (v 37) (v 38)) (mul (w 4) (bitG (v 0))))

/-- **The hashing's last value, less its `eq`**: the two equations of a cell combined by the coin `lam`, as a function of the public
tables' values `w` and the 42 reads `v`. -/
def hashForm (lam : α) (w v : Nat → α) : α := add (hashFormA w v) (mul lam (hashFormB w v))

end Form

/-! ## The summand as terms

The form is computed once more over sums of products of named factors (`Sym`), which gives the terms. -/

/-- A factor of the hashing's summand: `eq`, a public table, a read of the table. -/
inductive HF where
  | eq : HF
  | pub : Nat → HF
  | rd : Nat → HF
  deriving DecidableEq, Repr

/-- Whether a factor depends on the row's variables, the word's, the place's. -/
def HF.deps : HF → Bool × Bool × Bool
  | .eq => (true, true, true)
  | .pub j => (false, true, decide (9 ≤ j))
  | .rd j => (true, (hashRead j).dw, (hashRead j).dp)

section Sym

variable {C : Type} [CommRingOps C]

/-- A sum of products of named factors, each with a coefficient. -/
structure Sym (C : Type) where
  terms : List (C × List HF)

/-- Add one product to a sum: to the product of the same factors if there is one. -/
def Sym.ins (c : C) (fs : List HF) : List (C × List HF) → List (C × List HF)
  | [] => [(c, fs)]
  | t :: ts => if t.2 = fs then (add t.1 c, t.2) :: ts else t :: Sym.ins c fs ts

def Sym.addL (p q : List (C × List HF)) : List (C × List HF) := q.foldl (fun acc t => Sym.ins t.1 t.2 acc) p

def Sym.mulL (p q : List (C × List HF)) : List (C × List HF) :=
  p.foldl (fun acc t => q.foldl (fun acc' t' => Sym.ins (mul t.1 t'.1) (t.2 ++ t'.2) acc') acc) []

def Sym.negL (p : List (C × List HF)) : List (C × List HF) := p.map fun t => (neg t.1, t.2)

instance : CommRingOps (Sym C) where
  zero := ⟨[]⟩
  one := ⟨[(one, [])]⟩
  add p q := ⟨Sym.addL p.terms q.terms⟩
  mul p q := ⟨Sym.mulL p.terms q.terms⟩
  neg p := ⟨Sym.negL p.terms⟩
  sub p q := ⟨Sym.addL p.terms (Sym.negL q.terms)⟩

/-- A constant. -/
def Sym.const (c : C) : Sym C := ⟨[(c, [])]⟩

/-- A factor. -/
def Sym.atom (f : HF) : Sym C := ⟨[(one, [f])]⟩

/-- `eq` by the form of the public tables and the reads, as a sum of products with coefficients in `C`. -/
def symForm (lam : C) : List (C × List HF) :=
  (mul (Sym.atom HF.eq) (hashForm (Sym.const lam) (fun j => Sym.atom (HF.pub j)) (fun j => Sym.atom (HF.rd j)))).terms

end Sym

section Checks

variable {E : Type} [LawfulIntegralDomain E] [DecidableEq E]

/-- **The hashing's summand, as sums of products**: `eq` by the form of the public tables and the reads. -/
def hashSyms (lam : E) : List (E × List HF) := symForm lam

/-- The table of a read: the table at the moved cell, by the check's index. -/
def hashReadTab (k : Nat) (T : Nat → E) (j : Nat) (y : Nat) : E := T ((hashRead j).app (hCell k y))

/-- A public table, by the check's index. -/
def hashPubTab (k j : Nat) (y : Nat) : E := bitE (pubAt j (hWord k y) (hPlace k y))

/-- A public table at the check's point: the verifier's. -/
def hashPub (k : Nat) (zh : List E) (j : Nat) : E := mle (hashPubTab k j) zh

/-- Whether a table of the given dependence depends on variable `i`: the row's variables are the first `k`, then the word's five. -/
def dep3 (k : Nat) (d : Bool × Bool × Bool) (i : Nat) : Bool := if i < k then d.1 else if i < k + 5 then d.2.1 else d.2.2

/-- The table of a factor. -/
def hfac (k : Nat) (T : Nat → E) (τ : List E) : HF → Factor E
  | .eq => ⟨eqTab τ, dep3 k HF.eq.deps⟩
  | .pub j => ⟨hashPubTab k j, dep3 k (HF.pub j).deps⟩
  | .rd j => ⟨hashReadTab k T j, dep3 k (HF.rd j).deps⟩

/-- **The summand of the hashing's check**, as products of tables. -/
def hashTerms (k : Nat) (T : Nat → E) (τ : List E) (lam : E) : List (Term E) :=
  (hashSyms lam).map fun t => (t.1, t.2.map (hfac k T τ))

/-- The degree the hashing's sum-check enforces in each round: six in a row's variable and a word's, five in a place's. -/
def hashDeg (k : Nat) (i : Nat) : Nat := if i < k + 5 then 6 else 5

/-! ## The rows' check with the row-off cell -/

/-- The row-off cell of a row. -/
def rawE (T : Nat → E) (r : Nat) : E := T (cellAt r 31 7)

/-- Every term, negated. -/
def negT (ts : List (Term E)) : List (Term E) := ts.map fun t => (neg t.1, t.2)

/-- The summand of the rows' check: `eq` by `1 - raw` by the row's equation. -/
def rowTermsR (T : Nat → E) (G : Nat → Gate) (β : E) (ρ : List E) : List (Term E) :=
  rowTermsW T G β ρ ++ negT (mulF (rowTermsW T G β ρ) (.full (rawE T)))

/-! ## The columns -/

/-- The 64 by 64 cells of words 0 to 2 of rows `D ..` are those of rows `R ..` with the row and the place exchanged. -/
def Cols (D R : Nat) (T : Nat → E) : Prop :=
  ∀ i u e, i < 64 → u < 64 → e < 3 → T (cellAt (D + i) e u) = T (cellAt (R + u) e i)

/-- The cell of rows `D ..` at the index `x = i + 64 u + 4096 e`; zero for `e = 3`. -/
def colL (D : Nat) (T : Nat → E) (x : Nat) : E := if x / 4096 < 3 then T (cellAt (D + x % 64) (x / 4096) (x / 64 % 64)) else zero

/-- The cell of rows `R ..` at the index `x = i + 64 u + 4096 e`; zero for `e = 3`. -/
def colR (R : Nat) (T : Nat → E) (x : Nat) : E := if x / 4096 < 3 then T (cellAt (R + x / 64 % 64) (x / 4096) (x % 64)) else zero

/-- What the columns' check says is zero at every index. -/
def colsDefect (D R : Nat) (T : Nat → E) (x : Nat) : E := sub (colL D T x) (colR R T x)

/-! ## What the verifier checks -/

/-- The coins, in the order they are drawn, but for the opening's own. -/
structure CoinsH (E : Type) extends CoinsW E where
  /-- The coin that combines a cell's two equations. -/
  lambda : E
  /-- The point of the hashing's check, and the point its sum-check ends on. -/
  tauh : List E
  zh : List E
  /-- The point of the columns' check: 14 coordinates. -/
  kappa : List E

/-- What the prover sends beside the commitment. -/
structure SentH (E : Type) extends SentW E where
  hash : List E → UniPoly E
  /-- The row-off cell at the rows' point. -/
  raw : E
  /-- The hashing's reads of the table at `zh`, numbered as `hashReads`. -/
  hv : Nat → E
  /-- The columns at their point. -/
  col : E

/-- The values, in the order they are combined: those of `valuesW`, the row-off cell, the reads, and the columns' value twice. -/
def valuesH (nch : Nat) (pub : Nat → Limbs) (cols : Option (Nat × Nat)) (c : CoinsH E) (p : SentH E) : List E :=
  valuesW nch pub c.toCoinsW p.toSentW ++ p.raw :: ((List.range nReads).map p.hv ++
    match cols with
    | none => []
    | some _ => [p.col, p.col])

/-- The linear functions of the table they are said to be. -/
def truthsH (k nch : Nat) (T : Nat → E) (cols : Option (Nat × Nat)) (c : CoinsH E) : List E :=
  truthsW nch T c.toCoinsW ++ mle (rawE T) c.r :: ((List.range nReads).map (fun j => mle (hashReadTab k T j) c.zh) ++
    match cols with
    | none => []
    | some (D, R) => [mle (colL D T) c.kappa, mle (colR R T) c.kappa])

/-- What the verifier checks of a proof over a table of `2^k` rows whose addresses have `nch` pairs of bits, its opening taken as true of
`T`. `cols` names the rows of the columns' check, if the circuit has one. -/
structure AcceptsH (k nch : Nat) (pub : Nat → Limbs) (cols : Option (Nat × Nat)) (T : Nat → E) (c : CoinsH E) (p : SentH E) : Prop where
  cells : scRun p.cells (fun _ => 6) [] zero c.z = some (mul (mle (eqTab c.tau) c.z) (z5 p.t))
  rows : scRun p.rows (fun _ => 4) [] zero c.r = some (mul (mle (eqTab c.rho) c.r)
    (mul (sub one p.raw) (rowForm c.beta (m64E c.beta) (p.rd 0) (p.rd 1) (p.rd 2) (p.rd 3) p.q p.kap p.sv p.cp p.cm p.v p.h)))
  reads : scRun p.reads (fun _ => 2) [] (combine c.mu ((List.range 12).map fun j => p.rd (j / 3) (j % 3))) c.s =
    some (combine c.mu ((List.range 12).map fun j => mul (p.w (j / 3)) (p.m (j % 3))))
  wires : scRun p.wires (fun _ => nch + 1) [] (combine c.nu ((List.range 4).map p.w)) c.r2 =
    some (mul (mle (eqTab c.r) c.r2) (combine c.nu ((List.range 4).map fun t => prodTo (p.e t) nch)))
  hash : scRun p.hash (hashDeg k) [] zero c.zh = some (mul (mle (eqTab c.tauh) c.zh) (hashForm c.lambda (hashPub k c.zh) p.hv))
  opened : combine c.gamma (valuesH nch pub cols c p) = combine c.gamma (truthsH k nch T cols c)

/-- What an accepted proof is of, of the rows: every row whose row-off cell is zero holds, and the public rows are the public values. -/
def WiredOn (k : Nat) (G : Nat → Gate) (pub : Nat → Limbs) (T : Nat → E) : Prop :=
  (∀ r, r < 2 ^ k → T (cellAt r 31 7) = zero → RowHolds (memWord T) (G r) r) ∧
  ∀ j, j < 16 → memValue (memWord T) (32 * (16 + j)) = valueOf (pub j)

end Checks

end Dsig.LastProof
