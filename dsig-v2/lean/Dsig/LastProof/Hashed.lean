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

## Terms and degrees

The summand is 116 terms (`hashSyms_length`), computed from `hashForm` over sums of products of named factors (`Sym`). A term has at
most seven tables and its degree in a variable is at most `hashDeg k`: six in a row's or a word's variable, five in a place's
(`hashTerms_deg`), since a kind's cell does not depend on the word or the place, nor a public table on the row. The sum-check is
`11 + k` rounds of total degree `6 k + 60` (`hashDeg_sum`).

## Theorems

* `hashTerms_sum`: the summand's sum over the indices is the extension of `hashDefectL T λ ∘ hCell k` at `τ'`.
* `hash_point`: a cell whose combined equations fail is hidden by at most `(11 + k) / |S|` of the `τ'` (`hCell_onto`: every cell
  has an index).
* `hash_sumcheck`: a false hashing check ends true on at most `(6 k + 60) / |S|` of the `zh`.
* `hashTerms_last`: the last value is `eq(τ', zh) · hashForm λ (hashPub k zh) (the reads at zh)`; `hashPub_eq`: a public table at `zh`
  is a sum over the 2,048 words and places; `hashRead_lt`: a read is of a cell of the table.
* `lambda_all_points`: where a cell has a false equation, every combination holds for at most one `λ`.
* `rowTermsR_sum`, `rowTermsR_last`, `rowsR_point`, `rowsR_sumcheck`, `beta_pointsR`: the rows' check with the row-off cell.
* `cols_point`, `cols_words`: the columns.
* `accepted_hashed`: where the checks pass, the table is of digits, its rows that are on hold, its public rows are the public
  values, every cell satisfies the hashing's two equations and the named columns are the rows exchanged; or one of fifteen counted cases.
* `hashed_of_accepted`: with the fixed cells a schedule's, every call of the schedule is then hashed (`Hashed`).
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


/-! ## The index: every cell once -/

theorem rev_lt : ∀ k x, rev k x < 2 ^ k
  | 0, _ => Nat.zero_lt_one
  | k + 1, x => by
    have ih := rev_lt k (x / 2)
    have h1 : 2 ^ k * (x % 2) ≤ 2 ^ k * 1 := Nat.mul_le_mul_left _ (by omega)
    show 2 ^ k * (x % 2) + rev k (x / 2) < 2 ^ (k + 1)
    rw [Nat.pow_succ]
    omega

/-- The reversal, by its top bit. -/
theorem rev_top : ∀ k x, rev (k + 1) x = 2 * rev k x + x / 2 ^ k % 2
  | 0, x => by
    show 2 ^ 0 * (x % 2) + 0 = 2 * 0 + x / 2 ^ 0 % 2
    rw [Nat.pow_zero, Nat.div_one]
    omega
  | k + 1, x => by
    show 2 ^ (k + 1) * (x % 2) + rev (k + 1) (x / 2) = 2 * (2 ^ k * (x % 2) + rev k (x / 2)) + x / 2 ^ (k + 1) % 2
    have e : 2 ^ (k + 1) * (x % 2) = 2 * (2 ^ k * (x % 2)) := by rw [Nat.pow_succ, Nat.mul_comm (2 ^ k) 2, Nat.mul_assoc]
    rw [rev_top k (x / 2), Nat.div_div_eq_div_mul, e, show 2 * 2 ^ k = 2 ^ (k + 1) by rw [Nat.pow_succ, Nat.mul_comm]]
    omega

theorem rev_rev : ∀ k x, rev k (rev k x) = x % 2 ^ k
  | 0, x => by
    show 0 = x % 2 ^ 0
    rw [Nat.pow_zero, Nat.mod_one]
  | k + 1, x => by
    show 2 ^ k * (rev (k + 1) x % 2) + rev k (rev (k + 1) x / 2) = x % 2 ^ (k + 1)
    rw [rev_top k x, show (2 * rev k x + x / 2 ^ k % 2) % 2 = x / 2 ^ k % 2 by omega,
      show (2 * rev k x + x / 2 ^ k % 2) / 2 = rev k x by omega, rev_rev k x, Nat.mod_pow_succ]
    omega

theorem hWord_lt (k y : Nat) : hWord k y < 32 := Nat.mod_lt _ (by decide)

theorem hPlace_lt (k y : Nat) : hPlace k y < 64 := Nat.mod_lt _ (by decide)

/-- The index of a cell. -/
theorem hCell_of (k r b u : Nat) (hr : r < 2 ^ k) (hb : b < 32) (hu : u < 64) :
    hCell k (rev k r + 2 ^ k * (b + 32 * u)) = cellAt r b u ∧ rev k r + 2 ^ k * (b + 32 * u) < 2 ^ (11 + k) := by
  have hlt := rev_lt k r
  have hdiv : (rev k r + 2 ^ k * (b + 32 * u)) / 2 ^ k = b + 32 * u := by
    rw [Nat.add_mul_div_left _ _ (Nat.two_pow_pos k), Nat.div_eq_of_lt hlt, Nat.zero_add]
  refine ⟨?_, ?_⟩
  · unfold hCell hRow hWord hPlace
    rw [hdiv, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt, rev_rev, Nat.mod_eq_of_lt hr, show (b + 32 * u) % 32 = b by omega,
      show (b + 32 * u) / 32 % 64 = u by omega]
  · have h1 : 2 ^ k * (b + 32 * u) ≤ 2 ^ k * 2047 := Nat.mul_le_mul_left _ (by omega)
    rw [Nat.pow_add, show (2 : Nat) ^ 11 = 2048 from rfl]
    omega

/-- Every cell has an index. -/
theorem hCell_onto (k x : Nat) (hx : x < 2 ^ (11 + k)) : ∃ y, y < 2 ^ (11 + k) ∧ hCell k y = x := by
  have hr : x / 2048 < 2 ^ k := by
    rw [Nat.pow_add, show (2 : Nat) ^ 11 = 2048 from rfl] at hx
    exact Nat.div_lt_of_lt_mul hx
  obtain ⟨h1, h2⟩ := hCell_of k (x / 2048) (x % 32) (x / 32 % 64) hr (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
  refine ⟨_, h2, ?_⟩
  rw [h1]
  unfold cellAt
  omega

/-- The cell a move reads beside the cell of an index. -/
theorem app_hCell (m : Move) (k y : Nat) :
    m.app (hCell k y) = cellAt (hRow k y - m.up) (m.word (hWord k y)) (m.place (hWord k y) (hPlace k y)) := by
  have hb := hWord_lt k y
  have hu := hPlace_lt k y
  unfold Move.app hCell cellAt
  rw [show (hWord k y + 32 * hPlace k y + 2048 * hRow k y) / 2048 = hRow k y by omega,
    show (hWord k y + 32 * hPlace k y + 2048 * hRow k y) % 32 = hWord k y by omega,
    show (hWord k y + 32 * hPlace k y + 2048 * hRow k y) / 32 % 64 = hPlace k y by omega]

/-! ## Which variables a table depends on -/

theorem div_flip (i K a b : Nat) (h : i < K) (hb : b < 2 ^ i) :
    (b + 2 ^ i * (2 * a)) / 2 ^ K = (b + 2 ^ i * (2 * a + 1)) / 2 ^ K := by
  obtain ⟨d, rfl⟩ : ∃ d, K = i + (d + 1) := ⟨K - i - 1, by omega⟩
  rw [Nat.pow_add, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ (Nat.two_pow_pos i),
    Nat.add_mul_div_left _ _ (Nat.two_pow_pos i), Nat.div_eq_of_lt hb, Nat.zero_add, Nat.zero_add, Nat.pow_succ,
    Nat.mul_comm (2 ^ d) 2, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, show 2 * a / 2 = a by omega,
    show (2 * a + 1) / 2 = a by omega]

theorem mod_flip (i K c b : Nat) (h : K ≤ i) : (b + 2 ^ i * c) % 2 ^ K = b % 2 ^ K := by
  obtain ⟨d, rfl⟩ : ∃ d, i = K + d := ⟨i - K, by omega⟩
  rw [Nat.pow_add, Nat.mul_assoc, Nat.add_mul_mod_self_left]

theorem mid_flip (i k c b : Nat) (h : k + 5 ≤ i) : (b + 2 ^ i * c) / 2 ^ k % 32 = b / 2 ^ k % 32 := by
  obtain ⟨d, rfl⟩ : ∃ d, i = k + (5 + d) := ⟨i - k - 5, by omega⟩
  rw [Nat.pow_add, Nat.pow_add, show (2 : Nat) ^ 5 = 32 from rfl, Nat.mul_assoc, Nat.add_mul_div_left _ _ (Nat.two_pow_pos k),
    Nat.mul_assoc, Nat.add_mul_mod_self_left]

/-- The row of an index does not depend on a variable past the row's. -/
theorem hRow_flip (k i a b : Nat) (h : k ≤ i) : hRow k (b + 2 ^ i * (2 * a)) = hRow k (b + 2 ^ i * (2 * a + 1)) := by
  unfold hRow
  rw [mod_flip i k _ b h, mod_flip i k _ b h]

/-- The word and the place of an index do not depend on a row's variable. -/
theorem hWord_flip_row (k i a b : Nat) (h : i < k) (hb : b < 2 ^ i) :
    hWord k (b + 2 ^ i * (2 * a)) = hWord k (b + 2 ^ i * (2 * a + 1)) := by
  unfold hWord
  rw [div_flip i k a b h hb]

/-- The word of an index does not depend on a place's variable. -/
theorem hWord_flip_place (k i a b : Nat) (h : k + 5 ≤ i) : hWord k (b + 2 ^ i * (2 * a)) = hWord k (b + 2 ^ i * (2 * a + 1)) := by
  unfold hWord
  rw [mid_flip i k _ b h, mid_flip i k _ b h]

/-- The place of an index does not depend on a row's or a word's variable. -/
theorem hPlace_flip (k i a b : Nat) (h : i < k + 5) (hb : b < 2 ^ i) :
    hPlace k (b + 2 ^ i * (2 * a)) = hPlace k (b + 2 ^ i * (2 * a + 1)) := by
  unfold hPlace
  rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, show 2 ^ k * 32 = 2 ^ (k + 5) by rw [Nat.pow_add], div_flip i (k + 5) a b h hb]

/-- A read flagged as not depending on the word does not. -/
theorem hashRead_wordFree (j : Nat) (h : (hashRead j).dw = false) (b b' u : Nat) :
    (hashRead j).word b = (hashRead j).word b' ∧ (hashRead j).place b u = (hashRead j).place b' u := by
  unfold hashRead at h
  split at h <;> first
    | exact absurd h (by decide)
    | exact ⟨rfl, rfl⟩

/-- A read flagged as not depending on the place does not. -/
theorem hashRead_placeFree (j : Nat) (h : (hashRead j).dp = false) (b u u' : Nat) :
    (hashRead j).place b u = (hashRead j).place b u' := by
  unfold hashRead at h
  split at h <;> first
    | exact absurd h (by decide)
    | rfl

/-- The first nine public tables do not depend on the place. -/
theorem pubAt_placeFree : ∀ (j b u u' : Nat), j < 9 → pubAt j b u = pubAt j b u'
  | 0, _, _, _, _ | 1, _, _, _, _ | 2, _, _, _, _ | 3, _, _, _, _ | 4, _, _, _, _ | 5, _, _, _, _ | 6, _, _, _, _ | 7, _, _, _, _
  | 8, _, _, _, _ => rfl
  | _ + 9, _, _, _, h => absurd h (by omega)



/-- **The flags are true**: a factor's table does not depend on a variable its flag says it does not. -/
theorem hfac_valid (k : Nat) (T : Nat → E) (τ : List E) (f : HF) : (hfac k T τ f).Valid := by
  intro i hi a b hb
  cases f with
  | eq =>
    have hi' : dep3 k (true, true, true) i = false := hi
    unfold dep3 at hi'
    split at hi'
    · cases hi'
    · split at hi' <;> cases hi'
  | pub j =>
    have hi' : dep3 k (false, true, decide (9 ≤ j)) i = false := hi
    show bitE (pubAt j (hWord k _) (hPlace k _)) = bitE (pubAt j (hWord k _) (hPlace k _))
    unfold dep3 at hi'
    by_cases h1 : i < k
    · rw [hWord_flip_row k i a b h1 hb, hPlace_flip k i a b (by omega) hb]
    · rw [ite_eq_right h1] at hi'
      by_cases h2 : i < k + 5
      · rw [ite_eq_left h2] at hi'
        cases hi'
      · rw [ite_eq_right h2] at hi'
        have hj : j < 9 := by simpa using hi'
        rw [hWord_flip_place k i a b (by omega), pubAt_placeFree j _ _ (hPlace k (b + 2 ^ i * (2 * a + 1))) hj]
  | rd j =>
    have hi' : dep3 k (true, (hashRead j).dw, (hashRead j).dp) i = false := hi
    show T ((hashRead j).app (hCell k _)) = T ((hashRead j).app (hCell k _))
    rw [app_hCell, app_hCell]
    unfold dep3 at hi'
    by_cases h1 : i < k
    · rw [ite_eq_left h1] at hi'
      cases hi'
    · rw [ite_eq_right h1] at hi'
      by_cases h2 : i < k + 5
      · rw [ite_eq_left h2] at hi'
        obtain ⟨e1, e2⟩ := hashRead_wordFree j hi' (hWord k (b + 2 ^ i * (2 * a))) (hWord k (b + 2 ^ i * (2 * a + 1)))
          (hPlace k (b + 2 ^ i * (2 * a)))
        rw [hRow_flip k i a b (by omega), e1, e2, hPlace_flip k i a b h2 hb]
      · rw [ite_eq_right h2] at hi'
        rw [hRow_flip k i a b (by omega), hWord_flip_place k i a b (by omega),
          hashRead_placeFree j hi' _ _ (hPlace k (b + 2 ^ i * (2 * a + 1)))]

/-! ## The sums of products are the form -/

/-- A product of factors, each evaluated by `φ`. -/
def prodF (φ : HF → E) : List HF → E
  | [] => one
  | f :: fs => mul (φ f) (prodF φ fs)

/-- A sum of products, each factor evaluated by `φ`. -/
def evL (φ : HF → E) : List (E × List HF) → E
  | [] => zero
  | t :: ts => add (mul t.1 (prodF φ t.2)) (evL φ ts)

def Sym.ev (φ : HF → E) (s : Sym E) : E := evL φ s.terms

theorem prodF_append (φ : HF → E) : ∀ a b : List HF, prodF φ (a ++ b) = mul (prodF φ a) (prodF φ b)
  | [], b => (one_mul _).symm
  | f :: a, b => by
    show mul (φ f) (prodF φ (a ++ b)) = mul (mul (φ f) (prodF φ a)) (prodF φ b)
    rw [prodF_append φ a b, mul_assoc]

theorem evL_ins (φ : HF → E) (c : E) (fs : List HF) : ∀ p, evL φ (Sym.ins c fs p) = add (evL φ p) (mul c (prodF φ fs))
  | [] => by
    show add (mul c (prodF φ fs)) zero = add zero (mul c (prodF φ fs))
    rw [add_zero, zero_add]
  | t :: ts => by
    by_cases h : t.2 = fs
    · show evL φ (if t.2 = fs then (add t.1 c, t.2) :: ts else t :: Sym.ins c fs ts) = _
      rw [ite_eq_left h]
      show add (mul (add t.1 c) (prodF φ t.2)) (evL φ ts) = add (add (mul t.1 (prodF φ t.2)) (evL φ ts)) (mul c (prodF φ fs))
      rw [h]
      field_alg
    · show evL φ (if t.2 = fs then (add t.1 c, t.2) :: ts else t :: Sym.ins c fs ts) = _
      rw [ite_eq_right h]
      show add (mul t.1 (prodF φ t.2)) (evL φ (Sym.ins c fs ts)) = add (add (mul t.1 (prodF φ t.2)) (evL φ ts)) (mul c (prodF φ fs))
      rw [evL_ins φ c fs ts, add_assoc]

theorem evL_addL (φ : HF → E) : ∀ q p : List (E × List HF), evL φ (Sym.addL p q) = add (evL φ p) (evL φ q)
  | [], p => (add_zero _).symm
  | t :: q, p => by
    show evL φ (Sym.addL (Sym.ins t.1 t.2 p) q) = add (evL φ p) (add (mul t.1 (prodF φ t.2)) (evL φ q))
    rw [evL_addL φ q, evL_ins, add_assoc]

theorem evL_negL (φ : HF → E) : ∀ p : List (E × List HF), evL φ (Sym.negL p) = neg (evL φ p)
  | [] => by
    show (zero : E) = neg zero
    field_alg
  | t :: p => by
    show add (mul (neg t.1) (prodF φ t.2)) (evL φ (Sym.negL p)) = neg (add (mul t.1 (prodF φ t.2)) (evL φ p))
    rw [evL_negL φ p]
    field_alg

theorem evL_mulRow (φ : HF → E) (c : E) (fs : List HF) : ∀ (q acc : List (E × List HF)),
    evL φ (q.foldl (fun acc' t' => Sym.ins (mul c t'.1) (fs ++ t'.2) acc') acc) = add (evL φ acc) (mul (mul c (prodF φ fs)) (evL φ q))
  | [], acc => by
    show evL φ acc = add (evL φ acc) (mul (mul c (prodF φ fs)) zero)
    rw [mul_zero, add_zero]
  | t :: q, acc => by
    rw [List.foldl_cons, evL_mulRow φ c fs q, evL_ins, prodF_append]
    show _ = add (evL φ acc) (mul (mul c (prodF φ fs)) (add (mul t.1 (prodF φ t.2)) (evL φ q)))
    field_alg

theorem evL_mulAcc (φ : HF → E) (q : List (E × List HF)) : ∀ (p acc : List (E × List HF)),
    evL φ (p.foldl (fun acc t => q.foldl (fun acc' t' => Sym.ins (mul t.1 t'.1) (t.2 ++ t'.2) acc') acc) acc) =
      add (evL φ acc) (mul (evL φ p) (evL φ q))
  | [], acc => by
    show evL φ acc = add (evL φ acc) (mul zero (evL φ q))
    rw [zero_mul, add_zero]
  | t :: p, acc => by
    rw [List.foldl_cons, evL_mulAcc φ q p, evL_mulRow]
    show _ = add (evL φ acc) (mul (add (mul t.1 (prodF φ t.2)) (evL φ p)) (evL φ q))
    field_alg

theorem ev_add (φ : HF → E) (a b : Sym E) : Sym.ev φ (add a b) = add (Sym.ev φ a) (Sym.ev φ b) := evL_addL φ _ _

theorem ev_mul (φ : HF → E) (a b : Sym E) : Sym.ev φ (mul a b) = mul (Sym.ev φ a) (Sym.ev φ b) := by
  show evL φ (Sym.mulL a.terms b.terms) = _
  unfold Sym.mulL
  rw [evL_mulAcc]
  exact zero_add _

theorem ev_neg (φ : HF → E) (a : Sym E) : Sym.ev φ (neg a) = neg (Sym.ev φ a) := evL_negL φ _

theorem ev_sub (φ : HF → E) (a b : Sym E) : Sym.ev φ (sub a b) = sub (Sym.ev φ a) (Sym.ev φ b) := by
  show evL φ (Sym.addL a.terms (Sym.negL b.terms)) = _
  rw [evL_addL, evL_negL, sub_eq_add_neg]
  rfl

theorem ev_zero (φ : HF → E) : Sym.ev φ (zero : Sym E) = zero := rfl

theorem ev_one (φ : HF → E) : Sym.ev φ (one : Sym E) = one := by
  show add (mul one one) zero = (one : E)
  rw [add_zero, mul_one]

theorem ev_const (φ : HF → E) (c : E) : Sym.ev φ (Sym.const c) = c := by
  show add (mul c one) zero = c
  rw [add_zero, mul_one]

theorem ev_atom (φ : HF → E) (f : HF) : Sym.ev φ (Sym.atom f : Sym E) = φ f := by
  show add (mul one (mul (φ f) one)) zero = φ f
  rw [add_zero, mul_one, one_mul]

theorem ev_natToRing (φ : HF → E) : ∀ n : Nat, Sym.ev φ (natToRing n : Sym E) = natToRing n
  | 0 => rfl
  | n + 1 => by
    show Sym.ev φ (add one (natToRing n)) = add one (natToRing n)
    rw [ev_add, ev_one, ev_natToRing φ n]

/-- **The sums of products are the form**: evaluated factor by factor, they are `eq` by `hashForm` of the evaluated factors. -/
theorem evL_hashSyms (φ : HF → E) (lam : E) :
    evL φ (hashSyms lam) = mul (φ HF.eq) (hashForm lam (fun j => φ (HF.pub j)) (fun j => φ (HF.rd j))) := by
  unfold hashSyms symForm
  rw [show ∀ s : Sym E, evL φ s.terms = Sym.ev φ s from fun _ => rfl, ev_mul, ev_atom]
  refine congrArg (mul (φ HF.eq)) ?_
  simp only [hashForm, hashFormA, hashFormB, theta0Form, sigma0Form, absorbForm, firstForm, thetaRowForm, sigmaForm, outForm, thetaForm,
    padForm, xorG, chiG, bitG, ev_add, ev_mul, ev_sub, ev_zero, ev_one, ev_const, ev_atom, ev_natToRing]

/-! ## The shape of the sums: which factors, whatever the coefficients -/

/-- A coefficient that is not kept. -/
inductive Blank where
  | mk
  deriving DecidableEq

instance : CommRingOps Blank := ⟨.mk, .mk, fun _ _ => .mk, fun _ _ => .mk, fun _ => .mk, fun _ _ => .mk⟩

/-- A sum of products without its coefficients. -/
def blankL (p : List (E × List HF)) : List (Blank × List HF) := p.map fun t => (Blank.mk, t.2)

def Sym.blank (s : Sym E) : Sym Blank := ⟨blankL s.terms⟩

theorem blank_ins (c : E) (fs : List HF) : ∀ p : List (E × List HF), blankL (Sym.ins c fs p) = Sym.ins Blank.mk fs (blankL p)
  | [] => rfl
  | t :: ts => by
    by_cases h : t.2 = fs
    · show blankL (if t.2 = fs then (add t.1 c, t.2) :: ts else t :: Sym.ins c fs ts) =
        if t.2 = fs then (Blank.mk, t.2) :: blankL ts else (Blank.mk, t.2) :: Sym.ins Blank.mk fs (blankL ts)
      rw [ite_eq_left h, ite_eq_left h]
      rfl
    · show blankL (if t.2 = fs then (add t.1 c, t.2) :: ts else t :: Sym.ins c fs ts) =
        if t.2 = fs then (Blank.mk, t.2) :: blankL ts else (Blank.mk, t.2) :: Sym.ins Blank.mk fs (blankL ts)
      rw [ite_eq_right h, ite_eq_right h]
      show (Blank.mk, t.2) :: blankL (Sym.ins c fs ts) = _
      rw [blank_ins c fs ts]

theorem blank_addL : ∀ q p : List (E × List HF), blankL (Sym.addL p q) = Sym.addL (blankL p) (blankL q)
  | [], _ => rfl
  | t :: q, p => by
    show blankL (Sym.addL (Sym.ins t.1 t.2 p) q) = Sym.addL (Sym.ins Blank.mk t.2 (blankL p)) (blankL q)
    rw [blank_addL q, blank_ins]

theorem blank_negL (p : List (E × List HF)) : blankL (Sym.negL p) = Sym.negL (blankL p) := by
  unfold blankL Sym.negL
  rw [List.map_map, List.map_map]
  rfl

theorem blank_mulRow (c : E) (fs : List HF) : ∀ (q acc : List (E × List HF)),
    blankL (q.foldl (fun acc' t' => Sym.ins (mul c t'.1) (fs ++ t'.2) acc') acc) =
      (blankL q).foldl (fun acc' t' => Sym.ins (mul Blank.mk t'.1) (fs ++ t'.2) acc') (blankL acc)
  | [], _ => rfl
  | t :: q, acc => by
    rw [List.foldl_cons, blank_mulRow c fs q, blank_ins]
    rfl

theorem blank_mulAcc (q : List (E × List HF)) : ∀ (p acc : List (E × List HF)),
    blankL (p.foldl (fun acc t => q.foldl (fun acc' t' => Sym.ins (mul t.1 t'.1) (t.2 ++ t'.2) acc') acc) acc) =
      (blankL p).foldl (fun acc t => (blankL q).foldl (fun acc' t' => Sym.ins (mul t.1 t'.1) (t.2 ++ t'.2) acc') acc) (blankL acc)
  | [], _ => rfl
  | t :: p, acc => by
    rw [List.foldl_cons, blank_mulAcc q p, blank_mulRow]
    rfl

theorem blank_add (a b : Sym E) : Sym.blank (add a b) = add (Sym.blank a) (Sym.blank b) :=
  congrArg Sym.mk (blank_addL _ _)

theorem blank_mul (a b : Sym E) : Sym.blank (mul a b) = mul (Sym.blank a) (Sym.blank b) :=
  congrArg Sym.mk (blank_mulAcc _ _ _)

theorem blank_sub (a b : Sym E) : Sym.blank (sub a b) = sub (Sym.blank a) (Sym.blank b) :=
  congrArg Sym.mk ((blank_addL _ _).trans (by rw [blank_negL]; rfl))

theorem blank_zero : Sym.blank (zero : Sym E) = zero := rfl
theorem blank_one : Sym.blank (one : Sym E) = one := rfl
theorem blank_const (c : E) : Sym.blank (Sym.const c) = Sym.const Blank.mk := rfl
theorem blank_atom (f : HF) : Sym.blank (Sym.atom f : Sym E) = Sym.atom f := rfl

theorem blank_natToRing : ∀ n : Nat, Sym.blank (natToRing n : Sym E) = natToRing n
  | 0 => rfl
  | n + 1 => by
    show Sym.blank (add one (natToRing n)) = add one (natToRing n)
    rw [blank_add, blank_one, blank_natToRing n]

/-- The factors of the terms do not depend on the coin. -/
theorem blank_hashSyms (lam : E) : blankL (hashSyms lam) = symForm Blank.mk := by
  unfold hashSyms symForm
  rw [show ∀ s : Sym E, blankL s.terms = (Sym.blank s).terms from fun _ => rfl]
  simp only [hashForm, hashFormA, hashFormB, theta0Form, sigma0Form, absorbForm, firstForm, thetaRowForm, sigmaForm, outForm, thetaForm,
    padForm, xorG, chiG, bitG, blank_add, blank_mul, blank_sub, blank_zero, blank_one, blank_const, blank_atom, blank_natToRing]

/-- How many of a term's factors depend on the row's variables, the word's, the place's. -/
def depCount (sel : Bool × Bool × Bool → Bool) (fs : List HF) : Nat := (fs.filter fun f => sel f.deps).length

/-- A term's degrees are within the check's. -/
def degOk (fs : List HF) : Bool :=
  decide (depCount (fun d => d.1) fs ≤ 6) && decide (depCount (fun d => d.2.1) fs ≤ 6) && decide (depCount (fun d => d.2.2) fs ≤ 5)

theorem symForm_degOk : (symForm Blank.mk).all (fun t => degOk t.2) = true := by decide +kernel

/-- The number of terms of the summand. -/
theorem symForm_length : (symForm Blank.mk).length = 116 := by decide +kernel

theorem hashSyms_degOk (lam : E) (t : E × List HF) (ht : t ∈ hashSyms lam) : degOk t.2 = true := by
  have hm : (Blank.mk, t.2) ∈ blankL (hashSyms lam) := List.mem_map.mpr ⟨t, ht, rfl⟩
  rw [blank_hashSyms] at hm
  exact List.all_eq_true.mp symForm_degOk _ hm

theorem hashSyms_length (lam : E) : (hashSyms lam).length = 116 := by
  rw [← symForm_length, ← blank_hashSyms lam]
  exact (List.length_map _).symm

/-! ## The terms -/

theorem prodWith_map (ψ : Factor E → E) (g : HF → Factor E) : ∀ fs : List HF, prodWith ψ (fs.map g) = prodF (fun f => ψ (g f)) fs
  | [] => rfl
  | f :: fs => by
    show mul (ψ (g f)) (prodWith ψ (fs.map g)) = mul (ψ (g f)) (prodF _ fs)
    rw [prodWith_map ψ g fs]

theorem evalWith_map (ψ : Factor E → E) (g : HF → Factor E) : ∀ l : List (E × List HF),
    evalWith ψ (l.map fun t => (t.1, t.2.map g)) = evL (fun f => ψ (g f)) l
  | [] => rfl
  | t :: l => by
    show add (mul t.1 (prodWith ψ (t.2.map g))) (evalWith ψ (l.map fun t => (t.1, t.2.map g))) = add (mul t.1 (prodF _ t.2)) (evL _ l)
    rw [prodWith_map, evalWith_map ψ g l]

/-- **The terms are the form**, factor by factor, for any evaluation `ψ` of the tables. -/
theorem hashTerms_eval (ψ : Factor E → E) (k : Nat) (T : Nat → E) (τ : List E) (lam : E) :
    evalWith ψ (hashTerms k T τ lam) =
      mul (ψ (hfac k T τ HF.eq)) (hashForm lam (fun j => ψ (hfac k T τ (HF.pub j))) (fun j => ψ (hfac k T τ (HF.rd j)))) := by
  unfold hashTerms
  rw [evalWith_map, evL_hashSyms]

theorem hashTerms_valid (k : Nat) (T : Nat → E) (τ : List E) (lam : E) : TermsValid (hashTerms k T τ lam) := by
  intro t ht f hf
  obtain ⟨t', _, rfl⟩ := List.mem_map.mp ht
  obtain ⟨f', _, rfl⟩ := List.mem_map.mp hf
  exact hfac_valid k T τ f'

theorem hfac_dep (k : Nat) (T : Nat → E) (τ : List E) (f : HF) : (hfac k T τ f).dep = dep3 k f.deps := by
  cases f <;> rfl

/-- **The degrees.** A term's factors that depend on a variable are at most `hashDeg k` of it. -/
theorem hashTerms_deg (k : Nat) (T : Nat → E) (τ : List E) (lam : E) :
    ∀ t, t ∈ hashTerms k T τ lam → ∀ i, termDeg t i ≤ hashDeg k i := by
  intro t ht i
  obtain ⟨t', ht', rfl⟩ := List.mem_map.mp ht
  have hok := hashSyms_degOk lam t' ht'
  simp only [degOk, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨h1, h2⟩, h3⟩ := hok
  show ((t'.2.map (hfac k T τ)).filter fun f => f.dep i).length ≤ hashDeg k i
  rw [List.filter_map, List.length_map]
  have hcongr : ∀ sel : Bool × Bool × Bool → Bool, (∀ d, dep3 k d i = sel d) →
      (t'.2.filter ((fun f : Factor E => f.dep i) ∘ hfac k T τ)).length = depCount sel t'.2 := by
    intro sel hsel
    unfold depCount
    congr 1
    apply List.filter_congr
    intro f _
    show (hfac k T τ f).dep i = sel f.deps
    rw [hfac_dep, hsel]
  unfold hashDeg
  by_cases hk : i < k
  · rw [hcongr (fun d => d.1) (fun d => by unfold dep3; rw [ite_eq_left hk]), ite_eq_left (by omega)]
    exact h1
  · by_cases hk5 : i < k + 5
    · rw [hcongr (fun d => d.2.1) (fun d => by unfold dep3; rw [ite_eq_right hk, ite_eq_left hk5]), ite_eq_left hk5]
      exact h2
    · rw [hcongr (fun d => d.2.2) (fun d => by unfold dep3; rw [ite_eq_right hk, ite_eq_right hk5]), ite_eq_right hk5]
      exact h3

/-! ## The form at a cell is the cell's equations -/

theorem chi_of_reads (T : Nat → E) (q l z : Nat) :
    chiG (T (srcCell q l z)) (T (srcCell q (chi1 l) z)) (T (srcCell q (chi2 l) z)) = chiAt T q l z := rfl

theorem theta_part (T : Nat → E) (r b u : Nat) (w v : Nat → E) (hw1 : w 1 = bitE (decide (5 ≤ b) && decide (b < 10)))
    (hv0 : v 0 = T (cellAt r b u)) (hv8 : v 8 = T (cellAt r ((b + 4) % 5) u))
    (hv9 : v 9 = T (cellAt r ((b + 1) % 5) ((u + 63) % 64))) :
    thetaForm w v = if b < 5 then zero else if b < 10 then thetaDefect T r b u else zero := by
  unfold thetaForm
  rw [hw1, hv0, hv8, hv9]
  by_cases h5 : b < 5
  · rw [ite_eq_left h5, show (decide (5 ≤ b) && decide (b < 10)) = false by simp; omega]
    exact zero_mul _
  · rw [ite_eq_right h5]
    by_cases h10 : b < 10
    · rw [ite_eq_left h10, show (decide (5 ≤ b) && decide (b < 10)) = true by simp; omega]
      exact one_mul _
    · rw [ite_eq_right h10, show (decide (5 ≤ b) && decide (b < 10)) = false by simp; omega]
      exact zero_mul _

theorem theta0_part (T : Nat → E) (r b u : Nat) (w v : Nat → E) (hw0 : w 0 = bitE (decide (b < 5)))
    (hw1 : w 1 = bitE (decide (5 ≤ b) && decide (b < 10))) (hv0 : v 0 = T (cellAt r b u)) (hv1 : v 1 = T (cellAt (r - 1) b u))
    (hv3 : v 3 = T (cellAt (r - 1) (b % 5 + 5 * 1) u)) (hv4 : v 4 = T (cellAt (r - 1) (b % 5 + 5 * 2) u))
    (hv5 : v 5 = T (cellAt (r - 1) (b % 5 + 5 * 3) u)) (hv6 : v 6 = T (cellAt (r - 1) (b % 5 + 5 * 4) u))
    (hv7 : v 7 = T (cellAt r (10 + b % 5) u)) (hv8 : v 8 = T (cellAt r ((b + 4) % 5) u))
    (hv9 : v 9 = T (cellAt r ((b + 1) % 5) ((u + 63) % 64))) : theta0Form w v = kindDefect T .theta0 r b u := by
  unfold theta0Form
  rw [theta_part T r b u w v hw1 hv0 hv8 hv9, hw0, hv0, hv1, hv3, hv4, hv5, hv6, hv7]
  show _ = if b < 5 then col0Defect T r b u else if b < 10 then thetaDefect T r b u else zero
  by_cases h5 : b < 5
  · rw [ite_eq_left h5, ite_eq_left h5, decide_eq_true h5, Nat.mod_eq_of_lt h5, add_zero]
    exact one_mul _
  · rw [ite_eq_right h5, ite_eq_right h5, decide_eq_false h5]
    show add (mul zero _) _ = _
    rw [zero_mul, zero_add]

theorem sigma0_part (T : Nat → E) (r b u : Nat) (w v : Nat → E) (hw4 : w 4 = bitE (decide (b < 25))) (hv0 : v 0 = T (cellAt r b u))
    (hv2 : v 2 = T (cellAt (r - 2) b u)) (hv10 : v 10 = T (cellAt (r - 1) (5 + b % 5) u)) :
    sigma0Form w v = kindDefect T .sigma0 r b u := by
  unfold sigma0Form
  rw [hw4, hv0, hv2, hv10]
  show _ = if b < 25 then sigma0Defect T r b u else zero
  by_cases h : b < 25
  · rw [ite_eq_left h, decide_eq_true h]
    exact one_mul _
  · rw [ite_eq_right h, decide_eq_false h]
    exact zero_mul _

theorem pad_part (T : Nat → E) (r b u : Nat) (w v : Nat → E) (hb : b < 17) (hw9 : w 9 = bitE (decide (b < 17) && decide (u < 8)))
    (hw10 : w 10 = bitE (decide (b = 16) && decide (u = 63))) (hv27 : v 27 = T (cellAt r 27 u)) (hv32 : v 32 = T (cellAt r 31 25))
    (hv33 : v 33 = T (cellAt r 31 (8 + b))) : padForm w v = padE T r b u := by
  unfold padForm padE
  rw [hw9, hw10, hv27, hv32, hv33, decide_eq_true hb, Bool.true_and]
  congr 1
  · by_cases h8 : u < 8
    · rw [ite_eq_left h8, decide_eq_true h8]
      exact one_mul _
    · rw [ite_eq_right h8, decide_eq_false h8]
      exact zero_mul _
  · by_cases h : b = 16 ∧ u = 63
    · rw [ite_eq_left h, decide_eq_true h.1, decide_eq_true h.2]
      exact one_mul _
    · rw [ite_eq_right h, show (decide (b = 16) && decide (u = 63)) = false by simpa using h]
      exact zero_mul _

theorem pad_part_off (b u : Nat) (w v : Nat → E) (hb : ¬ b < 17) (hw9 : w 9 = bitE (decide (b < 17) && decide (u < 8)))
    (hw10 : w 10 = bitE (decide (b = 16) && decide (u = 63))) : padForm w v = zero := by
  unfold padForm
  rw [hw9, hw10, decide_eq_false hb, Bool.false_and, show decide (b = 16) = false by simp; omega, Bool.false_and]
  show add (mul zero _) (mul zero _) = (zero : E)
  rw [zero_mul, zero_mul, add_zero]

theorem absorb_part (T : Nat → E) (r b u : Nat) (w v : Nat → E) (hw7 : w 7 = bitE (decide (b < 17)))
    (hw8 : w 8 = bitE (decide (17 ≤ b) && decide (b < 25))) (hw9 : w 9 = bitE (decide (b < 17) && decide (u < 8)))
    (hw10 : w 10 = bitE (decide (b = 16) && decide (u = 63))) (hv0 : v 0 = T (cellAt r b u)) (hv1 : v 1 = T (cellAt (r - 1) b u))
    (hv2 : v 2 = T (cellAt (r - 2) b u)) (hv27 : v 27 = T (cellAt r 27 u)) (hv32 : v 32 = T (cellAt r 31 25))
    (hv33 : v 33 = T (cellAt r 31 (8 + b))) (hv34 : v 34 = T (cellAt r 31 (32 + b))) :
    absorbForm w v = kindDefect T .absorb r b u := by
  unfold absorbForm
  show _ = if b < 17 then xorDefect T r b u else if b < 25 then keepDefect T r b u else zero
  by_cases h17 : b < 17
  · rw [pad_part T r b u w v h17 hw9 hw10 hv27 hv32 hv33, hw7, hw8, hv0, hv1, hv2, hv34, ite_eq_left h17, decide_eq_true h17,
      show (decide (17 ≤ b) && decide (b < 25)) = false by simp; omega]
    unfold xorDefect blockE msE
    simp only [bitE_true, bitE_false]
    field_alg
  · rw [pad_part_off b u w v h17 hw9 hw10, hw7, hw8, hv0, hv2, ite_eq_right h17, decide_eq_false h17]
    by_cases h25 : b < 25
    · rw [ite_eq_left h25, show (decide (17 ≤ b) && decide (b < 25)) = true by simp; omega]
      unfold keepDefect
      simp only [bitE_true, bitE_false]
      field_alg
    · rw [ite_eq_right h25, show (decide (17 ≤ b) && decide (b < 25)) = false by simp; omega]
      simp only [bitE_false]
      field_alg

theorem first_part (T : Nat → E) (r b u : Nat) (w v : Nat → E) (hw7 : w 7 = bitE (decide (b < 17)))
    (hw8 : w 8 = bitE (decide (17 ≤ b) && decide (b < 25))) (hw9 : w 9 = bitE (decide (b < 17) && decide (u < 8)))
    (hw10 : w 10 = bitE (decide (b = 16) && decide (u = 63))) (hv0 : v 0 = T (cellAt r b u)) (hv27 : v 27 = T (cellAt r 27 u))
    (hv32 : v 32 = T (cellAt r 31 25)) (hv33 : v 33 = T (cellAt r 31 (8 + b))) (hv34 : v 34 = T (cellAt r 31 (32 + b))) :
    firstForm w v = kindDefect T .first r b u := by
  unfold firstForm
  show _ = if b < 17 then padDefect T r b u else if b < 25 then T (cellAt r b u) else zero
  by_cases h17 : b < 17
  · rw [pad_part T r b u w v h17 hw9 hw10 hv27 hv32 hv33, hw7, hw8, hv0, hv34, ite_eq_left h17, decide_eq_true h17,
      show (decide (17 ≤ b) && decide (b < 25)) = false by simp; omega]
    unfold padDefect msE
    simp only [bitE_true, bitE_false]
    field_alg
  · rw [pad_part_off b u w v h17 hw9 hw10, hw7, hw8, hv0, ite_eq_right h17, decide_eq_false h17]
    by_cases h25 : b < 25
    · rw [ite_eq_left h25, show (decide (17 ≤ b) && decide (b < 25)) = true by simp; omega]
      simp only [bitE_true, bitE_false]
      field_alg
    · rw [ite_eq_right h25, show (decide (17 ≤ b) && decide (b < 25)) = false by simp; omega]
      simp only [bitE_false]
      field_alg

theorem sigma_part (T : Nat → E) (r b u : Nat) (w v : Nat → E) (hw2 : w 2 = bitE (decide (b = 0)))
    (hw5 : w 5 = bitE (decide (1 ≤ b) && decide (b < 25))) (hv0 : v 0 = T (cellAt r b u))
    (hv10 : v 10 = T (cellAt (r - 1) (5 + b % 5) u)) (hv28 : v 28 = T (srcCell (r - 2) (b % 25) u))
    (hv29 : v 29 = T (srcCell (r - 2) (chi1 (b % 25)) u)) (hv30 : v 30 = T (srcCell (r - 2) (chi2 (b % 25)) u))
    (hv31 : v 31 = T (cellAt (r - 1) 25 u)) : sigmaForm w v = kindDefect T .sigma r b u := by
  unfold sigmaForm
  rw [hw2, hw5, hv0, hv10, hv28, hv29, hv30, hv31, chi_of_reads]
  show _ = if b < 25 then sigmaDefect T r b u else zero
  unfold sigmaDefect
  by_cases h0 : b = 0
  · subst h0
    rw [ite_eq_left (show 0 < 25 by decide), ite_eq_left rfl, decide_eq_true rfl, show (decide (1 ≤ 0) && decide (0 < 25)) = false from rfl]
    show add (mul zero _) (mul one (sub _ (xorE _ _))) = _
    rw [zero_mul, zero_add, one_mul]
  · by_cases h25 : b < 25
    · rw [ite_eq_left h25, ite_eq_right h0, decide_eq_false h0, show (decide (1 ≤ b) && decide (b < 25)) = true by simp; omega,
        Nat.mod_eq_of_lt h25]
      show add (mul one (sub _ (xorE _ _))) (mul zero _) = _
      rw [zero_mul, add_zero, one_mul]
    · rw [ite_eq_right h25, decide_eq_false h0, show (decide (1 ≤ b) && decide (b < 25)) = false by simp; omega]
      show add (mul zero _) (mul zero _) = (zero : E)
      rw [zero_mul, zero_mul, add_zero]

theorem out_part (T : Nat → E) (r b u : Nat) (w v : Nat → E) (hw2 : w 2 = bitE (decide (b = 0)))
    (hw5 : w 5 = bitE (decide (1 ≤ b) && decide (b < 25))) (hv0 : v 0 = T (cellAt r b u))
    (hv11 : v 11 = T (srcCell (r - 1) (b % 25) u)) (hv12 : v 12 = T (srcCell (r - 1) (chi1 (b % 25)) u))
    (hv13 : v 13 = T (srcCell (r - 1) (chi2 (b % 25)) u)) (hv27 : v 27 = T (cellAt r 27 u)) :
    outForm w v = kindDefect T .out r b u := by
  unfold outForm
  rw [hw2, hw5, hv0, hv11, hv12, hv13, hv27, chi_of_reads]
  show _ = if b < 25 then outDefect T r b u else zero
  unfold outDefect
  by_cases h0 : b = 0
  · subst h0
    rw [ite_eq_left (show 0 < 25 by decide), ite_eq_left rfl, decide_eq_true rfl, show (decide (1 ≤ 0) && decide (0 < 25)) = false from rfl]
    show add (mul zero _) (mul one (sub _ (xorE _ _))) = _
    rw [zero_mul, zero_add, one_mul]
  · by_cases h25 : b < 25
    · rw [ite_eq_left h25, ite_eq_right h0, decide_eq_false h0, show (decide (1 ≤ b) && decide (b < 25)) = true by simp; omega,
        Nat.mod_eq_of_lt h25]
      show add (mul one (sub _ (chiAt T (r - 1) b u))) (mul zero _) = _
      rw [zero_mul, add_zero, one_mul]
    · rw [ite_eq_right h25, decide_eq_false h0, show (decide (1 ≤ b) && decide (b < 25)) = false by simp; omega]
      show add (mul zero _) (mul zero _) = (zero : E)
      rw [zero_mul, zero_mul, add_zero]

theorem sumTo_five (f : Nat → E) : sumTo f 5 = add (add (add (add (add zero (f 0)) (f 1)) (f 2)) (f 3)) (f 4) := rfl

theorem thetaRow_part (T : Nat → E) (r b u : Nat) (w v : Nat → E) (hw0 : w 0 = bitE (decide (b < 5)))
    (hw1 : w 1 = bitE (decide (5 ≤ b) && decide (b < 10))) (hw2 : w 2 = bitE (decide (b = 0)))
    (hw3 : w 3 = bitE (decide (1 ≤ b) && decide (b < 5))) (hw6 : w 6 = bitE (decide (b = 25))) (hv0 : v 0 = T (cellAt r b u))
    (hv7 : v 7 = T (cellAt r (10 + b % 5) u)) (hv8 : v 8 = T (cellAt r ((b + 4) % 5) u))
    (hv9 : v 9 = T (cellAt r ((b + 1) % 5) ((u + 63) % 64)))
    (hv11 : v 11 = T (srcCell (r - 1) (b % 25) u)) (hv12 : v 12 = T (srcCell (r - 1) (chi1 (b % 25)) u))
    (hv13 : v 13 = T (srcCell (r - 1) (chi2 (b % 25)) u))
    (hv14 : v 14 = T (srcCell (r - 1) (b % 5 + 5 * 1) u)) (hv15 : v 15 = T (srcCell (r - 1) (chi1 (b % 5 + 5 * 1)) u))
    (hv16 : v 16 = T (srcCell (r - 1) (chi2 (b % 5 + 5 * 1)) u))
    (hv17 : v 17 = T (srcCell (r - 1) (b % 5 + 5 * 2) u)) (hv18 : v 18 = T (srcCell (r - 1) (chi1 (b % 5 + 5 * 2)) u))
    (hv19 : v 19 = T (srcCell (r - 1) (chi2 (b % 5 + 5 * 2)) u))
    (hv20 : v 20 = T (srcCell (r - 1) (b % 5 + 5 * 3) u)) (hv21 : v 21 = T (srcCell (r - 1) (chi1 (b % 5 + 5 * 3)) u))
    (hv22 : v 22 = T (srcCell (r - 1) (chi2 (b % 5 + 5 * 3)) u))
    (hv23 : v 23 = T (srcCell (r - 1) (b % 5 + 5 * 4) u)) (hv24 : v 24 = T (srcCell (r - 1) (chi1 (b % 5 + 5 * 4)) u))
    (hv25 : v 25 = T (srcCell (r - 1) (chi2 (b % 5 + 5 * 4)) u))
    (hv26 : v 26 = T (cellAt r 25 u)) (hv27 : v 27 = T (cellAt r 27 u)) : thetaRowForm w v = kindDefect T .theta r b u := by
  unfold thetaRowForm
  rw [theta_part T r b u w v hw1 hv0 hv8 hv9, hw0, hw2, hw3, hw6, hv0, hv7, hv11, hv12, hv13, hv14, hv15, hv16, hv17, hv18, hv19, hv20,
    hv21, hv22, hv23, hv24, hv25, hv26, hv27, chi_of_reads, chi_of_reads, chi_of_reads, chi_of_reads, chi_of_reads]
  show _ = if b < 5 then colDefect T r b u else if b < 10 then thetaDefect T r b u else if b = 25 then iotaDefect T r u else zero
  by_cases h5 : b < 5
  · rw [ite_eq_left h5, ite_eq_left h5, decide_eq_true h5, show decide (b = 25) = false by simp; omega, Nat.mod_eq_of_lt h5,
      Nat.mod_eq_of_lt (show b < 25 by omega)]
    unfold colDefect
    rw [sumTo_five]
    unfold inAt
    rw [ite_eq_right (show ¬ b + 5 * 1 = 0 by omega), ite_eq_right (show ¬ b + 5 * 2 = 0 by omega),
      ite_eq_right (show ¬ b + 5 * 3 = 0 by omega), ite_eq_right (show ¬ b + 5 * 4 = 0 by omega), show b + 5 * 0 = b from rfl]
    by_cases h0 : b = 0
    · rw [ite_eq_left h0, decide_eq_true h0, show (decide (1 ≤ b) && true) = false by simp; omega]
      simp only [bitE_true, bitE_false]
      field_alg
    · rw [ite_eq_right h0, decide_eq_false h0, show (decide (1 ≤ b) && true) = true by simp; omega]
      simp only [bitE_true, bitE_false]
      field_alg
  · rw [ite_eq_right h5, ite_eq_right h5, decide_eq_false h5, show decide (b = 0) = false by simp; omega,
      Bool.and_false]
    by_cases h10 : b < 10
    · rw [ite_eq_left h10, ite_eq_left h10, show decide (b = 25) = false by simp; omega]
      simp only [bitE_false]
      field_alg
    · rw [ite_eq_right h10, ite_eq_right h10]
      by_cases h25 : b = 25
      · subst h25
        rw [ite_eq_left rfl, decide_eq_true rfl]
        unfold iotaDefect
        show add (add (sub (sub (sub (mul zero _) (mul zero _)) (mul zero _)) (mul zero _)) zero)
          (mul one (sub (T (cellAt r 25 u)) (xorE (chiAt T (r - 1) 0 u) (T (cellAt r 27 u))))) = _
        field_alg
      · rw [ite_eq_right h25, decide_eq_false h25]
        simp only [bitE_false]
        field_alg

theorem bits_part (T : Nat → E) (r b u : Nat) (w v : Nat → E) (hw0 : w 0 = bitE (decide (b < 5))) (hw4 : w 4 = bitE (decide (b < 25)))
    (hv0 : v 0 = T (cellAt r b u)) (hv35 : v 35 = selE T r .theta0) (hv37 : v 37 = selE T r .absorb)
    (hv38 : v 38 = selE T r .first) (hv39 : v 39 = selE T r .theta) : hashFormB w v = rowBitH T r b u := by
  unfold hashFormB rowBitH
  rw [hw0, hw4, hv0, hv35, hv37, hv38, hv39]
  show add (mul _ (mul _ (bitDefect (T (cellAt r b u))))) (mul _ (mul _ (bitDefect (T (cellAt r b u))))) = _
  by_cases h5 : b < 5
  · rw [ite_eq_left h5, ite_eq_left (show b < 25 by omega), decide_eq_true h5, decide_eq_true (show b < 25 by omega)]
    simp only [bitE_true]
    field_alg
  · rw [ite_eq_right h5, decide_eq_false h5]
    by_cases h25 : b < 25
    · rw [ite_eq_left h25, decide_eq_true h25]
      simp only [bitE_true, bitE_false]
      field_alg
    · rw [ite_eq_right h25, decide_eq_false h25]
      simp only [bitE_false]
      field_alg

/-- The public tables at a word and a place. -/
def pubsAt (b u : Nat) (j : Nat) : E := bitE (pubAt j b u)

/-- The reads beside a cell. -/
def readsAt (T : Nat → E) (r b u : Nat) (j : Nat) : E :=
  T (cellAt (r - (hashRead j).up) ((hashRead j).word b) ((hashRead j).place b u))

/-- **The form at a cell** is the cell's two equations, combined. -/
theorem hashForm_cell (T : Nat → E) (lam : E) (r b u : Nat) :
    hashForm lam (pubsAt b u) (readsAt T r b u) = add (rowDefectH T r b u) (mul lam (rowBitH T r b u)) := by
  unfold hashForm hashFormA rowDefectH
  rw [theta0_part T r b u (pubsAt b u) (readsAt T r b u) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl,
    sigma0_part T r b u (pubsAt b u) (readsAt T r b u) rfl rfl rfl rfl,
    absorb_part T r b u (pubsAt b u) (readsAt T r b u) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl,
    first_part T r b u (pubsAt b u) (readsAt T r b u) rfl rfl rfl rfl rfl rfl rfl rfl rfl,
    thetaRow_part T r b u (pubsAt b u) (readsAt T r b u) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      rfl rfl rfl rfl rfl rfl,
    sigma_part T r b u (pubsAt b u) (readsAt T r b u) rfl rfl rfl rfl rfl rfl rfl rfl,
    out_part T r b u (pubsAt b u) (readsAt T r b u) rfl rfl rfl rfl rfl rfl rfl,
    bits_part T r b u (pubsAt b u) (readsAt T r b u) rfl rfl rfl rfl rfl rfl rfl]
  rfl

/-- The form of the public tables and the reads at an index is the two equations of the index's cell. -/
theorem hashForm_point (k : Nat) (T : Nat → E) (lam : E) (y : Nat) :
    hashForm lam (fun j => hashPubTab k j y) (fun j => hashReadTab k T j y) = hashDefectL T lam (hCell k y) := by
  have hr : (fun j => hashReadTab k T j y) = readsAt T (hRow k y) (hWord k y) (hPlace k y) := funext fun j => by
    unfold hashReadTab readsAt
    rw [app_hCell]
  rw [hr]
  show hashForm lam (pubsAt (hWord k y) (hPlace k y)) _ = _
  rw [hashForm_cell]
  unfold hashDefectL hCell
  rw [hashDefect_cell T _ _ _ (hWord_lt k y) (hPlace_lt k y), hashBit_cell T _ _ _ (hWord_lt k y) (hPlace_lt k y)]

/-! ## The hashing's check: the sum, the last value, the counts -/

/-- **The sum** of the summand over the indices is the combined equations' extension at `τ`. -/
theorem hashTerms_sum (k : Nat) (T : Nat → E) (τ : List E) (lam : E) (hτ : τ.length = 11 + k) :
    cubeSum (hashTerms k T τ lam) (11 + k) = mle (fun y => hashDefectL T lam (hCell k y)) τ := by
  rw [← sum_eq_mul_eq_mle, hτ]
  unfold cubeSum
  apply sumTo_congr
  intro y _
  rw [evalTerms_eq, hashTerms_eval]
  show mul (eqTab τ y) (hashForm lam (fun j => hashPubTab k j y) (fun j => hashReadTab k T j y)) = _
  rw [hashForm_point]

/-- **The last value**: `eq` at the point by `hashForm` of the public tables and the reads at the point. -/
theorem hashTerms_last (k : Nat) (T : Nat → E) (τ : List E) (lam : E) (zh : List E) :
    evalMle (hashTerms k T τ lam) zh =
      mul (mle (eqTab τ) zh) (hashForm lam (hashPub k zh) (fun j => mle (hashReadTab k T j) zh)) := by
  rw [evalMle_eq, hashTerms_eval]
  rfl

/-- **The hashing's point.** A cell whose combined equations fail is hidden by at most `(11 + k) / |S|` of the points `τ`. -/
theorem hash_point (S : List E) (hS : S.Nodup) (T : Nat → E) (k : Nat) (lam : E)
    (hbad : ∃ x, x < 2 ^ (11 + k) ∧ hashDefectL T lam x ≠ zero) :
    ((tuples S (11 + k)).filter fun τ => decide (mle (fun y => hashDefectL T lam (hCell k y)) τ = zero)).length * S.length
      ≤ (11 + k) * S.length ^ (11 + k) := by
  obtain ⟨x, hx, hne⟩ := hbad
  obtain ⟨y, hy, rfl⟩ := hCell_onto k x hx
  exact mle_zero_count S hS _ _ ⟨y, hy, hne⟩

/-- **The hashing's sum-check.** At a point that does not hide the fault, the rounds and the last check pass on at most
`(6 (k + 5) + 30) / |S|` of the challenges, whatever the prover sends. -/
theorem hash_sumcheck (S : List E) (hS : S.Nodup) (T : Nat → E) (k : Nat) (τ : List E) (lam : E) (hτ : τ.length = 11 + k)
    (hne : mle (fun y => hashDefectL T lam (hCell k y)) τ ≠ zero) (P : List E → UniPoly E) :
    ((tuples S (11 + k)).filter fun zs => decide
        (scRun P (hashDeg k) [] zero zs = some (evalMle (hashTerms k T τ lam) zs))).length * S.length
      ≤ degSum (hashDeg k) 0 (11 + k) * S.length ^ (11 + k) := by
  refine sumcheck_sound_terms S hS (11 + k) (hashTerms k T τ lam) (hashTerms_valid k T τ lam) (hashDeg k)
    (hashTerms_deg k T τ lam) P zero ?_
  rw [hashTerms_sum k T τ lam hτ]
  exact fun h => hne h.symm

/-- A read stays in its row's words and places. -/
theorem hashRead_range (j b u : Nat) (hb : b < 32) (hu : u < 64) : (hashRead j).word b < 32 ∧ (hashRead j).place b u < 64 := by
  have hp : ∀ l, piSrc l < 32 := fun l => Nat.lt_of_lt_of_le (piSrc_lt l) (by omega)
  unfold hashRead
  split <;> refine ⟨?_, ?_⟩ <;> (try dsimp only [chiMove, fixMove]) <;> first
    | exact hp _
    | exact rhoSrc_lt _ _
    | omega

/-- **A read is of the table**: the cell a move reads beside a cell of the table is a cell of the table, in the same row or above. -/
theorem hashRead_lt (j k x : Nat) (hx : x < 2 ^ (11 + k)) : (hashRead j).app x < 2 ^ (11 + k) := by
  have hr : x / 2048 < 2 ^ k := by
    rw [Nat.pow_add, show (2 : Nat) ^ 11 = 2048 from rfl] at hx
    exact Nat.div_lt_of_lt_mul hx
  obtain ⟨h1, h2⟩ := hashRead_range j (x % 32) (x / 32 % 64) (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
  exact cellAt_lt (Nat.lt_of_le_of_lt (Nat.sub_le _ _) hr) h1 h2

/-- A table that does not depend on its first `k` variables, at a point: the table of the rest at the rest of the point. -/
theorem mle_high (g : Nat → E) : ∀ (k : Nat) (zs : List E), k ≤ zs.length → mle (fun y => g (y / 2 ^ k)) zs = mle g (zs.drop k)
  | 0, zs, _ => by
    show mle (fun y => g (y / 2 ^ 0)) zs = mle g zs
    simp only [Nat.pow_zero, Nat.div_one]
  | k + 1, [], h => absurd h (by simp)
  | k + 1, z :: zs, h => by
    have hf : foldLow (fun y => g (y / 2 ^ (k + 1))) z = fun y => g (y / 2 ^ k) := by
      funext j
      show add (g (2 * j / 2 ^ (k + 1))) (mul z (sub (g ((2 * j + 1) / 2 ^ (k + 1))) (g (2 * j / 2 ^ (k + 1))))) = g (j / 2 ^ k)
      rw [show (2 * j + 1) / 2 ^ (k + 1) = j / 2 ^ k by
          rw [Nat.pow_succ, Nat.mul_comm (2 ^ k) 2, ← Nat.div_div_eq_div_mul, show (2 * j + 1) / 2 = j by omega],
        show 2 * j / 2 ^ (k + 1) = j / 2 ^ k by
          rw [Nat.pow_succ, Nat.mul_comm (2 ^ k) 2, ← Nat.div_div_eq_div_mul, show 2 * j / 2 = j by omega],
        sub_self, mul_zero, add_zero]
    show mle (foldLow (fun y => g (y / 2 ^ (k + 1))) z) zs = mle g (zs.drop k)
    rw [hf]
    exact mle_high g k zs (by simpa using h)

/-- **A public table at the check's point** is a sum over the 32 words and 64 places: the table of the word and the place at the
point's last eleven coordinates. -/
theorem hashPub_eq (k : Nat) (zh : List E) (j : Nat) (hz : k ≤ zh.length) :
    hashPub k zh j = mle (fun m => bitE (pubAt j (m % 32) (m / 32 % 64))) (zh.drop k) :=
  mle_high (fun m => bitE (pubAt j (m % 32) (m / 32 % 64))) k zh hz

/-- The hashing's sum-check, by rounds: six a round for the row's and the word's variables, five for the place's six. -/
theorem hashDeg_sum (k : Nat) : degSum (hashDeg k) 0 (11 + k) = 6 * k + 60 := by
  have key : ∀ n s, degSum (hashDeg k) s n = 6 * (min (s + n) (k + 5) - min s (k + 5)) + 5 * (s + n - max s (k + 5)) := by
    intro n
    induction n with
    | zero =>
      intro s
      show 0 = _
      omega
    | succ n ih =>
      intro s
      show hashDeg k s + degSum (hashDeg k) (s + 1) n = _
      rw [ih (s + 1)]
      unfold hashDeg
      split <;> omega
  rw [key]
  omega

/-! ## The rows' check with the row-off cell -/

theorem evalWith_negT (φ : Factor E → E) : ∀ ts : List (Term E), evalWith φ (negT ts) = neg (evalWith φ ts)
  | [] => by
    show (zero : E) = neg zero
    field_alg
  | t :: ts => by
    show add (mul (neg t.1) (prodWith φ t.2)) (evalWith φ (negT ts)) = neg (add (mul t.1 (prodWith φ t.2)) (evalWith φ ts))
    rw [evalWith_negT φ ts]
    field_alg

/-- The terms of the rows' check, their tables read by `φ`: `eq` by `1 - raw` by the row's equation. -/
theorem rowTermsR_eval (φ : Factor E → E) (T : Nat → E) (G : Nat → Gate) (β : E) (ρ : List E) :
    evalWith φ (rowTermsR T G β ρ) = mul (φ (.full (eqTab ρ))) (mul (sub one (φ (.full (rawE T))))
      (rowForm β (m64E β) (fun i => φ (.full (rd T G β 0 i))) (fun i => φ (.full (rd T G β 1 i))) (fun i => φ (.full (rd T G β 2 i)))
        (fun i => φ (.full (rd T G β 3 i))) (φ (.full (quotE T β))) (φ (.full (kapE T β))) (φ (.full (svE T))) (φ (.full (cpE T)))
        (φ (.full (cmE T))) (φ (.full (valE T β))) (φ (.full (carriesE T β))))) := by
  unfold rowTermsR
  rw [evalWith_append, evalWith_negT, evalWith_mulF]
  unfold rowTermsW
  rw [rowTermsOf_eval]
  field_alg

theorem rowTermsR_sum (T : Nat → E) (G : Nat → Gate) (β : E) (ρ : List E) :
    cubeSum (rowTermsR T G β ρ) ρ.length = mle (rowDefectR T G β) ρ := by
  rw [← sum_eq_mul_eq_mle]
  unfold cubeSum
  apply sumTo_congr
  intro x _
  rw [evalTerms_eq, rowTermsR_eval]
  rfl

theorem rowTermsR_last (T : Nat → E) (G : Nat → Gate) (β : E) (ρ r : List E) :
    evalMle (rowTermsR T G β ρ) r = mul (mle (eqTab ρ) r) (mul (sub one (mle (rawE T) r))
      (rowForm β (m64E β) (fun i => mle (rd T G β 0 i) r) (fun i => mle (rd T G β 1 i) r) (fun i => mle (rd T G β 2 i) r)
        (fun i => mle (rd T G β 3 i) r) (mle (quotE T β) r) (mle (kapE T β) r) (mle (svE T) r) (mle (cpE T) r) (mle (cmE T) r)
        (mle (valE T β) r) (mle (carriesE T β) r))) := by
  rw [evalMle_eq, rowTermsR_eval]
  rfl

/-- **Rows, the point.** Where some row that is on fails its equation at `β`, at most `k / |S|` of the points `ρ` hide it. -/
theorem rowsR_point (S : List E) (hS : S.Nodup) (T : Nat → E) (G : Nat → Gate) (k : Nat) (β : E)
    (hbad : ∃ r, r < 2 ^ k ∧ rowDefectR T G β r ≠ zero) :
    ((tuples S k).filter fun ρ => decide (mle (rowDefectR T G β) ρ = zero)).length * S.length ≤ k * S.length ^ k :=
  mle_zero_count S hS _ _ hbad

theorem rowTermsW_full (T : Nat → E) (G : Nat → Gate) (β : E) (ρ : List E) :
    ∀ t ∈ rowTermsW T G β ρ, (∀ f ∈ t.2, ∃ g, f = Factor.full g) ∧ t.2.length ≤ 3 := by
  simp only [rowTermsW, rowTermsOf, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true, List.length_cons,
    List.length_nil]
  repeat' apply And.intro
  all_goals first
    | exact ⟨_, rfl⟩
    | omega

theorem rowTermsR_full (T : Nat → E) (G : Nat → Gate) (β : E) (ρ : List E) :
    ∀ t ∈ rowTermsR T G β ρ, (∀ f ∈ t.2, ∃ g, f = Factor.full g) ∧ t.2.length ≤ 4 := by
  intro t ht
  rcases List.mem_append.mp ht with h | h
  · exact ⟨(rowTermsW_full T G β ρ t h).1, Nat.le_trans (rowTermsW_full T G β ρ t h).2 (by omega)⟩
  · obtain ⟨t1, ht1, rfl⟩ := List.mem_map.mp h
    obtain ⟨t0, ht0, rfl⟩ := List.mem_map.mp ht1
    refine ⟨fun f hf => ?_, Nat.succ_le_succ (rowTermsW_full T G β ρ t0 ht0).2⟩
    rcases List.mem_cons.mp hf with rfl | hf
    · exact ⟨_, rfl⟩
    · exact (rowTermsW_full T G β ρ t0 ht0).1 f hf

/-- **Rows, the sum-check**: at most `4 k / |S|`. -/
theorem rowsR_sumcheck (S : List E) (hS : S.Nodup) (T : Nat → E) (G : Nat → Gate) (β : E) (ρ : List E)
    (hρ : mle (rowDefectR T G β) ρ ≠ zero) (P : List E → UniPoly E) :
    ((tuples S ρ.length).filter fun rs => decide
        (scRun P (fun _ => 4) [] zero rs = some (evalMle (rowTermsR T G β ρ) rs))).length * S.length
      ≤ degSum (fun _ => 4) 0 ρ.length * S.length ^ ρ.length := by
  refine sumcheck_sound_terms S hS ρ.length (rowTermsR T G β ρ) ?_ (fun _ => 4) ?_ P zero ?_
  · exact termsValid_of_full _ fun t ht => (rowTermsR_full T G β ρ t ht).1
  · exact fun t ht i => Nat.le_trans (termDeg_le_length t i) (rowTermsR_full T G β ρ t ht).2
  · rw [rowTermsR_sum]
    exact fun h => hρ h.symm

/-- **The point `β`**, with rows that are off. Where the digits of `T` are not what `WiredOn` says, every row's equation that is on and
every public row's hold at no more than `383` points `β`. `pub` is of bits, 64 a word. -/
theorem beta_pointsR (p : Nat) (hp : 5400 < p)
    (hinj : ∀ a b : Nat, a < p → b < p → (natToRing a : E) = natToRing b → a = b)
    (k nch : Nat) (hk5 : 5 ≤ k) (G : Nat → Gate) (hG : ∀ r, r < 2 ^ k → (G r).ok k nch = true)
    (pub : Nat → Limbs) (hpub : ∀ j e, (∀ x ∈ (pub j).get e, x ≤ 1) ∧ ((pub j).get e).length ≤ 64)
    (T : Nat → E) (hT : Cells T (11 + k)) (hfix : FixedIs T G k nch) (hbad : ¬ WiredOn k G pub T)
    (S : List E) (hS : S.Nodup) :
    (S.filter fun β => decide ((∀ r, r < 2 ^ k → rowDefectR T G β r = zero) ∧ ∀ j, j < 16 → pubDefect T β pub j = zero)).length ≤ 383 := by
  by_cases hrows : ∀ r, r < 2 ^ k → T (cellAt r 31 7) = zero → RowHolds (memWord T) (G r) r
  · have hex : ∃ j, j < 16 ∧ memValue (memWord T) (32 * (16 + j)) ≠ valueOf (pub j) :=
      Classical.byContradiction fun hno => hbad ⟨hrows, fun j hj => Classical.byContradiction fun h => hno ⟨j, hj, h⟩⟩
    obtain ⟨j, hj, hne⟩ := hex
    have hr : 16 + j < 2 ^ k := by
      have : 2 ^ 5 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk5
      omega
    have hL := kron_bounds (rowL T (16 + j) 0).get 4 (fun e => Nat.le_trans (rowL_ok T _ _ e).2 (by omega)) fun e => (rowL_ok T _ _ e).1
    have hR := kron_bounds (pub j).get 1 (fun e => Nat.le_trans (hpub j e).2 (by omega)) fun e => (hpub j e).1
    refine Nat.le_trans (length_filter_mono S _ _ fun β _ hβ => ?_)
      (evN_agree_le p 383 (by omega) hinj (kron (rowL T (16 + j) 0).get) (kron (pub j).get)
        (fun x hx => by have := hL.2 x hx; omega) (fun x hx => by have := hR.2 x hx; omega) hL.1 hR.1 (fun hco => hne ?_) S hS)
    · have h := (of_decide_eq_true hβ).2 j hj
      rw [pubDefect, valE_kron hT β hr] at h
      exact decide_eq_true (LawfulCommRing.eq_of_sub_eq_zero h)
    · have hw : ∀ e, e < 3 → limbOf ((rowL T (16 + j) 0).get e) = limbOf ((pub j).get e) := fun e he =>
        limbOf_congr _ _ fun n hn => by
          rw [← kron_getD _ (Nat.le_trans (rowL_ok T _ _ 0).2 (by omega)) (Nat.le_trans (rowL_ok T _ _ 1).2 (by omega)) e n he
              (by omega),
            ← kron_getD (pub j).get (Nat.le_trans (hpub j 0).2 (by omega)) (Nat.le_trans (hpub j 1).2 (by omega)) e n he (by omega),
            hco]
      rw [show 32 * (16 + j) = 32 * (16 + j) + 0 from rfl, ← valueOf_rowL T _ 0 (by omega)]
      show K192.mk3 (limbOf ((rowL T (16 + j) 0).get 0)) (limbOf ((rowL T (16 + j) 0).get 1)) (limbOf ((rowL T (16 + j) 0).get 2)) = _
      rw [hw 0 (by omega), hw 1 (by omega), hw 2 (by omega)]
      rfl
  · have hex : ∃ r, r < 2 ^ k ∧ T (cellAt r 31 7) = zero ∧ ¬ RowHolds (memWord T) (G r) r :=
      Classical.byContradiction fun hno => hrows fun r hr hraw => Classical.byContradiction fun h => hno ⟨r, hr, hraw, h⟩
    obtain ⟨r, hr, hraw, hne⟩ := hex
    refine Nat.le_trans (length_filter_mono S _ _ fun β _ hβ => ?_) (row_points_on p hp hinj nch G hG hT hfix hr hraw hne S hS)
    exact decide_eq_true ((of_decide_eq_true hβ).1 r hr)

/-- With the row-off cells the circuit's bits `raw`, the rows that the circuit has on hold. -/
theorem WiredOn.rows {k : Nat} {G : Nat → Gate} {pub : Nat → Limbs} {T : Nat → E} (h : WiredOn k G pub T) (raw : Nat → Bool)
    (hraw : ∀ r, r < 2 ^ k → T (cellAt r 31 7) = bitE (raw r)) : ∀ r, r < 2 ^ k → raw r = false → RowHolds (memWord T) (G r) r :=
  fun r hr h0 => h.1 r hr (by rw [hraw r hr, h0]; rfl)

/-! ## The columns -/

/-- **The columns, the point.** A table whose columns are not its rows exchanged passes for at most `14 / |S|` of the points `κ`. -/
theorem cols_point (S : List E) (hS : S.Nodup) (D R : Nat) (T : Nat → E) (hbad : ¬ Cols D R T) :
    ((tuples S 14).filter fun κ => decide (mle (colsDefect D R T) κ = zero)).length * S.length ≤ 14 * S.length ^ 14 := by
  apply mle_zero_count S hS
  apply Classical.byContradiction
  intro hno
  apply hbad
  intro i u e hi hu he
  apply Classical.byContradiction
  intro hne
  apply hno
  refine ⟨i + 64 * u + 4096 * e, by omega, ?_⟩
  unfold colsDefect colL colR
  rw [show (i + 64 * u + 4096 * e) / 4096 = e by omega, show (i + 64 * u + 4096 * e) % 64 = i by omega,
    show (i + 64 * u + 4096 * e) / 64 % 64 = u by omega, ite_eq_left he, ite_eq_left he]
  exact fun h => hne (LawfulCommRing.eq_of_sub_eq_zero h)

/-- **The columns, by words.** Bit `u` of word `e` of row `D + i` is bit `i` of word `e` of row `R + u`. -/
theorem cols_words {D R : Nat} {T : Nat → E} (h : Cols D R T) (i u e : Nat) (hi : i < 64) (hu : u < 64) (he : e < 3) :
    (memWord T (32 * (D + i) + e)).val.testBit u = (memWord T (32 * (R + u) + e)).val.testBit i := by
  rw [testBit_memWord T _ u hu, testBit_memWord T _ i hi, wordDig_row T _ e u (by omega), wordDig_row T _ e i (by omega),
    h i u e hi hu he]

/-- The form reads its 42 reads and no others. -/
theorem hashForm_congr (lam : E) (w v v' : Nat → E) (h : ∀ j, j < nReads → v j = v' j) : hashForm lam w v = hashForm lam w v' := by
  simp only [hashForm, hashFormA, hashFormB, theta0Form, sigma0Form, absorbForm, firstForm, thetaRowForm, sigmaForm, outForm, thetaForm,
    padForm, h 0 (by decide), h 1 (by decide), h 2 (by decide), h 3 (by decide), h 4 (by decide), h 5 (by decide), h 6 (by decide), h 7 (by decide), h 8 (by decide), h 9 (by decide), h 10 (by decide), h 11 (by decide), h 12 (by decide), h 13 (by decide), h 14 (by decide), h 15 (by decide), h 16 (by decide), h 17 (by decide), h 18 (by decide), h 19 (by decide), h 20 (by decide), h 21 (by decide), h 22 (by decide), h 23 (by decide), h 24 (by decide), h 25 (by decide), h 26 (by decide), h 27 (by decide), h 28 (by decide), h 29 (by decide), h 30 (by decide), h 31 (by decide), h 32 (by decide), h 33 (by decide), h 34 (by decide), h 35 (by decide), h 36 (by decide), h 37 (by decide), h 38 (by decide), h 39 (by decide), h 40 (by decide), h 41 (by decide)]

/-! ## An accepted proof -/

theorem valuesW_length (nch : Nat) (pub : Nat → Limbs) (T : Nat → E) (c : CoinsW E) (p : SentW E) :
    (valuesW nch pub c p).length = (truthsW nch T c).length := by
  simp [valuesW, truthsW]

/-- **An accepted proof.** Where the checks pass, the opening being true of a table `T`: `T` is of digits, every row of `T` that is
on holds in `K192`, rows 16 to 31 are the public values, every cell satisfies the hashing's two equations, and the columns the circuit
names are their rows exchanged; or the coins fell in one of fifteen cases. The counts of the reads' and the wires' checks and of `β`
are of a wiring that is `Gate.ok`; those of the wires' check and of `β` are of a table whose fixed blocks are the wiring (`FixedIs`).

| Case | Coin | Theorem |
|---|---|---|
| a false value among true sums | `γ` | `combination_points` |
| a cell that is no digit, hidden | `τ` | `cells_point` |
| a false cells' check that ends true | `z` | `cells_sumcheck` |
| false `wfun`s that combine to the truth | `ν` | `combination_points` |
| a false wires' check that ends true | `r2` | `wires_sumcheck` |
| false reads that combine to the truth | `μ` | `combination_points` |
| a false reads' check that ends true | `s` | `reads_sumcheck` |
| a false row that is on, hidden | `ρ` | `rowsR_point` |
| a false rows' check that ends true | `r` | `rowsR_sumcheck` |
| a public row that differs at `β`, hidden | `ξ` | `pub_point` |
| a false table whose rows' equations all hold at a point | `β` | `beta_pointsR` |
| a cell whose combined equations fail, hidden | `τ'` | `hash_point` |
| a false hashing check that ends true | `zh` | `hash_sumcheck` |
| a cell with a false equation, every combination true | `λ` | `lambda_all_points` |
| columns that are not the rows exchanged, hidden | `κ` | `cols_point` |
-/
theorem accepted_hashed (k nch : Nat) (G : Nat → Gate) (pub : Nat → Limbs) (cols : Option (Nat × Nat)) (T : Nat → E) (c : CoinsH E)
    (p : SentH E) (h : AcceptsH k nch pub cols T c p) :
    (Cells T (11 + k) ∧ WiredOn k G pub T ∧ (∀ x, x < 2 ^ (11 + k) → hashDefect T x = zero ∧ hashBit T x = zero) ∧
      ∀ D R, cols = some (D, R) → Cols D R T) ∨
    (valuesH nch pub cols c p ≠ truthsH k nch T cols c ∧
      combine c.gamma (valuesH nch pub cols c p) = combine c.gamma (truthsH k nch T cols c)) ∨
    (¬ Cells T (11 + k) ∧ mle (cellDefect T) c.tau = zero) ∨
    (mle (cellDefect T) c.tau ≠ zero ∧ scRun p.cells (fun _ => 6) [] zero c.z = some (evalMle (cellTerms T c.tau) c.z)) ∨
    ((List.range 4).map p.w ≠ wireTruths G k c.toCoinsW ∧
      combine c.nu ((List.range 4).map p.w) = combine c.nu (wireTruths G k c.toCoinsW)) ∨
    (combine c.nu ((List.range 4).map p.w) ≠ combine c.nu (wireTruths G k c.toCoinsW) ∧
      scRun p.wires (fun _ => nch + 1) [] (combine c.nu ((List.range 4).map p.w)) c.r2 =
        some (evalMle (wireTerms nch T c.toCoinsW) c.r2)) ∨
    ((List.range 12).map (fun j => p.rd (j / 3) (j % 3)) ≠ readTruths T G c.toCoinsW ∧
      combine c.mu ((List.range 12).map fun j => p.rd (j / 3) (j % 3)) = combine c.mu (readTruths T G c.toCoinsW)) ∨
    (combine c.mu ((List.range 12).map fun j => p.rd (j / 3) (j % 3)) ≠ combine c.mu (readTruths T G c.toCoinsW) ∧
      scRun p.reads (fun _ => 2) [] (combine c.mu ((List.range 12).map fun j => p.rd (j / 3) (j % 3))) c.s =
        some (evalMle (readTerms T G k c.toCoinsW) c.s)) ∨
    ((∃ r, r < 2 ^ k ∧ rowDefectR T G c.beta r ≠ zero) ∧ mle (rowDefectR T G c.beta) c.rho = zero) ∨
    (mle (rowDefectR T G c.beta) c.rho ≠ zero ∧
      scRun p.rows (fun _ => 4) [] zero c.r = some (evalMle (rowTermsR T G c.beta c.rho) c.r)) ∨
    ((∃ j, j < 16 ∧ pubDefect T c.beta pub j ≠ zero) ∧ pubRowsE T c.beta c.xi = pubE c.beta c.xi pub) ∨
    (¬ WiredOn k G pub T ∧ Cells T (11 + k) ∧ (∀ r, r < 2 ^ k → rowDefectR T G c.beta r = zero) ∧
      ∀ j, j < 16 → pubDefect T c.beta pub j = zero) ∨
    ((∃ x, x < 2 ^ (11 + k) ∧ hashDefectL T c.lambda x ≠ zero) ∧
      mle (fun y => hashDefectL T c.lambda (hCell k y)) c.tauh = zero) ∨
    (mle (fun y => hashDefectL T c.lambda (hCell k y)) c.tauh ≠ zero ∧
      scRun p.hash (hashDeg k) [] zero c.zh = some (evalMle (hashTerms k T c.tauh c.lambda) c.zh)) ∨
    ((∃ x, x < 2 ^ (11 + k) ∧ (hashDefect T x ≠ zero ∨ hashBit T x ≠ zero)) ∧
      ∀ x, x < 2 ^ (11 + k) → hashDefectL T c.lambda x = zero) ∨
    (∃ D R, cols = some (D, R) ∧ ¬ Cols D R T ∧ mle (colsDefect D R T) c.kappa = zero) := by
  by_cases hmain : Cells T (11 + k) ∧ WiredOn k G pub T ∧ (∀ x, x < 2 ^ (11 + k) → hashDefect T x = zero ∧ hashBit T x = zero) ∧
      ∀ D R, cols = some (D, R) → Cols D R T
  · exact .inl hmain
  refine .inr ?_
  by_cases hv : valuesH nch pub cols c p = truthsH k nch T cols c
  rotate_left
  · exact .inl ⟨hv, h.opened⟩
  refine .inr ?_
  unfold valuesH truthsH at hv
  obtain ⟨hvW, hrest⟩ := List.append_inj hv (valuesW_length nch pub T c.toCoinsW p.toSentW)
  obtain ⟨hraw, hrest⟩ := List.cons.inj hrest
  obtain ⟨hreads, hcols⟩ := List.append_inj hrest (by simp)
  have hhv : ∀ j, j < nReads → p.hv j = mle (hashReadTab k T j) c.zh := fun j hj =>
    List.map_inj_left.mp hreads j (List.mem_range.mpr hj)
  unfold valuesW truthsW at hvW
  obtain ⟨hv1, hpub⟩ := List.append_inj hvW (by simp)
  obtain ⟨h12, he⟩ := List.append_inj hv1 rfl
  have hpub' : pubE c.beta c.xi pub = pubRowsE T c.beta c.xi := List.head_eq_of_cons_eq hpub
  simp only [List.cons.injEq, and_true] at h12
  obtain ⟨_, ht, hvv, hq, hh, hkap, hsv, hcp, hcm, hm0, hm1, hm2⟩ := h12
  have hm : ∀ i, i < 3 → p.m i = mle (memAt T c.beta i) c.s
    | 0, _ => hm0
    | 1, _ => hm1
    | 2, _ => hm2
  have he' : ∀ t ch, t < 4 → ch < nch → p.e t ch = mle (eC T c.s t ch) c.r2 := by
    intro t ch ht' hch
    have hlt : ch + nch * t < 4 * nch := by
      have := Nat.mul_le_mul_left nch (show t ≤ 3 by omega)
      omega
    have hi : p.e ((ch + nch * t) / nch) ((ch + nch * t) % nch) =
        mle (eC T c.s ((ch + nch * t) / nch) ((ch + nch * t) % nch)) c.r2 :=
      List.map_inj_left.mp he _ (List.mem_range.mpr hlt)
    rwa [Nat.add_mul_div_left _ _ (by omega), Nat.add_mul_mod_self_left, Nat.div_eq_of_lt hch, Nat.mod_eq_of_lt hch,
      Nat.zero_add] at hi
  by_cases hτ : mle (cellDefect T) c.tau = zero
  rotate_left
  · refine .inr (.inl ⟨hτ, ?_⟩)
    rw [h.cells, ht]
    exact congrArg some (z5_expand _ _).symm
  by_cases hT : Cells T (11 + k)
  rotate_left
  · exact .inl ⟨hT, hτ⟩
  refine .inr (.inr ?_)
  by_cases hwt : (List.range 4).map p.w = wireTruths G k c.toCoinsW
  rotate_left
  · by_cases hcw : combine c.nu ((List.range 4).map p.w) = combine c.nu (wireTruths G k c.toCoinsW)
    · exact .inl ⟨hwt, hcw⟩
    · refine .inr (.inl ⟨hcw, ?_⟩)
      have hprod : (List.range 4).map (fun t => prodTo (p.e t) nch) =
          (List.range 4).map fun t => prodTo (fun ch => mle (eC T c.s t ch) c.r2) nch :=
        List.map_congr_left fun t ht' => prodTo_congr nch fun ch hch => he' t ch (List.mem_range.mp ht') hch
      rw [h.wires, wireTerms_last, hprod]
  refine .inr (.inr ?_)
  have hw' : ∀ t, t < 4 → p.w t = mle (wfun G k c.r t) c.s := fun t ht' =>
    List.map_inj_left.mp hwt t (List.mem_range.mpr ht')
  by_cases hrd : (List.range 12).map (fun j => p.rd (j / 3) (j % 3)) = readTruths T G c.toCoinsW
  rotate_left
  · by_cases hcr : combine c.mu ((List.range 12).map fun j => p.rd (j / 3) (j % 3)) = combine c.mu (readTruths T G c.toCoinsW)
    · exact .inl ⟨hrd, hcr⟩
    · refine .inr (.inl ⟨hcr, ?_⟩)
      have hprod : (List.range 12).map (fun j => mul (p.w (j / 3)) (p.m (j % 3))) =
          (List.range 12).map fun j => mul (mle (wfun G k c.r (j / 3)) c.s) (mle (memAt T c.beta (j % 3)) c.s) :=
        List.map_congr_left fun j hj => by
          have hj' := List.mem_range.mp hj
          rw [hw' (j / 3) (by omega), hm (j % 3) (by omega)]
      rw [h.reads, readTerms_last, hprod]
  refine .inr (.inr ?_)
  have hrd' : ∀ t i, t < 4 → i < 3 → p.rd t i = mle (rd T G c.beta t i) c.r := by
    intro t i ht' hi
    have h1 : p.rd ((3 * t + i) / 3) ((3 * t + i) % 3) = mle (rd T G c.beta ((3 * t + i) / 3) ((3 * t + i) % 3)) c.r :=
      List.map_inj_left.mp hrd _ (List.mem_range.mpr (by omega))
    rwa [show (3 * t + i) / 3 = t by omega, show (3 * t + i) % 3 = i by omega] at h1
  by_cases hρ : mle (rowDefectR T G c.beta) c.rho = zero
  rotate_left
  · refine .inr (.inl ⟨hρ, ?_⟩)
    rw [h.rows, rowTermsR_last, hraw, hvv, hq, hh, hkap, hsv, hcp, hcm,
      rowForm_congr c.beta (m64E c.beta) (fun i hi => hrd' 0 i (by omega) hi) (fun i hi => hrd' 1 i (by omega) hi)
        (fun i hi => hrd' 2 i (by omega) hi) (fun i hi => hrd' 3 i (by omega) hi)]
  by_cases hrow : ∃ r, r < 2 ^ k ∧ rowDefectR T G c.beta r ≠ zero
  · exact .inl ⟨hrow, hρ⟩
  refine .inr (.inr ?_)
  by_cases hp : ∃ j, j < 16 ∧ pubDefect T c.beta pub j ≠ zero
  · exact .inl ⟨hp, hpub'.symm⟩
  refine .inr ?_
  by_cases hw : WiredOn k G pub T
  rotate_left
  · exact .inl ⟨hw, hT, fun r hr' => Classical.byContradiction fun hne => hrow ⟨r, hr', hne⟩,
      fun j hj => Classical.byContradiction fun hne => hp ⟨j, hj, hne⟩⟩
  refine .inr ?_
  by_cases hτh : mle (fun y => hashDefectL T c.lambda (hCell k y)) c.tauh = zero
  rotate_left
  · refine .inr (.inl ⟨hτh, ?_⟩)
    rw [h.hash, hashTerms_last, hashForm_congr c.lambda _ _ _ hhv]
  by_cases hL : ∃ x, x < 2 ^ (11 + k) ∧ hashDefectL T c.lambda x ≠ zero
  · exact .inl ⟨hL, hτh⟩
  refine .inr (.inr ?_)
  have hL' : ∀ x, x < 2 ^ (11 + k) → hashDefectL T c.lambda x = zero := fun x hx =>
    Classical.byContradiction fun hne => hL ⟨x, hx, hne⟩
  by_cases hall : ∀ x, x < 2 ^ (11 + k) → hashDefect T x = zero ∧ hashBit T x = zero
  rotate_left
  · refine .inl ⟨?_, hL'⟩
    apply Classical.byContradiction
    intro hno
    apply hall
    intro x hx
    refine ⟨Classical.byContradiction fun h1 => hno ⟨x, hx, .inl h1⟩, Classical.byContradiction fun h2 => hno ⟨x, hx, .inr h2⟩⟩
  refine .inr ?_
  by_cases hc : ∀ D R, cols = some (D, R) → Cols D R T
  · exact absurd ⟨hT, hw, hall, hc⟩ hmain
  have hex : ∃ D R, cols = some (D, R) ∧ ¬ Cols D R T :=
    Classical.byContradiction fun hno => hc fun D R hDR => Classical.byContradiction fun hn => hno ⟨D, R, hDR, hn⟩
  obtain ⟨D, R, hDR, hn⟩ := hex
  refine ⟨D, R, hDR, hn, ?_⟩
  subst hDR
  obtain ⟨hcL, hcR⟩ := List.cons.inj hcols
  have hcR' : p.col = mle (colR R T) c.kappa := List.head_eq_of_cons_eq hcR
  show mle (fun x => sub (colL D T x) (colR R T x)) c.kappa = zero
  rw [mle_sub, ← hcL, ← hcR']
  exact sub_self _

/-- **The coin `λ`, over the table.** Where some cell has a false equation, every cell's combination holds for at most one `λ`. -/
theorem lambda_all_points (S : List E) (hS : S.Nodup) (T : Nat → E) (k : Nat)
    (hbad : ∃ x, x < 2 ^ (11 + k) ∧ (hashDefect T x ≠ zero ∨ hashBit T x ≠ zero)) :
    (S.filter fun lam => decide (∀ x, x < 2 ^ (11 + k) → hashDefectL T lam x = zero)).length ≤ 1 := by
  obtain ⟨x, hx, hne⟩ := hbad
  refine Nat.le_trans (length_filter_mono S _ _ fun lam _ hl => ?_) (lambda_points S hS T x hne)
  exact decide_eq_true (of_decide_eq_true hl x hx)

/-- **What the hashing's equations say.** The first case of `accepted_hashed`, of a table whose fixed cells are a schedule's: every
call of the schedule is hashed (`Hashed`), so the transcript's calls are the word duplex's (`chain_of_hashed`, `draw_of_hashed`) and
a tree's calls a sponge (`sponge_of_hashed`). `p` is any number above 81 below which the numbers are distinct in the field. -/
theorem hashed_of_accepted (p : Nat) (hp : 81 < p) (hinj : ∀ a b : Nat, a < p → b < p → (natToRing a : E) = natToRing b → a = b)
    {k : Nat} {Q : Nat → HashRow} {T : Nat → E} (hfix : FixedHash T Q k) (hok : ∀ r, r < 2 ^ k → (Q r).ok = true)
    (hT : Cells T (11 + k)) (hall : ∀ x, x < 2 ^ (11 + k) → hashDefect T x = zero ∧ hashBit T x = zero) : Hashed k Q T :=
  hashed_of_defects p hp hinj ⟨hT, hfix, hok, fun x hx => (hall x hx).1, fun x hx => (hall x hx).2⟩

end Checks

#assert_std_axioms hfac_valid evL_hashSyms hashSyms_length hashTerms_eval hashTerms_valid hashTerms_deg hashForm_cell hashTerms_sum
  hashTerms_last hash_point hash_sumcheck hashDeg_sum rowTermsR_sum rowTermsR_last rowsR_point rowsR_sumcheck beta_pointsR cols_point
  cols_words accepted_hashed lambda_all_points hashed_of_accepted hashRead_lt hashPub_eq

end Dsig.LastProof
