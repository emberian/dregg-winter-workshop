import Dsig.Cost.Opening

/-!
# The opening model against measured proofs

Each entry is a proof whose bytes were measured, with the conditions of the measurement, and the
model's prediction beside it. Exact items are `#guard`s; expected-value predictions are printed with
their relative error and held to a stated bound.

Sources:
* `panzk/docs/WORKLOADS.md`, "Where a small turn's proof goes": the tab turn's 154,280 B under the
  plan table's `2^21`-bit row before December 17, itemized (`sem_vm_turn_cost.rs`,
  `where_a_small_turn_spends_its_proof`), and the sweep `opening_shapes_for_small_tables` at `2^20`
  bits: one claim, the plan of `UniformPlan::from_params`, fixed seed `0x71`, the opening alone,
  single-stage fibers counted without the five symbols the reduced wire leaves out.
* The same document's table of `2^22..2^24` openings, small-table rows against the plan table's.
-/

namespace Dsig.Cost.Measured

open Dsig.Cost Dsig.ConcreteSecurity.BinPcsPlan

/-- A row for its cost alone: the proximity witness does not reach the wire. -/
def shape (n : Nat) (rate : Nat) (folds : List Nat) (final pow q : Nat) : Row :=
  ⟨n, .qrom128, rate, folds, final, pow, 0, 0, 0, q⟩

/-! ## Exact: the tab turn's opening under the plan table's `2^21` row -/

/-- `⟨21, .qrom128, 3, [5], 10, 18, _, _, _, 174⟩`, full fibers; the proof opened 167 distinct
fibers and sent 797 siblings. -/
def tabTurnOpening : Opening := ⟨shape 21 3 [5] 10 18 174, .merged, .full⟩

def tabTurnBytes : Bytes Nat := tabTurnOpening.exactBytes 1 [⟨167, 797⟩]

#guard tabTurnBytes.siblings = [38256]
#guard tabTurnBytes.fibers = [42752]
#guard tabTurnBytes.finalCoeffs = 41000
/- The fourth line of the itemization (6,040 B: lanes, sum-check, fold terms, claim batch, root)
holds the opening's 4,248 B of framing, one claim's lanes, the sum-check and the nonce word, and
1,792 B outside `BinPcsProof`. -/
#guard tabTurnBytes.framing + tabTurnBytes.laneEvals + tabTurnBytes.sumcheck
    + tabTurnBytes.innerRoots + tabTurnBytes.powWord = 4248

/-! ## Expected: openings of one claim, by shape -/

/-- A measured opening: the shape, its wire, and the bytes. -/
structure Point where
  label : String
  opening : Opening
  measured : Nat

/-- Single-stage shapes are counted on the reduced wire; two stages send full fibers. -/
def point (label : String) (row : Row) (measured : Nat) : Point :=
  ⟨label, ⟨row, .merged, if row.folds.length = 1 then .reduced else .full⟩, measured⟩

def sweep20 : List Point :=
  [ point "2^20 rate 1/8 plan row" (shape 20 3 [5] 9 16 176) 93064,
    point "2^20 rate 1/32" (shape 20 5 [5] 9 0 108) 81424,
    point "2^20 rate 1/64" (shape 20 6 [5] 9 0 90) 75592,
    point "2^20 rate 1/128" (shape 20 7 [5] 9 0 77) 74632,
    point "2^20 rate 1/512 pow 16" (shape 20 9 [5] 9 16 58) 69136,
    point "2^20 rate 1/64 two stages" (shape 20 6 [5, 2] 7 0 92) 102504 ]

def largeRows : List Point :=
  [ point "2^22 small row" (shape 22 6 [6] 10 0 90) 125856,
    point "2^23 small row" (shape 23 6 [5, 3] 9 0 90) 151144,
    point "2^24 small row" (shape 24 5 [6, 3] 9 0 108) 193784,
    point "2^22 plan row" (shape 22 3 [5, 2] 9 16 176) 174408,
    point "2^23 plan row" (shape 23 3 [5, 2] 10 18 174) 207528,
    point "2^24 plan row" (shape 24 3 [5, 3] 10 18 174) 246376 ]

def Point.predicted (p : Point) : Float := (p.opening.expectedBytes 1).total

def Point.relError (p : Point) : Float := (p.predicted - p.measured.toFloat) / p.measured.toFloat

def Point.line (p : Point) : String :=
  let pr := p.predicted.round
  let err := (p.relError * 10000).round / 100
  s!"{p.label}: measured {p.measured} predicted {pr} error {err}%"

#eval IO.println ("\n".intercalate ((sweep20 ++ largeRows).map Point.line))

/-! ## The hiding plan's data words at `2^26` bits, by first fold

`arxfloor` (board, 2026-12-17): under the plan table's `2^26` row the hiding plan inherits the first
fold of `5`, reserves `16` of `32` rows, and leaves `33.4M` of `67.1M` bits to data; a first fold of
`7` would leave `87%`. The model at the row's `174` queries (pad blocks of `2^8` words): -/

def capacity26 (f0 : Nat) : HidingPlan :=
  ⟨⟨shape 26 3 [f0, 3, 3] (20 - f0 - 6) 22 174, .merged, .full⟩, uniformRows128⟩

#guard (capacity26 5).dataWords * 64 = 33292288
#guard (capacity26 7).dataWords * 64 = 56885248

end Dsig.Cost.Measured
