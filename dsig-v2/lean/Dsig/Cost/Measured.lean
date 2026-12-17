import Dsig.Cost.Plan
import Dsig.ConcreteSecurity.BinPcsShipped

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

/-- The row of a shape at `Qrom128`, its witness and query count found by `sizeRow`. -/
def sized (n rate : Nat) (folds : List Nat) (final pow : Nat) : Row :=
  (sizeRow n .qrom128 rate folds final pow).getD (shape n rate folds final pow 0)

def sweep20 : List Point :=
  [ point "2^20 rate 1/8 plan row" (sized 20 3 [5] 9 16) 93064,
    point "2^20 rate 1/32" (sized 20 5 [5] 9 0) 81424,
    point "2^20 rate 1/64" (sized 20 6 [5] 9 0) 75592,
    point "2^20 rate 1/128" (sized 20 7 [5] 9 0) 74632,
    point "2^20 rate 1/512 pow 16" (sized 20 9 [5] 9 16) 69136,
    point "2^20 rate 1/64 two stages" (sized 20 6 [5, 2] 7 0) 102504 ]

/-- The small-table rows, and the plan table's rates and folds at those sizes without grinding,
which is what the sweep opened (the plan rows grind 16 to 18 bits and send 6 queries fewer). -/
def largeRows : List Point :=
  [ point "2^22 small row" (sized 22 6 [6] 10 0) 125856,
    point "2^23 small row" (sized 23 6 [5, 3] 9 0) 151144,
    point "2^24 small row" (sized 24 5 [6, 3] 9 0) 193784,
    point "2^22 plan folds, no grinding" (sized 22 3 [5, 2] 9 0) 174408,
    point "2^23 plan folds, no grinding" (sized 23 3 [5, 2] 10 0) 207528,
    point "2^24 plan folds, no grinding" (sized 24 3 [5, 3] 10 0) 246376 ]

-- The query counts the sweep printed.
#guard (sweep20 ++ largeRows).map (·.opening.row.queries) = [176, 108, 90, 77, 58, 92, 90, 90, 108, 182, 180, 180]

def Point.predicted (p : Point) : Float := (p.opening.expectedBytes 1).total

def Point.relError (p : Point) : Float := (p.predicted - p.measured.toFloat) / p.measured.toFloat

def Point.line (p : Point) : String :=
  let pr := p.predicted.round.toUInt64.toNat
  let e := (p.relError * 10000).round
  let mag := e.abs.toUInt64.toNat
  let sign := if e < 0 then "-" else ""
  let frac := if mag % 100 = 0 then "" else if mag % 10 = 0 then s!".{mag % 100 / 10}" else s!".{mag % 100 / 10}{mag % 10}"
  s!"{p.label}: measured {p.measured} predicted {pr} error {sign}{mag / 100}{frac}%"

/--
info: 2^20 rate 1/8 plan row: measured 93064 predicted 93313 error 0.27%
2^20 rate 1/32: measured 81424 predicted 80970 error -0.56%
2^20 rate 1/64: measured 75592 predicted 77064 error 1.95%
2^20 rate 1/128: measured 74632 predicted 74036 error -0.8%
2^20 rate 1/512 pow 16: measured 69136 predicted 68576 error -0.81%
2^20 rate 1/64 two stages: measured 102504 predicted 102375 error -0.13%
2^22 small row: measured 125856 predicted 125133 error -0.57%
2^23 small row: measured 151144 predicted 152307 error 0.77%
2^24 small row: measured 193784 predicted 192370 error -0.73%
2^22 plan folds, no grinding: measured 174408 predicted 173857 error -0.32%
2^23 plan folds, no grinding: measured 207528 predicted 210404 error 1.39%
2^24 plan folds, no grinding: measured 246376 predicted 247709 error 0.54%
-/
#guard_msgs in
#eval IO.println ("\n".intercalate ((sweep20 ++ largeRows).map Point.line))

-- Every expected-value prediction is within 2% of its measured opening (one seed each).
#guard (sweep20 ++ largeRows).all fun p => p.relError.abs < 0.02

/-! ## The hiding plan's data words at `2^26` bits, by first fold

`arxfloor` (board, 2026-12-17): under the plan table's `2^26` row the hiding plan inherits the first
fold of `5`, reserves `16` of `32` rows, and leaves `33.4M` of `67.1M` bits to data; a first fold of
`7` would leave `87%`. The model at the row's `174` queries (pad blocks of `2^8` words): -/

def capacity26 (f0 : Nat) : HidingPlan :=
  ⟨⟨shape 26 3 [f0, 3, 3] (20 - f0 - 6) 22 174, .merged, .full⟩, uniformRows128⟩

#guard (capacity26 5).dataWords * 64 = 33292288
#guard (capacity26 7).dataWords * 64 = 56885248

/-! ## Exact: the bytes of real proofs, checked in Rust

The bytes of an opening are an affine function of its per-stage counts (`Opening.linearBytes`).
`crates/dsig-binfield/tests/lean_opening_bytes.rs` opens a random table at each row below, under
both encodings and one and two claims, and requires `BinPcsProof::to_bytes().len()` to be the
constant plus the coefficients times the counts `OpenedCounts::of` reads off the proof. -/

def gateRows : List Row :=
  (shippedRows.filter fun r =>
    (r.bitVars == 13 || r.bitVars == 17 || r.bitVars == 22) && r.target == .classical128
      || r.bitVars == 18 && r.target == .qrom128)
  ++ semTurnRows.filter fun r => r.target == .qrom128 && (r.bitVars == 20 || r.bitVars == 23)

def encName : Encoding → String
  | .merged => "merged"
  | .canopy => "canopy"

def gateLine (r : Row) (e : Encoding) (claims : Nat) : String :=
  let (k, fib, sib) := Opening.linearBytes ⟨r, e, .full⟩ claims
  let t := match r.target with
    | .classical128 => "c"
    | .qrom128 => "q"
  s!"bytes n={r.bitVars} target={t} rate={r.logInvRate} folds={",".intercalate (r.folds.map toString)} final={r.finalVars} pow={r.powBits} q={r.queries} enc={encName e} claims={claims} const={k} fibers={",".intercalate (fib.map toString)} siblings={",".intercalate (sib.map toString)}"

/--
info: bytes n=13 target=c rate=1 folds=1 final=6 pow=0 q=463 enc=merged claims=1 const=5888 fibers=16 siblings=48
bytes n=13 target=c rate=1 folds=1 final=6 pow=0 q=463 enc=merged claims=2 const=8448 fibers=16 siblings=48
bytes n=13 target=c rate=1 folds=1 final=6 pow=0 q=463 enc=canopy claims=1 const=12040 fibers=16 siblings=48
bytes n=13 target=c rate=1 folds=1 final=6 pow=0 q=463 enc=canopy claims=2 const=14600 fibers=16 siblings=48
bytes n=17 target=c rate=1 folds=4,1 final=6 pow=8 q=452 enc=merged claims=1 const=6600 fibers=88,80 siblings=48,48
bytes n=17 target=c rate=1 folds=4,1 final=6 pow=8 q=452 enc=merged claims=2 const=9160 fibers=88,80 siblings=48,48
bytes n=17 target=c rate=1 folds=4,1 final=6 pow=8 q=452 enc=canopy claims=1 const=25048 fibers=88,80 siblings=48,48
bytes n=17 target=c rate=1 folds=4,1 final=6 pow=8 q=452 enc=canopy claims=2 const=27608 fibers=88,80 siblings=48,48
bytes n=22 target=c rate=2 folds=5,2 final=9 pow=18 q=181 enc=merged claims=1 const=25080 fibers=216,160 siblings=48,48
bytes n=22 target=c rate=2 folds=5,2 final=9 pow=18 q=181 enc=merged claims=2 const=27640 fibers=216,160 siblings=48,48
bytes n=22 target=c rate=2 folds=5,2 final=9 pow=18 q=181 enc=canopy claims=1 const=49672 fibers=216,160 siblings=48,48
bytes n=22 target=c rate=2 folds=5,2 final=9 pow=18 q=181 enc=canopy claims=2 const=52232 fibers=216,160 siblings=48,48
bytes n=18 target=q rate=3 folds=4 final=8 pow=0 q=184 enc=merged claims=1 const=14208 fibers=128 siblings=48
bytes n=18 target=q rate=3 folds=4 final=8 pow=0 q=184 enc=merged claims=2 const=16768 fibers=128 siblings=48
bytes n=18 target=q rate=3 folds=4 final=8 pow=0 q=184 enc=canopy claims=1 const=26504 fibers=128 siblings=48
bytes n=18 target=q rate=3 folds=4 final=8 pow=0 q=184 enc=canopy claims=2 const=29064 fibers=128 siblings=48
bytes n=20 target=q rate=6 folds=5 final=9 pow=0 q=90 enc=merged claims=1 const=24688 fibers=256 siblings=48
bytes n=20 target=q rate=6 folds=5 final=9 pow=0 q=90 enc=merged claims=2 const=27248 fibers=256 siblings=48
bytes n=20 target=q rate=6 folds=5 final=9 pow=0 q=90 enc=canopy claims=1 const=30840 fibers=256 siblings=48
bytes n=20 target=q rate=6 folds=5 final=9 pow=0 q=90 enc=canopy claims=2 const=33400 fibers=256 siblings=48
bytes n=23 target=q rate=6 folds=5,3 final=9 pow=0 q=90 enc=merged claims=1 const=25240 fibers=216,320 siblings=48,48
bytes n=23 target=q rate=6 folds=5,3 final=9 pow=0 q=90 enc=merged claims=2 const=27800 fibers=216,320 siblings=48,48
bytes n=23 target=q rate=6 folds=5,3 final=9 pow=0 q=90 enc=canopy claims=1 const=37544 fibers=216,320 siblings=48,48
bytes n=23 target=q rate=6 folds=5,3 final=9 pow=0 q=90 enc=canopy claims=2 const=40104 fibers=216,320 siblings=48,48
-/
#guard_msgs in
#eval IO.println ("\n".intercalate (gateRows.flatMap fun r =>
  [Encoding.merged, .canopy].flatMap fun e => [1, 2].map fun k => gateLine r e k))

end Dsig.Cost.Measured
