import Dsig.Cost.Hiding
import Dsig.Cost.Timing
import Dsig.Cost.Profile
import Dsig.ConcreteSecurity.BinPcsLevels

/-!
# Pricing a rate that decreases per level

**Status: archived on purpose (ember, 2026-12-17). Keep; do not purge.** Nothing in the prover or
verifier calls this construction, and that is intended: it is an opening with a rate per level, an
interesting construction we want to analyse over time, not now. It was worked out, stated and priced
on 2026-12-17: sound with the boundary link described here; a gain of 0 to 7% on the bytes-and-time
score against the single-rate rows (`docs/notes/hyperparameters.md`, per-level rates), which did not
justify a second opening path in Rust. A zero-caller research module is not dead code in this
repository: leave it building, and extend it when the question is reopened.

A per-level opening (`Dsig.ConcreteSecurity.BinPcsLevels`, the round-by-round statements in
`Dsig.Spine.OpeningLevels`) is a list of segments, each a single-rate run of stages with its own
query set, and between two segments a new oracle at the next rate, an out-of-domain point and a
combination coin. This module sizes such openings under that accounting and prices them.

* `sizeSeg`: a segment's least agreement and interpolation pair at its own code
  (`Plan.leastProximity` at its word variables, rate and final variables) and its least query count
  in `1..4096` at which its terms are within the target's round-by-round level (the first segment
  `Row.rbr`, a later one `LevelRow.laterRbr`). `sizeLevel` chains the segments and keeps the opening
  only if `LevelRow.meets` holds (the boundaries' out-of-domain and combination terms and the
  envelope included).
* `levelBytes`: the expected bytes of a proof of one claim, `Opening.expectedBytes`'s items with a
  query set per segment: per segment its stages' distinct fibers and Merkle siblings at its own query
  count (a later segment's first stage sends extension symbols and leaves none out), a new root and
  an out-of-domain answer per boundary, a nonce word per query round. For a one-segment opening it is
  `Opening.expectedBytes` (`#guard` below, at every shipped classical row).
* prover time from the fits of `Dsig.Cost.Timing` (one persvati Zen 5 core): the first commitment
  `commitPs`, each later segment's encoding `commitPsOf (5 · 2^w_s) r_s` (its `2^w_s` extension
  coefficients are five words each), the opening `openPs` at the first segment's rate plus each later
  segment's folding at the fit's `16.5` cycles per codeword word, and the grinding of each query
  round (`grindPs`). The later segments' prices are the fit applied to a shape it was not measured
  at: a prediction, until a per-level prover runs.
* hiding: the data bits a hiding plan of the first segment's first fold and query count leaves
  (`Dsig.Cost.Opening.HidingPlan`, 16 uniform rows).
* by destination (`Dsig.Cost.Profile`): `bestLevel d n target` takes the single-rate row
  `Profile.bestFor` chooses and searches per-level splits of its stages (the first segment's rate
  `1/2 .. 1/16` over its first one or two stages, the rest at a rate `2` to `32` times lower, not
  grinding) for the least `Profile.score`-style score: expected bytes plus one-core prover time at
  the destination's exchange, both priced here so the single-rate row and the splits are compared by
  the same functions.
-/

namespace Dsig.Cost.LevelRates

open Dsig.Cost Dsig.ConcreteSecurity Dsig.ConcreteSecurity.BinPcsPlan
open Dsig.ConcreteSecurity.BinPcsLevels

/-- A segment to size: its rate `2^-rate`, its folds, its grinding bits. -/
structure SegSpec where
  rate : Nat
  folds : List Nat
  pow : Nat
  deriving Repr

/-- A segment's terms are within the target's round-by-round level, and their envelope at the
opening's `k` challenge rounds within its soundness target (`Row.levelOk` at one segment). -/
def segFits (first : Bool) (k : Nat) (r : Row) : Bool :=
  let e := if first then r.rbr else LevelRow.laterRbr r
  decide (e ≤ Frac.twoNeg r.rbrBits) && decide (LevelRow.envelope r.target k e ≤ Frac.twoNeg r.soundnessBits)

/-- A segment of `2^bitVars` bits ending at `final` word variables: its least witness and query
count. -/
def sizeSeg (first : Bool) (k bitVars : Nat) (target : Target) (s : SegSpec) (final : Nat) : Option Row := do
  let (c, m, bigD) ← leastProximity (bitVars - 6) s.rate final
  let r : Row := ⟨bitVars, target, s.rate, s.folds, final, s.pow, c, m, bigD, 0⟩
  let ok := fun t => segFits first k { r with queries := t }
  if ok 4096 then some { r with queries := bisect ok 1 4096 } else none

def sizeSegs (target : Target) (k : Nat) : Bool → Nat → List SegSpec → Nat → Option (List Row)
  | _, _, [], _ => some []
  | first, bitVars, s :: rest, final => do
    let w := bitVars - 6
    let f := if rest.isEmpty then final else w - s.folds.sum
    let r ← sizeSeg first k bitVars target s f
    let tail ← sizeSegs target k false (6 + f) rest final
    return r :: tail

/-- The challenge rounds of an opening with these segments (`LevelRow.challengeRounds`). -/
def specRounds (n : Nat) (specs : List SegSpec) : Nat :=
  let one := fun (s : SegSpec) => s.folds.length + (if 0 < s.pow then 1 else 0)
  match specs with
  | [] => 0
  | s :: rest => 4 + (n - 6) + one s + (rest.map fun s => one s + 3).sum

/-- The per-level opening of `2^n` bits at `target` with the segments `specs` and `final` final
variables, when it meets its target. -/
def sizeLevel (n : Nat) (target : Target) (specs : List SegSpec) (final : Nat) : Option LevelRow := do
  let segs ← sizeSegs target (specRounds n specs) true n specs final
  let lr : LevelRow := ⟨segs⟩
  if lr.meets then some lr else none

/-! ## Bytes -/

/-- A segment's expected fibers and siblings: its stages at its own query count. -/
def segStageBytes (first : Bool) (r : Row) : Float :=
  let o : Opening := ⟨r, .merged, .full⟩
  let opened := o.expectedOpened
  let dig := r.target.digestBytes.toFloat
  ((List.range r.folds.length).map fun i =>
    let fi := (opened.getD i ⟨0, 0⟩).fibers
    let k := r.folds.getD i 0
    let sym := if first && i = 0 then baseBytes else extBytes
    let fib := if i = 0 then fi * (2 ^ k * sym).toFloat
      else (fi * (2 ^ k : Nat).toFloat - (opened.getD (i - 1) ⟨0, 0⟩).fibers) * extBytes.toFloat
    fib + (opened.getD i ⟨0, 0⟩).siblings * dig).foldl (· + ·) 0

/-- The expected bytes of a proof of one claim (module docs). -/
def levelBytes (lr : LevelRow) : Float :=
  let segs := lr.segs
  let S := segs.length
  let stages := lr.stages
  let folds := (segs.map fun r => r.folds.sum).sum
  let dig := lr.target.digestBytes
  let fixed := countBytes * (7 + 3 * stages + (S - 1)) + 64 * extBytes
    + (2 * lr.wordVars + 2 * folds) * extBytes + (stages - 1) * dig
    + (2 ^ lr.finalVars + 1) * extBytes + 8 * S + (S - 1) * extBytes
  fixed.toFloat + ((List.range S).map fun s => segStageBytes (s == 0) (segs.getD s noRow)).foldl (· + ·) 0

/-! ## Prover time -/

/-- Seconds: encoding, opening without grinding, grinding. -/
structure Secs where
  encode : Float
  opening : Float
  grind : Float
  deriving Repr

def Secs.total (t : Secs) : Float := t.encode + t.opening + t.grind

def ps (x : Nat) : Float := x.toFloat / 1.0e12

def levelSecs (lr : LevelRow) : Secs :=
  let later := lr.segs.drop 1
  let w := fun (r : Row) => r.bitVars - 6
  { encode := ps (Timing.commitPs lr.bitVars lr.head.logInvRate
        + (later.map fun r => Timing.commitPsOf (5 * 2 ^ w r) r.logInvRate).sum)
    opening := ps (Timing.openPs lr.bitVars lr.head.logInvRate 0
        + (later.map fun r => 16459 * (5 * 2 ^ (w r + r.logInvRate)) / 1000 * 250 * 125 / 100).sum)
    grind := ps ((lr.segs.map fun r => Timing.grindPs r.powBits).sum) }

/-! ## Hiding -/

/-- The data bits of a hiding plan with the first segment's first fold and query count. -/
def hidingDataBits (lr : LevelRow) : Nat :=
  let h := lr.head
  let plan : HidingPlan := ⟨⟨⟨lr.bitVars, h.target, h.logInvRate, [h.folds.headD 0], 0, 0, 0, 0, 0, h.queries⟩,
    .merged, .full⟩, uniformRows128⟩
  64 * plan.dataWords

/-! ## Named schedules -/

/-- A schedule from a size's shipped row, its folds and final size: `split` gives each segment's
rate and how many of the row's stages it takes (the last takes the rest); the first segment grinds
the row's bits, a later one `laterPow`. -/
def schedule (row : Row) (split : List (Nat × Nat)) (laterPow : Nat) : List SegSpec :=
  let rec go (first : Bool) : List (Nat × Nat) → List Nat → List SegSpec
    | [], _ => []
    | [(rate, _)], fs => [⟨rate, fs, if first then row.powBits else laterPow⟩]
    | (rate, k) :: rest, fs =>
      ⟨rate, fs.take k, if first then row.powBits else laterPow⟩ :: go false rest (fs.drop k)
  go true split row.folds

/-- A priced per-level row. -/
structure Priced where
  name : String
  lr : LevelRow
  bytes : Float
  secs : Secs
  hidingBits : Nat

def price (name : String) (lr : LevelRow) : Priced :=
  ⟨name, lr, levelBytes lr, levelSecs lr, hidingDataBits lr⟩

/-- The splits the chooser tries: a name and each segment's rate and stage count. -/
def splits (k : Nat) : List (String × List (Nat × Nat)) :=
  [ ("single 1/2", [(1, k)]), ("single 1/4", [(2, k)]), ("single 1/8", [(3, k)]),
    ("1/2 then 1/8", [(1, 1), (3, k)]), ("1/2 then 1/16", [(1, 1), (4, k)]),
    ("1/2 then 1/32", [(1, 1), (5, k)]), ("1/4 then 1/16", [(2, 1), (4, k)]),
    ("1/2 x2 then 1/16", [(1, 2), (4, k)]), ("1/2,1/8,1/32", [(1, 1), (3, 1), (5, k)]) ]

/-- The schedules the chooser prints at a size: per split of the shipped row's stages, the later
segments grinding nothing and grinding the row's bits. -/
def candidates (n : Nat) (target : Target) : List Priced :=
  match shippedRow n target with
  | none => []
  | some row =>
    (splits row.folds.length).flatMap fun (name, split) =>
      let pows := if split.length = 1 || row.powBits = 0 then [(row.powBits, "")]
        else [(0, ""), (row.powBits, " (all grind)")]
      pows.filterMap fun (p, tag) =>
        (sizeLevel n target (schedule row split p) row.finalVars).map (price (name ++ tag))

/-- The segments of a priced row: rate, folds, agreement, queries each. -/
def segsLine (lr : LevelRow) : String :=
  " | ".intercalate (lr.segs.map fun r =>
    s!"1/{2 ^ r.logInvRate} folds={r.folds} theta={r.agreement} l={listOf r} q={r.queries} pow={r.powBits}")

/-- `x` to one decimal. -/
def fmt1 (x : Float) : String :=
  let t := (x * 10).round.toUInt64
  s!"{t / 10}.{t % 10}"

def line (n : Nat) (target : Target) (p : Priced) : String :=
  s!"{n}\t{target.code}\t{p.name}\t{(p.bytes / 1000).round.toUInt64}\t{fmt1 (p.secs.encode * 1000)}\t{fmt1 (p.secs.opening * 1000)}\t{fmt1 (p.secs.grind * 1000)}\t{fmt1 (p.secs.total * 1000)}\t{fmt1 (p.hidingBits.toFloat / (2 ^ n : Nat).toFloat * 100)}\t{segsLine p.lr}"

def header : String :=
  "n\ttarget\tschedule\tkB\tencode_ms\topen_ms\tgrind_ms\ttotal_ms\thiding_data_pct\tsegments"

/-! ## By destination -/

open Dsig.Cost.Profile (Destination) in
/-- Expected bytes plus one-core prover time at the destination's exchange. -/
def score (d : Destination) (p : Priced) : Float :=
  p.bytes + p.secs.total * 1.0e12 / d.psPerByte.toFloat

/-- Per-level splits of a row's stages: first segment rate and stage count, later rate. -/
def searchSplits (row : Row) : List (String × List (Nat × Nat)) :=
  let k := row.folds.length
  [1, 2, 3, 4].flatMap fun r0 => [1, 2].flatMap fun k0 =>
    if k ≤ k0 then [] else [1, 2, 3, 4, 5].filterMap fun dr =>
      let r1 := r0 + dr
      if 9 < r1 then none
      else some (s!"1/{2 ^ r0} x{k0} then 1/{2 ^ r1}", [(r0, k0), (r1, k)])

def leastBy {α} (f : α → Float) : List α → Option α
  | [] => none
  | x :: xs => some (xs.foldl (fun b y => if f y < f b then y else b) x)

open Dsig.Cost.Profile (Destination bestFor) in
/-- The destination's single-rate row, priced here, and the per-level split of its stages with the
least score. -/
def bestLevel (d : Destination) (n : Nat) (target : Target) : Option (Priced × Option Priced) := do
  let (row, _) ← bestFor d n target
  let single ← (sizeLevel n target [⟨row.logInvRate, row.folds, row.powBits⟩] row.finalVars).map
    (price "single")
  let splits := (searchSplits row).filterMap fun (name, split) =>
    (sizeLevel n target (schedule row split 0) row.finalVars).map (price name)
  return (single, leastBy (score d) splits)

/-! ## Checks -/

-- A one-segment opening is sized as the plan sizes the row, and its bytes are the row's expected
-- bytes, at every shipped classical row from `2^20` to `2^30` bits.
#guard ((List.range 11).map (· + 20)).all fun n =>
  match shippedRow n .classical128 with
  | none => true
  | some row =>
    match sizeLevel n .classical128 [⟨row.logInvRate, row.folds, row.powBits⟩] row.finalVars with
    | none => false
    | some lr =>
      lr.segs == [row] &&
        (levelBytes lr - ((⟨row, .merged, .full⟩ : Opening).expectedBytes 1).total).abs < 0.01

end Dsig.Cost.LevelRates
