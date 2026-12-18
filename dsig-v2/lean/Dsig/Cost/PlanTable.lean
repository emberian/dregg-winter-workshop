import Dsig.Cost.Plan
import Std.Data.HashMap

/-!
# The transparent plan table: the rule over measured times

`cost-model plan-table-write` (`CostMain.lean`) writes the transparent opening's plan table, the
Rust rows `crates/dsig-binfield/src/pcs_plan_rows.rs` (`BIN_PLANS`) and the Lean rows
`Dsig.ConcreteSecurity.BinPcsShipped`, from the measurement table
`crates/dsig-binfield/examples/binpcs_plan_table.tsv` (captured by that example's `measure` mode on
the build box, timing the shapes `cost-model plan-table-shapes` lists). Every row is then checked
by `Row.meets` and `Row.tight` in the module it writes, by kernel reduction in parts of
`partRows` rows.

* `bestSchedule n target rate pow`: for a rate and a grinding level, the folds and final size with
  the fewest expected proof bytes at one claim (`Opening.expectedBytes`). The witness depends on the
  final size alone and the query count on the final size and the stage count, so each is found once
  per pair; within a pair the folds come from a shortest path over (stage, folds so far) whose stage
  cost is that stage's expected fibers times its symbols and its siblings times the digest, the
  fiber term of a later stage counted at its full `2^k` symbols. Over the pairs the fewest expected
  bytes win, ties to the smaller final size, then the fewer stages; within a pair, ties to the
  larger fold at each stage.
* **The rule** (`choose`). Per size and target, the shape with the fewest expected proof bytes among
  those whose prover time (commit and open) and verifier time are each at most `maxSlowdown` times
  the legacy shape's at that size (rate `1/4`, uniform fold `3`, final `6`, no grinding), which is
  always admissible. A rate is admitted by the measured times of its byte-optimal shape without
  grinding, as ratios to the legacy shape's (the median over the three measured sizes nearest,
  `ratios`); a grinding level by that prover time plus the measured mean time of the nonce search.
  Sizes past the largest measured size take its verdicts: the legacy prover time grows with the
  size and the nonce search does not, so this admits no more grinding than the measured size did.

The measured times are read as the nearest `Float` to their decimal text (`Float.ofScientific`),
and every comparison is the same `Float` operation in the same order as the rule states it.
-/

namespace Dsig.Cost.PlanTable

open Dsig.Cost Dsig.ConcreteSecurity Dsig.ConcreteSecurity.BinPcsPlan

/-- The slowdown the rule allows against the legacy shape, for the prover and for the verifier. -/
def maxSlowdown : Float := 1.25

/-- The grinding levels considered. -/
def powLevels : List Nat := [0, 8, 12, 16, 18, 20, 22, 24]

/-- The sizes the table covers, for both targets: every size the legacy shape accepts. -/
def sizes : List Nat := (List.range 52).map (· + 13)

/-- Largest final size and fold the search considers (the limits of `Row.shapeOk`). -/
def maxFinalVars : Nat := 12
def maxFold : Nat := 8

/-! ## The byte-optimal schedule at a rate and grinding level -/

/-- Some schedule of `stages` stages over `total` folds with every fold in `1..maxFold`. -/
def probeSchedule (total stages : Nat) : Option (List Nat) :=
  if stages = 0 || stages > total || total > stages * maxFold then none
  else some ((List.range stages).map fun i => total / stages + if i < total % stages then 1 else 0)

/-- The expected distinct leaves and Merkle siblings of a tree of `2^h` leaves at `q` queries, for
`h < d`: what every stage cost at that query count reads. -/
structure Expected where
  distinct : Array Float
  siblings : Array Float

def Expected.of (d q : Nat) : Expected :=
  ⟨(List.range d).toArray.map fun h => expectedDistinct (2 ^ h) q.toFloat,
   (List.range d).toArray.map (expectedSiblings · q.toFloat)⟩

/-- The cost the shortest path charges stage `i` folding `k` variables after `done`: its expected
distinct fibers at the query count times `2^k` symbols (8 bytes in stage 0, 40 after) and its
expected siblings times the digest. -/
def stageCost (ex : Expected) (d0 i done k : Nat) (exact : Bool) (digest : Nat := digestBytes) : Float :=
  let h := d0 - done - k
  let sym : Float := if i = 0 then 8.0 else 40.0
  let fibers :=
    if exact && i > 0 then (ex.distinct[h]! * (2 ^ k : Nat).toFloat - ex.distinct[d0 - done]!) * sym
    else ex.distinct[h]! * (2 ^ k : Nat).toFloat * sym
  fibers + ex.siblings[h]! * digest.toFloat

/-- The folds of `stages` stages over `wordVars - finalVars` folded variables with the least total
`stageCost` at the query count of `ex`; ties to the larger fold at each stage. -/
def shortestFolds (ex : Expected) (wordVars rate finalVars stages : Nat) (exact := false)
    (digest : Nat := digestBytes) : Option (List Nat) := Id.run do
  let total := wordVars - finalVars
  let d0 := wordVars + rate
  let inf : Float := 1.0 / 0.0
  let mut cost : Array (Array Float) := Array.replicate (stages + 1) (Array.replicate (total + 1) inf)
  let mut arg : Array (Array Nat) := Array.replicate (stages + 1) (Array.replicate (total + 1) 0)
  cost := cost.modify 0 (·.set! 0 0.0)
  for i in [0:stages] do
    for c in [0:total + 1] do
      let ci := cost[i]![c]!
      if ci == inf then continue
      for k in [1:(min maxFold (total - c)) + 1] do
        let v := ci + stageCost ex d0 i c k exact digest
        let cur := cost[i + 1]![c + k]!
        if v < cur || (v == cur && k > arg[i + 1]![c + k]!) then
          cost := cost.modify (i + 1) (·.set! (c + k) v)
          arg := arg.modify (i + 1) (·.set! (c + k) k)
  if cost[stages]![total]! == inf then return none
  let mut folds : List Nat := []
  let mut c := total
  for j in [0:stages] do
    let k := arg[stages - j]![c]!
    folds := k :: folds
    c := c - k
  return some folds

/-! ### The level at a known proximity analysis

`Row.levelOk` runs the proximity analysis (`BinPcsPlan.proximityAt` at the target's field width)
twice each time it is asked, and the query search asks it at every count it tries.
`levelOkAt r l mca` takes the analysis's list bound and MCA numerator at that width instead, and
`levelOkAt_eq` shows it is `Row.levelOk` whenever they are the analysis's. -/

open Dsig.Spine in
/-- `Row.rbr` at list bound `l` and MCA numerator `mca`, at the target's field width `b`:
`max(l (K - 1)/2^b, (b - 1) l/2^b, 2 l/2^b, theta^t 2^-credit + mca/2^(2b))`. -/
def rbrAt (r : Row) (l mca : Nat) : Frac :=
  let b := r.target.fieldBits
  Frac.max (Frac.max ⟨l * (Row.maxClaims - 1), 2 ^ b, Nat.two_pow_pos b⟩
      ⟨(b - 1) * l, 2 ^ b, Nat.two_pow_pos b⟩)
    (Frac.max ⟨2 * l, 2 ^ b, Nat.two_pow_pos b⟩
      (binPcsQueryTerm r.shape * Frac.twoNeg r.credit + ⟨mca, 2 ^ (2 * b), Nat.two_pow_pos _⟩))

open Dsig.Spine in
/-- `Row.soundness` at round-by-round error `e`. -/
def soundnessAt (r : Row) (e : Frac) : Frac :=
  match r.target with
  | .classical128 => classicalEnvelopeAt 384 e
  | .qrom128 | .qrom148 => qromEnvelopeAt 64 r.challengeRounds 384 e
  | .common128 => e
  | .everyday80 => Row.everyday80Envelope 256 r.challengeRounds e

def levelOkAt (r : Row) (l mca : Nat) : Bool :=
  let e := rbrAt r l mca
  decide (e ≤ Frac.twoNeg r.rbrBits) && decide (soundnessAt r e ≤ Frac.twoNeg r.soundnessBits)

open Dsig.Spine in
theorem rbrAt_eq {r : Row} {l mca : Nat}
    (h : BinPcsPlan.proximityAt r.target.fieldBits r = some (l, mca)) :
    rbrAt r l mca = r.rbr := by
  simp only [rbrAt, Row.rbr, BinPcsPlan.rbrAt, h, Option.getD_some]

theorem soundnessAt_rbr (r : Row) : soundnessAt r r.rbr = r.soundness := by
  obtain ⟨_, t, _, _, _, _, _, _, _, _⟩ := r
  cases t <;> rfl

/-- **`levelOkAt_eq`.** At the proximity analysis's list bound and MCA numerator, `levelOkAt` is
`Row.levelOk`. -/
theorem levelOkAt_eq {r : Row} {l mca : Nat}
    (h : BinPcsPlan.proximityAt r.target.fieldBits r = some (l, mca)) :
    levelOkAt r l mca = r.levelOk := by
  simp only [levelOkAt, Row.levelOk, rbrAt_eq h, soundnessAt_rbr]

/-- `leastQueries` at a known analysis. -/
def leastQueriesAt (r : Row) (l mca : Nat) : Option Nat :=
  let ok := fun t => levelOkAt { r with queries := t } l mca
  if ok 4096 then some (bisect ok 1 4096) else none

/-- **`leastQueriesAt_eq`.** It is `leastQueries`: the query count is not an input of the analysis. -/
theorem leastQueriesAt_eq {r : Row} {l mca : Nat}
    (h : BinPcsPlan.proximityAt r.target.fieldBits r = some (l, mca)) :
    leastQueriesAt r l mca = leastQueries r := by
  have hq : ∀ t, levelOkAt { r with queries := t } l mca = ({ r with queries := t } : Row).levelOk :=
    fun t => levelOkAt_eq h
  simp only [leastQueriesAt, leastQueries, hq]

/-- The least count `t ≥ lo` at which the row's level holds, up to `4096`. With `lo` the least count
at fewer stages this is `leastQueries`: the level is monotone in the count, and a stage more only
adds a challenge round, which no level rewards. -/
def leastQueriesFrom (r : Row) (l mca lo : Nat) : Option Nat := Id.run do
  let mut t := max lo 1
  while t ≤ 4096 do
    if levelOkAt { r with queries := t } l mca then return some t
    t := t + 1
  return none

/-- The proximity witness of a final size and its analysis: `(agreement, m, D)` from
`leastProximity` and `(l, mca)`. -/
structure Witness where
  agreement : Nat
  mcaM : Nat
  mcaD : Nat
  listBound : Nat

/-- The witness of each final size `6..12` at `n` bits and the rate, found once for every grinding
level and target. -/
def witnesses (n rate : Nat) : Array (Option Witness) :=
  (List.range (maxFinalVars - 5)).toArray.map fun i => do
    let (c, m, bigD) ← leastProximity (n - 6) rate (6 + i)
    let (l, _) ← Dsig.ConcreteSecurity.BinPcsAffine.proximity (n - 6) rate (6 + i) c m bigD
    return ⟨c, m, bigD, l⟩

/-- **`bestSchedule`.** The row of `n` bits at `target`, rate and grinding with the fewest expected
bytes at one claim over final sizes and stage counts, each pair's folds by `shortestFolds`; `none`
when no schedule reaches the target. Per final size the query count is found by `leastQueriesAt`
(`leastQueries`) at the fewest stages and by `leastQueriesFrom` the previous count at each further
stage. -/
def bestScheduleWith (wit : Array (Option Witness)) (n : Nat) (target : Target)
    (rate pow : Nat) (exact := false) : Option (Row × Float) := Id.run do
  if n < 6 then return none
  let w := n - 6
  let mut best : Option (Row × Float) := none
  for final in [6:(min maxFinalVars (w - 1)) + 1] do
    let some wf := wit[final - 6]?.getD none | continue
    let total := w - final
    -- `[CWYZ26]` Theorem 4.10's numerator at the target's field width.
    let some mca := Dsig.ConcreteSecurity.SolanaOpening.mcaSumAt target.fieldBits w rate final
      wf.agreement wf.mcaM wf.mcaD | continue
    let mut prevQ : Option Nat := none
    let mut prevEx : Option (Nat × Expected) := none
    for stages in [(total + maxFold - 1) / maxFold:(min total 64) + 1] do
      let some probe := probeSchedule total stages | continue
      unless 1 ≤ rate && rate ≤ 9 && n + rate ≤ 66 && pow ≤ 63 do continue
      let r0 : Row := ⟨n, target, rate, probe, final, pow, wf.agreement, wf.mcaM, wf.mcaD, 0⟩
      let some q := (match prevQ with
        | some lo => leastQueriesFrom r0 wf.listBound mca lo
        | none => leastQueriesAt r0 wf.listBound mca) | break
      prevQ := some q
      let ex ← match prevEx with
        | some (q', ex) => if q' == q then pure ex else pure (Expected.of (w + rate) q)
        | none => pure (Expected.of (w + rate) q)
      prevEx := some (q, ex)
      let some folds := shortestFolds ex w rate final stages exact target.digestBytes | continue
      let r : Row := { r0 with folds, queries := q }
      let b := (Opening.expectedBytes ⟨r, .merged, .full⟩ 1).total
      match best with
      | some (_, bb) => if b < bb then best := some (r, b)
      | none => best := some (r, b)
  return best

def bestSchedule (n : Nat) (target : Target) (rate pow : Nat) : Option (Row × Float) :=
  bestScheduleWith (witnesses n rate) n target rate pow

/-- The legacy shape: rate `1/4`, uniform fold `3` with the remainder last, final `6`, no grinding. -/
def legacy (n : Nat) (target : Target) : Option Row :=
  let total := n - 6 - 6
  let trees := (total + 2) / 3
  let folds := (List.range trees).map fun i => if i + 1 = trees then total - 3 * (trees - 1) else 3
  sizeRow n target 2 folds 6 0

def expected (r : Row) : Float := (Opening.expectedBytes ⟨r, .merged, .full⟩ 1).total

/-! ## The measurement table -/

/-- Measured times of one shape: prover (commit and open) and verifier, milliseconds. -/
structure Measured where
  prove : Float
  verify : Float

structure Measurements where
  /-- `(bit_vars, target code, label)` to the times; a later line replaces an earlier one. -/
  sizes : Std.HashMap (Nat × String × String) Measured := {}
  grindMean : Std.HashMap Nat Float := {}

/-- A decimal `123.45` as the nearest `Float`. -/
def parseDecimal (s : String) : Float :=
  match s.splitOn "." with
  | [a] => Float.ofScientific a.toNat! false 0
  | [a, b] => Float.ofScientific (a ++ b).toNat! true b.length
  | _ => panic! s!"not a decimal: {s}"

def parseMeasurements (src : String) : Measurements := Id.run do
  let mut m : Measurements := {}
  for line in src.splitOn "\n" do
    if line.startsWith "#" || line.all Char.isWhitespace then continue
    let f := (line.splitOn "\t").toArray
    match f[0]! with
    | "size" =>
      let prove := parseDecimal f[7]! + parseDecimal f[8]!
      m := { m with sizes := m.sizes.insert (f[1]!.toNat!, f[2]!, f[3]!) ⟨prove, parseDecimal f[9]!⟩ }
    | "grind" => m := { m with grindMean := m.grindMean.insert f[1]!.toNat! (parseDecimal f[2]!) }
    | k => panic! s!"unknown record {k}"
  return m

def targetCode (t : Target) : String := t.code

namespace Measurements

def get (m : Measurements) (n : Nat) (t label : String) : Option Measured := m.sizes[(n, t, label)]?

/-- The measured sizes of a target and label, ascending. -/
def measured (m : Measurements) (t label : String) : Array Nat :=
  (m.sizes.toArray.filterMap fun ((n, t', l), _) => if t' == t && l == label then some n else none).qsort (· < ·)

/-- The measured size whose verdicts `n` takes: `n` itself, else the largest measured size below
it, else the smallest above. -/
def «class» (m : Measurements) (n : Nat) (t : String) : Nat :=
  let ms := m.measured t "legacy"
  match ms.reverse.find? (· ≤ n) with
  | some c => c
  | none => ms[0]!

end Measurements

/-- The median, `v[len / 2]` of the sorted values. -/
def median (v : Array Float) : Float := (v.qsort (· < ·))[v.size / 2]!

/-- The ratios of a rate's measured times to the legacy shape's at a measured size `c`, as the
median over the three measured sizes nearest `c` (one size's timing swings by tens of percent on a
shared box; the median of three keeps a single swing from deciding a row). -/
def ratios (m : Measurements) (c : Nat) (t label : String) : Option (Float × Float) := do
  let _ ← m.get c t label
  let dist := fun (s : Nat) => (if s ≤ c then c - s else s - c, s)
  let near := ((m.measured t label).qsort fun a b =>
    (dist a).1 < (dist b).1 || ((dist a).1 == (dist b).1 && a < b)).toList.take 3
  let pairs := near.filterMap fun s => do
    let b ← m.get s t "legacy"
    let a ← m.get s t label
    return (a.prove / b.prove, a.verify / b.verify)
  return (median (pairs.map (·.1)).toArray, median (pairs.map (·.2)).toArray)

/-- **The rule's choice** for `(n, target)`, its expected bytes, and the class size whose
measurements decided it. -/
def choose (m : Measurements) (wits : Nat → Array (Option Witness)) (n : Nat) (target : Target) :
    Option (Row × Float × Nat) := do
  let t := targetCode target
  let cls := m.class n t
  let base ← m.get cls t "legacy"
  let reference ← legacy n target
  let mut best := (reference, expected reference)
  for rate in [1:5] do
    let some (prove, verify) := ratios m cls t s!"rate{rate}" | continue
    if verify > maxSlowdown then continue
    let wit := wits rate
    for pow in powLevels do
      let grind : Float := if pow == 0 then 0.0 else m.grindMean[pow]!
      if prove * base.prove + grind > maxSlowdown * base.prove then continue
      let some (r, bytes) := bestScheduleWith wit n target rate pow | continue
      if bytes < best.2 then best := (r, bytes)
  return (best.1, best.2, cls)

/-! ## Writing the rows -/

/-- `|x| = mantissa * 2^exponent` and the sign bit, read off the IEEE encoding. -/
def exactParts (x : Float) : Bool × Nat × Int :=
  let b := x.toBits
  let ex := ((b >>> 52) &&& 0x7FF).toNat
  let fr := (b &&& 0xFFFFFFFFFFFFF).toNat
  (b >>> 63 == 1, if ex == 0 then (fr, -1074) else (fr + 2 ^ 52, (ex : Int) - 1075))

/-- `x` with `p` digits after the point, the exact value rounded half to even, as Rust's `{:.p}`
(`{:+.p}` with `plus`) prints it. -/
def fixed (x : Float) (p : Nat) (plus := false) : String :=
  let (neg, mant, e) := exactParts x
  let (num, den) : Nat × Nat :=
    if 0 ≤ e then (mant * 2 ^ e.toNat * 10 ^ p, 1) else (mant * 10 ^ p, 2 ^ (-e).toNat)
  let q := num / den
  let r := num % den
  let q := if 2 * r > den || (2 * r == den && q % 2 == 1) then q + 1 else q
  let digits := (toString q).toList
  let digits := List.replicate (p + 1 - digits.length) '0' ++ digits
  let body := if p == 0 then String.ofList digits else
    String.ofList (digits.take (digits.length - p)) ++ "." ++ String.ofList (digits.drop (digits.length - p))
  (if neg then "-" else if plus then "+" else "") ++ body

def rustTarget : Target → String
  | .classical128 => "Classical128"
  | .qrom128 => "Qrom128"
  | .qrom148 => "Qrom148"
  | .common128 => "Common128"
  | .everyday80 => "Everyday80"

def leanTarget : Target → String
  | .classical128 => ".classical128"
  | .qrom128 => ".qrom128"
  | .qrom148 => ".qrom148"
  | .common128 => ".common128"
  | .everyday80 => ".everyday80"

def commaList (xs : List Nat) : String := ", ".intercalate (xs.map toString)

def rustRow (r : Row) : String :=
  s!"    BinPlan \{ bit_vars: {r.bitVars}, target: {rustTarget r.target}, log_inv_rate: {r.logInvRate}, folds: &[{commaList r.folds}], final_vars: {r.finalVars}, pow_bits: {r.powBits}, agreement: {r.agreement}, mca_m: {r.mcaM}, mca_d: {r.mcaD}, queries: {r.queries} },"

def leanRow (r : Row) : String :=
  s!"⟨{r.bitVars}, {leanTarget r.target}, {r.logInvRate}, [{commaList r.folds}], {r.finalVars}, {r.powBits}, {r.agreement}, {r.mcaM}, {r.mcaD}, {r.queries}⟩"

/-- A chosen row with its note: the legacy and chosen expected bytes and the class size. -/
structure Chosen where
  row : Row
  note : String

def rustModule (rows : List Chosen) : String :=
  "//! The shipped `BinPcs` shapes, one per size and target.
//!
//! Generated by `cost-model plan-table-write` (`dsig-v2/lean`, `Dsig.Cost.PlanTable`) from the
//! measurement table `examples/binpcs_plan_table.tsv`; do not edit. The same command writes the
//! Lean rows, `lean/Dsig/ConcreteSecurity/BinPcsShipped.lean`, which proves every row meets its
//! target and misses it with one query fewer; `tests/lean_binpcs_plan.rs` holds this table to them.

use super::BinPlan;
use crate::pcs::BinTarget::{Classical128, Qrom128};

" ++ String.join (rows.map fun c => s!"// {c.note}\n") ++ "pub const BIN_PLANS: &[BinPlan] = &[
" ++ String.join (rows.map fun c => rustRow c.row ++ "\n") ++ "];
"

/-- Rows per kernel check of the Lean rows: a module stays under 2 GB. -/
def partRows : Nat := 15

def chunks {α} (xs : List α) (k : Nat) : List (List α) :=
  if _h : xs.length ≤ k ∨ k = 0 then [xs] else xs.take k :: chunks (xs.drop k) k
termination_by xs.length
decreasing_by simp_all; omega

def partLean (i : Nat) (rows : List Row) : String :=
  let body := "  [ " ++ ",\n    ".intercalate (rows.map leanRow) ++ " ]"
  s!"/-- Part {i} of `shippedRows`. -/
def shippedRows{i} : List Row :=
{body}

theorem shippedRows{i}_meet : shippedRows{i}.all Row.meets = true := by decide +kernel

theorem shippedRows{i}_tight : shippedRows{i}.all Row.tight = true := by decide +kernel
"

def leanModule (rows : List Chosen) : String :=
  let parts := (chunks (rows.map (·.row)) partRows).zipIdx
  let partsLean := "\n".intercalate (parts.map fun (p, i) => partLean i p)
  let names := parts.map fun (_, i) => s!"shippedRows{i}"
  let lines := String.join (rows.zipIdx.map fun (c, i) =>
    s!"{if i == 0 then "info: " else ""}{c.row.line}\n")
  "import Dsig.ConcreteSecurity.BinPcsPlan

/-!
# `BinPcs`: the shipped shapes

Generated by `cost-model plan-table-write` (`dsig-v2/lean`, `Dsig.Cost.PlanTable`) from the
measurement table `crates/dsig-binfield/examples/binpcs_plan_table.tsv`, with
`crates/dsig-binfield/src/pcs_plan_rows.rs`; do not edit. Every row is a valid shape that meets
its target under the accounting of `Dsig.ConcreteSecurity.BinPcsPlan` and misses it with one
query fewer, by kernel reduction in parts of " ++ toString partRows ++ " rows, and so has the verifier statement
`Row.OpeningSound`. The lines pinned at the end are recomputed from the Rust table by
`crates/dsig-binfield/tests/lean_binpcs_plan.rs`.
-/

namespace Dsig.ConcreteSecurity.BinPcsPlan

set_option exponentiation.threshold 4096

" ++ partsLean ++ "
/-- The plan table, `crates/dsig-binfield/src/pcs_plan_rows.rs` (`BIN_PLANS`), in its order. -/
def shippedRows : List Row :=
  " ++ " ++ ".intercalate names ++ "

/-- Every row of the plan table is a valid shape that meets its target. -/
theorem shippedRows_meet : shippedRows.all Row.meets = true := by
  simp only [shippedRows, List.all_append, " ++ ", ".intercalate (names.map (· ++ "_meet")) ++ ", Bool.and_self]

/-- On every row of the plan table, one query fewer misses the target. -/
theorem shippedRows_tight : shippedRows.all Row.tight = true := by
  simp only [shippedRows, List.all_append, " ++ ", ".intercalate (names.map (· ++ "_tight")) ++ ", Bool.and_self]

/-- At every row of the plan table, under `[CWYZ26]` at the row's shape, the verifier accepts a
claim false on every list member on at most `2^-184` (classical) or `2^-256` (QROM) of its coins
and grinding words. -/
theorem shippedRows_opening_sound : ∀ r ∈ shippedRows, r.OpeningSound :=
  rows_opening_sound shippedRows shippedRows_meet

#assert_std_axioms shippedRows_meet shippedRows_tight shippedRows_opening_sound

/--
" ++ lines ++ "-/
#guard_msgs in
#eval IO.println (\"\\n\".intercalate (shippedRows.map Row.line))

end Dsig.ConcreteSecurity.BinPcsPlan
"

/-- The shapes the measurement table times, per size and target: the legacy shape and each rate's
byte-optimal shape without grinding, as `size target label rate:folds:final:pow` lines (the
`measure` mode of `examples/binpcs_plan_table.rs` reads them). -/
def shapeLines (lo hi : Nat) : List String :=
  let shape := fun (r : Row) => s!"{r.logInvRate}:{",".intercalate (r.folds.map toString)}:{r.finalVars}:{r.powBits}"
  (List.range (hi + 1 - lo)).flatMap fun i =>
    let n := lo + i
    [Target.classical128, .qrom128].flatMap fun t =>
      let legacyLine := (legacy n t).toList.map fun r => s!"{n}\t{targetCode t}\tlegacy\t{shape r}"
      legacyLine ++ (List.range 4).filterMap fun j =>
        (bestSchedule n t (j + 1) 0).map fun (r, _) => s!"{n}\t{targetCode t}\trate{j + 1}\t{shape r}"

/-- For each row of a table, the schedule at its rate and grinding whose shortest path charges a
later stage's fibers exactly (`2^k` symbols less one per fiber of the stage before, as the wire
does), when it has fewer expected bytes than the row: the bytes the stage cost's simplification
leaves on the table. -/
def exactGaps (rows : List Row) : List (Row × Float × Row × Float) :=
  rows.filterMap fun r => do
    let (s, b) ← bestScheduleWith (witnesses r.bitVars r.logInvRate) r.bitVars r.target r.logInvRate
      r.powBits (exact := true)
    let e := expected r
    if b < e then some (r, e, s, b) else none

/-- The table: per target (classical, then QROM) and size, the rule's row and its note. -/
def table (m : Measurements) : Except String (List Chosen) :=
  -- The witnesses of a size and rate serve both targets; each is found when first asked.
  let wits : Array (Array (Thunk (Array (Option Witness)))) := sizes.toArray.map fun n =>
    (List.range 4).toArray.map fun i => Thunk.mk fun _ => witnesses n (i + 1)
  [Target.classical128, .qrom128].flatMap (fun t => sizes.map (t, ·)) |>.mapM fun (t, n) => do
    let some (r, e, cls) := choose m (fun rate => (wits[n - 13]![rate - 1]!).get) n t | throw s!"no row for n = {n}, {targetCode t}"
    let some base := legacy n t | throw s!"no legacy shape for n = {n}, {targetCode t}"
    let b := expected base
    return ⟨r, s!"n = {n}, {targetCode t}: {fixed b 0} -> {fixed e 0} expected bytes ({fixed (100.0 * (e / b - 1.0)) 1 true}%), times of n = {cls}"⟩

end Dsig.Cost.PlanTable
