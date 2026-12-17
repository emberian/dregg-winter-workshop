import Dsig.Cost.Hiding
import Dsig.Cost.PlanTable
import Dsig.Cost.Profile
import Dsig.Cost.LevelRates

/-!
`cost-model`: the Lean cost model of the proof system, run compiled.

* `cost-model rows`: sizes every pinned `BinPcs` row again from its shape (`sizeRow`) and prints
  each row that differs; the acceptance test of the sizer.
* `cost-model plan-table-write`: writes the transparent plan table (`Dsig.Cost.PlanTable`) from
  the measurement table, both `crates/dsig-binfield/src/pcs_plan_rows.rs` and
  `Dsig/ConcreteSecurity/BinPcsShipped.lean`; run from `dsig-v2/lean`.
* `cost-model plan-table-exact`: each shipped row whose rate and grinding have a schedule with
  fewer expected bytes when the shortest path charges a later stage's fibers as the wire does.
* `cost-model plan-table-shapes from to`: the shapes the measurement table times, one line each,
  for `cargo run --release -p dsig-binfield --example binpcs_plan_table -- measure`.
* `cost-model profile from to`: per size, today's shipped rows (`classical128`, `qrom128`) and the
  `common128` rows by destination (`Dsig.Cost.Profile`: `chain`, `offchain`), each with expected
  bytes, one-core prover time, the opening's Solana compute units and upload transactions and its
  calldata gas; and the hiding lead of each destination with its data bits.
* `cost-model profile-rows-write from to`: writes those `common128` rows, transparent and hiding,
  as `Dsig/ConcreteSecurity/CommonRows.lean` with their `meets` and `tight` checks and pinned lines,
  and as the Rust tables `crates/dsig-binfield/src/pcs_common_rows.rs`.
* `cost-model levels [from to]`: per size (default `2^26` to `2^30`) and target (`classical128`,
  `qrom128`), the shipped row's stages at single rates and split into segments of decreasing rate
  (`Dsig.Cost.LevelRates`, the accounting of `Dsig.ConcreteSecurity.BinPcsLevels`): expected bytes,
  one-core encode, opening and grinding times, the hiding data capacity, and each segment's rate,
  folds, agreement, list bound, queries and grinding.
* `cost-model levels-best from to`: per size, target (`classical128`, `qrom128`, `common128`) and
  destination (`Dsig.Cost.Profile`), the single-rate row `bestFor` chooses and the per-level split
  of its stages with the least score (`LevelRates.bestLevel`), each with its score.
* `cost-model hiding [from] [to]`: per size and target, the hiding plan of today (the transparent
  row) and the best valid hiding plan for each first fold `5..8`: data bits, expected opening
  bytes at one claim, the row.
-/

open Dsig.Cost Dsig.ConcreteSecurity.BinPcsPlan

def targetName (t : Target) : String := t.code

def candLine (c : Candidate) : String :=
  s!"{c.dataBits}\t{c.bytes.round.toUInt64}\t{c.plan.opening.row.line}"

def rowsCmd : IO UInt32 := do
  let pinned := shippedRows ++ semTurnRows ++ semCompactRows
  let mut bad := 0
  for r in pinned do
    let s := sizeRow r.bitVars r.target r.logInvRate r.folds r.finalVars r.powBits
    if s != some r then
      bad := bad + 1
      IO.println s!"differs: {r.line} sized {(s.map Row.line).getD "none"}"
  IO.println s!"{pinned.length} pinned rows, {bad} differ"
  return if bad = 0 then 0 else 1

def hidingCmd (lo hi : Nat) : IO UInt32 := do
  IO.println "n\ttarget\tf0\tdata_bits\tcapacity\texp_bytes\trow"
  for n in [lo:hi+1] do
    for t in [Target.classical128, .qrom128] do
      let cap := fun (c : Candidate) => (c.dataBits.toFloat / (2 ^ n : Nat).toFloat * 1000).round / 10
      match inherited n t with
      | some c => IO.println s!"{n}\t{targetName t}\tnow\t{c.dataBits}\t{cap c}\t{c.bytes.round.toUInt64}\t{c.plan.opening.row.line}"
      | none => IO.println s!"{n}\t{targetName t}\tnow\tnone"
      for f0 in [5, 6, 7, 8] do
        match bestHiding n t f0 with
        | some c => IO.println s!"{n}\t{targetName t}\t{f0}\t{c.dataBits}\t{cap c}\t{c.bytes.round.toUInt64}\t{c.plan.opening.row.line}"
        | none => IO.println s!"{n}\t{targetName t}\t{f0}\tnone"
  return 0

def hidingRowsCmd (lo hi : Nat) : IO UInt32 := do
  IO.println "n\ttarget\tdata_bits\tcapacity\texp_bytes\tinherited_data\tinherited_bytes\trow"
  for n in [lo:hi+1] do
    for t in [Target.classical128, .qrom128] do
      let now := inherited n t
      let nowS := match now with
        | some c => s!"{c.dataBits}\t{c.bytes.round.toUInt64}"
        | none => "-\t-"
      for c in hidingRows n t do
        let cap := (c.dataBits.toFloat / (2 ^ n : Nat).toFloat * 1000).round / 10
        IO.println s!"{n}\t{targetName t}\t{c.dataBits}\t{cap}\t{c.bytes.round.toUInt64}\t{nowS}\t{c.plan.opening.row.line}"
  return 0

def targetCtor : Target → String := PlanTable.leanTarget

def targetRust : Target → String := PlanTable.rustTarget

def rowLean (r : Row) : String :=
  s!"⟨{r.bitVars}, {targetCtor r.target}, {r.logInvRate}, {r.folds}, {r.finalVars}, {r.powBits}, {r.agreement}, {r.mcaM}, {r.mcaD}, {r.queries}⟩"

def rowRust (r : Row) : String :=
  s!"    BinPlan \{ bit_vars: {r.bitVars}, target: {targetRust r.target}, log_inv_rate: {r.logInvRate}, folds: &{r.folds}, final_vars: {r.finalVars}, pow_bits: {r.powBits}, agreement: {r.agreement}, mca_m: {r.mcaM}, mca_d: {r.mcaD}, queries: {r.queries} },"

def listLean (rows : List Row) : String :=
  "  [ " ++ ",\n    ".intercalate (rows.map rowLean) ++ " ]"

def generated : String := "Generated by `lake exe cost-model hiding-rows-write` (`dsig-v2/lean/CostMain.lean`); do not edit."

/-- Rows per kernel check: each row's `meets` and `tight` cost about 15 MB of the check's memory,
and a module stays under 2 GB. -/
def partRows : Nat := 15

def chunks {α} (xs : List α) (k : Nat) : List (List α) :=
  if _h : xs.length ≤ k ∨ k = 0 then [xs] else xs.take k :: chunks (xs.drop k) k
termination_by xs.length
decreasing_by simp_all; omega

def partLean (i : Nat) (rows : List Row) : String :=
  s!"/-- Part {i} of `hidingRows`. -/
def hidingRows{i} : List Row :=
{listLean rows}

set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem hidingRows{i}_check : hidingRows{i}.all (fun r => r.meets && r.tight) = true := by
  decide +kernel"

def mainModule (rows : List Row) : String :=
  let parts := (chunks rows partRows).zipIdx
  let partsLean := "\n\n".intercalate (parts.map fun (p, i) => partLean i p)
  let names := parts.map fun (_, i) => (s!"hidingRows{i}", s!"hidingRows{i}_check")
  s!"import Dsig.ConcreteSecurity.BinPcsPlan
import Dsig.Cost.Opening

/-!
# The hiding plan's rows: a first fold of its own per size

{generated}

A hiding table of `2^n` bits (`UniformPlan`, the single hiding opening) has taken the transparent
plan row of its size, whose first fold `f0` fixes how much of the table is data: the last 16 of the
`2^f0` rows are uniform and every other row starts with a pad block. These rows give each size its
own first folds (ember approved the change, 2026-12-17), chosen by `Dsig.Cost.hidingRows`: per size
and target, the rows to try in order. The first is the lead: the largest data capacity among the
schedules within one percent of the fewest expected opening bytes at the size's transparent rate and
grinding. Each further row holds more data than every row before it, at more bytes, but no more than
the next size's lead: a table it holds would otherwise go up a size, to more bytes and twice the
committed bits.

* `hidingRows_check`: every row meets its target under the accounting of `BinPcsPlan` and misses it
  with one query fewer, by kernel reduction in parts of fifteen rows; so every row has the verifier statement
  `Row.OpeningSound` (`hidingRows_opening`).
* `hidingRows_layout`: every row's hiding plan is `HidingPlan.valid` with 16 uniform rows.

The lines pinned at the end are recomputed from the Rust table
(`crates/dsig-binfield/src/pcs_uniform_rows.rs`, `HIDING_ROWS`) by
`crates/dsig-binfield/tests/lean_binpcs_plan.rs`.
-/

namespace Dsig.ConcreteSecurity.BinPcsPlan

set_option exponentiation.threshold 4096

{partsLean}

/-- The hiding plan's rows, per size and target in the order they are tried. -/
def hidingRows : List Row :=
  {" ++ ".intercalate (names.map (·.1))}

theorem hidingRows_check : hidingRows.all (fun r => r.meets && r.tight) = true := by
  simp only [hidingRows, List.all_append, {", ".intercalate (names.map (·.2))}, Bool.and_self]

theorem hidingRows_opening (r : Row) (hr : r ∈ hidingRows) :
    r.OpeningSound ∧ r.soundness ≤ Frac.twoNeg 128 := by
  have h := List.all_eq_true.mp hidingRows_check r hr
  simp only [Bool.and_eq_true] at h
  exact ⟨Row.openingSound_of_meets h.1, Row.soundness_le_of_meets h.1⟩

theorem hidingRows_layout :
    hidingRows.all (fun r => (⟨⟨r, .merged, .full⟩, 16⟩ : Dsig.Cost.HidingPlan).valid) = true := by
  decide +kernel

#assert_std_axioms hidingRows_opening hidingRows_layout

/--
info: {"\n".intercalate (rows.map Row.line)}
-/
#guard_msgs in
#eval IO.println (\"\\n\".intercalate (hidingRows.map Row.line))

end Dsig.ConcreteSecurity.BinPcsPlan
"

def rustModule (rows : List Row) : String :=
  s!"//! The hiding plan's rows (`UniformPlan`): per size and target, the shapes a hiding table tries
//! in order, each with a first fold of its own.
//!
//! {generated}
//! Lean `Dsig.ConcreteSecurity.HidingRows` proves every row meets its target and misses it with
//! one query fewer, and that its hiding plan is valid; `tests/lean_binpcs_plan.rs` holds this
//! table to the Lean lines.

use super::BinPlan;
use crate::pcs::BinTarget::\{Classical128, Qrom128};

pub const HIDING_ROWS: &[BinPlan] = &[
{"\n".intercalate (rows.map rowRust)}
];
"

def hidingRowsWriteCmd (lo hi : Nat) : IO UInt32 := do
  let candsOf := fun (t : Target) => (List.range (hi + 2 - lo)).map fun i => allCandidates (lo + i) t
  let cc := candsOf .classical128
  let cq := candsOf .qrom128
  let mut rows : List Row := []
  for i in [0:hi+1-lo] do
    for cands in [cc, cq] do
      rows := rows ++ (hidingRowsFrom (cands.getD i []) (cands.getD (i + 1) [])).map (·.plan.opening.row)
  IO.FS.writeFile "Dsig/ConcreteSecurity/HidingRows.lean" (mainModule rows)
  IO.FS.writeFile "../crates/dsig-binfield/src/pcs_uniform_rows.rs" (rustModule rows)
  IO.println s!"{rows.length} rows"
  return 0

def bestCmd (lo hi : Nat) (t : Target) (rate : Nat) (pows : List Nat) : IO UInt32 := do
  IO.println "n\tpow\texp_bytes\trow"
  for n in [lo:hi+1] do
    for pow in pows do
      match PlanTable.bestScheduleWith (PlanTable.witnesses n rate) n t rate pow (exact := true) with
      | some (r, b) => IO.println s!"{n}\t{pow}\t{b.round.toUInt64}\t{r.line}"
      | none => IO.println s!"{n}\t{pow}\tnone"
  return 0

/-! ## The common profile by destination -/

open Dsig.Cost.Profile in
def profileCmd (lo hi : Nat) : IO UInt32 := do
  let out ← IO.getStdout
  for n in [lo:hi+1] do
    let today := fun (t : Target) => (shippedRow n t).map fun r =>
      (r, ((⟨r, .merged, .full⟩ : Opening).expectedBytes 1).total)
    IO.println (line s!"{n}\ttoday-classical128" (today .classical128))
    IO.println (line s!"{n}\ttoday-qrom128" (today .qrom128))
    for d in [Destination.chain, Destination.offchain] do
      IO.println (line s!"{n}\tcommon128-{d.code}" (bestFor d n .common128))
      match hidingLead d n .common128 with
      | some c => IO.println (line s!"{n}\tcommon128-{d.code}-hiding data_bits={c.dataBits}" (some (c.plan.opening.row, c.bytes)))
      | none => IO.println s!"{n}\tcommon128-{d.code}-hiding\tnone"
    match (inherited n .classical128, leadOf (allCandidates n .classical128)) with
    | (some a, some b) =>
      IO.println (line s!"{n}\ttoday-hiding-inherited data_bits={a.dataBits}" (some (a.plan.opening.row, a.bytes)))
      IO.println (line s!"{n}\ttoday-hiding-own-fold data_bits={b.dataBits}" (some (b.plan.opening.row, b.bytes)))
    | _ => pure ()
    out.flush
  return 0

def commonPart (name : String) (i : Nat) (rows : List Row) : String :=
  s!"/-- Part {i} of `{name}`. -/
def {name}{i} : List Row :=
{listLean rows}

set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem {name}{i}_check : {name}{i}.all (fun r => r.meets && r.tight) = true := by
  decide +kernel"

def commonSet (name doc : String) (rows : List Row) : String :=
  let parts := (chunks rows partRows).zipIdx
  let names := parts.map fun (_, i) => (s!"{name}{i}", s!"{name}{i}_check")
  "\n\n".intercalate (parts.map fun (p, i) => commonPart name i p) ++ s!"

/-- {doc} -/
def {name} : List Row :=
  {" ++ ".intercalate (names.map (·.1))}

theorem {name}_check : {name}.all (fun r => r.meets && r.tight) = true := by
  simp only [{name}, List.all_append, {", ".intercalate (names.map (·.2))}, Bool.and_self]

theorem {name}_opening (r : Row) (hr : r ∈ {name}) : r.OpeningSound := by
  have h := List.all_eq_true.mp {name}_check r hr
  simp only [Bool.and_eq_true] at h
  exact Row.openingSound_of_meets h.1

/--
info: {"\n".intercalate (rows.map Row.line)}
-/
#guard_msgs in
#eval IO.println (\"\\n\".intercalate ({name}.map Row.line))"

/-- The Rust table `crates/dsig-binfield/src/pcs_common_rows.rs`: the four sets of
`CommonRows.lean`, in the same order, as `BinPlan` constants. -/
def commonRust (lo hi : Nat) (sets : List (String × String × List Row)) : String :=
  let consts := sets.map fun (name, doc, rows) =>
    s!"/// {doc}\npub const {name}: &[BinPlan] = &[\n{"\n".intercalate (rows.map rowRust)}\n];"
  s!"//! The common profile's rows by destination (`BinTarget::Common128`): per size, the row a proof
//! posted to or verified on a chain takes and the row a proof only folded or joined off chain takes,
//! transparent and hiding.
//!
//! Generated by `lake exe cost-model profile-rows-write {lo} {hi}` (`dsig-v2/lean/CostMain.lean`); do not edit.
//! Lean `Dsig.ConcreteSecurity.CommonRows` proves every row meets `common128` and misses it with
//! one query fewer, and that every hiding row's plan is valid; `tests/lean_binpcs_plan.rs` holds
//! these tables to the Lean lines.

use super::BinPlan;
use crate::pcs::BinTarget::Common128;

{"\n\n".intercalate consts}
"

open Dsig.Cost.Profile in
def profileRowsWriteCmd (lo hi : Nat) : IO UInt32 := do
  let sizes := (List.range (hi + 1 - lo)).map (lo + ·)
  let transparent := fun (d : Destination) => sizes.filterMap fun n => (bestFor d n .common128).map (·.1)
  let hidingOf := fun (d : Destination) =>
    let cs := (List.range (hi + 2 - lo)).map fun i => hidingFor d (lo + i) .common128
    (List.range (hi + 1 - lo)).flatMap fun i =>
      (hidingRowsFrom (cs.getD i []) (cs.getD (i + 1) [])).map (·.plan.opening.row)
  let chain := transparent .chain
  let off := transparent .offchain
  let hChain := hidingOf .chain
  let hOff := hidingOf .offchain
  let body := s!"import Dsig.ConcreteSecurity.BinPcsPlan
import Dsig.Cost.Opening

/-!
# The common profile's rows, by destination

Generated by `lake exe cost-model profile-rows-write {lo} {hi}` (`dsig-v2/lean/CostMain.lean`); do not edit.

Rows of the binary-field opening at `Target.common128` (every round's error at most `2^-128` under
the accounting of `BinPcsPlan`: the Johnson radius with the `[CWYZ26]` affine fold, grinding
credited in full, 32-byte digests, no adversary query budget), `2^{lo}` to `2^{hi}` bits, chosen by
`Dsig.Cost.Profile.bestFor`: `commonChainRows` for proofs posted to or verified on a chain (fewest
bytes, one-core proving valued at 10 ms a kilobyte), `commonOffchainRows` for proofs only folded or
joined off chain (0.3 ms a kilobyte). `commonHidingChainRows` and `commonHidingOffchainRows` are the
hiding plans a size tries in order (`Dsig.Cost.hidingRowsFrom`) at those rows' rate and grinding.

Every row meets the target and misses it with one query fewer (`_check`, by kernel reduction), so
it has the verifier statement `Row.OpeningSound` (`_opening`), conditional as that statement is on
`CWYZ26_AffineBaseFoldSound` at the row's shape; every hiding row's plan is `HidingPlan.valid` with
16 uniform rows (`commonHiding_layout`).

The same command writes the Rust tables (`crates/dsig-binfield/src/pcs_common_rows.rs`); the lines
pinned after each set are recomputed from them by `crates/dsig-binfield/tests/lean_binpcs_plan.rs`.
-/

namespace Dsig.ConcreteSecurity.BinPcsPlan

set_option exponentiation.threshold 4096

{commonSet "commonChainRows" "Transparent rows for proofs that go on a chain, one a size." chain}

{commonSet "commonOffchainRows" "Transparent rows for proofs that stay off chain, one a size." off}

{commonSet "commonHidingChainRows" "Hiding rows for proofs that go on a chain, per size in the order they are tried." hChain}

{commonSet "commonHidingOffchainRows" "Hiding rows for proofs that stay off chain, per size in the order they are tried." hOff}

theorem commonHiding_layout :
    (commonHidingChainRows ++ commonHidingOffchainRows).all
      (fun r => (⟨⟨r, .merged, .full⟩, 16⟩ : Dsig.Cost.HidingPlan).valid) = true := by
  decide +kernel

#assert_std_axioms commonChainRows_opening commonOffchainRows_opening commonHidingChainRows_opening
  commonHidingOffchainRows_opening commonHiding_layout

end Dsig.ConcreteSecurity.BinPcsPlan
"
  IO.FS.writeFile "Dsig/ConcreteSecurity/CommonRows.lean" body
  IO.FS.writeFile "../crates/dsig-binfield/src/pcs_common_rows.rs" (commonRust lo hi
    [("COMMON_CHAIN_ROWS", "Transparent rows for proofs that go on a chain, one a size.", chain),
     ("COMMON_OFFCHAIN_ROWS", "Transparent rows for proofs that stay off chain, one a size.", off),
     ("COMMON_HIDING_CHAIN_ROWS", "Hiding rows for proofs that go on a chain, per size in the order they are tried.", hChain),
     ("COMMON_HIDING_OFFCHAIN_ROWS", "Hiding rows for proofs that stay off chain, per size in the order they are tried.", hOff)])
  IO.println s!"{chain.length} chain, {off.length} offchain, {hChain.length} hiding chain, {hOff.length} hiding offchain rows"
  return 0


def parseTarget : String → Target
  | "q" => .qrom128
  | "q148" => .qrom148
  | "common128" => .common128
  | _ => .classical128

def planTableWriteCmd : IO UInt32 := do
  let src ← IO.FS.readFile "../crates/dsig-binfield/examples/binpcs_plan_table.tsv"
  match PlanTable.table (PlanTable.parseMeasurements src) with
  | .error e => IO.eprintln e; return 1
  | .ok rows =>
    IO.FS.writeFile "../crates/dsig-binfield/src/pcs_plan_rows.rs" (PlanTable.rustModule rows)
    IO.FS.writeFile "Dsig/ConcreteSecurity/BinPcsShipped.lean" (PlanTable.leanModule rows)
    for c in rows do IO.println c.note
    IO.println s!"wrote {rows.length} rows"
    return 0

def levelsCmd (lo hi : Nat) : IO UInt32 := do
  let out ← IO.getStdout
  IO.println LevelRates.header
  for n in [lo:hi+1] do
    for t in [Target.classical128, .qrom128] do
      for p in LevelRates.candidates n t do
        IO.println (LevelRates.line n t p)
      out.flush
  return 0

open Dsig.Cost.Profile (Destination) in
def levelsBestCmd (lo hi : Nat) : IO UInt32 := do
  let out ← IO.getStdout
  IO.println s!"dest\tscore_k\t{LevelRates.header}"
  for n in [lo:hi+1] do
    for t in [Target.classical128, .qrom128, .common128] do
      for d in [Destination.chain, .offchain] do
        match LevelRates.bestLevel d n t with
        | none => IO.println s!"{d.code}\t-\t{n}\t{t.code}\tnone"
        | some (single, split) =>
          let emit := fun (p : LevelRates.Priced) =>
            IO.println s!"{d.code}\t{(LevelRates.score d p / 1000).round.toUInt64}\t{LevelRates.line n t p}"
          emit single
          match split with
          | some p => emit p
          | none => IO.println s!"{d.code}\t-\t{n}\t{t.code}\tno split meets"
        out.flush
  return 0

def main (args : List String) : IO UInt32 := do
  match args with
  | ["rows"] => rowsCmd
  | ["hiding"] => hidingCmd 18 32
  | ["hiding", a, b] => hidingCmd a.toNat! b.toNat!
  | ["hiding-rows", a, b] => hidingRowsCmd a.toNat! b.toNat!
  | ["hiding-rows-write"] => hidingRowsWriteCmd 18 39
  | ["levels"] => levelsCmd 26 30
  | ["levels", a, b] => levelsCmd a.toNat! b.toNat!
  | ["levels-best", a, b] => levelsBestCmd a.toNat! b.toNat!
  | ["profile", a, b] => profileCmd a.toNat! b.toNat!
  | ["profile-rows-write", a, b] => profileRowsWriteCmd a.toNat! b.toNat!
  | ["plan-table-write"] => planTableWriteCmd
  | ["plan-table-exact"] => do
    let gaps := PlanTable.exactGaps shippedRows
    for (r, e, s, b) in gaps do
      IO.println s!"{r.line} exp={PlanTable.fixed e 0} -> {s.line} exp={PlanTable.fixed b 0} ({PlanTable.fixed (100.0 * (b / e - 1.0)) 2 true}%)"
    IO.println s!"{gaps.length} of {shippedRows.length} rows have a cheaper schedule at their rate and grinding"
    return 0
  | ["plan-table-shapes", a, b] => do
    for l in PlanTable.shapeLines a.toNat! b.toNat! do IO.println l
    return 0
  | "best" :: a :: b :: t :: rate :: pows => bestCmd a.toNat! b.toNat! (parseTarget t) rate.toNat! (pows.map String.toNat!)
  | _ => IO.eprintln "usage: cost-model rows | plan-table-write | plan-table-shapes from to | plan-table-exact | hiding [from to] | hiding-rows from to | levels [from to] | levels-best from to | profile from to | hiding-rows-write | best from to c|q rate pow..."; return 2
