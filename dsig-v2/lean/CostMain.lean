import Dsig.Cost.Hiding
import Dsig.Cost.PlanTable
import Dsig.Cost.Profile
import Dsig.Cost.LevelRates
import Dsig.Cost.FieldWidth
import Dsig.ConcreteSecurity.CommonRows
import Dsig.Cost.Join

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
* `cost-model profile from to`: per size, today's shipped row (Everyday80 on `classical128` rows,
  48-byte digests) and, by destination (`Dsig.Cost.Profile`: `chain`, `offchain`), the rows and
  hiding leads of `everyday80`, `common128` and `classical128`: one-core prover time, and at 32, 40
  and 48-byte digests the expected bytes, the opening's Solana compute units and upload
  transactions and its calldata gas.
* `cost-model field-width from to`: the challenge field's least width per row set and size, and at
  192, 256 and 320 bits the least query count meeting the tier or the term that rules it out, with
  the bytes at that symbol width (`Dsig.Cost.FieldWidth`); the largest numerator a term outside the
  opening may have per tier and width, and those terms' numerators.
* `cost-model join`: the bits of a receipt that joins several proofs, by public inputs, by a claim
  that crosses proofs with and without terminal checks and seals, by the naive union and by a
  recursion tree, at Classical128 and Everyday80 (`Dsig.Cost.Join`).
* `cost-model profile-grind from to`: chain rows of `everyday80` and `common128` at most 16, 24 and
  30 grinding bits, on a 12-core prover and on a single-thread one.
* `cost-model profile-rows-write from to`: writes the `common128` rows, transparent and hiding,
  as `Dsig/ConcreteSecurity/CommonRows.lean` and `crates/dsig-binfield/src/pcs_common_rows.rs`.
* `cost-model everyday-rows-write from to`: the same for `everyday80`, as
  `Dsig/ConcreteSecurity/EverydayRows.lean` and `crates/dsig-binfield/src/pcs_everyday_rows.rs`.
* `cost-model shaped-rows-write`: writes the rows of the openings whose shape a protocol chose for
  itself (`shapedSets`), as `Dsig/ConcreteSecurity/ShapedRows.lean` and
  `crates/dsig-binfield/src/pcs_shaped_rows.rs`.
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
  have h128 := List.all_eq_true.mp
    (by decide : hidingRows.all (fun r => decide (128 ≤ r.soundnessBits)) = true) r hr
  exact ⟨Row.openingSound_of_meets h.1, Row.soundness_le_of_meets h.1 (of_decide_eq_true h128)⟩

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
    let today := (shippedRow n .classical128).map fun r =>
      (r, ((⟨r, .merged, .full⟩ : Opening).expectedBytes 1).total)
    IO.println (line s!"{n}\ttoday(everyday80-on-classical128)" today)
    for d in [Destination.chain, Destination.offchain] do
      for t in [Target.everyday80, .common128, .classical128] do
        IO.println (line s!"{n}\t{t.code}-{d.code}" (bestFor d n t))
        match hidingLead d n t with
        | some c => IO.println (line s!"{n}\t{t.code}-{d.code}-hiding data_bits={c.dataBits}" (some (c.plan.opening.row, c.bytes)))
        | none => IO.println s!"{n}\t{t.code}-{d.code}-hiding\tnone"
    out.flush
  return 0

/-- Chain rows by the grinding a prover can spend: at most 16, 24 or 30 bits, on a 12-core box
(`grindThreadsBox`) and on a single-thread or Wasm prover (`grindThreadsBrowser`). -/
def profileGrindCmd (lo hi : Nat) : IO UInt32 := do
  let out ← IO.getStdout
  for n in [lo:hi+1] do
    for t in [Target.everyday80, .common128] do
      for (who, threads) in [("box", Dsig.Cost.Profile.grindThreadsBox), ("browser", Dsig.Cost.Profile.grindThreadsBrowser)] do
        for cap in [16, 24, 30] do
          let pows := Dsig.Cost.Profile.grindLevels.filter (· ≤ cap)
          match Dsig.Cost.Profile.bestFor .chain n t pows threads with
          | some (r, b) =>
            IO.println (Dsig.Cost.Profile.line s!"{n}\t{t.code}-chain-{who}-pow<={cap} prover_wall_ms={Dsig.Cost.Profile.proverPs r threads / 1000000000}" (some (r, b)) [32])
          | none => IO.println s!"{n}\t{t.code}-chain-{who}-pow<={cap}\tnone"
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

/-- A Rust table of row sets (`crates/dsig-binfield/src/pcs_*_rows.rs`), as `BinPlan` constants in
the Lean module's order. -/
def rowsRust (cmd moduleName rustTarget header : String)
    (sets : List (String × String × List Row)) : String :=
  let consts := sets.map fun (name, doc, rows) =>
    s!"/// {doc}\npub const {name}: &[BinPlan] = &[\n{"\n".intercalate (rows.map rowRust)}\n];"
  s!"{header}
//!
//! Generated by `lake exe cost-model {cmd}` (`dsig-v2/lean/CostMain.lean`); do not edit.
//! Lean `Dsig.ConcreteSecurity.{moduleName}` proves every row meets its target and misses it with
//! one query fewer{if moduleName == "ShapedRows" then "" else ", and that every hiding row's plan is valid"}; `tests/lean_binpcs_plan.rs` holds
//! these tables to the Lean lines.

use super::BinPlan;
use crate::pcs::BinTarget::{rustTarget};

{"\n\n".intercalate consts}
"

/-- One target's rows by destination, transparent and hiding, written as a Lean module (checked
by the kernel, lines pinned) and a Rust table. -/
def destinationRowsWrite (t : Target) (cmd moduleName rustFile lean rust doc rustHeader : String)
    (lo hi : Nat) : IO UInt32 := do
  let sizes := (List.range (hi + 1 - lo)).map (lo + ·)
  let transparent := fun (d : Destination) =>
    sizes.filterMap fun n => (Dsig.Cost.Profile.bestFor d n t).map (·.1)
  let hidingOf := fun (d : Destination) =>
    let cs := (List.range (hi + 2 - lo)).map fun i => Dsig.Cost.Profile.hidingFor d (lo + i) t
    (List.range (hi + 1 - lo)).flatMap fun i =>
      (hidingRowsFrom (cs.getD i []) (cs.getD (i + 1) [])).map (·.plan.opening.row)
  let chain := transparent .chain
  let off := transparent .offchain
  -- A chain row never comes out bigger than the row it replaces (today's shipped row of its size).
  for r in chain do
    if let some old := shippedRow r.bitVars .classical128 then
      let b := ((⟨r, .merged, .full⟩ : Opening).expectedBytes 1).total
      let b0 := ((⟨old, .merged, .full⟩ : Opening).expectedBytes 1).total
      if b > b0 then IO.eprintln s!"chain row larger than today's at 2^{r.bitVars}: {b} > {b0}"
  let hChain := hidingOf .chain
  let hOff := hidingOf .offchain
  let docs := ["Transparent rows for proofs that go on a chain, one a size.",
    "Transparent rows for proofs that stay off chain, one a size.",
    "Hiding rows for proofs that go on a chain, per size in the order they are tried.",
    "Hiding rows for proofs that stay off chain, per size in the order they are tried."]
  let leanNames := [s!"{lean}ChainRows", s!"{lean}OffchainRows", s!"{lean}HidingChainRows", s!"{lean}HidingOffchainRows"]
  let rustNames := [s!"{rust}_CHAIN_ROWS", s!"{rust}_OFFCHAIN_ROWS", s!"{rust}_HIDING_CHAIN_ROWS", s!"{rust}_HIDING_OFFCHAIN_ROWS"]
  let sets := [chain, off, hChain, hOff]
  let leanSets := "\n\n".intercalate ((List.range 4).map fun i =>
    commonSet (leanNames.getD i "") (docs.getD i "") (sets.getD i []))
  let body := s!"import Dsig.ConcreteSecurity.BinPcsPlan
import Dsig.Cost.Opening

/-!
{doc}

Generated by `lake exe cost-model {cmd} {lo} {hi}` (`dsig-v2/lean/CostMain.lean`); do not edit.

Rows `2^{lo}` to `2^{hi}` bits, chosen by `Dsig.Cost.Profile.bestFor`: `{lean}ChainRows` for proofs
posted to or verified on a chain (fewest bytes within `chainProverCap` times the fastest row's
one-core prover time), `{lean}OffchainRows` for proofs only folded or joined off chain (bytes and
prover time exchanged at 0.3 ms a kilobyte).
`{lean}HidingChainRows` and `{lean}HidingOffchainRows` are the hiding plans a size tries in order
(`Dsig.Cost.hidingRowsFrom`) at those rows' rate and grinding.

Every row meets the target and misses it with one query fewer (`_check`, by kernel reduction), so
it has the verifier statement `Row.OpeningSound` (`_opening`), conditional as that statement is on
`CWYZ26_AffineBaseFoldSound` at the row's shape; every hiding row's plan is `HidingPlan.valid` with
16 uniform rows (`{lean}Hiding_layout`). The same command writes the Rust tables
(`crates/dsig-binfield/src/{rustFile}`); the lines pinned after each set are recomputed from them by
`crates/dsig-binfield/tests/lean_binpcs_plan.rs`.
-/

namespace Dsig.ConcreteSecurity.BinPcsPlan

set_option exponentiation.threshold 4096

{leanSets}

theorem {lean}Hiding_layout :
    ({lean}HidingChainRows ++ {lean}HidingOffchainRows).all
      (fun r => (⟨⟨r, .merged, .full⟩, 16⟩ : Dsig.Cost.HidingPlan).valid) = true := by
  decide +kernel

#assert_std_axioms {lean}ChainRows_opening {lean}OffchainRows_opening {lean}HidingChainRows_opening
  {lean}HidingOffchainRows_opening {lean}Hiding_layout

end Dsig.ConcreteSecurity.BinPcsPlan
"
  IO.FS.writeFile s!"Dsig/ConcreteSecurity/{moduleName}.lean" body
  IO.FS.writeFile s!"../crates/dsig-binfield/src/{rustFile}" (rowsRust s!"{cmd} {lo} {hi}" moduleName (targetRust t) rustHeader
    ((List.range 4).map fun i => (rustNames.getD i "", docs.getD i "", sets.getD i [])))
  IO.println s!"{chain.length} chain, {off.length} offchain, {hChain.length} hiding chain, {hOff.length} hiding offchain rows"
  return 0

def profileRowsWriteCmd (lo hi : Nat) : IO UInt32 :=
  destinationRowsWrite .common128 "profile-rows-write" "CommonRows" "pcs_common_rows.rs" "common" "COMMON"
    "# The common profile's rows, by destination

Rows of the binary-field opening at `Target.common128` (every round's error at most `2^-128` under
the accounting of `BinPcsPlan`: the Johnson radius with the `[CWYZ26]` affine fold, grinding
credited in full, 32-byte digests, no adversary query budget). A comparison profile; no deployment
defaults to it."
    "//! The common profile's rows by destination (`BinTarget::Common128`): per size, the row a proof
//! posted to or verified on a chain takes and the row a proof only folded or joined off chain takes,
//! transparent and hiding." lo hi

def everydayRowsWriteCmd (lo hi : Nat) : IO UInt32 :=
  destinationRowsWrite .everyday80 "everyday-rows-write" "EverydayRows" "pcs_everyday_rows.rs" "everyday" "EVERYDAY"
    "# The Everyday80 tier's own rows, by destination

Rows of the binary-field opening at `Target.everyday80`, the tier by its definition: soundness at
most `2^-80` against `2^40` quantum queries and at most `2^-104` against `2^64` classical queries
(`Row.everyday80Envelope`, both `[CDHZ25]` and ROM envelopes at 32-byte digests, grinding credited at
half), under the accounting of `BinPcsPlan` (the Johnson radius with the `[CWYZ26]` affine fold).
The default hiding tier; it ran on `classical128` rows (`2^-192` a round, 48-byte digests) before."
    "//! The Everyday80 tier's own rows by destination (`BinTarget::Everyday80`): per size, the row a
//! proof posted to or verified on a chain takes and the row a proof only folded or joined off chain
//! takes, transparent and hiding." lo hi

/-- `vars` variables in `trees` folds as even as they can be, the larger first (`even_folds`,
`panzk/crates/panzk-zkvm/src/sem_vm.rs`). -/
def evenFolds (vars trees : Nat) : List Nat :=
  (List.range trees).map fun i => vars / trees + (if i < vars % trees then 1 else 0)

/-- The folds of an opening that a Solana program checks (`SemBinPcsPolicy::keccak_params`): `5`
variables, and then those left above the final `6` in as many folds as make each `3` or `4` (or `2`,
in the smallest). -/
def l1Folds (n : Nat) : List Nat :=
  let left := n - 17
  5 :: evenFolds left (max (left / 3) ((left + 3) / 4))

/-- The folds of the opening that the last proof's table checks (`SemBinPcsPolicy::table_params` at
`LastOpening::ROOM`): `6` variables, and then at most `5` each. -/
def lastFolds (n : Nat) : List Nat :=
  let left := n - 18
  6 :: evenFolds left ((left + 4) / 5)

/-- One set of `shaped-rows-write`: its Lean and Rust names, whose shapes they are, and the shapes
`(n, target, rate, folds, final, pow)`. -/
structure ShapedSet where
  lean : String
  rust : String
  doc : String
  shapes : List (Nat × Target × Nat × List Nat × Nat × Nat)

def shapedSets : List ShapedSet :=
  let sizes := (List.range 22).map (19 + ·)
  let small : List (Nat × Nat × List Nat × Nat) :=
    [(19, 6, [5], 8), (20, 6, [5], 9), (21, 6, [6], 9), (22, 6, [6], 10), (23, 6, [5, 3], 9), (24, 5, [6, 3], 9)]
  [ ⟨"l1EverydayRows", "L1_EVERYDAY_ROWS",
      "A batch that settles on Solana, `Everyday80` at rate `2^-4` (`Opening1::EVERYDAY`).",
      sizes.map fun n => (n, .everyday80, 4, l1Folds n, 6, 20)⟩,
    ⟨"l1EverydayLowRows", "L1_EVERYDAY_LOW_ROWS",
      "A batch in one of the smaller rooms, `Everyday80` at rate `2^-6` (`Opening1::of_room_at`).",
      sizes.map fun n => (n, .everyday80, 6, l1Folds n, 6, 20)⟩,
    ⟨"l1CommonRows", "L1_COMMON_ROWS",
      "A batch that settles on Solana, `Common128` at rate `2^-4` (`Opening1::COMMON`).",
      sizes.map fun n => (n, .common128, 4, l1Folds n, 6, 20)⟩,
    ⟨"l1CommonLowRows", "L1_COMMON_LOW_ROWS",
      "A batch in one of the smaller rooms, `Common128` at rate `2^-6` (`Opening1::of_room`).",
      sizes.map fun n => (n, .common128, 6, l1Folds n, 6, 20)⟩,
    ⟨"lastWireRows", "LAST_WIRE_ROWS",
      "A batch's proof that the last proof's table checks (`LastOpening::ROOM`).",
      sizes.map fun n => (n, .common128, 8, lastFolds n, 6, 20)⟩,
    ⟨"smallTableRows", "SMALL_TABLE_ROWS",
      "A small hiding table of the SemVM at every tier (`SMALL_TABLE_ROWS`, `COMPACT_TABLE_ROWS`).",
      ([Target.everyday80, .common128, .classical128, .qrom128].flatMap fun t =>
        small.map fun (n, r, fs, f) => (n, t, r, fs, f, 0))
      ++ [(19, .qrom128, 9, [5], 8, 16), (20, .qrom128, 9, [6], 8, 18), (21, .qrom128, 9, [6], 9, 16)]⟩,
    ⟨"paymentRows", "PAYMENT_ROWS",
      "The payments on Ethereum: the JoinSplit at `Everyday80` and the cohort (`dreggference-wire`).",
      [(20, .everyday80, 9, [6], 8, 18), (19, .qrom128, 9, [5], 8, 18)]⟩,
    ⟨"microRows", "MICRO_ROWS",
      "Hiding tables below the plan table's least size (`UniformPlan::for_slab_128`).",
      [(18, .classical128, 6, [5], 7, 21), (19, .classical128, 4, [5], 8, 8), (19, .qrom128, 5, [5], 8, 8),
        (19, .qrom148, 5, [5], 8, 8)]⟩,
    ⟨"sheetpanRows", "SHEETPAN_ROWS",
      "The keys of `dsig-sheetpan` that verify an opening (`build_step_pcs_params`, `transition::wrap`).",
      [(27, .classical128, 4, [6, 3, 3], 9, 22), (28, .classical128, 4, [6, 4, 3], 9, 22),
        (28, .classical128, 3, [6, 4], 12, 20), (29, .classical128, 3, [7, 4], 12, 20)]⟩ ]

/-- The rows of the openings whose shape a protocol chose for itself. -/
def shapedRowsWriteCmd : IO UInt32 := do
  let mut sets : List (ShapedSet × List Row) := []
  for s in shapedSets do
    let rows := s.shapes.filterMap fun (n, t, r, fs, f, p) => sizeRow n t r fs f p
    if rows.length != s.shapes.length then
      IO.eprintln s!"{s.lean}: {rows.length} rows for {s.shapes.length} shapes"
      return 1
    sets := sets ++ [(s, rows)]
  let body := s!"import Dsig.ConcreteSecurity.BinPcsPlan

/-!
# The rows of the openings whose shape a protocol chose for itself

The plan tables (`BinPcsShipped`, `EverydayRows`, `CommonRows`, `HidingRows`) have the shapes that are
best by bytes and time for a proof read by a native verifier. A protocol whose verifier pays for
something else chooses its folds, rate and grinding itself: one that hashes natively and has no field
instructions (a batch that settles on Solana, whose transcript and trees are Keccak-256), a table of
rows that checks a proof, a small table of the SemVM, a payment on Ethereum. These are the rows of
those shapes, one set a protocol.

Generated by `lake exe cost-model shaped-rows-write` (`dsig-v2/lean/CostMain.lean`, `shapedSets`); do not edit.

Every row meets the target and misses it with one query fewer (`_check`, by kernel reduction), so
it has the verifier statement `Row.OpeningSound` (`_opening`), conditional as that statement is on
`CWYZ26_AffineBaseFoldSound` at the row's shape. The accounting takes no notice of which hash the
trees have. The same command writes the Rust tables (`crates/dsig-binfield/src/pcs_shaped_rows.rs`),
which `BinPcsParams::canonical` looks shapes up in; the lines pinned after each set are recomputed from
them by `crates/dsig-binfield/tests/lean_binpcs_plan.rs`.
-/

namespace Dsig.ConcreteSecurity.BinPcsPlan

set_option exponentiation.threshold 4096

{"\n\n".intercalate (sets.map fun (s, rows) => commonSet s.lean s.doc rows)}

#assert_std_axioms {" ".intercalate (sets.map fun (s, _) => s!"{s.lean}_opening")}

end Dsig.ConcreteSecurity.BinPcsPlan
"
  IO.FS.writeFile "Dsig/ConcreteSecurity/ShapedRows.lean" body
  IO.FS.writeFile "../crates/dsig-binfield/src/pcs_shaped_rows.rs" (rowsRust "shaped-rows-write" "ShapedRows"
    "{Classical128, Common128, Everyday80, Qrom128, Qrom148}"
    "//! The rows of the openings whose shape a protocol chose for itself, one set a protocol."
    (sets.map fun (s, rows) => (s.rust, s.doc, rows)))
  IO.println s!"{(sets.map fun (_, rows) => rows.length)} rows"
  return 0

def parseTarget : String → Target
  | "q" => .qrom128
  | "q148" => .qrom148
  | "common128" => .common128
  | "e80" => .everyday80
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


open Dsig.Cost.FieldWidth in
/-- `cost-model field-width lo hi`: per row set (tier and destination) and size, the row's least
challenge-field width, and at `192`, `256` and `320` bits the least query count meeting the tier
(or the term that rules the width out) with its expected bytes at `b / 8`-byte symbols; then the
largest numerator a term outside the opening may have per tier and width, and the terms' numerators
by size. -/
def fieldWidthCmd (lo hi : Nat) : IO UInt32 := do
  let out ← IO.getStdout
  let widths := [192, 256, 320]
  let sets : List (String × List Row) :=
    [ ("e80-chain", everydayChainRows), ("e80-offchain", everydayOffchainRows),
      ("e80-hiding-chain", everydayHidingChainRows), ("e80-hiding-offchain", everydayHidingOffchainRows),
      ("common128-chain", commonChainRows), ("common128-offchain", commonOffchainRows),
      ("classical128", shippedRows.filter (·.target == .classical128)),
      ("classical128-hiding", hidingRows.filter (·.target == .classical128)),
      ("qrom128", shippedRows.filter (·.target == .qrom128)),
      ("qrom128-hiding", hidingRows.filter (·.target == .qrom128)),
      ("qrom148", (shippedRows.filter (·.target == .qrom128)).map fun r => { r with target := .qrom148 }) ]
  IO.println ("set\tn\trate\tq320\tleast_width\t" ++ "\t".intercalate (widths.map fun b => s!"w{b}"))
  for (name, rows) in sets do
    for r in rows.filter (fun r => lo ≤ r.bitVars && r.bitVars ≤ hi) do
      let cols := widths.map fun b =>
        match leastQueriesAt b r with
        | none => s!"no({bindingTerm b r})"
        | some t =>
          let row := { r with queries := t }
          let bytes := ((⟨row, .merged, .full⟩ : Opening).expectedBytes 1 row.target.digestBytes (b / 8)).total
          s!"q{t},{bytes.round.toUInt64}B"
      let lw := match leastWidth r with | some w => toString w | none => "-"
      IO.println (s!"{name}\t{r.bitVars}\t1/{2 ^ r.logInvRate}\t{(leastQueriesAt 320 r).getD 0}\t{lw}\t" ++
        "\t".intercalate cols)
    out.flush
  IO.println ("\ntier\t" ++ "\t".intercalate (widths.map fun b => s!"max_numer_w{b}"))
  for t in [Target.everyday80, .common128, .classical128, .qrom128, .qrom148] do
    IO.println (s!"{t.code}\t" ++ "\t".intercalate (widths.map fun b => toString (CoTerm.maxNumerAt b t)))
  IO.println ("\nn\tterm\tnumer\t" ++ "\t".intercalate (widths.map fun b => s!"admits_w{b}(e80,c128,c,q,q148)"))
  for n in [lo:hi+1] do
    for c in coTerms n do
      IO.println (s!"{n}\t{c.name}\t{c.numer}\t" ++ "\t".intercalate (widths.map fun b =>
        String.join ([Target.everyday80, .common128, .classical128, .qrom128, .qrom148].map fun t =>
          if c.admitsAt b t then "Y" else "n")))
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
  | ["field-width", a, b] => fieldWidthCmd a.toNat! b.toNat!
  | ["profile-grind", a, b] => profileGrindCmd a.toNat! b.toNat!
  | ["join"] => do
    for l in Dsig.Cost.Join.table do IO.println l
    return 0
  | ["profile-rows-write", a, b] => profileRowsWriteCmd a.toNat! b.toNat!
  | ["everyday-rows-write", a, b] => everydayRowsWriteCmd a.toNat! b.toNat!
  | ["shaped-rows-write"] => shapedRowsWriteCmd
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
  | _ => IO.eprintln "usage: cost-model rows | join | plan-table-write | plan-table-shapes from to | plan-table-exact | hiding [from to] | hiding-rows from to | levels [from to] | levels-best from to | profile from to | hiding-rows-write | best from to c|q rate pow..."; return 2
