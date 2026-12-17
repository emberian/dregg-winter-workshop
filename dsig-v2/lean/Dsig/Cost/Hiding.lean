import Dsig.Cost.Plan
import Dsig.ConcreteSecurity.BinPcsShipped

/-!
# The hiding plan's own first fold

The single hiding opening (`UniformPlan`, `crates/dsig-binfield/src/pcs_uniform.rs`) lays a table of
`2^w` words as `2^f0` rows of the first fold: the last `16` rows are uniform and every other row
starts with a pad block of `2^⌈log2 (q + 2)⌉` words. Today a hiding table of `2^n` bits takes the
transparent plan row of that size (`UniformPlan::for_slab_128`, `dsig-slab` `select_uniform_plan`),
so its first fold, chosen for the transparent opening's bytes, fixes how much of the table is data:
half at `f0 = 5`, three quarters less pads at `6`, seven eighths less pads at `7`.

A candidate must be `HidingPlan.valid` (`Dsig.Cost.Opening`).

`hidingCandidates n target f0` keeps the transparent row's rate and grinding at `n` bits and
`target`, fixes the first fold to `f0`, and sizes every schedule of later folds (each `1..8`, at most
six stages) and final size (`6..12`) with `sizeRow`; `bestHiding` takes the one with the fewest
expected bytes among those that are valid. The opening's `Row.meets` and `Row.tight` remain the
check of a chosen row, by kernel reduction in the module that pins it.
-/

namespace Dsig.Cost

open Dsig.ConcreteSecurity.BinPcsPlan


/-- The transparent plan row of a size and target. -/
def shippedRow (n : Nat) (target : Target) : Option Row :=
  shippedRows.find? fun r => r.bitVars == n && r.target == target

/-- The rate and grinding a hiding plan of `n` bits keeps: the transparent row's, and below
`2^20` bits the shapes `UniformPlan::for_slab_128` takes there (rate `1/16` and `1/32` with 8
grinding bits at `2^19`, rate `1/64` with 21 at `2^18` classically). -/
def hidingBase (n : Nat) (target : Target) : Option (Nat × Nat) :=
  match n, target with
  | 19, .classical128 => some (4, 8)
  | 19, .qrom128 => some (5, 8)
  | 18, .classical128 => some (6, 21)
  | _, _ => (shippedRow n target).map fun r => (r.logInvRate, r.powBits)

/-- The compositions of `total` into `parts` folds of `1..8`. -/
def foldLists (total : Nat) : Nat → List (List Nat)
  | 0 => if total = 0 then [[]] else []
  | parts + 1 =>
    (List.range 8).flatMap fun i =>
      let k := i + 1
      if k ≤ total then (foldLists (total - k) parts).map (k :: ·) else []

/-- Every schedule with first fold `f0`, at most six stages, final size `6..12`. -/
def schedules (wordVars f0 : Nat) : List (List Nat × Nat) :=
  (List.range 7).flatMap fun i =>
    let final := 6 + i
    if wordVars < f0 + final then [] else
    let rest := wordVars - f0 - final
    (List.range 6).flatMap fun tail =>
      (foldLists rest tail).map fun fs => (f0 :: fs, final)

/-- A hiding plan proposed for a size: the plan and its expected bytes at one claim. -/
structure Candidate where
  plan : HidingPlan
  bytes : Float
  deriving Repr

def Candidate.dataBits (c : Candidate) : Nat := 64 * c.plan.dataWords

/-- Every schedule of `n` bits at `target`, rate and grinding whose first fold is one of `f0s`,
sized. The witness depends on the final size alone and the query count on the final size and the
number of stages, so each is found once (`sizeRow` would find the same). -/
def sizedRows (n : Nat) (target : Target) (rate pow : Nat) (f0s : List Nat) : List Row :=
  (List.range 7).flatMap fun i =>
    let final := 6 + i
    match leastProximity (n - 6) rate final with
    | none => []
    | some (c, m, bigD) =>
      let scheds := (f0s.flatMap (schedules (n - 6))).filter (·.2 == final)
      (List.range 6).flatMap fun tail =>
        let mine := scheds.filter (·.1.length == tail + 1)
        match mine.head? with
        | none => []
        | some (folds0, _) =>
          let r0 : Row := ⟨n, target, rate, folds0, final, pow, c, m, bigD, 0⟩
          match leastQueries r0 with
          | none => []
          | some q => mine.map fun (folds, _) => { r0 with folds, queries := q }

/-- The sized, valid hiding plans of `n` bits at `target` with first fold `f0`, at the transparent
row's rate and grinding. -/
def hidingCandidates (n : Nat) (target : Target) (f0 : Nat) : List Candidate :=
  match hidingBase n target with
  | none => []
  | some (rate, pow) =>
    (sizedRows n target rate pow [f0]).filterMap fun row =>
      let plan : HidingPlan := ⟨⟨row, .merged, .full⟩, uniformRows128⟩
      if plan.valid then some ⟨plan, (plan.opening.expectedBytes 1).total⟩ else none

/-- The transparent row of `n` bits at `target`, rate and grinding with the fewest expected bytes at
one claim, over every schedule of at most six stages (`PlanTable.bestSchedule`'s objective; that
search covers every stage count). -/
def bestTransparent (n : Nat) (target : Target) (rate pow : Nat) : Option (Row × Float) :=
  (sizedRows n target rate pow ((List.range 8).map (· + 1))).foldl (fun best r =>
    let b := (Opening.expectedBytes ⟨r, .merged, .full⟩ 1).total
    match best with
    | none => some (r, b)
    | some (_, bb) => if b < bb then some (r, b) else best) none

/-- The candidate with the fewest expected bytes. -/
def bestHiding (n : Nat) (target : Target) (f0 : Nat) : Option Candidate :=
  (hidingCandidates n target f0).foldl (fun best c => match best with
    | none => some c
    | some b => if c.bytes < b.bytes then some c else best) none

/-- The hiding plan of today: the transparent row of the size, when it is valid. -/
def inherited (n : Nat) (target : Target) : Option Candidate := do
  let row ← shippedRow n target
  let plan : HidingPlan := ⟨⟨row, .merged, .full⟩, uniformRows128⟩
  if plan.valid then some ⟨plan, (plan.opening.expectedBytes 1).total⟩ else none

/-- Every valid candidate of `n` bits at `target`, first folds `5..8`. -/
def allCandidates (n : Nat) (target : Target) : List Candidate :=
  (inherited n target).toList ++ [5, 6, 7, 8].flatMap (hidingCandidates n target)

/-- The candidate that leads a size class: the largest capacity among those within one percent of
the fewest expected bytes (ties to fewer bytes). -/
def leadOf (cs : List Candidate) : Option Candidate :=
  let least := cs.foldl (fun m c => min m c.bytes) (1.0e30 : Float)
  (cs.filter fun c => c.bytes ≤ 1.01 * least).foldl (fun best c => match best with
    | none => some c
    | some b => if c.dataBits > b.dataBits || (c.dataBits == b.dataBits && c.bytes < b.bytes) then some c else best) none

/-- **The hiding rows of a size class, tried in order.** The lead, then each candidate holding more
data than every row before it, in increasing bytes, while its expected bytes are at most the next
class's lead's: such a row holds a table that would otherwise go up a class, in fewer bytes and on
half the committed bits. -/
def hidingRowsFrom (cs next : List Candidate) : List Candidate :=
  match leadOf cs with
  | none => []
  | some lead =>
    let cap := match leadOf next with
      | some nextLead => nextLead.bytes
      | none => 1.0e30
    let wider := (cs.filter fun c => c.dataBits > lead.dataBits && c.bytes ≤ cap).toArray.qsort
      (fun a b => a.bytes < b.bytes || (a.bytes == b.bytes && a.dataBits > b.dataBits))
    (wider.foldl (fun (acc : List Candidate × Nat) c =>
      if c.dataBits > acc.2 then (acc.1 ++ [c], c.dataBits) else acc) ([lead], lead.dataBits)).1

def hidingRows (n : Nat) (target : Target) : List Candidate :=
  hidingRowsFrom (allCandidates n target) (allCandidates (n + 1) target)

/-! ## The SemVM's small-table rows

`panzk-zkvm` opens a small hiding table under rows of its own (`SMALL_TABLE_ROWS`, Lean
`SemTurnPlan.semTurnRows`). `smallTableRow n target maxCode` states the rule they follow: among
schedules with first fold `5..7` at rates `1/16..1/64` without grinding, sized and `HidingPlan.valid`
(single-stage fibers on the reduced wire), the fewest expected bytes at one claim whose code has at
most `2^maxCode` symbols. At `maxCode = 23` it returns every Qrom128 row of `SMALL_TABLE_ROWS`
(`cost-model small-rows`); without the cap, `2^24` bits would open at rate `1/64` in an expected
175.5 KB against 192.4 KB at the pinned rate `1/32`, on twice the code. -/

def smallTableRow (n : Nat) (target : Target) (maxCode : Nat) : Option (Row × Float) :=
  let cands := [4, 5, 6].flatMap fun rate =>
    if n - 6 + rate > maxCode then [] else
    (sizedRows n target rate 0 [5, 6, 7]).filterMap fun r =>
      let p : HidingPlan := ⟨⟨r, .merged, if r.folds.length = 1 then .reduced else .full⟩, 16⟩
      if p.valid then some (r, (p.opening.expectedBytes 1).total) else none
  cands.foldl (fun acc c => match acc with
    | none => some c
    | some a => if c.2 < a.2 then some c else acc) none

end Dsig.Cost
