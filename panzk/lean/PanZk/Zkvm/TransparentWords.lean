import PanZk.Zkvm.TransparentMults
import PanZk.Zkvm.TransparentRows

/-! # The word-gate coprocessor's transparent verifier

The family `ragged_word_and`: SemVM's regions batch, whose region 0 is the entry's
rows (one lane of the entry circuit) and whose other regions are the program's
active regions. The first sections read the flat rows of a word system and
compute its public scalars (the constants' sum and the step weight) in closed
form from the drawn values and the rows `runs.txt` carries; only flat systems are
covered, and `RaggedSimdWordAndCo::transparent_shape` writes nothing for a system
with uniform blocks. -/

namespace PanZk.Zkvm.TransparentWords

open PanZk.Zkvm.TransparentRun PanZk.Zkvm.TransparentVm
open PanZk.Zkvm.TransparentMults (Parse nat many ceilLog2 eqTable prefixEqDot)
open Dsig.BinField
open Dsig.Sheetpan (opOk)

set_option autoImplicit false

variable {F : ChallengeField}

/-! ## The shape -/

/-- `word_ops::PackedWordTerm`: a word and a packed `ShiftOp`. -/
structure Term where
  word : Nat
  op : Nat

/-- One flat row of a `WordSystem`: the terms of `A`, `B`, `C` and their
constant words. -/
structure Row where
  sides : List (List Term)
  consts : List Nat

/-- `word_ops::BIT_VARS`. -/
def bitVarsWord : Nat := 6

/-! ## Reading a shape from `runs.txt` -/

/-- The rows of a flat system, as `WordAndCo::transparent_shape` writes them:
per row, per side `A B C` a term count and the terms `(word_idx packed_op)`,
then the row's three constants. -/
def rowsP (n : Nat) : Parse (List Row) :=
  many n do
    let sides ← many 3 do
      many (← nat) do
        let word ← nat
        let op ← nat
        pure { word, op : Term }
    let consts ← many 3 nat
    pure { sides, consts : Row }

/-! ## Public scalars -/

/-- The terms of rows, each with its side and its row. -/
def terms (rows : List Row) : List TransparentRows.Term :=
  rows.zipIdx.flatMap fun (row, i) => (List.range 3).flatMap fun side =>
    (row.sides.getD side []).map fun t => (t.word, t.op, side, i)

/-- The constants of rows that are not zero, each with its side and its row. -/
def constsOf (rows : List Row) : List TransparentRows.Const :=
  rows.zipIdx.flatMap fun (row, i) => (List.range 3).filterMap fun side =>
    let c := row.consts.getD side 0
    if c == 0 then none else some (side, c, i)

/-- The weight of a side after the first: `γ` of the second, `γ²` of the third. -/
def sideWeight (gamma g2 : V) (side : Nat) : V := if side = 1 then gamma else g2

/-- `word_ops::compute_const_sum` on flat rows: the rows' constants at `(r_j, r_i)`,
`Σ_i eq(r_i, i) (A_i + γ B_i + γ² C_i)(r_j)`, from the `eq` tables of `r_j` and of `r_i` (`TransparentRows.constants_spec`;
`flat_scale` is one: the rows fill `r_i`). -/
def constSum (rows : List Row) (eqRJ eqRI : List V) (gamma g2 : V) : VM F V :=
  let cs := TransparentRows.bySide (constsOf rows)
  marked .constants (eqRI.length :: TransparentRows.flatSides cs) (eqRI ++ eqRJ ++ [gamma, g2]) (fun v => [v])
    (TransparentRows.constants (eqRJ.getD · 0) (eqRI.getD · 0) (sideWeight gamma g2) cs)

/-- `word_ops::eval_step_weight` on flat rows: per row, side and term
`eq(r_i, i) · γ^side · eq(ρ_w, word) · Σ_dst eq(r_j, dst) eq(ρ_j, src_op(dst))` (`TransparentRows.weight_spec`), from the points
`r_j` and `ρ_j` and the `eq` tables of `r_i` and `ρ_w`; one shift form per distinct shift (`TransparentShift.shift_spec`), over
blocks the shifts share. -/
def stepWeight (rows : List Row) (rJ rhoJ eqRhoW eqRI : List V) (gamma g2 : V) : VM F V := do
  let both ← (rJ.zip rhoJ).mapM fun (x, y) => mul x y
  let ts := terms rows
  let mut known : TransparentShift.Known := []
  let mut shifts : List (Nat × V) := []
  for op in (ts.map (·.2.1)).eraseDups do
    let (v, k) ← TransparentShift.shift (rJ.getD · 0) (rhoJ.getD · 0) (both.getD · 0) op known
    known := k
    shifts := shifts ++ [(op, v)]
  let gs := TransparentRows.byShift ts
  let forms := shifts
  marked .rows (eqRI.length :: eqRhoW.length :: TransparentRows.flatShifts (forms.map (·.1)) gs)
    (eqRI ++ eqRhoW ++ forms.map (·.2) ++ [gamma, g2]) (fun v => [v])
    (TransparentRows.weight (eqRI.getD · 0) (eqRhoW.getD · 0) (fun op => (forms.lookup op).getD 0) (sideWeight gamma g2) gs)

/-- The selector bits `Layout::lift` appends to a point of a segment of
`segVars` variables at selector `sel`, in a table of `bitVars` variables. -/
def liftBits (bitVars segVars sel : Nat) : VM F (List V) :=
  (List.range (bitVars - segVars)).mapM fun i => const (if sel.testBit i then 1 else 0)

/-! ## The ragged batch of a program's regions

`dsig_slab::word_ops::RaggedSimdWordAndCo::verify_in` in the transparent mode.
SemVM's transparent verifier runs it as the run named `regions`: the entry's rows
as region 0, then one region per active region of the program
(`build_ragged_regions_co`, built with `RaggedSimdWordAndCo::bound`).

**What it checks.** Region `m` holds `2^lane_vars_m` lanes of the region's flat
word system (`2^word_vars_m` words each); every lane satisfies every row. One
outer zero-check of degree 3 over `W = max_m w_m` variables
(`w_m = 6 + row_vars_m + lane_vars_m`) batches the regions with the powers of
`α` and the zero-suffix selectors `Π_{j ≥ w_m} (1 + r_j)`, ending at
`Σ_m α^m sel_m (A_m B_m + C_m)(r) · eq(τ, r)`; then per region the inner
sum-check over `6 + word_vars_m` variables
(`verify_inner_in`, `compute_const_sum`, `eval_step_weight` at the region's
`r_i`), the lanes left at `r`'s lane coordinates.

**What it exports.** Its table claims, one per region in region order: the
inner point followed by the lane coordinates, lifted into the table
(`Layout::lift`), and the segment's value there.

**What it takes as given.** Nothing. Every region's constants' sum and step
weight are computed here in closed form from the drawn values and the public
rows, which `runs.txt` carries, as for the entry: on the q22 leaf the three
regions' rows, constants and terms cost the products this program's `mul`
operations count, a few thousand per region. -/

/-- One region of a `RaggedSimdWordAndCo` (`RaggedRegionSpec`) on a flat
system: the segment's variables and selector, its lane variables and rows. -/
structure Region where
  segVars : Nat
  sel : Nat
  laneVars : Nat
  wordCount : Nat
  rows : List Row

/-- A bound `RaggedSimdWordAndCo`: the table's variables, `max_outer_vars` and
the regions in order. -/
structure Ragged where
  bitVars : Nat
  maxOuter : Nat
  regions : List Region

def Region.wordVars (R : Region) : Nat := ceilLog2 (max R.wordCount 1)
def Region.rowVars (R : Region) : Nat := ceilLog2 (max R.rows.length 1)

/-- `RaggedRegionSpec::outer_vars`. -/
def Region.outerVars (R : Region) : Nat := bitVarsWord + R.rowVars + R.laneVars

/-- What `RaggedSimdWordAndCo::bound` (with `WordSystem::validate`) requires of
the regions, as far as this verifier reads them. -/
def Ragged.ok (G : Ragged) : Bool :=
  !G.regions.isEmpty && G.maxOuter == G.regions.foldl (fun m R => max m R.outerVars) 0
    && G.regions.all fun R =>
      R.segVars == bitVarsWord + R.wordVars + R.laneVars && R.segVars ≤ G.bitVars
        && R.segVars ≤ 40 && R.outerVars ≤ 40 && R.sel < 2 ^ (G.bitVars - R.segVars)
        && R.rows.all fun row =>
          row.sides.length == 3 && row.consts.length == 3 && row.consts.all (· < 2 ^ 64)
            && row.sides.all (·.all fun t => t.word < R.wordCount && opOk t.op)

/-- The parameters of a `ragged_word_and` run, in the order
`RaggedSimdWordAndCo::transparent_shape` writes them:

```text
bit_vars max_outer_vars regions
  per region: seg_vars seg_sel lane_vars word_count rows, then its rows
```
-/
def ragged : Parse Ragged := do
  let bitVars ← nat
  let maxOuter ← nat
  let n ← nat
  let regions ← many n do
    let segVars ← nat
    let sel ← nat
    let laneVars ← nat
    let wordCount ← nat
    let rows ← rowsP (← nat)
    pure { segVars, sel, laneVars, wordCount, rows : Region }
  pure { bitVars, maxOuter, regions }

def parseRagged (ps : List Nat) : Option Ragged :=
  match ragged.run ps with
  | some (G, []) => if G.ok then some G else none
  | _ => none

/-- `RaggedSimdWordAndCo::verify_in` in the transparent mode for the shape
`G`, after the run's counter word (`bind`, the shared outer zero-check, then
`verify_inner_in` per region). It exports each region's table claim as it
reaches it. -/
def verifyRagged (G : Ragged) : VM F Unit := do
  -- `RaggedSimdWordAndCo::bind`, bound: no digest, then the number of regions.
  absorbConst (BitVec.ofNat 64 G.regions.length)
  let w := G.maxOuter
  let tau ← challenges w
  let alpha ← challenge
  let (rOuter, fOuter) ← verifyRounds (← const 0) w 3
  let fins ← G.regions.mapM fun _ => recv 3
  let gamma ← challenge
  -- `suf_chi[j] = Π_{j ≤ k < W} (1 + r_k)`, built from the top.
  let mut sufChi : List V := [← const 1]
  for j in (List.range w).reverse do
    sufChi := (← mul (sufChi.headD 0) (← lin 1 [(rOuter.getD j 0, 1)])) :: sufChi
  let eqTauRho ← eqEval tau rOuter
  -- `Σ_m (A_m B_m + C_m) · α^m · suf_chi[w_m]`, `α^0 = 1`.
  let mut terms : List V := []
  let mut alphaPow : Option V := none
  for (R, fin) in G.regions.zip fins do
    let gate ← add (← mul (fin.getD 0 0) (fin.getD 1 0)) (fin.getD 2 0)
    let weighted ← match alphaPow with
      | none => pure (sufChi.getD R.outerVars 0)
      | some p => mul p (sufChi.getD R.outerVars 0)
    terms := terms ++ [← mul gate weighted]
    alphaPow ← some <$> match alphaPow with
      | none => pure alpha
      | some p => mul p alpha
  assertZero (← add fOuter (← mul (← sum terms) eqTauRho))
  let eqRJ ← marked .table [] (rOuter.take bitVarsWord) id (eqTable (rOuter.take bitVarsWord))
  let g2 ← mul gamma gamma
  -- `eq(r_i, i)` for each row of each region. The regions' row points are prefixes of one point, so one table is made, that of
  -- the longest, and a shorter point's is its halves' sums (`TransparentRows.halveTable_spec`), by number of row variables.
  let maxRv := G.regions.foldl (fun m R => max m R.rowVars) 0
  let minRv := G.regions.foldl (fun m R => min m R.rowVars) maxRv
  let rTop := (rOuter.drop bitVarsWord).take maxRv
  let mut rowTables : List (Nat × List V) := [(maxRv, ← marked .table [] rTop id (eqTable rTop))]
  for k in (List.range maxRv).reverse do
    if minRv ≤ k then
      rowTables := (k, ← TransparentRows.halveTable ((rowTables.headD (0, [])).2)) :: rowTables
  for (R, fin) in G.regions.zip fins do
    let (rv, wv) := (R.rowVars, R.wordVars)
    let rhoLane := (rOuter.drop (bitVarsWord + rv)).take R.laneVars
    -- The rows fill `r_i`, so `flat_scale` is one.
    let eqRI := ((rowTables.lookup rv).getD []).take R.rows.length
    let cSum ← constSum R.rows eqRJ eqRI gamma g2
    let target ← lin 0 [(fin.getD 0 0, 1), (← mul (fin.getD 1 0) gamma, 1), (← mul (fin.getD 2 0) g2, 1), (cSum, 1)]
    let (rho, fInner) ← verifyQuadRounds target (bitVarsWord + wv)
    let val ← recv1
    let eqRhoW ← marked .table [] (rho.drop bitVarsWord) id (eqTable (rho.drop bitVarsWord))
    let wRho ← stepWeight R.rows (rOuter.take bitVarsWord) (rho.take bitVarsWord) eqRhoW eqRI gamma g2
    assertZero (← add fInner (← mul val wRho))
    «export» (rho ++ rhoLane ++ (← liftBits G.bitVars R.segVars R.sel) ++ [val])

/-- The `ragged_word_and` family of `TransparentEmit.families`. -/
def raggedFamily (ps : List Nat) : Option (VM F Unit) := (parseRagged ps).map verifyRagged

end PanZk.Zkvm.TransparentWords
