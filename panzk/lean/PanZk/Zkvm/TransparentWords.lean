import PanZk.Zkvm.TransparentMults

/-! # The word-gate coprocessor's transparent verifier

`dsig_slab::word_ops::WordAndCo::verify_in` in the transparent mode, as a
`TransparentVm.VM` program. SemVM's transparent verifier
(`SemVmProgram::verify_transparent`) runs it as the run named `entry`, on the
entry system (`load_entry_system`), built with `WordAndCo::bound`.

**What it checks.** The segment's `2^word_vars` 64-bit words satisfy the
system's rows `A_i · B_i + C_i = 0` bit by bit (`&` and `^` of shifted words,
`WordSystem`): per row and side a list of terms `word ∘ shift` and a constant
word.

* the outer zero-check of degree 3 over the 6 bit variables and the row
  variables, ending at `(A B + C)(r_j, r_i) · eq(τ_j, r_j) · Σ_{i < rows} eq(τ_i, i) eq(r_i, i)`
  (`eval_i_dot`);
* the inner sum-check over the segment's `6 + word_vars` variables against
  `A + γ B + γ² C` plus the rows' constants at `(r_j, r_i)`
  (`compute_const_sum`), ending at the segment's value times the step weight
  `W(r_j, r_i; ρ_j, ρ_w)` (`eval_step_weight`): per row, side and term
  `eq(r_i, i) · eq(ρ_w, word) · Σ_dst eq(r_j, dst) eq(ρ_j, src_op(dst))`.

**What it exports.** Its one table claim: the segment at `ρ` lifted into the
table (`Layout::lift`), and the segment's value there.

**What it takes as given.** Nothing. The entry system is small (16 rows, 32
words on the q22 leaf), so its constants' sum and step weight are computed
here in closed form from the drawn values and the public rows (`Words`), which
`runs.txt` carries: three `eq` tables of 64, 64 and `2^word_vars` entries,
one 64-term shift form per distinct shift, one product per term. Only flat
systems are covered; `WordAndCo::transparent_shape` writes nothing for a
system with uniform blocks. -/

namespace PanZk.Zkvm.TransparentWords

open PanZk.Zkvm.TransparentRun PanZk.Zkvm.TransparentVm
open PanZk.Zkvm.TransparentMults (Parse nat many ceilLog2 eqTable prefixEqDot)
open Dsig.BinField

set_option autoImplicit false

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

/-- A bound `WordAndCo` on a flat system, with the layout facts its verifier
reads. `seg` is the segment's index (`bind` absorbs it), `segVars` and `sel`
place it in the table (`Layout::lift`). -/
structure Words where
  bitVars : Nat
  segVars : Nat
  sel : Nat
  seg : Nat
  wordCount : Nat
  rows : List Row

/-- `word_ops::BIT_VARS`. -/
def bitVarsWord : Nat := 6

/-- `WordSystem::transparent_word_vars`. -/
def Words.wordVars (W : Words) : Nat := ceilLog2 (max W.wordCount 1)

/-- `WordSystem::transparent_row_vars` of a flat system: `RowLayout` places the
rows at `0`, spanning `rows`. -/
def Words.rowVars (W : Words) : Nat := ceilLog2 (max W.rows.length 1)

/-- `ShiftOp::unpack` then `ShiftOp::src_bit`: the source bit of destination
bit `dst < 64`, `none` where the shift supplies zero; `none` for every `dst`
when `op` is not a canonical packed shift. -/
def srcBit (op dst : Nat) : Option Nat :=
  let tag := op % 256
  let s := (op / 256) % 256
  let hi := op / 65536
  match tag with
  | 0 => if op == 0 then some dst else none
  | 1 => if hi == 0 && dst ≥ s then some (dst - s) else none
  | 2 => if hi == 0 && dst + s < 64 then some (dst + s) else none
  | 3 => if hi == 0 then some (min (dst + min s 63) 63) else none
  | 4 => if hi == 0 then some (dst / 32 * 32 + (dst % 32 + s % 32) % 32) else none
  | 5 => if hi == 0 then some ((dst + s % 64) % 64) else none
  | 6 => if hi == 0 && dst % 32 ≥ s then some (dst / 32 * 32 + dst % 32 - s) else none
  | 7 => if hi == 0 && dst % 32 + s < 32 then some (dst / 32 * 32 + dst % 32 + s) else none
  | 8 =>
    if hi ≥ 8 || (dst ≥ 32) != hi.testBit 1 then none
    else
      let lane := dst % 32
      if hi.testBit 2 && lane == 0 then none
      else
        let lane := if hi.testBit 2 then lane - 1 else lane
        some ((lane + s % 32) % 32 + if hi.testBit 0 then 32 else 0)
  | _ => none

/-- `ShiftOp::unpack` accepts `op`. -/
def opOk (op : Nat) : Bool :=
  let tag := op % 256
  let hi := op / 65536
  op < 2 ^ 32 && (if tag == 0 then op == 0 else if tag ≤ 7 then hi == 0 else tag == 8 && hi < 8)

/-- What `WordSystem::validate` and `WordAndCo::bound` require of a flat
system, as far as this verifier reads it. -/
def Words.ok (W : Words) : Bool :=
  W.segVars == bitVarsWord + W.wordVars && W.segVars ≤ W.bitVars
    && W.sel < 2 ^ (W.bitVars - W.segVars) && W.rows.length ≥ 1
    && W.rows.all fun row =>
      row.sides.length == 3 && row.consts.length == 3 && row.consts.all (· < 2 ^ 64)
        && row.sides.all (·.all fun t => t.word < W.wordCount && opOk t.op)

/-! ## Reading a shape from `runs.txt` -/

/-- The parameters of a `word_and` run, in the order
`WordAndCo::transparent_shape` writes them:

```text
bit_vars seg_vars seg_sel seg word_count rows
  per row, per side A B C: terms (word_idx packed_op)..
  per row: const_a const_b const_c
```
-/
def words : Parse Words := do
  let bitVars ← nat
  let segVars ← nat
  let sel ← nat
  let seg ← nat
  let wordCount ← nat
  let nrows ← nat
  let rows ← many nrows do
    let sides ← many 3 do
      many (← nat) do
        let word ← nat
        let op ← nat
        pure { word, op : Term }
    let consts ← many 3 nat
    pure { sides, consts : Row }
  pure { bitVars, segVars, sel, seg, wordCount, rows }

/-- The shape a parameter list spells, when it is one `WordAndCo` accepts and
nothing follows it. -/
def parse (ps : List Nat) : Option Words :=
  match words.run ps with
  | some (W, []) => if W.ok then some W else none
  | _ => none

/-! ## Public scalars -/

/-- `word_ops::const_bit_sum`: `Σ_{bit j of c} eq(r_j, j)` from the `eq` table
of `r_j`. -/
def constBitSum (c : Nat) (eqRJ : List V) : VM V :=
  lin 0 ((List.range 64).filterMap fun j => if c.testBit j then some (eqRJ.getD j 0, 1) else none)

/-- `word_ops::shift_bilinear`: `Σ_dst eq(r_j, dst) eq(ρ_j, src_op(dst))`. -/
def shiftBilinear (op : Nat) (eqRJ eqRhoJ : List V) : VM V := do
  let ps ← (List.range 64).filterMapM fun dst => do
    match srcBit op dst with
    | some src => return some (← mul (eqRJ.getD dst 0) (eqRhoJ.getD src 0))
    | none => return none
  sum ps

/-! ## The verifier -/

/-- `WordAndCo::verify_in` in the transparent mode for the shape `W`, after the
run's counter word (with `verify_inner_in`, `eval_i_dot`, `compute_const_sum`
and `eval_step_weight` on a flat system). It ends by exporting its table claim. -/
def verify (W : Words) : VM Unit := do
  -- `WordAndCo::bind`, bound: no digest, then the segment's index.
  absorbConst (BitVec.ofNat 64 W.seg)
  let (rv, wv) := (W.rowVars, W.wordVars)
  let tauJ ← challenges bitVarsWord
  let tauI ← challenges rv
  let (rOuter, fOuter) ← verifyRounds (← const 0) (bitVarsWord + rv) 3
  let fin ← recv 3
  let (va, vb, vc) := (fin.getD 0 0, fin.getD 1 0, fin.getD 2 0)
  let gate ← add (← mul va vb) vc
  let gamma ← challenge
  let rJ := rOuter.take bitVarsWord
  let rI := rOuter.drop bitVarsWord
  -- `eval_i_dot` on flat rows at `0`: `eq_inner_prefix(τ_i, r_i, rows)`.
  let nrows := W.rows.length
  let iDot ← if nrows == 2 ^ rv then eqEval tauI rI else prefixEqDot tauI rI nrows
  let eEval ← mul (← eqEval tauJ rJ) iDot
  assertZero (← add fOuter (← mul gate eEval))
  -- `verify_inner_in`: `compute_const_sum`, the inner rounds, the step weight.
  let eqRJ ← eqTable rJ
  let eqRI ← eqTable rI
  let g2 ← mul gamma gamma
  let constSide := fun (side : Nat) => do
    let perRow ← W.rows.zipIdx.mapM fun (row, i) => do
      let c := row.consts.getD side 0
      if c == 0 then return none
      return some (← mul (eqRI.getD i 0) (← constBitSum c eqRJ))
    sum perRow.reduceOption
  let cA ← constSide 0
  let cB ← constSide 1
  let cC ← constSide 2
  let constSum ← lin 0 [(cA, 1), (← mul cB gamma, 1), (← mul cC g2, 1)]
  let target ← lin 0 [(va, 1), (← mul vb gamma, 1), (← mul vc g2, 1), (constSum, 1)]
  let (rho, fInner) ← verifyQuadRounds target (bitVarsWord + wv)
  let val ← recv1
  let eqRhoJ ← eqTable (rho.take bitVarsWord)
  let eqRhoW ← eqTable (rho.drop bitVarsWord)
  let mut shifts : List (Nat × V) := []
  for row in W.rows do
    for side in row.sides do
      for t in side do
        if (shifts.lookup t.op).isNone then
          shifts := (t.op, ← shiftBilinear t.op eqRJ eqRhoJ) :: shifts
  let stepSide := fun (side : Nat) => do
    let perRow ← W.rows.zipIdx.mapM fun (row, i) => do
      let ts := row.sides.getD side []
      if ts.isEmpty then return none
      let s ← sum (← ts.mapM fun t => mul (eqRhoW.getD t.word 0) ((shifts.lookup t.op).getD 0))
      return some (← mul (eqRI.getD i 0) s)
    sum perRow.reduceOption
  let sA ← stepSide 0
  let sB ← stepSide 1
  let sC ← stepSide 2
  let wRho ← lin 0 [(sA, 1), (← mul sB gamma, 1), (← mul sC g2, 1)]
  assertZero (← add fInner (← mul val wRho))
  -- `Layout::lift`.
  let selBits ← (List.range (W.bitVars - W.segVars)).mapM fun i =>
    const (if W.sel.testBit i then 1 else 0)
  «export» (rho ++ selBits ++ [val])

/-- The `word_and` family of `TransparentEmit.families`. -/
def family (ps : List Nat) : Option (VM Unit) := (parse ps).map verify

end PanZk.Zkvm.TransparentWords
