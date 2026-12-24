import PanZk.Zkvm.TransparentVm

/-! # The field multiplication coprocessor's transparent verifier

`dsig_slab::binext_mul::SimdBinExtMulCo::verify_in` in the transparent mode,
as a `TransparentVm.VM` program. SemVM's transparent verifier
(`SemVmProgram::verify_transparent`) runs it as each run named `field`: one per
active region with a field block, built by `SemVmProgram::field_cos` with
`SimdBinExtMulCo::from_seg_bound`.

**What it checks.** Every lane of the region's field block satisfies the
block's public constraint system `A_i(X) · B_i(X) + C_i(X) = 0` over its
`2^slot_vars` slots in the proof's field `C` (a `BinExtSystem`: per row and side a list
of terms `coef · X_slot^(2^frob)` and a constant). A slot's value is `Σ c_l Y^l` for its
five limbs `c_l`: over `GF(2^320)` the element it holds, over `GF(2^192)` that element
reduced by `Y^3 = Y + 1` (`yPows_bin192`). A system with a Frobenius term or a coefficient
outside `GF(2^64)` is of `GF(2^320)`, and over another field its shape is refused
(`Field.ok`, `ext`), as `BinExtSystem::check_field` refuses it:

* the outer zero-check of degree 3 over the row and lane variables, ending at
  `(A B + C)(r_i, ρ_lane) · eq(τ_i, r_i)|_rows · eq(τ_l, ρ_lane)`, with the
  row weight summed over the system's rows only;
* the inner sum-check over the slot's 9 bit variables and the slot variables
  against `A + γ B + γ² C` plus the rows' constants, ending at the segment's
  value times the step weight `W(ρ_bit, ρ_slot)`: the system's terms through
  the Frobenius basis weights `β̃_f(ρ_bit)`, and the tail that zeroes the bits
  320 .. 511 of every slot.

**What it exports.** Its one table claim: the region segment at the lane
point, the step point and the block's constant bits, and the segment's value
there.

**What it takes as given.** Nothing. The row weights, the constants' sum, the
Frobenius basis weights and the step weight are computed here from the drawn
values and the public system (`Field`), which `runs.txt` carries. -/

namespace PanZk.Zkvm.TransparentMults

open PanZk.Zkvm.TransparentRun PanZk.Zkvm.TransparentVm
open Dsig.BinField

set_option autoImplicit false

-- The field of the proof, in which the rows are equations.
variable {C : ChallengeField}

/-! ## The shape -/

/-- `binext_mul::PackedBinExtTerm`: `coef · X_slot^(2^frob)`. -/
structure Term (C : ChallengeField) where
  slot : Nat
  frob : Nat
  coef : C.E

/-- One row of a `BinExtSystem`: the terms of `A`, `B`, `C` and their constants. -/
structure Row (C : ChallengeField) where
  sides : List (List (Term C))
  consts : List C.E

/-- `SimdBinExtMulCo` with the layout facts its verifier reads. `seg` is the
segment's index (`bind` absorbs it), `segVars` and `sel` place it in the table
(`Layout::lift`). -/
structure Field (C : ChallengeField) where
  bitVars : Nat
  segVars : Nat
  sel : Nat
  seg : Nat
  laneVars : Nat
  laneBitVars : Nat
  block : Nat
  slotVars : Nat
  rows : List (Row C)

/-- `binext_mul::SLOT_BIT_VARS`: the bits of a slot's 512-bit record. -/
def slotBitVars : Nat := 9

/-- The smallest `k` with `n ≤ 2^k`. -/
def ceilLog2 (n : Nat) : Nat := if n ≤ 1 then 0 else Nat.log2 (n - 1) + 1

/-- `BinExtSystem::row_vars`: at least 4. -/
def Field.rowVars (F : Field C) : Nat := ceilLog2 (max F.rows.length 16)

/-- `SimdBinExtMulCo::step_vars`. -/
def Field.stepVars (F : Field C) : Nat := slotBitVars + F.slotVars

/-- What `SimdBinExtMulCo::check_layout`, `BinExtSystem::validate` and, of the exponents,
`BinExtSystem::check_field` require. -/
def Field.ok (F : Field C) : Bool :=
  F.stepVars ≤ F.laneBitVars && (F.block + 1) * 2 ^ F.stepVars ≤ 2 ^ F.laneBitVars
    && F.segVars == F.laneBitVars + F.laneVars && F.segVars ≤ F.bitVars
    && F.sel < 2 ^ (F.bitVars - F.segVars)
    && F.rows.all fun row =>
      row.sides.length == 3 && row.consts.length == 3
        && row.sides.all (·.all fun t => t.slot < 2 ^ F.slotVars && t.frob < 320 && (C.words == 5 || t.frob == 0))

/-! ## Reading a shape from `runs.txt` -/

abbrev Parse := StateT (List Nat) Option

def nat : Parse Nat := do
  let x :: xs ← get | failure
  set xs
  pure x

def many {α : Type} (n : Nat) (p : Parse α) : Parse (List α) := (List.range n).mapM fun _ => p

/-- A coefficient as its five words, `c₀` first: over a field other than `GF(2^320)` one of
`GF(2^64)`, whose other words are zero. -/
def ext : Parse C.E := do
  let ws ← many 5 nat
  if ws.all (· < 2 ^ 64) && (C.words == 5 || (ws.drop 1).all (· == 0)) then pure (C.ofLimbs ws) else failure

/-- The parameters of a `field` run, in the order
`SimdBinExtMulCo::transparent_shape` writes them:

```text
bit_vars seg_vars seg_sel seg lane_vars lane_bit_vars block slot_vars rows
  per row, per side A B C:  terms (slot frob coef[5])..
  per row:  const_a[5] const_b[5] const_c[5]
```
-/
def field : Parse (Field C) := do
  let bitVars ← nat
  let segVars ← nat
  let sel ← nat
  let seg ← nat
  let laneVars ← nat
  let laneBitVars ← nat
  let block ← nat
  let slotVars ← nat
  let nrows ← nat
  let rows ← many nrows do
    let sides ← many 3 do
      many (← nat) do
        let slot ← nat
        let frob ← nat
        let coef ← ext
        pure { slot, frob, coef : Term C }
    let consts ← many 3 ext
    pure { sides, consts : Row C }
  pure { bitVars, segVars, sel, seg, laneVars, laneBitVars, block, slotVars, rows }

/-- The shape a parameter list spells, when it is one `SimdBinExtMulCo`
accepts and nothing follows it. -/
def parse (ps : List Nat) : Option (Field C) :=
  match field.run ps with
  | some (F, []) => if F.ok then some F else none
  | _ => none

/-! ## Public scalars -/

def prod : List V → VM C V
  | [] => const 1
  | x :: xs => xs.foldlM mul x

def dot (xs ys : List V) : VM C V := do sum (← (xs.zip ys).mapM fun (x, y) => mul x y)

/-- `dsig_field::poly::eq_eval`: `Π (1 + x_i + y_i)`. -/
def eqEval (xs ys : List V) : VM C V := do prod (← (xs.zip ys).mapM fun (x, y) => lin 1 [(x, 1), (y, 1)])

/-- `dsig_field::poly::eq_table`, variable 0 the low bit. -/
def eqTable : List V → VM C (List V)
  | [] => do return [← const 1]
  | r0 :: rest => do
    let mut table := [← lin 1 [(r0, 1)], r0]
    for r in rest do
      let hi ← table.mapM fun t => mul t r
      let lo ← (table.zip hi).mapM fun (t, h) => add t h
      table := lo ++ hi
    return table

/-- `Σ_{i < n} eq(τ, i) eq(r, i)` over points of `m` coordinates, `n < 2^m`:
with `e_k(1) = τ_k r_k`, `e_k(0) = (1 + τ_k)(1 + r_k)`, the indices below `n`
are those that agree with `n` above some set bit `k` of `n` and are `0` at
`k`, so the sum is `Σ_{n_k = 1} Π_{j > k} e_j(n_j) · e_k(0) · Π_{j < k} (e_j(0) + e_j(1))`. -/
def prefixEqDot (tau r : List V) (n : Nat) : VM C V := do
  let one ← (tau.zip r).mapM fun (t, x) => mul t x
  let zero ← (tau.zip r).mapM fun (t, x) => do mul (← lin 1 [(t, 1)]) (← lin 1 [(x, 1)])
  let both ← (one.zip zero).mapM fun (a, b) => add a b
  let m := tau.length
  let mut terms := []
  for k in List.range m do
    if n.testBit k then
      let above := (List.range m).filter (· > k) |>.map fun j => if n.testBit j then one.getD j 0 else zero.getD j 0
      terms := terms ++ [← prod (above ++ [zero.getD k 0] ++ both.take k)]
  sum terms

/-! ## The Frobenius basis weights -/

/-- `x ↦ x^2`. -/
def sq (x : C.E) : C.E := x * x

/-- `FrobTables::x_frob`: `X^(2^t)` in `GF(2^64)` for `t < 64`, `X = GF2_64(2)`,
as elements of the subfield (`c₀` only). -/
def xFrob : List C.E :=
  (List.range 64).foldl (fun acc _ => acc ++ [sq (acc.getLast?.getD 0)]) [C.base 2] |>.take 64

/-- `FrobTables::y_pows[f]`: `(Y^(2^f))^k` for `k < 5`. -/
def yPows (f : Nat) : List C.E :=
  let yf := (List.range f).foldl (fun y _ => sq y) (C.limb 1 1)
  [1, yf, yf * yf, yf * yf * yf, yf * yf * yf * yf]

/-- Over `GF(2^320)` the five limbs of a slot are its value's coordinates. -/
theorem yPows_bin320 : yPows (C := bin320) 0 = (List.range 5).map fun l => bin320.limb l 1 := by decide +kernel

/-- Over `GF(2^192)` limbs 3 and 4 weigh `Y^3 = Y + 1` and `Y^4 = Y^2 + Y`. -/
theorem yPows_bin192 : yPows (C := bin192) 0 =
    [K192.ofWords 1 0 0, K192.ofWords 0 1 0, K192.ofWords 0 0 1, K192.ofWords 1 1 0, K192.ofWords 0 1 1] := by
  decide +kernel

/-- `binext_mul::tilde_beta_frob_with_eq_k5`: the extension in the 9 bit
variables of `b ↦ β_b^(2^f)` (zero past bit 320), `eqK5` the first five
entries of the `eq` table of `ρ_bit[6..9]`. -/
def tildeBeta (xs : List C.E) (f : Nat) (rhoBit eqK5 : List V) : VM C V := do
  let yp := yPows (C := C) f
  let yPart ← lin 0 ((eqK5.zip yp).map fun (e, c) => (e, c))
  -- `(1 + ρ_u) + ρ_u x_frob[f + u] = 1 + ρ_u (1 + x_frob[f + u])`.
  let factors ← (List.range 6).mapM fun u => lin 1 [(rhoBit.getD u 0, 1 + xs.getD ((f + u) % 64) 0)]
  prod (yPart :: factors)

/-! ## The verifier -/

/-- `SimdBinExtMulCo::verify_in` in the transparent mode for the shape `F`,
after the run's counter word. It ends by exporting its table claim. -/
def verify (F : Field C) : VM C Unit := do
  -- `SimdBinExtMulCo::bind`, bound: no digest, then the placement words.
  for w in [F.laneVars, F.laneBitVars, F.block, F.seg] do
    absorbConst (BitVec.ofNat 64 w)
  let (rv, sv, lv) := (F.rowVars, F.slotVars, F.laneVars)
  let tauI ← challenges rv
  let tauL ← challenges lv
  let (rOuter, fOuter) ← verifyRounds (← const 0) (rv + lv) 3
  let fin ← recv 3
  let (va, vb, vc) := (fin.getD 0 0, fin.getD 1 0, fin.getD 2 0)
  let gamma ← challenge
  let tauTailBit ← challenges slotBitVars
  let tauTailSlot ← challenges sv
  let rI := rOuter.take rv
  let rhoLane := rOuter.drop rv
  let nrows := F.rows.length
  let iDot ← if nrows == 2 ^ rv then eqEval tauI rI else prefixEqDot tauI rI nrows
  let eEval ← mul iDot (← eqEval tauL rhoLane)
  let gate ← add (← mul va vb) vc
  assertZero (← add fOuter (← mul gate eEval))
  -- `compute_const_sum`: `Σ_i eq(r_i, i) (c_A + γ c_B + γ² c_C)`.
  let eqRI ← eqTable rI
  let g2 ← mul gamma gamma
  let constSide := fun (side : Nat) =>
    lin 0 ((F.rows.zipIdx.map fun (row, i) => (eqRI.getD i 0, row.consts.getD side 0)))
  let cA ← constSide 0
  let cB ← constSide 1
  let cC ← constSide 2
  let constSum ← lin 0 [(cA, 1), (← mul cB gamma, 1), (← mul cC g2, 1)]
  let target ← lin 0 [(va, 1), (← mul vb gamma, 1), (← mul vc g2, 1), (constSum, 1)]
  let (rhoStep, fInner) ← verifyQuadRounds target (slotBitVars + sv)
  let segVal ← recv1
  let rhoBit := rhoStep.take slotBitVars
  let rhoSlot := rhoStep.drop slotBitVars
  -- `eval_step_weight`: one `eq(ρ_slot, slot) β̃_f(ρ_bit)` per distinct `(slot, frob)`.
  let eqRhoK ← eqTable (rhoBit.drop 6)
  let eqK5 := eqRhoK.take 5
  let xs := xFrob (C := C)
  let terms := F.rows.flatMap fun row => row.sides.flatten
  let mut slots : List (Nat × V) := []
  let mut betas : List (Nat × V) := []
  let mut pairs : List ((Nat × Nat) × V) := []
  for t in terms do
    if (pairs.lookup (t.slot, t.frob)).isNone then
      let e ← match slots.lookup t.slot with
        | some e => pure e
        | none => do
          let e ← prod (← rhoSlot.zipIdx.mapM fun (r, k) => if t.slot.testBit k then pure r else lin 1 [(r, 1)])
          slots := (t.slot, e) :: slots
          pure e
      let b ← match betas.lookup t.frob with
        | some b => pure b
        | none => do
          let b ← tildeBeta xs t.frob rhoBit eqK5
          betas := (t.frob, b) :: betas
          pure b
      pairs := ((t.slot, t.frob), ← mul e b) :: pairs
  let sideSum := fun (side : Nat) => do
    let perRow ← F.rows.zipIdx.filterMapM fun (row, i) => do
      let ts := row.sides.getD side []
      if ts.isEmpty then return none
      let s ← lin 0 (ts.map fun t => ((pairs.lookup (t.slot, t.frob)).getD 0, t.coef))
      return some (← mul (eqRI.getD i 0) s)
    sum perRow
  let sA ← sideSum 0
  let sB ← sideSum 1
  let sC ← sideSum 2
  let alg ← lin 0 [(sA, 1), (← mul sB gamma, 1), (← mul sC g2, 1)]
  -- The tail `Σ_{s, b ≥ 320} γ³ eq(τ_s, s) eq(ρ_s, s) eq(τ_b, b) eq(ρ_b, b)`.
  let low6 ← eqEval (tauTailBit.take 6) (rhoBit.take 6)
  let eqTauK ← eqTable (tauTailBit.drop 6)
  let high3 ← dot ((eqTauK.drop 5).take 3) ((eqRhoK.drop 5).take 3)
  let slotDot ← eqEval tauTailSlot rhoSlot
  let tail ← prod [← mul g2 gamma, slotDot, low6, high3]
  let wRho ← add alg tail
  assertZero (← add fInner (← mul segVal wRho))
  -- `SimdBinExtMulCo::full_point`, then `Layout::lift`.
  let blockBits ← (List.range (F.laneBitVars - F.stepVars)).mapM fun i =>
    const (if F.block.testBit i then 1 else 0)
  let selBits ← (List.range (F.bitVars - F.segVars)).mapM fun i =>
    const (if F.sel.testBit i then 1 else 0)
  «export» (rhoStep ++ blockBits ++ rhoLane ++ selBits ++ [segVal])

/-- The `field` family of `TransparentEmit.families`. -/
def family (ps : List Nat) : Option (VM C Unit) := (parse ps).map verify

#assert_std_axioms yPows_bin320 yPows_bin192 verify family

end PanZk.Zkvm.TransparentMults
