-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.TransparentLinks

/-! # The integer products' transparent verifier

`dsig_slab::intmul::IntMulCo::verify_in` in the transparent mode, as a `TransparentVm.VM` program over the proof's field. SemVM's
transparent verifier (`SemVmProgram::verify_transparent`) runs it as the run `intmul`, at most once a proof: every `SOp.mul` of
every region has a slot of four words in the segment `intmul`, and the run is of all of them (`sem_mul_co`).

**What it checks.** Row `x` of the `2^n` rows is the words `4 x .. 4 x + 3` of the segment, `a`, `b`, `lo`, `hi`, and
`a · b = lo + 2^64 hi`. The equation is one of exponents of the field's generator `g`, whose order `2^bits - 1` is over `2^128`, so
it is one over the integers (`Dsig.Spine.IntMulExponent.sumRow_sat_iff_roots`). The receiver is `Dsig.Verifier.IntMulC.receive` at the
plan of one group of one product and one linear run (`plan`), step by step:

* a batched reduction of the products `V[x] = Π_i (b_i ? g^(a 2^i) : 1)` and `C[x] = Π_s (c_s ? g^(2^s) : 1)` from one root at a drawn
  row point to their leaves (`batch`, message tags `10`, `11`);
* the 64 leaf columns of `V`, masked with the values the mask segment holds, and their claim `A` on the mask;
* the Frobenius step, a sum-check over the rows that takes the columns to the root of `Abar[x] = Π_s (a_s ? g^(2^(s + 63)) : 1)`, and
  the reduction of `Abar` to its leaves (tags `4`, `6`, `5`, `12`, `13`);
* one sum-check over the six variables of a bit in its word for all claims on bits, and one each over the words of the segment and
  of the mask (tags `16`, `19`, `17`, `18`, `20`, `21`).

**What it exports.** Two table claims, in the order the native verifier returns them: the segment's value at `(θ, ρ_w)` and the
mask's at `(θ, ρ_m)`, each lifted into the table. The mask segment may have more words than the field needs; the coordinates of the
rest are zero.

**What it computes itself.** Every public weight, from the drawn values. None takes time in the number of rows but through `n`:
rows are an arithmetic progression, so a row's `eq` factors out of the segment's weight (`rows_weight`). The powers of `g`, of `X` and of
`Y` are constants (`gPow`, `xPow`, `yPow`). The digest of the rows, which the transcript absorbs, is a parameter: the program's own
weights say which rows it is of, and another digest only makes it refuse.

**What is proved of it, and what is not.** The closed forms are the sums the receiver takes (`TransparentIntMulSpec`: `rows_weight`,
`basis_fold`, `columns_fold`), and `cubicRounds` leaves the claims of the receiver's rounds (`cubicRounds_spec`). For the receiver,
`Dsig.Verifier.IntMulCReceiveSound.receive_count_field` counts the challenges on which it accepts false rows. That `verify` accepts
streams only when that receiver accepts the messages and the challenges in them is not proved: it is the obligation of whoever composes
this family with the driver, as `TransparentLinksSound` does for the pointer links. The emitter compares the positions and the duplex
calls of the program with the native verifier's (`TransparentEmit.buildSteps`), and the tests run it on proofs
(`panzk_zkvm::solana_squared::fission_child`). -/

namespace PanZk.Zkvm.TransparentIntMul

open PanZk.Zkvm.TransparentRun PanZk.Zkvm.TransparentVm
open PanZk.Zkvm.TransparentLinks (Seg Parse nat seg many ceilLog2 dot eqTable bitsPoint lift)
open Dsig.BinField

set_option autoImplicit false

variable {F : ChallengeField}

/-! ## The shape -/

/-- `IntMulCo` for `2^rowVars` rows that fill their segment, with the layout facts its verifier reads. `segId` and `maskId` are the
segments' indices and `digest` that of the rows (`bind` absorbs them). -/
structure Mul where
  bitVars : Nat
  words : Seg
  segId : Nat
  mask : Seg
  maskId : Nat
  rowVars : Nat
  digest : List Nat
  deriving Repr

/-- `intmul::mask_vars_in` less the six variables of a bit in its word: the words of the 64 mask columns fit this power of two. -/
def maskWordVars (F : ChallengeField) : Nat := ceilLog2 (64 * F.words)

/-- What `IntMulCo::batch`, `IntMulCo::transparent_shape` and `IntMulC.planOk` require, for a field in which a product of two words is
one over the integers (`MulShape::valid_at`). -/
def Mul.ok (F : ChallengeField) (M : Mul) : Bool :=
  let placed := fun (s : Seg) => s.vars ≤ M.bitVars && s.sel < 2 ^ (M.bitVars - s.vars)
  128 < F.bits && M.words.vars == 6 + 2 + M.rowVars && M.rowVars ≤ 38 && 6 + maskWordVars F ≤ M.mask.vars
    && placed M.words && placed M.mask && M.digest.length == 4 && M.digest.all (· < 2 ^ 64)

/-- The parameters of an `intmul` run, in the order `IntMulCo::transparent_shape` writes them:

```text
bit_vars seg_vars seg_sel seg mask_vars mask_sel mask row_vars rows_digest[4]
```
-/
def shape : Parse Mul := do
  let bitVars ← nat
  let words ← seg
  let segId ← nat
  let mask ← seg
  let maskId ← nat
  let rowVars ← nat
  let digest ← many 4 nat
  pure { bitVars, words, segId, mask, maskId, rowVars, digest }

/-- The shape a parameter list spells, when it is one the verifier is of and nothing follows it. -/
def parse (F : ChallengeField) (ps : List Nat) : Option Mul :=
  match shape.run ps with
  | some (M, []) => if M.ok F then some M else none
  | _ => none

/-- The words `IntMulCo::bind` absorbs before the digest: one group and the two segments; its products, its runs and its rows; the
product's weight and widths; the run's weight and width. -/
def Mul.header (M : Mul) : List Nat :=
  [1, M.segId, M.maskId, 1, 1, 2 ^ M.rowVars] ++ [1, 0, 0, 0, 0, 64, 64] ++ [1, 0, 0, 0, 0, 128]

/-! ## Constants -/

/-- `x, x^2, x^4, ..`, `n` of them. -/
def squares (x : F.E) : Nat → List F.E
  | 0 => []
  | n + 1 => x :: squares (x * x) n

/-- `g^(2^s)`, `s < 128`: the constants of the linear run's bits, and from `s = 63` on of `a`'s. -/
def gPow (F : ChallengeField) : List F.E := squares F.generator 128

/-- `X^(2^t)`, for the bits of a word and the squarings of a column (`t < 70`), and `Y^(2^t)`. -/
def xPow (F : ChallengeField) : List F.E := squares (F.base 2) 70
def yPow (F : ChallengeField) : List F.E := squares (F.limb 1 1) 64

/-! ## Rounds and trees -/

/-- `cubic_rounds`: messages `(c0, c2, c3)` of `p = c0 + c1 X + c2 X^2 + c3 X^3` with `c1 = claim + c2 + c3`, so
`p(r) = c0 + (claim + c2 + c3 + (c2 + c3 r) r) r`. -/
def cubicRounds (claim : V) (vars : Nat) : VM F (List V × V) := do
  let mut claim := claim
  let mut point : List V := []
  for _ in List.range vars do
    let c0 ← recv1
    let c2 ← recv1
    let c3 ← recv1
    let r ← challenge
    let high ← lin 0 [(c2, 1), (← mul c3 r, 1)]
    let inner ← lin 0 [(claim, 1), (c2, 1), (c3, 1), (← mul high r, 1)]
    claim ← add c0 (← mul inner r)
    point := point ++ [r]
  return (point, claim)

/-- `1, x, .., x^(n - 1)`. -/
def powers (x : V) (n : Nat) : VM F (List V) := do
  let mut out := [← const 1]
  for i in List.range (n - 1) do
    out := out ++ [← if i = 0 then pure x else mul (out.getLast?.getD 0) x]
  return out

/-- `native::intmul::batch`: the trees of the depths `depths` from the row point `point` and the roots `claims` to their leaves.
Each layer batches the trees that still run by the powers of a drawn `β`, and ends in the check
`claim = eq(point, next) Σ_k β^k a_k b_k` on the children `a_k`, `b_k` and a line challenge. Of each tree its leaf point, the row's
coordinates first, and its claim. -/
def batch (depths : List Nat) (point claims : List V) : VM F (List (List V × V)) := do
  let mut point := point
  let mut claims := claims
  let mut points : List (List V) := depths.map fun _ => []
  for layer in List.range (depths.foldl max 0) do
    let running := (List.range depths.length).filter fun k => layer < depths.getD k 0
    let pw ← powers (← challenge) depths.length
    let claim ← sum (← running.mapM fun k => mul (claims.getD k 0) (pw.getD k 0))
    let (next, reduced) ← cubicRounds claim point.length
    let children ← running.mapM fun k => do
      let a ← recv1
      let b ← recv1
      return (k, a, b)
    let gate ← sum (← children.mapM fun (k, a, b) => do mul (← mul a b) (pw.getD k 0))
    assertZero (← add reduced (← mul gate (← eqEval point next)))
    let line ← challenge
    point := next ++ [line]
    for (k, a, b) in children do
      claims := claims.set k (← add a (← mul (← add a b) line))
      if depths.getD k 0 = layer + 1 then
        points := points.set k point
  return points.zip claims

/-! ## Public weights -/

/-- `Σ_s w_s c_s` for constants `c`. -/
def scaled (ws : List V) (cs : List F.E) : VM F V := lin 0 (ws.zip cs)

/-- `x^(2^j)`. -/
def frobenius (x : V) (j : Nat) : VM F V := (List.range j).foldlM (fun x _ => mul x x) x

/-- `eq(r1^(2^j), r2)` for `j < 64`, the point squared coordinate by coordinate. -/
def twists (r1 r2 : List V) : VM F (List V) := do
  let mut r1 := r1
  let mut out : List V := []
  for j in List.range 64 do
    if j ≠ 0 then
      r1 ← r1.mapM fun x => mul x x
    out := out ++ [← eqEval r1 r2]
  return out

/-- `Σ_j eq(θ, j) X^(j 2^t)` over the 64 bits `j` of a word, `Π_{b < 6} (1 + θ_b (1 + X^(2^(t + b))))` (`basis_fold`). -/
def fold (theta : List V) (t : Nat) : VM F V := do
  TransparentLinks.prod (← theta.zipIdx.mapM fun (x, b) => lin 1 [(x, 1 + (xPow F).getD (t + b) 0)])

/-- `Σ_{u < d} eq(ρ_m, d c + u) Y^(u 2^t)`: column `c`'s words in the mask at its `t` squarings, `eqM` the table of `ρ_m`. -/
def columnWords (eqM : List V) (c t : Nat) : VM F V :=
  let y := (yPow F).getD t 0
  scaled ((List.range F.words).map fun u => eqM.getD (F.words * c + u) 0) ((List.range F.words).map fun u => y ^ u)

/-! ## The verifier -/

/-- `IntMulCo::verify_in` in the transparent mode for the shape `M`, after the run's counter word. It ends by exporting its two table
claims. -/
def verify (M : Mul) : VM F Unit := do
  for w in M.header ++ M.digest do
    absorbConst (BitVec.ofNat 64 w)
  let n := M.rowVars
  -- 1. The root, and the trees of the variable base (64 columns) and of the linear run (128).
  let r0 ← challenges n
  let y0 ← recv1
  let trees ← batch [6, 7] r0 [y0, y0]
  let (ptV, claimV) := trees.getD 0 ([], 0)
  let (ptC, claimC) := trees.getD 1 ([], 0)
  -- 2. The columns. Their values plus one interpolate to `claimV + 1` over the whole cube, on which `eq` sums to one.
  let columns ← recv 64
  let eqV ← eqTable (ptV.drop n)
  let maskA ← add claimV (← dot eqV columns)
  -- 3. The Frobenius step: column `i` is squared `63 - i` times.
  let gamma ← challenges 6
  let maskSum ← recv1
  let eqG ← eqTable gamma
  let squared ← columns.zipIdx.mapM fun (c, i) => frobenius c (63 - i)
  let (r2, twisted) ← cubicRounds (← add maskSum (← dot eqG squared)) n
  let abar ← recv1
  let bSum ← recv1
  let tw ← twists (ptV.take n) r2
  let columnWeights ← eqG.zipIdx.mapM fun (e, i) => mul e (tw.getD (63 - i) 0)
  let onBase ← mul bSum (← lin 1 [(abar, 1)])
  assertZero (← lin 0 ((twisted, 1) :: (onBase, 1) :: columnWeights.map fun w => (w, 1)))
  -- 4. The tree of `a`'s powers.
  let bases ← batch [6] r2 [abar]
  let (ptA, claimA) := bases.getD 0 ([], 0)
  -- 5. The bits: the leaves of `a` and of the linear run, `B`, the columns' claim on the mask and the masks' sum, by the powers of `η`.
  let eta ← powers (← challenge) 5
  let onEta := fun (i : Nat) (x : V) => (mul x (eta.getD i 0) : VM F V)
  let target ← sum [← lin 1 [(claimA, 1)], ← onEta 1 (← lin 1 [(claimC, 1)]), ← onEta 2 bSum, ← onEta 3 maskA, ← onEta 4 maskSum]
  let (theta, onBits) ← verifyQuadRounds target 6
  -- 6. The segment's words.
  let maskPart ← recv1
  let (rhoW, onWords) ← verifyQuadRounds (← add onBits maskPart) (n + 2)
  let segVal ← recv1
  let eqTheta ← eqTable theta
  let g := gPow F
  let atBits := fun (ys : List V) => ((eqTheta.zip ys).mapM fun (x, y) => mul x y : VM F (List V))
  let plusOne := fun (from_ : Nat) => (List.range 64).map fun s => 1 + g.getD (from_ + s) 0
  let wordA ← scaled (← atBits (← eqTable (ptA.drop n))) (plusOne 63)
  let wordB ← onEta 2 (← dot eqTheta columnWeights)
  let leafC := ptC.drop n
  let bitsC ← atBits (← eqTable (leafC.take 6))
  let high := leafC.getD 6 0
  let wordLo ← mul (← scaled bitsC (plusOne 0)) (← lin 1 [(high, 1)])
  let wordHi ← mul (← scaled bitsC (plusOne 64)) high
  let eqWord ← eqTable (rhoW.take 2)
  let atRows := fun (pt : List V) (w : V) => (do mul w (← eqEval (pt.take n) (rhoW.drop 2)) : VM F V)
  let inRow := fun (k : Nat) (w : V) => (mul w (eqWord.getD k 0) : VM F V)
  let ofA ← atRows ptA (← inRow 0 wordA)
  let ofB ← atRows r2 (← inRow 1 wordB)
  let ofC ← atRows ptC (← onEta 1 (← add (← inRow 2 wordLo) (← inRow 3 wordHi)))
  assertZero (← add onWords (← mul segVal (← sum [ofA, ofB, ofC])))
  -- 7. The mask's words.
  let (rhoM, onMask) ← verifyQuadRounds maskPart (maskWordVars F)
  let maskVal ← recv1
  let eqM ← eqTable rhoM
  let folds ← (List.range 64).mapM fun t => fold theta t
  let plain ← dot eqV (← (List.range 64).mapM fun c => columnWords eqM c 0)
  let ofColumns ← onEta 3 (← mul plain (folds.getD 0 0))
  let squaredMasks ← (List.range 64).mapM fun c => do mul (← columnWords eqM c (63 - c)) (folds.getD (63 - c) 0)
  let ofSum ← onEta 4 (← dot eqG squaredMasks)
  assertZero (← add onMask (← mul maskVal (← add ofColumns ofSum)))
  -- `Layout::lift`, and `Layout::lift_sub` at the mask's first words.
  «export» ((← lift M.bitVars M.words (theta ++ rhoW)) ++ [segVal])
  let past ← bitsPoint 0 (M.mask.vars - 6 - maskWordVars F)
  «export» ((← lift M.bitVars M.mask (theta ++ rhoM ++ past)) ++ [maskVal])

/-- The `intmul` family of `TransparentEmit.families`. -/
def family (ps : List Nat) : Option (VM F Unit) := (parse F ps).map verify

#assert_std_axioms verify family

end PanZk.Zkvm.TransparentIntMul
