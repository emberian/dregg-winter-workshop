import PanZk.Zkvm.TransparentLinks

/-! # The closing step of a transparent child: its claim batch

After the last coprocessor run the native verifier
(`dsig_slab::SlabVerifier::opening_claims`) reduces every table claim the
runs returned to one claim on the committed table and aligns the transcript
for the opening. This file is that step as a `TransparentVm.VM` program,
following `dsig_slab::claim_batch::verify_claim_batch_bound_in`,
`bind_claims_bound` and `verify_claim_batch_with_gammas`.

**What it checks.**
* The count word is the receiver's number of claims.
* Every claim value the transcript absorbs here is the value its run
  exported (the runs state their claims in the exports stream, claim `k` at
  field offset `(claimVars + 1) · k`, point first, each field value
  `TransparentVm.exportWords F` words). This is what makes the
  batch a batch of the runs' own claims.
* The degree-2 sum-check of `committedVars` rounds from `Σ γ^k v_k`, and the
  final check `claim = value · Σ γ^k t_k`, with `t_k` the tiling weight of
  claim `k` at the batch's point `r`: `Σ` over `Layout::terms(z_k)` of
  `Term::weight_at(r)`, computed here from the layout's pieces and the
  claim's exported point `z_k` (`tilingWeight`).
* Every coordinate of a claim's point that the shape says is the constant
  zero or one is that constant in the exports stream. A lifted claim's
  selector coordinates are such constants, so only the pieces of the claim's
  own segment contribute to `t_k`: every other segment's factor
  `eq(z_≥vars, offset >> vars)` is the constant zero and its pieces are not
  evaluated.

**What it takes as given.** Nothing. The layout's tiling and each claim's
constant coordinates are parameters (`runs.txt`, written by
`TransparentChildTrace::closing_parameters`); a parameter list that names a
constant the runs did not export makes the step reject.

**What it exports.** The batch's point (`committedVars` coordinates) and the
value the child's proof claims there, the single claim the child's `BinPcs`
opening proves on its committed table. -/

namespace PanZk.Zkvm.TransparentClosing

open PanZk.Zkvm.TransparentRun PanZk.Zkvm.TransparentVm
open PanZk.Zkvm.TransparentLinks (Parse nat many eqIndexFactors prod)
open Dsig.BinField

set_option autoImplicit false

variable {F : ChallengeField}

/-! ## The shape -/

/-- `layout::Cover`: how a piece covers one axis. -/
inductive Cover where
  /-- Entries `offset .. offset + 2^free`. -/
  | block (free offset : Nat)
  /-- Entries `live ..`, each read from entry `live`. -/
  | «repeat» (live : Nat)

/-- `layout::Piece`: its part of the segment, its variables, the index
`offset >> vars` of its block of the committed table, one cover per axis. -/
structure Piece where
  part : Nat
  vars : Nat
  sel : Nat
  covers : List Cover

/-- A segment as `Layout::terms` reads it: its variables, the index
`offset >> vars` of its block of the logical table, each part's axes (their
variables) and its pieces. -/
structure TSeg where
  vars : Nat
  sel : Nat
  parts : List (List Nat)
  pieces : List Piece

/-- The closing step's shape: the claims' variables (`Layout::bit_vars`), the
committed table's, the layout's tiling (`none` when no axis is cut), and per
table claim the set of coordinates of its point that are constants (bit `i`
for coordinate `i`) and those constants' bits. -/
structure Closing where
  claimVars : Nat
  committedVars : Nat
  tiling : Option (List TSeg)
  claims : List (Nat × Nat)

/-- The variables a cover leaves free: a block's, none for a copy. -/
def Cover.free : Cover → Nat
  | .block free _ => free
  | .repeat _ => 0

/-- The parameters describe a layout: each segment's index and each block's
index fit their variables, and each piece's variables are the word's six and
its blocks' free ones (`ClaimBatchSpec.Placed.vars`), so that the program's
weights are the layout's (`TransparentClosingTiling`). -/
def Closing.ok (C : Closing) : Bool :=
  2 ≤ C.claims.length && 0 < C.committedVars && 6 ≤ C.claimVars
    && C.claims.all (fun (mask, bits) => mask < 2 ^ C.claimVars && bits &&& mask == bits)
    && match C.tiling with
      | none => C.claimVars == C.committedVars
      | some segs => segs.all fun s =>
        6 ≤ s.vars && s.vars ≤ C.claimVars && s.sel < 2 ^ (C.claimVars - s.vars)
          && s.parts.all (fun axes => 6 + axes.sum == s.vars)
          && s.pieces.all fun p =>
            6 ≤ p.vars && p.vars ≤ C.committedVars && p.vars == 6 + (p.covers.map Cover.free).sum
              && match s.parts[p.part]? with
                | none => false
                | some axes => axes.length == p.covers.length
                  && (axes.zip p.covers).all fun (a, c) =>
                    match c with
                    | .block free offset => free ≤ a && offset >>> free < 2 ^ (a - free)
                    | .repeat _ => true

/-- The parameters of the closing step, in the order
`TransparentChildTrace::closing_parameters` writes them:

```text
claim_vars committed_vars claims
tiled(0|1) [segments
  per segment: vars sel parts (axes axis_vars..).. pieces
    per piece: part vars sel, per axis of its part (0 free offset | 1 live)]
per claim: constant_mask constant_bits
```
-/
def shape : Parse Closing := do
  let claimVars ← nat
  let committedVars ← nat
  let nClaims ← nat
  let tiling ← match ← nat with
    | 0 => pure none
    | 1 => do
      let segs ← many (← nat) do
        let vars ← nat
        let sel ← nat
        let parts ← many (← nat) do many (← nat) nat
        let pieces ← many (← nat) do
          let part ← nat
          let pv ← nat
          let psel ← nat
          let covers ← many ((parts.getD part []).length) do
            match ← nat with
            | 0 => do pure (Cover.block (← nat) (← nat))
            | 1 => do pure (Cover.repeat (← nat))
            | _ => failure
          pure { part, vars := pv, sel := psel, covers : Piece }
        pure { vars, sel, parts, pieces : TSeg }
      pure (some segs)
    | _ => failure
  let claims ← many nClaims do pure (← nat, ← nat)
  pure { claimVars, committedVars, tiling, claims }

def parse (ps : List Nat) : Option Closing :=
  match shape.run ps with
  | some (C, []) => if C.ok then some C else none
  | _ => none

/-! ## Coordinates that may be constants -/

/-- A coordinate or a weight: the constant zero or one, or a value of the
program. Products with a constant cost no field product, and a zero weight
ends its term. -/
inductive Co where
  | bit (b : Bool)
  | val (v : V)

def Co.toV : Co → VM F V
  | .bit b => const (if b then 1 else 0)
  | .val v => pure v

/-- `1 + c`. -/
def Co.not : Co → VM F Co
  | .bit b => pure (.bit !b)
  | .val v => .val <$> lin 1 [(v, 1)]

def Co.mul : Co → Co → VM F Co
  | .bit false, _ => pure (.bit false)
  | .bit true, c => pure c
  | .val _, .bit false => pure (.bit false)
  | .val a, .bit true => pure (.val a)
  | .val a, .val b => .val <$> TransparentVm.mul a b

def Co.add : Co → Co → VM F Co
  | .bit false, c => pure c
  | .bit true, c => c.not
  | .val a, .bit false => pure (.val a)
  | .val a, .bit true => Co.not (.val a)
  | .val a, .val b => .val <$> TransparentVm.add a b

/-- `eq(c, r) = 1 + c + r` for a value `r`. -/
def Co.eqV (c : Co) (r : V) : VM F Co :=
  match c with
  | .bit true => pure (.val r)
  | .bit false => .val <$> lin 1 [(r, 1)]
  | .val v => .val <$> lin 1 [(v, 1), (r, 1)]

/-- `layout::eq_bits`: `Π_i (z_i if bit i of k, else 1 + z_i)`, times `acc`. A
constant coordinate that differs from its bit of `k` makes the product zero
before anything is computed. -/
def eqBits (acc : Co) (z : List Co) (k : Nat) : VM F Co := do
  let differs := z.zipIdx.any fun (c, i) =>
    match c with
    | .bit b => b != k.testBit i
    | .val _ => false
  if differs || acc matches .bit false then return .bit false
  let mut acc := acc
  for (c, i) in z.zipIdx do
    acc ← acc.mul (← if k.testBit i then pure c else c.not)
  return acc

/-- `layout::prefix_eq`: `(Σ_{l < min(n, 2^|z|)} eq(z, l), eq(z, n))`. -/
def prefixEq : List Co → Nat → VM F (Co × Co)
  | [], n => pure (if n == 0 then (.bit false, .bit true) else (.bit true, .bit false))
  | z0 :: rest, n => do
    let (p, e) ← prefixEq rest (n / 2)
    if n % 2 == 1 then
      return (← p.add (← (← z0.not).mul e), ← z0.mul e)
    else
      return (p, ← (← z0.not).mul e)

/-! ## The tiling weight -/

/-- `layout::weight_and_point_of`: a piece's coefficient at the segment point
`z` (times `acc`) and the free coordinates of its point after the six
bit-in-word ones. -/
def pieceWeight (acc : Co) (axes : List Nat) (p : Piece) (z : List Co) : VM F (Co × List Co) := do
  let mut c := acc
  let mut pt : List Co := []
  let mut pos := 6
  for (a, cov) in axes.zip p.covers do
    let za := (z.drop pos).take a
    match cov with
    | .block free offset =>
      pt := pt ++ za.take free
      c ← eqBits c (za.drop free) (offset >>> free)
    | .repeat live => c ← c.mul (← (← prefixEq za live).1.not)
    pos := pos + a
  return (c, pt)

/-- Per piece of the tiling, `eq(r_≥vars, offset >> vars)`: the part of
`Term::weight_at(r)` that the piece's place in the committed table fixes. It
does not depend on the claim. -/
def pieceSelectorsSteps (segs : List TSeg) (r : List V) : VM F (List (List V)) :=
  segs.mapM fun s => s.pieces.mapM fun p => do prod (← eqIndexFactors (r.drop p.vars) p.sel)

/-- A cover as the parameters have it (`shape`). -/
def Cover.flat : Cover → List Nat
  | .block free offset => [0, free, offset]
  | .repeat live => [1, live]

/-- The tiling as the parameters have it (`shape`). -/
def flatTiling (segs : List TSeg) : List Nat :=
  segs.length :: segs.flatMap fun s =>
    [s.vars, s.sel, s.parts.length] ++ s.parts.flatMap (fun axes => axes.length :: axes) ++
      s.pieces.length :: s.pieces.flatMap fun p => [p.part, p.vars, p.sel] ++ p.covers.flatMap Cover.flat

/-- `pieceSelectorsSteps`, one structured operation. -/
def pieceSelectors (segs : List TSeg) (r : List V) : VM F (List (List V)) :=
  marked .selectors (flatTiling segs) r List.flatten (pieceSelectorsSteps segs r)

/-- `Σ` over `Layout::terms(z)` (`terms_of`) of `Term::weight_at(r)`: per
segment `eq(z_≥vars, offset >> vars)`, per piece its coefficient, and the
term `Term::eq(c, point)` at `r`, which is `c · Π_i eq(point_i, r_i)` with
the point's last coordinates the bits of the piece's place. With no axis cut
the one term `Term::eq(1, z)`. -/
def tilingWeightSteps (tiling : Option (List TSeg)) (sels : List (List V)) (z : List Co) (r : List V) : VM F Co := do
  let some segs := tiling
    | (z.zip r).foldlM (fun acc (c, ri) => do acc.mul (← c.eqV ri)) (.bit true)
  -- The six bit-in-word factors `eq(z_j, r_j)`, shared by every term of the claim.
  let mut lane : Option Co := none
  let mut total : Co := .bit false
  for (s, sel) in segs.zip sels do
    let f ← eqBits (.bit true) (z.drop s.vars) s.sel
    if f matches .bit false then continue
    for (p, psel) in s.pieces.zip sel do
      let (c, pt) ← pieceWeight f (s.parts.getD p.part []) p (z.take s.vars)
      if c matches .bit false then continue
      let l ← match lane with
        | some l => pure l
        | none => (z.take 6).zip (r.take 6) |>.foldlM (fun acc (c, ri) => do acc.mul (← c.eqV ri)) (.bit true)
      lane := some l
      let mut w ← c.mul l
      for (c, ri) in pt.zip (r.drop 6) do
        w ← w.mul (← c.eqV ri)
      total ← total.add (← w.mul (.val psel))
  return total

/-- `tilingWeightSteps`, one structured operation: of each coordinate of `z` whether it is the constant zero or one, or `2`, the
next value given. -/
def tilingWeight (tiling : Option (List TSeg)) (sels : List (List V)) (z : List Co) (r : List V) : VM F Co :=
  let value : Co → Option V | .bit _ => none | .val v => some v
  marked .tiling (z.map fun | .bit b => b.toNat | .val _ => 2) (z.filterMap value ++ r ++ sels.flatten) (fun c => (value c).toList)
    (tilingWeightSteps tiling sels z r)

/-! ## The step -/

/-- The field value at field offset `k` of the exports stream. -/
def exported (k : Nat) : VM F V := value (.input 2 (exportWords F * k))

/-- `Σ_k p_k · x_k`. -/
def dot (ps xs : List V) : VM F V := do
  let terms ← (ps.zip xs).mapM fun (p, x) => mul p x
  sum terms

/-- Claim `k`'s point as the runs exported it: a coordinate the shape says is
constant is checked against its constant, any other is read. -/
def claimPoint (C : Closing) (k mask bits : Nat) : VM F (List Co) :=
  (List.range C.claimVars).mapM fun i => do
    let x ← exported ((C.claimVars + 1) * k + i)
    if mask.testBit i then
      assertZero (← lin (if bits.testBit i then 1 else 0) [(x, 1)])
      return .bit (bits.testBit i)
    else return .val x

/-- `opening_claims` on the claims of `C` against a committed table of
`committedVars` variables. -/
def closing (C : Closing) : VM F Unit := do
  let nClaims := C.claims.length
  -- `bind_claims_bound`: the count, each claim's value, then γ.
  absorbConst (BitVec.ofNat 64 nClaims)
  let vs ← recv nClaims
  for (v, k) in vs.zipIdx do
    assertEq v (← exported ((C.claimVars + 1) * k + C.claimVars))
  let gamma ← challenge
  let mut gammas : List V := [← const 1]
  for _ in List.range (nClaims - 1) do
    gammas := gammas ++ [← mul (gammas.getLastD 0) gamma]
  -- `verify_claim_batch_with_gammas`: the rounds (`send`, `round_eval`),
  -- the final check, then the value is absorbed.
  let (point, claim) ← verifyQuadRounds (← dot gammas vs) C.committedVars
  let value ← recv1
  let sels ← pieceSelectors (C.tiling.getD []) point
  let ts ← C.claims.zipIdx.mapM fun ((mask, bits), k) => do
    (← tilingWeight C.tiling sels (← claimPoint C k mask bits) point).toV
  assertEq claim (← mul value (← dot gammas ts))
  «export» (point ++ [value])
  -- `opening_claims` hands the opening an aligned transcript.
  align

/-- The closing step for a parameter list (`shape`). -/
def family (ps : List Nat) : Option (VM F Unit) := (parse ps).map closing

end PanZk.Zkvm.TransparentClosing
