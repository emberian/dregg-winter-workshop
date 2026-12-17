import PanZk.Zkvm.TransparentVm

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
  field offset `(claimVars + 1) · k`, point first). This is what makes the
  batch a batch of the runs' own claims.
* The degree-2 sum-check of `committedVars` rounds from `Σ γ^k v_k`, and the
  final check `claim = value · Σ γ^k t_k`.

**What it takes as given.** `t_k`, the tiling weight of claim `k` at the
batch's point: `Σ` over `Layout::terms(z_k)` of `Term::weight_at(point)`, a
public function of the child's layout (`ClaimBatchTilingOracle`). It is read
from the exports stream right after the runs' parts and is not checked here.
Each `(z_k, point, t_k)` is a public-matrix claim that whoever accepts the
parent must have decided: the parent's matrix fold carries it and the
receiver evaluates the layout's tiling there. Until that fold consumes these
claims, `t_k` is advice.

**What it exports.** After the `t_k`: the batch's point (`committedVars`
coordinates) and the value the child's proof claims there, the single claim
the child's `BinPcs` opening proves on its committed table. -/

namespace PanZk.Zkvm.TransparentClosing

open PanZk.Zkvm.TransparentRun PanZk.Zkvm.TransparentVm
open Dsig.BinField

set_option autoImplicit false

/-- The field value at field offset `k` of the exports stream. -/
def exported (k : Nat) : VM V := value (.input 2 (5 * k))

/-- `Σ_k p_k · x_k`. -/
def dot (ps xs : List V) : VM V := do
  let terms ← (ps.zip xs).mapM fun (p, x) => mul p x
  sum terms

/-- `opening_claims` on `nClaims ≥ 2` claims of `claimVars` coordinates
against a committed table of `committedVars` variables. -/
def closing (claimVars committedVars nClaims : Nat) : VM Unit := do
  -- `bind_claims_bound`: the count, each claim's value, then γ.
  absorbConst (BitVec.ofNat 64 nClaims)
  let vs ← recv nClaims
  for (v, k) in vs.zipIdx do
    assertEq v (← exported ((claimVars + 1) * k + claimVars))
  let gamma ← challenge
  let mut gammas : List V := [← const 1]
  for _ in List.range (nClaims - 1) do
    gammas := gammas ++ [← mul (gammas.getLastD 0) gamma]
  -- `verify_claim_batch_with_gammas`: the rounds (`send`, `round_eval`),
  -- the final check, then the value is absorbed.
  let (point, claim) ← verifyQuadRounds (← dot gammas vs) committedVars
  let value ← recv1
  let ts ← (List.range nClaims).mapM fun _ => given
  assertEq claim (← mul value (← dot gammas ts))
  «export» (point ++ [value])
  -- `opening_claims` hands the opening an aligned transcript.
  align

/-- `closing <claimVars> <committedVars> <nClaims>`. -/
def family : List Nat → Option (VM Unit)
  | [claimVars, committedVars, nClaims] =>
    if 2 ≤ nClaims ∧ 0 < committedVars then some (closing claimVars committedVars nClaims) else none
  | _ => none

end PanZk.Zkvm.TransparentClosing
