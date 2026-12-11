import Dsig.Spine.BinPcsBridge
import Dsig.Tactics.StdAxioms

/-!
# `BinPcs` plan rows: the accounting, in exact arithmetic

A row of the transparent opening's plan table (`crates/dsig-binfield/src/pcs_plan.rs`,
`BinPlan`) is the size and target with every integer the opening's wire depends on: the rate
`2^-logInvRate`, a fold per stage, `2^finalVars` final coefficients, the grinding bits and the
query count. `Row.soundness` is the accounting of `BinPcsParams` (`pcs.rs`, `build_params`)
over exact fractions, through the definitions `Dsig.Spine` already states for the uniform-fold
shapes:

* the round-by-round error `binPcsRbrErrorPow`: the largest of the claim-batching term
  (`1024` claims, the most `bind_pcs_statement` accepts), the ring-switch term, a sum-check
  round, and the query term `((2^r + 1)/2^(r+1))^q 2^-credit` plus `[BCIKS20]`'s
  `2^d0 / 2^320`, with `d0 = bitVars - 6 + logInvRate`;
* the grinding credit: the full `powBits` classically, `⌊powBits / 2⌋` in the QROM;
* `Classical128`: `classicalRomEnvelope` (`t eps + 4 t^2 / 2^400` at `t = 2^64`) at most `2^-128`;
* `Qrom128`: `qromEnvelope k` (`slack (320 (t + k + 1)(t + k) eps + 6380 t^3 / 2^400)`) at most
  `2^-128`, with `k = Row.challengeRounds`, the same function of the shape as
  `BinPcsParams::challenge_rounds_of`.

`Row.meets` decides the shape limits of `BinPcsParams::new_with_schedule` and the target;
`Row.tight` that one query fewer misses the target. The generated module
`Dsig.ConcreteSecurity.BinPcsShipped` holds the rows and proves both for each by kernel
reduction.

`rows_secure` turns `meets` into bounds on the soundness of the compiled opening for every
`Unmodelled` meeting three named hypotheses. They are hypotheses: the opening's verifier is
modelled in `Dsig.Spine.Batch` (`binPcs_opening_sound`) for uniform-fold shapes with `2^6`
final coefficients only, and its link to `binPcsRbrError` (`Dsig.Spine.BinPcsBridge`) likewise.
The rows have a fold per stage and larger final sizes; extending that model to them is open.
-/

namespace Dsig.ConcreteSecurity.BinPcsPlan

set_option exponentiation.threshold 4096

open Dsig.ConcreteSecurity
open Dsig.Spine (BinPcsSpec binPcsRbrErrorPow classicalRomEnvelope qromEnvelope)

/-- The two security targets (`BinTarget::Classical128`, `BinTarget::Qrom128`). -/
inductive Target
  | classical128
  | qrom128
  deriving DecidableEq, Repr

/-- One plan row (`BinPlan`). -/
structure Row where
  bitVars : Nat
  target : Target
  logInvRate : Nat
  folds : List Nat
  finalVars : Nat
  powBits : Nat
  queries : Nat
  deriving DecidableEq, Repr

namespace Row

def wordVars (r : Row) : Nat := r.bitVars - 6

/-- The challenge rounds the QROM envelope charges (`BinPcsParams::challenge_rounds_of`): `eta`
and `alpha`, a round per variable of each of the two sum-checks, one per tree, the query
challenge, and the grinding challenge when there is one. -/
def challengeRounds (r : Row) : Nat :=
  4 + 2 * r.wordVars + r.folds.length + (if 0 < r.powBits then 1 else 0)

/-- Grinding bits credited: all of them classically, `⌊powBits / 2⌋` in the QROM (Grover). -/
def credit (r : Row) : Nat :=
  match r.target with
  | .classical128 => r.powBits
  | .qrom128 => r.powBits / 2

/-- The most claims one opening accepts (`bind_pcs_statement`). -/
def maxClaims : Nat := 1024

/-- The `BinPcsSpec` whose round-by-round terms the row has: `binPcsRbrErrorPow` reads its rate,
its queries and `d0 = wordVars + logInvRate`, none of which depends on the folds. -/
def spec (r : Row) : BinPcsSpec := ⟨r.bitVars, r.logInvRate, r.folds.headD 0, r.queries⟩

/-- The round-by-round error of the row's shape under the accounting. -/
def rbr (r : Row) : Frac := binPcsRbrErrorPow r.spec r.credit maxClaims

/-- The soundness error at `2^64` adversary queries for the row's target. -/
def soundness (r : Row) : Frac :=
  match r.target with
  | .classical128 => classicalRomEnvelope r.rbr
  | .qrom128 => qromEnvelope r.challengeRounds r.rbr

/-- The shape limits of `BinPcsParams::new_with_schedule`, and at least one query. -/
def shapeOk (r : Row) : Bool :=
  decide (1 ≤ r.logInvRate) && decide (r.logInvRate ≤ 4)
    && decide (6 ≤ r.finalVars) && decide (r.finalVars ≤ 12)
    && decide (7 + r.finalVars ≤ r.bitVars) && decide (r.bitVars + r.logInvRate ≤ 66)
    && !r.folds.isEmpty && decide (r.folds.length ≤ 64)
    && r.folds.all (fun k => decide (1 ≤ k) && decide (k ≤ 8))
    && decide (r.folds.sum + r.finalVars = r.wordVars)
    && decide (r.powBits ≤ 63) && decide (0 < r.queries)

/-- The row is a valid shape and meets its target. -/
def meets (r : Row) : Bool := r.shapeOk && decide (r.soundness ≤ Frac.twoNeg 128)

/-- One query fewer misses the target: the row's count is the least the accounting admits. -/
def tight (r : Row) : Bool := !decide ({ r with queries := r.queries - 1 }.soundness ≤ Frac.twoNeg 128)

/-- The descriptor line the gate test `crates/dsig-binfield/tests/lean_binpcs_plan.rs` recomputes. -/
def line (r : Row) : String :=
  let t := match r.target with
    | .classical128 => "c"
    | .qrom128 => "q"
  s!"binpcs n={r.bitVars} target={t} rate={r.logInvRate} folds={",".intercalate (r.folds.map toString)} final={r.finalVars} pow={r.powBits} q={r.queries} k={r.challengeRounds}"

theorem soundness_le_of_meets {r : Row} (h : r.meets = true) : r.soundness ≤ Frac.twoNeg 128 := by
  unfold meets at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.2

end Row

/-! ## What the accounting stands for -/

/-- **Uninterpreted quantities.** Nothing here models the opening for a per-stage schedule;
these fields stand for, at a row's shape: `rbr r` the round-by-round soundness error of the
`BinPcs` opening (ring switching, then BaseFold with the row's folds) for up to `1024` claims;
`qrom r` the soundness error of its compiled argument against `2^64` quantum random-oracle
queries; `rom r` the same against `2^64` classical queries. -/
structure Unmodelled where
  rbr : Row → Frac
  qrom : Row → Frac
  rom : Row → Frac

/-- **Named hypothesis.** The opening's round-by-round error is at most the accounting's
(`[BCIKS20]` Theorem 1.4 per fold, the fiber-query count `fiber_queries_bad_le`, grinding by
`pow_query_product_count`): what `binPcs_opening_sound` and `binPcsSoundnessError_le_rounds_mul_rbr`
prove for uniform-fold shapes, assumed for the rows' schedules. -/
def RbrAsAnalysed (U : Unmodelled) : Prop :=
  ∀ r : Row, r.shapeOk = true → U.rbr r ≤ r.rbr

/-- **Named hypothesis.** `[CDHZ25]`'s QROM envelope with the row's challenge rounds. -/
def QromEnvelope (U : Unmodelled) : Prop :=
  ∀ (r : Row) (eps : Frac), U.rbr r ≤ eps → U.qrom r ≤ qromEnvelope r.challengeRounds eps

/-- **Named hypothesis.** The classical random-oracle envelope `t eps + 4 t^2 / 2^400`. -/
def RomEnvelope (U : Unmodelled) : Prop :=
  ∀ (r : Row) (eps : Frac), U.rbr r ≤ eps → U.rom r ≤ classicalRomEnvelope eps

/-- Every row of a list whose rows all `meet` has, for every `U` under the three hypotheses,
soundness error at most `2^-128` at its target: `U.rom` for `Classical128`, `U.qrom` for
`Qrom128`. -/
theorem rows_secure (U : Unmodelled) (hR : RbrAsAnalysed U) (hQ : QromEnvelope U) (hC : RomEnvelope U)
    (rows : List Row) (h : rows.all Row.meets = true) :
    ∀ r ∈ rows, (r.target = .classical128 → U.rom r ≤ Frac.twoNeg 128)
      ∧ (r.target = .qrom128 → U.qrom r ≤ Frac.twoNeg 128) := by
  intro r hr
  have hm : r.meets = true := List.all_eq_true.mp h r hr
  have hs := Row.soundness_le_of_meets hm
  have hok : r.shapeOk = true := by
    unfold Row.meets at hm
    simp only [Bool.and_eq_true] at hm
    exact hm.1
  have hrbr := hR r hok
  refine ⟨fun ht => ?_, fun ht => ?_⟩
  · have hs' : classicalRomEnvelope r.rbr ≤ Frac.twoNeg 128 := by
      simpa [Row.soundness, ht] using hs
    exact Frac.le_trans (hC r _ hrbr) hs'
  · have hs' : qromEnvelope r.challengeRounds r.rbr ≤ Frac.twoNeg 128 := by
      simpa [Row.soundness, ht] using hs
    exact Frac.le_trans (hQ r _ hrbr) hs'

/-- The three hypotheses are jointly satisfiable: the accounting itself, with the envelopes at it,
meets them (so `rows_secure` is not vacuous). It is not a model of the opening. -/
def Unmodelled.accounting : Unmodelled :=
  ⟨Row.rbr, fun r => qromEnvelope r.challengeRounds r.rbr, fun r => classicalRomEnvelope r.rbr⟩

theorem accounting_satisfies :
    RbrAsAnalysed .accounting ∧ QromEnvelope .accounting ∧ RomEnvelope .accounting :=
  ⟨fun _ _ => Frac.le_refl _,
   fun _ _ h => Dsig.Spine.qromEnvelope_mono (Nat.le_refl _) h,
   fun _ _ h => Dsig.Spine.classicalRomEnvelope_mono h⟩

#assert_std_axioms rows_secure accounting_satisfies

end Dsig.ConcreteSecurity.BinPcsPlan
