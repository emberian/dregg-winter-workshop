import Dsig.Spine.Batch
import Dsig.Tactics.StdAxioms

/-!
# The hiding openings' accounting, in exact arithmetic, and their rows

The two hiding openings of the slab's zero-knowledge mode, ZK-Ligero
(`crates/dsig-binfield/src/zk_ligero.rs`) and coset ZK-BaseFold (`zk_basefold.rs`), stay at the
unique-decoding radius of their rate `2^-R` (`R = 3`). Their profiles (`BinZkProfile`,
`accounting::HidingTarget`) are:

* `everyday80`: `[CDHZ25]` QROM soundness of 80 bits at `t = 2^40` adversary queries, classical ROM
  soundness of 104 bits at `t = 2^64`, 256-bit Merkle digests, 20 grinding bits;
* `standard128`: 128 bits QROM at `t = 2^64`, 200 bits classical ROM, 384-bit digests, 20 grinding
  bits.

`Row.rbr` is the round-by-round error of `accounting::hiding_rbr`: `t` queries at the
unique-decoding radius, each passed with probability at most `(1 + rho)/2 = (2^R + 1)/2^(R+1)`,
`credit` grinding bits, and the proximity term `2^mcaLog / |E|`, `|E| = 2^fieldBits` (`[BCIKS20]`
Theorem 1.4 for the codeword length times the combination's degree). `Row.meets` is
`accounting::hiding_meets` with the transparent table's crediting rule (`BinPcsPlan.Row.credit`):
the QROM envelope `Dsig.Spine.qromEnvelopeAt` with `⌊powBits / 2⌋` grinding bits credited
(Grover) at most `2^-qromBits`, and the classical envelope `Dsig.Spine.classicalEnvelopeAt` with
all `powBits` credited at most `2^-classicalBits`, both at the profile's digest width: the
transparent opening's envelopes.

What a row fixes and what this file computes from it:

* ZK-Ligero (`.ligero`): one row per profile. The proximity term is `2^25` (`LIGERO_MCA_LOG`:
  codewords of at most `2^20` symbols, a combination of degree at most `26 < 2^5`) and the QROM
  envelope charges 64 challenge rounds (`LIGERO_ROUNDS`), bounds for every shape.
* ZK-BaseFold (`.basefold f0 m folds finalVars padVars`): one row per profile, first fold and
  message size `2^m` of the plan table (`zk_basefold_plan_rows.rs`). The proximity term is
  `2^(m + R)` (the stage-0 codeword) and the rounds are `challenge_rounds_of`:
  `6 + m + |folds| + 1`. `Row.shapeOk` checks the schedule (first fold `f0`, folds summing with the
  final size to `m`) and the pads: `2^padVars` is the least power of two holding `(q + 1) 2^f0`
  symbols, below the top of the message, and the queries fit the stage-0 fibers.

`Row.tight`: one query fewer misses the target, so the row's count is the least the accounting
admits. The Rust of both openings (`zk_ligero.rs`, `zk_basefold.rs`) and the plan table of rows were
deleted; `accounting::hiding_rbr` and `hiding_meets` remain, and the envelopes here are what
`RowHeadroom`, `CarryExact` and `DagPcdQromUnionBound` use. `ligero_standard128_at_297_misses` is the tooth on the count ZK-Ligero shipped before
it took its counts from the accounting: 297 queries reach 120 bits under the rule, not 128.
-/

namespace Dsig.ConcreteSecurity.BinZkPlan

set_option exponentiation.threshold 8192

open Dsig.ConcreteSecurity
open Dsig.Spine (qromEnvelopeAt classicalEnvelopeAt)

/-- The two profiles (`BinZkProfile`). -/
inductive Profile
  | everyday80
  | standard128
  deriving DecidableEq, Repr

/-- A profile's target (`accounting::HidingTarget`). -/
structure Target where
  qromBits : Nat
  logQromQueries : Nat
  classicalBits : Nat
  digestBits : Nat
  powBits : Nat
  /-- The challenge field's width (`Dsig.BinField.ChallengeField`): `320` for both profiles until
  the switch commit moves Everyday80 to `192`. -/
  fieldBits : Nat
  deriving DecidableEq, Repr

def Profile.target : Profile → Target
  | .everyday80 => ⟨80, 40, 104, 256, 20, 320⟩
  | .standard128 => ⟨128, 64, 200, 384, 20, 320⟩

/-- The rate exponent of both openings: `rho = 1/8`. -/
def logInvRate : Nat := 3

/-- ZK-Ligero's proximity-term exponent and QROM round count (`LIGERO_MCA_LOG`, `LIGERO_ROUNDS`). -/
def ligeroMcaLog : Nat := 20 + 5
def ligeroRounds : Nat := 64

/-- `((2^R + 1)/2^(R+1))^t 2^-credit + 2^mcaLog / 2^bits` (`accounting::hiding_rbr`), `bits` the
challenge field's width. -/
def hidingRbr (bits queries credit mcaLog : Nat) : Frac :=
  ⟨(2 ^ logInvRate + 1) ^ queries, 2 ^ ((logInvRate + 1) * queries + credit), Nat.pow_pos (by decide)⟩ +
    ⟨2 ^ mcaLog, 2 ^ bits, Nat.pow_pos (by decide)⟩

/-- Which opening a row is: ZK-Ligero, or a ZK-BaseFold schedule (first fold `f0`, message size
`2^m`, the folds, the final size and the pad size `2^padVars`). -/
inductive Backend
  | ligero
  | basefold (f0 m : Nat) (folds : List Nat) (finalVars padVars : Nat)
  deriving DecidableEq, Repr

/-- One row: a profile, an opening's shape, and its query count. -/
structure Row where
  profile : Profile
  backend : Backend
  queries : Nat
  deriving DecidableEq, Repr

namespace Row

def target (r : Row) : Target := r.profile.target

/-- The proximity term's exponent: `2^25` for ZK-Ligero, the stage-0 codeword `2^(m + R)` for
ZK-BaseFold. -/
def mcaLog (r : Row) : Nat :=
  match r.backend with
  | .ligero => ligeroMcaLog
  | .basefold _ m _ _ _ => m + logInvRate

/-- The challenge rounds the QROM envelope charges (`LIGERO_ROUNDS`; `challenge_rounds_of`). -/
def rounds (r : Row) : Nat :=
  match r.backend with
  | .ligero => ligeroRounds
  | .basefold _ m folds _ _ => 6 + m + folds.length + (if 0 < r.target.powBits then 1 else 0)

/-- The QROM error, `⌊powBits / 2⌋` grinding bits credited. -/
def qromError (r : Row) : Frac :=
  qromEnvelopeAt r.target.logQromQueries r.rounds r.target.digestBits
    (hidingRbr r.target.fieldBits r.queries (r.target.powBits / 2) r.mcaLog)

/-- The classical error, all `powBits` credited. -/
def classicalError (r : Row) : Frac :=
  classicalEnvelopeAt r.target.digestBits (hidingRbr r.target.fieldBits r.queries r.target.powBits r.mcaLog)

/-- The target at the row's count (`accounting::hiding_meets`). -/
def levelOk (r : Row) : Bool :=
  decide (r.qromError ≤ Frac.twoNeg r.target.qromBits) &&
    decide (r.classicalError ≤ Frac.twoNeg r.target.classicalBits)

/-- The shape: at least one query; for ZK-BaseFold, the schedule's limits
(`ZkBaseFoldParams::new_with_schedule`), first fold `f0`, folds and final size summing to `m`, the
least power-of-two pad block holding `(q + 1) 2^f0` symbols below the top of the message, and no
more queries than stage-0 fibers. -/
def shapeOk (r : Row) : Bool :=
  decide (0 < r.queries) &&
    match r.backend with
    | .ligero => true
    | .basefold f0 m folds finalVars padVars =>
        decide (1 ≤ f0) && decide (f0 ≤ 3) && decide (folds.head? = some f0)
          && decide (folds.length ≤ 32) && folds.all (fun k => decide (1 ≤ k) && decide (k ≤ 6))
          && decide (4 ≤ finalVars) && decide (finalVars ≤ 12)
          && decide (folds.sum + finalVars = m) && decide (m + logInvRate < 64)
          && decide ((r.queries + 1) * 2 ^ f0 ≤ 2 ^ padVars)
          && decide (2 ^ padVars < 2 * ((r.queries + 1) * 2 ^ f0))
          && decide (padVars + 1 ≤ m)
          && decide (r.queries ≤ 2 ^ (m + logInvRate - f0))

/-- A valid shape that meets its target. -/
def meets (r : Row) : Bool := r.shapeOk && r.levelOk

/-- One query fewer misses the target. -/
def tight (r : Row) : Bool := !{ r with queries := r.queries - 1 }.levelOk

def profileCode : Profile → String
  | .everyday80 => "e80"
  | .standard128 => "s128"

/-- The line the gate test `crates/dsig-binfield/tests/lean_binzk_plan.rs` recomputes. -/
def line (r : Row) : String :=
  let p := profileCode r.profile
  match r.backend with
  | .ligero => s!"binzk ligero p={p} q={r.queries} mca={r.mcaLog} k={r.rounds}"
  | .basefold f0 m folds finalVars padVars =>
      s!"binzk basefold p={p} f0={f0} m={m} folds={",".intercalate (folds.map toString)} final={finalVars} pad={padVars} q={r.queries} mca={r.mcaLog} k={r.rounds}"

theorem qromError_le_of_meets {r : Row} (h : r.meets = true) :
    r.qromError ≤ Frac.twoNeg r.target.qromBits := by
  unfold meets levelOk at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.2.1

theorem classicalError_le_of_meets {r : Row} (h : r.meets = true) :
    r.classicalError ≤ Frac.twoNeg r.target.classicalBits := by
  unfold meets levelOk at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.2.2

end Row

/-- ZK-Ligero's `standard128` row at the 297 queries it shipped with misses its target under the
rule (120.19 QROM bits), and at 306 still does; at 307 it meets it. -/
theorem ligero_standard128_at_297_misses :
    (⟨.standard128, .ligero, 297⟩ : Row).meets = false ∧
    (⟨.standard128, .ligero, 306⟩ : Row).meets = false ∧
    (⟨.standard128, .ligero, 307⟩ : Row).meets = true := by
  decide +kernel

/-- Crediting all 20 grinding bits against the quantum adversary, 297 queries would have passed
the QROM envelope: the shipped count's error was the crediting, not the arithmetic. -/
theorem ligero_standard128_297_full_credit :
    qromEnvelopeAt 64 ligeroRounds 384 (hidingRbr 320 297 20 ligeroMcaLog) ≤ Frac.twoNeg 128 := by
  decide +kernel

#assert_std_axioms Row.qromError_le_of_meets Row.classicalError_le_of_meets
  ligero_standard128_at_297_misses ligero_standard128_297_full_credit

end Dsig.ConcreteSecurity.BinZkPlan
