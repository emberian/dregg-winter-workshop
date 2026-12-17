import Dsig.ConcreteSecurity.BinPcsPlan
import Dsig.Spine.OpeningRounds
import Dsig.Tactics.StdAxioms

/-!
# `BinPcs` with a rate per level: the shape, its per-round errors and its accounting

**Status: archived on purpose (ember, 2026-12-17). Keep; do not purge.** Nothing in the prover or
verifier calls this construction, and that is intended: it is an opening with a rate per level, an
interesting construction we want to analyse over time, not now. It was worked out, stated and priced
on 2026-12-17: sound with the boundary link described here; a gain of 0 to 7% on the bytes-and-time
score against the single-rate rows (`docs/notes/hyperparameters.md`, per-level rates), which did not
justify a second opening path in Rust. A zero-caller research module is not dead code in this
repository: leave it building, and extend it when the question is reopened.

`BinPcs` (`crates/dsig-binfield/src/pcs.rs`) folds one codeword at one rate: every stage's tree
commits the fold of the stage before on the fold image of its domain, and one query set walks every
stage. A per-level opening commits the first codeword at a high rate, cheap to encode, and the
folded polynomial of a later level again at a lower rate, on a domain of its own.

**What links two levels.** The new oracle cannot be checked by reading it at the old walk's points.
Its domain would have to contain the fold image, and a word equal to the fold there and to another
codeword `u` elsewhere agrees with `u` on `1 - 2^-D` of its domain (`D` the drop in `log2` of the
rate): `u` is in its list, and the next level's queries see the difference with probability `2^-D`
each. The link is WHIR's (`[ACFY25]`, STIR's `[ACFY24stir]` Lemma 5.4 has the same error vector):
after the new oracle `g'` the verifier draws an out-of-domain point `ζ` and the prover answers
`P'(ζ)`; the previous level's query walk ends in folded values `y_i` at points `z_i`, which become
the constraints `P'(z_i) = y_i`; with the answer and the running sum-check claim they are combined
by a fresh `γ` into one claim on `P'`. In the novel polynomial basis a codeword's value at `z` is
the multilinear `P~` at `(Ŵ_0(z), .., Ŵ_{l-1}(z))`, an eq-weight of the kind the ring switch's
weight already is, and `[CWYZ26]` Theorem 5.1 (linear claims through the affine combiner) is the
statement that the fold carries such a claim.

**The shape.** A `LevelRow` is a list of segments, each a `Row`: a maximal run of stages at one
rate, folded and queried as `BinPcs` does today (shared queries through the segment's stages, the
segment's own agreement, interpolation pair and query count). Segment `s + 1` starts where segment
`s` ends (`bitVars = 6 + finalVars` of the one before); the last segment's `finalVars` is the final
polynomial's. A segment's `[CWYZ26]` analysis is the single-rate analysis of its own row: the list
bound `l_s` at its level `0`, Theorem 4.10's numerators at its folds, the agreement loss over its own
folds only.

**Per-round errors** (`LevelRow.errs`, in round order, `q = 2^320`):

* round `0`, the ring switch: `l_0 · 1342 / q` (`OpeningFs.errOf` round `0`);
* each fold round `j` of segment `s`: `(2 l_s q + N_{s,j}) / q^2`, `N_{s,j}` Theorem 4.10's numerator
  at that fold of segment `s`'s code (`OpeningRounds.foldN` of the segment's shape);
* at each boundary from segment `s` to `s + 1`, three rounds:
  - the out-of-domain point: `l_{s+1}^2 · 2^w_{s+1} / q` (two of the `l_{s+1}` list members of the
    new oracle, polynomials of degree at most `2^w_{s+1}`, agree at the point; off that event at
    most one member matches the answer: `OpeningLevels.ood_collisions_le`, `ood_unique`);
  - segment `s`'s query round: `θ_s^t_s / 2^pow_s` (`QueryRoundSound` at segment `s`'s shape, with
    the new oracle's matching member as the final polynomial);
  - the combination coin `γ`: `l_{s+1} (t_s + 1) / q` (a member that misses one of the `t_s + 1`
    constraints and the claim passes the combined one at at most `t_s + 1` values of `γ`:
    `OpeningLevels.combine_roots_le`);
* each tail round of the last segment: `2 l / q`; its query round: `θ^t / 2^pow`.

A one-segment row has exactly the single-rate rounds (`OpeningLevels.errs_single`).

**The accounting** (`LevelRow.rbr`, `levelOk`, `meets`) is `Row.rbr`'s, segment by segment: the first
segment is charged `binPcsRbrErrorPow` at its list bound and `1024` claims (the batching and ring
switch included), every later segment `max(2 l_s/q, θ_s^t_s 2^-credit + mca_s/q^2)`, every boundary
its out-of-domain and combination terms; the envelope's challenge rounds add three a boundary and
one a grinding segment. A one-segment row's level and soundness are the row's (`rbr_single`,
`soundness_single`).
-/

namespace Dsig.ConcreteSecurity.BinPcsLevels

set_option autoImplicit false
set_option exponentiation.threshold 8192

open Dsig.ConcreteSecurity
open Dsig.ConcreteSecurity.BinPcsPlan
open Dsig.Spine (BinPcsShape binPcsRbrErrorPow binPcsQueryTerm classicalEnvelopeAt qromEnvelopeAt)

/-- A placeholder row for out-of-range reads. -/
def noRow : Row := ⟨0, .classical128, 0, [], 0, 0, 0, 0, 0, 0⟩

/-- A per-level opening: its segments, first to last. -/
structure LevelRow where
  segs : List Row
  deriving DecidableEq, Repr

/-- `l`, the segment's list bound (`[CWYZ26]` Lemma 3.2 at its level `0`). -/
def listOf (r : Row) : Nat := r.shape.listBound

/-- `q = 2^320`. -/
def qBits : Nat := 320

/-! ## The per-round errors -/

def ringErr (l : Nat) : Frac := ⟨l * 1342, 2 ^ 320, Nat.two_pow_pos 320⟩
def foldErr (l n : Nat) : Frac := ⟨l * 2 * 2 ^ 320 + n, 2 ^ 640, Nat.two_pow_pos 640⟩
def tailErr (l : Nat) : Frac := ⟨l * 2, 2 ^ 320, Nat.two_pow_pos 320⟩
def queryErr (r : Row) : Frac :=
  ⟨r.agreement ^ r.queries, 2 ^ r.powBits * (2 ^ 20) ^ r.queries,
    Nat.mul_pos (Nat.two_pow_pos _) (Nat.pow_pos (Nat.two_pow_pos 20))⟩
/-- Two of `l` members of degree at most `2^w` agree at a uniform point of `E`: at most `l^2 2^w`
of the `q` points. -/
def oodErr (l w : Nat) : Frac := ⟨l * l * 2 ^ w, 2 ^ 320, Nat.two_pow_pos 320⟩
/-- A member missing one of `t + 1` combined constraints passes at at most `t + 1` values of `γ`. -/
def combErr (l t : Nat) : Frac := ⟨l * (t + 1), 2 ^ 320, Nat.two_pow_pos 320⟩

/-- A segment's fold rounds at numerators `N`. -/
def foldErrs (r : Row) (N : Nat → Nat) : List Frac :=
  (List.range r.shape.totalFolds).map fun j => foldErr (listOf r) (N j)

/-- The three rounds between segment `r` and the next, `r'`: the out-of-domain point, `r`'s query
round, the combination coin. -/
def boundaryErrs (r r' : Row) : List Frac :=
  [oodErr (listOf r') (r'.bitVars - 6), queryErr r, combErr (listOf r') r.queries]

/-- The rounds after the ring switch, segment `s` onward, `N s j` segment `s`'s fold numerators. -/
def errsGo (N : Nat → Nat → Nat) : Nat → List Row → List Frac
  | _, [] => []
  | s, [r] => foldErrs r (N s) ++ (List.range r.finalVars).map (fun _ => tailErr (listOf r)) ++ [queryErr r]
  | s, r :: r' :: rest => foldErrs r (N s) ++ boundaryErrs r r' ++ errsGo N (s + 1) (r' :: rest)

namespace LevelRow

def head (lr : LevelRow) : Row := lr.segs.headD noRow
def last (lr : LevelRow) : Row := lr.segs.getLastD noRow
def target (lr : LevelRow) : Target := lr.head.target
def bitVars (lr : LevelRow) : Nat := lr.head.bitVars
def wordVars (lr : LevelRow) : Nat := lr.bitVars - 6
def finalVars (lr : LevelRow) : Nat := lr.last.finalVars
/-- Every stage of every segment, in order. -/
def stages (lr : LevelRow) : Nat := (lr.segs.map fun r => r.folds.length).sum
def boundaries (lr : LevelRow) : Nat := lr.segs.length - 1

/-- The per-round errors in round order (module docs), `N s j` segment `s`'s fold numerators. -/
def errs (lr : LevelRow) (N : Nat → Nat → Nat) : List Frac :=
  ringErr (listOf lr.head) :: errsGo N 0 lr.segs

/-- The numerators the accounting charges: `[CWYZ26]` Theorem 4.10 at each segment's folds
(`OpeningRounds.foldN` of the segment's shape). -/
def foldNums (lr : LevelRow) (s : Nat) : Nat → Nat :=
  Dsig.Spine.OpeningRounds.foldN (lr.segs.getD s noRow).shape

end LevelRow

/-! ## Shape -/

/-- Each later segment starts at the one before's final variables, at the same target. -/
def chained : List Row → Bool
  | a :: b :: rest => decide (b.bitVars = 6 + a.finalVars) && decide (b.target = a.target) && chained (b :: rest)
  | _ => true

/-- A segment's own limits: `BinPcsParams::new_with_schedule`'s for a rate, a fold schedule and
grinding, with the segment's final variables free (a later segment starts there). -/
def segOk (r : Row) : Bool :=
  decide (1 ≤ r.logInvRate) && decide (r.logInvRate ≤ 9)
    && decide (r.bitVars + r.logInvRate ≤ 66)
    && !r.folds.isEmpty && r.folds.all (fun k => decide (1 ≤ k) && decide (k ≤ 8))
    && decide (r.folds.sum + r.finalVars = r.wordVars)
    && decide (r.powBits ≤ 63) && decide (0 < r.queries)

namespace LevelRow

/-- The segments chain, each is within its limits, the final polynomial has `6..12` variables, the
table has at least `2^13` bits and at most `64` stages, and the proximity analysis holds at every
segment's witness. -/
def shapeOk (lr : LevelRow) : Bool :=
  !lr.segs.isEmpty && chained lr.segs && lr.segs.all segOk
    && decide (6 ≤ lr.finalVars) && decide (lr.finalVars ≤ 12) && decide (7 + lr.finalVars ≤ lr.bitVars)
    && decide (lr.stages ≤ 64)
    && lr.segs.all fun r => r.shape.proximity.isSome

/-- A later segment's round-by-round terms: the sum-check rounds' `2 l/q`, and its query round with
the folds' MCA error. -/
def laterRbr (r : Row) : Frac :=
  Frac.max ⟨2 * listOf r, 2 ^ 320, Nat.two_pow_pos 320⟩
    (binPcsQueryTerm r.shape * Frac.twoNeg r.credit + ⟨r.shape.mcaNum, 2 ^ 640, Nat.two_pow_pos 640⟩)

/-- The terms of a boundary into segment `r'` after segment `r`. -/
def boundaryRbr (r r' : Row) : Frac :=
  Frac.max (oodErr (listOf r') (r'.bitVars - 6)) (combErr (listOf r') r.queries)

def rbrGo : List Row → Frac
  | [] => 0
  | [_] => 0
  | r :: r' :: rest => Frac.max (Frac.max (laterRbr r') (boundaryRbr r r')) (rbrGo (r' :: rest))

/-- The round-by-round error under the accounting (module docs). -/
def rbr (lr : LevelRow) : Frac := Frac.max lr.head.rbr (rbrGo lr.segs)

/-- The challenge rounds the QROM envelope charges: the first segment's (`Row.challengeRounds`),
each later segment's stages and grinding, three per boundary. -/
def challengeRounds (lr : LevelRow) : Nat :=
  lr.head.challengeRounds + ((lr.segs.drop 1).map fun r =>
    r.folds.length + (if 0 < r.powBits then 1 else 0) + 3).sum

def rbrBits (lr : LevelRow) : Nat := lr.head.rbrBits
def soundnessBits (lr : LevelRow) : Nat := lr.head.soundnessBits

/-- The target's envelope at `k` challenge rounds (`Row.soundness`'s, by target). -/
def envelope (t : Target) (k : Nat) (e : Frac) : Frac :=
  match t with
  | .classical128 => classicalEnvelopeAt 384 e
  | .qrom128 | .qrom148 => qromEnvelopeAt 64 k 384 e
  | .common128 => e
  | .everyday80 => Row.everyday80Envelope 256 k e

def soundness (lr : LevelRow) : Frac := envelope lr.target lr.challengeRounds lr.rbr

def levelOk (lr : LevelRow) : Bool :=
  decide (lr.rbr ≤ Frac.twoNeg lr.rbrBits) && decide (lr.soundness ≤ Frac.twoNeg lr.soundnessBits)

def meets (lr : LevelRow) : Bool := lr.shapeOk && lr.levelOk

/-- Segment `s` with `t` queries. -/
def withQueries (lr : LevelRow) (s t : Nat) : LevelRow :=
  ⟨lr.segs.modify s fun r => { r with queries := t }⟩

/-- One query fewer in any segment misses the level or the target. -/
def tight (lr : LevelRow) : Bool :=
  (List.range lr.segs.length).all fun s =>
    !(lr.withQueries s ((lr.segs.getD s noRow).queries - 1)).levelOk

/-! ## One segment is a `Row` -/

theorem rbr_single (r : Row) : (⟨[r]⟩ : LevelRow).rbr = Frac.max r.rbr 0 := rfl

theorem rbr_single_le (r : Row) : (⟨[r]⟩ : LevelRow).rbr ≤ r.rbr := by
  rw [rbr_single]
  unfold Frac.max
  split
  · exact Frac.zero_le _
  · exact Frac.le_refl _

theorem challengeRounds_single (r : Row) : (⟨[r]⟩ : LevelRow).challengeRounds = r.challengeRounds := by
  simp [challengeRounds, head]

/-- A one-segment row meets its level and target when the row does. -/
theorem levelOk_single {r : Row} (h : r.levelOk = true) : (⟨[r]⟩ : LevelRow).levelOk = true := by
  unfold Row.levelOk at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  have hr := rbr_single_le r
  unfold levelOk
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨Frac.le_trans hr h.1, ?_⟩
  show soundness ⟨[r]⟩ ≤ Frac.twoNeg r.soundnessBits
  have h2 := h.2
  unfold Row.soundness at h2
  unfold soundness envelope
  rw [show (⟨[r]⟩ : LevelRow).target = r.target from rfl, challengeRounds_single]
  cases ht : r.target <;> simp only [ht] at h2 ⊢
  · exact Frac.le_trans (Dsig.Spine.classicalEnvelopeAt_mono (Nat.le_refl _) hr) h2
  · exact Frac.le_trans (Dsig.Spine.qromEnvelopeAt_mono (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _) hr) h2
  · exact Frac.le_trans (Dsig.Spine.qromEnvelopeAt_mono (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _) hr) h2
  · exact Frac.le_trans hr h2
  · exact Frac.le_trans (Row.everyday80Envelope_mono hr) h2

end LevelRow

#assert_std_axioms LevelRow.rbr_single_le LevelRow.levelOk_single

end Dsig.ConcreteSecurity.BinPcsLevels
