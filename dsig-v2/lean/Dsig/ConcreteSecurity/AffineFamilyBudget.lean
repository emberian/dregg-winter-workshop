import Dsig.ConcreteSecurity.EvmJoinSplitPlan

/-!
# A second numerical route to affine BinPcs on the Quarter payment

Assume Dao–Kominers–Thaler (2026/2056) Thm 5.12 and Cor 7.2. Apply the latter to
the two directions g and xg. The three representatives F, G, H have degree ≤ d
on the same agreement set. At A > d+1 distinct points H = XG identically by
root counting, hence deg G < d. See the research note for the reduction.

The calculation retains the original CWYZ agreement losses, uses Whir's
Johnson-linear multiplicity bound, replaces its field by 2^320, and charges
the affine-family denominator q−1. It checks arithmetic only. It neither
modifies the shipped row nor proves the assumed MCA theorem.
-/
namespace Dsig.ConcreteSecurity.AffineFamilyBudget

open Dsig.Spine BinPcsPlan

/-- DKT 5.12 asks for m at least 3 and at least sqrt(d/n)/(2(A/n−sqrt(d/n))).
Check (2m+1) sqrt(d n) ≤ 2m A by squaring. This avoids approximating roots.
The original degree is d, hence dimension d+1. -/
def term (c m j : Nat) : Nat :=
  match BinPcsAffine.level 14 9 8 c j with
  | none => (binPcsFieldSize 320)
  | some (n, d, a) =>
    if 1 ≤ d ∧ d + 1 < a ∧ a ≤ n ∧ 3 ≤ m ∧ (2*m + 1)^2 * d * n ≤ (2*m*a)^2
    then BinPcsAffine.ceilDiv ((2*m + 1)^3 * n^2) (3*d)
    else (binPcsFieldSize 320)

/-- Sum the rounded exceptional counts over the common denominator q−1.
An invalid level costs more than probability one and cannot pass. -/
def affineError (c m : Nat) : Frac :=
  let total := [1, 2, 3, 4, 5, 6].foldl (fun e j => e + term c m j) 0
  Frac.ofDiv total ((binPcsFieldSize 320) - 1)

/-- Same four round bounds as binPcsRbrErrorPow, with the alternative MCA sum. -/
def rbr (c m queries grind : Nat) : Frac :=
  let l := (BinPcsAffine.listBound? 14 9 8 c).getD (binPcsFieldSize 320)
  let p := { evmJoinSplit.shape with agreement := c, queries := queries }
  let overQ := fun a => Frac.ofDiv (a * l) (binPcsFieldSize 320)
  let tested := binPcsQueryTerm p * Frac.twoNeg (grind / 2) + affineError c m
  Frac.max (Frac.max (overQ (Row.maxClaims - 1)) (overQ 319)) (Frac.max (overQ 2) tested)

def fits (c m queries grind : Nat) : Bool :=
  let e := rbr c m queries grind
  let row := { evmJoinSplit with powBits := grind }
  decide (e ≤ Frac.twoNeg row.rbrBits) &&
    decide (qromEnvelopeAt 64 row.challengeRounds 384 e ≤ Frac.twoNeg 128)

set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

/-- Controls. These alternatives use the shipped CWYZ bounds and pass
the existing row checker, without relying on family MCA. -/
theorem current_options :
    { evmJoinSplit with queries := 57, powBits := 24 }.meets = true ∧
    { evmJoinSplit with queries := 58, powBits := 16 }.meets = true ∧
    { evmJoinSplit with queries := 59, powBits := 8 }.meets = true ∧
    { evmJoinSplit with queries := 60, powBits := 0 }.meets = true := by decide +kernel

theorem quarter_options :
    fits 46700 68 57 18 = true ∧
    fits 46700 68 58 10 = true ∧
    fits 46700 68 59 0 = true := by decide +kernel

/-- Raising agreement slightly still clears the round threshold but fails
the second (QROM) comparison under this bound. -/
theorem quarter57_near_miss :
    rbr 47000 37 57 18 ≤ Frac.twoNeg 264 ∧
    fits 47000 37 57 18 = false := by decide +kernel

/-- Even the query term alone at the first grid point above sqrt(1/512)
exceeds the round budget at 56 queries. -/
theorem quarter56_query :
    Frac.twoNeg 264 < binPcsQueryTerm
      { evmJoinSplit.shape with agreement := 46341, queries := 56 } *
        Frac.twoNeg evmJoinSplit.credit := by decide +kernel

#assert_std_axioms current_options
#assert_std_axioms quarter_options
#assert_std_axioms quarter57_near_miss
#assert_std_axioms quarter56_query

end Dsig.ConcreteSecurity.AffineFamilyBudget
