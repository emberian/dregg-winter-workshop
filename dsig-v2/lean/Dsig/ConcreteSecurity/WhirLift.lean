-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.ConcreteSecurity.Whir

/-!
# WHIR: lifted plans

A lifted opening (`dsig_whir::lift`) runs the rounds of a plain schedule on the combination of
`rows` committed rows. Its schedule is the plain schedule of the combined row
(`Schedule::from_plan_rows`) with one more challenge round, the row challenge, and one more
term for it:

* `liftTerm`: `(rows - 1) err* + (l + 1) / |E|`, with `err*` the mutual correlated agreement
  error and `l` the list size of round 0. `Dsig.Crypto.LiftWhir.notMutual_count_le` and
  `rowBad_count_le` count the two parts.

The out-of-domain term of round 0 is unchanged and is now about the commitment's points
(`Dsig.Crypto.LiftWhir.deepBad_count_le`), and the combination term covers the claims on the
combined row (`gammaBad_count_le`).

`liftCheck` decides, in exact arithmetic, what `check` decides for a plain schedule with the
budget of one more challenge round, and that the row term is within it. `liftedPlans` are the
shipped plans, `dsig_whir::plans::LIFT_PLANS`: what `LiftParams::new(n)` gives for every table
of `2^10` to `2^30` cells. A test of the crate holds its table to these rows.
-/

namespace Dsig.ConcreteSecurity.Whir

open Dsig.ConcreteSecurity

/-- The row-challenge term of a lifted opening over `rows` rows. -/
def liftTerm (x : Rad) (rows : Nat) : Frac :=
  (⟨rows - 1, 1, Nat.one_pos⟩ : Frac) * x.mca + overE (x.list + 1)

/-- The round-by-round terms of a lifted schedule: the row term, then the plain terms. -/
def liftTerms (s : Schedule) (rows : Nat) : List Frac :=
  match rads s with
  | [] => []
  | x :: _ => liftTerm x rows :: terms s

/-- `check` for a lifted schedule over `rows` rows. -/
def liftCheck (s : Schedule) (rows : Nat) : Bool :=
  !s.zk && decide (2 ≤ rows) && !s.rounds.isEmpty && s.rounds.all (roundCert s.regime)
    && (liftTerms s rows).all (fun t => decide (t ≤ budget (kBound s + 1)))
    && decide (challengeRounds s + 1 < 2 ^ 9)
    && decide (verifierQueries s + (challengeRounds s + 1) ≤ 2 ^ 15)
    && decide (maxDepth s ≤ 28) && domainsOk s.rounds
    && decide (budget (kBound s + 1) ≤ Frac.twoNeg 264)
    && decide (qromEnvelope logQueryBudget (challengeRounds s + 1) (budget (kBound s + 1))
        ≤ Frac.twoNeg targetBits)
    && decide (romEnvelope logQueryBudget (budget (kBound s + 1)) ≤ Frac.twoNeg 200)

/-- Every term of a checked lifted schedule is within the budget. -/
theorem liftCheck_terms (s : Schedule) (rows : Nat) (h : liftCheck s rows = true) :
    ∀ t ∈ liftTerms s rows, t ≤ budget (kBound s + 1) := by
  simp only [liftCheck, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  exact h.1.1.1.1.1.1.1.2

/-- A checked lifted schedule meets the QROM envelope at `2^-128` with its challenge rounds. -/
theorem liftCheck_qrom (s : Schedule) (rows : Nat) (h : liftCheck s rows = true) :
    qromEnvelope logQueryBudget (challengeRounds s + 1) (budget (kBound s + 1))
      ≤ Frac.twoNeg targetBits := by
  simp only [liftCheck, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  exact h.1.2

/-- The shipped plain plan of 13 variables passes `check` and not `liftCheck` for 8 rows: its
round-0 radius was chosen against one line and does not cover the row term. -/
theorem plain_plan_is_not_a_lifted_plan :
    check (buildWithDomains .johnsonLinear 13 false 1 [(5,17,125,0,8)] 16) = true ∧
      liftCheck (buildWithDomains .johnsonLinear 13 false 1 [(5,17,125,0,8)] 16) 8 = false := by
  decide +kernel

/-- The shipped plans `LiftParams::new(n)` gives (8 rows, first fold 2, 16 bits of proof of work):
for a table of `n` variables, the schedule of the combined row, `n - 3` variables, without
blinding. Rows are `(fold, logDomain, queries, oodNext, eta)` as in `shippedRows`. -/
def liftedPlans : List (Nat × Schedule) :=
  [(10, buildWithDomains .johnsonLinear 7 false 1 [(2,8,499,0,1)] 16),
   (11, buildWithDomains .johnsonLinear 8 false 1 [(2,9,499,0,1)] 16),
   (12, buildWithDomains .johnsonLinear 9 false 1 [(2,13,125,0,5)] 16),
   (13, buildWithDomains .johnsonLinear 10 false 1 [(2,14,125,0,7)] 16),
   (14, buildWithDomains .johnsonLinear 11 false 1 [(2,15,126,1,10),(2,14,100,0,4)] 16),
   (15, buildWithDomains .johnsonLinear 12 false 1 [(2,16,126,1,12),(2,15,100,0,6)] 16),
   (16, buildWithDomains .johnsonLinear 13 false 1 [(2,17,126,1,15),(3,16,100,0,8)] 16),
   (17, buildWithDomains .johnsonLinear 14 false 1 [(2,18,126,1,19),(4,17,100,0,10)] 16),
   (18, buildWithDomains .johnsonLinear 15 false 1 [(2,19,127,1,25),(3,18,101,1,13),(2,17,72,0,16)] 16),
   (19, buildWithDomains .johnsonLinear 16 false 1 [(2,20,127,1,32),(3,19,101,1,16),(3,18,72,0,21)] 16),
   (20, buildWithDomains .johnsonLinear 17 false 1 [(2,21,128,1,40),(3,20,101,1,21),(4,19,72,0,26)] 16),
   (21, buildWithDomains .johnsonLinear 18 false 1 [(2,22,129,1,52),(4,21,101,1,26),(4,20,64,0,43)] 16),
   (22, buildWithDomains .johnsonLinear 19 false 1 [(2,21,258,1,25),(3,20,168,1,13),(3,19,101,1,16),(3,18,72,0,21)] 16),
   (23, buildWithDomains .johnsonLinear 20 false 1 [(2,22,260,1,32),(3,21,169,1,16),(3,20,101,1,21),(4,19,72,0,26)] 16),
   (24, buildWithDomains .johnsonLinear 21 false 1 [(2,23,263,1,40),(3,22,169,1,21),(4,21,101,1,26),(4,20,64,0,43)] 16),
   (25, buildWithDomains .johnsonLinear 22 false 1 [(2,24,268,1,52),(3,23,170,1,26),(3,22,102,1,32),(3,21,73,1,43),(3,20,57,0,51)] 16),
   (26, buildWithDomains .johnsonLinear 23 false 1 [(2,25,273,1,64),(3,24,171,1,32),(3,23,102,1,43),(4,22,73,1,52),(3,21,51,0,86)] 16),
   (27, buildWithDomains .johnsonLinear 24 false 1 [(2,26,282,1,86),(3,25,173,1,43),(4,24,103,1,52),(4,23,64,1,86),(3,22,48,0,171)] 16),
   (28, buildWithDomains .johnsonLinear 25 false 1 [(2,27,300,1,128),(4,26,174,1,52),(4,25,87,1,86),(4,24,59,1,171),(3,20,57,0,51)] 16),
   (29, buildWithDomains .johnsonLinear 26 false 1 [(2,28,320,1,171),(3,27,178,1,74),(4,26,105,1,86),(3,25,66,1,171),(3,23,58,1,128),(3,20,57,0,51)] 16),
   (30, buildWithDomains .johnsonLinear 27 false 1 [(2,28,753,1,128),(3,27,268,1,52),(4,26,131,1,74),(3,25,75,1,128),(4,24,59,1,171),(3,20,57,0,51)] 16)]

/-- Every lifted plan passes `liftCheck` for 8 rows. -/
theorem liftedPlans_checked : liftedPlans.all (fun p => liftCheck p.2 8) = true := by
  decide +kernel

/-- The query counts are needed: with one query fewer in round 0, the plan of `n = 16` fails. -/
theorem lifted16_fails_with_one_fewer_query :
    liftCheck (buildWithDomains .johnsonLinear 13 false 1 [(2,17,125,1,15),(3,16,100,0,8)] 16) 8
      = false := by
  decide +kernel

/-- The row term sets the radius: with the radius index of round 0 one lower, the plan of
`n = 16` passes `check` as a plain schedule and fails for 8 rows. -/
theorem lifted16_radius_is_set_by_the_row_term :
    check (buildWithDomains .johnsonLinear 13 false 1 [(2,17,126,1,14),(3,16,100,0,8)] 16) = true ∧
      liftCheck (buildWithDomains .johnsonLinear 13 false 1 [(2,17,126,1,14),(3,16,100,0,8)] 16) 8
        = false := by
  decide +kernel

/-- The plans of the sizes `docs/notes/whir-lifted-openings.md` measures. -/
def measuredPlans : List (Nat × Schedule) := liftedPlans.filter fun p => p.1 == 16 || p.1 == 18 || p.1 == 20

theorem measuredPlans_sizes : measuredPlans.map (·.1) = [16, 18, 20] := by decide +kernel

/-- The measured plans are for 8 rows: none of them covers 16. -/
theorem measuredPlans_not_for_sixteen_rows :
    measuredPlans.all (fun p => !liftCheck p.2 16) = true := by
  decide +kernel

end Dsig.ConcreteSecurity.Whir
