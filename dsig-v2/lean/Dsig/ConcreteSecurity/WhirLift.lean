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
plans `LiftParams::new(n)` gives for the sizes `docs/notes/whir-lifted-openings.md` measures.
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

/-- The plans `LiftParams::new(n)` gives (8 rows, first fold 2, 16 bits of proof of work) for
`n = 16, 18, 20`: the schedule of the combined row, `n - 3` variables, without blinding. Rows are
`(fold, logDomain, queries, oodNext, eta)` as in `shippedRows`. -/
def liftedPlans : List (Nat × Schedule) :=
  [(16, buildWithDomains .johnsonLinear 13 false 1 [(2,17,126,1,15),(3,16,100,0,8)] 16),
   (18, buildWithDomains .johnsonLinear 15 false 1 [(2,19,127,1,25),(3,18,101,1,13),(2,17,72,0,16)] 16),
   (20, buildWithDomains .johnsonLinear 17 false 1 [(2,21,128,1,40),(3,20,101,1,21),(4,19,72,0,26)] 16)]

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

/-- The plans are for 8 rows: none of them covers 16. -/
theorem liftedPlans_not_for_sixteen_rows :
    liftedPlans.all (fun p => !liftCheck p.2 16) = true := by
  decide +kernel

end Dsig.ConcreteSecurity.Whir
