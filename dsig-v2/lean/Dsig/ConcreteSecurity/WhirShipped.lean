import Dsig.ConcreteSecurity.Whir

/-!
# WHIR: the shipped schedules

The schedules the Rust code opens, for `n = 7..30` committed variables:

* `shippedRows`: the plan table `crates/dsig-whir/src/plans.rs` (`PLANS`), which
  `WhirParams::new(n, zk)` reads (`Schedule::shipped`): unique-decoding rows `shippedUD`
  (without zero knowledge `n = 7..11, 30`) and Johnson-linear rows
  `shippedJLPlans` (`n = 8..30` with zero knowledge, `n = 12..29` without), all using 16-bit
  proof-of-work query grinding, wider initial rates, and adaptive domain shrinkage. No row is in
  the Johnson regime of `BCIKS20_Thm1_5_Johnson`;
* `shippedJLRegime`: `WhirParams::with_regime(n, Regime::JohnsonLinear, true)`, opened by
  `dsig-ring-switch`;
* `shippedJLOptimized`: `Schedule::optimized(n, Regime::JohnsonLinear, 128.0, true)`, opened by
  `dsig-dark-coord`, `n = 11..30`;
* `shippedPairs`: the pair table (`PAIR_PLANS`, `PairParams::shipped(n)`), opened by `dsig-piop`
  for equal-size batch and `psi` commitments with zero knowledge (`JohnsonLinear` at
  `n = 8..28, 30`, `UniqueDecoding` at `n = 29`).

Each single row is `buildWithDomains regime n zk ood0 [(fold, logDomain, queries, oodNext, eta), ...] grind`
and each pair `buildPairWithDomains regime n zk logDomain0 ood0 (k0, t0, eta0) gOod [...] grind`;
dimensions and blinding are derived. `check` and `pairCheck` are decided for every row by kernel
reduction (`decide +kernel`), and the theorems below instantiate the bounds of
`Dsig.ConcreteSecurity.Whir` for every row.

The descriptor lines pinned at the end are recomputed from the calculator by
`crates/dsig-whir/tests/lean_concrete_security.rs`. Besides the protocol data a line carries
`rbr_sixteenths`, the round-by-round level `-log2` of the largest term in sixteenths of a bit,
rounded down: here from the exact terms, there from the calculator's `f64` bits.
-/

namespace Dsig.ConcreteSecurity.Whir

open Dsig.ConcreteSecurity

/-- The plan table, `crates/dsig-whir/src/plans.rs` (`PLANS`), in its order: `WhirParams::new(n, zk)`
(`Schedule::shipped`), the schedule of every single opening except the two below. -/
def shippedRows : List (String × Schedule) :=
  [("shipped", buildWithDomains .uniqueDecoding 7 false 0 [(5,8,599,0,0)] 16),
   ("shipped", buildWithDomains .uniqueDecoding 8 false 0 [(6,9,599,0,0)] 16),
   ("shipped", buildWithDomains .johnsonLinear 8 true 2 [(3,15,105,1,6),(2,12,104,0,1)] 16),
   ("shipped", buildWithDomains .uniqueDecoding 9 false 0 [(7,10,599,0,0)] 16),
   ("shipped", buildWithDomains .johnsonLinear 9 true 2 [(3,15,113,1,6),(2,12,112,0,1)] 16),
   ("shipped", buildWithDomains .uniqueDecoding 10 false 0 [(7,11,599,0,0)] 16),
   ("shipped", buildWithDomains .johnsonLinear 10 true 2 [(5,16,145,0,6)] 16),
   ("shipped", buildWithDomains .uniqueDecoding 11 false 0 [(7,12,599,0,0)] 16),
   ("shipped", buildWithDomains .johnsonLinear 11 true 2 [(3,15,153,1,4),(3,14,95,0,5)] 16),
   ("shipped", buildWithDomains .johnsonLinear 12 false 1 [(4,16,125,0,7)] 16),
   ("shipped", buildWithDomains .johnsonLinear 12 true 2 [(4,16,152,1,6),(2,15,80,0,8)] 16),
   ("shipped", buildWithDomains .johnsonLinear 13 false 1 [(5,17,125,0,8)] 16),
   ("shipped", buildWithDomains .johnsonLinear 13 true 2 [(4,17,138,1,8),(2,16,76,0,11)] 16),
   ("shipped", buildWithDomains .johnsonLinear 14 false 1 [(4,18,126,1,10),(2,17,72,0,16)] 16),
   ("shipped", buildWithDomains .johnsonLinear 14 true 2 [(4,18,132,1,10),(3,17,74,0,15)] 16),
   ("shipped", buildWithDomains .johnsonLinear 15 false 1 [(5,19,126,1,13),(2,18,63,0,26)] 16),
   ("shipped", buildWithDomains .johnsonLinear 15 true 2 [(5,19,132,1,12),(3,18,65,0,24)] 16),
   ("shipped", buildWithDomains .johnsonLinear 16 false 1 [(5,20,126,1,16),(3,19,63,0,32)] 16),
   ("shipped", buildWithDomains .johnsonLinear 16 true 2 [(5,20,129,1,16),(4,19,64,0,32)] 16),
   ("shipped", buildWithDomains .johnsonLinear 17 false 1 [(5,21,127,1,21),(4,20,64,0,43)] 16),
   ("shipped", buildWithDomains .johnsonLinear 17 true 2 [(5,21,128,1,20),(3,20,64,1,43),(2,19,51,0,51)] 16),
   ("shipped", buildWithDomains .johnsonLinear 18 false 1 [(5,22,127,1,26),(3,21,64,1,52),(2,20,51,0,73)] 16),
   ("shipped", buildWithDomains .johnsonLinear 18 true 2 [(5,22,128,1,26),(3,21,64,1,52),(3,20,51,0,73)] 16),
   ("shipped", buildWithDomains .johnsonLinear 19 false 1 [(5,23,127,1,32),(3,22,64,1,74),(3,21,51,0,86)] 16),
   ("shipped", buildWithDomains .johnsonLinear 19 true 2 [(5,23,128,1,32),(3,22,64,1,74),(4,21,51,0,86)] 16),
   ("shipped", buildWithDomains .johnsonLinear 20 false 1 [(5,24,128,1,43),(3,23,64,1,86),(4,22,52,0,128)] 16),
   ("shipped", buildWithDomains .johnsonLinear 20 true 2 [(5,24,129,1,43),(4,23,65,1,86),(4,22,48,0,171)] 16),
   ("shipped", buildWithDomains .johnsonLinear 21 false 1 [(5,25,129,1,52),(3,24,65,1,128),(2,23,52,1,171),(3,22,48,0,171)] 16),
   ("shipped", buildWithDomains .johnsonLinear 21 true 2 [(6,25,130,1,52),(4,24,59,1,171),(4,20,57,0,51)] 16),
   ("shipped", buildWithDomains .johnsonLinear 22 false 1 [(5,24,258,1,26),(3,23,85,1,52),(3,22,64,1,74),(3,21,51,0,86)] 16),
   ("shipped", buildWithDomains .johnsonLinear 22 true 2 [(5,24,260,1,26),(4,23,85,1,52),(3,22,57,1,86),(3,21,47,0,128)] 16),
   ("shipped", buildWithDomains .johnsonLinear 23 false 1 [(5,25,260,1,32),(3,24,86,1,74),(3,23,64,1,86),(4,22,52,0,128)] 16),
   ("shipped", buildWithDomains .johnsonLinear 23 true 2 [(5,25,262,1,32),(4,24,86,1,74),(3,23,58,1,128),(4,22,48,0,171)] 16),
   ("shipped", buildWithDomains .johnsonLinear 24 false 1 [(5,26,265,1,43),(3,25,87,1,86),(3,24,65,1,128),(2,23,52,1,171),(3,22,48,0,171)] 16),
   ("shipped", buildWithDomains .johnsonLinear 24 true 2 [(5,26,266,1,43),(4,25,87,1,86),(4,24,59,1,171),(4,20,57,0,51)] 16),
   ("shipped", buildWithDomains .johnsonLinear 25 false 1 [(5,27,268,1,52),(3,26,88,1,128),(3,25,66,1,171),(3,23,58,1,128),(3,20,57,0,51)] 16),
   ("shipped", buildWithDomains .johnsonLinear 25 true 2 [(5,27,270,1,52),(3,26,88,1,128),(4,25,66,1,171),(3,22,57,1,86),(3,19,56,0,43)] 16),
   ("shipped", buildWithDomains .johnsonLinear 26 false 1 [(5,28,277,1,74),(3,27,90,1,171),(4,25,75,1,128),(3,21,73,1,43),(3,18,72,0,21)] 16),
   ("shipped", buildWithDomains .johnsonLinear 26 true 2 [(5,28,278,1,74),(4,27,90,1,171),(4,24,74,1,86),(3,20,72,1,32),(3,17,72,0,16)] 16),
   ("shipped", buildWithDomains .johnsonLinear 27 false 1 [(4,29,282,1,86),(4,28,110,1,171),(3,26,76,1,171),(3,23,74,1,74),(3,20,72,1,32),(2,17,72,0,16)] 16),
   ("shipped", buildWithDomains .johnsonLinear 27 true 2 [(4,29,283,1,86),(4,28,110,1,171),(4,26,76,1,171),(4,22,73,1,52),(4,18,72,0,20)] 16),
   ("shipped", buildWithDomains .johnsonLinear 28 false 1 [(5,30,300,1,128),(3,28,110,1,171),(3,25,104,1,74),(3,22,102,1,32),(3,19,101,1,16),(3,16,100,0,8)] 16),
   ("shipped", buildWithDomains .johnsonLinear 28 true 2 [(5,30,302,1,128),(4,28,110,1,171),(3,24,103,1,52),(3,21,102,1,26),(3,18,101,1,13),(3,15,100,0,6)] 16),
   ("shipped", buildWithDomains .johnsonLinear 29 false 1 [(6,31,320,1,171),(3,28,110,1,171),(3,25,104,1,74),(3,22,102,1,32),(3,19,101,1,16),(3,16,100,0,8)] 16),
   ("shipped", buildWithDomains .johnsonLinear 29 true 2 [(6,31,322,1,171),(4,28,110,1,171),(3,24,103,1,52),(3,21,102,1,26),(3,18,101,1,13),(3,15,100,0,6)] 16),
   ("shipped", buildWithDomains .uniqueDecoding 30 false 0 [(6,32,367,0,0),(4,28,273,0,0),(3,24,273,0,0),(3,21,273,0,0),(3,18,273,0,0),(3,15,273,0,0)] 16),
   ("shipped", buildWithDomains .johnsonLinear 30 true 2 [(5,31,766,1,128),(4,29,141,1,171),(4,25,130,1,52),(4,21,127,1,20),(3,17,126,1,8),(3,14,125,0,4)] 16)]

/-- The unique-decoding rows of the plan table. -/
def shippedUD : List (String × Schedule) := shippedRows.filter fun p => p.2.regime == .uniqueDecoding

/-- The Johnson-linear rows of the plan table. -/
def shippedJLPlans : List (String × Schedule) := shippedRows.filter fun p => p.2.regime == .johnsonLinear

/-- `WhirParams::with_regime(n, JohnsonLinear, true)` (fold 4), which `dsig-ring-switch` opens, `n = 8..23`. -/
def shippedJLRegime : List (String × Schedule) :=
  [("regime", buildWithDomains .johnsonLinear 8 true 2 [(4,15,150,1,5),(2,14,82,0,5)]),
   ("regime", buildWithDomains .johnsonLinear 9 true 2 [(4,15,160,1,5),(2,14,84,0,5)]),
   ("regime", buildWithDomains .johnsonLinear 10 true 2 [(4,15,176,1,4),(2,14,88,0,5)]),
   ("regime", buildWithDomains .johnsonLinear 11 true 2 [(4,15,210,1,4),(3,14,96,0,5)]),
   ("regime", buildWithDomains .johnsonLinear 12 true 2 [(4,15,278,1,3),(4,14,108,0,4)]),
   ("regime", buildWithDomains .johnsonLinear 13 true 2 [(4,16,218,1,5),(4,15,98,0,7)]),
   ("regime", buildWithDomains .johnsonLinear 14 true 2 [(4,16,339,1,4),(4,15,117,1,6),(1,14,70,0,3)]),
   ("regime", buildWithDomains .johnsonLinear 15 true 2 [(4,17,298,1,5),(4,16,111,1,8),(2,15,69,0,9)]),
   ("regime", buildWithDomains .johnsonLinear 16 true 2 [(4,18,286,1,6),(4,17,110,1,10),(3,16,68,0,14)]),
   ("regime", buildWithDomains .johnsonLinear 17 true 2 [(4,18,618,1,5),(4,17,138,1,8),(4,16,78,0,12)]),
   ("regime", buildWithDomains .johnsonLinear 18 true 2 [(4,19,593,1,7),(4,18,137,1,10),(4,17,77,1,16),(1,16,54,0,18)]),
   ("regime", buildWithDomains .johnsonLinear 19 true 2 [(4,20,567,1,8),(4,19,135,1,13),(4,18,77,1,20),(2,17,54,0,28)]),
   ("regime", buildWithDomains .johnsonLinear 20 true 2 [(4,21,570,1,10),(4,20,136,1,16),(4,19,77,1,26),(3,18,54,0,41)]),
   ("regime", buildWithDomains .johnsonLinear 21 true 2 [(4,22,576,1,13),(4,21,136,1,20),(4,20,77,1,32),(4,19,54,0,51)]),
   ("regime", buildWithDomains .johnsonLinear 22 true 2 [(4,23,581,1,16),(4,22,137,1,26),(4,21,78,1,43),(4,20,55,1,73),(1,19,42,0,120)]),
   ("regime", buildWithDomains .johnsonLinear 23 true 2 [(4,24,588,1,20),(4,23,137,1,32),(4,22,78,1,52),(4,21,55,1,86),(2,20,43,0,167)])]

/-- `Schedule::optimized(n, JohnsonLinear, 128, true)`, which `dsig-dark-coord` opens, `n = 11..30`. -/
def shippedJLOptimized : List (String × Schedule) :=
  [("optimized", buildWithDomains .johnsonLinear 11 true 2 [(5,16,175,0,5)]),
   ("optimized", buildWithDomains .johnsonLinear 12 true 2 [(3,16,148,1,6),(2,15,95,0,7)]),
   ("optimized", buildWithDomains .johnsonLinear 13 true 2 [(4,17,148,1,8),(2,16,81,0,11)]),
   ("optimized", buildWithDomains .johnsonLinear 14 true 2 [(4,18,141,1,10),(3,17,79,0,15)]),
   ("optimized", buildWithDomains .johnsonLinear 15 true 2 [(5,19,141,1,12),(3,18,69,0,24)]),
   ("optimized", buildWithDomains .johnsonLinear 16 true 2 [(5,20,138,1,16),(4,19,68,0,32)]),
   ("optimized", buildWithDomains .johnsonLinear 17 true 2 [(5,21,136,1,20),(3,20,68,1,43),(2,19,54,0,51)]),
   ("optimized", buildWithDomains .johnsonLinear 18 true 2 [(5,22,136,1,26),(3,21,68,1,52),(3,20,55,0,73)]),
   ("optimized", buildWithDomains .johnsonLinear 19 true 2 [(5,23,136,1,32),(4,22,68,1,74),(3,21,50,0,128)]),
   ("optimized", buildWithDomains .johnsonLinear 20 true 2 [(5,24,137,1,43),(4,23,69,1,86),(4,22,51,0,171)]),
   ("optimized", buildWithDomains .johnsonLinear 21 true 2 [(6,25,138,1,52),(4,24,62,1,171),(4,20,60,0,51)]),
   ("optimized", buildWithDomains .johnsonLinear 22 true 2 [(5,25,185,1,43),(3,24,79,1,86),(3,23,62,1,128),(4,22,51,0,171)]),
   ("optimized", buildWithDomains .johnsonLinear 23 true 2 [(5,26,186,1,52),(4,25,80,1,128),(4,23,62,1,128),(3,19,60,0,43)]),
   ("optimized", buildWithDomains .johnsonLinear 24 true 2 [(5,27,190,1,74),(4,26,81,1,171),(4,24,62,1,171),(4,20,60,0,51)]),
   ("optimized", buildWithDomains .johnsonLinear 25 true 2 [(6,28,192,1,86),(4,26,81,1,171),(4,22,78,1,52),(4,18,77,0,20)]),
   ("optimized", buildWithDomains .johnsonLinear 26 true 2 [(5,28,296,1,74),(4,27,96,1,171),(4,24,79,1,86),(3,20,77,1,32),(3,17,77,0,16)]),
   ("optimized", buildWithDomains .johnsonLinear 27 true 2 [(4,29,302,1,86),(4,28,117,1,171),(4,26,81,1,171),(4,22,78,1,52),(4,18,77,0,20)]),
   ("optimized", buildWithDomains .johnsonLinear 28 true 2 [(5,30,321,1,128),(4,28,117,1,171),(3,24,110,1,52),(3,21,108,1,26),(3,18,107,1,13),(3,15,107,0,6)]),
   ("optimized", buildWithDomains .johnsonLinear 29 true 2 [(6,31,343,1,171),(4,28,117,1,171),(3,24,110,1,52),(3,21,108,1,26),(3,18,107,1,13),(3,15,107,0,6)]),
   ("optimized", buildWithDomains .johnsonLinear 30 true 2 [(5,31,815,1,128),(4,29,150,1,171),(4,25,138,1,52),(4,21,135,1,20),(3,17,134,1,8),(3,14,133,0,4)])]

/-- Every Johnson-linear single schedule a crate opens. -/
def shippedJL : List (String × Schedule) := shippedJLPlans ++ shippedJLRegime ++ shippedJLOptimized

/-- The pair table, `PAIR_PLANS` (`PairParams::shipped(n)`, zero knowledge): `dsig-piop`'s hiding
openings of equal-size batch and `psi` commitments, `n = 8..30`. -/
def shippedPairs : List PairSchedule :=
  [buildPairWithDomains .johnsonLinear 8 true 15 2 (3,105,7) 1 [(3,14,86,0,5)] 16,
   buildPairWithDomains .johnsonLinear 9 true 15 2 (3,113,7) 1 [(3,14,92,0,5)] 16,
   buildPairWithDomains .johnsonLinear 10 true 16 2 (3,98,10) 1 [(3,15,82,0,7)] 16,
   buildPairWithDomains .johnsonLinear 11 true 15 2 (4,190,5) 1 [(3,14,108,0,4)] 16,
   buildPairWithDomains .johnsonLinear 12 true 16 2 (4,153,7) 1 [(3,15,95,0,6)] 16,
   buildPairWithDomains .johnsonLinear 13 true 17 2 (4,139,9) 1 [(3,16,89,0,9)] 16,
   buildPairWithDomains .johnsonLinear 14 true 18 2 (5,139,12) 1 [(3,17,76,0,15)] 16,
   buildPairWithDomains .johnsonLinear 15 true 19 2 (5,133,16) 1 [(4,18,74,0,19)] 16,
   buildPairWithDomains .johnsonLinear 16 true 20 2 (4,129,20) 1 [(3,19,85,1,20),(3,18,64,0,26)] 16,
   buildPairWithDomains .johnsonLinear 17 true 21 2 (5,129,26) 1 [(3,20,73,1,32),(3,19,57,0,43)] 16,
   buildPairWithDomains .johnsonLinear 18 true 22 2 (5,129,32) 1 [(4,21,73,1,43),(3,20,51,0,73)] 16,
   buildPairWithDomains .johnsonLinear 19 true 23 2 (5,130,43) 1 [(4,22,73,1,52),(4,21,51,0,86)] 16,
   buildPairWithDomains .johnsonLinear 20 true 24 2 (5,130,52) 1 [(3,23,74,1,74),(3,22,57,1,86),(3,20,51,0,73)] 16,
   buildPairWithDomains .johnsonLinear 21 true 25 2 (5,132,74) 1 [(4,24,74,1,86),(3,21,64,1,52),(3,18,63,0,26)] 16,
   buildPairWithDomains .johnsonLinear 22 true 24 2 (5,263,32) 1 [(3,23,102,1,43),(4,22,73,1,52),(4,21,51,0,86)] 16,
   buildPairWithDomains .johnsonLinear 23 true 25 2 (5,267,43) 1 [(4,24,103,1,52),(4,23,65,1,86),(4,21,51,0,86)] 16,
   buildPairWithDomains .johnsonLinear 24 true 26 2 (5,271,52) 1 [(3,25,104,1,74),(4,24,74,1,86),(3,21,64,1,52),(3,18,63,0,26)] 16,
   buildPairWithDomains .johnsonLinear 25 true 27 2 (5,279,74) 1 [(3,25,130,1,52),(3,24,86,1,74),(4,23,65,1,86),(4,21,51,0,86)] 16,
   buildPairWithDomains .johnsonLinear 26 true 28 2 (5,284,86) 1 [(3,26,132,1,74),(4,25,87,1,86),(4,23,65,1,86),(4,19,63,0,32)] 16,
   buildPairWithDomains .johnsonLinear 27 true 29 2 (5,303,128) 1 [(4,27,133,1,86),(3,25,87,1,86),(3,22,85,1,43),(3,19,84,1,20),(3,16,84,0,10)] 16,
   buildPairWithDomains .johnsonLinear 28 true 30 2 (5,324,171) 1 [(3,27,179,1,74),(4,26,105,1,86),(4,23,85,1,52),(3,19,84,1,20),(3,16,84,0,10)] 16,
   buildPairWithDomains .uniqueDecoding 29 true 31 2 (5,369,0) 0 [(4,29,273,0,0),(4,25,273,0,0),(4,21,273,0,0),(3,17,273,0,0),(3,14,273,0,0)] 16,
   buildPairWithDomains .johnsonLinear 30 true 31 2 (5,919,171) 1 [(3,28,278,1,74),(4,27,133,1,86),(3,25,87,1,86),(3,22,85,1,43),(3,19,84,1,20),(3,16,84,0,10)] 16]

/-- Every row is in the stated regime and passes `check`. -/
def allChecked (regime : Regime) (l : List (String × Schedule)) : Bool :=
  l.all fun p => decide (p.2.regime = regime) && check p.2

theorem of_allChecked {regime : Regime} {l : List (String × Schedule)} (h : allChecked regime l = true) :
    ∀ p ∈ l, p.2.regime = regime ∧ check p.2 = true := by
  intro p hp
  have := List.all_eq_true.mp h p hp
  simpa using this

theorem shippedUD_checked : allChecked .uniqueDecoding shippedUD = true := by decide +kernel
theorem shippedJL_checked : allChecked .johnsonLinear shippedJL = true := by decide +kernel

/-- **Every shipped single schedule is analysed at the dimensions its verifier enforces.** The
verifier fixes only the final polynomial's length, so it holds a round to that length times
`2^(folds left)`; every row's rounds are exact (`roundsExact`), so those are the rows' own
dimensions. The zero-knowledge rows owe this to `dim0Of`, which raises `2^n` plus the blinding
to a multiple of `2^folds`. -/
theorem shipped_dims_exact :
    (shippedRows ++ shippedJLRegime ++ shippedJLOptimized).all (fun p => roundsExact p.2.rounds) = true := by
  decide +kernel

/-! ## The arithmetic, with no hypothesis -/

/-- Every round-by-round term of every shipped schedule is at most the budget of its challenge
round bound, and that budget is at most `2^-264`. -/
theorem shipped_terms_le (regime : Regime) (l : List (String × Schedule)) (h : allChecked regime l = true) :
    ∀ p ∈ l, (∀ t ∈ terms p.2, t ≤ budget (kBound p.2)) ∧ budget (kBound p.2) ≤ Frac.twoNeg 264 :=
  fun p hp => ⟨terms_le_budget (of_allChecked h p hp).2, (checked_of_check (of_allChecked h p hp).2).budget264⟩

theorem shippedUD_terms_le :
    ∀ p ∈ shippedUD, (∀ t ∈ terms p.2, t ≤ budget (kBound p.2)) ∧ budget (kBound p.2) ≤ Frac.twoNeg 264 :=
  shipped_terms_le _ _ shippedUD_checked

theorem shippedJL_terms_le :
    ∀ p ∈ shippedJL, (∀ t ∈ terms p.2, t ≤ budget (kBound p.2)) ∧ budget (kBound p.2) ≤ Frac.twoNeg 264 :=
  shipped_terms_le _ _ shippedJL_checked

/-! ## Bounds on the fields of `Unmodelled`

The theorems below bound `U.rbr`, `U.qrom` and `U.rom` for every `U : Unmodelled` satisfying the
named hypotheses. Those three are fields of a structure, not functions of the protocol: no
definition connects them to the WHIR verifier of `crates/dsig-whir/src/verifier.rs` or to its
compiled argument. That connection is the open link of this chain (`OPEN` in `Whir.lean`): a
theorem saying the verifier's soundness error is at most `U.rbr s` for some `U` meeting the
hypotheses would turn each bound below into a bound on the verifier. Until then, `U.rbr p.2 ≤
2^-264` is the arithmetic of the formula `ACFY24_Thm5_2_RbrTerms` (or, for a schedule with proof of
work, `ProofOfWork_RbrTerms_AsAnalysed`) assumes, at the shipped schedules.

## Unique decoding -/

/-- `U.rbr`, the round-by-round error field, is at most `2^-264` at every unique-decoding schedule,
    for every `U` meeting the hypotheses (not yet tied to the verifier; see the section header). -/
theorem shippedUD_rbr (U : Unmodelled) (hP : BCIKS20_Thm1_4_UniqueDecoding U) (hW : ACFY24_Thm5_2_RbrTerms U)
    (hG : ProofOfWork_RbrTerms_AsAnalysed U) :
    ∀ p ∈ shippedUD, U.rbr p.2 ≤ Frac.twoNeg 264 := by
  intro p hp
  obtain ⟨hr, hc⟩ := of_allChecked shippedUD_checked p hp
  exact rbr_le_264 U hW hG p.2 (hr ▸ radOk_uniqueDecoding hP) hc

/-- `U.qrom` at `2^64` quantum queries is at most `2^-128` at every unique-decoding schedule, for
    every `U` meeting the hypotheses (not yet tied to the compiled argument). -/
theorem shippedUD_qrom (U : Unmodelled) (hP : BCIKS20_Thm1_4_UniqueDecoding U) (hW : ACFY24_Thm5_2_RbrTerms U)
    (hG : ProofOfWork_RbrTerms_AsAnalysed U)
    (hQ : CDHZ25_QromEnvelope U) : ∀ p ∈ shippedUD, U.qrom p.2 logQueryBudget ≤ Frac.twoNeg targetBits := by
  intro p hp
  obtain ⟨hr, hc⟩ := of_allChecked shippedUD_checked p hp
  exact qrom_le U hW hG hQ p.2 (hr ▸ radOk_uniqueDecoding hP) hc

/-- `U.rom` at `2^64` classical queries is at most `2^-200` at every unique-decoding schedule
    (400-bit Merkle digests: `t eps_RBR + 4 t^2 / 2^400 ≤ 2^-200`), for every `U` meeting the
    hypotheses (not yet tied to the compiled argument). -/
theorem shippedUD_rom (U : Unmodelled) (hP : BCIKS20_Thm1_4_UniqueDecoding U) (hW : ACFY24_Thm5_2_RbrTerms U)
    (hG : ProofOfWork_RbrTerms_AsAnalysed U)
    (hR : RomEnvelope_AsStated U) : ∀ p ∈ shippedUD, U.rom p.2 logQueryBudget ≤ Frac.twoNeg 200 := by
  intro p hp
  obtain ⟨hr, hc⟩ := of_allChecked shippedUD_checked p hp
  exact rom_le U hW hG hR p.2 (hr ▸ radOk_uniqueDecoding hP) hc

/-! ## Johnson-linear (`[DKT26]` Theorem 5.12; named hypothesis `DKT26_Thm5_12_JohnsonLinear_Preprint`) -/

theorem shippedJL_rbr (U : Unmodelled) (hP : DKT26_Thm5_12_JohnsonLinear_Preprint U)
    (hW : ACFY24_Thm5_2_RbrTerms U)
    (hG : ProofOfWork_RbrTerms_AsAnalysed U) : ∀ p ∈ shippedJL, U.rbr p.2 ≤ Frac.twoNeg 264 := by
  intro p hp
  obtain ⟨hr, hc⟩ := of_allChecked shippedJL_checked p hp
  exact rbr_le_264 U hW hG p.2 (hr ▸ radOk_johnsonLinear hP) hc

theorem shippedJL_qrom (U : Unmodelled) (hP : DKT26_Thm5_12_JohnsonLinear_Preprint U)
    (hW : ACFY24_Thm5_2_RbrTerms U)
    (hG : ProofOfWork_RbrTerms_AsAnalysed U) (hQ : CDHZ25_QromEnvelope U) :
    ∀ p ∈ shippedJL, U.qrom p.2 logQueryBudget ≤ Frac.twoNeg targetBits := by
  intro p hp
  obtain ⟨hr, hc⟩ := of_allChecked shippedJL_checked p hp
  exact qrom_le U hW hG hQ p.2 (hr ▸ radOk_johnsonLinear hP) hc

theorem shippedJL_rom (U : Unmodelled) (hP : DKT26_Thm5_12_JohnsonLinear_Preprint U)
    (hW : ACFY24_Thm5_2_RbrTerms U)
    (hG : ProofOfWork_RbrTerms_AsAnalysed U) (hR : RomEnvelope_AsStated U) :
    ∀ p ∈ shippedJL, U.rom p.2 logQueryBudget ≤ Frac.twoNeg 200 := by
  intro p hp
  obtain ⟨hr, hc⟩ := of_allChecked shippedJL_checked p hp
  exact rom_le U hW hG hR p.2 (hr ▸ radOk_johnsonLinear hP) hc


/-! ## Pair openings -/

theorem shippedPairs_checked : shippedPairs.all pairCheck = true := by decide +kernel

/-- Every shipped pair is analysed at the dimensions its verifier enforces: round 0 and `G` are
exact, and `G` starts at twice round 0's folded dimension (`PairSchedule.dimsExact`). -/
theorem shippedPairs_dims_exact : shippedPairs.all (·.dimsExact) = true := by decide +kernel

/-- The unique-decoding pair (`n = 29`) and the Johnson-linear pairs (`n = 8..28, 30`); together
every shipped pair. -/
def shippedPairsUD : List PairSchedule := shippedPairs.filter (·.regime == .uniqueDecoding)
def shippedPairsJL : List PairSchedule := shippedPairs.filter (·.regime == .johnsonLinear)

theorem shippedPairs_split : (shippedPairsUD ++ shippedPairsJL).length = shippedPairs.length := by
  decide +kernel

theorem pairs_rbr (U : Unmodelled) (rbrPair : PairSchedule → Frac) (regime : Regime)
    (hP : ProximityFor U regime) (hW : PairRbrTerms_AsAnalysed U rbrPair)
    (hG : PairProofOfWork_RbrTerms_AsAnalysed U rbrPair) :
    ∀ p ∈ shippedPairs.filter (·.regime == regime), rbrPair p ≤ Frac.twoNeg 264 := by
  intro p hp
  obtain ⟨hmem, hr⟩ := List.mem_filter.mp hp
  have hr' : p.regime = regime := by simpa using hr
  exact pair_rbr_le_264 U rbrPair hW hG p (hr' ▸ hP) (List.all_eq_true.mp shippedPairs_checked p hmem)

/-- `rbrPair`, the pair's round-by-round error, is at most `2^-264` at every unique-decoding pair. -/
theorem shippedPairsUD_rbr (U : Unmodelled) (rbrPair : PairSchedule → Frac)
    (hP : BCIKS20_Thm1_4_UniqueDecoding U) (hW : PairRbrTerms_AsAnalysed U rbrPair)
    (hG : PairProofOfWork_RbrTerms_AsAnalysed U rbrPair) :
    ∀ p ∈ shippedPairsUD, rbrPair p ≤ Frac.twoNeg 264 :=
  pairs_rbr U rbrPair .uniqueDecoding (radOk_uniqueDecoding hP) hW hG

/-- `rbrPair` is at most `2^-264` at every Johnson-linear pair. -/
theorem shippedPairsJL_rbr (U : Unmodelled) (rbrPair : PairSchedule → Frac)
    (hP : DKT26_Thm5_12_JohnsonLinear_Preprint U) (hW : PairRbrTerms_AsAnalysed U rbrPair)
    (hG : PairProofOfWork_RbrTerms_AsAnalysed U rbrPair) :
    ∀ p ∈ shippedPairsJL, rbrPair p ≤ Frac.twoNeg 264 :=
  pairs_rbr U rbrPair .johnsonLinear (radOk_johnsonLinear hP) hW hG

theorem pairs_qrom (U : Unmodelled) (rbrPair : PairSchedule → Frac) (qromPair : PairSchedule → Nat → Frac)
    (regime : Regime) (hP : ProximityFor U regime) (hW : PairRbrTerms_AsAnalysed U rbrPair)
    (hG : PairProofOfWork_RbrTerms_AsAnalysed U rbrPair)
    (hQ : PairQromEnvelope rbrPair qromPair) :
    ∀ p ∈ shippedPairs.filter (·.regime == regime), qromPair p logQueryBudget ≤ Frac.twoNeg targetBits := by
  intro p hp
  obtain ⟨hmem, hr⟩ := List.mem_filter.mp hp
  have hr' : p.regime = regime := by simpa using hr
  exact pair_qrom_le U rbrPair qromPair hW hG hQ p (hr' ▸ hP) (List.all_eq_true.mp shippedPairs_checked p hmem)

/-- `qromPair` at `2^64` quantum queries is at most `2^-128` at every unique-decoding pair. -/
theorem shippedPairsUD_qrom (U : Unmodelled) (rbrPair : PairSchedule → Frac) (qromPair : PairSchedule → Nat → Frac)
    (hP : BCIKS20_Thm1_4_UniqueDecoding U) (hW : PairRbrTerms_AsAnalysed U rbrPair)
    (hG : PairProofOfWork_RbrTerms_AsAnalysed U rbrPair)
    (hQ : PairQromEnvelope rbrPair qromPair) : ∀ p ∈ shippedPairsUD, qromPair p logQueryBudget ≤ Frac.twoNeg targetBits :=
  pairs_qrom U rbrPair qromPair .uniqueDecoding (radOk_uniqueDecoding hP) hW hG hQ

/-- `qromPair` at `2^64` quantum queries is at most `2^-128` at every Johnson-linear pair. -/
theorem shippedPairsJL_qrom (U : Unmodelled) (rbrPair : PairSchedule → Frac) (qromPair : PairSchedule → Nat → Frac)
    (hP : DKT26_Thm5_12_JohnsonLinear_Preprint U) (hW : PairRbrTerms_AsAnalysed U rbrPair)
    (hG : PairProofOfWork_RbrTerms_AsAnalysed U rbrPair)
    (hQ : PairQromEnvelope rbrPair qromPair) : ∀ p ∈ shippedPairsJL, qromPair p logQueryBudget ≤ Frac.twoNeg targetBits :=
  pairs_qrom U rbrPair qromPair .johnsonLinear (radOk_johnsonLinear hP) hW hG hQ

/-! ## Negative checks -/

/-- One query fewer, in any round of any shipped single schedule, and some term exceeds the budget. -/
theorem shipped_one_fewer_query_fails :
    (shippedUD ++ shippedJL).all (fun p => queriesTight p.2) = true := by decide +kernel

/-- One out-of-domain sample fewer after any round that has one, and some term exceeds the
budget. (The two initial samples of zero-knowledge mode are a hiding requirement and are not
covered here.) -/
theorem shipped_one_fewer_ood_sample_fails :
    (shippedUD ++ shippedJL).all (fun p => oodTight p.2) = true := by decide +kernel

/-- Every shipped Johnson-linear schedule passes `check`, and the same schedule with one query
fewer in any one of its rounds fails `check`. -/
theorem shippedJL_check_fails_with_one_fewer_query :
    shippedJL.all (fun p => check p.2 &&
      (List.range p.2.rounds.length).all fun i => !check (fewerQueries p.2 i)) = true := by
  decide +kernel

/-- Every shipped pair with one query fewer in round 0 or in any round of `G` fails `pairCheck`. -/
theorem shippedPairs_one_fewer_query_fails :
    shippedPairs.all (fun p => (List.range (p.g.length + 1)).all fun i => !pairCheck (p.fewerQueries i))
      = true := by decide +kernel

/-- The budget is not enough for 129 bits: the envelope at the budget exceeds `2^-129`. -/
theorem shipped_envelope_fails_at_129_bits :
    (shippedUD ++ shippedJL).all (fun p =>
      !decide (qromEnvelope logQueryBudget (challengeRounds p.2) (budget (kBound p.2)) ≤ Frac.twoNeg (targetBits + 1)))
      = true := by decide +kernel

/-- Nor is the pairs' budget enough for 129 bits. -/
theorem shippedPairs_envelope_fails_at_129_bits :
    shippedPairs.all (fun p =>
      !decide (qromEnvelope logQueryBudget (pairChallengeRounds p) (budget (pairKBound p)) ≤ Frac.twoNeg (targetBits + 1)))
      = true := by decide +kernel

/-- The Johnson-linear schedules do not pass under the unique-decoding analysis: their bounds
rest on `DKT26_Thm5_12_JohnsonLinear_Preprint`, not on `BCIKS20_Thm1_4_UniqueDecoding`. -/
theorem shippedJL_fails_as_uniqueDecoding :
    shippedJL.all (fun p => !check (asRegime .uniqueDecoding p.2)) = true := by
  decide +kernel

/-- `slackNum` is the least numerator over `10^6` that is at least `2^0.023`. -/
theorem slack_minus_one_is_below : ¬ 2 ^ 23 * (10 ^ 6) ^ 1000 ≤ (slackNum - 1) ^ 1000 := by decide +kernel

/-- Every Johnson-linear round with `eta` index above `1`, analysed at one lower, fails the term
check: a field-size term (the per-code `[DKT26]` fold or mask term, or a list term) leaves no
slack. This one exercises the agreement bound, which the query-count checks do not. -/
theorem shippedJL_smaller_eta_fails : shippedJL.all (fun p => etaTight p.2) = true := by
  decide +kernel

/-- Every Johnson-linear pair's rounds of `G`, analysed at `eta` index one lower, fail the pair's
term check with zero exceptions. -/
theorem shippedPairsJL_smaller_eta_fails :
    shippedPairsJL.all pairEtaTight = true := by decide +kernel

/-! ## Descriptor lines -/

/--
info: whir regime=UD plan=shipped n=7 zk=0 vars=7 blind=0 mask=0 ood0=0 final=2/4 k=8 rbr_sixteenths=4233 rounds=5:8:128:599:0:0 grind=16
whir regime=UD plan=shipped n=8 zk=0 vars=8 blind=0 mask=0 ood0=0 final=2/4 k=9 rbr_sixteenths=4233 rounds=6:9:256:599:0:0 grind=16
whir regime=JL plan=shipped n=8 zk=1 vars=11 blind=928 mask=148 ood0=2 final=6/37 k=13 rbr_sixteenths=4235 rounds=3:15:1184:105:1:6,2:12:148:104:0:1 grind=16
whir regime=UD plan=shipped n=9 zk=0 vars=9 blind=0 mask=0 ood0=0 final=2/4 k=10 rbr_sixteenths=4233 rounds=7:10:512:599:0:0 grind=16
whir regime=JL plan=shipped n=9 zk=1 vars=11 blind=992 mask=188 ood0=2 final=6/47 k=13 rbr_sixteenths=4236 rounds=3:15:1504:113:1:6,2:12:188:112:0:1 grind=16
whir regime=UD plan=shipped n=10 zk=0 vars=10 blind=0 mask=0 ood0=0 final=3/8 k=10 rbr_sixteenths=4233 rounds=7:11:1024:599:0:0 grind=16
whir regime=JL plan=shipped n=10 zk=1 vars=13 blind=4960 mask=187 ood0=2 final=8/187 k=10 rbr_sixteenths=4237 rounds=5:16:5984:145:0:6 grind=16
whir regime=UD plan=shipped n=11 zk=0 vars=11 blind=0 mask=0 ood0=0 final=4/16 k=10 rbr_sixteenths=4233 rounds=7:12:2048:599:0:0 grind=16
whir regime=JL plan=shipped n=11 zk=1 vars=12 blind=1344 mask=424 ood0=2 final=6/53 k=14 rbr_sixteenths=4230 rounds=3:15:3392:153:1:4,3:14:424:95:0:5 grind=16
whir regime=JL plan=shipped n=12 zk=0 vars=12 blind=0 mask=0 ood0=1 final=8/256 k=8 rbr_sixteenths=4236 rounds=4:16:4096:125:0:7 grind=16
whir regime=JL plan=shipped n=12 zk=1 vars=13 blind=2624 mask=420 ood0=2 final=7/105 k=14 rbr_sixteenths=4230 rounds=4:16:6720:152:1:6,2:15:420:80:0:8 grind=16
whir regime=JL plan=shipped n=13 zk=0 vars=13 blind=0 mask=0 ood0=1 final=8/256 k=9 rbr_sixteenths=4231 rounds=5:17:8192:125:0:8 grind=16
whir regime=JL plan=shipped n=13 zk=1 vars=14 blind=2368 mask=660 ood0=2 final=8/165 k=14 rbr_sixteenths=4231 rounds=4:17:10560:138:1:8,2:16:660:76:0:11 grind=16
whir regime=JL plan=shipped n=14 zk=0 vars=14 blind=0 mask=0 ood0=1 final=8/256 k=13 rbr_sixteenths=4230 rounds=4:18:16384:126:1:10,2:17:1024:72:0:16 grind=16
whir regime=JL plan=shipped n=14 zk=1 vars=15 blind=2304 mask=1168 ood0=2 final=8/146 k=15 rbr_sixteenths=4230 rounds=4:18:18688:132:1:10,3:17:1168:74:0:15 grind=16
whir regime=JL plan=shipped n=15 zk=0 vars=15 blind=0 mask=0 ood0=1 final=8/256 k=14 rbr_sixteenths=4231 rounds=5:19:32768:126:1:13,2:18:1024:63:0:26 grind=16
whir regime=JL plan=shipped n=15 zk=1 vars=16 blind=4608 mask=1168 ood0=2 final=8/146 k=16 rbr_sixteenths=4230 rounds=5:19:37376:132:1:12,3:18:1168:65:0:24 grind=16
whir regime=JL plan=shipped n=16 zk=0 vars=16 blind=0 mask=0 ood0=1 final=8/256 k=15 rbr_sixteenths=4230 rounds=5:20:65536:126:1:16,3:19:2048:63:0:32 grind=16
whir regime=JL plan=shipped n=16 zk=1 vars=17 blind=4608 mask=2192 ood0=2 final=8/137 k=17 rbr_sixteenths=4231 rounds=5:20:70144:129:1:16,4:19:2192:64:0:32 grind=16
whir regime=JL plan=shipped n=17 zk=0 vars=17 blind=0 mask=0 ood0=1 final=8/256 k=16 rbr_sixteenths=4232 rounds=5:21:131072:127:1:21,4:20:4096:64:0:43 grind=16
whir regime=JL plan=shipped n=17 zk=1 vars=18 blind=5120 mask=4256 ood0=2 final=8/133 k=21 rbr_sixteenths=4230 rounds=5:21:136192:128:1:20,3:20:4256:64:1:43,2:19:532:51:0:51 grind=16
whir regime=JL plan=shipped n=18 zk=0 vars=18 blind=0 mask=0 ood0=1 final=8/256 k=20 rbr_sixteenths=4229 rounds=5:22:262144:127:1:26,3:21:8192:64:1:52,2:20:1024:51:0:73 grind=16
whir regime=JL plan=shipped n=18 zk=1 vars=19 blind=6144 mask=8384 ood0=2 final=8/131 k=22 rbr_sixteenths=4230 rounds=5:22:268288:128:1:26,3:21:8384:64:1:52,3:20:1048:51:0:73 grind=16
whir regime=JL plan=shipped n=19 zk=0 vars=19 blind=0 mask=0 ood0=1 final=8/256 k=21 rbr_sixteenths=4229 rounds=5:23:524288:127:1:32,3:22:16384:64:1:74,3:21:2048:51:0:86 grind=16
whir regime=JL plan=shipped n=19 zk=1 vars=20 blind=8192 mask=16640 ood0=2 final=8/130 k=23 rbr_sixteenths=4230 rounds=5:23:532480:128:1:32,3:22:16640:64:1:74,4:21:2080:51:0:86 grind=16
whir regime=JL plan=shipped n=20 zk=0 vars=20 blind=0 mask=0 ood0=1 final=8/256 k=22 rbr_sixteenths=4230 rounds=5:24:1048576:128:1:43,3:23:32768:64:1:86,4:22:4096:52:0:128 grind=16
whir regime=JL plan=shipped n=20 zk=1 vars=21 blind=8192 mask=33024 ood0=2 final=8/129 k=24 rbr_sixteenths=4231 rounds=5:24:1056768:129:1:43,4:23:33024:65:1:86,4:22:2064:48:0:171 grind=16
whir regime=JL plan=shipped n=21 zk=0 vars=21 blind=0 mask=0 ood0=1 final=8/256 k=26 rbr_sixteenths=4229 rounds=5:25:2097152:129:1:52,3:24:65536:65:1:128,2:23:8192:52:1:171,3:22:2048:48:0:171 grind=16
whir regime=JL plan=shipped n=21 zk=1 vars=22 blind=16384 mask=33024 ood0=2 final=8/129 k=25 rbr_sixteenths=4229 rounds=6:25:2113536:130:1:52,4:24:33024:59:1:171,4:20:2064:57:0:51 grind=16
whir regime=JL plan=shipped n=22 zk=0 vars=22 blind=0 mask=0 ood0=1 final=8/256 k=27 rbr_sixteenths=4229 rounds=5:24:4194304:258:1:26,3:23:131072:85:1:52,3:22:16384:64:1:74,3:21:2048:51:0:86 grind=16
whir regime=JL plan=shipped n=22 zk=1 vars=23 blind=32768 mask=132096 ood0=2 final=8/129 k=29 rbr_sixteenths=4229 rounds=5:24:4227072:260:1:26,4:23:132096:85:1:52,3:22:8256:57:1:86,3:21:1032:47:0:128 grind=16
whir regime=JL plan=shipped n=23 zk=0 vars=23 blind=0 mask=0 ood0=1 final=8/256 k=28 rbr_sixteenths=4230 rounds=5:25:8388608:260:1:32,3:24:262144:86:1:74,3:23:32768:64:1:86,4:22:4096:52:0:128 grind=16
whir regime=JL plan=shipped n=23 zk=1 vars=24 blind=65536 mask=264192 ood0=2 final=8/129 k=30 rbr_sixteenths=4230 rounds=5:25:8454144:262:1:32,4:24:264192:86:1:74,3:23:16512:58:1:128,4:22:2064:48:0:171 grind=16
whir regime=JL plan=shipped n=24 zk=0 vars=24 blind=0 mask=0 ood0=1 final=8/256 k=32 rbr_sixteenths=4230 rounds=5:26:16777216:265:1:43,3:25:524288:87:1:86,3:24:65536:65:1:128,2:23:8192:52:1:171,3:22:2048:48:0:171 grind=16
whir regime=JL plan=shipped n=24 zk=1 vars=25 blind=131072 mask=528384 ood0=2 final=8/129 k=31 rbr_sixteenths=4229 rounds=5:26:16908288:266:1:43,4:25:528384:87:1:86,4:24:33024:59:1:171,4:20:2064:57:0:51 grind=16
whir regime=JL plan=shipped n=25 zk=0 vars=25 blind=0 mask=0 ood0=1 final=8/256 k=33 rbr_sixteenths=4229 rounds=5:27:33554432:268:1:52,3:26:1048576:88:1:128,3:25:131072:66:1:171,3:23:16384:58:1:128,3:20:2048:57:0:51 grind=16
whir regime=JL plan=shipped n=25 zk=1 vars=26 blind=262144 mask=1056768 ood0=2 final=8/129 k=35 rbr_sixteenths=4229 rounds=5:27:33816576:270:1:52,3:26:1056768:88:1:128,4:25:132096:66:1:171,3:22:8256:57:1:86,3:19:1032:56:0:43 grind=16
whir regime=JL plan=shipped n=26 zk=0 vars=26 blind=0 mask=0 ood0=1 final=8/256 k=34 rbr_sixteenths=4232 rounds=5:28:67108864:277:1:74,3:27:2097152:90:1:171,4:25:262144:75:1:128,3:21:16384:73:1:43,3:18:2048:72:0:21 grind=16
whir regime=JL plan=shipped n=26 zk=1 vars=27 blind=524288 mask=2113536 ood0=2 final=8/129 k=36 rbr_sixteenths=4230 rounds=5:28:67633152:278:1:74,4:27:2113536:90:1:171,4:24:132096:74:1:86,3:20:8256:72:1:32,3:17:1032:72:0:16 grind=16
whir regime=JL plan=shipped n=27 zk=0 vars=27 blind=0 mask=0 ood0=1 final=8/256 k=38 rbr_sixteenths=4230 rounds=4:29:134217728:282:1:86,4:28:8388608:110:1:171,3:26:524288:76:1:171,3:23:65536:74:1:74,3:20:8192:72:1:32,2:17:1024:72:0:16 grind=16
whir regime=JL plan=shipped n=27 zk=1 vars=28 blind=1048576 mask=8454144 ood0=2 final=8/129 k=37 rbr_sixteenths=4229 rounds=4:29:135266304:283:1:86,4:28:8454144:110:1:171,4:26:528384:76:1:171,4:22:33024:73:1:52,4:18:2064:72:0:20 grind=16
whir regime=JL plan=shipped n=28 zk=0 vars=28 blind=0 mask=0 ood0=1 final=8/256 k=39 rbr_sixteenths=4230 rounds=5:30:268435456:300:1:128,3:28:8388608:110:1:171,3:25:1048576:104:1:74,3:22:131072:102:1:32,3:19:16384:101:1:16,3:16:2048:100:0:8 grind=16
whir regime=JL plan=shipped n=28 zk=1 vars=29 blind=2097152 mask=8454144 ood0=2 final=8/129 k=41 rbr_sixteenths=4229 rounds=5:30:270532608:302:1:128,4:28:8454144:110:1:171,3:24:528384:103:1:52,3:21:66048:102:1:26,3:18:8256:101:1:13,3:15:1032:100:0:6 grind=16
whir regime=JL plan=shipped n=29 zk=0 vars=29 blind=0 mask=0 ood0=1 final=8/256 k=40 rbr_sixteenths=4230 rounds=6:31:536870912:320:1:171,3:28:8388608:110:1:171,3:25:1048576:104:1:74,3:22:131072:102:1:32,3:19:16384:101:1:16,3:16:2048:100:0:8 grind=16
whir regime=JL plan=shipped n=29 zk=1 vars=30 blind=4194304 mask=8454144 ood0=2 final=8/129 k=42 rbr_sixteenths=4229 rounds=6:31:541065216:322:1:171,4:28:8454144:110:1:171,3:24:528384:103:1:52,3:21:66048:102:1:26,3:18:8256:101:1:13,3:15:1032:100:0:6 grind=16
whir regime=UD plan=shipped n=30 zk=0 vars=30 blind=0 mask=0 ood0=0 final=8/256 k=35 rbr_sixteenths=4237 rounds=6:32:1073741824:367:0:0,4:28:16777216:273:0:0,3:24:1048576:273:0:0,3:21:131072:273:0:0,3:18:16384:273:0:0,3:15:2048:273:0:0 grind=16
whir regime=JL plan=shipped n=30 zk=1 vars=31 blind=8388608 mask=33816576 ood0=2 final=8/129 k=43 rbr_sixteenths=4229 rounds=5:31:1082130432:766:1:128,4:29:33816576:141:1:171,4:25:2113536:130:1:52,4:21:132096:127:1:20,3:17:8256:126:1:8,3:14:1032:125:0:4 grind=16
whir regime=JL plan=regime n=8 zk=1 vars=12 blind=2560 mask=176 ood0=2 final=6/44 k=14 rbr_sixteenths=4231 rounds=4:15:2816:150:1:5,2:14:176:82:0:5
whir regime=JL plan=regime n=9 zk=1 vars=12 blind=2752 mask=204 ood0=2 final=6/51 k=14 rbr_sixteenths=4238 rounds=4:15:3264:160:1:5,2:14:204:84:0:5
whir regime=JL plan=regime n=10 zk=1 vars=12 blind=3008 mask=252 ood0=2 final=6/63 k=14 rbr_sixteenths=4230 rounds=4:15:4032:176:1:4,2:14:252:88:0:5
whir regime=JL plan=regime n=11 zk=1 vars=13 blind=3584 mask=352 ood0=2 final=6/44 k=15 rbr_sixteenths=4239 rounds=4:15:5632:210:1:4,3:14:352:96:0:5
whir regime=JL plan=regime n=12 zk=1 vars=14 blind=4608 mask=544 ood0=2 final=6/34 k=16 rbr_sixteenths=4230 rounds=4:15:8704:278:1:3,4:14:544:108:0:4
whir regime=JL plan=regime n=13 zk=1 vars=14 blind=3840 mask=752 ood0=2 final=6/47 k=16 rbr_sixteenths=4237 rounds=4:16:12032:218:1:5,4:15:752:98:0:7
whir regime=JL plan=regime n=14 zk=1 vars=15 blind=5632 mask=1376 ood0=2 final=6/43 k=20 rbr_sixteenths=4230 rounds=4:16:22016:339:1:4,4:15:1376:117:1:6,1:14:86:70:0:3
whir regime=JL plan=regime n=15 zk=1 vars=16 blind=5120 mask=2368 ood0=2 final=6/37 k=21 rbr_sixteenths=4233 rounds=4:17:37888:298:1:5,4:16:2368:111:1:8,2:15:148:69:0:9
whir regime=JL plan=regime n=16 zk=1 vars=17 blind=6144 mask=4480 ood0=2 final=6/35 k=22 rbr_sixteenths=4229 rounds=4:18:71680:286:1:6,4:17:4480:110:1:10,3:16:280:68:0:14
whir regime=JL plan=regime n=17 zk=1 vars=18 blind=12288 mask=8960 ood0=2 final=6/35 k=23 rbr_sixteenths=4233 rounds=4:18:143360:618:1:5,4:17:8960:138:1:8,4:16:560:78:0:12
whir regime=JL plan=regime n=18 zk=1 vars=19 blind=16384 mask=17408 ood0=2 final=6/34 k=27 rbr_sixteenths=4230 rounds=4:19:278528:593:1:7,4:18:17408:137:1:10,4:17:1088:77:1:16,1:16:68:54:0:18
whir regime=JL plan=regime n=19 zk=1 vars=20 blind=16384 mask=33792 ood0=2 final=6/33 k=28 rbr_sixteenths=4230 rounds=4:20:540672:567:1:8,4:19:33792:135:1:13,4:18:2112:77:1:20,2:17:132:54:0:28
whir regime=JL plan=regime n=20 zk=1 vars=21 blind=32768 mask=67584 ood0=2 final=6/33 k=29 rbr_sixteenths=4229 rounds=4:21:1081344:570:1:10,4:20:67584:136:1:16,4:19:4224:77:1:26,3:18:264:54:0:41
whir regime=JL plan=regime n=21 zk=1 vars=22 blind=65536 mask=135168 ood0=2 final=6/33 k=30 rbr_sixteenths=4229 rounds=4:22:2162688:576:1:13,4:21:135168:136:1:20,4:20:8448:77:1:32,4:19:528:54:0:51
whir regime=JL plan=regime n=22 zk=1 vars=23 blind=131072 mask=270336 ood0=2 final=6/33 k=34 rbr_sixteenths=4232 rounds=4:23:4325376:581:1:16,4:22:270336:137:1:26,4:21:16896:78:1:43,4:20:1056:55:1:73,1:19:66:42:0:120
whir regime=JL plan=regime n=23 zk=1 vars=24 blind=262144 mask=540672 ood0=2 final=6/33 k=35 rbr_sixteenths=4230 rounds=4:24:8650752:588:1:20,4:23:540672:137:1:32,4:22:33792:78:1:52,4:21:2112:55:1:86,2:20:132:43:0:167
whir regime=JL plan=optimized n=11 zk=1 vars=13 blind=5920 mask=249 ood0=2 final=8/249 k=10 rbr_sixteenths=4231 rounds=5:16:7968:175:0:5
whir regime=JL plan=optimized n=12 zk=1 vars=13 blind=1280 mask=672 ood0=2 final=8/168 k=13 rbr_sixteenths=4235 rounds=3:16:5376:148:1:6,2:15:672:95:0:7
whir regime=JL plan=optimized n=13 zk=1 vars=14 blind=2560 mask=672 ood0=2 final=8/168 k=14 rbr_sixteenths=4231 rounds=4:17:10752:148:1:8,2:16:672:81:0:11
whir regime=JL plan=optimized n=14 zk=1 vars=15 blind=2432 mask=1176 ood0=2 final=8/147 k=15 rbr_sixteenths=4230 rounds=4:18:18816:141:1:10,3:17:1176:79:0:15
whir regime=JL plan=optimized n=15 zk=1 vars=16 blind=4864 mask=1176 ood0=2 final=8/147 k=16 rbr_sixteenths=4230 rounds=5:19:37632:141:1:12,3:18:1176:69:0:24
whir regime=JL plan=optimized n=16 zk=1 vars=17 blind=5120 mask=2208 ood0=2 final=8/138 k=17 rbr_sixteenths=4232 rounds=5:20:70656:138:1:16,4:19:2208:68:0:32
whir regime=JL plan=optimized n=17 zk=1 vars=18 blind=5120 mask=4256 ood0=2 final=8/133 k=21 rbr_sixteenths=4230 rounds=5:21:136192:136:1:20,3:20:4256:68:1:43,2:19:532:54:0:51
whir regime=JL plan=optimized n=18 zk=1 vars=19 blind=6144 mask=8384 ood0=2 final=8/131 k=22 rbr_sixteenths=4230 rounds=5:22:268288:136:1:26,3:21:8384:68:1:52,3:20:1048:55:0:73
whir regime=JL plan=optimized n=19 zk=1 vars=20 blind=8192 mask=16640 ood0=2 final=8/130 k=23 rbr_sixteenths=4230 rounds=5:23:532480:136:1:32,4:22:16640:68:1:74,3:21:1040:50:0:128
whir regime=JL plan=optimized n=20 zk=1 vars=21 blind=8192 mask=33024 ood0=2 final=8/129 k=24 rbr_sixteenths=4231 rounds=5:24:1056768:137:1:43,4:23:33024:69:1:86,4:22:2064:51:0:171
whir regime=JL plan=optimized n=21 zk=1 vars=22 blind=16384 mask=33024 ood0=2 final=8/129 k=25 rbr_sixteenths=4229 rounds=6:25:2113536:138:1:52,4:24:33024:62:1:171,4:20:2064:60:0:51
whir regime=JL plan=optimized n=22 zk=1 vars=23 blind=32768 mask=132096 ood0=2 final=8/129 k=29 rbr_sixteenths=4231 rounds=5:25:4227072:185:1:43,3:24:132096:79:1:86,3:23:16512:62:1:128,4:22:2064:51:0:171
whir regime=JL plan=optimized n=23 zk=1 vars=24 blind=65536 mask=264192 ood0=2 final=8/129 k=30 rbr_sixteenths=4229 rounds=5:26:8454144:186:1:52,4:25:264192:80:1:128,4:23:16512:62:1:128,3:19:1032:60:0:43
whir regime=JL plan=optimized n=24 zk=1 vars=25 blind=131072 mask=528384 ood0=2 final=8/129 k=31 rbr_sixteenths=4229 rounds=5:27:16908288:190:1:74,4:26:528384:81:1:171,4:24:33024:62:1:171,4:20:2064:60:0:51
whir regime=JL plan=optimized n=25 zk=1 vars=26 blind=262144 mask=528384 ood0=2 final=8/129 k=32 rbr_sixteenths=4229 rounds=6:28:33816576:192:1:86,4:26:528384:81:1:171,4:22:33024:78:1:52,4:18:2064:77:0:20
whir regime=JL plan=optimized n=26 zk=1 vars=27 blind=524288 mask=2113536 ood0=2 final=8/129 k=36 rbr_sixteenths=4230 rounds=5:28:67633152:296:1:74,4:27:2113536:96:1:171,4:24:132096:79:1:86,3:20:8256:77:1:32,3:17:1032:77:0:16
whir regime=JL plan=optimized n=27 zk=1 vars=28 blind=1048576 mask=8454144 ood0=2 final=8/129 k=37 rbr_sixteenths=4229 rounds=4:29:135266304:302:1:86,4:28:8454144:117:1:171,4:26:528384:81:1:171,4:22:33024:78:1:52,4:18:2064:77:0:20
whir regime=JL plan=optimized n=28 zk=1 vars=29 blind=2097152 mask=8454144 ood0=2 final=8/129 k=41 rbr_sixteenths=4229 rounds=5:30:270532608:321:1:128,4:28:8454144:117:1:171,3:24:528384:110:1:52,3:21:66048:108:1:26,3:18:8256:107:1:13,3:15:1032:107:0:6
whir regime=JL plan=optimized n=29 zk=1 vars=30 blind=4194304 mask=8454144 ood0=2 final=8/129 k=42 rbr_sixteenths=4229 rounds=6:31:541065216:343:1:171,4:28:8454144:117:1:171,3:24:528384:110:1:52,3:21:66048:108:1:26,3:18:8256:107:1:13,3:15:1032:107:0:6
whir regime=JL plan=optimized n=30 zk=1 vars=31 blind=8388608 mask=33816576 ood0=2 final=8/129 k=43 rbr_sixteenths=4229 rounds=5:31:1082130432:815:1:128,4:29:33816576:150:1:171,4:25:2113536:138:1:52,4:21:132096:135:1:20,3:17:8256:134:1:8,3:14:1032:133:0:4
-/
#guard_msgs in
#eval IO.println ("\n".intercalate ((shippedRows ++ shippedJLRegime ++ shippedJLOptimized).map fun p => line p.1 p.2))

/--
info: whir-pair regime=JL n=8 zk=1 vars=11 blind=928 ood0=2 g_ood=1 final=6/37 k=20 rbr_sixteenths=4230 r0=3:15:1184:105:7 rounds=3:14:296:86:0:5 grind=16
whir-pair regime=JL n=9 zk=1 vars=11 blind=992 ood0=2 g_ood=1 final=6/47 k=20 rbr_sixteenths=4240 r0=3:15:1504:113:7 rounds=3:14:376:92:0:5 grind=16
whir-pair regime=JL n=10 zk=1 vars=11 blind=864 ood0=2 g_ood=1 final=6/59 k=20 rbr_sixteenths=4229 r0=3:16:1888:98:10 rounds=3:15:472:82:0:7 grind=16
whir-pair regime=JL n=11 zk=1 vars=13 blind=3200 ood0=2 g_ood=1 final=7/82 k=22 rbr_sixteenths=4233 r0=4:15:5248:190:5 rounds=3:14:656:108:0:4 grind=16
whir-pair regime=JL n=12 zk=1 vars=13 blind=2624 ood0=2 g_ood=1 final=7/105 k=22 rbr_sixteenths=4229 r0=4:16:6720:153:7 rounds=3:15:840:95:0:6 grind=16
whir-pair regime=JL n=13 zk=1 vars=14 blind=2432 ood0=2 g_ood=1 final=8/166 k=22 rbr_sixteenths=4232 r0=4:17:10624:139:9 rounds=3:16:1328:89:0:9 grind=16
whir-pair regime=JL n=14 zk=1 vars=15 blind=4864 ood0=2 g_ood=1 final=8/166 k=24 rbr_sixteenths=4233 r0=5:18:21248:139:12 rounds=3:17:1328:76:0:15 grind=16
whir-pair regime=JL n=15 zk=1 vars=16 blind=4608 ood0=2 g_ood=1 final=8/146 k=25 rbr_sixteenths=4229 r0=5:19:37376:133:16 rounds=4:18:2336:74:0:19 grind=16
whir-pair regime=JL n=16 zk=1 vars=17 blind=2560 ood0=2 g_ood=1 final=8/133 k=28 rbr_sixteenths=4230 r0=4:20:68096:129:20 rounds=3:19:8512:85:1:20,3:18:1064:64:0:26 grind=16
whir-pair regime=JL n=17 zk=1 vars=18 blind=5120 ood0=2 g_ood=1 final=8/133 k=30 rbr_sixteenths=4231 r0=5:21:136192:129:26 rounds=3:20:8512:73:1:32,3:19:1064:57:0:43 grind=16
whir-pair regime=JL n=18 zk=1 vars=19 blind=6144 ood0=2 g_ood=1 final=8/131 k=31 rbr_sixteenths=4234 r0=5:22:268288:129:32 rounds=4:21:16768:73:1:43,3:20:1048:51:0:73 grind=16
whir-pair regime=JL n=19 zk=1 vars=20 blind=8192 ood0=2 g_ood=1 final=8/130 k=32 rbr_sixteenths=4229 r0=5:23:532480:130:43 rounds=4:22:33280:73:1:52,4:21:2080:51:0:86 grind=16
whir-pair regime=JL n=20 zk=1 vars=21 blind=8192 ood0=2 g_ood=1 final=8/129 k=36 rbr_sixteenths=4231 r0=5:24:1056768:130:52 rounds=3:23:66048:74:1:74,3:22:8256:57:1:86,3:20:1032:51:0:73 grind=16
whir-pair regime=JL n=21 zk=1 vars=22 blind=16384 ood0=2 g_ood=1 final=8/129 k=37 rbr_sixteenths=4229 r0=5:25:2113536:132:74 rounds=4:24:132096:74:1:86,3:21:8256:64:1:52,3:18:1032:63:0:26 grind=16
whir-pair regime=JL n=22 zk=1 vars=23 blind=32768 ood0=2 g_ood=1 final=8/129 k=38 rbr_sixteenths=4229 r0=5:24:4227072:263:32 rounds=3:23:264192:102:1:43,4:22:33024:73:1:52,4:21:2064:51:0:86 grind=16
whir-pair regime=JL n=23 zk=1 vars=24 blind=65536 ood0=2 g_ood=1 final=8/129 k=39 rbr_sixteenths=4229 r0=5:25:8454144:267:43 rounds=4:24:528384:103:1:52,4:23:33024:65:1:86,4:21:2064:51:0:86 grind=16
whir-pair regime=JL n=24 zk=1 vars=25 blind=131072 ood0=2 g_ood=1 final=8/129 k=43 rbr_sixteenths=4229 r0=5:26:16908288:271:52 rounds=3:25:1056768:104:1:74,4:24:132096:74:1:86,3:21:8256:64:1:52,3:18:1032:63:0:26 grind=16
whir-pair regime=JL n=25 zk=1 vars=26 blind=262144 ood0=2 g_ood=1 final=8/129 k=44 rbr_sixteenths=4229 r0=5:27:33816576:279:74 rounds=3:25:2113536:130:1:52,3:24:264192:86:1:74,4:23:33024:65:1:86,4:21:2064:51:0:86 grind=16
whir-pair regime=JL n=26 zk=1 vars=27 blind=524288 ood0=2 g_ood=1 final=8/129 k=45 rbr_sixteenths=4229 r0=5:28:67633152:284:86 rounds=3:26:4227072:132:1:74,4:25:528384:87:1:86,4:23:33024:65:1:86,4:19:2064:63:0:32 grind=16
whir-pair regime=JL n=27 zk=1 vars=28 blind=1048576 ood0=2 g_ood=1 final=8/129 k=49 rbr_sixteenths=4229 r0=5:29:135266304:303:128 rounds=4:27:8454144:133:1:86,3:25:528384:87:1:86,3:22:66048:85:1:43,3:19:8256:84:1:20,3:16:1032:84:0:10 grind=16
whir-pair regime=JL n=28 zk=1 vars=29 blind=2097152 ood0=2 g_ood=1 final=8/129 k=50 rbr_sixteenths=4229 r0=5:30:270532608:324:171 rounds=3:27:16908288:179:1:74,4:26:2113536:105:1:86,4:23:132096:85:1:52,3:19:8256:84:1:20,3:16:1032:84:0:10 grind=16
whir-pair regime=UD n=29 zk=1 vars=30 blind=4194304 ood0=2 g_ood=0 final=8/129 k=46 rbr_sixteenths=4230 r0=5:31:541065216:369:0 rounds=4:29:33816576:273:0:0,4:25:2113536:273:0:0,4:21:132096:273:0:0,3:17:8256:273:0:0,3:14:1032:273:0:0 grind=16
whir-pair regime=JL n=30 zk=1 vars=31 blind=8388608 ood0=2 g_ood=1 final=8/129 k=55 rbr_sixteenths=4229 r0=5:31:1082130432:919:171 rounds=3:28:67633152:278:1:74,4:27:8454144:133:1:86,3:25:528384:87:1:86,3:22:66048:85:1:43,3:19:8256:84:1:20,3:16:1032:84:0:10 grind=16
-/
#guard_msgs in
#eval IO.println ("\n".intercalate (shippedPairs.map pairLine))

end Dsig.ConcreteSecurity.Whir
