import Dsig.ConcreteSecurity.Whir

/-!
# WHIR: the shipped schedules

The schedules the Rust code opens, for `n = 7..30` committed variables:

* `shippedRows`: the plan table `crates/dsig-whir/src/plans.rs` (`PLANS`), which
  `WhirParams::new(n, zk)` reads (`Schedule::shipped`): unique-decoding rows `shippedUD`
  (without zero knowledge `n = 7..11, 30`, with it `n = 30`) and Johnson-linear rows
  `shippedJLPlans` (`n = 8..29` with zero knowledge, `n = 12..29` without), all using 16-bit
  proof-of-work query grinding, wider initial rates, and adaptive domain shrinkage. No row is in
  the Johnson regime of `BCIKS20_Thm1_5_Johnson`;
* `shippedJLRegime`: `WhirParams::with_regime(n, Regime::JohnsonLinear, true)`, opened by
  `dsig-ring-switch`;
* `shippedJLOptimized`: `Schedule::optimized(n, Regime::JohnsonLinear, 128.0, true)`, opened by
  `dsig-dark-coord`, `n = 11..30`;
* `shippedPairs`: the pair table (`PAIR_PLANS`, `PairParams::shipped(n)`), opened by `dsig-piop`
  for equal-size batch and `psi` commitments with zero knowledge (`JohnsonLinear` through
  `n = 28`, `UniqueDecoding` at `n = 29..30`).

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
   ("shipped", buildWithDomains .johnsonLinear 8 true 2 [(3,15,104,1,6),(2,14,74,0,1)] 16),
   ("shipped", buildWithDomains .uniqueDecoding 9 false 0 [(7,10,599,0,0)] 16),
   ("shipped", buildWithDomains .johnsonLinear 9 true 2 [(3,15,112,1,6),(2,14,78,0,1)] 16),
   ("shipped", buildWithDomains .uniqueDecoding 10 false 0 [(7,11,599,0,0)] 16),
   ("shipped", buildWithDomains .johnsonLinear 10 true 2 [(3,15,127,1,5),(2,14,84,0,1)] 16),
   ("shipped", buildWithDomains .uniqueDecoding 11 false 0 [(7,12,599,0,0)] 16),
   ("shipped", buildWithDomains .johnsonLinear 11 true 2 [(3,15,152,1,4),(3,14,95,0,1)] 16),
   ("shipped", buildWithDomains .johnsonLinear 12 false 1 [(4,16,125,0,7)] 16),
   ("shipped", buildWithDomains .johnsonLinear 12 true 2 [(4,16,152,1,6),(2,15,80,0,5)] 16),
   ("shipped", buildWithDomains .johnsonLinear 13 false 1 [(5,17,125,0,8)] 16),
   ("shipped", buildWithDomains .johnsonLinear 13 true 2 [(4,17,138,1,8),(2,16,76,0,11)] 16),
   ("shipped", buildWithDomains .johnsonLinear 14 false 1 [(4,18,126,1,10),(2,17,72,0,16)] 16),
   ("shipped", buildWithDomains .johnsonLinear 14 true 2 [(4,18,132,1,10),(3,17,74,0,14)] 16),
   ("shipped", buildWithDomains .johnsonLinear 15 false 1 [(5,19,126,1,13),(2,18,63,0,26)] 16),
   ("shipped", buildWithDomains .johnsonLinear 15 true 2 [(5,19,132,1,12),(3,18,65,0,24)] 16),
   ("shipped", buildWithDomains .johnsonLinear 16 false 1 [(5,20,126,1,16),(3,19,63,0,32)] 16),
   ("shipped", buildWithDomains .johnsonLinear 16 true 2 [(5,20,129,1,16),(4,19,64,0,31)] 16),
   ("shipped", buildWithDomains .johnsonLinear 17 false 1 [(5,21,127,1,21),(4,20,64,0,43)] 16),
   ("shipped", buildWithDomains .johnsonLinear 17 true 2 [(5,21,128,1,20),(3,20,64,1,42),(2,19,51,0,49)] 16),
   ("shipped", buildWithDomains .johnsonLinear 18 false 1 [(5,22,127,1,26),(3,21,64,1,52),(2,20,51,0,73)] 16),
   ("shipped", buildWithDomains .johnsonLinear 18 true 2 [(5,22,128,1,26),(3,21,64,1,51),(3,20,51,0,70)] 16),
   ("shipped", buildWithDomains .johnsonLinear 19 false 1 [(5,23,127,1,32),(3,22,64,1,74),(3,21,51,0,86)] 16),
   ("shipped", buildWithDomains .johnsonLinear 19 true 2 [(5,23,128,1,32),(3,22,64,1,73),(4,21,51,0,82)] 16),
   ("shipped", buildWithDomains .johnsonLinear 20 false 1 [(5,24,128,1,43),(3,23,64,1,86),(4,22,52,0,128)] 16),
   ("shipped", buildWithDomains .johnsonLinear 20 true 2 [(5,24,129,1,43),(3,23,64,1,86),(3,22,52,1,128),(2,21,44,0,169)] 16),
   ("shipped", buildWithDomains .johnsonLinear 21 false 1 [(5,25,129,1,52),(3,24,65,1,128),(2,23,52,1,171),(3,22,48,0,171)] 16),
   ("shipped", buildWithDomains .johnsonLinear 21 true 2 [(5,25,129,1,52),(3,24,65,1,128),(3,22,57,1,85),(3,19,56,0,40)] 16),
   ("shipped", buildWithDomains .johnsonLinear 22 false 1 [(5,24,258,1,26),(3,23,85,1,52),(3,22,64,1,74),(3,21,51,0,86)] 16),
   ("shipped", buildWithDomains .johnsonLinear 22 true 2 [(5,24,259,1,26),(3,23,85,1,52),(3,22,64,1,73),(4,21,51,0,83)] 16),
   ("shipped", buildWithDomains .johnsonLinear 23 false 1 [(5,25,260,1,32),(3,24,86,1,74),(3,23,64,1,86),(4,22,52,0,128)] 16),
   ("shipped", buildWithDomains .johnsonLinear 23 true 2 [(5,25,261,1,32),(3,24,86,1,74),(3,23,64,1,86),(3,22,52,1,128),(2,21,43,0,167)] 16),
   ("shipped", buildWithDomains .johnsonLinear 24 false 1 [(5,26,265,1,43),(3,25,87,1,86),(3,24,65,1,128),(2,23,52,1,171),(3,22,48,0,171)] 16),
   ("shipped", buildWithDomains .johnsonLinear 24 true 2 [(5,26,265,1,43),(3,25,87,1,86),(3,24,65,1,128),(3,22,57,1,86),(3,19,56,0,39)] 16),
   ("shipped", buildWithDomains .johnsonLinear 25 false 1 [(5,27,268,1,52),(3,26,88,1,128),(3,25,66,1,171),(3,23,58,1,128),(3,20,57,0,51)] 16),
   ("shipped", buildWithDomains .johnsonLinear 25 true 2 [(5,27,268,1,52),(3,26,88,1,128),(4,25,66,1,171),(3,22,57,1,85),(3,19,56,0,39)] 16),
   ("shipped", buildWithDomains .johnsonLinear 26 false 1 [(5,28,277,1,74),(3,27,90,1,171),(4,25,75,1,128),(3,21,73,1,43),(3,18,72,0,21)] 16),
   ("shipped", buildWithDomains .johnsonLinear 26 true 2 [(4,28,277,1,74),(3,27,107,1,128),(4,26,76,1,171),(3,24,59,1,171),(3,21,57,1,73),(2,18,56,0,28)] 16),
   ("shipped", buildWithDomains .johnsonLinear 27 false 1 [(4,29,282,1,86),(4,28,110,1,171),(3,26,76,1,171),(3,23,74,1,74),(3,20,72,1,32),(2,17,72,0,16)] 16),
   ("shipped", buildWithDomains .johnsonLinear 27 true 2 [(4,29,282,1,86),(4,28,110,1,171),(3,26,76,1,171),(3,23,74,1,74),(3,20,72,1,32),(3,17,72,0,12)] 16),
   ("shipped", buildWithDomains .johnsonLinear 28 false 1 [(5,30,300,1,128),(3,28,110,1,171),(3,25,104,1,74),(3,22,102,1,32),(3,19,101,1,16),(3,16,100,0,8)] 16),
   ("shipped", buildWithDomains .johnsonLinear 28 true 2 [(5,30,300,1,128),(4,28,110,1,171),(3,24,103,1,52),(3,21,101,1,26),(3,18,101,1,12),(3,15,100,0,3)] 16),
   ("shipped", buildWithDomains .johnsonLinear 29 false 1 [(6,31,320,1,171),(3,28,110,1,171),(3,25,104,1,74),(3,22,102,1,32),(3,19,101,1,16),(3,16,100,0,8)] 16),
   ("shipped", buildWithDomains .johnsonLinear 29 true 2 [(6,31,320,1,171),(4,28,110,1,171),(3,24,103,1,52),(3,21,101,1,26),(3,18,101,1,12),(3,15,100,0,3)] 16),
   ("shipped", buildWithDomains .uniqueDecoding 30 false 0 [(6,32,367,0,0),(4,28,273,0,0),(3,24,273,0,0),(3,21,273,0,0),(3,18,273,0,0),(3,15,273,0,0)] 16),
   ("shipped", buildWithDomains .uniqueDecoding 30 true 2 [(6,32,367,0,0),(4,29,260,0,0),(4,25,260,0,0),(3,21,260,0,0),(3,18,260,0,0),(3,15,260,0,0)] 16)]

/-- The unique-decoding rows of the plan table. -/
def shippedUD : List (String × Schedule) := shippedRows.filter fun p => p.2.regime == .uniqueDecoding

/-- The Johnson-linear rows of the plan table. -/
def shippedJLPlans : List (String × Schedule) := shippedRows.filter fun p => p.2.regime == .johnsonLinear

/-- `WhirParams::with_regime(n, JohnsonLinear, true)` (fold 4), which `dsig-ring-switch` opens, `n = 8..23`. -/
def shippedJLRegime : List (String × Schedule) :=
  [("regime", buildWithDomains .johnsonLinear 8 true 2 [(4,15,150,1,5),(2,14,82,0,5)]),
   ("regime", buildWithDomains .johnsonLinear 9 true 2 [(4,15,159,1,5),(2,14,84,0,1)]),
   ("regime", buildWithDomains .johnsonLinear 10 true 2 [(4,15,175,1,4),(2,14,88,0,1)]),
   ("regime", buildWithDomains .johnsonLinear 11 true 2 [(4,15,207,1,4),(3,14,96,0,1)]),
   ("regime", buildWithDomains .johnsonLinear 12 true 2 [(4,15,278,1,3),(4,14,108,0,4)]),
   ("regime", buildWithDomains .johnsonLinear 13 true 2 [(4,16,215,1,5),(4,15,98,0,1)]),
   ("regime", buildWithDomains .johnsonLinear 14 true 2 [(4,16,338,1,4),(4,15,116,1,4),(1,14,70,0,3)]),
   ("regime", buildWithDomains .johnsonLinear 15 true 2 [(4,17,297,1,5),(4,16,111,1,5),(2,15,69,0,9)]),
   ("regime", buildWithDomains .johnsonLinear 16 true 2 [(4,18,282,1,7),(4,17,109,1,9),(3,16,68,0,5)]),
   ("regime", buildWithDomains .johnsonLinear 17 true 2 [(4,18,600,1,5),(4,17,137,1,7),(4,16,78,0,3)]),
   ("regime", buildWithDomains .johnsonLinear 18 true 2 [(4,19,569,1,7),(4,18,135,1,10),(4,17,77,1,10),(1,16,54,0,11)]),
   ("regime", buildWithDomains .johnsonLinear 19 true 2 [(4,20,555,1,8),(4,19,135,1,13),(4,18,77,1,17),(2,17,54,0,24)]),
   ("regime", buildWithDomains .johnsonLinear 20 true 2 [(4,21,551,1,10),(4,20,135,1,16),(4,19,77,1,24),(3,18,54,0,31)]),
   ("regime", buildWithDomains .johnsonLinear 21 true 2 [(4,22,553,1,13),(4,21,135,1,20),(4,20,77,1,32),(4,19,54,0,37)]),
   ("regime", buildWithDomains .johnsonLinear 22 true 2 [(4,23,556,1,16),(4,22,135,1,26),(4,21,77,1,43),(4,20,54,1,66),(1,19,42,0,111)]),
   ("regime", buildWithDomains .johnsonLinear 23 true 2 [(4,24,563,1,21),(4,23,136,1,32),(4,22,78,1,51),(4,21,55,1,82),(2,20,43,0,153)])]

/-- `Schedule::optimized(n, JohnsonLinear, 128, true)`, which `dsig-dark-coord` opens, `n = 11..30`. -/
def shippedJLOptimized : List (String × Schedule) :=
  [("optimized", buildWithDomains .johnsonLinear 11 true 2 [(3,15,163,1,4),(2,14,101,0,1)]),
   ("optimized", buildWithDomains .johnsonLinear 12 true 2 [(3,16,147,1,6),(2,15,95,0,5)]),
   ("optimized", buildWithDomains .johnsonLinear 13 true 2 [(4,17,148,1,8),(2,16,81,0,10)]),
   ("optimized", buildWithDomains .johnsonLinear 14 true 2 [(4,18,141,1,10),(3,17,79,0,15)]),
   ("optimized", buildWithDomains .johnsonLinear 15 true 2 [(5,19,141,1,12),(3,18,69,0,24)]),
   ("optimized", buildWithDomains .johnsonLinear 16 true 2 [(5,20,138,1,16),(4,19,68,0,29)]),
   ("optimized", buildWithDomains .johnsonLinear 17 true 2 [(5,21,136,1,20),(3,20,68,1,42),(2,19,54,0,50)]),
   ("optimized", buildWithDomains .johnsonLinear 18 true 2 [(5,22,136,1,26),(3,21,68,1,51),(3,20,55,0,70)]),
   ("optimized", buildWithDomains .johnsonLinear 19 true 2 [(5,23,136,1,32),(3,22,68,1,73),(4,21,55,0,82)]),
   ("optimized", buildWithDomains .johnsonLinear 20 true 2 [(5,24,137,1,43),(3,23,69,1,86),(3,22,55,1,128),(2,21,46,0,169)]),
   ("optimized", buildWithDomains .johnsonLinear 21 true 2 [(5,25,138,1,52),(3,24,70,1,128),(3,22,61,1,85),(3,19,60,0,40)]),
   ("optimized", buildWithDomains .johnsonLinear 22 true 2 [(5,25,184,1,43),(3,24,79,1,86),(3,23,62,1,128),(4,22,51,0,167)]),
   ("optimized", buildWithDomains .johnsonLinear 23 true 2 [(5,26,186,1,52),(3,25,80,1,128),(3,24,62,1,171),(3,21,61,1,73),(2,18,60,0,28)]),
   ("optimized", buildWithDomains .johnsonLinear 24 true 2 [(5,27,189,1,74),(4,26,81,1,171),(3,24,62,1,171),(3,21,61,1,73),(2,18,60,0,28)]),
   ("optimized", buildWithDomains .johnsonLinear 25 true 2 [(6,28,192,1,86),(3,26,81,1,171),(3,23,78,1,74),(3,20,77,1,32),(3,17,77,0,12)]),
   ("optimized", buildWithDomains .johnsonLinear 26 true 2 [(4,28,294,1,74),(3,27,114,1,128),(4,26,81,1,171),(3,24,62,1,171),(3,21,61,1,73),(2,18,60,0,28)]),
   ("optimized", buildWithDomains .johnsonLinear 27 true 2 [(4,29,300,1,86),(4,28,117,1,171),(3,26,81,1,171),(3,23,78,1,74),(3,20,77,1,32),(3,17,77,0,12)]),
   ("optimized", buildWithDomains .johnsonLinear 28 true 2 [(5,30,319,1,128),(4,28,117,1,171),(3,24,109,1,52),(3,21,108,1,26),(3,18,107,1,12),(3,15,107,0,3)]),
   ("optimized", buildWithDomains .johnsonLinear 29 true 2 [(6,31,341,1,171),(4,28,117,1,171),(3,24,109,1,52),(3,21,108,1,26),(3,18,107,1,12),(3,15,107,0,3)]),
   ("optimized", buildWithDomains .johnsonLinear 30 true 2 [(5,31,801,1,128),(4,29,149,1,171),(4,25,138,1,52),(4,21,135,1,21),(3,17,133,1,8),(3,14,133,0,1)])]

/-- Every Johnson-linear single schedule a crate opens. -/
def shippedJL : List (String × Schedule) := shippedJLPlans ++ shippedJLRegime ++ shippedJLOptimized

/-- The pair table, `PAIR_PLANS` (`PairParams::shipped(n)`, zero knowledge): `dsig-piop`'s hiding
openings of equal-size batch and `psi` commitments, `n = 8..30`. -/
def shippedPairs : List PairSchedule :=
  [buildPairWithDomains .johnsonLinear 8 true 15 2 (3,105,7) 1 [(3,14,86,0,1)] 16,
   buildPairWithDomains .johnsonLinear 9 true 15 2 (3,113,7) 1 [(3,14,92,0,2)] 16,
   buildPairWithDomains .johnsonLinear 10 true 15 2 (3,127,6) 1 [(3,14,101,0,1)] 16,
   buildPairWithDomains .johnsonLinear 11 true 15 2 (3,153,6) 1 [(2,14,117,1,3),(2,13,95,0,1)] 16,
   buildPairWithDomains .johnsonLinear 12 true 16 2 (4,153,7) 1 [(3,15,95,0,5)] 16,
   buildPairWithDomains .johnsonLinear 13 true 17 2 (4,139,9) 1 [(3,16,89,0,7)] 16,
   buildPairWithDomains .johnsonLinear 14 true 18 2 (4,132,12) 1 [(2,17,86,1,12),(2,16,74,0,11)] 16,
   buildPairWithDomains .johnsonLinear 15 true 19 2 (4,130,16) 1 [(3,18,85,1,16),(2,17,64,0,18)] 16,
   buildPairWithDomains .johnsonLinear 16 true 20 2 (4,128,20) 1 [(3,19,85,1,20),(3,18,64,0,23)] 16,
   buildPairWithDomains .johnsonLinear 17 true 21 2 (5,129,26) 1 [(3,20,73,1,32),(3,19,57,0,40)] 16,
   buildPairWithDomains .johnsonLinear 18 true 22 2 (4,128,32) 1 [(3,21,85,1,32),(3,20,64,1,42),(2,19,51,0,48)] 16,
   buildPairWithDomains .johnsonLinear 19 true 23 2 (4,129,43) 1 [(3,22,85,1,43),(3,21,64,1,51),(3,20,51,0,72)] 16,
   buildPairWithDomains .johnsonLinear 20 true 24 2 (5,130,52) 1 [(3,23,74,1,74),(3,22,57,1,85),(3,20,51,0,72)] 16,
   buildPairWithDomains .johnsonLinear 21 true 25 2 (4,132,74) 1 [(3,24,86,1,74),(2,23,64,1,86),(3,22,57,1,85),(3,20,51,0,70)] 16,
   buildPairWithDomains .johnsonLinear 22 true 24 2 (4,262,32) 1 [(3,23,128,1,32),(3,22,85,1,43),(3,21,64,1,51),(3,20,51,0,70)] 16,
   buildPairWithDomains .johnsonLinear 23 true 25 2 (4,266,43) 1 [(3,24,128,1,43),(3,23,85,1,52),(3,22,64,1,73),(4,21,51,0,82)] 16,
   buildPairWithDomains .johnsonLinear 24 true 26 2 (4,269,52) 1 [(3,25,129,1,52),(3,24,86,1,74),(2,23,64,1,86),(3,22,57,1,85),(3,20,51,0,69)] 16,
   buildPairWithDomains .johnsonLinear 25 true 27 2 (4,278,74) 1 [(3,26,131,1,74),(4,25,87,1,86),(3,23,64,1,86),(3,20,64,1,42),(2,17,63,0,17)] 16,
   buildPairWithDomains .johnsonLinear 26 true 28 2 (5,283,86) 1 [(3,26,131,1,74),(4,25,87,1,86),(3,23,64,1,86),(3,20,64,1,42),(2,17,63,0,17)] 16,
   buildPairWithDomains .johnsonLinear 27 true 29 2 (5,301,128) 1 [(4,27,132,1,86),(3,25,87,1,86),(3,22,85,1,43),(3,19,84,1,20),(3,16,84,0,6)] 16,
   buildPairWithDomains .johnsonLinear 28 true 30 2 (5,321,171) 1 [(3,27,178,1,74),(2,26,105,1,86),(4,25,87,1,86),(3,23,64,1,86),(3,20,64,1,42),(2,17,63,0,17)] 16,
   buildPairWithDomains .uniqueDecoding 29 true 31 2 (5,368,0) 0 [(3,29,273,0,0),(3,26,273,0,0),(3,23,273,0,0),(3,20,273,0,0),(3,17,273,0,0),(3,14,273,0,0)] 16,
   buildPairWithDomains .uniqueDecoding 30 true 32 2 (5,368,0) 0 [(4,30,273,0,0),(3,26,273,0,0),(3,23,273,0,0),(3,20,273,0,0),(3,17,273,0,0),(3,14,273,0,0)] 16]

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

/-- `U.rom` at `2^64` classical queries is at most `2^-125` at every unique-decoding schedule
    (256-bit Merkle birthday term `2^-126`; IOP term `2^-200`), for every `U` meeting the
    hypotheses (not yet tied to the compiled argument). -/
theorem shippedUD_rom (U : Unmodelled) (hP : BCIKS20_Thm1_4_UniqueDecoding U) (hW : ACFY24_Thm5_2_RbrTerms U)
    (hG : ProofOfWork_RbrTerms_AsAnalysed U)
    (hR : RomEnvelope_AsStated U) : ∀ p ∈ shippedUD, U.rom p.2 logQueryBudget ≤ Frac.twoNeg 125 := by
  intro p hp
  obtain ⟨hr, hc⟩ := of_allChecked shippedUD_checked p hp
  exact rom_le U hW hG hR p.2 (hr ▸ radOk_uniqueDecoding hP) hc

/-! ## Johnson-linear (`[DKT26]` Theorem 5.12; proved for ArkLib's codes in `lean-arklib`) -/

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
    ∀ p ∈ shippedJL, U.rom p.2 logQueryBudget ≤ Frac.twoNeg 125 := by
  intro p hp
  obtain ⟨hr, hc⟩ := of_allChecked shippedJL_checked p hp
  exact rom_le U hW hG hR p.2 (hr ▸ radOk_johnsonLinear hP) hc


/-! ## Pair openings -/

theorem shippedPairs_checked : shippedPairs.all pairCheck = true := by decide +kernel

/-- The unique-decoding pairs (`n = 29..30`) and the Johnson-linear pairs (`n = 8..28`); together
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
theorem shippedJL_smaller_eta_fails :
    (shippedJL.filter fun p => !(p.1 == "regime" && p.2.numVars == 23)).all (fun p => etaTight p.2) = true := by
  decide +kernel

/-- The one exception: round 0 of the ring-switch schedule at `n = 23` still passes the term check
at `eta` index `20` (the calculator, which credits the field with `FIELD_BITS < log2 |E|`, needed
`21`); its other rounds are tight. The exact analysis has that slack, and the pinned schedule
uses the calculator's `21`. -/
theorem shippedJLRegime_n23_eta_slack :
    (shippedJLRegime.filter fun p => p.2.numVars == 23).all (fun p => termsOk (smallerEta p.2 0)
      && (List.range' 1 (p.2.rounds.length - 1)).all fun i => !termsOk (smallerEta p.2 i)) = true := by
  decide +kernel

/-- Every Johnson-linear pair's rounds of `G`, analysed at `eta` index one lower, fail the pair's
term check with zero exceptions. -/
theorem shippedPairsJL_smaller_eta_fails :
    shippedPairsJL.all pairEtaTight = true := by decide +kernel

/-! ## Descriptor lines -/

/--
info: whir regime=UD plan=shipped n=7 zk=0 vars=7 blind=0 mask=0 ood0=0 final=2/4 k=8 rbr_sixteenths=4233 rounds=5:8:128:599:0:0 grind=16
whir regime=UD plan=shipped n=8 zk=0 vars=8 blind=0 mask=0 ood0=0 final=2/4 k=9 rbr_sixteenths=4233 rounds=6:9:256:599:0:0 grind=16
whir regime=JL plan=shipped n=8 zk=1 vars=11 blind=912 mask=146 ood0=2 final=6/37 k=13 rbr_sixteenths=4235 rounds=3:15:1168:104:1:6,2:14:146:74:0:1 grind=16
whir regime=UD plan=shipped n=9 zk=0 vars=9 blind=0 mask=0 ood0=0 final=2/4 k=10 rbr_sixteenths=4233 rounds=7:10:512:599:0:0 grind=16
whir regime=JL plan=shipped n=9 zk=1 vars=11 blind=976 mask=186 ood0=2 final=6/47 k=13 rbr_sixteenths=4237 rounds=3:15:1488:112:1:6,2:14:186:78:0:1 grind=16
whir regime=UD plan=shipped n=10 zk=0 vars=10 blind=0 mask=0 ood0=0 final=3/8 k=10 rbr_sixteenths=4233 rounds=7:11:1024:599:0:0 grind=16
whir regime=JL plan=shipped n=10 zk=1 vars=12 blind=1096 mask=265 ood0=2 final=7/67 k=13 rbr_sixteenths=4235 rounds=3:15:2120:127:1:5,2:14:265:84:0:1 grind=16
whir regime=UD plan=shipped n=11 zk=0 vars=11 blind=0 mask=0 ood0=0 final=4/16 k=10 rbr_sixteenths=4233 rounds=7:12:2048:599:0:0 grind=16
whir regime=JL plan=shipped n=11 zk=1 vars=12 blind=1296 mask=418 ood0=2 final=6/53 k=14 rbr_sixteenths=4229 rounds=3:15:3344:152:1:4,3:14:418:95:0:1 grind=16
whir regime=JL plan=shipped n=12 zk=0 vars=12 blind=0 mask=0 ood0=1 final=8/256 k=8 rbr_sixteenths=4236 rounds=4:16:4096:125:0:7 grind=16
whir regime=JL plan=shipped n=12 zk=1 vars=13 blind=2592 mask=418 ood0=2 final=7/105 k=14 rbr_sixteenths=4232 rounds=4:16:6688:152:1:6,2:15:418:80:0:5 grind=16
whir regime=JL plan=shipped n=13 zk=0 vars=13 blind=0 mask=0 ood0=1 final=8/256 k=9 rbr_sixteenths=4231 rounds=5:17:8192:125:0:8 grind=16
whir regime=JL plan=shipped n=13 zk=1 vars=14 blind=2368 mask=660 ood0=2 final=8/165 k=14 rbr_sixteenths=4231 rounds=4:17:10560:138:1:8,2:16:660:76:0:11 grind=16
whir regime=JL plan=shipped n=14 zk=0 vars=14 blind=0 mask=0 ood0=1 final=8/256 k=13 rbr_sixteenths=4230 rounds=4:18:16384:126:1:10,2:17:1024:72:0:16 grind=16
whir regime=JL plan=shipped n=14 zk=1 vars=15 blind=2272 mask=1166 ood0=2 final=8/146 k=15 rbr_sixteenths=4230 rounds=4:18:18656:132:1:10,3:17:1166:74:0:14 grind=16
whir regime=JL plan=shipped n=15 zk=0 vars=15 blind=0 mask=0 ood0=1 final=8/256 k=14 rbr_sixteenths=4231 rounds=5:19:32768:126:1:13,2:18:1024:63:0:26 grind=16
whir regime=JL plan=shipped n=15 zk=1 vars=16 blind=4544 mask=1166 ood0=2 final=8/146 k=16 rbr_sixteenths=4230 rounds=5:19:37312:132:1:12,3:18:1166:65:0:24 grind=16
whir regime=JL plan=shipped n=16 zk=0 vars=16 blind=0 mask=0 ood0=1 final=8/256 k=15 rbr_sixteenths=4230 rounds=5:20:65536:126:1:16,3:19:2048:63:0:32 grind=16
whir regime=JL plan=shipped n=16 zk=1 vars=17 blind=4448 mask=2187 ood0=2 final=8/137 k=17 rbr_sixteenths=4231 rounds=5:20:69984:129:1:16,4:19:2187:64:0:31 grind=16
whir regime=JL plan=shipped n=17 zk=0 vars=17 blind=0 mask=0 ood0=1 final=8/256 k=16 rbr_sixteenths=4232 rounds=5:21:131072:127:1:21,4:20:4096:64:0:43 grind=16
whir regime=JL plan=shipped n=17 zk=1 vars=18 blind=4416 mask=4234 ood0=2 final=8/133 k=21 rbr_sixteenths=4230 rounds=5:21:135488:128:1:20,3:20:4234:64:1:42,2:19:530:51:0:49 grind=16
whir regime=JL plan=shipped n=18 zk=0 vars=18 blind=0 mask=0 ood0=1 final=8/256 k=20 rbr_sixteenths=4229 rounds=5:22:262144:127:1:26,3:21:8192:64:1:52,2:20:1024:51:0:73 grind=16
whir regime=JL plan=shipped n=18 zk=1 vars=19 blind=4416 mask=8330 ood0=2 final=8/131 k=22 rbr_sixteenths=4230 rounds=5:22:266560:128:1:26,3:21:8330:64:1:51,3:20:1042:51:0:70 grind=16
whir regime=JL plan=shipped n=19 zk=0 vars=19 blind=0 mask=0 ood0=1 final=8/256 k=21 rbr_sixteenths=4229 rounds=5:23:524288:127:1:32,3:22:16384:64:1:74,3:21:2048:51:0:86 grind=16
whir regime=JL plan=shipped n=19 zk=1 vars=20 blind=4416 mask=16522 ood0=2 final=8/130 k=23 rbr_sixteenths=4230 rounds=5:23:528704:128:1:32,3:22:16522:64:1:73,4:21:2066:51:0:82 grind=16
whir regime=JL plan=shipped n=20 zk=0 vars=20 blind=0 mask=0 ood0=1 final=8/256 k=22 rbr_sixteenths=4230 rounds=5:24:1048576:128:1:43,3:23:32768:64:1:86,4:22:4096:52:0:128 grind=16
whir regime=JL plan=shipped n=20 zk=1 vars=21 blind=4448 mask=32907 ood0=2 final=8/129 k=27 rbr_sixteenths=4229 rounds=5:24:1053024:129:1:43,3:23:32907:64:1:86,3:22:4114:52:1:128,2:21:515:44:0:169 grind=16
whir regime=JL plan=shipped n=21 zk=0 vars=21 blind=0 mask=0 ood0=1 final=8/256 k=26 rbr_sixteenths=4229 rounds=5:25:2097152:129:1:52,3:24:65536:65:1:128,2:23:8192:52:1:171,3:22:2048:48:0:171 grind=16
whir regime=JL plan=shipped n=21 zk=1 vars=22 blind=4448 mask=65675 ood0=2 final=8/129 k=28 rbr_sixteenths=4229 rounds=5:25:2101600:129:1:52,3:24:65675:65:1:128,3:22:8210:57:1:85,3:19:1027:56:0:40 grind=16
whir regime=JL plan=shipped n=22 zk=0 vars=22 blind=0 mask=0 ood0=1 final=8/256 k=27 rbr_sixteenths=4229 rounds=5:24:4194304:258:1:26,3:23:131072:85:1:52,3:22:16384:64:1:74,3:21:2048:51:0:86 grind=16
whir regime=JL plan=shipped n=22 zk=1 vars=23 blind=8608 mask=131341 ood0=2 final=8/129 k=29 rbr_sixteenths=4229 rounds=5:24:4202912:259:1:26,3:23:131341:85:1:52,3:22:16418:64:1:73,4:21:2053:51:0:83 grind=16
whir regime=JL plan=shipped n=23 zk=0 vars=23 blind=0 mask=0 ood0=1 final=8/256 k=28 rbr_sixteenths=4230 rounds=5:25:8388608:260:1:32,3:24:262144:86:1:74,3:23:32768:64:1:86,4:22:4096:52:0:128 grind=16
whir regime=JL plan=shipped n=23 zk=1 vars=24 blind=8672 mask=262415 ood0=2 final=8/129 k=33 rbr_sixteenths=4230 rounds=5:25:8397280:261:1:32,3:24:262415:86:1:74,3:23:32802:64:1:86,3:22:4101:52:1:128,2:21:513:43:0:167 grind=16
whir regime=JL plan=shipped n=24 zk=0 vars=24 blind=0 mask=0 ood0=1 final=8/256 k=32 rbr_sixteenths=4230 rounds=5:26:16777216:265:1:43,3:25:524288:87:1:86,3:24:65536:65:1:128,2:23:8192:52:1:171,3:22:2048:48:0:171 grind=16
whir regime=JL plan=shipped n=24 zk=1 vars=25 blind=8800 mask=524563 ood0=2 final=8/129 k=34 rbr_sixteenths=4230 rounds=5:26:16786016:265:1:43,3:25:524563:87:1:86,3:24:65571:65:1:128,3:22:8197:57:1:86,3:19:1025:56:0:39 grind=16
whir regime=JL plan=shipped n=25 zk=0 vars=25 blind=0 mask=0 ood0=1 final=8/256 k=33 rbr_sixteenths=4229 rounds=5:27:33554432:268:1:52,3:26:1048576:88:1:128,3:25:131072:66:1:171,3:23:16384:58:1:128,3:20:2048:57:0:51 grind=16
whir regime=JL plan=shipped n=25 zk=1 vars=26 blind=8896 mask=1048854 ood0=2 final=8/129 k=35 rbr_sixteenths=4229 rounds=5:27:33563328:268:1:52,3:26:1048854:88:1:128,4:25:131107:66:1:171,3:22:8195:57:1:85,3:19:1025:56:0:39 grind=16
whir regime=JL plan=shipped n=26 zk=0 vars=26 blind=0 mask=0 ood0=1 final=8/256 k=34 rbr_sixteenths=4232 rounds=5:28:67108864:277:1:74,3:27:2097152:90:1:171,4:25:262144:75:1:128,3:21:16384:73:1:43,3:18:2048:72:0:21 grind=16
whir regime=JL plan=shipped n=26 zk=1 vars=27 blind=4592 mask=4194591 ood0=2 final=8/129 k=39 rbr_sixteenths=4230 rounds=4:28:67113456:277:1:74,3:27:4194591:107:1:128,4:26:524324:76:1:171,3:24:32771:59:1:171,3:21:4097:57:1:73,2:18:513:56:0:28 grind=16
whir regime=JL plan=shipped n=27 zk=0 vars=27 blind=0 mask=0 ood0=1 final=8/256 k=38 rbr_sixteenths=4230 rounds=4:29:134217728:282:1:86,4:28:8388608:110:1:171,3:26:524288:76:1:171,3:23:65536:74:1:74,3:20:8192:72:1:32,2:17:1024:72:0:16 grind=16
whir regime=JL plan=shipped n=27 zk=1 vars=28 blind=4672 mask=8388900 ood0=2 final=8/129 k=40 rbr_sixteenths=4230 rounds=4:29:134222400:282:1:86,4:28:8388900:110:1:171,3:26:524307:76:1:171,3:23:65539:74:1:74,3:20:8193:72:1:32,3:17:1025:72:0:12 grind=16
whir regime=JL plan=shipped n=28 zk=0 vars=28 blind=0 mask=0 ood0=1 final=8/256 k=39 rbr_sixteenths=4230 rounds=5:30:268435456:300:1:128,3:28:8388608:110:1:171,3:25:1048576:104:1:74,3:22:131072:102:1:32,3:19:16384:101:1:16,3:16:2048:100:0:8 grind=16
whir regime=JL plan=shipped n=28 zk=1 vars=29 blind=9920 mask=8388918 ood0=2 final=8/129 k=41 rbr_sixteenths=4229 rounds=5:30:268445376:300:1:128,4:28:8388918:110:1:171,3:24:524308:103:1:52,3:21:65539:101:1:26,3:18:8193:101:1:12,3:15:1025:100:0:3 grind=16
whir regime=JL plan=shipped n=29 zk=0 vars=29 blind=0 mask=0 ood0=1 final=8/256 k=40 rbr_sixteenths=4230 rounds=6:31:536870912:320:1:171,3:28:8388608:110:1:171,3:25:1048576:104:1:74,3:22:131072:102:1:32,3:19:16384:101:1:16,3:16:2048:100:0:8 grind=16
whir regime=JL plan=shipped n=29 zk=1 vars=30 blind=21120 mask=8388938 ood0=2 final=8/129 k=42 rbr_sixteenths=4229 rounds=6:31:536892032:320:1:171,4:28:8388938:110:1:171,3:24:524309:103:1:52,3:21:65539:101:1:26,3:18:8193:101:1:12,3:15:1025:100:0:3 grind=16
whir regime=UD plan=shipped n=30 zk=0 vars=30 blind=0 mask=0 ood0=0 final=8/256 k=35 rbr_sixteenths=4237 rounds=6:32:1073741824:367:0:0,4:28:16777216:273:0:0,3:24:1048576:273:0:0,3:21:131072:273:0:0,3:18:16384:273:0:0,3:15:2048:273:0:0 grind=16
whir regime=UD plan=shipped n=30 zk=1 vars=31 blind=24128 mask=16777593 ood0=2 final=8/129 k=38 rbr_sixteenths=4229 rounds=6:32:1073765952:367:0:0,4:29:16777593:260:0:0,4:25:1048600:260:0:0,3:21:65538:260:0:0,3:18:8193:260:0:0,3:15:1025:260:0:0 grind=16
whir regime=JL plan=regime n=8 zk=1 vars=12 blind=2560 mask=176 ood0=2 final=6/44 k=14 rbr_sixteenths=4231 rounds=4:15:2816:150:1:5,2:14:176:82:0:5
whir regime=JL plan=regime n=9 zk=1 vars=12 blind=2704 mask=201 ood0=2 final=6/51 k=14 rbr_sixteenths=4241 rounds=4:15:3216:159:1:5,2:14:201:84:0:1
whir regime=JL plan=regime n=10 zk=1 vars=12 blind=2960 mask=249 ood0=2 final=6/63 k=14 rbr_sixteenths=4233 rounds=4:15:3984:175:1:4,2:14:249:88:0:1
whir regime=JL plan=regime n=11 zk=1 vars=13 blind=3472 mask=345 ood0=2 final=6/44 k=15 rbr_sixteenths=4236 rounds=4:15:5520:207:1:4,3:14:345:96:0:1
whir regime=JL plan=regime n=12 zk=1 vars=14 blind=4608 mask=544 ood0=2 final=6/34 k=16 rbr_sixteenths=4230 rounds=4:15:8704:278:1:3,4:14:544:108:0:4
whir regime=JL plan=regime n=13 zk=1 vars=14 blind=3600 mask=737 ood0=2 final=6/47 k=16 rbr_sixteenths=4231 rounds=4:16:11792:215:1:5,4:15:737:98:0:1
whir regime=JL plan=regime n=14 zk=1 vars=15 blind=5568 mask=1372 ood0=2 final=6/43 k=20 rbr_sixteenths=4230 rounds=4:16:21952:338:1:4,4:15:1372:116:1:4,1:14:86:70:0:3
whir regime=JL plan=regime n=15 zk=1 vars=16 blind=4912 mask=2355 ood0=2 final=6/37 k=21 rbr_sixteenths=4233 rounds=4:17:37680:297:1:5,4:16:2355:111:1:5,2:15:148:69:0:9
whir regime=JL plan=regime n=16 zk=1 vars=17 blind=4672 mask=4388 ood0=2 final=6/35 k=22 rbr_sixteenths=4232 rounds=4:18:70208:282:1:7,4:17:4388:109:1:9,3:16:275:68:0:5
whir regime=JL plan=regime n=17 zk=1 vars=18 blind=9760 mask=8802 ood0=2 final=6/35 k=23 rbr_sixteenths=4230 rounds=4:18:140832:600:1:5,4:17:8802:137:1:7,4:16:551:78:0:3
whir regime=JL plan=regime n=18 zk=1 vars=19 blind=9264 mask=16963 ood0=2 final=6/34 k=27 rbr_sixteenths=4230 rounds=4:19:271408:569:1:7,4:18:16963:135:1:10,4:17:1061:77:1:10,1:16:67:54:0:11
whir regime=JL plan=regime n=19 zk=1 vars=20 blind=9040 mask=33333 ood0=2 final=6/33 k=28 rbr_sixteenths=4229 rounds=4:20:533328:555:1:8,4:19:33333:135:1:13,4:18:2084:77:1:17,2:17:131:54:0:24
whir regime=JL plan=regime n=20 zk=1 vars=21 blind=8976 mask=66097 ood0=2 final=6/33 k=29 rbr_sixteenths=4230 rounds=4:21:1057552:551:1:10,4:20:66097:135:1:16,4:19:4132:77:1:24,3:18:259:54:0:31
whir regime=JL plan=regime n=21 zk=1 vars=22 blind=9008 mask=131635 ood0=2 final=6/33 k=30 rbr_sixteenths=4229 rounds=4:22:2106160:553:1:13,4:21:131635:135:1:20,4:20:8228:77:1:32,4:19:515:54:0:37
whir regime=JL plan=regime n=22 zk=1 vars=23 blind=9056 mask=262710 ood0=2 final=6/33 k=34 rbr_sixteenths=4231 rounds=4:23:4203360:556:1:16,4:22:262710:135:1:26,4:21:16420:77:1:43,4:20:1027:54:1:66,1:19:65:42:0:111
whir regime=JL plan=regime n=23 zk=1 vars=24 blind=9168 mask=524861 ood0=2 final=6/33 k=35 rbr_sixteenths=4229 rounds=4:24:8397776:563:1:21,4:23:524861:136:1:32,4:22:32804:78:1:51,4:21:2051:55:1:82,2:20:129:43:0:153
whir regime=JL plan=optimized n=11 zk=1 vars=12 blind=1384 mask=429 ood0=2 final=7/108 k=13 rbr_sixteenths=4230 rounds=3:15:3432:163:1:4,2:14:429:101:0:1
whir regime=JL plan=optimized n=12 zk=1 vars=13 blind=1256 mask=669 ood0=2 final=8/168 k=13 rbr_sixteenths=4230 rounds=3:16:5352:147:1:6,2:15:669:95:0:5
whir regime=JL plan=optimized n=13 zk=1 vars=14 blind=2528 mask=670 ood0=2 final=8/168 k=14 rbr_sixteenths=4234 rounds=4:17:10720:148:1:8,2:16:670:81:0:10
whir regime=JL plan=optimized n=14 zk=1 vars=15 blind=2416 mask=1175 ood0=2 final=8/147 k=15 rbr_sixteenths=4232 rounds=4:18:18800:141:1:10,3:17:1175:79:0:15
whir regime=JL plan=optimized n=15 zk=1 vars=16 blind=4832 mask=1175 ood0=2 final=8/147 k=16 rbr_sixteenths=4230 rounds=5:19:37600:141:1:12,3:18:1175:69:0:24
whir regime=JL plan=optimized n=16 zk=1 vars=17 blind=4736 mask=2196 ood0=2 final=8/138 k=17 rbr_sixteenths=4231 rounds=5:20:70272:138:1:16,4:19:2196:68:0:29
whir regime=JL plan=optimized n=17 zk=1 vars=18 blind=4672 mask=4242 ood0=2 final=8/133 k=21 rbr_sixteenths=4230 rounds=5:21:135744:136:1:20,3:20:4242:68:1:42,2:19:531:54:0:50
whir regime=JL plan=optimized n=18 zk=1 vars=19 blind=4672 mask=8338 ood0=2 final=8/131 k=22 rbr_sixteenths=4230 rounds=5:22:266816:136:1:26,3:21:8338:68:1:51,3:20:1043:55:0:70
whir regime=JL plan=optimized n=19 zk=1 vars=20 blind=4672 mask=16530 ood0=2 final=8/130 k=23 rbr_sixteenths=4230 rounds=5:23:528960:136:1:32,3:22:16530:68:1:73,4:21:2067:55:0:82
whir regime=JL plan=optimized n=20 zk=1 vars=21 blind=4704 mask=32915 ood0=2 final=8/129 k=27 rbr_sixteenths=4230 rounds=5:24:1053280:137:1:43,3:23:32915:69:1:86,3:22:4115:55:1:128,2:21:515:46:0:169
whir regime=JL plan=optimized n=21 zk=1 vars=22 blind=4736 mask=65684 ood0=2 final=8/129 k=28 rbr_sixteenths=4229 rounds=5:25:2101888:138:1:52,3:24:65684:70:1:128,3:22:8211:61:1:85,3:19:1027:60:0:40
whir regime=JL plan=optimized n=22 zk=1 vars=23 blind=6208 mask=131266 ood0=2 final=8/129 k=29 rbr_sixteenths=4230 rounds=5:25:4200512:184:1:43,3:24:131266:79:1:86,3:23:16409:62:1:128,4:22:2052:51:0:167
whir regime=JL plan=optimized n=23 zk=1 vars=24 blind=6272 mask=262340 ood0=2 final=8/129 k=33 rbr_sixteenths=4229 rounds=5:26:8394880:186:1:52,3:25:262340:80:1:128,3:24:32793:62:1:171,3:21:4100:61:1:73,2:18:513:60:0:28
whir regime=JL plan=optimized n=24 zk=1 vars=25 blind=6368 mask=524487 ood0=2 final=8/129 k=34 rbr_sixteenths=4230 rounds=5:27:16783584:189:1:74,4:26:524487:81:1:171,3:24:32781:62:1:171,3:21:4098:61:1:73,2:18:513:60:0:28
whir regime=JL plan=optimized n=25 zk=1 vars=26 blind=12928 mask=524490 ood0=2 final=8/129 k=35 rbr_sixteenths=4230 rounds=6:28:33567360:192:1:86,3:26:524490:81:1:171,3:23:65562:78:1:74,3:20:8196:77:1:32,3:17:1025:77:0:12
whir regime=JL plan=optimized n=26 zk=1 vars=27 blind=4864 mask=4194608 ood0=2 final=8/129 k=39 rbr_sixteenths=4230 rounds=4:28:67113728:294:1:74,3:27:4194608:114:1:128,4:26:524326:81:1:171,3:24:32771:62:1:171,3:21:4097:61:1:73,2:18:513:60:0:28
whir regime=JL plan=optimized n=27 zk=1 vars=28 blind=4960 mask=8388918 ood0=2 final=8/129 k=40 rbr_sixteenths=4230 rounds=4:29:134222688:300:1:86,4:28:8388918:117:1:171,3:26:524308:81:1:171,3:23:65539:78:1:74,3:20:8193:77:1:32,3:17:1025:77:0:12
whir regime=JL plan=optimized n=28 zk=1 vars=29 blind=10528 mask=8388937 ood0=2 final=8/129 k=41 rbr_sixteenths=4229 rounds=5:30:268445984:319:1:128,4:28:8388937:117:1:171,3:24:524309:109:1:52,3:21:65539:108:1:26,3:18:8193:107:1:12,3:15:1025:107:0:3
whir regime=JL plan=optimized n=29 zk=1 vars=30 blind=22464 mask=8388959 ood0=2 final=8/129 k=42 rbr_sixteenths=4229 rounds=6:31:536893376:341:1:171,4:28:8388959:117:1:171,3:24:524310:109:1:52,3:21:65539:108:1:26,3:18:8193:107:1:12,3:15:1025:107:0:3
whir regime=JL plan=optimized n=30 zk=1 vars=31 blind=25952 mask=33555243 ood0=2 final=8/129 k=43 rbr_sixteenths=4229 rounds=5:31:1073767776:801:1:128,4:29:33555243:149:1:171,4:25:2097203:138:1:52,4:21:131076:135:1:21,3:17:8193:133:1:8,3:14:1025:133:0:1
-/
#guard_msgs in
#eval IO.println ("\n".intercalate ((shippedRows ++ shippedJLRegime ++ shippedJLOptimized).map fun p => line p.1 p.2))

/--
info: whir-pair regime=JL n=8 zk=1 vars=11 blind=920 ood0=2 g_ood=1 final=6/37 k=20 rbr_sixteenths=4233 r0=3:15:1176:105:7 rounds=3:14:294:86:0:1 grind=16
whir-pair regime=JL n=9 zk=1 vars=11 blind=984 ood0=2 g_ood=1 final=6/47 k=20 rbr_sixteenths=4237 r0=3:15:1496:113:7 rounds=3:14:374:92:0:2 grind=16
whir-pair regime=JL n=10 zk=1 vars=12 blind=1096 ood0=2 g_ood=1 final=7/67 k=20 rbr_sixteenths=4236 r0=3:15:2120:127:6 rounds=3:14:530:101:0:1 grind=16
whir-pair regime=JL n=11 zk=1 vars=12 blind=1304 ood0=2 g_ood=1 final=6/53 k=24 rbr_sixteenths=4240 r0=3:15:3352:153:6 rounds=2:14:838:117:1:3,2:13:210:95:0:1 grind=16
whir-pair regime=JL n=12 zk=1 vars=13 blind=2608 ood0=2 g_ood=1 final=7/105 k=22 rbr_sixteenths=4232 r0=4:16:6704:153:7 rounds=3:15:838:95:0:5 grind=16
whir-pair regime=JL n=13 zk=1 vars=14 blind=2384 ood0=2 g_ood=1 final=8/166 k=22 rbr_sixteenths=4234 r0=4:17:10576:139:9 rounds=3:16:1322:89:0:7 grind=16
whir-pair regime=JL n=14 zk=1 vars=15 blind=2272 ood0=2 g_ood=1 final=8/146 k=26 rbr_sixteenths=4230 r0=4:18:18656:132:12 rounds=2:17:2332:86:1:12,2:16:583:74:0:11 grind=16
whir-pair regime=JL n=15 zk=1 vars=16 blind=2240 ood0=2 g_ood=1 final=8/137 k=27 rbr_sixteenths=4230 r0=4:19:35008:130:16 rounds=3:18:4376:85:1:16,2:17:547:64:0:18 grind=16
whir-pair regime=JL n=16 zk=1 vars=17 blind=2208 ood0=2 g_ood=1 final=8/133 k=28 rbr_sixteenths=4229 r0=4:20:67744:128:20 rounds=3:19:8468:85:1:20,3:18:1059:64:0:23 grind=16
whir-pair regime=JL n=17 zk=1 vars=18 blind=4448 ood0=2 g_ood=1 final=8/133 k=30 rbr_sixteenths=4231 r0=5:21:135520:129:26 rounds=3:20:8470:73:1:32,3:19:1059:57:0:40 grind=16
whir-pair regime=JL n=18 zk=1 vars=19 blind=2208 ood0=2 g_ood=1 final=8/130 k=33 rbr_sixteenths=4229 r0=4:22:264352:128:32 rounds=3:21:33044:85:1:32,3:20:4131:64:1:42,2:19:517:51:0:48 grind=16
whir-pair regime=JL n=19 zk=1 vars=20 blind=2224 ood0=2 g_ood=1 final=8/129 k=34 rbr_sixteenths=4229 r0=4:23:526512:129:43 rounds=3:22:65814:85:1:43,3:21:8227:64:1:51,3:20:1029:51:0:72 grind=16
whir-pair regime=JL n=20 zk=1 vars=21 blind=4480 ood0=2 g_ood=1 final=8/129 k=36 rbr_sixteenths=4230 r0=5:24:1053056:130:52 rounds=3:23:65816:74:1:74,3:22:8227:57:1:85,3:20:1029:51:0:72 grind=16
whir-pair regime=JL n=21 zk=1 vars=22 blind=2272 ood0=2 g_ood=1 final=8/129 k=39 rbr_sixteenths=4230 r0=4:25:2099424:132:74 rounds=3:24:262428:86:1:74,2:23:32804:64:1:86,3:22:8201:57:1:85,3:20:1026:51:0:70 grind=16
whir-pair regime=JL n=22 zk=1 vars=23 blind=4352 ood0=2 g_ood=1 final=8/129 k=40 rbr_sixteenths=4229 r0=4:24:4198656:262:32 rounds=3:23:524832:128:1:32,3:22:65604:85:1:43,3:21:8201:64:1:51,3:20:1026:51:0:70 grind=16
whir-pair regime=JL n=23 zk=1 vars=24 blind=4416 ood0=2 g_ood=1 final=8/129 k=41 rbr_sixteenths=4229 r0=4:25:8393024:266:43 rounds=3:24:1049128:128:1:43,3:23:131141:85:1:52,3:22:16393:64:1:73,4:21:2050:51:0:82 grind=16
whir-pair regime=JL n=24 zk=1 vars=25 blind=4464 ood0=2 g_ood=1 final=8/129 k=45 rbr_sixteenths=4229 r0=4:26:16781680:269:52 rounds=3:25:2097710:129:1:52,3:24:262214:86:1:74,2:23:32777:64:1:86,3:22:8195:57:1:85,3:20:1025:51:0:69 grind=16
whir-pair regime=JL n=25 zk=1 vars=26 blind=4608 ood0=2 g_ood=1 final=8/129 k=46 rbr_sixteenths=4230 r0=4:27:33559040:278:74 rounds=3:26:4194880:131:1:74,4:25:524360:87:1:86,3:23:32773:64:1:86,3:20:4097:64:1:42,2:17:513:63:0:17 grind=16
whir-pair regime=JL n=26 zk=1 vars=27 blind=9376 ood0=2 g_ood=1 final=8/129 k=48 rbr_sixteenths=4230 r0=5:28:67118240:283:86 rounds=3:26:4194890:131:1:74,4:25:524362:87:1:86,3:23:32773:64:1:86,3:20:4097:64:1:42,2:17:513:63:0:17 grind=16
whir-pair regime=JL n=27 zk=1 vars=28 blind=9952 ood0=2 g_ood=1 final=8/129 k=49 rbr_sixteenths=4230 r0=5:29:134227680:301:128 rounds=4:27:8389230:132:1:86,3:25:524327:87:1:86,3:22:65541:85:1:43,3:19:8193:84:1:20,3:16:1025:84:0:6 grind=16
whir-pair regime=JL n=28 zk=1 vars=29 blind=10592 ood0=2 g_ood=1 final=8/129 k=53 rbr_sixteenths=4230 r0=5:30:268446048:321:171 rounds=3:27:16777878:178:1:74,2:26:2097235:105:1:86,4:25:524309:87:1:86,3:23:32770:64:1:86,3:20:4097:64:1:42,2:17:513:63:0:17 grind=16
whir-pair regime=UD n=29 zk=1 vars=30 blind=12096 ood0=2 g_ood=0 final=8/129 k=48 rbr_sixteenths=4232 r0=5:31:536883008:368:0 rounds=3:29:33555188:273:0:0,3:26:4194399:273:0:0,3:23:524300:273:0:0,3:20:65538:273:0:0,3:17:8193:273:0:0,3:14:1025:273:0:0 grind=16
whir-pair regime=UD n=30 zk=1 vars=31 blind=12096 ood0=2 g_ood=0 final=8/129 k=49 rbr_sixteenths=4232 r0=5:32:1073753920:368:0 rounds=4:30:67109620:273:0:0,3:26:4194352:273:0:0,3:23:524294:273:0:0,3:20:65537:273:0:0,3:17:8193:273:0:0,3:14:1025:273:0:0 grind=16
-/
#guard_msgs in
#eval IO.println ("\n".intercalate (shippedPairs.map pairLine))

end Dsig.ConcreteSecurity.Whir
