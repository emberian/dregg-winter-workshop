import Dsig.ConcreteSecurity.Whir

/-!
# WHIR: the shipped schedules

The schedules the Rust code opens, for `n = 7..30` committed variables:

* `shippedRows`: the plan table `crates/dsig-whir/src/plans.rs` (`PLANS`), which
  `WhirParams::new(n, zk)` reads (`Schedule::shipped`): unique-decoding rows `shippedUD`
  (without zero knowledge `n = 7..13, 29, 30`, with it `n = 28..30`) and Johnson-linear rows
  `shippedJLPlans`. No row is in the Johnson regime of `BCIKS20_Thm1_5_Johnson`;
* `shippedJLRegime`: `WhirParams::with_regime(n, Regime::JohnsonLinear, true)`, opened by
  `dsig-ring-switch`;
* `shippedJLOptimized`: `Schedule::optimized(n, Regime::JohnsonLinear, 128.0, true)`, opened by
  `dsig-dark-coord`;
* `shippedPairs`: the pair table (`PAIR_PLANS`, `PairParams::shipped(n)`), opened by `dsig-piop`
  for equal-size batch and `psi` commitments with zero knowledge.

Each single row is `build regime n zk logDomain0 ood0 [(fold, queries, oodNext, eta), ...]` and
each pair `buildPair regime n zk logDomain0 ood0 (k0, t0, eta0) gOod [...]`; dimensions, domains
and blinding are derived. `check` and `pairCheck` are decided for every row by kernel reduction
(`decide +kernel`), and the theorems below instantiate the bounds of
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
  [("shipped", build .uniqueDecoding 7 false 8 0 [(5,637,0,0)]),
   ("shipped", build .uniqueDecoding 8 false 9 0 [(6,637,0,0)]),
   ("shipped", build .johnsonLinear 8 true 15 2 [(3,113,1,6),(2,79,0,1)]),
   ("shipped", build .uniqueDecoding 9 false 10 0 [(7,637,0,0)]),
   ("shipped", build .johnsonLinear 9 true 15 2 [(3,121,1,6),(2,83,0,2)]),
   ("shipped", build .uniqueDecoding 10 false 11 0 [(7,637,0,0)]),
   ("shipped", build .johnsonLinear 10 true 15 2 [(3,136,1,5),(2,90,0,1)]),
   ("shipped", build .uniqueDecoding 11 false 12 0 [(7,637,0,0)]),
   ("shipped", build .johnsonLinear 11 true 15 2 [(3,163,1,4),(3,101,0,1)]),
   ("shipped", build .uniqueDecoding 12 false 13 0 [(7,637,0,0)]),
   ("shipped", build .johnsonLinear 12 true 15 2 [(3,215,1,4),(3,119,0,1)]),
   ("shipped", build .uniqueDecoding 13 false 14 0 [(7,637,0,0)]),
   ("shipped", build .johnsonLinear 13 true 16 2 [(4,215,1,5),(2,97,0,5)]),
   ("shipped", build .johnsonLinear 14 false 15 1 [(4,534,1,3),(2,133,0,4)]),
   ("shipped", build .johnsonLinear 14 true 16 2 [(4,338,1,4),(3,116,0,4)]),
   ("shipped", build .johnsonLinear 15 false 16 1 [(4,535,1,4),(3,133,0,5)]),
   ("shipped", build .johnsonLinear 15 true 17 2 [(4,297,1,5),(4,111,0,5)]),
   ("shipped", build .johnsonLinear 16 false 17 1 [(5,535,1,4),(3,107,0,8)]),
   ("shipped", build .johnsonLinear 16 true 18 2 [(4,282,1,7),(3,109,1,10),(2,77,0,9)]),
   ("shipped", build .johnsonLinear 17 false 18 1 [(4,537,1,5),(3,133,1,8),(2,89,0,10)]),
   ("shipped", build .johnsonLinear 17 true 18 2 [(4,600,1,5),(3,137,1,8),(3,91,0,8)]),
   ("shipped", build .johnsonLinear 18 false 19 1 [(4,540,1,7),(3,134,1,10),(3,89,0,13)]),
   ("shipped", build .johnsonLinear 18 true 19 2 [(4,569,1,7),(3,135,1,10),(4,90,0,11)]),
   ("shipped", build .johnsonLinear 19 false 20 1 [(5,541,1,8),(3,107,1,16),(3,77,0,21)]),
   ("shipped", build .johnsonLinear 19 true 20 2 [(4,555,1,8),(3,135,1,13),(3,90,1,16),(2,67,0,16)]),
   ("shipped", build .johnsonLinear 20 false 21 1 [(5,544,1,10),(3,107,1,21),(4,77,0,26)]),
   ("shipped", build .johnsonLinear 20 true 21 2 [(4,551,1,10),(3,135,1,16),(3,90,1,20),(3,67,0,22)]),
   ("shipped", build .johnsonLinear 21 false 22 1 [(5,549,1,13),(4,108,1,26),(4,68,0,43)]),
   ("shipped", build .johnsonLinear 21 true 22 2 [(5,556,1,13),(3,108,1,26),(3,77,1,32),(3,60,0,39)]),
   ("shipped", build .johnsonLinear 22 false 23 1 [(5,554,1,16),(3,108,1,32),(3,77,1,43),(3,60,0,51)]),
   ("shipped", build .johnsonLinear 22 true 23 2 [(5,558,1,16),(3,108,1,32),(4,77,1,43),(3,54,0,72)]),
   ("shipped", build .johnsonLinear 23 false 24 1 [(5,562,1,21),(4,109,1,43),(3,68,1,74),(3,55,0,86)]),
   ("shipped", build .johnsonLinear 23 true 24 2 [(5,562,1,20),(4,109,1,43),(4,68,1,73),(3,50,0,125)]),
   ("shipped", build .johnsonLinear 24 false 25 1 [(5,570,1,26),(3,109,1,52),(4,78,1,74),(4,55,0,128)]),
   ("shipped", build .johnsonLinear 24 true 25 2 [(5,571,1,26),(4,109,1,52),(4,69,1,86),(4,51,0,167)]),
   ("shipped", build .johnsonLinear 25 false 26 1 [(5,581,1,32),(3,111,1,74),(3,79,1,86),(3,62,1,128),(3,51,0,171)]),
   ("shipped", build .johnsonLinear 25 true 26 2 [(5,581,1,32),(3,111,1,74),(3,79,1,86),(3,62,1,128),(4,51,0,167)]),
   ("shipped", build .johnsonLinear 26 false 27 1 [(5,600,1,43),(3,111,1,86),(3,80,1,128),(2,62,1,171),(2,56,1,171),(3,51,0,171)]),
   ("shipped", build .johnsonLinear 26 true 27 2 [(5,601,1,43),(3,111,1,86),(3,80,1,128),(2,62,1,171),(2,56,1,171),(4,51,0,167)]),
   ("shipped", build .johnsonLinear 27 false 28 1 [(5,617,1,52),(3,114,1,128),(2,81,1,171),(2,70,1,171),(2,62,1,171),(5,56,0,171)]),
   ("shipped", build .johnsonLinear 27 true 28 2 [(5,618,1,52),(3,114,1,128),(2,81,1,171),(2,70,1,171),(2,62,1,171),(6,56,0,167)]),
   ("shipped", build .johnsonLinear 28 false 29 1 [(4,662,1,74),(3,145,1,128),(2,96,1,171),(2,81,1,171),(2,70,1,171),(7,62,0,171)]),
   ("shipped", build .uniqueDecoding 28 true 29 2 [(5,637,0,0),(4,277,0,0),(4,266,0,0),(4,265,0,0),(4,265,0,0)]),
   ("shipped", build .uniqueDecoding 29 false 30 0 [(5,637,0,0),(4,277,0,0),(4,266,0,0),(4,265,0,0),(4,265,0,0)]),
   ("shipped", build .uniqueDecoding 29 true 30 2 [(6,637,0,0),(4,271,0,0),(4,266,0,0),(4,265,0,0),(4,265,0,0)]),
   ("shipped", build .uniqueDecoding 30 false 31 0 [(6,637,0,0),(4,271,0,0),(4,266,0,0),(4,265,0,0),(4,265,0,0)]),
   ("shipped", build .uniqueDecoding 30 true 31 2 [(5,637,0,0),(3,277,0,0),(4,268,0,0),(3,265,0,0),(4,265,0,0),(4,265,0,0)])]

/-- The unique-decoding rows of the plan table. -/
def shippedUD : List (String × Schedule) := shippedRows.filter fun p => p.2.regime == .uniqueDecoding

/-- The Johnson-linear rows of the plan table. -/
def shippedJLPlans : List (String × Schedule) := shippedRows.filter fun p => p.2.regime == .johnsonLinear

/-- `WhirParams::with_regime(n, JohnsonLinear, true)` (fold 4), which `dsig-ring-switch` opens, `n = 8..23`. -/
def shippedJLRegime : List (String × Schedule) :=
  [("regime", build .johnsonLinear 8 true 15 2 [(4,150,1,5),(2,82,0,5)]),
   ("regime", build .johnsonLinear 9 true 15 2 [(4,159,1,5),(2,84,0,1)]),
   ("regime", build .johnsonLinear 10 true 15 2 [(4,175,1,4),(2,88,0,1)]),
   ("regime", build .johnsonLinear 11 true 15 2 [(4,207,1,4),(3,96,0,1)]),
   ("regime", build .johnsonLinear 12 true 15 2 [(4,278,1,3),(4,108,0,4)]),
   ("regime", build .johnsonLinear 13 true 16 2 [(4,215,1,5),(4,98,0,1)]),
   ("regime", build .johnsonLinear 14 true 16 2 [(4,338,1,4),(4,116,1,4),(1,70,0,3)]),
   ("regime", build .johnsonLinear 15 true 17 2 [(4,297,1,5),(4,111,1,5),(2,69,0,9)]),
   ("regime", build .johnsonLinear 16 true 18 2 [(4,282,1,7),(4,109,1,9),(3,68,0,5)]),
   ("regime", build .johnsonLinear 17 true 18 2 [(4,600,1,5),(4,137,1,7),(4,78,0,3)]),
   ("regime", build .johnsonLinear 18 true 19 2 [(4,569,1,7),(4,135,1,10),(4,77,1,10),(1,54,0,11)]),
   ("regime", build .johnsonLinear 19 true 20 2 [(4,555,1,8),(4,135,1,13),(4,77,1,17),(2,54,0,24)]),
   ("regime", build .johnsonLinear 20 true 21 2 [(4,551,1,10),(4,135,1,16),(4,77,1,24),(3,54,0,31)]),
   ("regime", build .johnsonLinear 21 true 22 2 [(4,553,1,13),(4,135,1,20),(4,77,1,32),(4,54,0,37)]),
   ("regime", build .johnsonLinear 22 true 23 2 [(4,556,1,16),(4,135,1,26),(4,77,1,43),(4,54,1,66),(1,42,0,111)]),
   ("regime", build .johnsonLinear 23 true 24 2 [(4,563,1,21),(4,136,1,32),(4,78,1,51),(4,55,1,82),(2,43,0,153)])]

/-- `Schedule::optimized(n, JohnsonLinear, 128, true)`, which `dsig-dark-coord` opens, `n = 11..27`. -/
def shippedJLOptimized : List (String × Schedule) :=
  [("optimized", build .johnsonLinear 11 true 16 2 [(5,175,0,5)]),
   ("optimized", build .johnsonLinear 12 true 16 2 [(3,147,1,6),(2,95,0,5)]),
   ("optimized", build .johnsonLinear 13 true 17 2 [(4,148,1,8),(2,81,0,10)]),
   ("optimized", build .johnsonLinear 14 true 18 2 [(4,141,1,10),(3,79,0,15)]),
   ("optimized", build .johnsonLinear 15 true 19 2 [(5,141,1,12),(3,69,0,24)]),
   ("optimized", build .johnsonLinear 16 true 20 2 [(5,138,1,16),(4,68,0,29)]),
   ("optimized", build .johnsonLinear 17 true 21 2 [(5,136,1,20),(3,68,1,42),(2,54,0,50)]),
   ("optimized", build .johnsonLinear 18 true 22 2 [(5,136,1,26),(3,68,1,51),(3,55,0,70)]),
   ("optimized", build .johnsonLinear 19 true 23 2 [(5,136,1,32),(4,68,1,73),(3,50,0,125)]),
   ("optimized", build .johnsonLinear 20 true 24 2 [(5,137,1,43),(4,69,1,86),(4,51,0,169)]),
   ("optimized", build .johnsonLinear 21 true 24 2 [(5,182,1,32),(3,78,1,74),(3,61,1,86),(3,50,0,125)]),
   ("optimized", build .johnsonLinear 22 true 25 2 [(5,184,1,43),(3,79,1,86),(3,62,1,128),(4,51,0,167)]),
   ("optimized", build .johnsonLinear 23 true 26 2 [(5,186,1,52),(3,80,1,128),(2,62,1,171),(2,56,1,171),(4,51,0,167)]),
   ("optimized", build .johnsonLinear 24 true 27 2 [(5,189,1,74),(2,81,1,171),(2,70,1,171),(2,62,1,171),(2,56,1,171),(4,51,0,167)]),
   ("optimized", build .johnsonLinear 25 true 27 2 [(5,285,1,52),(3,94,1,128),(2,70,1,171),(2,62,1,171),(2,56,1,171),(4,51,0,167)]),
   ("optimized", build .johnsonLinear 26 true 28 2 [(5,294,1,74),(2,96,1,171),(2,81,1,171),(2,70,1,171),(2,62,1,171),(6,56,0,167)]),
   ("optimized", build .johnsonLinear 27 true 28 2 [(5,618,1,52),(3,114,1,128),(2,81,1,171),(2,70,1,171),(2,62,1,171),(6,56,0,167)])]

/-- Every Johnson-linear single schedule a crate opens. -/
def shippedJL : List (String × Schedule) := shippedJLPlans ++ shippedJLRegime ++ shippedJLOptimized

/-- The pair table, `PAIR_PLANS` (`PairParams::shipped(n)`, zero knowledge): `dsig-piop`'s hiding
openings of equal-size batch and `psi` commitments, `n = 8..30`. -/
def shippedPairs : List PairSchedule :=
  [buildPair .johnsonLinear 8 true 15 2 (3,113,7) 1 [(3,93,0,1)],
   buildPair .johnsonLinear 9 true 15 2 (3,122,7) 1 [(3,99,0,5)],
   buildPair .johnsonLinear 10 true 15 2 (3,137,6) 1 [(3,109,0,2)],
   buildPair .johnsonLinear 11 true 15 2 (3,165,6) 1 [(2,125,1,3),(2,101,0,2)],
   buildPair .johnsonLinear 12 true 15 2 (3,216,5) 1 [(2,153,1,4),(2,119,0,1)],
   buildPair .johnsonLinear 13 true 16 2 (4,217,6) 1 [(3,119,0,5)],
   buildPair .johnsonLinear 14 true 16 2 (3,298,5) 1 [(3,190,1,4),(2,111,0,2)],
   buildPair .johnsonLinear 15 true 17 2 (4,298,6) 1 [(3,140,1,6),(2,92,0,4)],
   buildPair .johnsonLinear 16 true 18 2 (4,283,8) 1 [(3,137,1,8),(3,91,0,7)],
   buildPair .johnsonLinear 17 true 18 2 (4,606,7) 1 [(3,184,1,6),(4,109,0,7)],
   buildPair .johnsonLinear 18 true 19 2 (4,573,8) 1 [(3,181,1,8),(3,108,1,9),(2,77,0,11)],
   buildPair .johnsonLinear 19 true 20 2 (4,561,10) 1 [(3,180,1,10),(3,108,1,13),(3,77,0,13)],
   buildPair .johnsonLinear 20 true 21 2 (4,558,13) 1 [(3,180,1,13),(3,107,1,16),(4,77,0,16)],
   buildPair .johnsonLinear 21 true 22 2 (4,560,16) 1 [(3,180,1,16),(3,108,1,20),(3,77,1,25),(2,60,0,30)],
   buildPair .johnsonLinear 22 true 23 2 (4,564,20) 1 [(3,180,1,20),(3,108,1,26),(3,77,1,32),(3,60,0,40)],
   buildPair .johnsonLinear 23 true 24 2 (4,574,26) 1 [(3,181,1,26),(3,108,1,32),(4,77,1,43),(3,54,0,70)],
   buildPair .johnsonLinear 24 true 25 2 (4,583,32) 1 [(3,182,1,32),(4,109,1,43),(3,68,1,73),(4,55,0,82)],
   buildPair .johnsonLinear 25 true 26 2 (4,603,43) 1 [(3,184,1,43),(3,109,1,52),(3,78,1,74),(2,61,1,86),(4,55,0,82)],
   buildPair .johnsonLinear 26 true 27 2 (4,620,52) 1 [(3,186,1,52),(3,111,1,74),(2,79,1,86),(2,69,1,86),(2,61,1,86),(4,55,0,82)],
   buildPair .johnsonLinear 27 true 28 2 (4,665,74) 1 [(3,189,1,74),(2,111,1,86),(2,92,1,86),(2,79,1,86),(2,69,1,86),(6,61,0,82)],
   buildPair .uniqueDecoding 28 true 29 2 (5,640,0) 0 [(3,290,0,0),(3,271,0,0),(3,266,0,0),(4,265,0,0),(4,265,0,0)],
   buildPair .uniqueDecoding 29 true 30 2 (5,640,0) 0 [(3,290,0,0),(3,271,0,0),(4,266,0,0),(4,265,0,0),(4,265,0,0)],
   buildPair .uniqueDecoding 30 true 31 2 (5,640,0) 0 [(3,290,0,0),(4,271,0,0),(4,266,0,0),(4,265,0,0),(4,265,0,0)]]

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

/-- `U.rom` at `2^64` classical queries is at most `2^-200` at every unique-decoding schedule, for
    every `U` meeting the hypotheses (not yet tied to the compiled argument). -/
theorem shippedUD_rom (U : Unmodelled) (hP : BCIKS20_Thm1_4_UniqueDecoding U) (hW : ACFY24_Thm5_2_RbrTerms U)
    (hG : ProofOfWork_RbrTerms_AsAnalysed U)
    (hR : RomEnvelope_AsStated U) : ∀ p ∈ shippedUD, U.rom p.2 logQueryBudget ≤ Frac.twoNeg 200 := by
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
    ∀ p ∈ shippedJL, U.rom p.2 logQueryBudget ≤ Frac.twoNeg 200 := by
  intro p hp
  obtain ⟨hr, hc⟩ := of_allChecked shippedJL_checked p hp
  exact rom_le U hW hG hR p.2 (hr ▸ radOk_johnsonLinear hP) hc


/-! ## Pair openings -/

theorem shippedPairs_checked : shippedPairs.all pairCheck = true := by decide +kernel

/-- The unique-decoding pairs (`n = 28..30`) and the Johnson-linear pairs (`n = 8..27`); together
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

/-- Every shipped pair with one query fewer in round 0 or in any round of `G` fails `pairCheck`. -/
theorem shippedPairs_one_fewer_query_fails :
    shippedPairs.all (fun p => (List.range (p.g.length + 1)).all fun i => !pairCheck (p.fewerQueries i))
      = true := by decide +kernel

/-- The budget is not enough for 129 bits: the envelope at the budget exceeds `2^-129`. -/
theorem shipped_envelope_fails_at_129_bits :
    (shippedUD ++ shippedJL).all (fun p =>
      !decide (qromEnvelope logQueryBudget (challengeRounds p.2) (budget (kBound p.2)) ≤ Frac.twoNeg (targetBits + 1)))
      = true := by decide +kernel

/-- Every Johnson-linear pair's rounds of `G`, analysed at `eta` index one lower, fail the pair's
term check, except round 2 of `G` at `n = 12`, which keeps slack (stated below). -/
theorem shippedPairsJL_smaller_eta_fails :
    (shippedPairsJL.filter (·.numVars != 12)).all pairEtaTight = true := by decide +kernel

theorem shippedPairsJL_n12_eta_slack :
    (shippedPairsJL.filter (·.numVars == 12)).all (fun p =>
      !pairTermsOk (p.smallerEta 1) && pairTermsOk (p.smallerEta 2)) = true := by decide +kernel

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

/-! ## Descriptor lines -/

/--
info: whir regime=UD plan=shipped n=7 zk=0 vars=7 blind=0 mask=0 ood0=0 final=2/4 k=8 rbr_sixteenths=4230 rounds=5:8:128:637:0:0
whir regime=UD plan=shipped n=8 zk=0 vars=8 blind=0 mask=0 ood0=0 final=2/4 k=9 rbr_sixteenths=4230 rounds=6:9:256:637:0:0
whir regime=JL plan=shipped n=8 zk=1 vars=11 blind=984 mask=155 ood0=2 final=6/39 k=13 rbr_sixteenths=4232 rounds=3:15:1240:113:1:6,2:14:155:79:0:1
whir regime=UD plan=shipped n=9 zk=0 vars=9 blind=0 mask=0 ood0=0 final=2/4 k=10 rbr_sixteenths=4230 rounds=7:10:512:637:0:0
whir regime=JL plan=shipped n=9 zk=1 vars=11 blind=1048 mask=195 ood0=2 final=6/49 k=13 rbr_sixteenths=4234 rounds=3:15:1560:121:1:6,2:14:195:83:0:2
whir regime=UD plan=shipped n=10 zk=0 vars=10 blind=0 mask=0 ood0=0 final=3/8 k=10 rbr_sixteenths=4230 rounds=7:11:1024:637:0:0
whir regime=JL plan=shipped n=10 zk=1 vars=12 blind=1168 mask=274 ood0=2 final=7/69 k=13 rbr_sixteenths=4230 rounds=3:15:2192:136:1:5,2:14:274:90:0:1
whir regime=UD plan=shipped n=11 zk=0 vars=11 blind=0 mask=0 ood0=0 final=4/16 k=10 rbr_sixteenths=4230 rounds=7:12:2048:637:0:0
whir regime=JL plan=shipped n=11 zk=1 vars=12 blind=1384 mask=429 ood0=2 final=6/54 k=14 rbr_sixteenths=4230 rounds=3:15:3432:163:1:4,3:14:429:101:0:1
whir regime=UD plan=shipped n=12 zk=0 vars=12 blind=0 mask=0 ood0=0 final=5/32 k=10 rbr_sixteenths=4230 rounds=7:13:4096:637:0:0
whir regime=JL plan=shipped n=12 zk=1 vars=13 blind=1800 mask=737 ood0=2 final=7/93 k=14 rbr_sixteenths=4236 rounds=3:15:5896:215:1:4,3:14:737:119:0:1
whir regime=UD plan=shipped n=13 zk=0 vars=13 blind=0 mask=0 ood0=0 final=6/64 k=10 rbr_sixteenths=4230 rounds=7:14:8192:637:0:0
whir regime=JL plan=shipped n=13 zk=1 vars=14 blind=3600 mask=737 ood0=2 final=8/185 k=14 rbr_sixteenths=4231 rounds=4:16:11792:215:1:5,2:15:737:97:0:5
whir regime=JL plan=shipped n=14 zk=0 vars=14 blind=0 mask=0 ood0=1 final=8/256 k=13 rbr_sixteenths=4235 rounds=4:15:16384:534:1:3,2:14:1024:133:0:4
whir regime=JL plan=shipped n=14 zk=1 vars=15 blind=5568 mask=1372 ood0=2 final=8/172 k=15 rbr_sixteenths=4232 rounds=4:16:21952:338:1:4,3:15:1372:116:0:4
whir regime=JL plan=shipped n=15 zk=0 vars=15 blind=0 mask=0 ood0=1 final=8/256 k=14 rbr_sixteenths=4231 rounds=4:16:32768:535:1:4,3:15:2048:133:0:5
whir regime=JL plan=shipped n=15 zk=1 vars=16 blind=4912 mask=2355 ood0=2 final=8/148 k=16 rbr_sixteenths=4234 rounds=4:17:37680:297:1:5,4:16:2355:111:0:5
whir regime=JL plan=shipped n=16 zk=0 vars=16 blind=0 mask=0 ood0=1 final=8/256 k=15 rbr_sixteenths=4231 rounds=5:17:65536:535:1:4,3:16:2048:107:0:8
whir regime=JL plan=shipped n=16 zk=1 vars=17 blind=4672 mask=4388 ood0=2 final=8/138 k=20 rbr_sixteenths=4229 rounds=4:18:70208:282:1:7,3:17:4388:109:1:10,2:16:549:77:0:9
whir regime=JL plan=shipped n=17 zk=0 vars=17 blind=0 mask=0 ood0=1 final=8/256 k=19 rbr_sixteenths=4231 rounds=4:18:131072:537:1:5,3:17:8192:133:1:8,2:16:1024:89:0:10
whir regime=JL plan=shipped n=17 zk=1 vars=18 blind=9760 mask=8802 ood0=2 final=8/138 k=21 rbr_sixteenths=4231 rounds=4:18:140832:600:1:5,3:17:8802:137:1:8,3:16:1101:91:0:8
whir regime=JL plan=shipped n=18 zk=0 vars=18 blind=0 mask=0 ood0=1 final=8/256 k=20 rbr_sixteenths=4230 rounds=4:19:262144:540:1:7,3:18:16384:134:1:10,3:17:2048:89:0:13
whir regime=JL plan=shipped n=18 zk=1 vars=19 blind=9264 mask=16963 ood0=2 final=8/133 k=22 rbr_sixteenths=4232 rounds=4:19:271408:569:1:7,3:18:16963:135:1:10,4:17:2121:90:0:11
whir regime=JL plan=shipped n=19 zk=0 vars=19 blind=0 mask=0 ood0=1 final=8/256 k=21 rbr_sixteenths=4230 rounds=5:20:524288:541:1:8,3:19:16384:107:1:16,3:18:2048:77:0:21
whir regime=JL plan=shipped n=19 zk=1 vars=20 blind=9040 mask=33333 ood0=2 final=8/131 k=26 rbr_sixteenths=4229 rounds=4:20:533328:555:1:8,3:19:33333:135:1:13,3:18:4167:90:1:16,2:17:521:67:0:16
whir regime=JL plan=shipped n=20 zk=0 vars=20 blind=0 mask=0 ood0=1 final=8/256 k=22 rbr_sixteenths=4229 rounds=5:21:1048576:544:1:10,3:20:32768:107:1:21,4:19:4096:77:0:26
whir regime=JL plan=shipped n=20 zk=1 vars=21 blind=8976 mask=66097 ood0=2 final=8/130 k=27 rbr_sixteenths=4229 rounds=4:21:1057552:551:1:10,3:20:66097:135:1:16,3:19:8263:90:1:20,3:18:1033:67:0:22
whir regime=JL plan=shipped n=21 zk=0 vars=21 blind=0 mask=0 ood0=1 final=8/256 k=23 rbr_sixteenths=4231 rounds=5:22:2097152:549:1:13,4:21:65536:108:1:26,4:20:4096:68:0:43
whir regime=JL plan=shipped n=21 zk=1 vars=22 blind=18112 mask=66102 ood0=2 final=8/130 k=28 rbr_sixteenths=4230 rounds=5:22:2115264:556:1:13,3:21:66102:108:1:26,3:20:8263:77:1:32,3:19:1033:60:0:39
whir regime=JL plan=shipped n=22 zk=0 vars=22 blind=0 mask=0 ood0=1 final=8/256 k=27 rbr_sixteenths=4229 rounds=5:23:4194304:554:1:16,3:22:131072:108:1:32,3:21:16384:77:1:43,3:20:2048:60:0:51
whir regime=JL plan=shipped n=22 zk=1 vars=23 blind=18176 mask=131640 ood0=2 final=8/129 k=29 rbr_sixteenths=4230 rounds=5:23:4212480:558:1:16,3:22:131640:108:1:32,4:21:16455:77:1:43,3:20:1029:54:0:72
whir regime=JL plan=shipped n=23 zk=0 vars=23 blind=0 mask=0 ood0=1 final=8/256 k=28 rbr_sixteenths=4230 rounds=5:24:8388608:562:1:21,4:23:262144:109:1:43,3:22:16384:68:1:74,3:21:2048:55:0:86
whir regime=JL plan=shipped n=23 zk=1 vars=24 blind=18304 mask=262716 ood0=2 final=8/129 k=30 rbr_sixteenths=4229 rounds=5:24:8406912:562:1:20,4:23:262716:109:1:43,4:22:16420:68:1:73,3:21:1027:50:0:125
whir regime=JL plan=shipped n=24 zk=0 vars=24 blind=0 mask=0 ood0=1 final=8/256 k=29 rbr_sixteenths=4229 rounds=5:25:16777216:570:1:26,3:24:524288:109:1:52,4:23:65536:78:1:74,4:22:4096:55:0:128
whir regime=JL plan=shipped n=24 zk=1 vars=25 blind=18592 mask=524869 ood0=2 final=8/129 k=31 rbr_sixteenths=4229 rounds=5:25:16795808:571:1:26,4:24:524869:109:1:52,4:23:32805:69:1:86,4:22:2051:51:0:167
whir regime=JL plan=shipped n=25 zk=0 vars=25 blind=0 mask=0 ood0=1 final=8/256 k=33 rbr_sixteenths=4230 rounds=5:26:33554432:581:1:32,3:25:1048576:111:1:74,3:24:131072:79:1:86,3:23:16384:62:1:128,3:22:2048:51:0:171
whir regime=JL plan=shipped n=25 zk=1 vars=26 blind=18912 mask=1049167 ood0=2 final=8/129 k=35 rbr_sixteenths=4230 rounds=5:26:33573344:581:1:32,3:25:1049167:111:1:74,3:24:131146:79:1:86,3:23:16394:62:1:128,4:22:2050:51:0:167
whir regime=JL plan=shipped n=26 zk=0 vars=26 blind=0 mask=0 ood0=1 final=8/256 k=37 rbr_sixteenths=4230 rounds=5:27:67108864:600:1:43,3:26:2097152:111:1:86,3:25:262144:80:1:128,2:24:32768:62:1:171,2:23:8192:56:1:171,3:22:2048:51:0:171
whir regime=JL plan=shipped n=26 zk=1 vars=27 blind=19552 mask=2097763 ood0=2 final=8/129 k=39 rbr_sixteenths=4230 rounds=5:27:67128416:601:1:43,3:26:2097763:111:1:86,3:25:262221:80:1:128,2:24:32778:62:1:171,2:23:8195:56:1:171,4:22:2049:51:0:167
whir regime=JL plan=shipped n=27 zk=0 vars=27 blind=0 mask=0 ood0=1 final=8/256 k=38 rbr_sixteenths=4229 rounds=5:28:134217728:617:1:52,3:27:4194304:114:1:128,2:26:524288:81:1:171,2:25:131072:70:1:171,2:24:32768:62:1:171,5:23:8192:56:0:171
whir regime=JL plan=shipped n=27 zk=1 vars=28 blind=20096 mask=4194932 ood0=2 final=8/129 k=40 rbr_sixteenths=4229 rounds=5:28:134237824:618:1:52,3:27:4194932:114:1:128,2:26:524367:81:1:171,2:25:131092:70:1:171,2:24:32773:62:1:171,6:23:8194:56:0:167
whir regime=JL plan=shipped n=28 zk=0 vars=28 blind=0 mask=0 ood0=1 final=8/256 k=39 rbr_sixteenths=4229 rounds=4:29:268435456:662:1:74,3:28:16777216:145:1:128,2:27:2097152:96:1:171,2:26:524288:81:1:171,2:25:131072:70:1:171,7:24:32768:62:0:171
whir regime=UD plan=shipped n=28 zk=1 vars=29 blind=20704 mask=8389255 ood0=2 final=8/129 k=34 rbr_sixteenths=4229 rounds=5:29:268456160:637:0:0,4:28:8389255:277:0:0,4:27:524329:266:0:0,4:26:32771:265:0:0,4:25:2049:265:0:0
whir regime=UD plan=shipped n=29 zk=0 vars=29 blind=0 mask=0 ood0=0 final=8/256 k=32 rbr_sixteenths=4230 rounds=5:30:536870912:637:0:0,4:29:16777216:277:0:0,4:28:1048576:266:0:0,4:27:65536:265:0:0,4:26:4096:265:0:0
whir regime=UD plan=shipped n=29 zk=1 vars=30 blind=41408 mask=8389255 ood0=2 final=8/129 k=35 rbr_sixteenths=4229 rounds=6:30:536912320:637:0:0,4:29:8389255:271:0:0,4:28:524329:266:0:0,4:27:32771:265:0:0,4:26:2049:265:0:0
whir regime=UD plan=shipped n=30 zk=0 vars=30 blind=0 mask=0 ood0=0 final=8/256 k=33 rbr_sixteenths=4230 rounds=6:31:1073741824:637:0:0,4:30:16777216:271:0:0,4:29:1048576:266:0:0,4:28:65536:265:0:0,4:27:4096:265:0:0
whir regime=UD plan=shipped n=30 zk=1 vars=31 blind=20704 mask=33555079 ood0=2 final=8/129 k=38 rbr_sixteenths=4229 rounds=5:31:1073762528:637:0:0,3:30:33555079:277:0:0,4:29:4194385:268:0:0,3:28:262150:265:0:0,4:27:32769:265:0:0,4:26:2049:265:0:0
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
whir regime=JL plan=optimized n=11 zk=1 vars=13 blind=5920 mask=249 ood0=2 final=8/249 k=10 rbr_sixteenths=4231 rounds=5:16:7968:175:0:5
whir regime=JL plan=optimized n=12 zk=1 vars=13 blind=1256 mask=669 ood0=2 final=8/168 k=13 rbr_sixteenths=4230 rounds=3:16:5352:147:1:6,2:15:669:95:0:5
whir regime=JL plan=optimized n=13 zk=1 vars=14 blind=2528 mask=670 ood0=2 final=8/168 k=14 rbr_sixteenths=4234 rounds=4:17:10720:148:1:8,2:16:670:81:0:10
whir regime=JL plan=optimized n=14 zk=1 vars=15 blind=2416 mask=1175 ood0=2 final=8/147 k=15 rbr_sixteenths=4232 rounds=4:18:18800:141:1:10,3:17:1175:79:0:15
whir regime=JL plan=optimized n=15 zk=1 vars=16 blind=4832 mask=1175 ood0=2 final=8/147 k=16 rbr_sixteenths=4230 rounds=5:19:37600:141:1:12,3:18:1175:69:0:24
whir regime=JL plan=optimized n=16 zk=1 vars=17 blind=4736 mask=2196 ood0=2 final=8/138 k=17 rbr_sixteenths=4231 rounds=5:20:70272:138:1:16,4:19:2196:68:0:29
whir regime=JL plan=optimized n=17 zk=1 vars=18 blind=4672 mask=4242 ood0=2 final=8/133 k=21 rbr_sixteenths=4230 rounds=5:21:135744:136:1:20,3:20:4242:68:1:42,2:19:531:54:0:50
whir regime=JL plan=optimized n=18 zk=1 vars=19 blind=4672 mask=8338 ood0=2 final=8/131 k=22 rbr_sixteenths=4230 rounds=5:22:266816:136:1:26,3:21:8338:68:1:51,3:20:1043:55:0:70
whir regime=JL plan=optimized n=19 zk=1 vars=20 blind=4672 mask=16530 ood0=2 final=8/130 k=23 rbr_sixteenths=4230 rounds=5:23:528960:136:1:32,4:22:16530:68:1:73,3:21:1034:50:0:125
whir regime=JL plan=optimized n=20 zk=1 vars=21 blind=4704 mask=32915 ood0=2 final=8/129 k=24 rbr_sixteenths=4230 rounds=5:24:1053280:137:1:43,4:23:32915:69:1:86,4:22:2058:51:0:169
whir regime=JL plan=optimized n=21 zk=1 vars=22 blind=6144 mask=65728 ood0=2 final=8/129 k=28 rbr_sixteenths=4230 rounds=5:24:2103296:182:1:32,3:23:65728:78:1:74,3:22:8216:61:1:86,3:21:1027:50:0:125
whir regime=JL plan=optimized n=22 zk=1 vars=23 blind=6208 mask=131266 ood0=2 final=8/129 k=29 rbr_sixteenths=4230 rounds=5:25:4200512:184:1:43,3:24:131266:79:1:86,3:23:16409:62:1:128,4:22:2052:51:0:167
whir regime=JL plan=optimized n=23 zk=1 vars=24 blind=6272 mask=262340 ood0=2 final=8/129 k=33 rbr_sixteenths=4229 rounds=5:26:8394880:186:1:52,3:25:262340:80:1:128,2:24:32793:62:1:171,2:23:8199:56:1:171,4:22:2050:51:0:167
whir regime=JL plan=optimized n=24 zk=1 vars=25 blind=6368 mask=524487 ood0=2 final=8/129 k=37 rbr_sixteenths=4230 rounds=5:27:16783584:189:1:74,2:26:524487:81:1:171,2:25:131122:70:1:171,2:24:32781:62:1:171,2:23:8196:56:1:171,4:22:2049:51:0:167
whir regime=JL plan=optimized n=25 zk=1 vars=26 blind=9440 mask=1048871 ood0=2 final=8/129 k=38 rbr_sixteenths=4229 rounds=5:27:33563872:285:1:52,3:26:1048871:94:1:128,2:25:131109:70:1:171,2:24:32778:62:1:171,2:23:8195:56:1:171,4:22:2049:51:0:167
whir regime=JL plan=optimized n=26 zk=1 vars=27 blind=9728 mask=2097456 ood0=2 final=8/129 k=39 rbr_sixteenths=4229 rounds=5:28:67118592:294:1:74,2:27:2097456:96:1:171,2:26:524364:81:1:171,2:25:131091:70:1:171,2:24:32773:62:1:171,6:23:8194:56:0:167
whir regime=JL plan=optimized n=27 zk=1 vars=28 blind=20096 mask=4194932 ood0=2 final=8/129 k=40 rbr_sixteenths=4229 rounds=5:28:134237824:618:1:52,3:27:4194932:114:1:128,2:26:524367:81:1:171,2:25:131092:70:1:171,2:24:32773:62:1:171,6:23:8194:56:0:167
-/
#guard_msgs in
#eval IO.println ("\n".intercalate ((shippedRows ++ shippedJLRegime ++ shippedJLOptimized).map fun p => line p.1 p.2))

/--
info: whir-pair regime=JL n=8 zk=1 vars=11 blind=984 ood0=2 g_ood=1 final=6/39 k=20 rbr_sixteenths=4231 r0=3:15:1240:113:7 rounds=3:14:310:93:0:1
whir-pair regime=JL n=9 zk=1 vars=11 blind=1056 ood0=2 g_ood=1 final=6/49 k=20 rbr_sixteenths=4240 r0=3:15:1568:122:7 rounds=3:14:392:99:0:5
whir-pair regime=JL n=10 zk=1 vars=12 blind=1176 ood0=2 g_ood=1 final=7/69 k=20 rbr_sixteenths=4230 r0=3:15:2200:137:6 rounds=3:14:550:109:0:2
whir-pair regime=JL n=11 zk=1 vars=12 blind=1400 ood0=2 g_ood=1 final=6/54 k=24 rbr_sixteenths=4233 r0=3:15:3448:165:6 rounds=2:14:862:125:1:3,2:13:216:101:0:2
whir-pair regime=JL n=12 zk=1 vars=13 blind=1808 ood0=2 g_ood=1 final=7/93 k=24 rbr_sixteenths=4232 r0=3:15:5904:216:5 rounds=2:14:1476:153:1:4,2:13:369:119:0:1
whir-pair regime=JL n=13 zk=1 vars=14 blind=3632 ood0=2 g_ood=1 final=8/185 k=22 rbr_sixteenths=4236 r0=4:16:11824:217:6 rounds=3:15:1478:119:0:5
whir-pair regime=JL n=14 zk=1 vars=15 blind=2464 ood0=2 g_ood=1 final=8/148 k=25 rbr_sixteenths=4235 r0=3:16:18848:298:5 rounds=3:15:4712:190:1:4,2:14:589:111:0:2
whir-pair regime=JL n=15 zk=1 vars=16 blind=4928 ood0=2 g_ood=1 final=8/148 k=27 rbr_sixteenths=4229 r0=4:17:37696:298:6 rounds=3:16:4712:140:1:6,2:15:589:92:0:4
whir-pair regime=JL n=16 zk=1 vars=17 blind=4688 ood0=2 g_ood=1 final=8/138 k=28 rbr_sixteenths=4234 r0=4:18:70224:283:8 rounds=3:17:8778:137:1:8,3:16:1098:91:0:7
whir-pair regime=JL n=17 zk=1 vars=18 blind=9856 ood0=2 g_ood=1 final=8/138 k=29 rbr_sixteenths=4229 r0=4:18:140928:606:7 rounds=3:17:17616:184:1:6,4:16:2202:109:0:7
whir-pair regime=JL n=18 zk=1 vars=19 blind=9328 ood0=2 g_ood=1 final=8/133 k=33 rbr_sixteenths=4230 r0=4:19:271472:573:8 rounds=3:18:33934:181:1:8,3:17:4242:108:1:9,2:16:531:77:0:11
whir-pair regime=JL n=19 zk=1 vars=20 blind=9136 ood0=2 g_ood=1 final=8/131 k=34 rbr_sixteenths=4230 r0=4:20:533424:561:10 rounds=3:19:66678:180:1:10,3:18:8335:108:1:13,3:17:1042:77:0:13
whir-pair regime=JL n=20 zk=1 vars=21 blind=9088 ood0=2 g_ood=1 final=8/130 k=35 rbr_sixteenths=4229 r0=4:21:1057664:558:13 rounds=3:20:132208:180:1:13,3:19:16526:107:1:16,4:18:2066:77:0:16
whir-pair regime=JL n=21 zk=1 vars=22 blind=9120 ood0=2 g_ood=1 final=8/129 k=39 rbr_sixteenths=4229 r0=4:22:2106272:560:16 rounds=3:21:263284:180:1:16,3:20:32911:108:1:20,3:19:4114:77:1:25,2:18:515:60:0:30
whir-pair regime=JL n=22 zk=1 vars=23 blind=9184 ood0=2 g_ood=1 final=8/129 k=40 rbr_sixteenths=4229 r0=4:23:4203488:564:20 rounds=3:22:525436:180:1:20,3:21:65680:108:1:26,3:20:8210:77:1:32,3:19:1027:60:0:40
whir-pair regime=JL n=23 zk=1 vars=24 blind=9344 ood0=2 g_ood=1 final=8/129 k=41 rbr_sixteenths=4230 r0=4:24:8397952:574:26 rounds=3:23:1049744:181:1:26,3:22:131218:108:1:32,4:21:16403:77:1:43,3:20:1026:54:0:70
whir-pair regime=JL n=24 zk=1 vars=25 blind=9488 ood0=2 g_ood=1 final=8/129 k=42 rbr_sixteenths=4230 r0=4:25:16786704:583:32 rounds=3:24:2098338:182:1:32,4:23:262293:109:1:43,3:22:16394:68:1:73,4:21:2050:55:0:82
whir-pair regime=JL n=25 zk=1 vars=26 blind=9808 ood0=2 g_ood=1 final=8/129 k=46 rbr_sixteenths=4229 r0=4:26:33564240:603:43 rounds=3:25:4195530:184:1:43,3:24:524442:109:1:52,3:23:65556:78:1:74,2:22:8195:61:1:86,4:21:2049:55:0:82
whir-pair regime=JL n=26 zk=1 vars=27 blind=10080 ood0=2 g_ood=1 final=8/129 k=50 rbr_sixteenths=4229 r0=4:27:67118944:620:52 rounds=3:26:8389868:186:1:52,3:25:1048734:111:1:74,2:24:131092:79:1:86,2:23:32773:69:1:86,2:22:8194:61:1:86,4:21:2049:55:0:82
whir-pair regime=JL n=27 zk=1 vars=28 blind=10800 ood0=2 g_ood=1 final=8/129 k=51 rbr_sixteenths=4230 r0=4:28:134228528:665:74 rounds=3:27:16778566:189:1:74,2:26:2097321:111:1:86,2:25:524331:92:1:86,2:24:131083:79:1:86,2:23:32771:69:1:86,6:22:8193:61:0:82
whir-pair regime=UD n=28 zk=1 vars=29 blind=20800 ood0=2 g_ood=0 final=8/129 k=45 rbr_sixteenths=4232 r0=5:29:268456256:640:0 rounds=3:28:16778516:290:0:0,3:27:2097315:271:0:0,3:26:262165:266:0:0,4:25:32771:265:0:0,4:24:2049:265:0:0
whir-pair regime=UD n=29 zk=1 vars=30 blind=20800 ood0=2 g_ood=0 final=8/129 k=46 rbr_sixteenths=4232 r0=5:30:536891712:640:0 rounds=3:29:33555732:290:0:0,3:28:4194467:271:0:0,4:27:524309:266:0:0,4:26:32770:265:0:0,4:25:2049:265:0:0
whir-pair regime=UD n=30 zk=1 vars=31 blind=20800 ood0=2 g_ood=0 final=8/129 k=47 rbr_sixteenths=4233 r0=5:31:1073762624:640:0 rounds=3:30:67110164:290:0:0,4:29:8388771:271:0:0,4:28:524299:266:0:0,4:27:32769:265:0:0,4:26:2049:265:0:0
-/
#guard_msgs in
#eval IO.println ("\n".intercalate (shippedPairs.map pairLine))

end Dsig.ConcreteSecurity.Whir
