import Dsig.ConcreteSecurity.Whir
import Dsig.Tooth

/-!
# WHIR: the shipped schedules

The schedules the Rust code constructs, for `n = 7..30` committed variables:

* `shippedUD`, `shippedJ`: `WhirParams::new(n, zk)`, the default everywhere, which takes the
  cheaper of the unique-decoding and Johnson schedules;
* `shippedJLRegime`: `WhirParams::with_regime(n, Regime::JohnsonLinear, true)`, used by
  `dsig-ring-switch`;
* `shippedJLOptimized`: `Schedule::optimized(n, Regime::JohnsonLinear, 128.0, true)`, used by
  `dsig-dark-coord`.

Each table row is `build regime n zk logDomain0 ood0 [(fold, queries, oodNext, eta), ...]`; the
dimensions, domains and blinding are derived by `build`. `check` is decided for every row by
kernel reduction (`decide +kernel`), and the theorems below instantiate the bounds of
`Dsig.ConcreteSecurity.Whir` for every row.

The descriptor lines pinned at the end are recomputed from the calculator by
`crates/dsig-whir/tests/lean_concrete_security.rs`. Besides the protocol data a line carries
`rbr_sixteenths`, the round-by-round level `-log2` of the largest term in sixteenths of a bit,
rounded down: here from the exact terms, there from the calculator's `f64` bits. `n` outside
`7..30` and other targets or fold factors are not covered.
-/

namespace Dsig.ConcreteSecurity.Whir

open Dsig.ConcreteSecurity

/-- `WhirParams::new(n, zk)` (`Schedule::cheapest_proven`, fold 4, 128 bits) where it selects unique decoding: `n = 7..30` without zero knowledge except `n = 11`, and `n = 8..30` with it. -/
def shippedUD : List (String × Schedule) :=
  [("default", build .uniqueDecoding 7 false 8 0 [(1,637,0,0)]),
   ("default", build .uniqueDecoding 8 false 9 0 [(2,637,0,0)]),
   ("default", build .uniqueDecoding 8 true 15 2 [(4,350,0,0),(3,274,0,0)]),
   ("default", build .uniqueDecoding 9 false 10 0 [(3,637,0,0)]),
   ("default", build .uniqueDecoding 9 true 15 2 [(4,356,0,0),(3,274,0,0)]),
   ("default", build .uniqueDecoding 10 false 11 0 [(4,637,0,0)]),
   ("default", build .uniqueDecoding 10 true 15 2 [(4,369,0,0),(3,276,0,0)]),
   ("default", build .uniqueDecoding 11 true 15 2 [(4,398,0,0),(4,278,0,0)]),
   ("default", build .uniqueDecoding 12 false 13 0 [(4,637,0,0),(2,290,0,0)]),
   ("default", build .uniqueDecoding 12 true 15 2 [(4,479,0,0),(4,283,0,0)]),
   ("default", build .uniqueDecoding 13 false 14 0 [(4,637,0,0),(3,290,0,0)]),
   ("default", build .uniqueDecoding 13 true 16 2 [(4,370,0,0),(4,276,0,0)]),
   ("default", build .uniqueDecoding 14 false 15 0 [(4,637,0,0),(4,290,0,0)]),
   ("default", build .uniqueDecoding 14 true 16 2 [(4,486,0,0),(4,283,0,0),(1,267,0,0)]),
   ("default", build .uniqueDecoding 15 false 16 0 [(4,637,0,0),(4,290,0,0),(1,268,0,0)]),
   ("default", build .uniqueDecoding 15 true 17 2 [(4,428,0,0),(4,280,0,0),(2,267,0,0)]),
   ("default", build .uniqueDecoding 16 false 17 0 [(4,637,0,0),(4,290,0,0),(2,268,0,0)]),
   ("default", build .uniqueDecoding 16 true 18 2 [(4,408,0,0),(4,278,0,0),(3,267,0,0)]),
   ("default", build .uniqueDecoding 17 false 18 0 [(4,637,0,0),(4,290,0,0),(3,268,0,0)]),
   ("default", build .uniqueDecoding 17 true 18 2 [(4,708,0,0),(4,293,0,0),(4,268,0,0)]),
   ("default", build .uniqueDecoding 18 false 19 0 [(4,637,0,0),(4,290,0,0),(4,268,0,0)]),
   ("default", build .uniqueDecoding 18 true 19 2 [(4,669,0,0),(4,291,0,0),(4,268,0,0),(1,265,0,0)]),
   ("default", build .uniqueDecoding 19 false 20 0 [(4,637,0,0),(4,290,0,0),(4,268,0,0),(1,265,0,0)]),
   ("default", build .uniqueDecoding 19 true 20 2 [(4,653,0,0),(4,291,0,0),(4,268,0,0),(2,265,0,0)]),
   ("default", build .uniqueDecoding 20 false 21 0 [(4,637,0,0),(4,290,0,0),(4,268,0,0),(2,265,0,0)]),
   ("default", build .uniqueDecoding 20 true 21 2 [(4,645,0,0),(4,290,0,0),(4,268,0,0),(3,265,0,0)]),
   ("default", build .uniqueDecoding 21 false 22 0 [(4,637,0,0),(4,290,0,0),(4,268,0,0),(3,265,0,0)]),
   ("default", build .uniqueDecoding 21 true 22 2 [(4,641,0,0),(4,290,0,0),(4,268,0,0),(4,265,0,0)]),
   ("default", build .uniqueDecoding 22 false 23 0 [(4,637,0,0),(4,290,0,0),(4,268,0,0),(4,265,0,0)]),
   ("default", build .uniqueDecoding 22 true 23 2 [(4,639,0,0),(4,290,0,0),(4,268,0,0),(4,265,0,0),(1,265,0,0)]),
   ("default", build .uniqueDecoding 23 false 24 0 [(4,637,0,0),(4,290,0,0),(4,268,0,0),(4,265,0,0),(1,265,0,0)]),
   ("default", build .uniqueDecoding 23 true 24 2 [(4,638,0,0),(4,290,0,0),(4,268,0,0),(4,265,0,0),(2,265,0,0)]),
   ("default", build .uniqueDecoding 24 false 25 0 [(4,637,0,0),(4,290,0,0),(4,268,0,0),(4,265,0,0),(2,265,0,0)]),
   ("default", build .uniqueDecoding 24 true 25 2 [(4,638,0,0),(4,290,0,0),(4,268,0,0),(4,265,0,0),(3,265,0,0)]),
   ("default", build .uniqueDecoding 25 false 26 0 [(4,637,0,0),(4,290,0,0),(4,268,0,0),(4,265,0,0),(3,265,0,0)]),
   ("default", build .uniqueDecoding 25 true 26 2 [(4,638,0,0),(4,290,0,0),(4,268,0,0),(4,265,0,0),(4,265,0,0)]),
   ("default", build .uniqueDecoding 26 false 27 0 [(4,637,0,0),(4,290,0,0),(4,268,0,0),(4,265,0,0),(4,265,0,0)]),
   ("default", build .uniqueDecoding 26 true 27 2 [(4,638,0,0),(4,290,0,0),(4,268,0,0),(4,265,0,0),(4,265,0,0),(1,265,0,0)]),
   ("default", build .uniqueDecoding 27 false 28 0 [(4,637,0,0),(4,290,0,0),(4,268,0,0),(4,265,0,0),(4,265,0,0),(1,265,0,0)]),
   ("default", build .uniqueDecoding 27 true 28 2 [(4,637,0,0),(4,290,0,0),(4,268,0,0),(4,265,0,0),(4,265,0,0),(2,265,0,0)]),
   ("default", build .uniqueDecoding 28 false 29 0 [(4,637,0,0),(4,290,0,0),(4,268,0,0),(4,265,0,0),(4,265,0,0),(2,265,0,0)]),
   ("default", build .uniqueDecoding 28 true 29 2 [(4,637,0,0),(4,290,0,0),(4,268,0,0),(4,265,0,0),(4,265,0,0),(3,265,0,0)]),
   ("default", build .uniqueDecoding 29 false 30 0 [(4,637,0,0),(4,290,0,0),(4,268,0,0),(4,265,0,0),(4,265,0,0),(3,265,0,0)]),
   ("default", build .uniqueDecoding 29 true 30 2 [(4,637,0,0),(4,290,0,0),(4,268,0,0),(4,265,0,0),(4,265,0,0),(4,265,0,0)]),
   ("default", build .uniqueDecoding 30 false 31 0 [(4,637,0,0),(4,290,0,0),(4,268,0,0),(4,265,0,0),(4,265,0,0),(4,265,0,0)]),
   ("default", build .uniqueDecoding 30 true 31 2 [(4,637,0,0),(4,290,0,0),(4,268,0,0),(4,265,0,0),(4,265,0,0),(4,265,0,0),(1,265,0,0)])]

/-- `WhirParams::new(11, false)`: the one size at which `Schedule::cheapest_proven` selects the Johnson regime. -/
def shippedJ : List (String × Schedule) :=
  [("default", build .johnson 11 false 12 1 [(4,801,1,128),(1,149,0,171)])]

/-- `WhirParams::with_regime(n, JohnsonLinear, true)` (the ring-switch parameters), `n = 8..23`; the calculator finds no schedule for `n = 7` or `n = 24..30`. -/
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

/-- `Schedule::optimized(n, JohnsonLinear, 128, true)` (the dark-coord proof), `n = 11..27`; the calculator finds no schedule for `n = 28..30`. -/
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

/-- Both Johnson-linear tables. -/
def shippedJL : List (String × Schedule) := shippedJLRegime ++ shippedJLOptimized

/-- Every row is in the stated regime and passes `check`. -/
def allChecked (regime : Regime) (l : List (String × Schedule)) : Bool :=
  l.all fun p => decide (p.2.regime = regime) && check p.2

theorem of_allChecked {regime : Regime} {l : List (String × Schedule)} (h : allChecked regime l = true) :
    ∀ p ∈ l, p.2.regime = regime ∧ check p.2 = true := by
  intro p hp
  have := List.all_eq_true.mp h p hp
  simpa using this

theorem shippedUD_checked : allChecked .uniqueDecoding shippedUD = true := by decide +kernel
theorem shippedJ_checked : allChecked .johnson shippedJ = true := by decide +kernel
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

theorem shippedJ_terms_le :
    ∀ p ∈ shippedJ, (∀ t ∈ terms p.2, t ≤ budget (kBound p.2)) ∧ budget (kBound p.2) ≤ Frac.twoNeg 264 :=
  shipped_terms_le _ _ shippedJ_checked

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
2^-264` is the arithmetic of the formula `ACFY24_Thm5_2_RbrTerms` assumes, at the shipped schedules.

## Unique decoding -/

/-- `U.rbr`, the round-by-round error field, is at most `2^-264` at every unique-decoding schedule,
    for every `U` meeting the hypotheses (not yet tied to the verifier; see the section header). -/
theorem shippedUD_rbr (U : Unmodelled) (hP : BCIKS20_Thm1_4_UniqueDecoding U) (hW : ACFY24_Thm5_2_RbrTerms U) :
    ∀ p ∈ shippedUD, U.rbr p.2 ≤ Frac.twoNeg 264 := by
  intro p hp
  obtain ⟨hr, hc⟩ := of_allChecked shippedUD_checked p hp
  exact rbr_le_264 U hW p.2 (hr ▸ radOk_uniqueDecoding hP) hc

/-- `U.qrom` at `2^64` quantum queries is at most `2^-128` at every unique-decoding schedule, for
    every `U` meeting the hypotheses (not yet tied to the compiled argument). -/
theorem shippedUD_qrom (U : Unmodelled) (hP : BCIKS20_Thm1_4_UniqueDecoding U) (hW : ACFY24_Thm5_2_RbrTerms U)
    (hQ : CDHZ25_QromEnvelope U) : ∀ p ∈ shippedUD, U.qrom p.2 logQueryBudget ≤ Frac.twoNeg targetBits := by
  intro p hp
  obtain ⟨hr, hc⟩ := of_allChecked shippedUD_checked p hp
  exact qrom_le U hW hQ p.2 (hr ▸ radOk_uniqueDecoding hP) hc

/-- `U.rom` at `2^64` classical queries is at most `2^-200` at every unique-decoding schedule, for
    every `U` meeting the hypotheses (not yet tied to the compiled argument). -/
theorem shippedUD_rom (U : Unmodelled) (hP : BCIKS20_Thm1_4_UniqueDecoding U) (hW : ACFY24_Thm5_2_RbrTerms U)
    (hR : RomEnvelope_AsStated U) : ∀ p ∈ shippedUD, U.rom p.2 logQueryBudget ≤ Frac.twoNeg 200 := by
  intro p hp
  obtain ⟨hr, hc⟩ := of_allChecked shippedUD_checked p hp
  exact rom_le U hW hR p.2 (hr ▸ radOk_uniqueDecoding hP) hc

/-! ## Johnson -/

theorem shippedJ_rbr (U : Unmodelled) (hP : BCIKS20_Thm1_5_Johnson U) (hW : ACFY24_Thm5_2_RbrTerms U) :
    ∀ p ∈ shippedJ, U.rbr p.2 ≤ Frac.twoNeg 264 := by
  intro p hp
  obtain ⟨hr, hc⟩ := of_allChecked shippedJ_checked p hp
  exact rbr_le_264 U hW p.2 (hr ▸ radOk_johnson hP) hc

theorem shippedJ_qrom (U : Unmodelled) (hP : BCIKS20_Thm1_5_Johnson U) (hW : ACFY24_Thm5_2_RbrTerms U)
    (hQ : CDHZ25_QromEnvelope U) : ∀ p ∈ shippedJ, U.qrom p.2 logQueryBudget ≤ Frac.twoNeg targetBits := by
  intro p hp
  obtain ⟨hr, hc⟩ := of_allChecked shippedJ_checked p hp
  exact qrom_le U hW hQ p.2 (hr ▸ radOk_johnson hP) hc

theorem shippedJ_rom (U : Unmodelled) (hP : BCIKS20_Thm1_5_Johnson U) (hW : ACFY24_Thm5_2_RbrTerms U)
    (hR : RomEnvelope_AsStated U) : ∀ p ∈ shippedJ, U.rom p.2 logQueryBudget ≤ Frac.twoNeg 200 := by
  intro p hp
  obtain ⟨hr, hc⟩ := of_allChecked shippedJ_checked p hp
  exact rom_le U hW hR p.2 (hr ▸ radOk_johnson hP) hc

/-! ## Johnson, linear-`n` agreement (rests on a 2026 preprint) -/

theorem shippedJL_rbr (U : Unmodelled) (hP : DKT26_Thm5_12_JohnsonLinear_Preprint U)
    (hW : ACFY24_Thm5_2_RbrTerms U) : ∀ p ∈ shippedJL, U.rbr p.2 ≤ Frac.twoNeg 264 := by
  intro p hp
  obtain ⟨hr, hc⟩ := of_allChecked shippedJL_checked p hp
  exact rbr_le_264 U hW p.2 (hr ▸ radOk_johnsonLinear hP) hc

theorem shippedJL_qrom (U : Unmodelled) (hP : DKT26_Thm5_12_JohnsonLinear_Preprint U)
    (hW : ACFY24_Thm5_2_RbrTerms U) (hQ : CDHZ25_QromEnvelope U) :
    ∀ p ∈ shippedJL, U.qrom p.2 logQueryBudget ≤ Frac.twoNeg targetBits := by
  intro p hp
  obtain ⟨hr, hc⟩ := of_allChecked shippedJL_checked p hp
  exact qrom_le U hW hQ p.2 (hr ▸ radOk_johnsonLinear hP) hc

theorem shippedJL_rom (U : Unmodelled) (hP : DKT26_Thm5_12_JohnsonLinear_Preprint U)
    (hW : ACFY24_Thm5_2_RbrTerms U) (hR : RomEnvelope_AsStated U) :
    ∀ p ∈ shippedJL, U.rom p.2 logQueryBudget ≤ Frac.twoNeg 200 := by
  intro p hp
  obtain ⟨hr, hc⟩ := of_allChecked shippedJL_checked p hp
  exact rom_le U hW hR p.2 (hr ▸ radOk_johnsonLinear hP) hc

/-! ## Teeth -/

/-- One query fewer, in any round of any shipped schedule, and some term exceeds the budget. -/
#tooth shipped_one_fewer_query_fails :
    (shippedUD ++ shippedJ ++ shippedJL).all (fun p => queriesTight p.2) = true := by decide +kernel

/-- One out-of-domain sample fewer after any round that has one, and some term exceeds the
budget. (The two initial samples of zero-knowledge mode are a hiding requirement and are not
covered by this tooth.) -/
#tooth shipped_one_fewer_ood_sample_fails :
    (shippedUD ++ shippedJ ++ shippedJL).all (fun p => oodTight p.2) = true := by decide +kernel

/-- Every shipped Johnson-linear schedule passes `check`, and the same schedule with one query
fewer in any one of its rounds fails `check`: the per-code `[DKT26]` bound (`jlCodeMca`) leaves no
round a spare query. -/
theorem shippedJL_check_fails_with_one_fewer_query :
    shippedJL.all (fun p => check p.2 &&
      (List.range p.2.rounds.length).all fun i => !check (fewerQueries p.2 i)) = true := by
  decide +kernel

/-- The Johnson schedule without its initial out-of-domain sample fails the term check. -/
#tooth shippedJ_without_ood0_fails :
    shippedJ.all (fun p => !termsOk (fewerOod0 p.2)) = true := by decide +kernel

/-- The budget is not enough for 129 bits: the envelope at the budget exceeds `2^-129`. -/
#tooth shipped_envelope_fails_at_129_bits :
    (shippedUD ++ shippedJ ++ shippedJL).all (fun p =>
      !decide (qromEnvelope logQueryBudget (challengeRounds p.2) (budget (kBound p.2)) ≤ Frac.twoNeg (targetBits + 1)))
      = true := by decide +kernel

/-- The Johnson and Johnson-linear schedules do not pass under the unique-decoding analysis:
their bounds rest on the Johnson-regime claims, not on `BCIKS20_Thm1_4_UniqueDecoding`. -/
#tooth shippedJ_and_JL_fail_as_uniqueDecoding :
    (shippedJ ++ shippedJL).all (fun p => !check (asRegime .uniqueDecoding p.2)) = true := by
  decide +kernel

/-- `slackNum` is the least numerator over `10^6` that is at least `2^0.023`. -/
#tooth slack_minus_one_is_below : ¬ 2 ^ 23 * (10 ^ 6) ^ 1000 ≤ (slackNum - 1) ^ 1000 := by decide +kernel

/-! ## Descriptor lines -/

/--
info: whir regime=UD plan=default n=7 zk=0 vars=7 blind=0 mask=0 ood0=0 final=6/64 k=4 rbr_sixteenths=4230 rounds=1:8:128:637:0:0
whir regime=UD plan=default n=8 zk=0 vars=8 blind=0 mask=0 ood0=0 final=6/64 k=5 rbr_sixteenths=4230 rounds=2:9:256:637:0:0
whir regime=UD plan=default n=8 zk=1 vars=13 blind=5760 mask=376 ood0=2 final=6/47 k=14 rbr_sixteenths=4238 rounds=4:15:6016:350:0:0,3:14:376:274:0:0
whir regime=UD plan=default n=9 zk=0 vars=9 blind=0 mask=0 ood0=0 final=6/64 k=6 rbr_sixteenths=4230 rounds=3:10:512:637:0:0
whir regime=UD plan=default n=9 zk=1 vars=13 blind=5856 mask=398 ood0=2 final=6/50 k=14 rbr_sixteenths=4231 rounds=4:15:6368:356:0:0,3:14:398:274:0:0
whir regime=UD plan=default n=10 zk=0 vars=10 blind=0 mask=0 ood0=0 final=6/64 k=7 rbr_sixteenths=4230 rounds=4:11:1024:637:0:0
whir regime=UD plan=default n=10 zk=1 vars=13 blind=6064 mask=443 ood0=2 final=6/56 k=14 rbr_sixteenths=4236 rounds=4:15:7088:369:0:0,3:14:443:276:0:0
whir regime=UD plan=default n=11 zk=1 vars=14 blind=6528 mask=536 ood0=2 final=6/34 k=15 rbr_sixteenths=4232 rounds=4:15:8576:398:0:0,4:14:536:278:0:0
whir regime=UD plan=default n=12 zk=0 vars=12 blind=0 mask=0 ood0=0 final=6/64 k=11 rbr_sixteenths=4230 rounds=4:13:4096:637:0:0,2:12:256:290:0:0
whir regime=UD plan=default n=12 zk=1 vars=14 blind=7824 mask=745 ood0=2 final=6/47 k=15 rbr_sixteenths=4233 rounds=4:15:11920:479:0:0,4:14:745:283:0:0
whir regime=UD plan=default n=13 zk=0 vars=13 blind=0 mask=0 ood0=0 final=6/64 k=12 rbr_sixteenths=4230 rounds=4:14:8192:637:0:0,3:13:512:290:0:0
whir regime=UD plan=default n=13 zk=1 vars=14 blind=6080 mask=892 ood0=2 final=6/56 k=15 rbr_sixteenths=4237 rounds=4:16:14272:370:0:0,4:15:892:276:0:0
whir regime=UD plan=default n=14 zk=0 vars=14 blind=0 mask=0 ood0=0 final=6/64 k=13 rbr_sixteenths=4230 rounds=4:15:16384:637:0:0,4:14:1024:290:0:0
whir regime=UD plan=default n=14 zk=1 vars=15 blind=7936 mask=1520 ood0=2 final=6/48 k=18 rbr_sixteenths=4231 rounds=4:16:24320:486:0:0,4:15:1520:283:0:0,1:14:95:267:0:0
whir regime=UD plan=default n=15 zk=0 vars=15 blind=0 mask=0 ood0=0 final=6/64 k=16 rbr_sixteenths=4230 rounds=4:16:32768:637:0:0,4:15:2048:290:0:0,1:14:128:268:0:0
whir regime=UD plan=default n=15 zk=1 vars=16 blind=7008 mask=2486 ood0=2 final=6/39 k=19 rbr_sixteenths=4229 rounds=4:17:39776:428:0:0,4:16:2486:280:0:0,2:15:156:267:0:0
whir regime=UD plan=default n=16 zk=0 vars=16 blind=0 mask=0 ood0=0 final=6/64 k=17 rbr_sixteenths=4230 rounds=4:17:65536:637:0:0,4:16:4096:290:0:0,2:15:256:268:0:0
whir regime=UD plan=default n=16 zk=1 vars=17 blind=6688 mask=4514 ood0=2 final=6/36 k=20 rbr_sixteenths=4230 rounds=4:18:72224:408:0:0,4:17:4514:278:0:0,3:16:283:267:0:0
whir regime=UD plan=default n=17 zk=0 vars=17 blind=0 mask=0 ood0=0 final=6/64 k=18 rbr_sixteenths=4230 rounds=4:18:131072:637:0:0,4:17:8192:290:0:0,3:16:512:268:0:0
whir regime=UD plan=default n=17 zk=1 vars=18 blind=11488 mask=8910 ood0=2 final=6/35 k=21 rbr_sixteenths=4230 rounds=4:18:142560:708:0:0,4:17:8910:293:0:0,4:16:557:268:0:0
whir regime=UD plan=default n=18 zk=0 vars=18 blind=0 mask=0 ood0=0 final=6/64 k=19 rbr_sixteenths=4230 rounds=4:19:262144:637:0:0,4:18:16384:290:0:0,4:17:1024:268:0:0
whir regime=UD plan=default n=18 zk=1 vars=19 blind=10864 mask=17063 ood0=2 final=6/34 k=24 rbr_sixteenths=4230 rounds=4:19:273008:669:0:0,4:18:17063:291:0:0,4:17:1067:268:0:0,1:16:67:265:0:0
whir regime=UD plan=default n=19 zk=0 vars=19 blind=0 mask=0 ood0=0 final=6/64 k=22 rbr_sixteenths=4230 rounds=4:20:524288:637:0:0,4:19:32768:290:0:0,4:18:2048:268:0:0,1:17:128:265:0:0
whir regime=UD plan=default n=19 zk=1 vars=20 blind=10608 mask=33431 ood0=2 final=6/33 k=25 rbr_sixteenths=4233 rounds=4:20:534896:653:0:0,4:19:33431:291:0:0,4:18:2090:268:0:0,2:17:131:265:0:0
whir regime=UD plan=default n=20 zk=0 vars=20 blind=0 mask=0 ood0=0 final=6/64 k=23 rbr_sixteenths=4230 rounds=4:21:1048576:637:0:0,4:20:65536:290:0:0,4:19:4096:268:0:0,2:18:256:265:0:0
whir regime=UD plan=default n=20 zk=1 vars=21 blind=10480 mask=66191 ood0=2 final=6/33 k=26 rbr_sixteenths=4230 rounds=4:21:1059056:645:0:0,4:20:66191:290:0:0,4:19:4137:268:0:0,3:18:259:265:0:0
whir regime=UD plan=default n=21 zk=0 vars=21 blind=0 mask=0 ood0=0 final=6/64 k=24 rbr_sixteenths=4230 rounds=4:22:2097152:637:0:0,4:21:131072:290:0:0,4:20:8192:268:0:0,3:19:512:265:0:0
whir regime=UD plan=default n=21 zk=1 vars=22 blind=10416 mask=131723 ood0=2 final=6/33 k=27 rbr_sixteenths=4232 rounds=4:22:2107568:641:0:0,4:21:131723:290:0:0,4:20:8233:268:0:0,4:19:515:265:0:0
whir regime=UD plan=default n=22 zk=0 vars=22 blind=0 mask=0 ood0=0 final=6/64 k=25 rbr_sixteenths=4230 rounds=4:23:4194304:637:0:0,4:22:262144:290:0:0,4:21:16384:268:0:0,4:20:1024:265:0:0
whir regime=UD plan=default n=22 zk=1 vars=23 blind=10384 mask=262793 ood0=2 final=6/33 k=30 rbr_sixteenths=4231 rounds=4:23:4204688:639:0:0,4:22:262793:290:0:0,4:21:16425:268:0:0,4:20:1027:265:0:0,1:19:65:265:0:0
whir regime=UD plan=default n=23 zk=0 vars=23 blind=0 mask=0 ood0=0 final=6/64 k=28 rbr_sixteenths=4230 rounds=4:24:8388608:637:0:0,4:23:524288:290:0:0,4:22:32768:268:0:0,4:21:2048:265:0:0,1:20:128:265:0:0
whir regime=UD plan=default n=23 zk=1 vars=24 blind=10368 mask=524936 ood0=2 final=6/33 k=31 rbr_sixteenths=4230 rounds=4:24:8398976:638:0:0,4:23:524936:290:0:0,4:22:32809:268:0:0,4:21:2051:265:0:0,2:20:129:265:0:0
whir regime=UD plan=default n=24 zk=0 vars=24 blind=0 mask=0 ood0=0 final=6/64 k=29 rbr_sixteenths=4230 rounds=4:25:16777216:637:0:0,4:24:1048576:290:0:0,4:23:65536:268:0:0,4:22:4096:265:0:0,2:21:256:265:0:0
whir regime=UD plan=default n=24 zk=1 vars=25 blind=10368 mask=1049224 ood0=2 final=6/33 k=32 rbr_sixteenths=4233 rounds=4:25:16787584:638:0:0,4:24:1049224:290:0:0,4:23:65577:268:0:0,4:22:4099:265:0:0,3:21:257:265:0:0
whir regime=UD plan=default n=25 zk=0 vars=25 blind=0 mask=0 ood0=0 final=6/64 k=30 rbr_sixteenths=4230 rounds=4:26:33554432:637:0:0,4:25:2097152:290:0:0,4:24:131072:268:0:0,4:23:8192:265:0:0,3:22:512:265:0:0
whir regime=UD plan=default n=25 zk=1 vars=26 blind=10368 mask=2097800 ood0=2 final=6/33 k=33 rbr_sixteenths=4234 rounds=4:26:33564800:638:0:0,4:25:2097800:290:0:0,4:24:131113:268:0:0,4:23:8195:265:0:0,4:22:513:265:0:0
whir regime=UD plan=default n=26 zk=0 vars=26 blind=0 mask=0 ood0=0 final=6/64 k=31 rbr_sixteenths=4230 rounds=4:27:67108864:637:0:0,4:26:4194304:290:0:0,4:25:262144:268:0:0,4:24:16384:265:0:0,4:23:1024:265:0:0
whir regime=UD plan=default n=26 zk=1 vars=27 blind=10368 mask=4194952 ood0=2 final=6/33 k=36 rbr_sixteenths=4234 rounds=4:27:67119232:638:0:0,4:26:4194952:290:0:0,4:25:262185:268:0:0,4:24:16387:265:0:0,4:23:1025:265:0:0,1:22:65:265:0:0
whir regime=UD plan=default n=27 zk=0 vars=27 blind=0 mask=0 ood0=0 final=6/64 k=34 rbr_sixteenths=4230 rounds=4:28:134217728:637:0:0,4:27:8388608:290:0:0,4:26:524288:268:0:0,4:25:32768:265:0:0,4:24:2048:265:0:0,1:23:128:265:0:0
whir regime=UD plan=default n=27 zk=1 vars=28 blind=10352 mask=8389255 ood0=2 final=6/33 k=37 rbr_sixteenths=4229 rounds=4:28:134228080:637:0:0,4:27:8389255:290:0:0,4:26:524329:268:0:0,4:25:32771:265:0:0,4:24:2049:265:0:0,2:23:129:265:0:0
whir regime=UD plan=default n=28 zk=0 vars=28 blind=0 mask=0 ood0=0 final=6/64 k=35 rbr_sixteenths=4230 rounds=4:29:268435456:637:0:0,4:28:16777216:290:0:0,4:27:1048576:268:0:0,4:26:65536:265:0:0,4:25:4096:265:0:0,2:24:256:265:0:0
whir regime=UD plan=default n=28 zk=1 vars=29 blind=10352 mask=16777863 ood0=2 final=6/33 k=38 rbr_sixteenths=4229 rounds=4:29:268445808:637:0:0,4:28:16777863:290:0:0,4:27:1048617:268:0:0,4:26:65539:265:0:0,4:25:4097:265:0:0,3:24:257:265:0:0
whir regime=UD plan=default n=29 zk=0 vars=29 blind=0 mask=0 ood0=0 final=6/64 k=36 rbr_sixteenths=4230 rounds=4:30:536870912:637:0:0,4:29:33554432:290:0:0,4:28:2097152:268:0:0,4:27:131072:265:0:0,4:26:8192:265:0:0,3:25:512:265:0:0
whir regime=UD plan=default n=29 zk=1 vars=30 blind=10352 mask=33555079 ood0=2 final=6/33 k=39 rbr_sixteenths=4229 rounds=4:30:536881264:637:0:0,4:29:33555079:290:0:0,4:28:2097193:268:0:0,4:27:131075:265:0:0,4:26:8193:265:0:0,4:25:513:265:0:0
whir regime=UD plan=default n=30 zk=0 vars=30 blind=0 mask=0 ood0=0 final=6/64 k=37 rbr_sixteenths=4230 rounds=4:31:1073741824:637:0:0,4:30:67108864:290:0:0,4:29:4194304:268:0:0,4:28:262144:265:0:0,4:27:16384:265:0:0,4:26:1024:265:0:0
whir regime=UD plan=default n=30 zk=1 vars=31 blind=10352 mask=67109511 ood0=2 final=6/33 k=42 rbr_sixteenths=4230 rounds=4:31:1073752176:637:0:0,4:30:67109511:290:0:0,4:29:4194345:268:0:0,4:28:262147:265:0:0,4:27:16385:265:0:0,4:26:1025:265:0:0,1:25:65:265:0:0
whir regime=J plan=default n=11 zk=0 vars=11 blind=0 mask=0 ood0=1 final=6/64 k=12 rbr_sixteenths=4230 rounds=4:12:2048:801:1:128,1:11:128:149:0:171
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
#eval IO.println ("\n".intercalate ((shippedUD ++ shippedJ ++ shippedJL).map fun p => line p.1 p.2))

end Dsig.ConcreteSecurity.Whir
