import Hfhss.ConcreteSecurity.Shipped.Joint
import Hfhss.ConcreteSecurity.Shipped.Planes1to4
import Hfhss.ConcreteSecurity.Shipped.Planes5
import Hfhss.ConcreteSecurity.Shipped.Planes6
import Hfhss.ConcreteSecurity.Shipped.Planes7
import Hfhss.ConcreteSecurity.Shipped.Planes8
import Hfhss.ConcreteSecurity.Shipped.Planes9
import Hfhss.ConcreteSecurity.Shipped.Everyday80
import Hfhss.ConcreteSecurity.Shipped.Ring
import Hfhss.ConcreteSecurity.Shipped.Tier1
import Hfhss.ConcreteSecurity.Shipped.SingleServer
import Hfhss.ConcreteSecurity.Shipped.C127Lora
import Hfhss.ConcreteSecurity.Shipped.TwoCorrupt
import Hfhss.ConcreteSecurity.Shipped.PrimalHybridRows
import Hfhss.ConcreteSecurity.Shipped.Controls
import Hfhss.ConcreteSecurity.CheckerControls
import HfhssReal.RealLog

/-!
# Shipped rows over the real numbers (`HfhssReal/Rows.lean`)

Every shipped-row and primal-hybrid theorem of `Hfhss.ConcreteSecurity.Shipped` is a statement for all
`RealLog` structures. Here each is applied to `realLog`, so the bounds are about `Real.logb 2`,
`Real.rpow`, `Real.pi` and `Real.exp 1` and rest on no model assumption. `logDelta_real` and the other
`_real` lemmas show, by `rfl`, what the cost-model definitions are at `realLog`.
-/

namespace HfhssReal

open Hfhss.ConcreteSecurity Hfhss.ConcreteSecurity.Shipped

/-! ## The cost models at `realLog` -/

theorem logDelta_real (β : ℕ) :
    Lattice.logDelta realLog β
      = (Real.logb 2 (Real.pi * β) / β + Real.logb 2 (β / (2 * Real.pi * Real.exp 1))) / (2 * ((β : ℝ) - 1)) :=
  rfl

theorem logVarS_real (P : LweParams) :
    Lattice.logVarS realLog P = Real.logb 2 ((P.ssNum : ℝ) / P.ssDen) := rfl

theorem logVarE_real (P : LweParams) :
    Lattice.logVarE realLog P = Real.logb 2 ((P.seNum : ℝ) / P.seDen) := rfl

theorem dualAdvBits_real (P : LweParams) (C : CostModel) (nr d β : ℕ) :
    Lattice.dualAdvBits realLog P C nr d β
      = max (2 * Real.pi ^ 2 * (2 : ℝ) ^ (2 * Lattice.dualLogTau realLog P C nr d β) * Real.logb 2 (Real.exp 1)
          - C.epsConst) 0 := by
  unfold Lattice.dualAdvBits rmax
  rw [max_def]
  split <;> split <;> first | rfl | (exfalso; rename_i h1 h2; exact h2 h1) | (rename_i h1 h2; exact absurd h2 h1)

/-! ## Row statements at `ℝ` -/

/-- `RowBound` at the real numbers. -/
def RowBoundReal (P : LweParams) (C : CostModel) (w : List ℕ) (X : ℕ) (Td Th : ℕ × ℕ) : Prop :=
  (∀ m β : ℕ, 50 ≤ β → Lattice.primalSucceeds realLog P C m β → X ≤ β) ∧
  (∀ d β : ℕ, 0 < d → 50 ≤ β → (Td.1 : ℝ) / Td.2 ≤ Lattice.dualCost realLog P C d β) ∧
  (∀ (g d β N : ℕ) (mass : ℝ), 0 < d → 50 ≤ β → GuessList w g N mass →
    (Th.1 : ℝ) / Th.2 ≤ Lattice.hybridCost realLog P C g d β N mass)

/-- `RowBoundAut` at the real numbers. -/
def RowBoundAutReal (P : LweParams) (C : CostModel) (aut : ℕ) (w : List ℕ) (X : ℕ) (Td Th : ℕ × ℕ) : Prop :=
  (∀ m β : ℕ, 50 ≤ β → Lattice.primalSucceeds realLog P C m β → X ≤ β) ∧
  (∀ d β : ℕ, 0 < d → 50 ≤ β → (Td.1 : ℝ) / Td.2 ≤ Lattice.dualCost realLog P C d β) ∧
  (∀ (g d β N : ℕ) (mass : ℝ), 0 < d → 50 ≤ β → GuessList w g N mass →
    (Th.1 : ℝ) / Th.2 ≤ Lattice.hybridCostAut realLog P C aut g d β N mass)

/-- `PrimalHybridBound` at the real numbers. -/
def PrimalHybridBoundReal (P : LweParams) (C : CostModel) (w : List ℕ) (T : ℕ × ℕ) : Prop :=
  ∀ (g m β N : ℕ) (mass : ℝ), 50 ≤ β → Lattice.primalSucceeds realLog (P.drop g) C m β → GuessList w g N mass →
    (T.1 : ℝ) / T.2 ≤ Lattice.primalHybridCost C realLog β N mass

theorem RowBound.real {P C w X Td Th} (h : RowBound P C w X Td Th) : RowBoundReal P C w X Td Th :=
  h realLog

theorem RowBoundAut.real {P C aut w X Td Th} (h : RowBoundAut P C aut w X Td Th) :
    RowBoundAutReal P C aut w X Td Th :=
  h realLog

theorem PrimalHybridBound.real {P C w T} (h : PrimalHybridBound P C w T) : PrimalHybridBoundReal P C w T :=
  h realLog

/-- An explicit primal attack point over the real numbers. -/
def PrimalAttackBelowReal (P : LweParams) (C : CostModel) (bits : ℕ) : Prop :=
  ∃ m β : ℕ, 50 ≤ β ∧ Lattice.primalSucceeds realLog P C m β ∧ C.sieveNum * β < 2000 * bits

theorem PrimalAttackBelow.real {P C bits} (h : PrimalAttackBelow P C bits) : PrimalAttackBelowReal P C bits :=
  h realLog

theorem PrimalAttainedAt.real {P C m X} (h : PrimalAttainedAt P C m X) :
    Lattice.primalSucceeds realLog P C m X :=
  h realLog

/-- The hybrid clause is not vacuous over `ℝ`: the empty guess is a candidate list. -/
theorem guessList_empty_real (w : List ℕ) : GuessList (K := ℝ) w 0 1 1 := guessList_empty w

/-! ## Every shipped row and primal-hybrid certificate -/

theorem ev80Planes4.classical.real : RowBoundReal ev80Planes4.params spikeClassical ev80Planes4.weights 318 (461, 5) (451, 5) := RowBound.real ev80Planes4.classical

theorem ev80Planes4.quantum.real : RowBoundReal ev80Planes4.params spikeQuantum ev80Planes4.weights 318 (837, 10) (161, 2) := RowBound.real ev80Planes4.quantum

theorem ev80Planes5.classical.real : RowBoundReal ev80Planes5.params spikeClassical ev80Planes5.weights 326 (949, 10) (931, 10) := RowBound.real ev80Planes5.classical

theorem ev80Planes5.quantum.real : RowBoundReal ev80Planes5.params spikeQuantum ev80Planes5.weights 326 (861, 10) (416, 5) := RowBound.real ev80Planes5.quantum

theorem ev80Planes6.classical.real : RowBoundReal ev80Planes6.params spikeClassical ev80Planes6.weights 316 (919, 10) (181, 2) := RowBound.real ev80Planes6.classical

theorem ev80Planes6.quantum.real : RowBoundReal ev80Planes6.params spikeQuantum ev80Planes6.weights 316 (417, 5) (81, 1) := RowBound.real ev80Planes6.quantum

theorem ev80Planes4.quantum257.real : RowBoundReal ev80Planes4.params spikeQuantum257 ev80Planes4.weights 318 (406, 5) (783, 10) := RowBound.real ev80Planes4.quantum257

theorem ev80Planes5.quantum257.real : RowBoundReal ev80Planes5.params spikeQuantum257 ev80Planes5.weights 326 (167, 2) (809, 10) := RowBound.real ev80Planes5.quantum257

theorem ev80Planes6.quantum257.real : RowBoundReal ev80Planes6.params spikeQuantum257 ev80Planes6.weights 316 (809, 10) (394, 5) := RowBound.real ev80Planes6.quantum257

/-- `ev80Planes5` over `ℝ`: under each of the three cost models the primal, dual and hybrid thresholds
    are at least `80` bits. -/
theorem ev80Planes5.atLeast80_real :
    (RowBoundReal ev80Planes5.params spikeClassical ev80Planes5.weights 326 (949, 10) (931, 10) ∧
      MeetsBits spikeClassical 326 (949, 10) (931, 10) 80) ∧
    (RowBoundReal ev80Planes5.params spikeQuantum ev80Planes5.weights 326 (861, 10) (416, 5) ∧
      MeetsBits spikeQuantum 326 (861, 10) (416, 5) 80) ∧
    (RowBoundReal ev80Planes5.params spikeQuantum257 ev80Planes5.weights 326 (167, 2) (809, 10) ∧
      MeetsBits spikeQuantum257 326 (167, 2) (809, 10) 80) :=
  ⟨⟨ev80Planes5.classical.real, by decide⟩, ⟨ev80Planes5.quantum.real, by decide⟩,
    ⟨ev80Planes5.quantum257.real, by decide⟩⟩

theorem pt6n2560Joint.classical.real : RowBoundReal pt6n2560Joint.params spikeClassical pt6n2560Joint.weights 527 (1533, 10) (756, 5) := RowBound.real pt6n2560Joint.classical

theorem pt6n2560Joint.quantum.real : RowBoundReal pt6n2560Joint.params spikeQuantum pt6n2560Joint.weights 527 (1391, 10) (1357, 10) := RowBound.real pt6n2560Joint.quantum

theorem q5n2560Joint.classical.real : RowBoundReal q5n2560Joint.params spikeClassical q5n2560Joint.weights 664 (1933, 10) (190, 1) := RowBound.real q5n2560Joint.classical

theorem q5n2560Joint.quantum.real : RowBoundReal q5n2560Joint.params spikeQuantum q5n2560Joint.weights 664 (877, 5) (1701, 10) := RowBound.real q5n2560Joint.quantum

theorem planes1.classical.real : RowBoundReal planes1.params spikeClassical planes1.weights 658 (192, 1) (192, 1) := RowBound.real planes1.classical

theorem planes1.quantum.real : RowBoundReal planes1.params spikeQuantum planes1.weights 725 (192, 1) (192, 1) := RowBound.real planes1.quantum

theorem planes2.classical.real : RowBoundReal planes2.params spikeClassical planes2.weights 658 (192, 1) (192, 1) := RowBound.real planes2.classical

theorem planes2.quantum.real : RowBoundReal planes2.params spikeQuantum planes2.weights 725 (192, 1) (192, 1) := RowBound.real planes2.quantum

theorem planes3.classical.real : RowBoundReal planes3.params spikeClassical planes3.weights 658 (192, 1) (192, 1) := RowBound.real planes3.classical

theorem planes3.quantum.real : RowBoundReal planes3.params spikeQuantum planes3.weights 725 (192, 1) (192, 1) := RowBound.real planes3.quantum

theorem planes4.classical.real : RowBoundReal planes4.params spikeClassical planes4.weights 851 (1238, 5) (2417, 10) := RowBound.real planes4.classical

theorem planes4.quantum.real : RowBoundReal planes4.params spikeQuantum planes4.weights 851 (2247, 10) (2127, 10) := RowBound.real planes4.quantum

theorem planes5.classical.real : RowBoundReal planes5.params spikeClassical planes5.weights 652 (949, 5) (186, 1) := RowBound.real planes5.classical

theorem planes5.quantum.real : RowBoundReal planes5.params spikeQuantum planes5.weights 652 (861, 5) (824, 5) := RowBound.real planes5.quantum

theorem planes6.classical.real : RowBoundReal planes6.params spikeClassical planes6.weights 518 (753, 5) (1483, 10) := RowBound.real planes6.classical

theorem planes6.quantum.real : RowBoundReal planes6.params spikeQuantum planes6.weights 518 (1367, 10) (661, 5) := RowBound.real planes6.quantum

theorem planes7.classical.real : RowBoundReal planes7.params spikeClassical planes7.weights 543 (1579, 10) (1559, 10) := RowBound.real planes7.classical

theorem planes7.quantum.real : RowBoundReal planes7.params spikeQuantum planes7.weights 543 (1433, 10) (1391, 10) := RowBound.real planes7.quantum

theorem planes8.classical.real : RowBoundReal planes8.params spikeClassical planes8.weights 563 (819, 5) (1617, 10) := RowBound.real planes8.classical

theorem planes8.quantum.real : RowBoundReal planes8.params spikeQuantum planes8.weights 563 (743, 5) (723, 5) := RowBound.real planes8.quantum

theorem planes9.classical.real : RowBoundReal planes9.params spikeClassical planes9.weights 580 (1687, 10) (167, 1) := RowBound.real planes9.classical

theorem planes9.quantum.real : RowBoundReal planes9.params spikeQuantum planes9.weights 580 (1531, 10) (747, 5) := RowBound.real planes9.quantum

theorem pt6n2560TwoCorrupt.classical.real : RowBoundReal pt6n2560TwoCorrupt.params spikeClassical pt6n2560TwoCorrupt.weights 504 (293, 2) (1427, 10) := RowBound.real pt6n2560TwoCorrupt.classical

theorem pt6n2560TwoCorrupt.quantum.real : RowBoundReal pt6n2560TwoCorrupt.params spikeQuantum pt6n2560TwoCorrupt.weights 504 (133, 1) (249, 2) := RowBound.real pt6n2560TwoCorrupt.quantum

theorem q5n2560TwoCorrupt.classical.real : RowBoundReal q5n2560TwoCorrupt.params spikeClassical q5n2560TwoCorrupt.weights 631 (918, 5) (889, 5) := RowBound.real q5n2560TwoCorrupt.classical

theorem q5n2560TwoCorrupt.quantum.real : RowBoundReal q5n2560TwoCorrupt.params spikeQuantum q5n2560TwoCorrupt.weights 631 (833, 5) (1539, 10) := RowBound.real q5n2560TwoCorrupt.quantum

theorem c127Lora30N256.classical.real : RowBoundAutReal c127Lora30N256.params validationClassical 4608 c127Lora30N256.weights 328 (957, 10) (95, 1) := RowBoundAut.real c127Lora30N256.classical

theorem c127Lora30N256.quantum.real : RowBoundAutReal c127Lora30N256.params validationQuantum 4608 c127Lora30N256.weights 328 (421, 5) (416, 5) := RowBoundAut.real c127Lora30N256.quantum

theorem c127Lora30N512.classical.real : RowBoundAutReal c127Lora30N512.params validationClassical 9216 c127Lora30N512.weights 853 (249, 1) (247, 1) := RowBoundAut.real c127Lora30N512.classical

theorem c127Lora30N512.quantum.real : RowBoundAutReal c127Lora30N512.params validationQuantum 9216 c127Lora30N512.weights 853 (1096, 5) (1078, 5) := RowBoundAut.real c127Lora30N512.quantum

theorem c127Lora54N512.classical.real : RowBoundAutReal c127Lora54N512.params validationClassical 9216 c127Lora54N512.weights 574 (838, 5) (832, 5) := RowBoundAut.real c127Lora54N512.classical

theorem c127Lora54N512.quantum.real : RowBoundAutReal c127Lora54N512.params validationQuantum 9216 c127Lora54N512.weights 574 (295, 2) (1457, 10) := RowBoundAut.real c127Lora54N512.quantum

theorem bonsai4Plane.classical.real : RowBoundAutReal bonsai4Plane.params validationClassical 2304 bonsai4Plane.weights 749 (2181, 10) (1061, 5) := RowBoundAut.real bonsai4Plane.classical

theorem bonsai4Plane.quantum.real : RowBoundAutReal bonsai4Plane.params validationQuantum 2304 bonsai4Plane.weights 749 (1919, 10) (911, 5) := RowBoundAut.real bonsai4Plane.quantum

theorem tier2RingFhe.classical.real : RowBoundAutReal tier2RingFhe.params validationClassical 4608 tier2RingFhe.weights 853 (2487, 10) (2449, 10) := RowBoundAut.real tier2RingFhe.classical

theorem tier2RingFhe.quantum.real : RowBoundAutReal tier2RingFhe.params validationQuantum 4608 tier2RingFhe.weights 853 (2189, 10) (1061, 5) := RowBoundAut.real tier2RingFhe.quantum

theorem tmhssN2304.classical.real : RowBoundAutReal tmhssN2304.params validationClassical 2304 tmhssN2304.weights 182 (531, 10) (105, 2) := RowBoundAut.real tmhssN2304.classical

theorem tmhssN2304.quantum.real : RowBoundAutReal tmhssN2304.params validationQuantum 2304 tmhssN2304.weights 182 (467, 10) (46, 1) := RowBoundAut.real tmhssN2304.quantum

theorem tmhssN4608.classical.real : RowBoundAutReal tmhssN4608.params validationClassical 4608 tmhssN4608.weights 506 (1477, 10) (146, 1) := RowBoundAut.real tmhssN4608.classical

theorem tmhssN4608.quantum.real : RowBoundAutReal tmhssN4608.params validationQuantum 4608 tmhssN4608.weights 506 (130, 1) (637, 5) := RowBoundAut.real tmhssN4608.quantum

theorem singleServerN1024P11.classical.real : RowBoundAutReal singleServerN1024P11.params validationClassical 18432 singleServerN1024P11.weights 564 (823, 5) (1643, 10) := RowBoundAut.real singleServerN1024P11.classical

theorem singleServerN1024P11.quantum.real : RowBoundAutReal singleServerN1024P11.params validationQuantum 18432 singleServerN1024P11.weights 564 (1449, 10) (1441, 10) := RowBoundAut.real singleServerN1024P11.quantum

theorem singleServerN1024P13.classical.real : RowBoundAutReal singleServerN1024P13.params validationClassical 18432 singleServerN1024P13.weights 447 (261, 2) (651, 5) := RowBoundAut.real singleServerN1024P13.classical

theorem singleServerN1024P13.quantum.real : RowBoundAutReal singleServerN1024P13.params validationQuantum 18432 singleServerN1024P13.weights 447 (574, 5) (1143, 10) := RowBoundAut.real singleServerN1024P13.quantum

theorem singleServerN2048P21.classical.real : RowBoundAutReal singleServerN2048P21.params validationClassical 36864 singleServerN2048P21.weights 605 (883, 5) (1763, 10) := RowBoundAut.real singleServerN2048P21.classical

theorem singleServerN2048P21.quantum.real : RowBoundAutReal singleServerN2048P21.params validationQuantum 36864 singleServerN2048P21.weights 605 (777, 5) (1549, 10) := RowBoundAut.real singleServerN2048P21.quantum

theorem tier1Joint.classical.real : RowBoundAutReal tier1Joint.params validationClassical 2304 tier1Joint.weights 473 (689, 5) (136, 1) := RowBoundAut.real tier1Joint.classical

theorem tier1Joint.quantum.real : RowBoundAutReal tier1Joint.params validationQuantum 2304 tier1Joint.weights 473 (1213, 10) (1189, 10) := RowBoundAut.real tier1Joint.quantum

theorem tier1OneCorrupt.classical.real : RowBoundAutReal tier1OneCorrupt.params validationClassical 2304 tier1OneCorrupt.weights 465 (677, 5) (667, 5) := RowBoundAut.real tier1OneCorrupt.classical

theorem tier1OneCorrupt.quantum.real : RowBoundAutReal tier1OneCorrupt.params validationQuantum 2304 tier1OneCorrupt.weights 465 (596, 5) (583, 5) := RowBoundAut.real tier1OneCorrupt.quantum

theorem tier1TwoCorrupt.classical.real : RowBoundAutReal tier1TwoCorrupt.params validationClassical 2304 tier1TwoCorrupt.weights 452 (658, 5) (129, 1) := RowBoundAut.real tier1TwoCorrupt.classical

theorem tier1TwoCorrupt.quantum.real : RowBoundAutReal tier1TwoCorrupt.params validationQuantum 2304 tier1TwoCorrupt.weights 452 (1159, 10) (112, 1) := RowBoundAut.real tier1TwoCorrupt.quantum

theorem planes6.classical.ph.real : PrimalHybridBoundReal planes6.params spikeClassical planes6.weights (753, 5) := PrimalHybridBound.real planes6.classical.ph

theorem planes6.quantum.ph.real : PrimalHybridBoundReal planes6.params spikeQuantum planes6.weights (1367, 10) := PrimalHybridBound.real planes6.quantum.ph

theorem planes5.classical.ph.real : PrimalHybridBoundReal planes5.params spikeClassical planes5.weights (379, 2) := PrimalHybridBound.real planes5.classical.ph

theorem planes5.quantum.ph.real : PrimalHybridBoundReal planes5.params spikeQuantum planes5.weights (1719, 10) := PrimalHybridBound.real planes5.quantum.ph

theorem ev80Planes4.classical.ph.real : PrimalHybridBoundReal ev80Planes4.params spikeClassical ev80Planes4.weights (461, 5) := PrimalHybridBound.real ev80Planes4.classical.ph

theorem ev80Planes4.quantum.ph.real : PrimalHybridBoundReal ev80Planes4.params spikeQuantum ev80Planes4.weights (837, 10) := PrimalHybridBound.real ev80Planes4.quantum.ph

theorem ev80Planes5.classical.ph.real : PrimalHybridBoundReal ev80Planes5.params spikeClassical ev80Planes5.weights (473, 5) := PrimalHybridBound.real ev80Planes5.classical.ph

theorem ev80Planes5.quantum.ph.real : PrimalHybridBoundReal ev80Planes5.params spikeQuantum ev80Planes5.weights (429, 5) := PrimalHybridBound.real ev80Planes5.quantum.ph

theorem ev80Planes6.classical.ph.real : PrimalHybridBoundReal ev80Planes6.params spikeClassical ev80Planes6.weights (458, 5) := PrimalHybridBound.real ev80Planes6.classical.ph

theorem ev80Planes6.quantum.ph.real : PrimalHybridBoundReal ev80Planes6.params spikeQuantum ev80Planes6.weights (416, 5) := PrimalHybridBound.real ev80Planes6.quantum.ph

theorem ev80Planes4.quantum257.ph.real : PrimalHybridBoundReal ev80Planes4.params spikeQuantum257 ev80Planes4.weights (406, 5) := PrimalHybridBound.real ev80Planes4.quantum257.ph

theorem ev80Planes5.quantum257.ph.real : PrimalHybridBoundReal ev80Planes5.params spikeQuantum257 ev80Planes5.weights (416, 5) := PrimalHybridBound.real ev80Planes5.quantum257.ph

theorem ev80Planes6.quantum257.ph.real : PrimalHybridBoundReal ev80Planes6.params spikeQuantum257 ev80Planes6.weights (403, 5) := PrimalHybridBound.real ev80Planes6.quantum257.ph

theorem c127Lora30N256.primalAttained.real : Lattice.primalSucceeds realLog c127Lora30N256.params validationClassical 4560 328 :=
  PrimalAttainedAt.real c127Lora30N256.primalAttained

theorem c127Lora30N512.primalAttained.real : Lattice.primalSucceeds realLog c127Lora30N512.params validationClassical 8848 853 :=
  PrimalAttainedAt.real c127Lora30N512.primalAttained

theorem c127Lora54N512.primalAttained.real : Lattice.primalSucceeds realLog c127Lora54N512.params validationClassical 8704 574 :=
  PrimalAttainedAt.real c127Lora54N512.primalAttained

theorem ev80Planes4.primalAttained.real : Lattice.primalSucceeds realLog ev80Planes4.params spikeClassical 1120 318 :=
  PrimalAttainedAt.real ev80Planes4.primalAttained

theorem ev80Planes5.primalAttained.real : Lattice.primalSucceeds realLog ev80Planes5.params spikeClassical 1488 326 :=
  PrimalAttainedAt.real ev80Planes5.primalAttained

theorem ev80Planes6.primalAttained.real : Lattice.primalSucceeds realLog ev80Planes6.params spikeClassical 1680 316 :=
  PrimalAttainedAt.real ev80Planes6.primalAttained

theorem pt6n2560Joint.primalAttained.real : Lattice.primalSucceeds realLog pt6n2560Joint.params spikeClassical 2336 527 :=
  PrimalAttainedAt.real pt6n2560Joint.primalAttained

theorem q5n2560Joint.primalAttained.real : Lattice.primalSucceeds realLog q5n2560Joint.params spikeClassical 2384 664 :=
  PrimalAttainedAt.real q5n2560Joint.primalAttained

theorem planes4.primalAttained.real : Lattice.primalSucceeds realLog planes4.params spikeClassical 2352 851 :=
  PrimalAttainedAt.real planes4.primalAttained

theorem planes5.primalAttained.real : Lattice.primalSucceeds realLog planes5.params spikeClassical 2304 652 :=
  PrimalAttainedAt.real planes5.primalAttained

theorem planes6.primalAttained.real : Lattice.primalSucceeds realLog planes6.params spikeClassical 2352 518 :=
  PrimalAttainedAt.real planes6.primalAttained

theorem planes7.primalAttained.real : Lattice.primalSucceeds realLog planes7.params spikeClassical 2816 543 :=
  PrimalAttainedAt.real planes7.primalAttained

theorem planes8.primalAttained.real : Lattice.primalSucceeds realLog planes8.params spikeClassical 3280 563 :=
  PrimalAttainedAt.real planes8.primalAttained

theorem planes9.primalAttained.real : Lattice.primalSucceeds realLog planes9.params spikeClassical 3744 580 :=
  PrimalAttainedAt.real planes9.primalAttained

theorem bonsai4Plane.primalAttained.real : Lattice.primalSucceeds realLog bonsai4Plane.params validationClassical 2080 749 :=
  PrimalAttainedAt.real bonsai4Plane.primalAttained

theorem tier2RingFhe.primalAttained.real : Lattice.primalSucceeds realLog tier2RingFhe.params validationClassical 4384 853 :=
  PrimalAttainedAt.real tier2RingFhe.primalAttained

theorem tmhssN2304.primalAttained.real : Lattice.primalSucceeds realLog tmhssN2304.params validationClassical 2256 182 :=
  PrimalAttainedAt.real tmhssN2304.primalAttained

theorem tmhssN4608.primalAttained.real : Lattice.primalSucceeds realLog tmhssN4608.params validationClassical 4400 506 :=
  PrimalAttainedAt.real tmhssN4608.primalAttained

theorem singleServerN1024P11.primalAttained.real : Lattice.primalSucceeds realLog singleServerN1024P11.params validationClassical 18112 564 :=
  PrimalAttainedAt.real singleServerN1024P11.primalAttained

theorem singleServerN1024P13.primalAttained.real : Lattice.primalSucceeds realLog singleServerN1024P13.params validationClassical 18320 447 :=
  PrimalAttainedAt.real singleServerN1024P13.primalAttained

theorem singleServerN2048P21.primalAttained.real : Lattice.primalSucceeds realLog singleServerN2048P21.params validationClassical 35472 605 :=
  PrimalAttainedAt.real singleServerN2048P21.primalAttained

theorem tier1Joint.primalAttained.real : Lattice.primalSucceeds realLog tier1Joint.params validationClassical 2160 473 :=
  PrimalAttainedAt.real tier1Joint.primalAttained

theorem tier1OneCorrupt.primalAttained.real : Lattice.primalSucceeds realLog tier1OneCorrupt.params validationClassical 2144 465 :=
  PrimalAttainedAt.real tier1OneCorrupt.primalAttained

theorem tier1TwoCorrupt.primalAttained.real : Lattice.primalSucceeds realLog tier1TwoCorrupt.params validationClassical 2096 452 :=
  PrimalAttainedAt.real tier1TwoCorrupt.primalAttained

theorem pt6n2560TwoCorrupt.primalAttained.real : Lattice.primalSucceeds realLog pt6n2560TwoCorrupt.params spikeClassical 2288 504 :=
  PrimalAttainedAt.real pt6n2560TwoCorrupt.primalAttained

theorem q5n2560TwoCorrupt.primalAttained.real : Lattice.primalSucceeds realLog q5n2560TwoCorrupt.params spikeClassical 2304 631 :=
  PrimalAttainedAt.real q5n2560TwoCorrupt.primalAttained

theorem planes6.classical.ph.first_block_attained.real : Lattice.primalSucceeds realLog (planes6.params.drop 7) spikeClassical 2368 516 :=
  PrimalAttainedAt.real planes6.classical.ph.first_block_attained

theorem planes6.quantum.ph.first_block_attained.real : Lattice.primalSucceeds realLog (planes6.params.drop 7) spikeQuantum 2368 516 :=
  PrimalAttainedAt.real planes6.quantum.ph.first_block_attained

theorem planes5.classical.ph.first_block_attained.real : Lattice.primalSucceeds realLog (planes5.params.drop 7) spikeClassical 2400 649 :=
  PrimalAttainedAt.real planes5.classical.ph.first_block_attained

theorem planes5.quantum.ph.first_block_attained.real : Lattice.primalSucceeds realLog (planes5.params.drop 7) spikeQuantum 2400 649 :=
  PrimalAttainedAt.real planes5.quantum.ph.first_block_attained

theorem ev80Planes4.classical.ph.first_block_attained.real : Lattice.primalSucceeds realLog (ev80Planes4.params.drop 7) spikeClassical 1088 316 :=
  PrimalAttainedAt.real ev80Planes4.classical.ph.first_block_attained

theorem ev80Planes4.quantum.ph.first_block_attained.real : Lattice.primalSucceeds realLog (ev80Planes4.params.drop 7) spikeQuantum 1088 316 :=
  PrimalAttainedAt.real ev80Planes4.quantum.ph.first_block_attained

theorem ev80Planes5.classical.ph.first_block_attained.real : Lattice.primalSucceeds realLog (ev80Planes5.params.drop 7) spikeClassical 1456 324 :=
  PrimalAttainedAt.real ev80Planes5.classical.ph.first_block_attained

theorem ev80Planes5.quantum.ph.first_block_attained.real : Lattice.primalSucceeds realLog (ev80Planes5.params.drop 7) spikeQuantum 1456 324 :=
  PrimalAttainedAt.real ev80Planes5.quantum.ph.first_block_attained

theorem ev80Planes6.classical.ph.first_block_attained.real : Lattice.primalSucceeds realLog (ev80Planes6.params.drop 7) spikeClassical 1712 314 :=
  PrimalAttainedAt.real ev80Planes6.classical.ph.first_block_attained

theorem ev80Planes6.quantum.ph.first_block_attained.real : Lattice.primalSucceeds realLog (ev80Planes6.params.drop 7) spikeQuantum 1712 314 :=
  PrimalAttainedAt.real ev80Planes6.quantum.ph.first_block_attained

theorem ev80Planes4.quantum257.ph.first_block_attained.real : Lattice.primalSucceeds realLog (ev80Planes4.params.drop 7) spikeQuantum257 1088 316 :=
  PrimalAttainedAt.real ev80Planes4.quantum257.ph.first_block_attained

theorem ev80Planes5.quantum257.ph.first_block_attained.real : Lattice.primalSucceeds realLog (ev80Planes5.params.drop 7) spikeQuantum257 1456 324 :=
  PrimalAttainedAt.real ev80Planes5.quantum257.ph.first_block_attained

theorem ev80Planes6.quantum257.ph.first_block_attained.real : Lattice.primalSucceeds realLog (ev80Planes6.params.drop 7) spikeQuantum257 1712 314 :=
  PrimalAttainedAt.real ev80Planes6.quantum257.ph.first_block_attained

theorem tmhssN2304.primalAttackBelow128.real : PrimalAttackBelowReal tmhssN2304.params validationClassical 128 :=
  PrimalAttackBelow.real tmhssN2304.primalAttackBelow128

theorem planes4.rejects_d1536.real : PrimalAttackBelowReal ⟨1536, 3368562317, 2, 3, 1, 2⟩ spikeClassical 128 :=
  PrimalAttackBelow.real planes4.rejects_d1536

theorem planes5.rejects_d1536.real : PrimalAttackBelowReal ⟨1536, 771400770593, 2, 3, 1, 2⟩ spikeClassical 128 :=
  PrimalAttackBelow.real planes5.rejects_d1536

theorem planes6.rejects_d2048.real : PrimalAttackBelowReal ⟨2048, 175107974924611, 2, 3, 1, 2⟩ spikeClassical 128 :=
  PrimalAttackBelow.real planes6.rejects_d2048

theorem planes7.rejects_d2560.real : PrimalAttackBelowReal ⟨2560, 39049078408188253, 2, 3, 1, 2⟩ spikeClassical 128 :=
  PrimalAttackBelow.real planes7.rejects_d2560

theorem planes8.rejects_d2560.real : PrimalAttackBelowReal ⟨2560, 8239355544127721383, 2, 3, 1, 2⟩ spikeClassical 128 :=
  PrimalAttackBelow.real planes8.rejects_d2560

theorem planes9.rejects_d3072.real : PrimalAttackBelowReal ⟨3072, 1639631753281416555217, 2, 3, 1, 2⟩ spikeClassical 128 :=
  PrimalAttackBelow.real planes9.rejects_d3072

theorem ev80Planes4.rejects_d960.real : PrimalAttackBelowReal ⟨960, 3368562317, 2, 3, 1, 2⟩ spikeClassical 80 :=
  PrimalAttackBelow.real ev80Planes4.rejects_d960

theorem ev80Planes5.rejects_d1280.real : PrimalAttackBelowReal ⟨1280, 771400770593, 2, 3, 1, 2⟩ spikeClassical 80 :=
  PrimalAttackBelow.real ev80Planes5.rejects_d1280

theorem ev80Planes6.rejects_d1536.real : PrimalAttackBelowReal ⟨1536, 175107974924611, 2, 3, 1, 2⟩ spikeClassical 80 :=
  PrimalAttackBelow.real ev80Planes6.rejects_d1536

theorem singleServerN1024P13.rejects_n9216.real : PrimalAttackBelowReal ⟨9216, 2160934278695634584119798052275468322184610533332283144918624985107578298603485203105329815733716000018016553319704577, 2, 3, 1, 2⟩ validationClassical 128 :=
  PrimalAttackBelow.real singleServerN1024P13.rejects_n9216

end HfhssReal
