-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Tooth
import Dsig.Tactics.StdAxioms
import Dsig.Tactics.KernelDecide
import Dsig.Compiler.SlabDsl
import Dsig.Compiler.SlabCall
import Dsig.Compiler.SlabRun
import Dsig.Emit.TurboShake
import PanZk.Zkvm.SolanaSquaredL2

set_option maxHeartbeats 1200000
set_option autoImplicit false

/-!
# `PanZk.Zkvm.ScoringDealer`: Q62 Base-2 LMSR, Carathéodory NURBS Hull Projection & `κG + κ'R` Fee

Keyless, zero-float, bounded-loss market scoring rule dealer for SolanaSquared:

1. **Abstract Dominated Potential (`Potential`, `DealerState`, `Fill`)**:
   - `potential_step`, `potential_life`, `wealth_ge_potential`, `bounded_loss`,
     `failure_wealth_ge_potential`, `solvent`, `withdraw_floor`, `founded_normalized`.
2. **Q62 Integer Root-Chain Base-2 LMSR (`tableList`, `exp2Neg`, `log2Ceil`, `lmsrValue`)**:
   - 63-entry floor square-root chain `table 0 = 2^61`, `table (k+1) = isqrt(table k * 2^62)`
     verified in-kernel via `kernel_decide` (`table_is_the_root_chain`, zero `native_decide`).
   - Exact one-sided integer bounds (`table_power_bound`, `exp2Neg_below_the_real_value`,
     `log2Ceil_above_the_real_value`, `log2Ceil_near_the_real_value`), translation equivariance
     (`lmsrValue_shift`), and strict interior simplex quotes (`pricesOf_sum`, `pricesOf_pos`,
     `pricesOf_lt`).
3. **Non-Uniform Rational B-Splines (`deg 0..3`, interior knot multiplicity) & Carathéodory
   `checkHullPriceCert`**:
   - Exact Q62 Cox–de Boor + rational NURBS basis (`nurbsBasisQ62`) with partition-of-unity
     exactness (`nurbsBasisQ62_sum_eq_one`).
   - Exact distinction between `K` basis-leg bounded loss (`subsidyOf b K`) and `M` explicit-state
     hull potential bounded loss (`hull_bounded_loss` ≤ `subsidyOf b M`), with exact translation
     equivariance (`hullLmsrValue_shift`).
   - Carathéodory `checkHullPriceCert` and `hull_no_dutch_book` / `nurbs_hull_no_dutch_book`,
     coupled with `tooth_deg2_bspline_dutch_book_rejected` proving degree-2 off-hull simplex prices
     admit strict Dutch-book arbitrage and are universally rejected by `checkHullPriceCert`.
4. **Wash-Invariant `κG + κ'R` Risk-Dispersion Fee & Keyless Dealer Transition**:
   - `scoreV2Q_wash_invariant` (`falsifier_scoreV1_wash_inflates`), `grossDispersion_wash_invariant`,
     `strandResidualSpan_wash_invariant`, `dispersionFee_wash_invariant`,
     `dispersionFee_complete_set_zero`, and keyless transition soundness
     (`keyless_dealer_solvency_and_bounded_loss`) eliminating any privileged house signer key.
5. **Clearing Verifier `(SLBC, SLRN)` Circuit & Canonical `"SSQMOSVK1"` Mosaic VK**:
   - `scoringDealerCircuit` and `scoringDealerMosaicVk` for the 15-word accounting statement.
   - `marketScoringDealerCircuit` and `marketScoringDealerMosaicVk` also expose the basis rows.
     `scoringDealerCircuit_sat_sound` pairs that statement with `DealerMarket.check` on public words.
-/

namespace PanZk.Zkvm.ScoringDealer

open Dsig.Compiler.SlabCircuit Dsig.Compiler.SlabDsl Dsig.Compiler.SlabCall Dsig.Compiler.SlabGadgets
open PanZk.Zkvm.SolanaSquared (Key Digest Asset native subAsset subAssetMsg subAsset_ne_native subAssetMsg_inj)

def valueAt (values : List Nat) (index : Nat) : Nat :=
  values[index]?.getD 0

def intAt (values : List Int) (index : Nat) : Int :=
  values[index]?.getD 0

/-! ## 1. Abstract Dominated Potential & Bounded-Loss Solvency -/

/-- An integer inventory potential that never exceeds any single coordinate. -/
structure Potential where
  value : List Nat → Int
  dominance : ∀ (inventory : List Nat) (i : Nat), i < inventory.length →
    value inventory ≤ (valueAt inventory i : Int)

/-- The dealer's economic state: cash (collateral atoms) and held claim inventory per leg. -/
structure DealerState where
  cash : Int
  inventory : List Nat
  deriving DecidableEq, Repr

def DealerState.potential (P : Potential) (s : DealerState) : Int :=
  s.cash + P.value s.inventory

/-- Terminal wealth if leg `i` pays par (`1` atom per unit). -/
def DealerState.wealth (s : DealerState) (i : Nat) : Int :=
  s.cash + (valueAt s.inventory i : Int)

/-- One batch fill seen from the dealer (`debit > 0` when the dealer pays net cash). -/
structure Fill where
  receive : List Nat
  deliver : List Nat
  debit : Int
  deriving DecidableEq, Repr

def Fill.nextInventory (inventory : List Nat) (f : Fill) : List Nat :=
  List.zipWith (fun held out => held - out)
    (List.zipWith (· + ·) inventory f.receive) f.deliver

def Fill.next (s : DealerState) (f : Fill) : DealerState :=
  { cash := s.cash - f.debit, inventory := f.nextInventory s.inventory }

/-- No idle complete set sits in the dealer's inventory (`∃ j, inventory[j] = 0`). -/
def normalized (inventory : List Nat) : Prop :=
  ∃ j, j < inventory.length ∧ valueAt inventory j = 0

/-- Pure keyless admissibility predicate checked without any privileged house signer. -/
def Fill.admissible (P : Potential) (s : DealerState) (f : Fill) : Prop :=
  f.receive.length = s.inventory.length ∧
  f.deliver.length = s.inventory.length ∧
  (∀ i, i < s.inventory.length →
    valueAt f.deliver i ≤ valueAt s.inventory i + valueAt f.receive i) ∧
  normalized (f.nextInventory s.inventory) ∧
  f.debit ≤ P.value (f.nextInventory s.inventory) - P.value s.inventory

theorem potential_step (P : Potential) (s : DealerState) (f : Fill)
    (admitted : f.admissible P s) :
    s.potential P ≤ (f.next s).potential P := by
  obtain ⟨_, _, _, _, covered⟩ := admitted
  simp only [DealerState.potential, Fill.next]
  omega

def run (s : DealerState) : List Fill → DealerState
  | [] => s
  | f :: rest => run (f.next s) rest

def admissiblePath (P : Potential) : DealerState → List Fill → Prop
  | _, [] => True
  | s, f :: rest => f.admissible P s ∧ admissiblePath P (f.next s) rest

theorem potential_life (P : Potential) (s : DealerState) (fills : List Fill)
    (admitted : admissiblePath P s fills) :
    s.potential P ≤ (run s fills).potential P := by
  induction fills generalizing s with
  | nil => exact Int.le_refl _
  | cons f rest ih =>
    obtain ⟨first, later⟩ := admitted
    exact Int.le_trans (potential_step P s f first) (ih _ later)

theorem wealth_ge_potential (P : Potential) (s : DealerState) (i : Nat)
    (inBounds : i < s.inventory.length) :
    s.potential P ≤ s.wealth i := by
  have := P.dominance s.inventory i inBounds
  simp only [DealerState.potential, DealerState.wealth]
  omega

def founded (deposit : Int) (outcomeCount : Nat) : DealerState :=
  { cash := deposit, inventory := List.replicate outcomeCount 0 }

def Potential.subsidy (P : Potential) (outcomeCount : Nat) : Int :=
  -P.value (List.replicate outcomeCount 0)

/-- **Bounded loss over `K` coordinates**: across any admitted fill sequence and every coordinate,
the sponsor's loss is bounded by `P.subsidy outcomeCount`. -/
theorem bounded_loss (P : Potential) (deposit : Int) (outcomeCount : Nat)
    (fills : List Fill)
    (admitted : admissiblePath P (founded deposit outcomeCount) fills)
    (i : Nat) (inBounds : i < (run (founded deposit outcomeCount) fills).inventory.length) :
    deposit - (run (founded deposit outcomeCount) fills).wealth i ≤ P.subsidy outcomeCount := by
  have life := potential_life P _ fills admitted
  have scenario := wealth_ge_potential P _ i inBounds
  simp only [DealerState.potential, founded, Potential.subsidy] at life scenario ⊢
  omega

private theorem valueAt_cons_succ_map (v : Nat) (rest indices : List Nat) :
    indices.map (fun i => valueAt (v :: rest) (i + 1)) = indices.map fun i => valueAt rest i := by
  apply List.map_congr_left
  intro i _
  simp [valueAt]

private theorem sum_valueAt_range (values : List Nat) :
    ((List.range values.length).map fun i => valueAt values i).sum = values.sum := by
  induction values with
  | nil => rfl
  | cons v rest ih =>
    simp only [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map, List.sum_cons]
    rw [show ((fun i => valueAt (v :: rest) i) ∘ Nat.succ) = fun i => valueAt (v :: rest) (i + 1) from rfl]
    rw [valueAt_cons_succ_map, ih]
    simp [valueAt]

theorem length_mul_value_le_sum (P : Potential) (inventory : List Nat) :
    (inventory.length : Int) * P.value inventory ≤ (inventory.sum : Int) := by
  rw [← sum_valueAt_range]
  have general : ∀ n, n ≤ inventory.length →
      (n : Int) * P.value inventory ≤
        (((List.range n).map fun i => valueAt inventory i).sum : Int) := by
    intro n
    induction n with
    | zero => intro _; simp
    | succ n ih =>
      intro bound
      have prev := ih (by omega)
      have last := P.dominance inventory n (by omega)
      rw [List.range_succ, List.map_append, List.sum_append]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
      rw [Int.natCast_succ, Int.add_mul, Int.one_mul, Int.natCast_add]
      omega
  exact general inventory.length (Nat.le_refl _)

/-- **Failure-selector solvency**: cash plus pro-rata `1/K` refund is at least the potential. -/
theorem failure_wealth_ge_potential (P : Potential) (s : DealerState)
    (nonempty : 0 < s.inventory.length) :
    s.potential P ≤ s.cash + (s.inventory.sum : Int) / (s.inventory.length : Int) := by
  have bound := length_mul_value_le_sum P s.inventory
  have positive : (0 : Int) < (s.inventory.length : Int) := by omega
  have averaged := Int.le_ediv_of_mul_le positive (by rw [Int.mul_comm]; exact bound)
  simp only [DealerState.potential]
  omega

/-- **Solvency**: whenever `0 ≤ s.potential P`, every admitted fill's cash debit fits in cash. -/
theorem solvent (P : Potential) (s : DealerState) (f : Fill)
    (admitted : f.admissible P s) (floor : 0 ≤ s.potential P) :
    f.debit ≤ s.cash := by
  obtain ⟨_, _, _, ⟨j, jBounds, held⟩, covered⟩ := admitted
  have dominated := P.dominance _ j jBounds
  rw [held] at dominated
  simp only [DealerState.potential] at floor
  have zero : ((0 : Nat) : Int) = 0 := rfl
  rw [zero] at dominated
  omega

def withdraw (s : DealerState) (amount : Int) : DealerState :=
  { s with cash := s.cash - amount }

theorem withdraw_floor (P : Potential) (s : DealerState) (amount : Int) :
    0 ≤ (withdraw s amount).potential P ↔ amount ≤ s.potential P := by
  simp only [withdraw, DealerState.potential]
  omega

theorem founded_normalized (deposit : Int) (outcomeCount : Nat)
    (positive : 0 < outcomeCount) :
    normalized (founded deposit outcomeCount).inventory := by
  refine ⟨0, ?_, ?_⟩
  · simp [founded, positive]
  · cases outcomeCount with
    | zero => omega
    | succ n => simp [founded, valueAt, List.replicate]

/-! ## 2. Concrete Q62 Integer Root-Chain Base-2 LMSR (`0` Floats) -/

def fractionBits : Nat := 62
def one : Nat := 2 ^ 62
def logSlack : Nat := 128

/-- Exact 63-entry Q62 floor square-root chain: `table 0 = 2^61`, `table (k+1) = isqrt(table k * 2^62)`. -/
def tableList : List Nat := [
  2305843009213693952,
  3260954456333195553,
  3877950241171266237,
  4228934724888366667,
  4416165660797809418,
  4512867096753504462,
  4562008997483360348,
  4586780255215411730,
  4599216278082138664,
  4605446927862164403,
  4608565417332308034,
  4610125453837388244,
  4610905670110601998,
  4611295827762151832,
  4611490918967884500,
  4611588467665893035,
  4611637242788701949,
  4611661630543559955,
  4611673824469352644,
  4611679921444339947,
  4611682969934856343,
  4611684494180870227,
  4611685256304066091,
  4611685637365711254,
  4611685827896545643,
  4611685923161965789,
  4611685970794676600,
  4611685994611032190,
  4611686006519210031,
  4611686012473298963,
  4611686015450343432,
  4611686016938865667,
  4611686017683126785,
  4611686018055257344,
  4611686018241322623,
  4611686018334355263,
  4611686018380871583,
  4611686018404129743,
  4611686018415758823,
  4611686018421573363,
  4611686018424480633,
  4611686018425934268,
  4611686018426661085,
  4611686018427024494,
  4611686018427206198,
  4611686018427297050,
  4611686018427342476,
  4611686018427365189,
  4611686018427376546,
  4611686018427382224,
  4611686018427385063,
  4611686018427386483,
  4611686018427387193,
  4611686018427387548,
  4611686018427387725,
  4611686018427387814,
  4611686018427387858,
  4611686018427387880,
  4611686018427387891,
  4611686018427387897,
  4611686018427387900,
  4611686018427387901,
  4611686018427387902
]

def table (k : Nat) : Nat := tableList[k]?.getD 0

def isRootOf (root square : Nat) : Bool :=
  root * root ≤ square && square < (root + 1) * (root + 1)

def rootChainHolds : Bool :=
  tableList.length == 63 && table 0 == 2 ^ 61 &&
    (List.range 62).all fun k => isRootOf (table (k + 1)) (table k * one)

theorem table_is_the_root_chain : rootChainHolds = true := by kernel_decide

theorem table_zero : table 0 = 2 ^ 61 := by kernel_decide

theorem table_step (k : Nat) (bound : k < 62) :
    table (k + 1) * table (k + 1) ≤ table k * one := by
  have holds := table_is_the_root_chain
  simp only [rootChainHolds, Bool.and_eq_true, List.all_eq_true] at holds
  have row := holds.2 k (List.mem_range.mpr bound)
  simp only [isRootOf, Bool.and_eq_true, decide_eq_true_eq] at row
  exact row.1

theorem table_power_bound (k : Nat) (bound : k ≤ 62) :
    table k ^ (2 ^ k) ≤ 2 ^ (62 * 2 ^ k - 1) := by
  induction k with
  | zero => rw [table_zero]; kernel_decide
  | succ k ih =>
    have prev := ih (by omega)
    have step := table_step k (by omega)
    have squared : table (k + 1) ^ (2 ^ (k + 1)) = (table (k + 1) * table (k + 1)) ^ (2 ^ k) := by
      rw [Nat.mul_pow, ← Nat.pow_add, Nat.pow_succ, Nat.mul_two]
    rw [squared]
    calc (table (k + 1) * table (k + 1)) ^ (2 ^ k)
        ≤ (table k * one) ^ (2 ^ k) := Nat.pow_le_pow_left step _
      _ = table k ^ (2 ^ k) * one ^ (2 ^ k) := Nat.mul_pow _ _ _
      _ ≤ 2 ^ (62 * 2 ^ k - 1) * one ^ (2 ^ k) := Nat.mul_le_mul_right _ prev
      _ = 2 ^ (62 * 2 ^ (k + 1) - 1) := by
        simp only [one]
        rw [← Nat.pow_mul, ← Nat.pow_add]
        congr 1
        have : 0 < 2 ^ k := Nat.two_pow_pos k
        rw [Nat.pow_succ]
        omega

/-- Prefix product of the first `m` MSB bits of `fq`: `2^62 · 2^(−top_m(fq) / 2^62)`. -/
def fracProductPrefix (fq : Nat) : Nat → Nat
  | 0 => one
  | m + 1 =>
    let prev := fracProductPrefix fq m
    if fq.testBit (61 - m) then prev * table (m + 1) / one else prev

/-- `2^62 · 2^(−fq / 2^62)` for `fq < 2^62`: one floored multiply per set bit, MSB first. -/
def fracProduct (fq : Nat) : Nat :=
  fracProductPrefix fq 62

/-- Downward-rounded `Ê(d) = max 1 ⌊ 2^62 · 2^(−d/b) ⌋`. -/
def exp2Neg (b d : Nat) : Nat :=
  let n := d / b
  let r := d % b
  if 62 ≤ n then 1
  else max 1 (fracProduct ((r * one + b - 1) / b) / 2 ^ n)

/-- One squaring step of the Q62 base-2 logarithm loop. -/
def logStep (p : Nat × Nat) (j : Nat) : Nat × Nat :=
  let y := p.2 * p.2 / one
  if 2 * one ≤ y then (p.1 + 2 ^ (61 - j), y / 2) else (p.1, y)

/-- `m`-step prefix of the Q62 base-2 logarithm loop. -/
def logPrefix (x : Nat) : Nat → Nat × Nat
  | 0 => (0, x)
  | m + 1 => logStep (logPrefix x m) m

/-- Upward-rounded `L̂(s)` for `s ≥ 2^62`: bit length + 62 floored squarings + `logSlack`. -/
def log2Ceil (s : Nat) : Nat :=
  let n := Nat.log2 s - 62
  let x := s / 2 ^ n
  n * one + (logPrefix x 62).1 + logSlack

def listMin : List Nat → Nat
  | [] => 0
  | [v] => v
  | v :: w :: rest => min v (listMin (w :: rest))

def exponentials (b : Nat) (inventory : List Nat) : List Nat :=
  let m := listMin inventory
  inventory.map fun v => exp2Neg b (v - m)

def liquidityCost (b : Nat) (inventory : List Nat) : Nat :=
  (b * log2Ceil (exponentials b inventory).sum + one - 1) / one

/-- Concrete Q62 Base-2 LMSR dominated potential `Ŵ(inv)`. -/
def lmsrValue (b : Nat) (inventory : List Nat) : Int :=
  (listMin inventory : Int) - (liquidityCost b inventory : Int)

theorem listMin_le (inventory : List Nat) (i : Nat) (inBounds : i < inventory.length) :
    listMin inventory ≤ valueAt inventory i := by
  induction inventory generalizing i with
  | nil => simp at inBounds
  | cons v rest ih =>
    cases rest with
    | nil =>
      cases i with
      | zero => simp [listMin, valueAt]
      | succ i => simp at inBounds
    | cons w rest' =>
      cases i with
      | zero =>
        simp only [listMin, valueAt, List.getElem?_cons_zero, Option.getD_some]
        exact Nat.min_le_left _ _
      | succ i =>
        have tail := ih i (by simpa using inBounds)
        simp only [listMin, valueAt, List.getElem?_cons_succ] at tail ⊢
        exact Nat.le_trans (Nat.min_le_right _ _) tail

theorem lmsrValue_dominated (b : Nat) (inventory : List Nat) (i : Nat)
    (inBounds : i < inventory.length) :
    lmsrValue b inventory ≤ (valueAt inventory i : Int) := by
  have := listMin_le inventory i inBounds
  simp only [lmsrValue]
  omega

def lmsrPotential (b : Nat) : Potential :=
  { value := lmsrValue b, dominance := lmsrValue_dominated b }

/-- Exact founding subsidy for `count` coordinates (`ceil(b * log2Ceil(count * 2^62) / 2^62)`). -/
def subsidyOf (b count : Nat) : Nat :=
  liquidityCost b (List.replicate count 0)

theorem subsidy_is_the_founding_cost (b count : Nat) :
    (lmsrPotential b).subsidy count = (subsidyOf b count : Int) := by
  simp only [Potential.subsidy, lmsrPotential, lmsrValue, subsidyOf]
  cases count with
  | zero => simp [listMin, List.replicate]
  | succ n =>
    have : listMin (List.replicate (n + 1) 0) = 0 := by
      induction n with
      | zero => rfl
      | succ n ih => simp [List.replicate, listMin] at ih ⊢
    rw [this]
    simp

/-- Complete-set shift `inv + t · 1`. -/
def shift (inventory : List Nat) (t : Nat) : List Nat :=
  inventory.map (· + t)

theorem listMin_shift (inventory : List Nat) (t : Nat) (nonempty : 0 < inventory.length) :
    listMin (shift inventory t) = listMin inventory + t := by
  induction inventory with
  | nil => simp at nonempty
  | cons v rest ih =>
    cases rest with
    | nil => simp [shift, listMin]
    | cons w rest' =>
      have tail := ih (by simp)
      simp only [shift, List.map_cons, listMin] at tail ⊢
      rw [tail]
      omega

theorem exponentials_shift (b : Nat) (inventory : List Nat) (t : Nat)
    (nonempty : 0 < inventory.length) :
    exponentials b (shift inventory t) = exponentials b inventory := by
  simp only [exponentials]
  rw [listMin_shift inventory t nonempty]
  simp only [shift, List.map_map]
  apply List.map_congr_left
  intro v _
  simp only [Function.comp]
  congr 1
  omega

theorem lmsrValue_shift (b : Nat) (inventory : List Nat) (t : Nat)
    (nonempty : 0 < inventory.length) :
    lmsrValue b (shift inventory t) = lmsrValue b inventory + t := by
  simp only [lmsrValue, liquidityCost, exponentials_shift b inventory t nonempty,
    listMin_shift inventory t nonempty]
  omega

/-! ### Simplex Quotes: Strictly Interior, Summing to `scale` -/

def indexOfMin : List Nat → Nat
  | [] => 0
  | [_] => 0
  | v :: w :: rest => if v ≤ listMin (w :: rest) then 0 else indexOfMin (w :: rest) + 1

def addAt : List Nat → Nat → Nat → List Nat
  | [], _, _ => []
  | p :: rest, 0, r => (p + r) :: rest
  | p :: rest, i + 1, r => p :: addAt rest i r

def pricesOf (b scale : Nat) (inventory : List Nat) : List Nat :=
  let es := exponentials b inventory
  let s := es.sum
  let k := inventory.length
  let raw := es.map fun e => 1 + e * (scale - k) / s
  addAt raw (indexOfMin inventory) (scale - raw.sum)

theorem one_le_exp2Neg (b d : Nat) : 1 ≤ exp2Neg b d := by
  simp only [exp2Neg]
  split
  · exact Nat.le_refl 1
  · exact Nat.le_max_left _ _

private theorem div_add_div_le (a b c : Nat) : a / c + b / c ≤ (a + b) / c := by
  cases c with
  | zero => simp
  | succ c =>
    rw [Nat.le_div_iff_mul_le (Nat.succ_pos c), Nat.add_mul]
    exact Nat.add_le_add (Nat.div_mul_le_self a (c + 1)) (Nat.div_mul_le_self b (c + 1))

private theorem sum_map_div_le (values : List Nat) (c s : Nat) :
    (values.map fun e => e * c / s).sum ≤ values.sum * c / s := by
  induction values with
  | nil => simp
  | cons v rest ih =>
    simp only [List.map_cons, List.sum_cons, Nat.add_mul]
    exact Nat.le_trans (Nat.add_le_add_left ih _) (div_add_div_le _ _ _)

private theorem length_addAt (values : List Nat) (i r : Nat) :
    (addAt values i r).length = values.length := by
  induction values generalizing i with
  | nil => rfl
  | cons v rest ih =>
    cases i with
    | zero => rfl
    | succ i => simp [addAt, ih]

private theorem sum_addAt (values : List Nat) (i r : Nat) (inBounds : i < values.length) :
    (addAt values i r).sum = values.sum + r := by
  induction values generalizing i with
  | nil => simp at inBounds
  | cons v rest ih =>
    cases i with
    | zero => simp [addAt]; omega
    | succ i =>
      have := ih i (by simpa using inBounds)
      simp [addAt, this]
      omega

private theorem valueAt_addAt_ge (values : List Nat) (i r j : Nat) :
    valueAt values j ≤ valueAt (addAt values i r) j := by
  induction values generalizing i j with
  | nil => simp [addAt]
  | cons v rest ih =>
    cases i with
    | zero =>
      cases j with
      | zero => simp [addAt, valueAt]
      | succ j => simp [addAt, valueAt]
    | succ i =>
      cases j with
      | zero => simp [addAt, valueAt]
      | succ j => simp only [addAt, valueAt, List.getElem?_cons_succ]; exact ih i j

private theorem indexOfMin_lt (inventory : List Nat) (nonempty : 0 < inventory.length) :
    indexOfMin inventory < inventory.length := by
  induction inventory with
  | nil => simp at nonempty
  | cons v rest ih =>
    cases rest with
    | nil => simp [indexOfMin]
    | cons w rest' =>
      simp only [indexOfMin]
      split
      · simp
      · have := ih (by simp)
        simp only [List.length_cons] at this ⊢
        omega

private theorem sum_ge_length_of_all_ge_one (values : List Nat)
    (each : ∀ j, j < values.length → 1 ≤ valueAt values j) :
    values.length ≤ values.sum := by
  induction values with
  | nil => simp
  | cons v rest ih =>
    have head := each 0 (by simp)
    have tail := ih fun j hj => by
      have := each (j + 1) (by simpa using hj)
      simpa [valueAt] using this
    simp only [valueAt, List.getElem?_cons_zero, Option.getD_some] at head
    simp only [List.length_cons, List.sum_cons]
    omega

private theorem valueAt_le_sum_sub (values : List Nat) (j : Nat)
    (each : ∀ j, j < values.length → 1 ≤ valueAt values j) :
    valueAt values j + (values.length - 1) ≤ values.sum := by
  induction values generalizing j with
  | nil => simp [valueAt]
  | cons v rest ih =>
    have tailAll : ∀ j, j < rest.length → 1 ≤ valueAt rest j := fun j hj => by
      have := each (j + 1) (by simpa using hj)
      simpa [valueAt] using this
    have restSum := sum_ge_length_of_all_ge_one rest tailAll
    have head := each 0 (by simp)
    simp only [valueAt, List.getElem?_cons_zero, Option.getD_some] at head
    cases j with
    | zero =>
      simp only [valueAt, List.getElem?_cons_zero, Option.getD_some, List.length_cons, List.sum_cons]
      omega
    | succ j =>
      have := ih j tailAll
      simp only [valueAt, List.getElem?_cons_succ, List.length_cons, List.sum_cons] at this ⊢
      omega

theorem exponentials_length (b : Nat) (inventory : List Nat) :
    (exponentials b inventory).length = inventory.length := by
  simp [exponentials]

theorem exponentials_sum_pos (b : Nat) (inventory : List Nat) (nonempty : 0 < inventory.length) :
    0 < (exponentials b inventory).sum := by
  cases inventory with
  | nil => simp at nonempty
  | cons v rest =>
    simp only [exponentials, List.map_cons, List.sum_cons]
    have := one_le_exp2Neg b (v - listMin (v :: rest))
    omega

private theorem sum_map_one_add (values : List Nat) (g : Nat → Nat) :
    (values.map fun e => 1 + g e).sum = values.length + (values.map g).sum := by
  induction values with
  | nil => simp
  | cons v rest ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih]; omega

private theorem raw_sum_le (b scale : Nat) (inventory : List Nat)
    (nonempty : 0 < inventory.length) (room : inventory.length ≤ scale) :
    ((exponentials b inventory).map fun e =>
        1 + e * (scale - inventory.length) / (exponentials b inventory).sum).sum ≤ scale := by
  have positive := exponentials_sum_pos b inventory nonempty
  have floors := sum_map_div_le (exponentials b inventory) (scale - inventory.length)
    (exponentials b inventory).sum
  rw [Nat.mul_div_cancel_left (scale - inventory.length) positive] at floors
  rw [sum_map_one_add, exponentials_length]
  omega

theorem pricesOf_sum (b scale : Nat) (inventory : List Nat)
    (nonempty : 0 < inventory.length) (room : inventory.length ≤ scale) :
    (pricesOf b scale inventory).sum = scale := by
  have bound := raw_sum_le b scale inventory nonempty room
  simp only [pricesOf]
  rw [sum_addAt _ _ _ (by rw [List.length_map, exponentials_length]; exact indexOfMin_lt _ nonempty)]
  omega

theorem pricesOf_pos (b scale : Nat) (inventory : List Nat) (j : Nat)
    (inBounds : j < inventory.length) :
    1 ≤ valueAt (pricesOf b scale inventory) j := by
  simp only [pricesOf]
  refine Nat.le_trans ?_ (valueAt_addAt_ge _ _ _ j)
  have : j < (exponentials b inventory).length := by rwa [exponentials_length]
  simp only [valueAt, List.getElem?_map]
  rw [List.getElem?_eq_getElem this]
  simp

theorem pricesOf_lt (b scale : Nat) (inventory : List Nat) (j : Nat)
    (two : 2 ≤ inventory.length) (room : inventory.length ≤ scale) :
    valueAt (pricesOf b scale inventory) j + (inventory.length - 1) ≤ scale := by
  have total := pricesOf_sum b scale inventory (by omega) room
  have len : (pricesOf b scale inventory).length = inventory.length := by
    simp only [pricesOf]; rw [length_addAt, List.length_map, exponentials_length]
  have each : ∀ j, j < (pricesOf b scale inventory).length →
      1 ≤ valueAt (pricesOf b scale inventory) j := fun j hj =>
    pricesOf_pos b scale inventory j (by rwa [len] at hj)
  have := valueAt_le_sum_sub (pricesOf b scale inventory) j each
  rw [len, total] at this
  exact this

/-! ## 3. Exact One-Sided Power-Inequality Approximation Bounds -/

private theorem pow_two_pow_succ (a k : Nat) : a ^ (2 ^ (k + 1)) = a ^ (2 ^ k) * a ^ (2 ^ k) := by
  rw [Nat.pow_succ, Nat.mul_two, Nat.pow_add]

private theorem mul_mul_mul (a u v w : Nat) : (a * u) * (v * w) = (a * v) * (u * w) := by
  simp [Nat.mul_comm, Nat.mul_left_comm]

private theorem shift_sq (p s : Nat) : s * (p + p + s) ≤ (p + s) * (p + s) := by
  have h : s * (p + p + s) = s * p + s * (p + s) := by simp only [Nat.mul_add]; omega
  have h2 : (p + s) * (p + s) = p * (p + s) + s * (p + s) := by simp only [Nat.add_mul]
  have h3 : s * p ≤ p * (p + s) := by
    calc s * p = p * s := Nat.mul_comm _ _
      _ ≤ p * (p + s) := Nat.mul_le_mul_left _ (by omega)
  omega

private theorem succ_pow_mul_le (x : Nat) : ∀ (k y : Nat), y + 2 ^ k ≤ x →
    (x + 1) ^ (2 ^ k) * y ≤ x ^ (2 ^ k) * x := by
  intro k
  induction k with
  | zero =>
    intro y h
    simp only [Nat.pow_zero, Nat.pow_one]
    obtain ⟨t, rfl⟩ : ∃ t, x = y + 1 + t := ⟨x - (y + 1), by omega⟩
    simp only [Nat.add_mul, Nat.mul_add]; omega
  | succ k ih =>
    intro y h
    have hx : 2 ^ (k + 1) ≤ x := by omega
    have hxpos : 0 < x := by
      have : (0 : Nat) < 2 ^ (k + 1) := Nat.two_pow_pos (k + 1)
      omega
    have key := ih (x - 2 ^ k) (by rw [Nat.pow_succ] at hx; omega)
    have squared :
        (x + 1) ^ (2 ^ (k + 1)) * ((x - 2 ^ k) * (x - 2 ^ k))
          ≤ x ^ (2 ^ (k + 1)) * (x * x) := by
      rw [pow_two_pow_succ (x + 1) k, pow_two_pow_succ x k,
        mul_mul_mul ((x + 1) ^ (2 ^ k)) ((x + 1) ^ (2 ^ k)) (x - 2 ^ k) (x - 2 ^ k),
        mul_mul_mul (x ^ (2 ^ k)) (x ^ (2 ^ k)) x x]
      exact Nat.mul_le_mul key key
    have inner : y * x ≤ (x - 2 ^ k) * (x - 2 ^ k) := by
      obtain ⟨s, rfl⟩ : ∃ s, x = 2 ^ k + 2 ^ k + s := by
        refine ⟨x - 2 ^ (k + 1), ?_⟩
        rw [Nat.pow_succ] at hx ⊢; omega
      have e : 2 ^ k + 2 ^ k + s - 2 ^ k = 2 ^ k + s := by omega
      rw [e]
      have hy : y ≤ s := by rw [Nat.pow_succ] at h; omega
      exact Nat.le_trans (Nat.mul_le_mul_right _ hy) (shift_sq _ _)
    have cancel : ((x + 1) ^ (2 ^ (k + 1)) * y) * x ≤ (x ^ (2 ^ (k + 1)) * x) * x := by
      calc ((x + 1) ^ (2 ^ (k + 1)) * y) * x
          = (x + 1) ^ (2 ^ (k + 1)) * (y * x) := by rw [Nat.mul_assoc]
        _ ≤ (x + 1) ^ (2 ^ (k + 1)) * ((x - 2 ^ k) * (x - 2 ^ k)) := Nat.mul_le_mul_left _ inner
        _ ≤ x ^ (2 ^ (k + 1)) * (x * x) := squared
        _ = (x ^ (2 ^ (k + 1)) * x) * x := by rw [Nat.mul_assoc]
    exact Nat.le_of_mul_le_mul_right cancel hxpos

private theorem succ_pow_le_two_mul {x k : Nat} (hx : 2 ^ 62 ≤ x) (hk : k ≤ 61) :
    (x + 1) ^ (2 ^ k) ≤ 2 * x ^ (2 ^ k) := by
  have hk2 : (2 : Nat) ^ k ≤ 2 ^ 61 := Nat.pow_le_pow_right (by omega) hk
  have h61 : (2 : Nat) ^ 61 + 2 ^ 61 = 2 ^ 62 := by decide
  have hxpos : 0 < x := by have := Nat.two_pow_pos 62; omega
  have key := succ_pow_mul_le x k (x - 2 ^ k) (by omega)
  have half : x ≤ 2 * (x - 2 ^ k) := by omega
  have chain : (x + 1) ^ (2 ^ k) * x ≤ (2 * x ^ (2 ^ k)) * x := by
    calc (x + 1) ^ (2 ^ k) * x ≤ (x + 1) ^ (2 ^ k) * (2 * (x - 2 ^ k)) := Nat.mul_le_mul_left _ half
      _ = 2 * ((x + 1) ^ (2 ^ k) * (x - 2 ^ k)) := by rw [Nat.mul_left_comm]
      _ ≤ 2 * (x ^ (2 ^ k) * x) := Nat.mul_le_mul_left _ key
      _ = (2 * x ^ (2 ^ k)) * x := (Nat.mul_assoc _ _ _).symm
  exact Nat.le_of_mul_le_mul_right chain hxpos

private theorem four_mul_of_split (x N M : Nat) (hN : N = M + M) (h : (x + 1) ^ M ≤ 2 * x ^ M) :
    (x + 1) ^ N ≤ 4 * x ^ N := by
  subst hN
  rw [Nat.pow_add, Nat.pow_add]
  calc (x + 1) ^ M * (x + 1) ^ M ≤ (2 * x ^ M) * (2 * x ^ M) := Nat.mul_le_mul h h
    _ = 4 * (x ^ M * x ^ M) := by rw [mul_mul_mul 2 (x ^ M) 2 (x ^ M)]

private theorem succ_pow_le_four_mul {x : Nat} (hx : 2 ^ 62 ≤ x) :
    (x + 1) ^ (2 ^ 62) ≤ 4 * x ^ (2 ^ 62) := by
  have step := four_mul_of_split x (2 ^ 61 + 2 ^ 61) (2 ^ 61) rfl
    (succ_pow_le_two_mul hx (Nat.le_refl 61))
  have e : (2 : Nat) ^ 61 + 2 ^ 61 = 2 ^ 62 := by omega
  rw [e] at step
  exact step

private theorem log2Ceil_eq (s : Nat) :
    log2Ceil s = (Nat.log2 s - 62) * one + (logPrefix (s / 2 ^ (Nat.log2 s - 62)) 62).1 + logSlack := rfl

private theorem logPrefix_succ (x m : Nat) : logPrefix x (m + 1) = logStep (logPrefix x m) m := rfl

private theorem logPrefix_range (x : Nat) (hx : 2 ^ 62 ≤ x) (hx2 : x < 2 ^ 63) :
    ∀ m, 2 ^ 62 ≤ (logPrefix x m).2 ∧ (logPrefix x m).2 < 2 ^ 63 := by
  intro m
  induction m with
  | zero => exact ⟨hx, hx2⟩
  | succ m ih =>
    obtain ⟨lo, hi⟩ := ih
    have hone : (0 : Nat) < one := by decide
    have hy1 : 2 ^ 62 ≤ (logPrefix x m).2 * (logPrefix x m).2 / one :=
      (Nat.le_div_iff_mul_le hone).mpr (Nat.mul_le_mul lo lo)
    have hy2 : (logPrefix x m).2 * (logPrefix x m).2 / one < 2 ^ 64 := by
      refine Nat.div_lt_of_lt_mul ?_
      have h1 : (logPrefix x m).2 * (logPrefix x m).2 ≤ (2 ^ 63 - 1) * (2 ^ 63 - 1) :=
        Nat.mul_le_mul (by omega) (by omega)
      have h2 : ((2 : Nat) ^ 63 - 1) * (2 ^ 63 - 1) < one * 2 ^ 64 := by kernel_decide
      omega
    rw [logPrefix_succ, logStep]
    by_cases hb : 2 * one ≤ (logPrefix x m).2 * (logPrefix x m).2 / one
    · simp only [hb, ↓reduceIte]
      constructor
      · refine (Nat.le_div_iff_mul_le (by omega)).mpr ?_
        have : (2 : Nat) ^ 62 * 2 = 2 * one := by decide
        omega
      · refine Nat.div_lt_of_lt_mul ?_
        have : (2 : Nat) * 2 ^ 63 = 2 ^ 64 := by decide
        omega
    · simp only [hb, ↓reduceIte]
      have hone63 : 2 * one = 2 ^ 63 := by decide
      exact ⟨hy1, by omega⟩

private theorem sq_pow_two (v q : Nat) : (v * v) ^ (2 ^ q) = v ^ (2 ^ (q + 1)) := by
  rw [Nat.mul_pow, ← Nat.pow_add, Nat.pow_succ, Nat.mul_two]

private theorem log_step_up (v v' c q : Nat) (h : v' * c * one ≤ v * v) :
    v' ^ (2 ^ q) * c ^ (2 ^ q) * 2 ^ (62 * 2 ^ q) ≤ v ^ (2 ^ (q + 1)) := by
  have hone : one ^ (2 ^ q) = 2 ^ (62 * 2 ^ q) := by rw [one, ← Nat.pow_mul]
  calc v' ^ (2 ^ q) * c ^ (2 ^ q) * 2 ^ (62 * 2 ^ q)
      = (v' * c * one) ^ (2 ^ q) := by rw [Nat.mul_pow, Nat.mul_pow, hone]
    _ ≤ (v * v) ^ (2 ^ q) := Nat.pow_le_pow_left h _
    _ = v ^ (2 ^ (q + 1)) := sq_pow_two v q

private theorem log_step_up' (v v' q : Nat) (h : v' * one ≤ v * v) :
    v' ^ (2 ^ q) * 2 ^ (62 * 2 ^ q) ≤ v ^ (2 ^ (q + 1)) := by
  have hone : one ^ (2 ^ q) = 2 ^ (62 * 2 ^ q) := by rw [one, ← Nat.pow_mul]
  calc v' ^ (2 ^ q) * 2 ^ (62 * 2 ^ q) = (v' * one) ^ (2 ^ q) := by rw [Nat.mul_pow, hone]
    _ ≤ (v * v) ^ (2 ^ q) := Nat.pow_le_pow_left h _
    _ = v ^ (2 ^ (q + 1)) := sq_pow_two v q

private theorem log_step_down (v v' c q : Nat) (hv' : 2 ^ 62 ≤ v') (hq : q ≤ 61)
    (h : v * v ≤ (v' + 1) * (one * c)) :
    v ^ (2 ^ (q + 1)) ≤ v' ^ (2 ^ q) * 2 ^ (62 * 2 ^ q) * c ^ (2 ^ q) * 2 := by
  have hone : one ^ (2 ^ q) = 2 ^ (62 * 2 ^ q) := by rw [one, ← Nat.pow_mul]
  calc v ^ (2 ^ (q + 1)) = (v * v) ^ (2 ^ q) := (sq_pow_two v q).symm
    _ ≤ ((v' + 1) * (one * c)) ^ (2 ^ q) := Nat.pow_le_pow_left h _
    _ = (v' + 1) ^ (2 ^ q) * (2 ^ (62 * 2 ^ q) * c ^ (2 ^ q)) := by rw [Nat.mul_pow, Nat.mul_pow, hone]
    _ ≤ (2 * v' ^ (2 ^ q)) * (2 ^ (62 * 2 ^ q) * c ^ (2 ^ q)) :=
      Nat.mul_le_mul_right _ (succ_pow_le_two_mul hv' hq)
    _ = v' ^ (2 ^ q) * 2 ^ (62 * 2 ^ q) * c ^ (2 ^ q) * 2 := by
      simp only [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc]

private theorem log_step_down' (v v' q : Nat) (hv' : 2 ^ 62 ≤ v') (hq : q ≤ 61)
    (h : v * v ≤ (v' + 1) * one) :
    v ^ (2 ^ (q + 1)) ≤ v' ^ (2 ^ q) * 2 ^ (62 * 2 ^ q) * 2 := by
  have hone : one ^ (2 ^ q) = 2 ^ (62 * 2 ^ q) := by rw [one, ← Nat.pow_mul]
  calc v ^ (2 ^ (q + 1)) = (v * v) ^ (2 ^ q) := (sq_pow_two v q).symm
    _ ≤ ((v' + 1) * one) ^ (2 ^ q) := Nat.pow_le_pow_left h _
    _ = (v' + 1) ^ (2 ^ q) * 2 ^ (62 * 2 ^ q) := by rw [Nat.mul_pow, hone]
    _ ≤ (2 * v' ^ (2 ^ q)) * 2 ^ (62 * 2 ^ q) :=
      Nat.mul_le_mul_right _ (succ_pow_le_two_mul hv' hq)
    _ = v' ^ (2 ^ q) * 2 ^ (62 * 2 ^ q) * 2 := by
      simp only [Nat.mul_comm, Nat.mul_assoc]

private theorem lt_div_succ_mul (a b : Nat) (pos : 0 < b) : a < (a / b + 1) * b := by
  have h := Nat.div_add_mod a b
  have hm := Nat.mod_lt a pos
  have e : (a / b + 1) * b = b * (a / b) + b := by rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm]
  omega

private theorem logPrefix_fst_zero (x : Nat) : (logPrefix x 0).1 = 0 := rfl
private theorem logPrefix_snd_zero (x : Nat) : (logPrefix x 0).2 = x := rfl

private theorem logPrefix_fst_bit (x m : Nat) (h : 2 * one ≤ (logPrefix x m).2 * (logPrefix x m).2 / one) :
    (logPrefix x (m + 1)).1 = (logPrefix x m).1 + 2 ^ (61 - m) := by
  rw [logPrefix_succ, logStep]; simp only [h, ↓reduceIte]

private theorem logPrefix_snd_bit (x m : Nat) (h : 2 * one ≤ (logPrefix x m).2 * (logPrefix x m).2 / one) :
    (logPrefix x (m + 1)).2 = (logPrefix x m).2 * (logPrefix x m).2 / one / 2 := by
  rw [logPrefix_succ, logStep]; simp only [h, ↓reduceIte]

private theorem logPrefix_fst_nobit (x m : Nat)
    (h : ¬ (2 * one ≤ (logPrefix x m).2 * (logPrefix x m).2 / one)) :
    (logPrefix x (m + 1)).1 = (logPrefix x m).1 := by
  rw [logPrefix_succ, logStep]; simp only [h, ↓reduceIte]

private theorem logPrefix_snd_nobit (x m : Nat)
    (h : ¬ (2 * one ≤ (logPrefix x m).2 * (logPrefix x m).2 / one)) :
    (logPrefix x (m + 1)).2 = (logPrefix x m).2 * (logPrefix x m).2 / one := by
  rw [logPrefix_succ, logStep]; simp only [h, ↓reduceIte]

private theorem acC (V A B : Nat) : V * A * B = V * B * A := by
  rw [Nat.mul_assoc, Nat.mul_comm A B, ← Nat.mul_assoc]

private theorem acF (V A : Nat) : 2 * V * A = V * A * 2 := by
  rw [Nat.mul_comm 2 V, Nat.mul_assoc, Nat.mul_comm 2 A, ← Nat.mul_assoc]

private theorem acG (V A B C D : Nat) : V * A * B * C * D = V * (B * C * D) * A := by
  simp [Nat.mul_comm, Nat.mul_left_comm]

private theorem acH (V A B C : Nat) : V * A * B * C = V * (B * C) * A := by
  simp [Nat.mul_comm, Nat.mul_left_comm]

private theorem splitAA (V A : Nat) : V * 2 ^ (A + A) = V * 2 ^ A * 2 ^ A := by
  rw [Nat.pow_add, ← Nat.mul_assoc]

private theorem powTwoJoin (V A : Nat) : 2 ^ 2 * V * 2 ^ A = V * 2 ^ (A + 2) := by
  rw [Nat.pow_add]; simp [Nat.mul_comm, Nat.mul_left_comm]

private theorem splitInner (V A B C : Nat) : V * 2 ^ (A + B) * C = V * 2 ^ A * C * 2 ^ B := by
  rw [Nat.pow_add]; simp [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc]

private theorem joinThree (A E : Nat) : 2 ^ A * 2 * 2 ^ E = 2 ^ (A + 1 + E) := by
  rw [Nat.pow_add, Nat.pow_add, Nat.pow_one]

private theorem joinTwo (E : Nat) : 2 * 2 ^ E = 2 ^ (1 + E) := by
  rw [Nat.pow_add, Nat.pow_one]

private theorem ac4Swap (A B C D : Nat) : A * (B * C) * D = (A * D) * (B * C) := by
  simp [Nat.mul_comm, Nat.mul_left_comm]

private theorem ac4Pair (A B C D : Nat) : (A * B) * (C * D) = (A * C) * (B * D) := by
  simp [Nat.mul_comm, Nat.mul_left_comm]

private theorem log2_split_exp (a b c : Nat) : a + b + c = b + (a + c) := by omega
private theorem log2_zero_exp (c : Nat) : 0 + c + (2 + 0) = c + 2 := by omega
private theorem log2_hexpb (a b c m : Nat) : b + 1 + (a + c + (2 + m)) = a + b + c + (2 + (m + 1)) := by omega
private theorem log2_hexpn (a c m : Nat) : 1 + (a + c + (2 + m)) = a + c + (2 + (m + 1)) := by omega
private theorem log2_shrink_exp (a c : Nat) : a + c + (2 + 62) + 63 = a + c + 65 + 62 := by omega
private theorem log2_above_exp (a b c : Nat) : a + c + 65 + b ≤ b + a + 128 + c := by omega
private theorem log2_near_exp (a b c : Nat) : b + a + 128 + c = a + c + b + 128 := by omega

private theorem logPrefix_upper (x E : Nat) (hE : E = 2 ^ 62) :
    ∀ m, m ≤ 62 →
      (logPrefix x m).2 ^ (2 ^ (62 - m)) * 2 ^ ((logPrefix x m).1 + 62 * E)
        ≤ x ^ E * 2 ^ (62 * 2 ^ (62 - m)) := by
  intro m
  induction m with
  | zero =>
    intro _
    have h62 : (2 : Nat) ^ (62 - 0) = E := hE.symm
    rw [logPrefix_fst_zero, logPrefix_snd_zero, h62, Nat.zero_add]
    exact Nat.le_refl _
  | succ m ih =>
    intro hm
    have hq : 62 - m = (61 - m) + 1 := by clear ih; omega
    have hq2 : 62 - (m + 1) = 61 - m := by clear ih; omega
    have hdbl : 62 * 2 ^ ((61 - m) + 1) = 62 * 2 ^ (61 - m) + 62 * 2 ^ (61 - m) := by
      clear ih; rw [Nat.pow_succ]; omega
    have hsplit : (logPrefix x m).1 + 2 ^ (61 - m) + 62 * E =
        2 ^ (61 - m) + ((logPrefix x m).1 + 62 * E) := log2_split_exp _ _ _
    have prev := ih (Nat.le_of_succ_le hm)
    rw [hq, hdbl] at prev
    rw [hq2]
    have hy2 : (logPrefix x m).2 * (logPrefix x m).2 / one * one
        ≤ (logPrefix x m).2 * (logPrefix x m).2 := Nat.div_mul_le_self _ _
    by_cases hb : 2 * one ≤ (logPrefix x m).2 * (logPrefix x m).2 / one
    · rw [logPrefix_fst_bit x m hb, logPrefix_snd_bit x m hb, hsplit]
      have hstep : (logPrefix x m).2 * (logPrefix x m).2 / one / 2 * 2 * one
          ≤ (logPrefix x m).2 * (logPrefix x m).2 :=
        Nat.le_trans (Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)) hy2
      have up := log_step_up ((logPrefix x m).2)
        ((logPrefix x m).2 * (logPrefix x m).2 / one / 2) 2 (61 - m) hstep
      refine Nat.le_of_mul_le_mul_right ?_ (Nat.two_pow_pos (62 * 2 ^ (61 - m)))
      calc ((logPrefix x m).2 * (logPrefix x m).2 / one / 2) ^ (2 ^ (61 - m))
              * 2 ^ (2 ^ (61 - m) + ((logPrefix x m).1 + 62 * E))
              * 2 ^ (62 * 2 ^ (61 - m))
          = ((logPrefix x m).2 * (logPrefix x m).2 / one / 2) ^ (2 ^ (61 - m))
              * 2 ^ (2 ^ (61 - m)) * 2 ^ (62 * 2 ^ (61 - m))
              * 2 ^ ((logPrefix x m).1 + 62 * E) := splitInner _ _ _ _
        _ ≤ (logPrefix x m).2 ^ (2 ^ ((61 - m) + 1)) * 2 ^ ((logPrefix x m).1 + 62 * E) :=
            Nat.mul_le_mul_right _ up
        _ ≤ x ^ E * 2 ^ (62 * 2 ^ (61 - m) + 62 * 2 ^ (61 - m)) := prev
        _ = x ^ E * 2 ^ (62 * 2 ^ (61 - m)) * 2 ^ (62 * 2 ^ (61 - m)) := splitAA _ _
    · rw [logPrefix_fst_nobit x m hb, logPrefix_snd_nobit x m hb]
      have up := log_step_up' ((logPrefix x m).2)
        ((logPrefix x m).2 * (logPrefix x m).2 / one) (61 - m) hy2
      refine Nat.le_of_mul_le_mul_right ?_ (Nat.two_pow_pos (62 * 2 ^ (61 - m)))
      calc ((logPrefix x m).2 * (logPrefix x m).2 / one) ^ (2 ^ (61 - m))
              * 2 ^ ((logPrefix x m).1 + 62 * E) * 2 ^ (62 * 2 ^ (61 - m))
          = ((logPrefix x m).2 * (logPrefix x m).2 / one) ^ (2 ^ (61 - m))
              * 2 ^ (62 * 2 ^ (61 - m)) * 2 ^ ((logPrefix x m).1 + 62 * E) := acC _ _ _
        _ ≤ (logPrefix x m).2 ^ (2 ^ ((61 - m) + 1)) * 2 ^ ((logPrefix x m).1 + 62 * E) :=
            Nat.mul_le_mul_right _ up
        _ ≤ x ^ E * 2 ^ (62 * 2 ^ (61 - m) + 62 * 2 ^ (61 - m)) := prev
        _ = x ^ E * 2 ^ (62 * 2 ^ (61 - m)) * 2 ^ (62 * 2 ^ (61 - m)) := splitAA _ _

private theorem logPrefix_lower (x E : Nat) (hE : E = 2 ^ 62) (hx : 2 ^ 62 ≤ x) (hx2 : x < 2 ^ 63) :
    ∀ m, m ≤ 62 →
      (x + 1) ^ E * 2 ^ (62 * 2 ^ (62 - m))
        ≤ (logPrefix x m).2 ^ (2 ^ (62 - m))
            * 2 ^ ((logPrefix x m).1 + 62 * E + (2 + m)) := by
  intro m
  induction m with
  | zero =>
    intro _
    have h62 : (2 : Nat) ^ (62 - 0) = E := hE.symm
    have e : 0 + 62 * E + (2 + 0) = 62 * E + 2 := log2_zero_exp _
    have four : (x + 1) ^ E ≤ 2 ^ 2 * x ^ E := by rw [hE]; exact succ_pow_le_four_mul hx
    rw [logPrefix_fst_zero, logPrefix_snd_zero, h62, e]
    calc (x + 1) ^ E * 2 ^ (62 * E)
        ≤ (2 ^ 2 * x ^ E) * 2 ^ (62 * E) := Nat.mul_le_mul_right _ four
      _ = x ^ E * 2 ^ (62 * E + 2) := powTwoJoin _ _
  | succ m ih =>
    intro hm
    have hq : 62 - m = (61 - m) + 1 := by clear ih; omega
    have hq2 : 62 - (m + 1) = 61 - m := by clear ih; omega
    have hq61 : 61 - m ≤ 61 := by clear ih; omega
    have hdbl : 62 * 2 ^ ((61 - m) + 1) = 62 * 2 ^ (61 - m) + 62 * 2 ^ (61 - m) := by
      clear ih; rw [Nat.pow_succ]; omega
    have hexpb : 2 ^ (61 - m) + 1 + ((logPrefix x m).1 + 62 * E + (2 + m))
        = (logPrefix x m).1 + 2 ^ (61 - m) + 62 * E + (2 + (m + 1)) := log2_hexpb _ _ _ _
    have hexpn : 1 + ((logPrefix x m).1 + 62 * E + (2 + m))
        = (logPrefix x m).1 + 62 * E + (2 + (m + 1)) := log2_hexpn _ _ _
    have prev := ih (Nat.le_of_succ_le hm)
    rw [hq, hdbl] at prev
    rw [hq2]
    have hone : (0 : Nat) < one := by decide
    have h1 : (logPrefix x m).2 * (logPrefix x m).2
        < ((logPrefix x m).2 * (logPrefix x m).2 / one + 1) * one := lt_div_succ_mul _ _ hone
    by_cases hb : 2 * one ≤ (logPrefix x m).2 * (logPrefix x m).2 / one
    · have hv' := (logPrefix_range x hx hx2 (m + 1)).1
      rw [logPrefix_snd_bit x m hb] at hv'
      have h2 : (logPrefix x m).2 * (logPrefix x m).2 / one
          < ((logPrefix x m).2 * (logPrefix x m).2 / one / 2 + 1) * 2 :=
        lt_div_succ_mul _ _ (by decide)
      have h3 : ((logPrefix x m).2 * (logPrefix x m).2 / one + 1) * one
          ≤ ((logPrefix x m).2 * (logPrefix x m).2 / one / 2 + 1) * 2 * one :=
        Nat.mul_le_mul_right _ h2
      have hacc : ((logPrefix x m).2 * (logPrefix x m).2 / one / 2 + 1) * 2 * one
          = ((logPrefix x m).2 * (logPrefix x m).2 / one / 2 + 1) * (one * 2) := by
        rw [Nat.mul_assoc, Nat.mul_comm 2 one]
      have hstep : (logPrefix x m).2 * (logPrefix x m).2
          ≤ ((logPrefix x m).2 * (logPrefix x m).2 / one / 2 + 1) * (one * 2) :=
        Nat.le_trans (Nat.le_of_lt h1) (Nat.le_trans h3 (Nat.le_of_eq hacc))
      have down := log_step_down ((logPrefix x m).2)
        ((logPrefix x m).2 * (logPrefix x m).2 / one / 2) 2 (61 - m) hv' hq61 hstep
      rw [logPrefix_fst_bit x m hb, logPrefix_snd_bit x m hb, ← hexpb]
      refine Nat.le_of_mul_le_mul_right ?_ (Nat.two_pow_pos (62 * 2 ^ (61 - m)))
      calc (x + 1) ^ E * 2 ^ (62 * 2 ^ (61 - m)) * 2 ^ (62 * 2 ^ (61 - m))
          = (x + 1) ^ E * 2 ^ (62 * 2 ^ (61 - m) + 62 * 2 ^ (61 - m)) := (splitAA _ _).symm
        _ ≤ (logPrefix x m).2 ^ (2 ^ ((61 - m) + 1))
              * 2 ^ ((logPrefix x m).1 + 62 * E + (2 + m)) := prev
        _ ≤ ((logPrefix x m).2 * (logPrefix x m).2 / one / 2) ^ (2 ^ (61 - m))
              * 2 ^ (62 * 2 ^ (61 - m)) * 2 ^ (2 ^ (61 - m)) * 2
              * 2 ^ ((logPrefix x m).1 + 62 * E + (2 + m)) := Nat.mul_le_mul_right _ down
        _ = ((logPrefix x m).2 * (logPrefix x m).2 / one / 2) ^ (2 ^ (61 - m))
              * (2 ^ (2 ^ (61 - m)) * 2 * 2 ^ ((logPrefix x m).1 + 62 * E + (2 + m)))
              * 2 ^ (62 * 2 ^ (61 - m)) := acG _ _ _ _ _
        _ = ((logPrefix x m).2 * (logPrefix x m).2 / one / 2) ^ (2 ^ (61 - m))
              * 2 ^ (2 ^ (61 - m) + 1 + ((logPrefix x m).1 + 62 * E + (2 + m)))
              * 2 ^ (62 * 2 ^ (61 - m)) := by rw [joinThree]
    · have hv' := (logPrefix_range x hx hx2 (m + 1)).1
      rw [logPrefix_snd_nobit x m hb] at hv'
      have hstep : (logPrefix x m).2 * (logPrefix x m).2
          ≤ ((logPrefix x m).2 * (logPrefix x m).2 / one + 1) * one := Nat.le_of_lt h1
      have down := log_step_down' ((logPrefix x m).2)
        ((logPrefix x m).2 * (logPrefix x m).2 / one) (61 - m) hv' hq61 hstep
      rw [logPrefix_fst_nobit x m hb, logPrefix_snd_nobit x m hb, ← hexpn]
      refine Nat.le_of_mul_le_mul_right ?_ (Nat.two_pow_pos (62 * 2 ^ (61 - m)))
      calc (x + 1) ^ E * 2 ^ (62 * 2 ^ (61 - m)) * 2 ^ (62 * 2 ^ (61 - m))
          = (x + 1) ^ E * 2 ^ (62 * 2 ^ (61 - m) + 62 * 2 ^ (61 - m)) := (splitAA _ _).symm
        _ ≤ (logPrefix x m).2 ^ (2 ^ ((61 - m) + 1))
              * 2 ^ ((logPrefix x m).1 + 62 * E + (2 + m)) := prev
        _ ≤ ((logPrefix x m).2 * (logPrefix x m).2 / one) ^ (2 ^ (61 - m))
              * 2 ^ (62 * 2 ^ (61 - m)) * 2
              * 2 ^ ((logPrefix x m).1 + 62 * E + (2 + m)) := Nat.mul_le_mul_right _ down
        _ = ((logPrefix x m).2 * (logPrefix x m).2 / one) ^ (2 ^ (61 - m))
              * (2 * 2 ^ ((logPrefix x m).1 + 62 * E + (2 + m)))
              * 2 ^ (62 * 2 ^ (61 - m)) := acH _ _ _ _
        _ = ((logPrefix x m).2 * (logPrefix x m).2 / one) ^ (2 ^ (61 - m))
              * 2 ^ (1 + ((logPrefix x m).1 + 62 * E + (2 + m)))
              * 2 ^ (62 * 2 ^ (61 - m)) := by rw [joinTwo]

private theorem log2Ceil_x_ge (s : Nat) (inRange : one ≤ s) : 2 ^ 62 ≤ s / 2 ^ (Nat.log2 s - 62) := by
  have hs0 : s ≠ 0 := by
    have : (0 : Nat) < one := by decide
    omega
  have hL : 62 ≤ Nat.log2 s := (Nat.le_log2 hs0).mpr inRange
  have hle : 2 ^ (Nat.log2 s) ≤ s := Nat.log2_self_le hs0
  refine (Nat.le_div_iff_mul_le (Nat.two_pow_pos _)).mpr ?_
  have e : (2 : Nat) ^ 62 * 2 ^ (Nat.log2 s - 62) = 2 ^ (Nat.log2 s) := by
    rw [← Nat.pow_add]; congr 1; omega
  rw [e]; exact hle

private theorem log2Ceil_x_lt (s : Nat) (inRange : one ≤ s) : s / 2 ^ (Nat.log2 s - 62) < 2 ^ 63 := by
  have hs0 : s ≠ 0 := by
    have : (0 : Nat) < one := by decide
    omega
  have hL : 62 ≤ Nat.log2 s := (Nat.le_log2 hs0).mpr inRange
  have hlt : s < 2 ^ (Nat.log2 s + 1) := Nat.lt_log2_self
  refine Nat.div_lt_of_lt_mul ?_
  have e : (2 : Nat) ^ (Nat.log2 s - 62) * 2 ^ 63 = 2 ^ (Nat.log2 s + 1) := by
    rw [← Nat.pow_add]; congr 1; omega
  rw [e]; exact hlt

private theorem log2Ceil_above_of_exp (s E : Nat) (hE : E = 2 ^ 62) (inRange : one ≤ s) :
    s ^ E ≤ 2 ^ (log2Ceil s + 62 * E) := by
  have hx := log2Ceil_x_ge s inRange
  have hx2 := log2Ceil_x_lt s inRange
  have hpos : (0 : Nat) < 2 ^ (Nat.log2 s - 62) := Nat.two_pow_pos _
  have hlt : s < (s / 2 ^ (Nat.log2 s - 62) + 1) * 2 ^ (Nat.log2 s - 62) :=
    lt_div_succ_mul _ _ hpos
  have rng := logPrefix_range (s / 2 ^ (Nat.log2 s - 62)) hx hx2 62
  have low := logPrefix_lower (s / 2 ^ (Nat.log2 s - 62)) E hE hx hx2 62 (Nat.le_refl _)
  have hz : 62 - 62 = 0 := rfl
  rw [hz, Nat.pow_zero, Nat.pow_one, Nat.mul_one] at low
  have step : (s / 2 ^ (Nat.log2 s - 62) + 1) ^ E * 2 ^ 62
      ≤ 2 ^ ((logPrefix (s / 2 ^ (Nat.log2 s - 62)) 62).1 + 62 * E + (2 + 62)) * 2 ^ 63 := by
    refine Nat.le_trans low ?_
    rw [Nat.mul_comm]
    exact Nat.mul_le_mul_left _ (Nat.le_of_lt rng.2)
  have shrink : (s / 2 ^ (Nat.log2 s - 62) + 1) ^ E
      ≤ 2 ^ ((logPrefix (s / 2 ^ (Nat.log2 s - 62)) 62).1 + 62 * E + 65) := by
    refine Nat.le_of_mul_le_mul_right ?_ (Nat.two_pow_pos 62)
    refine Nat.le_trans step (Nat.le_of_eq ?_)
    rw [← Nat.pow_add, ← Nat.pow_add, log2_shrink_exp]
  have raised : s ^ E
      ≤ (s / 2 ^ (Nat.log2 s - 62) + 1) ^ E * 2 ^ ((Nat.log2 s - 62) * E) := by
    calc s ^ E
        ≤ ((s / 2 ^ (Nat.log2 s - 62) + 1) * 2 ^ (Nat.log2 s - 62)) ^ E :=
          Nat.pow_le_pow_left (Nat.le_of_lt hlt) _
      _ = (s / 2 ^ (Nat.log2 s - 62) + 1) ^ E * (2 ^ (Nat.log2 s - 62)) ^ E :=
          Nat.mul_pow _ _ _
      _ = _ := by rw [← Nat.pow_mul]
  have honeE : one = E := hE.symm
  refine Nat.le_trans raised ?_
  refine Nat.le_trans (Nat.mul_le_mul_right _ shrink) ?_
  rw [← Nat.pow_add, log2Ceil_eq, logSlack, honeE]
  exact Nat.pow_le_pow_right (by decide) (log2_above_exp _ _ _)

/-- `L̂` is an exact upper bound: `s^(2^62) ≤ 2^(L̂(s) + 62·2^62)`. -/
theorem log2Ceil_above_the_real_value (s : Nat) (inRange : one ≤ s) :
    s ^ (2 ^ 62) ≤ 2 ^ (log2Ceil s + 62 * 2 ^ 62) :=
  log2Ceil_above_of_exp s (2 ^ 62) rfl inRange

private theorem log2Ceil_near_of_exp (s E : Nat) (hE : E = 2 ^ 62) (inRange : one ≤ s) :
    2 ^ (log2Ceil s + 62 * E) ≤ s ^ E * 2 ^ 128 := by
  have hx := log2Ceil_x_ge s inRange
  have hx2 := log2Ceil_x_lt s inRange
  have rng := logPrefix_range (s / 2 ^ (Nat.log2 s - 62)) hx hx2 62
  have up := logPrefix_upper (s / 2 ^ (Nat.log2 s - 62)) E hE 62 (Nat.le_refl _)
  have hz : 62 - 62 = 0 := rfl
  rw [hz, Nat.pow_zero, Nat.pow_one, Nat.mul_one] at up
  have shrink : 2 ^ ((logPrefix (s / 2 ^ (Nat.log2 s - 62)) 62).1 + 62 * E)
      ≤ (s / 2 ^ (Nat.log2 s - 62)) ^ E := by
    refine Nat.le_of_mul_le_mul_right ?_ (Nat.two_pow_pos 62)
    refine Nat.le_trans ?_ up
    rw [Nat.mul_comm]
    exact Nat.mul_le_mul_right _ rng.1
  have hxs : s / 2 ^ (Nat.log2 s - 62) * 2 ^ (Nat.log2 s - 62) ≤ s := Nat.div_mul_le_self _ _
  have raised : (s / 2 ^ (Nat.log2 s - 62)) ^ E * 2 ^ ((Nat.log2 s - 62) * E)
      ≤ s ^ E := by
    calc (s / 2 ^ (Nat.log2 s - 62)) ^ E * 2 ^ ((Nat.log2 s - 62) * E)
        = (s / 2 ^ (Nat.log2 s - 62) * 2 ^ (Nat.log2 s - 62)) ^ E := by
          rw [Nat.mul_pow, ← Nat.pow_mul]
      _ ≤ s ^ E := Nat.pow_le_pow_left hxs _
  have combined : 2 ^ ((logPrefix (s / 2 ^ (Nat.log2 s - 62)) 62).1 + 62 * E
        + (Nat.log2 s - 62) * E) ≤ s ^ E := by
    calc 2 ^ ((logPrefix (s / 2 ^ (Nat.log2 s - 62)) 62).1 + 62 * E
            + (Nat.log2 s - 62) * E)
        = 2 ^ ((logPrefix (s / 2 ^ (Nat.log2 s - 62)) 62).1 + 62 * E)
            * 2 ^ ((Nat.log2 s - 62) * E) := Nat.pow_add 2 _ _
      _ ≤ (s / 2 ^ (Nat.log2 s - 62)) ^ E * 2 ^ ((Nat.log2 s - 62) * E) :=
          Nat.mul_le_mul_right _ shrink
      _ ≤ s ^ E := raised
  have honeE : one = E := hE.symm
  calc 2 ^ (log2Ceil s + 62 * E)
      = 2 ^ ((logPrefix (s / 2 ^ (Nat.log2 s - 62)) 62).1 + 62 * E
          + (Nat.log2 s - 62) * E) * 2 ^ 128 := by
        rw [← Nat.pow_add, log2Ceil_eq, logSlack, honeE]
        exact congrArg (2 ^ ·) (log2_near_exp _ _ _)
    _ ≤ s ^ E * 2 ^ 128 := Nat.mul_le_mul_right _ combined

/-- `L̂` overshoots by at most `128` Q62 units (`≤ 2^128` in cleared-exponent form). -/
theorem log2Ceil_near_the_real_value (s : Nat) (inRange : one ≤ s) :
    2 ^ (log2Ceil s + 62 * 2 ^ 62) ≤ s ^ (2 ^ 62) * 2 ^ 128 :=
  log2Ceil_near_of_exp s (2 ^ 62) rfl inRange

/-! ### Exact Downward Soundness of `exp2Neg` -/

private def bitPrefixVal (fq : Nat) : Nat → Nat
  | 0 => 0
  | m + 1 =>
    let prev := bitPrefixVal fq m
    if fq.testBit (61 - m) then prev + 2 ^ (61 - m) else prev

private theorem sub_succ_62 (m : Nat) : 62 - (m + 1) = 61 - m := by omega

private theorem add_sub_62 (k : Nat) (hk : k ≤ 62) : k + (62 - k) = 62 := by omega

private theorem pos_mul_pow_62 (k : Nat) : 1 ≤ 62 * 2 ^ k := by
  have := Nat.two_pow_pos k; omega

private theorem table_power_pow (k E : Nat) (_hk : 1 ≤ k) (hk62 : k ≤ 62) (hE : E = 2 ^ 62) :
    table k ^ E * 2 ^ (2 ^ (62 - k)) ≤ 2 ^ (62 * E) := by
  have base := table_power_bound k hk62
  have hsplit : E = 2 ^ k * 2 ^ (62 - k) := by
    rw [hE, ← Nat.pow_add, add_sub_62 k hk62]
  have h1 : table k ^ E ≤ (2 ^ (62 * 2 ^ k - 1)) ^ (2 ^ (62 - k)) := by
    rw [hsplit, Nat.pow_mul]
    exact Nat.pow_le_pow_left base _
  have h2 : (2 ^ (62 * 2 ^ k - 1)) ^ (2 ^ (62 - k)) * 2 ^ (2 ^ (62 - k)) = 2 ^ (62 * E) := by
    rw [← Nat.pow_mul, ← Nat.pow_add]
    congr 1
    have hpos : 1 ≤ 62 * 2 ^ k := pos_mul_pow_62 k
    have hsub : (62 * 2 ^ k - 1) * 2 ^ (62 - k) + 1 * 2 ^ (62 - k) = 62 * 2 ^ k * 2 ^ (62 - k) := by
      rw [← Nat.add_mul, Nat.sub_add_cancel hpos]
    rw [Nat.one_mul] at hsub
    rw [hsub, Nat.mul_assoc, ← hsplit]
  exact Nat.le_trans (Nat.mul_le_mul_right _ h1) (Nat.le_of_eq h2)

private theorem fracProductPrefix_zero (fq : Nat) : fracProductPrefix fq 0 = one := rfl
private theorem bitPrefixVal_zero (fq : Nat) : bitPrefixVal fq 0 = 0 := rfl

private theorem fracProductPrefix_succ_bit (fq m : Nat) (h : fq.testBit (61 - m) = true) :
    fracProductPrefix fq (m + 1) = fracProductPrefix fq m * table (m + 1) / one := by
  simp only [fracProductPrefix, h, ↓reduceIte]

private theorem fracProductPrefix_succ_nobit (fq m : Nat) (h : fq.testBit (61 - m) = false) :
    fracProductPrefix fq (m + 1) = fracProductPrefix fq m := by
  simp only [fracProductPrefix, h, Bool.false_eq_true, ↓reduceIte]

private theorem bitPrefixVal_succ_bit (fq m : Nat) (h : fq.testBit (61 - m) = true) :
    bitPrefixVal fq (m + 1) = bitPrefixVal fq m + 2 ^ (61 - m) := by
  simp only [bitPrefixVal, h, ↓reduceIte]

private theorem bitPrefixVal_succ_nobit (fq m : Nat) (h : fq.testBit (61 - m) = false) :
    bitPrefixVal fq (m + 1) = bitPrefixVal fq m := by
  simp only [bitPrefixVal, h, Bool.false_eq_true, ↓reduceIte]

private theorem fracProductPrefix_bound (fq E : Nat) (hE : E = 2 ^ 62) :
    ∀ m, m ≤ 62 →
      fracProductPrefix fq m ^ E * 2 ^ (bitPrefixVal fq m) ≤ 2 ^ (62 * E) := by
  intro m
  induction m with
  | zero =>
    intro _
    rw [fracProductPrefix_zero, bitPrefixVal_zero, Nat.pow_zero, Nat.mul_one, one, ← Nat.pow_mul]
    exact Nat.le_refl _
  | succ m ih =>
    intro hm
    have prev := ih (Nat.le_of_succ_le hm)
    cases hb : fq.testBit (61 - m) with
    | true =>
      rw [fracProductPrefix_succ_bit fq m hb, bitPrefixVal_succ_bit fq m hb]
      have hdiv : fracProductPrefix fq m * table (m + 1) / one * one ≤
          fracProductPrefix fq m * table (m + 1) := Nat.div_mul_le_self _ _
      have hpow : (fracProductPrefix fq m * table (m + 1) / one) ^ E * 2 ^ (62 * E) ≤
          fracProductPrefix fq m ^ E * table (m + 1) ^ E := by
        have honePow : one ^ E = 2 ^ (62 * E) := by rw [one, ← Nat.pow_mul]
        calc (fracProductPrefix fq m * table (m + 1) / one) ^ E * 2 ^ (62 * E)
            = ((fracProductPrefix fq m * table (m + 1) / one) * one) ^ E := by
              rw [Nat.mul_pow, honePow]
          _ ≤ (fracProductPrefix fq m * table (m + 1)) ^ E := Nat.pow_le_pow_left hdiv _
          _ = fracProductPrefix fq m ^ E * table (m + 1) ^ E := Nat.mul_pow _ _ _
      have htab := table_power_pow (m + 1) E (Nat.succ_pos m) hm hE
      rw [sub_succ_62 m] at htab
      refine Nat.le_of_mul_le_mul_right ?_ (Nat.two_pow_pos (62 * E))
      calc (fracProductPrefix fq m * table (m + 1) / one) ^ E
              * 2 ^ (bitPrefixVal fq m + 2 ^ (61 - m)) * 2 ^ (62 * E)
          = (fracProductPrefix fq m * table (m + 1) / one) ^ E
              * (2 ^ (bitPrefixVal fq m) * 2 ^ (2 ^ (61 - m))) * 2 ^ (62 * E) := by
            rw [Nat.pow_add]
        _ = ((fracProductPrefix fq m * table (m + 1) / one) ^ E * 2 ^ (62 * E))
              * (2 ^ (bitPrefixVal fq m) * 2 ^ (2 ^ (61 - m))) := ac4Swap _ _ _ _
        _ ≤ (fracProductPrefix fq m ^ E * table (m + 1) ^ E)
              * (2 ^ (bitPrefixVal fq m) * 2 ^ (2 ^ (61 - m))) := Nat.mul_le_mul_right _ hpow
        _ = (fracProductPrefix fq m ^ E * 2 ^ (bitPrefixVal fq m))
              * (table (m + 1) ^ E * 2 ^ (2 ^ (61 - m))) := ac4Pair _ _ _ _
        _ ≤ 2 ^ (62 * E) * 2 ^ (62 * E) := Nat.mul_le_mul prev htab
    | false =>
      rw [fracProductPrefix_succ_nobit fq m hb, bitPrefixVal_succ_nobit fq m hb]
      exact prev

private theorem mod_two_pow_succ (a b m : Nat) :
    (2 * a + b % 2) % 2 ^ (m + 1) = 2 * (a % 2 ^ m) + b % 2 := by
  have hdm := Nat.div_add_mod a (2 ^ m)
  have hlt1 : a % 2 ^ m < 2 ^ m := Nat.mod_lt _ (Nat.two_pow_pos m)
  have hlt2 : b % 2 < 2 := Nat.mod_lt _ (by decide)
  have hrem : 2 * (a % 2 ^ m) + b % 2 < 2 * 2 ^ m := by omega
  have hdecomp : 2 * a + b % 2 =
      (2 * 2 ^ m) * (a / 2 ^ m) + (2 * (a % 2 ^ m) + b % 2) := by
    calc 2 * a + b % 2
        = 2 * (2 ^ m * (a / 2 ^ m) + a % 2 ^ m) + b % 2 := by rw [hdm]
      _ = _ := by rw [Nat.mul_add, ← Nat.mul_assoc, Nat.add_assoc]
  rw [Nat.pow_succ, Nat.mul_comm (2 ^ m) 2, hdecomp, Nat.mul_add_mod, Nat.mod_eq_of_lt hrem]

private theorem bitPrefixVal_eq_mod (fq : Nat) :
    ∀ m, m ≤ 62 → bitPrefixVal fq m = (fq / 2 ^ (62 - m)) % 2 ^ m * 2 ^ (62 - m) := by
  intro m
  induction m with
  | zero =>
    intro _
    rw [bitPrefixVal, Nat.pow_zero, Nat.mod_one, Nat.zero_mul]
  | succ m ih =>
    intro hm
    have prev := ih (Nat.le_of_succ_le hm)
    simp only [bitPrefixVal]
    rw [prev]
    have hq : 62 - m = (61 - m) + 1 := by omega
    have hq2 : 62 - (m + 1) = 61 - m := by omega
    rw [hq, hq2]
    have hdiv : fq / 2 ^ (61 - m) = 2 * (fq / 2 ^ ((61 - m) + 1)) + (fq / 2 ^ (61 - m)) % 2 := by
      rw [Nat.pow_succ, ← Nat.div_div_eq_div_mul]
      have := Nat.div_add_mod (fq / 2 ^ (61 - m)) 2
      omega
    have htb : fq.testBit (61 - m) = decide ((fq / 2 ^ (61 - m)) % 2 = 1) :=
      Nat.testBit_eq_decide_div_mod_eq
    have hmod_step : (fq / 2 ^ (61 - m)) % 2 ^ (m + 1) =
        2 * ((fq / 2 ^ ((61 - m) + 1)) % 2 ^ m) + (fq / 2 ^ (61 - m)) % 2 := by
      calc (fq / 2 ^ (61 - m)) % 2 ^ (m + 1)
          = (2 * (fq / 2 ^ ((61 - m) + 1)) + (fq / 2 ^ (61 - m)) % 2) % 2 ^ (m + 1) :=
            congrArg (· % 2 ^ (m + 1)) hdiv
        _ = 2 * ((fq / 2 ^ ((61 - m) + 1)) % 2 ^ m) + (fq / 2 ^ (61 - m)) % 2 :=
            mod_two_pow_succ (fq / 2 ^ ((61 - m) + 1)) (fq / 2 ^ (61 - m)) m
    rw [hmod_step, htb]
    have hbitLt : (fq / 2 ^ (61 - m)) % 2 < 2 := Nat.mod_lt _ (by decide)
    by_cases h1 : (fq / 2 ^ (61 - m)) % 2 = 1
    · simp only [h1, decide_true, ↓reduceIte]
      rw [Nat.add_mul, Nat.one_mul]
      congr 1
      rw [Nat.pow_succ, Nat.mul_comm (2 ^ (61 - m)) 2, ← Nat.mul_assoc, Nat.mul_comm _ 2]
    · have h0 : (fq / 2 ^ (61 - m)) % 2 = 0 := by omega
      simp only [h0, show ¬ (0 = 1) by decide, decide_false, Bool.false_eq_true, ↓reduceIte,
        Nat.add_zero]
      rw [Nat.pow_succ, Nat.mul_comm (2 ^ (61 - m)) 2, ← Nat.mul_assoc, Nat.mul_comm _ 2]

private theorem le_of_pow_le_pow_pos {x y N : Nat} (hN : 0 < N) (h : x ^ N ≤ y ^ N) : x ≤ y := by
  by_cases hle : x ≤ y
  · exact hle
  · exfalso
    have hlt : y < x := by omega
    have hpow : y ^ N < x ^ N := Nat.pow_lt_pow_left hlt (Nat.ne_of_gt hN)
    omega

private theorem fq_lt_one (b d : Nat) (positive : 0 < b) (admitted : b ≤ 2 ^ 62) :
    (d % b * one + b - 1) / b < 2 ^ 62 := by
  have hr : d % b < b := Nat.mod_lt d positive
  have hb1 : b - 1 < one := by unfold one; omega
  refine Nat.div_lt_of_lt_mul ?_
  change d % b * one + b - 1 < b * one
  have h1 : d % b * one ≤ (b - 1) * one := Nat.mul_le_mul_right _ (by omega)
  have h2 : (b - 1) * one + one = b * one := by
    rw [← Nat.add_one_mul]; congr 1; omega
  have h3 : d % b * one + b - 1 = d % b * one + (b - 1) := by omega
  omega

private theorem ceil_div_mul_ge (b d : Nat) (positive : 0 < b) :
    d % b * 2 ^ 62 ≤ (d % b * one + b - 1) / b * b := by
  change d % b * one ≤ (d % b * one + b - 1) / b * b
  generalize d % b * one = x
  have hdm := Nat.div_add_mod (x + b - 1) b
  have hmod : (x + b - 1) % b < b := Nat.mod_lt _ positive
  rw [Nat.mul_comm]
  omega

private theorem exp2Neg_below_of_exp (b d E : Nat) (hE : E = 2 ^ 62)
    (positive : 0 < b) (admitted : b ≤ 2 ^ 62) (inRange : d ≤ 62 * b) :
    exp2Neg b d ^ b ≤ 2 ^ (62 * b - d) := by
  unfold exp2Neg
  dsimp only
  split
  · simp [Nat.one_pow]
    exact Nat.one_le_two_pow
  · rename_i hnLt
    by_cases h1 : 1 ≤ fracProduct ((d % b * one + b - 1) / b) / 2 ^ (d / b)
    · rw [Nat.max_eq_right h1]
      let fq := (d % b * one + b - 1) / b
      have hfqLt : fq < 2 ^ 62 := fq_lt_one b d positive admitted
      have hbits : bitPrefixVal fq 62 = fq := by
        rw [bitPrefixVal_eq_mod fq 62 (Nat.le_refl 62)]
        simp [Nat.mod_eq_of_lt hfqLt]
      have hfp : fracProduct fq ^ E * 2 ^ fq ≤ 2 ^ (62 * E) := by
        have hraw := fracProductPrefix_bound fq E hE 62 (Nat.le_refl 62)
        rw [hbits] at hraw
        exact hraw
      have hceil : d % b * E ≤ fq * b := by
        rw [hE]; exact ceil_div_mul_ge b d positive
      have hdEq : b * (d / b) + d % b = d := Nat.div_add_mod d b
      have hshift : fracProduct fq / 2 ^ (d / b) * 2 ^ (d / b) ≤ fracProduct fq :=
        Nat.div_mul_le_self _ _
      have hEpos : 0 < E := by rw [hE]; exact Nat.two_pow_pos 62
      have hraised : ((fracProduct fq / 2 ^ (d / b)) ^ b) ^ E ≤
          (2 ^ (62 * b - d)) ^ E := by
        refine Nat.le_of_mul_le_mul_right ?_ (Nat.two_pow_pos (d * E))
        have hrhs : (2 ^ (62 * b - d)) ^ E * 2 ^ (d * E) = 2 ^ (62 * E * b) := by
          rw [← Nat.pow_mul, ← Nat.pow_add]
          congr 1
          rw [← Nat.add_mul, Nat.sub_add_cancel inRange, Nat.mul_right_comm]
        rw [hrhs]
        have hde : d * E = (d / b) * (b * E) + d % b * E := by
          calc d * E
              = (b * (d / b) + d % b) * E := congrArg (· * E) hdEq.symm
            _ = b * (d / b) * E + d % b * E := Nat.add_mul _ _ _
            _ = b * ((d / b) * E) + d % b * E := by rw [Nat.mul_assoc]
            _ = (d / b) * (b * E) + d % b * E := by rw [Nat.mul_left_comm b (d / b)]
        calc ((fracProduct fq / 2 ^ (d / b)) ^ b) ^ E * 2 ^ (d * E)
            = ((fracProduct fq / 2 ^ (d / b)) ^ (b * E) * (2 ^ (d / b)) ^ (b * E))
                * 2 ^ (d % b * E) := by
              rw [hde, Nat.pow_add, ← Nat.pow_mul (fracProduct fq / 2 ^ (d / b)), Nat.pow_mul 2,
                ← Nat.mul_assoc]
          _ = (fracProduct fq / 2 ^ (d / b) * 2 ^ (d / b)) ^ (b * E) * 2 ^ (d % b * E) := by
              rw [← Nat.mul_pow]
          _ ≤ fracProduct fq ^ (b * E) * 2 ^ (d % b * E) :=
              Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hshift _)
          _ ≤ fracProduct fq ^ (b * E) * 2 ^ (fq * b) :=
              Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hceil)
          _ = (fracProduct fq ^ E * 2 ^ fq) ^ b := by
              rw [Nat.mul_comm b E, Nat.pow_mul, Nat.pow_mul, ← Nat.mul_pow]
          _ ≤ (2 ^ (62 * E)) ^ b := Nat.pow_le_pow_left hfp b
          _ = 2 ^ (62 * E * b) := by rw [← Nat.pow_mul]
      exact le_of_pow_le_pow_pos hEpos hraised
    · have hle1 : fracProduct ((d % b * one + b - 1) / b) / 2 ^ (d / b) ≤ 1 := by omega
      rw [Nat.max_eq_left hle1, Nat.one_pow]
      exact Nat.one_le_two_pow

/-- **Exact downward bound for `exp2Neg`** (`Ê(d)^b ≤ 2^(62b − d)` for `0 < b ≤ 2^62`, `d ≤ 62b`). -/
theorem exp2Neg_below_the_real_value (b d : Nat) (positive : 0 < b)
    (admitted : b ≤ 2 ^ 62) (inRange : d ≤ 62 * b) :
    exp2Neg b d ^ b ≤ 2 ^ (62 * b - d) :=
  exp2Neg_below_of_exp b d (2 ^ 62) rfl positive admitted inRange

/-! ## 4. Non-Uniform Rational B-Splines (Degrees `0..3`, Interior Knot Multiplicity) & Carathéodory Hull -/

/-- Exact Q62 normalization of a non-negative list to sum identically to `target` (`one = 2^62`). -/
def normalizeToTarget (weights : List Nat) (target : Nat) : List Nat :=
  match weights with
  | [] => []
  | w :: ws =>
    let total := (w :: ws).sum
    if total = 0 then
      let k := (w :: ws).length
      let base := target / k
      let rem := target - base * k
      (base + rem) :: List.replicate ws.length base
    else
      let scaled := (w :: ws).map fun x => x * target / total
      let rem := target - scaled.sum
      match scaled with
      | [] => []
      | s0 :: ss => (s0 + rem) :: ss

private theorem sum_replicate (n v : Nat) : (List.replicate n v).sum = n * v := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.replicate_succ, ih, Nat.succ_mul]; omega

theorem normalizeToTarget_sum {weights : List Nat} {target : Nat} (hne : 0 < weights.length) :
    (normalizeToTarget weights target).sum = target := by
  cases weights with
  | nil => simp at hne
  | cons w ws =>
    simp only [normalizeToTarget]
    split
    · rename_i hzero
      simp only [List.sum_cons, sum_replicate, List.length_cons]
      have hdiv : target / (ws.length + 1) * (ws.length + 1) ≤ target := Nat.div_mul_le_self _ _
      have hmul : target / (ws.length + 1) * (ws.length + 1) =
          target / (ws.length + 1) + ws.length * (target / (ws.length + 1)) := by
        rw [Nat.mul_comm, Nat.succ_mul]; omega
      omega
    · rename_i hnz
      have hpos : 0 < (w :: ws).sum := by omega
      have hle : ((w :: ws).map fun x => x * target / (w :: ws).sum).sum ≤ target := by
        have h1 := sum_map_div_le (w :: ws) target (w :: ws).sum
        rw [Nat.mul_div_cancel_left target hpos] at h1
        exact h1
      simp only [List.map_cons, List.sum_cons] at hle ⊢
      omega

theorem normalizeToTarget_length (weights : List Nat) (target : Nat) :
    (normalizeToTarget weights target).length = weights.length := by
  cases weights with
  | nil => rfl
  | cons w ws =>
    simp only [normalizeToTarget]
    split <;> simp

/-- Non-uniform rational B-spline (NURBS) specification supporting degrees `0..3` and interior
knot multiplicity (`knots[i] ≤ knots[i+1]`). Setting all `weights = 1` gives standard non-uniform B-splines. -/
structure NurbsSpec where
  degree : Nat
  knots : List Int
  weights : List Nat
  deriving DecidableEq, Repr

def NurbsSpec.numLegs (spec : NurbsSpec) : Nat :=
  spec.knots.length - spec.degree - 1

def NurbsSpec.valid (spec : NurbsSpec) : Bool :=
  decide (spec.degree ≤ 3) &&
  decide (0 < spec.numLegs) &&
  decide (spec.knots.length = spec.numLegs + spec.degree + 1) &&
  decide (spec.weights.length = spec.numLegs) &&
  decide (intAt spec.knots spec.degree < intAt spec.knots spec.numLegs) &&
  spec.weights.all (fun w => decide (0 < w)) &&
  (List.range (spec.knots.length - 1)).all (fun i =>
    decide (intAt spec.knots i ≤ intAt spec.knots (i + 1))) &&
  -- Schoenberg–Whitney non-degeneracy: every basis leg has strictly positive support `[t_i, t_{i+d+1})`.
  (List.range spec.numLegs).all (fun i =>
    decide (intAt spec.knots i < intAt spec.knots (i + spec.degree + 1))) &&
  -- Clamped endpoints: `knots[0..=d]` all equal `domainMin` and `knots[legs..=legs+d]` all equal `domainMax`.
  (List.range (spec.degree + 1)).all (fun i =>
    decide (intAt spec.knots i = intAt spec.knots spec.degree) &&
    decide (intAt spec.knots (spec.numLegs + i) = intAt spec.knots spec.numLegs))

private def findKnotSpan (knots : List Int) (d kCount : Nat) (x : Int) : Nat :=
  let hi := intAt knots kCount
  if hi ≤ x then
    (List.range (kCount - d)).foldl
      (fun span off =>
        let idx := d + off
        if intAt knots idx < intAt knots (idx + 1) then idx else span)
      d
  else
    (List.range (kCount - d)).foldl
      (fun span off =>
        let idx := d + off
        if intAt knots idx ≤ x ∧ x < intAt knots (idx + 1) then idx else span)
      d

/-- Exact integer Q62 Cox–de Boor recursion step from degree `p - 1` to degree `p` (handling
zero-length spans from interior knot multiplicity by the standard `0 / 0 = 0` convention). -/
private def coxDeBoorStep (knots : List Int) (x : Int) (p : Nat) (prev : List Nat) : List Nat :=
  let nextLen := prev.length - 1
  (List.range nextLen).map fun i =>
    let denL := intAt knots (i + p) - intAt knots i
    let termL :=
      if 0 < denL then
        let num := x - intAt knots i
        if 0 ≤ num then (num.toNat * valueAt prev i) / denL.toNat else 0
      else 0
    let denR := intAt knots (i + p + 1) - intAt knots (i + 1)
    let termR :=
      if 0 < denR then
        let num := intAt knots (i + p + 1) - x
        if 0 ≤ num then (num.toNat * valueAt prev (i + 1)) / denR.toNat else 0
      else 0
    termL + termR

/-- Exact integer Q62 Non-Uniform B-Spline basis `N_{0..K-1, d}(x)` (degrees `0..3` with interior
knot multiplicity). -/
def bsplineBasisQ62 (knots : List Int) (degree : Nat) (xRaw : Int) : List Nat :=
  let kCount := knots.length - degree - 1
  if kCount = 0 then []
  else
    let lo := intAt knots degree
    let hi := intAt knots kCount
    let x := if xRaw < lo then lo else if hi < xRaw then hi else xRaw
    let span := findKnotSpan knots degree kCount x
    let init := (List.range (kCount + degree)).map fun i => if i = span then one else 0
    let final := (List.range degree).foldl (fun acc p => coxDeBoorStep knots x (p + 1) acc) init
    normalizeToTarget (final.take kCount) one

/-- Exact integer Q62 Non-Uniform Rational B-Spline (NURBS) basis `R_i(x) = w_i N_i(x) / ∑ w_j N_j(x)`. -/
def nurbsBasisQ62 (spec : NurbsSpec) (xRaw : Int) : List Nat :=
  let b := bsplineBasisQ62 spec.knots spec.degree xRaw
  let weighted := List.zipWith (· * ·) b spec.weights
  normalizeToTarget weighted one

theorem bsplineBasisQ62_sum_eq_one (knots : List Int) (degree : Nat) (xRaw : Int)
    (hpos : 0 < knots.length - degree - 1) :
    (bsplineBasisQ62 knots degree xRaw).sum = one := by
  unfold bsplineBasisQ62
  have hne : knots.length - degree - 1 ≠ 0 := Nat.ne_of_gt hpos
  simp only [hne, ↓reduceIte]
  have hlenStep : ∀ (p : Nat) (xs : List Nat),
      (coxDeBoorStep knots (if xRaw < intAt knots degree then intAt knots degree
        else if intAt knots (knots.length - degree - 1) < xRaw then intAt knots (knots.length - degree - 1)
        else xRaw) p xs).length = xs.length - 1 := by
    intro p xs; simp [coxDeBoorStep]
  have hlenFold : ∀ (m : Nat) (xs : List Nat),
      ((List.range m).foldl (fun acc p => coxDeBoorStep knots
        (if xRaw < intAt knots degree then intAt knots degree
         else if intAt knots (knots.length - degree - 1) < xRaw then intAt knots (knots.length - degree - 1)
         else xRaw) (p + 1) acc) xs).length = xs.length - m := by
    intro m
    induction m with
    | zero => intro xs; simp
    | succ m ih =>
      intro xs
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, hlenStep, ih]
      omega
  refine normalizeToTarget_sum ?_
  rw [List.length_take, hlenFold, List.length_map, List.length_range]
  omega

theorem nurbsBasisQ62_sum_eq_one (spec : NurbsSpec) (xRaw : Int)
    (hpos : 0 < spec.numLegs) (hw : spec.weights.length = spec.numLegs) :
    (nurbsBasisQ62 spec xRaw).sum = one := by
  unfold nurbsBasisQ62
  refine normalizeToTarget_sum ?_
  rw [List.length_zipWith, hw]
  unfold bsplineBasisQ62 NurbsSpec.numLegs at *
  have hne : spec.knots.length - spec.degree - 1 ≠ 0 := Nat.ne_of_gt hpos
  simp only [hne, ↓reduceIte, normalizeToTarget_length, List.length_take]
  have hlenStep : ∀ (p : Nat) (xs : List Nat),
      (coxDeBoorStep spec.knots
        (if xRaw < intAt spec.knots spec.degree then intAt spec.knots spec.degree
         else if intAt spec.knots (spec.knots.length - spec.degree - 1) < xRaw then intAt spec.knots (spec.knots.length - spec.degree - 1)
         else xRaw) p xs).length = xs.length - 1 := by
    intro p xs; simp [coxDeBoorStep]
  have hlenFold : ∀ (m : Nat) (xs : List Nat),
      ((List.range m).foldl (fun acc p => coxDeBoorStep spec.knots
        (if xRaw < intAt spec.knots spec.degree then intAt spec.knots spec.degree
         else if intAt spec.knots (spec.knots.length - spec.degree - 1) < xRaw then intAt spec.knots (spec.knots.length - spec.degree - 1)
         else xRaw) (p + 1) acc) xs).length = xs.length - m := by
    intro m
    induction m with
    | zero => intro xs; simp
    | succ m ih =>
      intro xs
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, hlenStep, ih]
      omega
  rw [hlenFold, List.length_map, List.length_range]
  omega

/-- Interior knot multiplicity KAT: degree-2 clamped NURBS with double interior knot at `10`
(`[0, 0, 0, 10, 10, 20, 20, 20]`, `5` legs, `C^0` kink at `10`) sums identically to `one = 2^62`. -/
theorem nurbs_interior_multiplicity_unity :
    let spec : NurbsSpec := ⟨2, [0, 0, 0, 10, 10, 20, 20, 20], [1, 2, 3, 2, 1]⟩
    spec.valid = true ∧
    (nurbsBasisQ62 spec 0).sum = one ∧
    (nurbsBasisQ62 spec 5).sum = one ∧
    (nurbsBasisQ62 spec 10).sum = one ∧
    (nurbsBasisQ62 spec 15).sum = one ∧
    (nurbsBasisQ62 spec 20).sum = one := by
  kernel_decide

/-! ### Explicit-State Hull Potential vs. Basis-Leg Potential (Exact `M` vs `K` Loss Bounds) -/

/-- Dealer claim inventory evaluated at an explicit outcome state with Q62 basis payoff `pay`. -/
def stateInventory (pay : List Nat) (inv : List Nat) : Nat :=
  (List.zipWith (· * ·) inv pay).sum / one

private theorem zipWith_shift_sum : ∀ (inv pay : List Nat) (t : Nat),
    inv.length = pay.length →
    (List.zipWith (· * ·) (shift inv t) pay).sum =
      (List.zipWith (· * ·) inv pay).sum + t * pay.sum
  | [], [], _, _ => by simp [shift]
  | _ :: _, [], _, hlen => by simp at hlen
  | [], _ :: _, _, hlen => by simp at hlen
  | v :: vs, p :: ps, t, hlen => by
    simp only [shift, List.map_cons, List.zipWith_cons_cons, List.sum_cons]
    have ih := zipWith_shift_sum vs ps t (Nat.succ.inj hlen)
    simp only [shift] at ih
    rw [ih, Nat.add_mul, Nat.mul_add]
    omega

theorem stateInventory_shift (pay inv : List Nat) (t : Nat)
    (hlen : inv.length = pay.length) (hunity : pay.sum = one) :
    stateInventory pay (shift inv t) = stateInventory pay inv + t := by
  unfold stateInventory
  rw [zipWith_shift_sum inv pay t hlen, hunity]
  have honePos : 0 < one := by decide
  rw [Nat.add_mul_div_right _ _ honePos]

/-- Explicit-state Q62 LMSR potential over `M = payoffs.length` discrete outcome states. -/
def hullLmsrValue (b : Nat) (payoffs : List (List Nat)) (inv : List Nat) : Int :=
  lmsrValue b (payoffs.map fun pay => stateInventory pay inv)

theorem hullLmsrValue_shift (b : Nat) (payoffs : List (List Nat)) (inv : List Nat) (t : Nat)
    (hne : 0 < payoffs.length)
    (halign : ∀ pay ∈ payoffs, inv.length = pay.length ∧ pay.sum = one) :
    hullLmsrValue b payoffs (shift inv t) = hullLmsrValue b payoffs inv + t := by
  unfold hullLmsrValue
  have hmap : payoffs.map (fun pay => stateInventory pay (shift inv t)) =
      shift (payoffs.map fun pay => stateInventory pay inv) t := by
    simp only [shift, List.map_map]
    apply List.map_congr_left
    intro pay hmem
    obtain ⟨hl, hu⟩ := halign pay hmem
    exact stateInventory_shift pay inv t hl hu
  rw [hmap]
  exact lmsrValue_shift b _ t (by simpa using hne)

theorem hullLmsrValue_dominated_state (b : Nat) (payoffs : List (List Nat)) (inv : List Nat)
    (m : Nat) (hm : m < payoffs.length) :
    hullLmsrValue b payoffs inv ≤
      (stateInventory (payoffs[m]'hm) inv : Int) := by
  unfold hullLmsrValue
  have hdom := lmsrValue_dominated b (payoffs.map fun pay => stateInventory pay inv) m (by simpa using hm)
  simpa [valueAt, hm] using hdom

private theorem zipWith_replicate_zero_sum : ∀ (n : Nat) (pay : List Nat),
    (List.zipWith (· * ·) (List.replicate n 0) pay).sum = 0
  | 0, _ => by simp
  | _ + 1, [] => by simp
  | n + 1, _ :: ps => by
    simp only [List.replicate_succ, List.zipWith_cons_cons, List.sum_cons, Nat.zero_mul, Nat.zero_add]
    exact zipWith_replicate_zero_sum n ps

private theorem map_stateInventory_replicate_zero (legCount : Nat) :
    ∀ (payoffs : List (List Nat)),
      payoffs.map (fun pay => stateInventory pay (List.replicate legCount 0)) =
        List.replicate payoffs.length 0
  | [] => rfl
  | p :: ps => by
    simp only [List.map_cons, List.length_cons, List.replicate_succ,
      map_stateInventory_replicate_zero legCount ps]
    congr 1
    simp [stateInventory, zipWith_replicate_zero_sum]

/-- **Exact `M`-state bounded loss** (`ceil(b * log2Ceil(M * 2^62) / 2^62)`): when the dealer evaluates
its Q62 LMSR potential over `M = payoffs.length` explicit outcome states, worst-case sponsor loss
at every state `m < M` is bounded by `subsidyOf b M` (distinct from `K`-leg `subsidyOf b K`).

**Cash-sufficiency boundary (leg-dominated vs. hull-state potentials):** `solvent` above derives
`f.debit ≤ s.cash` automatically for leg-dominated potentials because a normalized next inventory
has some coordinate `j` with `inv[j] = 0`, forcing `P.value next ≤ 0`. For `hullLmsrValue` over
smooth NURBS states, every explicit state `m` can remain strictly positive (`stateInventory > 0`)
even when one basis leg is `0`, so dealer value can sit in claims rather than free cash; accordingly,
the runtime transition enforces an explicit `effective_debit ≤ s.cash` cash check alongside
`hull_bounded_loss`. -/
theorem hull_bounded_loss (b : Nat) (payoffs : List (List Nat)) (deposit : Int) (legCount : Nat)
    (invAfter : List Nat) (cashAfter : Int)
    (hmono : deposit + hullLmsrValue b payoffs (List.replicate legCount 0) ≤
      cashAfter + hullLmsrValue b payoffs invAfter)
    (m : Nat) (hm : m < payoffs.length) :
    deposit - (cashAfter + (stateInventory (payoffs[m]'hm) invAfter : Int)) ≤
      (subsidyOf b payoffs.length : Int) := by
  have hinit : hullLmsrValue b payoffs (List.replicate legCount 0) = -(subsidyOf b payoffs.length : Int) := by
    unfold hullLmsrValue
    rw [map_stateInventory_replicate_zero legCount payoffs]
    have hsub := subsidy_is_the_founding_cost b payoffs.length
    simp only [Potential.subsidy, lmsrPotential] at hsub
    omega
  have hdom := hullLmsrValue_dominated_state b payoffs invAfter m hm
  rw [hinit] at hmono
  omega

/-! ### Carathéodory `checkHullPriceCert` & Degree-2 B-Spline Dutch-Book Refutation -/

def totalInt {α : Type} (xs : List α) (f : α → Int) : Int := (xs.map f).sum

private theorem totalInt_le {α : Type} (xs : List α) (f g : α → Int)
    (h : ∀ x ∈ xs, f x ≤ g x) : totalInt xs f ≤ totalInt xs g := by
  induction xs with
  | nil => exact Int.le_refl _
  | cons x xs ih =>
    exact Int.add_le_add (h x List.mem_cons_self) (ih fun y hy => h y (List.mem_cons_of_mem x hy))

private theorem totalInt_congr {α : Type} (xs : List α) {f g : α → Int}
    (h : ∀ x ∈ xs, f x = g x) : totalInt xs f = totalInt xs g :=
  Int.le_antisymm (totalInt_le _ _ _ fun x hx => by rw [h x hx]; omega)
    (totalInt_le _ _ _ fun x hx => by rw [h x hx]; omega)

private theorem totalInt_add {α : Type} (xs : List α) (f g : α → Int) :
    totalInt xs (fun x => f x + g x) = totalInt xs f + totalInt xs g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change (f x + g x) + totalInt xs _ = (f x + totalInt xs f) + (g x + totalInt xs g)
    rw [ih]; omega

private theorem totalInt_zero {α : Type} (xs : List α) : totalInt xs (fun _ => 0) = 0 := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => exact (Int.zero_add _).trans ih

private theorem totalInt_scale {α : Type} (xs : List α) (a : Int) (f : α → Int) :
    totalInt xs (fun x => a * f x) = a * totalInt xs f := by
  induction xs with
  | nil => exact (Int.mul_zero _).symm
  | cons x xs ih =>
    change a * f x + totalInt xs _ = a * (f x + totalInt xs f)
    rw [ih, Int.mul_add]

private theorem totalInt_exchange {α β : Type} (xs : List α) (ys : List β) (f : α → β → Int) :
    totalInt xs (fun x => totalInt ys (f x)) = totalInt ys (fun y => totalInt xs (fun x => f x y)) := by
  induction xs with
  | nil => exact (totalInt_zero ys).symm
  | cons x xs ih =>
    change totalInt ys (f x) + totalInt xs _ = totalInt ys (fun y => f x y + totalInt xs _)
    rw [ih, totalInt_add]

/-- Support atom `(world, weight)` of a Carathéodory convex-hull price witness. -/
structure HullAtom (W : Type) where
  world : W
  weight : Nat
  deriving DecidableEq, Repr

/-- Exact $O(k \cdot \text{dim})$ Carathéodory convex-hull price certificate: verifies `p ∈ conv{ payoff(w) }`
using at most `k` positive-weight support worlds. -/
def checkHullPriceCert {W : Type} (payoff : W → Nat → Int) (p : List Int) (k : Nat)
    (atoms : List (HullAtom W)) : Bool :=
  let mass := totalInt atoms (fun a => (a.weight : Int))
  decide (atoms.length ≤ k ∧ 0 < mass) && atoms.all (fun a => decide (0 < a.weight)) &&
  (List.range p.length).all fun j =>
    decide (mass * intAt p j = totalInt atoms fun a => (a.weight : Int) * payoff a.world j)

/-- **Carathéodory No-Dutch-Book Theorem**: any price vector `p` certified by `checkHullPriceCert`
assigns non-negative cost to every state-by-state non-negative portfolio `position`. -/
theorem hull_no_dutch_book {W : Type} {payoff : W → Nat → Int} {p : List Int} {k : Nat}
    {atoms : List (HullAtom W)}
    (ok : checkHullPriceCert payoff p k atoms = true) (position : Nat → Int)
    (safe : ∀ w, 0 ≤ totalInt (List.range p.length) (fun j => position j * payoff w j)) :
    0 ≤ totalInt (List.range p.length) (fun j => position j * intAt p j) := by
  simp only [checkHullPriceCert, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at ok
  let mass := totalInt atoms fun a => (a.weight : Int)
  let js := List.range p.length
  have he : mass * totalInt js (fun j => position j * intAt p j) =
      totalInt atoms (fun a => (a.weight : Int) * totalInt js (fun j => position j * payoff a.world j)) := calc
    _ = totalInt js (fun j => totalInt atoms (fun a => (a.weight : Int) * (position j * payoff a.world j))) := by
      rw [← totalInt_scale]; apply totalInt_congr; intro j hj
      rw [Int.mul_left_comm, show mass * intAt p j = _ from ok.2 j hj, ← totalInt_scale]
      apply totalInt_congr; intro a _; exact Int.mul_left_comm ..
    _ = _ := by rw [totalInt_exchange]; apply totalInt_congr; intro a _; apply totalInt_scale
  have hn := totalInt_le atoms (fun _ => 0)
    (fun a => (a.weight : Int) * totalInt js (fun j => position j * payoff a.world j))
    (fun a _ => Int.mul_nonneg (by omega) (safe a.world))
  rw [totalInt_zero, ← he] at hn
  exact Int.nonneg_of_mul_nonneg_right hn ok.1.1.2

/-- NURBS instantiation of `hull_no_dutch_book`: any price certified over a `NurbsSpec` basis is
free of Dutch-book arbitrage across all domain states `x : Int`. -/
theorem nurbs_hull_no_dutch_book (spec : NurbsSpec) {p : List Int} {k : Nat}
    {atoms : List (HullAtom Int)}
    (ok : checkHullPriceCert (fun x j => (valueAt (nurbsBasisQ62 spec x) j : Int)) p k atoms = true)
    (position : Nat → Int)
    (safe : ∀ x : Int, 0 ≤ totalInt (List.range p.length)
      (fun j => position j * (valueAt (nurbsBasisQ62 spec x) j : Int))) :
    0 ≤ totalInt (List.range p.length) (fun j => position j * intAt p j) :=
  hull_no_dutch_book ok position safe

/-- Rounded `< 1` ULP Carathéodory convex-hull price certificate (exact mirror of Rust
`check_hull_price_cert_ulp`): verifies `|mass * p[j] - ∑_r w_r * payoff(w_r, j)| < mass` for
every leg `j`. -/
def checkHullPriceCertUlp {W : Type} (payoff : W → Nat → Int) (p : List Int) (k : Nat)
    (atoms : List (HullAtom W)) : Bool :=
  let mass := totalInt atoms (fun a => (a.weight : Int))
  decide (atoms.length ≤ k ∧ 0 < mass) && atoms.all (fun a => decide (0 < a.weight)) &&
  (List.range p.length).all fun j =>
    decide (((mass * intAt p j - totalInt atoms (fun a => (a.weight : Int) * payoff a.world j)).natAbs : Int) < mass)

private theorem mul_err_ge_neg_abs_mul (x e m : Int) (he : (e.natAbs : Int) ≤ m) :
    -(m * (x.natAbs : Int)) ≤ x * e := by
  have heLo : -m ≤ e := by omega
  have heHi : e ≤ m := by omega
  by_cases hx : 0 ≤ x
  · have habs : (x.natAbs : Int) = x := by omega
    rw [habs]
    have hmul := Int.mul_le_mul_of_nonneg_left heLo hx
    rw [Int.mul_neg, Int.mul_comm x m] at hmul
    exact hmul
  · have hnx : 0 ≤ -x := by omega
    have habs : (x.natAbs : Int) = -x := by omega
    rw [habs]
    have hmul := Int.mul_le_mul_of_nonneg_left heHi hnx
    rw [Int.neg_mul x e, Int.mul_comm (-x) m] at hmul
    omega

/-- **Rounded `< 1` ULP Carathéodory No-Dutch-Book Theorem**: any price vector `p` passing
`checkHullPriceCertUlp` bounds any state-nonnegative portfolio's cost below by `-L1(position)`
(at most `1` ULP = `2^-62` per unit of L1 notional at Q62 scale). -/
theorem hull_no_dutch_book_ulp {W : Type} {payoff : W → Nat → Int} {p : List Int} {k : Nat}
    {atoms : List (HullAtom W)}
    (ok : checkHullPriceCertUlp payoff p k atoms = true) (position : Nat → Int)
    (safe : ∀ w, 0 ≤ totalInt (List.range p.length) (fun j => position j * payoff w j)) :
    -totalInt (List.range p.length) (fun j => ((position j).natAbs : Int)) ≤
      totalInt (List.range p.length) (fun j => position j * intAt p j) := by
  simp only [checkHullPriceCertUlp, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at ok
  let mass := totalInt atoms fun a => (a.weight : Int)
  let js := List.range p.length
  let exactSum (j : Nat) : Int := totalInt atoms fun a => (a.weight : Int) * payoff a.world j
  let err (j : Nat) : Int := mass * intAt p j - exactSum j
  have hsplit : mass * totalInt js (fun j => position j * intAt p j) =
      totalInt js (fun j => position j * exactSum j) +
      totalInt js (fun j => position j * err j) := by
    rw [← totalInt_scale, ← totalInt_add]
    apply totalInt_congr
    intro j _
    show mass * (position j * intAt p j) =
      position j * exactSum j + position j * (mass * intAt p j - exactSum j)
    rw [← Int.mul_add, Int.add_comm (exactSum j), Int.sub_add_cancel, Int.mul_left_comm]
  have hexactEq : totalInt js (fun j => position j * exactSum j) =
      totalInt atoms (fun a => (a.weight : Int) * totalInt js (fun j => position j * payoff a.world j)) := calc
    _ = totalInt js (fun j => totalInt atoms (fun a => (a.weight : Int) * (position j * payoff a.world j))) := by
      apply totalInt_congr; intro j _
      rw [← totalInt_scale]
      apply totalInt_congr; intro a _; exact Int.mul_left_comm ..
    _ = _ := by rw [totalInt_exchange]; apply totalInt_congr; intro a _; apply totalInt_scale
  have hexactNonneg : 0 ≤ totalInt js (fun j => position j * exactSum j) := by
    rw [hexactEq]
    have hn := totalInt_le atoms (fun _ => 0)
      (fun a => (a.weight : Int) * totalInt js (fun j => position j * payoff a.world j))
      (fun a _ => Int.mul_nonneg (by omega) (safe a.world))
    rwa [totalInt_zero] at hn
  have herrGe : -(mass * totalInt js (fun j => ((position j).natAbs : Int))) ≤
      totalInt js (fun j => position j * err j) := by
    have hsum := totalInt_le js
      (fun j => -(mass * ((position j).natAbs : Int)))
      (fun j => position j * err j)
      (fun j hj => mul_err_ge_neg_abs_mul (position j) (err j) mass (Int.le_of_lt (ok.2 j hj)))
    have hnegSum : totalInt js (fun j => -(mass * ((position j).natAbs : Int))) =
        -(mass * totalInt js (fun j => ((position j).natAbs : Int))) := by
      rw [← totalInt_scale]
      have hneg : ∀ (xs : List Nat) (f : Nat → Int),
          totalInt xs (fun j => -f j) = -totalInt xs f := by
        intro xs f
        induction xs with
        | nil => rfl
        | cons x xs ih =>
          change -f x + totalInt xs (fun j => -f j) = -(f x + totalInt xs f)
          rw [ih]; omega
      exact hneg js (fun j => mass * ((position j).natAbs : Int))
    rwa [hnegSum] at hsum
  have hcomb : 0 ≤ mass * (totalInt js (fun j => position j * intAt p j) +
      totalInt js (fun j => ((position j).natAbs : Int))) := by
    rw [Int.mul_add]
    omega
  have hpos := Int.nonneg_of_mul_nonneg_right hcomb ok.1.1.2
  dsimp only [js] at hpos
  omega

/-- Exact degree-2 clamped B-spline basis (knots `[0, 0, 0, 4, 4, 4]`, scale `16`):
`B_0(t) = (4 - t)^2`, `B_1(t) = 2 * t * (4 - t)`, `B_2(t) = t^2` (sum = `16` identically for all `t`). -/
def deg2BernsteinPayoff (t : Int) : Nat → Int
  | 0 => (4 - t) * (4 - t)
  | 1 => 2 * t * (4 - t)
  | 2 => t * t
  | _ => 0

private theorem deg2Bernstein_arb_nonneg (t : Int) :
    0 ≤ totalInt (List.range 3) (fun j => (if j = 1 then -1 else 1) * deg2BernsteinPayoff t j) := by
  have hid : (4 - t) * (4 - t) + -(2 * t * (4 - t)) + t * t = (4 - 2 * t) * (4 - 2 * t) := by
    have h1 : (4 - t) * (4 - t) = 16 - 8 * t + t * t := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]; omega
    have h2 : 2 * t * (4 - t) = 8 * t - 2 * (t * t) := by
      rw [Int.mul_sub, Int.mul_assoc 2 t t]; omega
    have h3 : (4 - 2 * t) * (4 - 2 * t) = 16 - 16 * t + 4 * (t * t) := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
      have h4 : 2 * t * (2 * t) = 4 * (t * t) := by
        rw [Int.mul_assoc, Int.mul_left_comm t 2 t, ← Int.mul_assoc]; omega
      omega
    omega
  have hsq : 0 ≤ (4 - 2 * t) * (4 - 2 * t) := by
    by_cases h : 0 ≤ 4 - 2 * t
    · exact Int.mul_nonneg h h
    · have hneg : 0 ≤ -(4 - 2 * t) := by omega
      have hprod := Int.mul_nonneg hneg hneg
      rw [Int.neg_mul_neg] at hprod
      exact hprod
  change 0 ≤ 1 * ((4 - t) * (4 - t)) + ((-1) * (2 * t * (4 - t)) + (1 * (t * t) + 0))
  omega

/-- **`#tooth` Degree-2 B-Spline Dutch-Book Elimination**:
The simplex price `p = [2, 12, 2]` (`sum = 16`, interior to `Δ^2`) admits the strict arbitrage
portfolio `pos = [1, -1, 1]` whose payoff `(4 - 2t)^2 ≥ 0` in EVERY state `t : Int` while costing
`2 - 12 + 2 = -8 < 0`! Consequently **NO** Carathéodory hull witness `atoms` of ANY size can pass
`checkHullPriceCert`, whereas the hull-projected price `[4, 8, 4]` passes at `t = 2` (`[⟨2, 1⟩]`). -/
theorem tooth_deg2_bspline_dutch_book_rejected :
    let pos : Nat → Int := fun j => if j = 1 then -1 else 1
    (∀ t : Int, 0 ≤ totalInt (List.range 3) (fun j => pos j * deg2BernsteinPayoff t j)) ∧
    totalInt (List.range 3) (fun j => pos j * intAt [2, 12, 2] j) = -8 ∧
    (∀ (k : Nat) (atoms : List (HullAtom Int)),
      checkHullPriceCert deg2BernsteinPayoff [2, 12, 2] k atoms = false) ∧
    checkHullPriceCert deg2BernsteinPayoff [4, 8, 4] 3 [⟨2, 1⟩] = true := by
  dsimp only
  refine ⟨deg2Bernstein_arb_nonneg, by kernel_decide, ?_, by kernel_decide⟩
  intro k atoms
  cases hchk : checkHullPriceCert deg2BernsteinPayoff [2, 12, 2] k atoms with
  | false => rfl
  | true =>
    exfalso
    have hcost := hull_no_dutch_book hchk (fun j => if j = 1 then -1 else 1) deg2Bernstein_arb_nonneg
    change 0 ≤ totalInt (List.range 3) (fun j => (if j = 1 then -1 else 1) * intAt [2, 12, 2] j) at hcost
    have hneg : totalInt (List.range 3)
        (fun j => (if j = 1 then -1 else 1) * intAt [2, 12, 2] j) = -8 := by kernel_decide
    omega

/-! ## 5. `κG + κ'R` Wash-Invariant Risk-Dispersion Fee (`scoreV2Q`) & Keyless Transition -/

def scoreV1 (a : List Nat) : Nat := a.sum

def floorCoord (x : Nat) : List Nat → Nat
  | [] => x
  | y :: ys => min x (floorCoord y ys)

def quotient : List Nat → List Nat
  | [] => []
  | x :: xs => (x :: xs).map (· - floorCoord x xs)

/-- Wash-invariant quotient flow score (`DarkMechanismAndOpt.scoreV2Q`). -/
def scoreV2Q (a : List Nat) : Nat := scoreV1 (quotient a)

private theorem floorCoord_shift (q x : Nat) (xs : List Nat) :
    floorCoord (x + q) (xs.map (· + q)) = floorCoord x xs + q := by
  induction xs generalizing x with
  | nil => rfl
  | cons y ys ih => simp only [List.map_cons, floorCoord, ih]; omega

theorem quotient_shift (a : List Nat) (q : Nat) :
    quotient (a.map (· + q)) = quotient a := by
  cases a with
  | nil => rfl
  | cons x xs =>
    simp [quotient, floorCoord_shift, List.map_map, Function.comp_def, Nat.add_sub_add_right]

theorem scoreV2Q_wash_invariant (a : List Nat) (q : Nat) :
    scoreV2Q (a.map (· + q)) = scoreV2Q a := congrArg scoreV1 (quotient_shift a q)

theorem falsifier_scoreV1_wash_inflates :
    scoreV1 [4, 3] > scoreV1 [1, 0] ∧ scoreV2Q [4, 3] = scoreV2Q [1, 0] := by kernel_decide

def minInt : Int → List Int → Int
  | x, [] => x
  | x, y :: ys => min x (minInt y ys)

def maxInt : Int → List Int → Int
  | x, [] => x
  | x, y :: ys => max x (maxInt y ys)

private theorem minInt_shift (c x : Int) (xs : List Int) :
    minInt (x + c) (xs.map (· + c)) = minInt x xs + c := by
  induction xs generalizing x with
  | nil => rfl
  | cons y ys ih => simp only [List.map_cons, minInt, ih]; omega

private theorem maxInt_shift (c x : Int) (xs : List Int) :
    maxInt (x + c) (xs.map (· + c)) = maxInt x xs + c := by
  induction xs generalizing x with
  | nil => rfl
  | cons y ys ih => simp only [List.map_cons, maxInt, ih]; omega

private theorem sum_int_shift (dq : List Int) (c : Int) :
    (dq.map (· + c)).sum = dq.sum + (dq.length : Int) * c := by
  induction dq with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, ih]
    rw [Int.natCast_succ, Int.add_mul, Int.one_mul]
    omega

/-- Gross directional dispersion `G = (1/K) * ∑_i |K * dq_i - ∑ dq|` (exact match to `quoting.ts`). -/
def grossDispersion (dq : List Int) : Nat :=
  let k := dq.length
  if k = 0 then 0
  else
    let s := dq.sum
    (dq.map fun d => ((k : Int) * d - s).natAbs).sum / k

/-- Strand residual span `R = max_i dq_i - min_i dq_i` (exact match to `quoting.ts`). -/
def strandResidualSpan : List Int → Nat
  | [] => 0
  | x :: xs => (maxInt x xs - minInt x xs).toNat

/-- `κG + κ'R` wash-invariant risk-dispersion fee (`bpsDenom = 10_000` by default). -/
def dispersionFee (kappa kappaPrime bpsDenom : Nat) (dq : List Int) : Nat :=
  (kappa * grossDispersion dq + kappaPrime * strandResidualSpan dq) / bpsDenom

theorem grossDispersion_wash_invariant (dq : List Int) (c : Int) :
    grossDispersion (dq.map (· + c)) = grossDispersion dq := by
  unfold grossDispersion
  simp only [List.length_map]
  split
  · rfl
  · rw [sum_int_shift dq c, List.map_map]
    congr 1
    congr 1
    apply List.map_congr_left
    intro d _
    simp only [Function.comp]
    have heq : (dq.length : Int) * (d + c) - (dq.sum + (dq.length : Int) * c) =
        (dq.length : Int) * d - dq.sum := by
      rw [Int.mul_add]; omega
    rw [heq]

theorem strandResidualSpan_wash_invariant (dq : List Int) (c : Int) :
    strandResidualSpan (dq.map (· + c)) = strandResidualSpan dq := by
  cases dq with
  | nil => rfl
  | cons x xs =>
    simp only [List.map_cons, strandResidualSpan, maxInt_shift, minInt_shift]
    congr 1; omega

/-- **Complete-set wash invariance of `κG + κ'R`**: shifting every trade leg by any signed complete
set `c` leaves the risk-dispersion fee identically unchanged. -/
theorem dispersionFee_wash_invariant (kappa kappaPrime bpsDenom : Nat) (dq : List Int) (c : Int) :
    dispersionFee kappa kappaPrime bpsDenom (dq.map (· + c)) =
      dispersionFee kappa kappaPrime bpsDenom dq := by
  unfold dispersionFee
  rw [grossDispersion_wash_invariant, strandResidualSpan_wash_invariant]

private theorem sum_replicate_zero_int : ∀ n : Nat, (List.replicate n (0 : Int)).sum = 0
  | 0 => rfl
  | n + 1 => by
    simp only [List.replicate_succ, List.sum_cons, Int.zero_add]
    exact sum_replicate_zero_int n

private theorem sum_map_zero_natAbs (k : Nat) : ∀ n : Nat,
    ((List.replicate n (0 : Int)).map fun d => ((k : Int) * d - 0).natAbs).sum = 0
  | 0 => rfl
  | n + 1 => by
    simp only [List.replicate_succ, List.map_cons, List.sum_cons, Int.mul_zero, Int.sub_self,
      Int.natAbs_zero, Nat.zero_add]
    exact sum_map_zero_natAbs k n

private theorem minInt_replicate_zero : ∀ n : Nat, minInt 0 (List.replicate n 0) = 0
  | 0 => rfl
  | n + 1 => by
    simp only [List.replicate_succ, minInt]
    rw [minInt_replicate_zero n]
    decide

private theorem maxInt_replicate_zero : ∀ n : Nat, maxInt 0 (List.replicate n 0) = 0
  | 0 => rfl
  | n + 1 => by
    simp only [List.replicate_succ, maxInt]
    rw [maxInt_replicate_zero n]
    decide

theorem dispersionFee_complete_set_zero (kappa kappaPrime bpsDenom K : Nat) (c : Int) :
    dispersionFee kappa kappaPrime bpsDenom (List.replicate K c) = 0 := by
  have hrep : List.replicate K c = (List.replicate K (0 : Int)).map (· + c) := by
    simp [List.map_replicate]
  rw [hrep, dispersionFee_wash_invariant]
  have hG : grossDispersion (List.replicate K (0 : Int)) = 0 := by
    unfold grossDispersion
    cases K with
    | zero => simp
    | succ n =>
      simp only [List.length_replicate, Nat.succ_ne_zero, ↓reduceIte,
        sum_replicate_zero_int (n + 1), sum_map_zero_natAbs (n + 1) (n + 1), Nat.zero_div]
  have hR : strandResidualSpan (List.replicate K (0 : Int)) = 0 := by
    cases K with
    | zero => rfl
    | succ n =>
      simp only [List.replicate_succ, strandResidualSpan, minInt_replicate_zero n,
        maxInt_replicate_zero n, Int.sub_self]
      rfl
  unfold dispersionFee
  rw [hG, hR]
  simp

/-! ### Keyless `ScoringDealer` Transition Coupled with `κG + κ'R` Fee & `DRGRIGHT/v1` Sub-Assets -/

/-- A keyless dealer fill carrying its `κG + κ'R` fee (`fee ≥ dispersionFee`).
The dealer rule below checks these terms directly on each proposed ledger leg. -/
structure FillWithFee where
  fill : Fill
  fee : Nat
  deriving DecidableEq, Repr

def FillWithFee.netDeltaLegs (f : FillWithFee) : List Int :=
  List.zipWith (fun (del rec : Nat) => (del : Int) - (rec : Int)) f.fill.deliver f.fill.receive

def FillWithFee.effectiveFill (f : FillWithFee) : Fill :=
  { f.fill with debit := f.fill.debit - (f.fee : Int) }

def FillWithFee.admissible (P : Potential) (kappa kappaPrime bpsDenom : Nat)
    (s : DealerState) (f : FillWithFee) : Prop :=
  dispersionFee kappa kappaPrime bpsDenom f.netDeltaLegs ≤ f.fee ∧
  f.fill.admissible P s

theorem FillWithFee.effective_admissible {P : Potential} {kappa kappaPrime bpsDenom : Nat}
    {s : DealerState} {f : FillWithFee}
    (adm : f.admissible P kappa kappaPrime bpsDenom s) :
    f.effectiveFill.admissible P s := by
  obtain ⟨_, hrec, hdel, hcov, hnorm, hdeb⟩ := adm
  refine ⟨hrec, hdel, hcov, hnorm, ?_⟩
  simp only [FillWithFee.effectiveFill, Fill.nextInventory] at *
  omega

theorem effective_fill_coverage
    (P : Potential) (kappa kappaPrime bpsDenom : Nat)
    (s : DealerState) (f : FillWithFee)
    (adm : f.admissible P kappa kappaPrime bpsDenom s)
    (floor : 0 ≤ s.potential P) :
    s.potential P + (f.fee : Int) ≤ (f.effectiveFill.next s).potential P ∧
    f.effectiveFill.debit ≤ s.cash ∧
    dispersionFee kappa kappaPrime bpsDenom f.netDeltaLegs ≤ f.fee := by
  refine ⟨?_, solvent P s f.effectiveFill (FillWithFee.effective_admissible adm) floor, adm.1⟩
  obtain ⟨_, _, _, _, _, hdeb⟩ := adm
  simp only [DealerState.potential, Fill.next, FillWithFee.effectiveFill, Fill.nextInventory] at *
  omega

/-- Bearer sub-asset id (`"DRGRIGHT/v1"`) issued by the `ScoringDealer` `VkAccount` at `home`
for claim leg `leg`, enabling unilateral per-holder Pocket Exit without trusting any sibling holder. -/
def dealerLegSubAsset (home : Key) (leg : Nat) : Asset :=
  subAsset home (BitVec.ofNat 64 leg)

theorem dealerLegSubAsset_ne_native (home : Key) (leg : Nat) :
    dealerLegSubAsset home leg ≠ native :=
  subAsset_ne_native home (BitVec.ofNat 64 leg)

theorem dealerLegSubAsset_msg_inj {h₁ h₂ : Key} {l₁ l₂ : Nat}
    (hl₁ : l₁ < 2 ^ 64) (hl₂ : l₂ < 2 ^ 64)
    (e : subAssetMsg h₁ (BitVec.ofNat 64 l₁) = subAssetMsg h₂ (BitVec.ofNat 64 l₂)) :
    h₁ = h₂ ∧ l₁ = l₂ := by
  obtain ⟨eh, ek⟩ := subAssetMsg_inj e
  refine ⟨eh, ?_⟩
  have hnat := congrArg BitVec.toNat ek
  simpa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hl₁, Nat.mod_eq_of_lt hl₂] using hnat

section DealerLedger

open PanZk.Zkvm.SolanaSquared (LegStatement VkAccount Backend Config L2State Action Leg Ledger Account
  put get_put legCfg_some legAllCfg writeAll_vk exec_clears clear_some
  applyAll vkAccount_needs_its_key get net ofDeltas net_adjust net_bump adjust bump)

/-- The dealer's fixed pricing and fee rules and the interpretation of its state commitments. -/
structure DealerRule where
  potential : Potential
  kappa : Nat
  kappaPrime : Nat
  denominator : Nat
  read : Digest → DealerState

/-- The proposed fill itself is all the dealer leg shows. Check the two decoded states, the
price and fee tests, the cash transfer and every leg of the inventory transfer. -/
def DealerRule.check (T : DealerRule) (st : LegStatement) (f : FillWithFee) : Bool :=
  let s := T.read st.before
  let t := f.effectiveFill.next s
  let is := List.range s.inventory.length
  let ds := ofDeltas st.deltas
  decide (0 < T.denominator ∧ s.inventory.length ≤ 2^64 ∧
    dispersionFee T.kappa T.kappaPrime T.denominator f.netDeltaLegs ≤ f.fee ∧
    f.fill.receive.length = s.inventory.length ∧ f.fill.deliver.length = s.inventory.length ∧
    f.fill.debit ≤ T.potential.value t.inventory - T.potential.value s.inventory ∧
    T.read st.after = t ∧ net ds native = -f.effectiveFill.debit) &&
  (is.all fun i => decide (valueAt f.fill.deliver i ≤ valueAt s.inventory i + valueAt f.fill.receive i)) &&
  (t.inventory.any fun n => n == 0) &&
  (is.all fun i => decide (net ds (dealerLegSubAsset st.key i) =
    (valueAt f.fill.receive i : Int) - valueAt f.fill.deliver i)) &&
  st.deltas.all fun d => d.asset == native || is.any fun i => d.asset == dealerLegSubAsset st.key i

/-- Install this rule at one verifier key. Other keys retain their own handlers. The dealer
has no authorization branch for a house signature or replacement key. -/
def DealerRule.install (T : DealerRule) (vk : Digest) (be : Backend FillWithFee) : Backend FillWithFee :=
  { be with
    leg := fun k => if k = vk then T.check else be.leg k
    handover := fun k => if k = vk then fun _ _ _ _ _ => false else be.handover k }

theorem DealerRule.check_sound {T : DealerRule} {st : LegStatement} {f : FillWithFee}
    (h : T.check st f = true) :
    f.admissible T.potential T.kappa T.kappaPrime T.denominator (T.read st.before) ∧
    T.read st.after = f.effectiveFill.next (T.read st.before) ∧
    net (ofDeltas st.deltas) native = -f.effectiveFill.debit ∧
    ∀ i < (T.read st.before).inventory.length, net (ofDeltas st.deltas) (dealerLegSubAsset st.key i) =
      (valueAt f.fill.receive i : Int) - valueAt f.fill.deliver i := by
  simp only [DealerRule.check, Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true, List.any_eq_true, List.mem_range, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨_, _, fee, hr, hd, cost, after, money⟩, stock⟩, n, mem, rfl⟩, legs⟩, _⟩ := h
  obtain ⟨j, hj, eq⟩ := List.getElem_of_mem mem
  refine ⟨⟨fee, hr, hd, stock, ⟨j, hj, ?_⟩, cost⟩, after, money, legs⟩
  change valueAt (f.effectiveFill.next (T.read st.before)).inventory j = 0
  simp [valueAt, List.getElem?_eq_getElem hj, eq]

/-- A debit concealed by an equal fee would pass net cash accounting. The unadjusted
debit still has to pass the price test. -/
#tooth tooth_dealer_fee_cannot_hide_debit :
    let T : DealerRule := ⟨⟨fun _ => 0, fun _ _ _ => by omega⟩, 1, 1, 10000, fun _ => founded 10 1⟩
    let st : LegStatement := ⟨0#400, 0#400, 0, 0, 0#400, 0#400, []⟩
    T.check st ⟨⟨[0], [0], 0⟩, 0⟩ = true ∧ T.check st ⟨⟨[0], [0], 1⟩, 1⟩ = false := by
  kernel_decide

private def DealerRule.spare (T : DealerRule) (v : VkAccount) : Int :=
  net v.port native - (T.read v.commitment).cash

/-- Take the dealer's own legs in ledger order, including repeated fills. -/
def dealerLegFills (k : Key) : List (Leg FillWithFee) → List Fill
  | [] => []
  | g :: gs => if g.key = k then g.proof.effectiveFill :: dealerLegFills k gs else dealerLegFills k gs

def dealerActionFills (k : Key) : Action FillWithFee → List Fill
  | .exec e => dealerLegFills k e.legs
  | _ => []

private theorem DealerRule.legs (T : DealerRule) (vk : Digest) (be : Backend FillWithFee)
    {cfg : Config} {tx : Digest} {slot : Nat} {k : Key} :
    ∀ (gs : List (Leg FillWithFee)) {l l' : Ledger} {v : VkAccount},
      legAllCfg cfg (T.install vk be) tx slot l gs = some l' →
      get k l = some (.vk v) → v.vk = vk →
      ∃ w, get k l' = some (.vk w) ∧ w.vk = vk ∧
        admissiblePath T.potential (T.read v.commitment) (dealerLegFills k gs) ∧
        run (T.read v.commitment) (dealerLegFills k gs) = T.read w.commitment ∧ T.spare v = T.spare w
  | [], l, l', v, h, g, key => by
    obtain rfl := (Option.some.inj h).symm
    exact ⟨v, g, key, trivial, rfl, rfl⟩
  | x :: gs, l, l', v, h, g, key => by
    simp only [legAllCfg] at h
    split at h
    · cases h
    rename_i mid e
    obtain ⟨u, gu, ok, _, rfl⟩ := legCfg_some e
    by_cases q : x.key = k
    · subst k
      have eqv := Account.vk.inj (Option.some.inj (gu.symm.trans g))
      subst u
      simp only [DealerRule.install, key, ite_true] at ok
      obtain ⟨adm, after, money, _⟩ := DealerRule.check_sound ok
      simp only [VkAccount.states] at after money adm
      have next : get x.key (put x.key (.vk (v.after x)) l) = some (.vk (v.after x)) := by
        rw [get_put, ite_eq_left rfl]
      obtain ⟨w, gw, kw, path, result, same⟩ := T.legs vk be gs h next key
      simp only [VkAccount.after, after] at path result
      rw [dealerLegFills, ite_eq_left rfl]
      refine ⟨w, gw, kw, ⟨FillWithFee.effective_admissible adm, path⟩, result, Eq.trans ?_ same⟩
      simp only [DealerRule.spare, VkAccount.after, net_adjust, money, after, Fill.next]
      omega
    · rw [dealerLegFills, ite_eq_right q]
      exact T.legs vk be gs h (by rw [get_put, ite_eq_right q]; exact g) key

private theorem path_append (P : Potential) (s u t : DealerState) (fs gs : List Fill)
    (before : admissiblePath P s fs) (eq : run s fs = u)
    (later : admissiblePath P u gs) (last : run u gs = t) :
    admissiblePath P s (fs ++ gs) ∧ run s (fs ++ gs) = t := by
  induction fs generalizing s with
  | nil => change s = u at eq; subst u; exact ⟨later, last⟩
  | cons f fs ih =>
    obtain ⟨a,b⟩ := ih (f.next s) before.2 eq
    exact ⟨⟨before.1, a⟩, b⟩

private theorem DealerRule.batch (T : DealerRule) (vk : Digest) (be : Backend FillWithFee)
    {cfg : Config} {k : Key} :
    ∀ (acts : List (Action FillWithFee)) {s s' : L2State},
      applyAll cfg (T.install vk be) s acts = some s' →
      ∀ {v : VkAccount}, get k s.accounts = some (.vk v) → v.vk = vk →
      ∃ w, get k s'.accounts = some (.vk w) ∧ w.vk = vk ∧
        admissiblePath T.potential (T.read v.commitment) (acts.flatMap (dealerActionFills k)) ∧
        run (T.read v.commitment) (acts.flatMap (dealerActionFills k)) = T.read w.commitment ∧
        T.spare v ≤ T.spare w
  | [], s, s', h, v, g, key => by
    obtain rfl := (Option.some.inj h).symm
    exact ⟨v, g, key, trivial, rfl, Int.le_refl _⟩
  | a :: acts, s, s', h, v, g, key => by
    simp only [applyAll] at h
    split at h
    · cases h
    rename_i mid e
    obtain ⟨u, gu, _, how⟩ := vkAccount_needs_its_key e g
    have first : u.vk = vk ∧
        admissiblePath T.potential (T.read v.commitment) (dealerActionFills k a) ∧
        run (T.read v.commitment) (dealerActionFills k a) = T.read u.commitment ∧
        T.spare v ≤ T.spare u := by
      by_cases isExec : ∃ x, a = .exec x
      · obtain ⟨x, rfl⟩ := isExec
        obtain ⟨_, _, _, _, _, ew, el, _, _, rfl⟩ := clear_some (exec_clears e).2
        obtain ⟨w, gw, kw, path, result, same⟩ := T.legs vk be _ el (writeAll_vk _ ew g) key
        obtain rfl := Account.vk.inj (Option.some.inj (gw.symm.trans gu))
        exact ⟨kw, path, result, Int.le_of_eq same⟩
      have no : dealerActionFills k a = [] := by
        cases a <;> first | rfl | exact (isExec ⟨_, rfl⟩).elim
      rw [no]
      rcases how with rfl | ⟨x, hx, _⟩ | ⟨_, _, _, _, _, up⟩ | ⟨d, _, _, rfl⟩
      · exact ⟨key, trivial, rfl, Int.le_refl _⟩
      · exact (isExec ⟨x, hx⟩).elim
      · have bad := up.handover
        simp [DealerRule.install, key] at bad
      · refine ⟨key, trivial, rfl, ?_⟩
        simp only [DealerRule.spare, net_bump]
        split <;> omega
    obtain ⟨ku, before, eq, le⟩ := first
    obtain ⟨w, gw, kw, later, last, more⟩ := T.batch vk be acts h gu ku
    obtain ⟨path, result⟩ := path_append _ _ _ _ _ _ before eq later last
    rw [List.flatMap_cons]
    exact ⟨w, gw, kw, path, result, Int.le_trans le more⟩

private theorem admissiblePath_length (P : Potential) (s : DealerState) (fs : List Fill)
    (h : admissiblePath P s fs) : (run s fs).inventory.length = s.inventory.length := by
  induction fs generalizing s with
  | nil => rfl
  | cons f fs ih =>
    rw [run, ih _ h.2]
    simp [Fill.next, Fill.nextInventory, h.1.1, h.1.2.1]

private theorem admissiblePath_normalized (P : Potential) (s : DealerState) (fs : List Fill)
    (h : admissiblePath P s fs) (initial : normalized s.inventory) :
    normalized (run s fs).inventory := by
  induction fs generalizing s with
  | nil => exact initial
  | cons f fs ih => exact ih (f.next s) h.2 h.1.2.2.2.1

/-- Over any accepted batch from a funded dealer, its rule stays installed and its cash stays
backed by the native port. The extracted effective fills preserve the potential, and at every
original coordinate the sponsor loses at most the founding subsidy. -/
theorem keyless_dealer_solvency_and_bounded_loss (T : DealerRule) (vk : Digest)
    (be : Backend FillWithFee) {cfg : Config} {k : Key} {acts : List (Action FillWithFee)}
    {s s' : L2State} {v : VkAccount} {deposit : Int} {count : Nat}
    (ran : applyAll cfg (T.install vk be) s acts = some s')
    (at_ : get k s.accounts = some (.vk v)) (key : v.vk = vk)
    (positive : 0 < count) (start : T.read v.commitment = founded deposit count)
    (funded : T.potential.subsidy count ≤ deposit) (backed : deposit ≤ net v.port native) :
    let fs := acts.flatMap (dealerActionFills k)
    ∃ w, get k s'.accounts = some (.vk w) ∧ w.vk = vk ∧
      admissiblePath T.potential (founded deposit count) fs ∧
      run (founded deposit count) fs = T.read w.commitment ∧
      0 ≤ (T.read w.commitment).potential T.potential ∧
      0 ≤ (T.read w.commitment).cash ∧ (T.read w.commitment).cash ≤ net w.port native ∧
      ∀ i < count, deposit - (T.read w.commitment).wealth i ≤ T.potential.subsidy count := by
  obtain ⟨w, gw, kw, path, last, spare⟩ := T.batch vk be acts ran at_ key
  unfold DealerRule.spare at spare
  rw [start] at path last spare
  have mono := potential_life _ _ _ path
  rw [last] at mono
  have sz := admissiblePath_length _ _ _ path
  rw [show (founded deposit count).inventory.length = count by simp [founded]] at sz
  have solv : 0 ≤ (T.read w.commitment).potential T.potential := by
    simp only [DealerState.potential, founded, Potential.subsidy] at mono funded ⊢
    omega
  refine ⟨w, gw, kw, path, last, solv, ?_, ?_, fun i hi => ?_⟩
  · have norm := admissiblePath_normalized _ _ _ path (founded_normalized _ _ positive)
    rw [last] at norm
    obtain ⟨j, hj, empty⟩ := norm
    have wealth := wealth_ge_potential T.potential _ j hj
    simp only [DealerState.wealth, empty] at wealth
    omega
  · simp only [founded] at spare
    omega
  · rw [← last]
    exact bounded_loss _ _ _ _ path i (by rw [sz]; exact hi)

end DealerLedger

/-! ## 6. Padé `[1,1]` `exp2Neg` Secant Bound, `(SLBC, SLRN)` Clearing Circuit & `"SSQMOSVK1"` Mosaic VK -/

/-! ### Constructive Padé `[1,1]` Upper Bound for `exp2Neg` (Zero `log2Ceil` in-circuit)

On `r ∈ [0, b]`, the rational Padé `[1,1]` envelope `(3b - r) / (3b + r)` matches `2^(-r/b)`
exactly at `r = 0` (`1`) and `r = b` (`1/2`) and dominates `2^(-r/b)` everywhere in between
(max relative overshoot `≤ 1.015% < 1/64`), proved constructively by discrete log-concavity
of `q(r) / p(r) = 2^r (3b - r)^b / (3b + r)^b` with zero floats and zero `Classical` axioms. -/

private theorem mul_pred_succ_add_one (A : Nat) (hA : 1 ≤ A) :
    (A + 1) * (A - 1) + 1 = A * A := by
  obtain ⟨m, rfl⟩ : ∃ m, A = m + 1 := ⟨A - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  rw [Nat.add_mul, Nat.mul_add, Nat.add_mul, Nat.one_mul, Nat.mul_one]
  omega

private theorem sq_sub_one_mul_le (A B : Nat) (hA : 1 ≤ A) (hAB : A ≤ B) :
    (A + 1) * (A - 1) * (B * B) ≤ (A * A) * ((B - 1) * (B + 1)) := by
  have h1 : (A + 1) * (A - 1) + 1 = A * A := mul_pred_succ_add_one A hA
  have h2 : (B - 1) * (B + 1) + 1 = B * B := by
    rw [Nat.mul_comm]; exact mul_pred_succ_add_one B (by omega)
  have h3 : ((A + 1) * (A - 1)) * (B * B) + B * B = (A * A) * (B * B) := by
    calc ((A + 1) * (A - 1)) * (B * B) + B * B
        = ((A + 1) * (A - 1) + 1) * (B * B) := by rw [Nat.add_mul ((A + 1) * (A - 1)) 1 (B * B), Nat.one_mul]
      _ = (A * A) * (B * B) := by rw [h1]
  have h4 : (A * A) * ((B - 1) * (B + 1)) + A * A = (A * A) * (B * B) := by
    calc (A * A) * ((B - 1) * (B + 1)) + A * A
        = (A * A) * ((B - 1) * (B + 1) + 1) := by rw [Nat.mul_add (A * A) ((B - 1) * (B + 1)) 1, Nat.mul_one]
      _ = (A * A) * (B * B) := by rw [h2]
  have hsq : A * A ≤ B * B := Nat.mul_le_mul hAB hAB
  omega

private def padeNum (b r : Nat) : Nat := 2 ^ r * (3 * b - r) ^ b
private def padeDen (b r : Nat) : Nat := (3 * b + r) ^ b

private theorem padeNum_pos (b r : Nat) (hb : 0 < b) (hr : r ≤ b) : 0 < padeNum b r :=
  Nat.mul_pos (Nat.two_pow_pos r) (Nat.pow_pos (by omega))

private theorem padeDen_pos (b r : Nat) (hb : 0 < b) : 0 < padeDen b r :=
  Nat.pow_pos (by omega)

private theorem pade_endpoints (b : Nat) :
    padeNum b 0 = padeDen b 0 ∧ padeNum b b = padeDen b b := by
  refine ⟨by simp [padeNum, padeDen], ?_⟩
  unfold padeNum padeDen
  rw [← Nat.mul_pow]
  congr 1; omega

private theorem pade_log_concave (b k : Nat) (hb : 0 < b) (hk1 : 1 ≤ k) (hkb : k + 1 ≤ b) :
    padeNum b (k - 1) * padeNum b (k + 1) * (padeDen b k * padeDen b k) ≤
      padeNum b k * padeNum b k * (padeDen b (k - 1) * padeDen b (k + 1)) := by
  unfold padeNum padeDen
  have hpow2 : (2 : Nat) ^ (k - 1) * 2 ^ (k + 1) = 2 ^ k * 2 ^ k := by
    rw [← Nat.pow_add, ← Nat.pow_add]; congr 1; omega
  have ha1 : 3 * b - (k - 1) = (3 * b - k) + 1 := by omega
  have ha2 : 3 * b - (k + 1) = (3 * b - k) - 1 := by omega
  have hb1 : 3 * b + (k - 1) = (3 * b + k) - 1 := by omega
  have hb2 : 3 * b + (k + 1) = (3 * b + k) + 1 := by omega
  rw [ha1, ha2, hb1, hb2]
  have hbase := Nat.pow_le_pow_left (sq_sub_one_mul_le (3 * b - k) (3 * b + k) (by omega) (by omega)) b
  have hlhs :
      (2 ^ (k - 1) * ((3 * b - k) + 1) ^ b) * (2 ^ (k + 1) * ((3 * b - k) - 1) ^ b) *
        ((3 * b + k) ^ b * (3 * b + k) ^ b) =
      (2 ^ k * 2 ^ k) * (((3 * b - k) + 1) * ((3 * b - k) - 1) * ((3 * b + k) * (3 * b + k))) ^ b := by
    rw [Nat.mul_pow, Nat.mul_pow, Nat.mul_pow, ← hpow2]
    ac_rfl
  have hrhs :
      (2 ^ k * (3 * b - k) ^ b) * (2 ^ k * (3 * b - k) ^ b) *
        (((3 * b + k) - 1) ^ b * ((3 * b + k) + 1) ^ b) =
      (2 ^ k * 2 ^ k) * (((3 * b - k) * (3 * b - k)) * (((3 * b + k) - 1) * ((3 * b + k) + 1))) ^ b := by
    rw [Nat.mul_pow, Nat.mul_pow, Nat.mul_pow]
    ac_rfl
  rw [hlhs, hrhs]
  exact Nat.mul_le_mul_left _ hbase

private theorem pade_ratio_drop (b k : Nat) (hb : 0 < b) (hk1 : 1 ≤ k) (hkb : k + 1 ≤ b)
    (hdrop : padeNum b k * padeDen b (k - 1) < padeNum b (k - 1) * padeDen b k) :
    padeNum b (k + 1) * padeDen b k < padeNum b k * padeDen b (k + 1) := by
  have hpos1 : 0 < padeNum b (k - 1) * padeDen b k :=
    Nat.mul_pos (padeNum_pos b (k - 1) hb (by omega)) (padeDen_pos b k hb)
  have hpos2 : 0 < padeNum b k * padeDen b (k + 1) :=
    Nat.mul_pos (padeNum_pos b k hb (by omega)) (padeDen_pos b (k + 1) hb)
  have hlc := pade_log_concave b k hb hk1 hkb
  have h1 : (padeNum b (k + 1) * padeDen b k) * (padeNum b (k - 1) * padeDen b k) ≤
      (padeNum b k * padeDen b (k + 1)) * (padeNum b k * padeDen b (k - 1)) := by
    calc (padeNum b (k + 1) * padeDen b k) * (padeNum b (k - 1) * padeDen b k)
        = padeNum b (k - 1) * padeNum b (k + 1) * (padeDen b k * padeDen b k) := by ac_rfl
      _ ≤ padeNum b k * padeNum b k * (padeDen b (k - 1) * padeDen b (k + 1)) := hlc
      _ = (padeNum b k * padeDen b (k + 1)) * (padeNum b k * padeDen b (k - 1)) := by ac_rfl
  have h2 : (padeNum b k * padeDen b (k + 1)) * (padeNum b k * padeDen b (k - 1)) <
      (padeNum b k * padeDen b (k + 1)) * (padeNum b (k - 1) * padeDen b k) :=
    Nat.mul_lt_mul_of_pos_left hdrop hpos2
  exact Nat.lt_of_mul_lt_mul_right (Nat.lt_of_le_of_lt h1 h2)

private theorem pade_ratio_drop_chain (b r : Nat) (hb : 0 < b) (hr1 : 1 ≤ r)
    (hdrop : padeNum b r * padeDen b (r - 1) < padeNum b (r - 1) * padeDen b r) :
    ∀ d, r + d ≤ b →
      padeNum b (r + d) * padeDen b (r + d - 1) < padeNum b (r + d - 1) * padeDen b (r + d) ∧
      padeNum b (r + d) * padeDen b r ≤ padeNum b r * padeDen b (r + d) := by
  intro d
  induction d with
  | zero =>
    intro _
    exact ⟨hdrop, Nat.le_refl _⟩
  | succ d ih =>
    intro hle
    obtain ⟨hstep, hchain⟩ := ih (by omega)
    have hnext := pade_ratio_drop b (r + d) hb (by omega) (by omega) hstep
    have hpk : 0 < padeDen b (r + d) := padeDen_pos b (r + d) hb
    have hle' : (padeNum b (r + (d + 1)) * padeDen b r) * padeDen b (r + d) ≤
        (padeNum b r * padeDen b (r + (d + 1))) * padeDen b (r + d) := by
      have hsucc : r + (d + 1) = (r + d) + 1 := by omega
      rw [hsucc]
      calc (padeNum b ((r + d) + 1) * padeDen b r) * padeDen b (r + d)
          = (padeNum b ((r + d) + 1) * padeDen b (r + d)) * padeDen b r := by ac_rfl
        _ ≤ (padeNum b (r + d) * padeDen b ((r + d) + 1)) * padeDen b r :=
            Nat.mul_le_mul_right _ (Nat.le_of_lt hnext)
        _ = (padeNum b (r + d) * padeDen b r) * padeDen b ((r + d) + 1) := by ac_rfl
        _ ≤ (padeNum b r * padeDen b (r + d)) * padeDen b ((r + d) + 1) :=
            Nat.mul_le_mul_right _ hchain
        _ = (padeNum b r * padeDen b ((r + d) + 1)) * padeDen b (r + d) := by ac_rfl
    have hsucc : r + (d + 1) = (r + d) + 1 := by omega
    have hsub : (r + d) + 1 - 1 = r + d := by omega
    refine ⟨?_, Nat.le_of_mul_le_mul_right hle' hpk⟩
    rw [hsucc, hsub]; exact hnext

/-- **Constructive Padé `[1,1]` Inequality**: `(3b + r)^b ≤ 2^r * (3b - r)^b` for all `0 < b`
and `0 ≤ r ≤ b`. -/
theorem pade_pow_ge (b r : Nat) (hb : 0 < b) (hr : r ≤ b) :
    (3 * b + r) ^ b ≤ 2 ^ r * (3 * b - r) ^ b := by
  have haux : ∀ k m, m ≤ k → m ≤ b → padeDen b m ≤ padeNum b m := by
    intro k
    induction k with
    | zero =>
      intro m hm _
      have hm0 : m = 0 := by omega
      subst hm0
      exact Nat.le_of_eq (pade_endpoints b).1.symm
    | succ k ih =>
      intro m hmk hmb
      by_cases hle : padeDen b m ≤ padeNum b m
      · exact hle
      · exfalso
        have hlt : padeNum b m < padeDen b m := by omega
        have hm1 : 1 ≤ m := by
          cases m with
          | zero =>
            have h0 := (pade_endpoints b).1
            omega
          | succ _ => omega
        have hprev : padeDen b (m - 1) ≤ padeNum b (m - 1) := ih (m - 1) (by omega) (by omega)
        have hdenPos : 0 < padeDen b (m - 1) := padeDen_pos b (m - 1) hb
        have hdrop : padeNum b m * padeDen b (m - 1) < padeNum b (m - 1) * padeDen b m := by
          have h1 : padeNum b m * padeDen b (m - 1) < padeDen b m * padeDen b (m - 1) :=
            Nat.mul_lt_mul_of_pos_right hlt hdenPos
          have h2 : padeDen b m * padeDen b (m - 1) ≤ padeDen b m * padeNum b (m - 1) :=
            Nat.mul_le_mul_left _ hprev
          rw [Nat.mul_comm (padeDen b m) (padeNum b (m - 1))] at h2
          exact Nat.lt_of_lt_of_le h1 h2
        have hch := (pade_ratio_drop_chain b m hb hm1 hdrop (b - m) (by omega)).2
        have hbm : m + (b - m) = b := by omega
        rw [hbm, (pade_endpoints b).2] at hch
        have hdbPos : 0 < padeDen b b := padeDen_pos b b hb
        have hcontra : padeDen b m ≤ padeNum b m := by
          have : padeDen b m * padeDen b b ≤ padeNum b m * padeDen b b := by
            rw [Nat.mul_comm (padeDen b m)]; exact hch
          exact Nat.le_of_mul_le_mul_right this hdbPos
        omega
  exact haux r r (Nat.le_refl r) hr

/-- **In-Circuit `exp2Neg` Verification Theorem**: if a prover witnesses `(n, r, e)` with
`n * b + r ≤ d`, `r < b`, `1 ≤ e`, and the 128-bit Padé check
`(if n ≤ 62 then 2^(62 - n) else 0) * (3b - r) ≤ (3b + r) * e`, then `exp2Neg b d ≤ e`. -/
theorem exp2Neg_le_of_pade {b d n r e : Nat}
    (hbPos : 0 < b) (hbAdmitted : b ≤ 2 ^ 62)
    (hrLt : r < b) (hePos : 1 ≤ e) (hdiv : n * b + r ≤ d)
    (hpade : (if n ≤ 62 then 2 ^ (62 - n) else 0) * (3 * b - r) ≤ (3 * b + r) * e) :
    exp2Neg b d ≤ e := by
  by_cases hbig : 62 ≤ d / b
  · have h1 : exp2Neg b d = 1 := by
      unfold exp2Neg; simp [hbig]
    omega
  · have hdLt : d < 62 * b := by
      have hdm := Nat.div_add_mod d b
      have hmod := Nat.mod_lt d hbPos
      have hmul : b * (d / b) ≤ b * 61 := Nat.mul_le_mul_left b (by omega)
      omega
    have hnLt : n < 62 := by
      by_cases hlt : n < 62
      · exact hlt
      · exfalso
        have : 62 * b ≤ n * b := Nat.mul_le_mul_right b (by omega)
        omega
    have hnLe : n ≤ 62 := by omega
    simp only [hnLe, ↓reduceIte] at hpade
    have hbelow := exp2Neg_below_the_real_value b d hbPos hbAdmitted (by omega)
    have hrem : 62 * b - d + r ≤ (62 - n) * b := by
      have hsub : (62 - n) * b + n * b = 62 * b := by
        rw [← Nat.add_mul, Nat.sub_add_cancel hnLe]
      omega
    have hpow2 : exp2Neg b d ^ b * 2 ^ r ≤ (2 ^ (62 - n)) ^ b := by
      calc exp2Neg b d ^ b * 2 ^ r
          ≤ 2 ^ (62 * b - d) * 2 ^ r := Nat.mul_le_mul_right _ hbelow
        _ = 2 ^ (62 * b - d + r) := (Nat.pow_add 2 _ _).symm
        _ ≤ 2 ^ ((62 - n) * b) := Nat.pow_le_pow_right (by decide) hrem
        _ = (2 ^ (62 - n)) ^ b := Nat.pow_mul 2 _ _
    have hsec := pade_pow_ge b r hbPos (Nat.le_of_lt hrLt)
    have hraised : exp2Neg b d ^ b * (3 * b + r) ^ b ≤ e ^ b * (3 * b + r) ^ b := by
      calc exp2Neg b d ^ b * (3 * b + r) ^ b
          ≤ exp2Neg b d ^ b * (2 ^ r * (3 * b - r) ^ b) := Nat.mul_le_mul_left _ hsec
        _ = (exp2Neg b d ^ b * 2 ^ r) * (3 * b - r) ^ b := by ac_rfl
        _ ≤ (2 ^ (62 - n)) ^ b * (3 * b - r) ^ b := Nat.mul_le_mul_right _ hpow2
        _ = (2 ^ (62 - n) * (3 * b - r)) ^ b := (Nat.mul_pow _ _ _).symm
        _ ≤ ((3 * b + r) * e) ^ b := Nat.pow_le_pow_left hpade b
        _ = e ^ b * (3 * b + r) ^ b := by rw [Nat.mul_pow, Nat.mul_comm]
    have hdenPos : 0 < (3 * b + r) ^ b := Nat.pow_pos (by omega)
    exact le_of_pow_le_pow_pos hbPos (Nat.le_of_mul_le_mul_right hraised hdenPos)

/-! ### Canonical Length-Framed Mosaic VK Digest -/

/-- Canonical length-framed Mosaic VK digest:
`TurboSHAKE256("SSQMOSVK1" || mosaicSubcubeDesc || gbfStructureRoot)` (`0x1f`, 50 bytes),
matching `SovereignAgent.mosaicVkDigest` and Rust `digest50_framed(b"SSQMOSVK1", ...)`. -/
private def le8Bytes (n : Nat) : List UInt8 :=
  (List.range 8).map fun i => UInt8.ofNat ((n / 256 ^ i) % 256)

private def numBytes : List UInt8 → Nat
  | [] => 0
  | b :: bs => b.toNat + 256 * numBytes bs

private def frameBytes (b : List UInt8) : List UInt8 :=
  le8Bytes b.length ++ b

def mosaicVkDigest (mosaicSubcubeDesc gbfStructureRoot : List UInt8) : Digest :=
  let pre := frameBytes "SSQMOSVK1".toUTF8.data.toList ++
    frameBytes mosaicSubcubeDesc ++ frameBytes gbfStructureRoot
  BitVec.ofNat 400 (numBytes (Dsig.Emit.turboShake256List pre 0x1f 50))

/-! ### Compositional 128-Bit & Shift-Mux `SlabM` Gadgets -/

private def u128Val (lo hi : BitVec 64) : Nat := lo.toNat + 2 ^ 64 * hi.toNat

private def constW (v : BitVec 64) : SlabM WWord := do
  let x ← allocPrivWord
  emitRow (SlabAndRow.eqLin x.lin (SlabLin.const v))
  return x

private theorem constW_pubIoRev (v : BitVec 64) (s : SlabSt) :
    ((constW v).run s).2.pubIoRev = s.pubIoRev := rfl

private theorem constW_sound (w : Nat → BitVec 64) (v : BitVec 64) :
    SlabSound w (constW v) (fun x => x.val w = v) := by
  unfold constW
  apply (allocPrivWord_sound w).step; intro x _
  apply (emitRow_sound w _).step; intro _ h
  rw [eqLin_sat_iff, WWord.eval_lin, eval_const] at h
  exact SlabSound.pure w x h

private def shiftRightConstW (x : WWord) (s : UInt8) : SlabM WWord := do
  let y ← allocPrivWord
  emitRow (SlabAndRow.eqLin y.lin (SlabLin.shift x.idx (.srl s)))
  return y

private theorem shiftRightConstW_sound (w : Nat → BitVec 64) (x : WWord) (s : UInt8)
    (hs : s.toNat < 64) :
    SlabSound w (shiftRightConstW x s) (fun y => y.val w = x.val w >>> s.toNat) := by
  unfold shiftRightConstW
  apply (allocPrivWord_sound w).step; intro y _
  apply (emitRow_sound w _).step; intro _ h
  rw [eqLin_sat_iff, WWord.eval_lin, eval_shift, eval_srl _ _ hs] at h
  exact SlabSound.pure w y h

private def andConstW (x : WWord) (c : BitVec 64) : SlabM WWord := do
  let y ← allocPrivWord
  emitRow ⟨x.lin, SlabLin.const c, y.lin⟩
  return y

private theorem andConstW_sound (w : Nat → BitVec 64) (x : WWord) (c : BitVec 64) :
    SlabSound w (andConstW x c) (fun y => y.val w = x.val w &&& c) := by
  unfold andConstW
  apply (allocPrivWord_sound w).step; intro y _
  apply (emitRow_sound w _).step; intro _ h
  simp only [SlabAndRow.Sat, WWord.eval_lin, eval_const] at h
  exact SlabSound.pure w y (BitVec.xor_eq_zero_iff.mp h).symm

private def andW (a b : WWord) : SlabM WWord := do
  let y ← allocPrivWord
  emitRow ⟨a.lin, b.lin, y.lin⟩
  return y

private theorem andW_sound (w : Nat → BitVec 64) (a b : WWord) :
    SlabSound w (andW a b) (fun y => y.val w = a.val w &&& b.val w) := by
  unfold andW
  apply (allocPrivWord_sound w).step; intro y _
  apply (emitRow_sound w _).step; intro _ h
  simp only [SlabAndRow.Sat, WWord.eval_lin] at h
  exact SlabSound.pure w y (BitVec.xor_eq_zero_iff.mp h).symm

private theorem toNat_pos_of_ne_zero {v : BitVec 64} (h : v ≠ 0#64) : 0 < v.toNat := by
  rcases Nat.eq_zero_or_pos v.toNat with h0 | hpos
  · exact absurd (BitVec.eq_of_toNat_eq h0) h
  · exact hpos

private def assertAndZeroW (a b : WWord) : SlabM Unit :=
  emitRow ⟨a.lin, b.lin, SlabLin.zero⟩

private theorem assertAndZeroW_sound (w : Nat → BitVec 64) (a b : WWord) :
    SlabSound w (assertAndZeroW a b) (fun _ => a.val w &&& b.val w = 0#64) := by
  unfold assertAndZeroW
  refine (emitRow_sound w _).weaken fun _ h => ?_
  simp only [SlabAndRow.Sat, WWord.eval_lin, eval_zero, BitVec.xor_zero] at h
  exact h

private def xor6W (a0 a1 a2 a3 a4 a5 : WWord) : SlabM WWord := do
  let y ← allocPrivWord
  emitRow (SlabAndRow.eqLin y.lin
    (((((a0.lin.xor a1.lin).xor a2.lin).xor a3.lin).xor a4.lin).xor a5.lin))
  return y

private theorem xor6W_sound (w : Nat → BitVec 64) (a0 a1 a2 a3 a4 a5 : WWord) :
    SlabSound w (xor6W a0 a1 a2 a3 a4 a5)
      (fun y => y.val w =
        a0.val w ^^^ a1.val w ^^^ a2.val w ^^^ a3.val w ^^^ a4.val w ^^^ a5.val w) := by
  unfold xor6W
  apply (allocPrivWord_sound w).step; intro y _
  apply (emitRow_sound w _).step; intro _ h
  simp only [eqLin_sat_iff, eval_xor, WWord.eval_lin] at h
  exact SlabSound.pure w y h

private def mul128W (a b : WWord) : SlabM (WWord × WWord) := do
  let lo ← allocPrivWord
  let hi ← allocPrivWord
  emitMulRow ⟨a.lin, b.lin, lo.lin, hi.lin⟩
  return (lo, hi)

private theorem mul128W_sound (w : Nat → BitVec 64) (a b : WWord) :
    SlabSound w (mul128W a b)
      (fun p => u128Val (p.1.val w) (p.2.val w) = (a.val w).toNat * (b.val w).toNat) := by
  unfold mul128W
  apply (allocPrivWord_sound w).step; intro lo _
  apply (allocPrivWord_sound w).step; intro hi _
  apply (emitMulRow_sound w _).step; intro _ hm
  simp only [SlabMul64Row.Sat, WWord.eval_lin] at hm
  exact SlabSound.pure w (lo, hi) hm.symm

private def add128W (x y : WWord × WWord) : SlabM (WWord × WWord) := do
  let cLo ← allocPrivWord
  let sLo ← allocPrivWord
  let cBit ← allocPrivWord
  emitRows
    [ carryRow x.1.lin y.1.lin SlabLin.zero cLo.idx
    , SlabAndRow.eqLin sLo.lin ((x.1.lin.xor y.1.lin).xor (sl1 cLo.idx))
    , SlabAndRow.eqLin cBit.lin (sr63 cLo.idx) ]
  let hi1 ← addNoOverflowW x.2 y.2
  let sHi ← addNoOverflowW hi1 cBit
  return (sLo, sHi)

private theorem add128W_sound (w : Nat → BitVec 64) (x y : WWord × WWord) :
    SlabSound w (add128W x y)
      (fun s => u128Val (s.1.val w) (s.2.val w) =
        u128Val (x.1.val w) (x.2.val w) + u128Val (y.1.val w) (y.2.val w)) := by
  unfold add128W
  apply (allocPrivWord_sound w).step; intro cLo _
  apply (allocPrivWord_sound w).step; intro sLo _
  apply (allocPrivWord_sound w).step; intro cBit _
  apply (emitRows_sound w _).step; intro _ hrows
  apply (addNoOverflowW_sound w x.2 y.2).step; intro hi1 hHi1
  apply (addNoOverflowW_sound w hi1 cBit).step; intro sHi hSHi
  apply SlabSound.pure
  have hcr := hrows _ List.mem_cons_self
  have hsr := hrows _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have hcb := hrows _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have hc := carryRow_spec (fun i hi => by rw [eval_zero]; exact zero_bits i hi) hcr
  simp only [WWord.eval_lin, eval_zero, BitVec.xor_zero,
    show ((0#64).getLsbD 0).toNat = 0 from rfl, Nat.add_zero] at hc
  rw [eqLin_sat_iff, WWord.eval_lin, eval_xor, eval_xor, WWord.eval_lin, WWord.eval_lin,
    eval_sl1] at hsr
  rw [eqLin_sat_iff, WWord.eval_lin, eval_sr63] at hcb
  have hsLoNat : (sLo.val w).toNat = ((x.1.val w).toNat + (y.1.val w).toNat) % 2 ^ 64 := by
    rw [hsr]; exact hc.2
  have hcBitNat : (cBit.val w).toNat =
      if 2 ^ 64 ≤ (x.1.val w).toNat + (y.1.val w).toNat then 1 else 0 := by
    rw [hcb]; exact hc.1
  have hx1 := (x.1.val w).isLt
  have hy1 := (y.1.val w).isLt
  have hLoEq : (sLo.val w).toNat + 2 ^ 64 * (cBit.val w).toNat =
      (x.1.val w).toNat + (y.1.val w).toNat := by
    rw [hsLoNat, hcBitNat]
    by_cases h : 2 ^ 64 ≤ (x.1.val w).toNat + (y.1.val w).toNat <;> simp [h] <;> omega
  dsimp only
  unfold u128Val
  omega

private def add128U64W (x : WWord × WWord) (yLo : WWord) : SlabM (WWord × WWord) := do
  let cLo ← allocPrivWord
  let sLo ← allocPrivWord
  let cBit ← allocPrivWord
  emitRows
    [ carryRow x.1.lin yLo.lin SlabLin.zero cLo.idx
    , SlabAndRow.eqLin sLo.lin ((x.1.lin.xor yLo.lin).xor (sl1 cLo.idx))
    , SlabAndRow.eqLin cBit.lin (sr63 cLo.idx) ]
  let sHi ← addNoOverflowW x.2 cBit
  return (sLo, sHi)

private theorem add128U64W_sound (w : Nat → BitVec 64) (x : WWord × WWord) (yLo : WWord) :
    SlabSound w (add128U64W x yLo)
      (fun s => u128Val (s.1.val w) (s.2.val w) =
        u128Val (x.1.val w) (x.2.val w) + (yLo.val w).toNat) := by
  unfold add128U64W
  apply (allocPrivWord_sound w).step; intro cLo _
  apply (allocPrivWord_sound w).step; intro sLo _
  apply (allocPrivWord_sound w).step; intro cBit _
  apply (emitRows_sound w _).step; intro _ hrows
  apply (addNoOverflowW_sound w x.2 cBit).step; intro sHi hSHi
  apply SlabSound.pure
  have hcr := hrows _ List.mem_cons_self
  have hsr := hrows _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have hcb := hrows _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have hc := carryRow_spec (fun i hi => by rw [eval_zero]; exact zero_bits i hi) hcr
  simp only [WWord.eval_lin, eval_zero, BitVec.xor_zero,
    show ((0#64).getLsbD 0).toNat = 0 from rfl, Nat.add_zero] at hc
  rw [eqLin_sat_iff, WWord.eval_lin, eval_xor, eval_xor, WWord.eval_lin, WWord.eval_lin,
    eval_sl1] at hsr
  rw [eqLin_sat_iff, WWord.eval_lin, eval_sr63] at hcb
  have hsLoNat : (sLo.val w).toNat = ((x.1.val w).toNat + (yLo.val w).toNat) % 2 ^ 64 := by
    rw [hsr]; exact hc.2
  have hcBitNat : (cBit.val w).toNat =
      if 2 ^ 64 ≤ (x.1.val w).toNat + (yLo.val w).toNat then 1 else 0 := by
    rw [hcb]; exact hc.1
  have hx1 := (x.1.val w).isLt
  have hy1 := (yLo.val w).isLt
  have hLoEq : (sLo.val w).toNat + 2 ^ 64 * (cBit.val w).toNat =
      (x.1.val w).toNat + (yLo.val w).toNat := by
    rw [hsLoNat, hcBitNat]
    by_cases h : 2 ^ 64 ≤ (x.1.val w).toNat + (yLo.val w).toNat <;> simp [h] <;> omega
  dsimp only
  unfold u128Val
  omega

private def assertEq128W (x y : WWord × WWord) : SlabM Unit := do
  assertEqW x.1 y.1
  assertEqW x.2 y.2

private theorem assertEq128W_sound (w : Nat → BitVec 64) (x y : WWord × WWord) :
    SlabSound w (assertEq128W x y)
      (fun _ => u128Val (x.1.val w) (x.2.val w) = u128Val (y.1.val w) (y.2.val w)) := by
  unfold assertEq128W
  apply (assertEqW_sound w x.1 y.1).step; intro _ h1
  refine (assertEqW_sound w x.2 y.2).weaken fun _ h2 => ?_
  unfold u128Val; rw [h1, h2]

private theorem srl63_lsb0_toNat (v : BitVec 64) :
    ((v >>> 63).getLsbD 0).toNat = (v >>> 63).toNat := by
  rw [BitVec.getLsbD, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
    Nat.testBit_eq_decide_div_mod_eq, Nat.pow_zero, Nat.div_one]
  have := v.isLt
  have : v.toNat / 2 ^ 63 < 2 := by omega
  by_cases h : v.toNat / 2 ^ 63 % 2 = 1 <;> simp [h] <;> omega

private def assertLe128W (a b : WWord × WWord) : SlabM Unit := do
  let c0 ← allocPrivWord
  let c1 ← allocPrivWord
  emitRows
    [ carryRow b.1.lin a.1.lin.not (SlabLin.const 1#64) c0.idx
    , carryRow b.2.lin a.2.lin.not (SlabLin.shift c0.idx (.srl 63)) c1.idx
    , topBitRow .always c1.idx 1#64 ]

private theorem assertLe128W_sound (w : Nat → BitVec 64) (a b : WWord × WWord) :
    SlabSound w (assertLe128W a b)
      (fun _ => u128Val (a.1.val w) (a.2.val w) ≤ u128Val (b.1.val w) (b.2.val w)) := by
  unfold assertLe128W
  apply (allocPrivWord_sound w).step; intro c0 _
  apply (allocPrivWord_sound w).step; intro c1 _
  refine (emitRows_sound w _).weaken fun _ hrows => ?_
  have h0 := hrows _ List.mem_cons_self
  have h1 := hrows _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have h2 := hrows _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have hc0 := (carryRow_spec (fun i hi => by rw [eval_const]; exact one_bits i hi) h0).1
  rw [WWord.eval_lin, eval_not, WWord.eval_lin, eval_const, BitVec.toNat_not,
    show ((1#64).getLsbD 0).toNat = 1 from by decide] at hc0
  have hcinOk : Dsig.Compiler.SlabCall.cinOk (SlabLin.shift c0.idx (.srl 63)) = true := by
    simp [Dsig.Compiler.SlabCall.cinOk, SlabLin.shift]
  have hcinBits : ∀ i, 0 < i → ((SlabLin.shift c0.idx (.srl 63)).eval w).getLsbD i = false :=
    Dsig.Compiler.SlabCall.cinOk_bits hcinOk w
  have hc1 := (carryRow_spec hcinBits h1).1
  rw [WWord.eval_lin, eval_not, WWord.eval_lin, eval_shift, eval_srl _ _ (by decide),
    BitVec.toNat_not, show UInt8.toNat 63 = 63 from rfl, srl63_lsb0_toNat, hc0] at hc1
  have htop : (w c1.idx >>> 63).toNat = 1 := by
    have ht := topBitRow_sound h2 trivial
    rw [ht]; decide
  rw [htop] at hc1
  have ha1 := (a.1.val w).isLt; have hb1 := (b.1.val w).isLt
  have ha2 := (a.2.val w).isLt; have hb2 := (b.2.val w).isLt
  unfold u128Val
  by_cases hlo : (a.1.val w).toNat ≤ (b.1.val w).toNat
  · have hge0 : 2 ^ 64 ≤ (b.1.val w).toNat + (2 ^ 64 - 1 - (a.1.val w).toNat) + 1 := by omega
    simp only [hge0, ↓reduceIte] at hc1
    by_cases hhi : 2 ^ 64 ≤ (b.2.val w).toNat + (2 ^ 64 - 1 - (a.2.val w).toNat) + 1
    · omega
    · simp only [hhi, ↓reduceIte] at hc1; omega
  · have hlt0 : ¬ (2 ^ 64 ≤ (b.1.val w).toNat + (2 ^ 64 - 1 - (a.1.val w).toNat) + 1) := by omega
    simp only [hlt0, ↓reduceIte] at hc1
    by_cases hhi : 2 ^ 64 ≤ (b.2.val w).toNat + (2 ^ 64 - 1 - (a.2.val w).toNat) + 0
    · omega
    · simp only [hhi, ↓reduceIte] at hc1; omega

private theorem xor6_bits_toNat (c0 c1 c2 c3 c4 c5 : Bool) :
    ((if c0 then 1#64 else 0#64) ^^^ (if c1 then 2#64 else 0#64) ^^^
     (if c2 then 4#64 else 0#64) ^^^ (if c3 then 8#64 else 0#64) ^^^
     (if c4 then 16#64 else 0#64) ^^^ (if c5 then 32#64 else 0#64)).toNat =
      c0.toNat + 2 * c1.toNat + 4 * c2.toNat + 8 * c3.toNat + 16 * c4.toNat + 32 * c5.toNat := by
  cases c0 <;> cases c1 <;> cases c2 <;> cases c3 <;> cases c4 <;> cases c5 <;> decide

private theorem shift6_pow62_toNat (c0 c1 c2 c3 c4 c5 : Bool) :
    let n := c0.toNat + 2 * c1.toNat + 4 * c2.toNat + 8 * c3.toNat + 16 * c4.toNat + 32 * c5.toNat
    let v0 := if c0 then (BitVec.ofNat 64 one) >>> 1 else BitVec.ofNat 64 one
    let v1 := if c1 then v0 >>> 2 else v0
    let v2 := if c2 then v1 >>> 4 else v1
    let v3 := if c3 then v2 >>> 8 else v2
    let v4 := if c4 then v3 >>> 16 else v3
    let v5 := if c5 then v4 >>> 32 else v4
    v5.toNat = if n ≤ 62 then 2 ^ (62 - n) else 0 := by
  cases c0 <;> cases c1 <;> cases c2 <;> cases c3 <;> cases c4 <;> cases c5 <;> decide

private def invPow2W (oneW bm0 bm1 bm2 bm3 bm4 bm5 : WWord) : SlabM (WWord × WWord) := do
  assertBoolW bm0
  assertBoolW bm1
  assertBoolW bm2
  assertBoolW bm3
  assertBoolW bm4
  assertBoolW bm5
  let s0 ← shiftRightConstW oneW 1
  let v0 ← selectMaskW bm0 s0 oneW
  let s1 ← shiftRightConstW v0 2
  let v1 ← selectMaskW bm1 s1 v0
  let s2 ← shiftRightConstW v1 4
  let v2 ← selectMaskW bm2 s2 v1
  let s3 ← shiftRightConstW v2 8
  let v3 ← selectMaskW bm3 s3 v2
  let s4 ← shiftRightConstW v3 16
  let v4 ← selectMaskW bm4 s4 v3
  let s5 ← shiftRightConstW v4 32
  let v5 ← selectMaskW bm5 s5 v4
  let k0 ← andConstW bm0 1#64
  let k1 ← andConstW bm1 2#64
  let k2 ← andConstW bm2 4#64
  let k3 ← andConstW bm3 8#64
  let k4 ← andConstW bm4 16#64
  let k5 ← andConstW bm5 32#64
  let n ← xor6W k0 k1 k2 k3 k4 k5
  return (n, v5)

private theorem invPow2W_sound (w : Nat → BitVec 64)
    (oneW bm0 bm1 bm2 bm3 bm4 bm5 : WWord) (hOne : oneW.val w = BitVec.ofNat 64 one) :
    SlabSound w (invPow2W oneW bm0 bm1 bm2 bm3 bm4 bm5)
      (fun res =>
        (res.2.val w).toNat =
          if (res.1.val w).toNat ≤ 62 then 2 ^ (62 - (res.1.val w).toNat) else 0) := by
  unfold invPow2W
  apply (assertBoolW_sound w bm0).step; intro _ hb0
  apply (assertBoolW_sound w bm1).step; intro _ hb1
  apply (assertBoolW_sound w bm2).step; intro _ hb2
  apply (assertBoolW_sound w bm3).step; intro _ hb3
  apply (assertBoolW_sound w bm4).step; intro _ hb4
  apply (assertBoolW_sound w bm5).step; intro _ hb5
  apply (shiftRightConstW_sound w oneW 1 (by decide)).step; intro s0 hs0
  apply (selectMaskW_sound w bm0 s0 oneW).step; intro v0 hv0
  apply (shiftRightConstW_sound w v0 2 (by decide)).step; intro s1 hs1
  apply (selectMaskW_sound w bm1 s1 v0).step; intro v1 hv1
  apply (shiftRightConstW_sound w v1 4 (by decide)).step; intro s2 hs2
  apply (selectMaskW_sound w bm2 s2 v1).step; intro v2 hv2
  apply (shiftRightConstW_sound w v2 8 (by decide)).step; intro s3 hs3
  apply (selectMaskW_sound w bm3 s3 v2).step; intro v3 hv3
  apply (shiftRightConstW_sound w v3 16 (by decide)).step; intro s4 hs4
  apply (selectMaskW_sound w bm4 s4 v3).step; intro v4 hv4
  apply (shiftRightConstW_sound w v4 32 (by decide)).step; intro s5 hs5
  apply (selectMaskW_sound w bm5 s5 v4).step; intro v5 hv5
  apply (andConstW_sound w bm0 1#64).step; intro k0 hk0
  apply (andConstW_sound w bm1 2#64).step; intro k1 hk1
  apply (andConstW_sound w bm2 4#64).step; intro k2 hk2
  apply (andConstW_sound w bm3 8#64).step; intro k3 hk3
  apply (andConstW_sound w bm4 16#64).step; intro k4 hk4
  apply (andConstW_sound w bm5 32#64).step; intro k5 hk5
  apply (xor6W_sound w k0 k1 k2 k3 k4 k5).step; intro n hn
  apply SlabSound.pure
  have hstep : ∀ (bm dst cur : BitVec 64) (sh : Nat),
      (bm = 0#64 ∨ bm = BitVec.allOnes 64) →
      ((bm = BitVec.allOnes 64 → dst = cur >>> sh) ∧ (bm = 0#64 → dst = cur)) →
      dst = if decide (bm = BitVec.allOnes 64) then cur >>> sh else cur := by
    intro bm dst cur sh hbm hsel
    rcases hbm with rfl | rfl
    · simp [hsel.2 rfl]
    · simp [hsel.1 rfl]
  have hbit : ∀ (bm k c : BitVec 64),
      (bm = 0#64 ∨ bm = BitVec.allOnes 64) → k = bm &&& c →
      k = if decide (bm = BitVec.allOnes 64) then c else 0#64 := by
    intro bm k c hbm hk
    rcases hbm with rfl | rfl
    · simp [hk]
    · rw [hk, BitVec.allOnes_and]; simp
  let c0 := decide (bm0.val w = BitVec.allOnes 64)
  let c1 := decide (bm1.val w = BitVec.allOnes 64)
  let c2 := decide (bm2.val w = BitVec.allOnes 64)
  let c3 := decide (bm3.val w = BitVec.allOnes 64)
  let c4 := decide (bm4.val w = BitVec.allOnes 64)
  let c5 := decide (bm5.val w = BitVec.allOnes 64)
  have ev0 : v0.val w = if c0 then (BitVec.ofNat 64 one) >>> 1 else BitVec.ofNat 64 one := by
    simpa [c0, hOne] using hstep _ _ _ 1 hb0 ⟨fun h => (hv0.2.1 h).trans hs0, hv0.2.2⟩
  have ev1 : v1.val w = if c1 then v0.val w >>> 2 else v0.val w := by
    simpa [c1] using hstep _ _ _ 2 hb1 ⟨fun h => (hv1.2.1 h).trans hs1, hv1.2.2⟩
  have ev2 : v2.val w = if c2 then v1.val w >>> 4 else v1.val w := by
    simpa [c2] using hstep _ _ _ 4 hb2 ⟨fun h => (hv2.2.1 h).trans hs2, hv2.2.2⟩
  have ev3 : v3.val w = if c3 then v2.val w >>> 8 else v2.val w := by
    simpa [c3] using hstep _ _ _ 8 hb3 ⟨fun h => (hv3.2.1 h).trans hs3, hv3.2.2⟩
  have ev4 : v4.val w = if c4 then v3.val w >>> 16 else v3.val w := by
    simpa [c4] using hstep _ _ _ 16 hb4 ⟨fun h => (hv4.2.1 h).trans hs4, hv4.2.2⟩
  have ev5 : v5.val w = if c5 then v4.val w >>> 32 else v4.val w := by
    simpa [c5] using hstep _ _ _ 32 hb5 ⟨fun h => (hv5.2.1 h).trans hs5, hv5.2.2⟩
  have ek0 : k0.val w = if c0 then 1#64 else 0#64 := hbit _ _ _ hb0 hk0
  have ek1 : k1.val w = if c1 then 2#64 else 0#64 := hbit _ _ _ hb1 hk1
  have ek2 : k2.val w = if c2 then 4#64 else 0#64 := hbit _ _ _ hb2 hk2
  have ek3 : k3.val w = if c3 then 8#64 else 0#64 := hbit _ _ _ hb3 hk3
  have ek4 : k4.val w = if c4 then 16#64 else 0#64 := hbit _ _ _ hb4 hk4
  have ek5 : k5.val w = if c5 then 32#64 else 0#64 := hbit _ _ _ hb5 hk5
  have hnVal : (n.val w).toNat =
      c0.toNat + 2 * c1.toNat + 4 * c2.toNat + 8 * c3.toNat + 16 * c4.toNat + 32 * c5.toNat := by
    rw [hn, ek0, ek1, ek2, ek3, ek4, ek5]
    exact xor6_bits_toNat c0 c1 c2 c3 c4 c5
  rw [hnVal, ev5, ev4, ev3, ev2, ev1, ev0]
  exact shift6_pow62_toNat c0 c1 c2 c3 c4 c5

private def dot3U128M (x0 x1 x2 y0 y1 y2 : WWord) : SlabM (WWord × WWord) := do
  let m0 ← mul128W x0 y0
  let m1 ← mul128W x1 y1
  let m2 ← mul128W x2 y2
  let m01 ← add128W m0 m1
  add128W m01 m2

private theorem dot3U128M_sound (w : Nat → BitVec 64) (x0 x1 x2 y0 y1 y2 : WWord) :
    SlabSound w (dot3U128M x0 x1 x2 y0 y1 y2)
      (fun s => u128Val (s.1.val w) (s.2.val w) =
        (x0.val w).toNat * (y0.val w).toNat +
        (x1.val w).toNat * (y1.val w).toNat +
        (x2.val w).toNat * (y2.val w).toNat) := by
  unfold dot3U128M
  apply (mul128W_sound w x0 y0).step; intro m0 h0
  apply (mul128W_sound w x1 y1).step; intro m1 h1
  apply (mul128W_sound w x2 y2).step; intro m2 h2
  apply (add128W_sound w m0 m1).step; intro m01 h01
  exact (add128W_sound w m01 m2).weaken fun _ h012 => by omega

private def hullLegCheckM (mass p w0 w1 w2 pay0 pay1 pay2 : WWord) : SlabM Unit := do
  let lhs ← mul128W mass p
  let rhs ← dot3U128M w0 w1 w2 pay0 pay1 pay2
  assertEq128W lhs rhs

private theorem hullLegCheckM_sound (w : Nat → BitVec 64)
    (mass p w0 w1 w2 pay0 pay1 pay2 : WWord) :
    SlabSound w (hullLegCheckM mass p w0 w1 w2 pay0 pay1 pay2)
      (fun _ => (mass.val w).toNat * (p.val w).toNat =
        (w0.val w).toNat * (pay0.val w).toNat +
        (w1.val w).toNat * (pay1.val w).toNat +
        (w2.val w).toNat * (pay2.val w).toNat) := by
  unfold hullLegCheckM
  apply (mul128W_sound w mass p).step; intro lhs hlhs
  apply (dot3U128M_sound w w0 w1 w2 pay0 pay1 pay2).step; intro rhs hrhs
  exact (assertEq128W_sound w lhs rhs).weaken fun _ heq => by omega

private def absDiffBoundM (dq sumDq absW : WWord) : SlabM Unit := do
  let dq2 ← addNoOverflowW dq dq
  let dq3 ← addNoOverflowW dq2 dq
  let rhs1 ← addNoOverflowW sumDq absW
  assertLeW dq3 rhs1
  let rhs2 ← addNoOverflowW dq3 absW
  assertLeW sumDq rhs2

private theorem absDiffBoundM_sound (w : Nat → BitVec 64) (dq sumDq absW : WWord) :
    SlabSound w (absDiffBoundM dq sumDq absW)
      (fun _ => ((3 * (dq.val w).toNat : Int) - ((sumDq.val w).toNat : Int)).natAbs ≤
        (absW.val w).toNat) := by
  unfold absDiffBoundM
  apply (addNoOverflowW_sound w dq dq).step; intro dq2 h2
  apply (addNoOverflowW_sound w dq2 dq).step; intro dq3 h3
  apply (addNoOverflowW_sound w sumDq absW).step; intro rhs1 hr1
  apply (assertLeW_sound w dq3 rhs1).step; intro _ hle1
  apply (addNoOverflowW_sound w dq3 absW).step; intro rhs2 hr2
  exact (assertLeW_sound w sumDq rhs2).weaken fun _ hle2 => by omega

private def expAtomCheckM
    (oneW b threeB costAfter invA0 invA1 invA2 pay0 pay1 pay2
      s rem r e threeBMinusR bm0 bm1 bm2 bm3 bm4 bm5 : WWord) : SlabM Unit := do
  let invDot ← dot3U128M invA0 invA1 invA2 pay0 pay1 pay2
  let sq ← mul128W s oneW
  let sqr ← add128U64W sq rem
  assertEq128W sqr invDot
  assertLtW rem oneW
  let d ← addNoOverflowW s costAfter
  let (n, invPow) ← invPow2W oneW bm0 bm1 bm2 bm3 bm4 bm5
  assertLtW r b
  assertNonZeroW e
  let nb ← mul128W n b
  let nbr ← add128U64W nb r
  assertEqConstW nbr.2 0#64
  assertLeW nbr.1 d
  assertAddNoOverflowW threeBMinusR r threeB
  let threeBPlusR ← addNoOverflowW threeB r
  let lhsPade ← mul128W invPow threeBMinusR
  let rhsPade ← mul128W threeBPlusR e
  assertLe128W lhsPade rhsPade

private theorem expAtomCheckM_sound (w : Nat → BitVec 64)
    (oneW b threeB costAfter invA0 invA1 invA2 pay0 pay1 pay2
      s rem r e threeBMinusR bm0 bm1 bm2 bm3 bm4 bm5 : WWord)
    (hOne : oneW.val w = BitVec.ofNat 64 one)
    (hbPos : 0 < (b.val w).toNat) (hbAdmitted : (b.val w).toNat ≤ one)
    (h3b : (threeB.val w).toNat = 3 * (b.val w).toNat) :
    SlabSound w
      (expAtomCheckM oneW b threeB costAfter invA0 invA1 invA2 pay0 pay1 pay2
        s rem r e threeBMinusR bm0 bm1 bm2 bm3 bm4 bm5)
      (fun _ => exp2Neg (b.val w).toNat
        (stateInventory [(pay0.val w).toNat, (pay1.val w).toNat, (pay2.val w).toNat]
          [(invA0.val w).toNat, (invA1.val w).toNat, (invA2.val w).toNat] +
          (costAfter.val w).toNat) ≤ (e.val w).toNat) := by
  unfold expAtomCheckM
  apply (dot3U128M_sound w invA0 invA1 invA2 pay0 pay1 pay2).step; intro invDot hDot
  apply (mul128W_sound w s oneW).step; intro sq hSq
  apply (add128U64W_sound w sq rem).step; intro sqr hSqr
  apply (assertEq128W_sound w sqr invDot).step; intro _ hEqDot
  apply (assertLtW_sound w rem oneW).step; intro _ hRemLt
  apply (addNoOverflowW_sound w s costAfter).step; intro d hD
  apply (invPow2W_sound w oneW bm0 bm1 bm2 bm3 bm4 bm5 hOne).step; intro np hInvPow
  apply (assertLtW_sound w r b).step; intro _ hRLt
  apply (assertNonZeroW_sound w e).step; intro _ hENz
  apply (mul128W_sound w np.1 b).step; intro nb hNb
  apply (add128U64W_sound w nb r).step; intro nbr hNbr
  apply (assertEqConstW_sound w nbr.2 0#64).step; intro _ hNbrHi
  apply (assertLeW_sound w nbr.1 d).step; intro _ hNbrLo
  apply (assertAddNoOverflowW_sound w threeBMinusR r threeB).step; intro _ hSub
  apply (addNoOverflowW_sound w threeB r).step; intro threeBPlusR hAdd
  apply (mul128W_sound w np.2 threeBMinusR).step; intro lhsPade hLhsP
  apply (mul128W_sound w threeBPlusR e).step; intro rhsPade hRhsP
  refine (assertLe128W_sound w lhsPade rhsPade).weaken fun _ hLePade => ?_
  have hOneNat : (oneW.val w).toNat = one := by rw [hOne]; decide
  have honePos : 0 < one := by decide
  rw [hOneNat] at hSq
  have hsEq : stateInventory [(pay0.val w).toNat, (pay1.val w).toNat, (pay2.val w).toNat]
      [(invA0.val w).toNat, (invA1.val w).toNat, (invA2.val w).toNat] = (s.val w).toNat := by
    unfold stateInventory
    have hsum : (List.zipWith (· * ·)
          [(invA0.val w).toNat, (invA1.val w).toNat, (invA2.val w).toNat]
          [(pay0.val w).toNat, (pay1.val w).toNat, (pay2.val w).toNat]).sum =
        (s.val w).toNat * one + (rem.val w).toNat := by
      simp only [List.zipWith_cons_cons, List.zipWith_nil_left, List.sum_cons, List.sum_nil,
        Nat.add_zero]
      omega
    rw [hsum, Nat.add_comm, Nat.add_mul_div_right _ _ honePos,
      Nat.div_eq_of_lt (by omega), Nat.zero_add]
  have hePos : 1 ≤ (e.val w).toNat := toNat_pos_of_ne_zero hENz
  have hdiv : (np.1.val w).toNat * (b.val w).toNat + (r.val w).toNat ≤ (d.val w).toNat := by
    have hhi0 : (nbr.2.val w).toNat = 0 := by rw [hNbrHi]; rfl
    unfold u128Val at hNb hNbr
    omega
  have h3m : (threeBMinusR.val w).toNat = 3 * (b.val w).toNat - (r.val w).toNat := by omega
  have h3p : (threeBPlusR.val w).toNat = 3 * (b.val w).toNat + (r.val w).toNat := by omega
  have hpade : (if (np.1.val w).toNat ≤ 62 then 2 ^ (62 - (np.1.val w).toNat) else 0) *
      (3 * (b.val w).toNat - (r.val w).toNat) ≤
      (3 * (b.val w).toNat + (r.val w).toNat) * (e.val w).toNat := by
    rw [← hInvPow, ← h3m, ← h3p]
    omega
  rw [hsEq, hD]
  exact exp2Neg_le_of_pade hbPos hbAdmitted hRLt hePos hdiv hpade

private def vecAt {n : Nat} (v : WVec n) (i : Nat) (hi : i < n) : WWord :=
  v.words[i]'(by rw [v.len_eq]; exact hi)

private theorem vecAt_val {n : Nat} (v : WVec n) (i : Nat) (hi : i < n) (w : Nat → BitVec 64) :
    (vecAt v i hi).val w = (v.vals w)[i]'(by simp [WVec.vals, v.len_eq, hi]) := by
  simp [vecAt, WVec.vals, WWord.val]

/-- Domain-separation tag (`10` bytes) for `ScoringDealer` 5-word state commitments:
`TurboSHAKE256("DRGDEALER1" || LE(cash, cost, inv0, inv1, inv2))`. -/
def scoringDealerCommitTag : List UInt8 := "DRGDEALER1".toUTF8.data.toList

/-- Wire handles for the full `ScoringDealer` clearing verifier circuit (`15` public words +
committed before/after dealer states and Carathéodory hull witness). -/
structure ScoringClearWires where
  pub : WVec 15
  cashBefore : WWord
  costBefore : WWord
  invB0 : WWord
  invB1 : WWord
  invB2 : WWord
  cashAfter : WWord
  costAfter : WWord
  invA0 : WWord
  invA1 : WWord
  invA2 : WWord
  p0 : WWord
  p1 : WWord
  p2 : WWord
  w0 : WWord
  w1 : WWord
  w2 : WWord
  pay00 : WWord
  pay01 : WWord
  pay02 : WWord
  pay10 : WWord
  pay11 : WWord
  pay12 : WWord
  pay20 : WWord
  pay21 : WWord
  pay22 : WWord
  deriving DecidableEq, Repr

/-- Payoff lookup helper for a 3-atom × 3-leg Carathéodory hull matrix. -/
def hullMatrixPayoff (p00 p01 p02 p10 p11 p12 p20 p21 p22 : Nat) : Nat → Nat → Int
  | 0, 0 => (p00 : Int)
  | 0, 1 => (p01 : Int)
  | 0, 2 => (p02 : Int)
  | 1, 0 => (p10 : Int)
  | 1, 1 => (p11 : Int)
  | 1, 2 => (p12 : Int)
  | 2, 0 => (p20 : Int)
  | 2, 1 => (p21 : Int)
  | 2, 2 => (p22 : Int)
  | _, _ => 0

private def solvencyNormM
    (b bpsDenom bpsMinus1 debitOut cashIn fee
      cashBefore costBefore cashAfter costAfter invA0 invA1 invA2 : WWord) :
    SlabM (WWord × WWord × WWord) := do
  let oneW ← constW (BitVec.ofNat 64 one)
  let oneConst ← constW 1#64
  let twoConst ← constW 2#64
  let expSumCap ← constW (BitVec.ofNat 64 (one + one / 64))
  assertNonZeroW b
  assertLeW b oneW
  assertAddNoOverflowW oneConst bpsMinus1 bpsDenom
  assertLeW costBefore cashBefore
  assertLeW costAfter cashAfter
  let lhsPot ← addNoOverflowW cashBefore costAfter
  let rhsPot ← addNoOverflowW cashAfter costBefore
  assertLeW lhsPot rhsPot
  let lhsBal ← addNoOverflowW cashBefore cashIn
  let rhsBal ← addNoOverflowW cashAfter debitOut
  assertEqW lhsBal rhsBal
  assertLeW fee cashIn
  let nzA0 ← isNonZeroMaskW invA0
  let nzA1 ← isNonZeroMaskW invA1
  let nzA2 ← isNonZeroMaskW invA2
  let nzA01 ← andW nzA0 nzA1
  assertAndZeroW nzA01 nzA2
  return (oneW, twoConst, expSumCap)

private theorem solvencyNormM_sound (w : Nat → BitVec 64)
    (b bpsDenom bpsMinus1 debitOut cashIn fee
      cashBefore costBefore cashAfter costAfter invA0 invA1 invA2 : WWord) :
    SlabSound w
      (solvencyNormM b bpsDenom bpsMinus1 debitOut cashIn fee
        cashBefore costBefore cashAfter costAfter invA0 invA1 invA2)
      (fun cs =>
        cs.1.val w = BitVec.ofNat 64 one ∧
        cs.2.1.val w = 2#64 ∧
        cs.2.2.val w = BitVec.ofNat 64 (one + one / 64) ∧
        1 ≤ (b.val w).toNat ∧ (b.val w).toNat ≤ one ∧
        1 + (bpsMinus1.val w).toNat = (bpsDenom.val w).toNat ∧
        (costBefore.val w).toNat ≤ (cashBefore.val w).toNat ∧
        (costAfter.val w).toNat ≤ (cashAfter.val w).toNat ∧
        (cashBefore.val w).toNat + (costAfter.val w).toNat ≤
          (cashAfter.val w).toNat + (costBefore.val w).toNat ∧
        (cashBefore.val w).toNat + (cashIn.val w).toNat =
          (cashAfter.val w).toNat + (debitOut.val w).toNat ∧
        (fee.val w).toNat ≤ (cashIn.val w).toNat ∧
        listMin [(invA0.val w).toNat, (invA1.val w).toNat, (invA2.val w).toNat] = 0) := by
  unfold solvencyNormM
  apply (constW_sound w (BitVec.ofNat 64 one)).step; intro oneW hOneW
  apply (constW_sound w 1#64).step; intro oneConst hOneConst
  apply (constW_sound w 2#64).step; intro twoConst hTwoConst
  apply (constW_sound w (BitVec.ofNat 64 (one + one / 64))).step; intro expSumCap hExpCap
  apply (assertNonZeroW_sound w b).step; intro _ hBNz
  apply (assertLeW_sound w b oneW).step; intro _ hBLe
  apply (assertAddNoOverflowW_sound w oneConst bpsMinus1 bpsDenom).step; intro _ hBps
  apply (assertLeW_sound w costBefore cashBefore).step; intro _ hSolvB
  apply (assertLeW_sound w costAfter cashAfter).step; intro _ hSolvA
  apply (addNoOverflowW_sound w cashBefore costAfter).step; intro lhsPot hLhsPot
  apply (addNoOverflowW_sound w cashAfter costBefore).step; intro rhsPot hRhsPot
  apply (assertLeW_sound w lhsPot rhsPot).step; intro _ hPotLe
  apply (addNoOverflowW_sound w cashBefore cashIn).step; intro lhsBal hLhsBal
  apply (addNoOverflowW_sound w cashAfter debitOut).step; intro rhsBal hRhsBal
  apply (assertEqW_sound w lhsBal rhsBal).step; intro _ hBalEq
  apply (assertLeW_sound w fee cashIn).step; intro _ hFeeLe
  apply (isNonZeroMaskW_sound w invA0).step; intro nzA0 hNzA0
  apply (isNonZeroMaskW_sound w invA1).step; intro nzA1 hNzA1
  apply (isNonZeroMaskW_sound w invA2).step; intro nzA2 hNzA2
  apply (andW_sound w nzA0 nzA1).step; intro nzA01 hNzA01
  apply (assertAndZeroW_sound w nzA01 nzA2).step; intro _ hNzZero
  apply SlabSound.pure
  have hOneNat : (oneW.val w).toNat = one := by rw [hOneW]; decide
  have hOneConstNat : (oneConst.val w).toNat = 1 := by rw [hOneConst]; decide
  have hbPos : 1 ≤ (b.val w).toNat := toNat_pos_of_ne_zero hBNz
  have hBalNat : (cashBefore.val w).toNat + (cashIn.val w).toNat =
      (cashAfter.val w).toNat + (debitOut.val w).toNat := by
    have := congrArg BitVec.toNat hBalEq; omega
  have hMinZero : listMin [(invA0.val w).toNat, (invA1.val w).toNat, (invA2.val w).toNat] = 0 := by
    rw [hNzA01, hNzA0, hNzA1, hNzA2] at hNzZero
    by_cases h0 : invA0.val w = 0#64
    · have : (invA0.val w).toNat = 0 := by rw [h0]; rfl
      simp [listMin, this]
    · by_cases h1 : invA1.val w = 0#64
      · have : (invA1.val w).toNat = 0 := by rw [h1]; rfl
        simp [listMin, this]
      · by_cases h2 : invA2.val w = 0#64
        · have : (invA2.val w).toNat = 0 := by rw [h2]; rfl
          simp [listMin, this]
        · simp [h0, h1, h2] at hNzZero
  exact ⟨hOneW, hTwoConst, hExpCap, hbPos, by omega, by omega, hSolvB, hSolvA, by omega, hBalNat,
    hFeeLe, hMinZero⟩

private def hullCertM
    (oneW p0 p1 p2 w0 w1 w2
      pay00 pay01 pay02 pay10 pay11 pay12 pay20 pay21 pay22 : WWord) : SlabM Unit := do
  assertNonZeroW w0
  assertNonZeroW w1
  assertNonZeroW w2
  let w01 ← addNoOverflowW w0 w1
  let mass ← addNoOverflowW w01 w2
  let p01 ← addNoOverflowW p0 p1
  let pSum ← addNoOverflowW p01 p2
  assertEqW pSum oneW
  let q001 ← addNoOverflowW pay00 pay01
  let q0Sum ← addNoOverflowW q001 pay02
  assertEqW q0Sum oneW
  let q101 ← addNoOverflowW pay10 pay11
  let q1Sum ← addNoOverflowW q101 pay12
  assertEqW q1Sum oneW
  let q201 ← addNoOverflowW pay20 pay21
  let q2Sum ← addNoOverflowW q201 pay22
  assertEqW q2Sum oneW
  hullLegCheckM mass p0 w0 w1 w2 pay00 pay10 pay20
  hullLegCheckM mass p1 w0 w1 w2 pay01 pay11 pay21
  hullLegCheckM mass p2 w0 w1 w2 pay02 pay12 pay22

private theorem hullCertM_sound (w : Nat → BitVec 64)
    (oneW p0 p1 p2 w0 w1 w2
      pay00 pay01 pay02 pay10 pay11 pay12 pay20 pay21 pay22 : WWord)
    (hOneW : oneW.val w = BitVec.ofNat 64 one) :
    SlabSound w
      (hullCertM oneW p0 p1 p2 w0 w1 w2 pay00 pay01 pay02 pay10 pay11 pay12 pay20 pay21 pay22)
      (fun _ =>
        (p0.val w).toNat + (p1.val w).toNat + (p2.val w).toNat = one ∧
        checkHullPriceCert
          (hullMatrixPayoff (pay00.val w).toNat (pay01.val w).toNat (pay02.val w).toNat
            (pay10.val w).toNat (pay11.val w).toNat (pay12.val w).toNat
            (pay20.val w).toNat (pay21.val w).toNat (pay22.val w).toNat)
          [((p0.val w).toNat : Int), ((p1.val w).toNat : Int), ((p2.val w).toNat : Int)] 3
          [⟨0, (w0.val w).toNat⟩, ⟨1, (w1.val w).toNat⟩, ⟨2, (w2.val w).toNat⟩] = true) := by
  unfold hullCertM
  apply (assertNonZeroW_sound w w0).step; intro _ hW0Nz
  apply (assertNonZeroW_sound w w1).step; intro _ hW1Nz
  apply (assertNonZeroW_sound w w2).step; intro _ hW2Nz
  apply (addNoOverflowW_sound w w0 w1).step; intro w01 hW01
  apply (addNoOverflowW_sound w w01 w2).step; intro mass hMass
  apply (addNoOverflowW_sound w p0 p1).step; intro p01 hP01
  apply (addNoOverflowW_sound w p01 p2).step; intro pSum hPSum
  apply (assertEqW_sound w pSum oneW).step; intro _ hPSumEq
  apply (addNoOverflowW_sound w pay00 pay01).step; intro q001 _
  apply (addNoOverflowW_sound w q001 pay02).step; intro q0Sum _
  apply (assertEqW_sound w q0Sum oneW).step; intro _ _
  apply (addNoOverflowW_sound w pay10 pay11).step; intro q101 _
  apply (addNoOverflowW_sound w q101 pay12).step; intro q1Sum _
  apply (assertEqW_sound w q1Sum oneW).step; intro _ _
  apply (addNoOverflowW_sound w pay20 pay21).step; intro q201 _
  apply (addNoOverflowW_sound w q201 pay22).step; intro q2Sum _
  apply (assertEqW_sound w q2Sum oneW).step; intro _ _
  apply (hullLegCheckM_sound w mass p0 w0 w1 w2 pay00 pay10 pay20).step; intro _ hHull0
  apply (hullLegCheckM_sound w mass p1 w0 w1 w2 pay01 pay11 pay21).step; intro _ hHull1
  refine (hullLegCheckM_sound w mass p2 w0 w1 w2 pay02 pay12 pay22).weaken fun _ hHull2 => ?_
  have hOneNat : (oneW.val w).toNat = one := by rw [hOneW]; decide
  have hw0Pos : 0 < (w0.val w).toNat := toNat_pos_of_ne_zero hW0Nz
  have hw1Pos : 0 < (w1.val w).toNat := toNat_pos_of_ne_zero hW1Nz
  have hw2Pos : 0 < (w2.val w).toNat := toNat_pos_of_ne_zero hW2Nz
  have hPSumNat : (p0.val w).toNat + (p1.val w).toNat + (p2.val w).toNat = one := by
    have := congrArg BitVec.toNat hPSumEq; omega
  have hmEq : (mass.val w).toNat = (w0.val w).toNat + (w1.val w).toNat + (w2.val w).toNat := by omega
  rw [hmEq] at hHull0 hHull1 hHull2
  refine ⟨hPSumNat, ?_⟩
  simp only [checkHullPriceCert, totalInt, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, List.length_cons, List.length_nil, List.all_cons, List.all_nil,
    Bool.and_eq_true, decide_eq_true_eq, List.range_succ, List.range_zero,
    List.cons_append, List.nil_append, intAt, hullMatrixPayoff,
    List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, Int.add_zero]
  refine ⟨⟨⟨by omega, by omega⟩, ⟨hw0Pos, hw1Pos, hw2Pos, trivial⟩⟩, ?_⟩
  refine ⟨?_, ?_, ?_, trivial⟩
  · have h0 : ((w0.val w).toNat + ((w1.val w).toNat + (w2.val w).toNat)) * (p0.val w).toNat =
        (w0.val w).toNat * (pay00.val w).toNat +
          ((w1.val w).toNat * (pay10.val w).toNat + (w2.val w).toNat * (pay20.val w).toNat) := by
      rw [← Nat.add_assoc, ← Nat.add_assoc]; exact hHull0
    exact_mod_cast h0
  · have h1 : ((w0.val w).toNat + ((w1.val w).toNat + (w2.val w).toNat)) * (p1.val w).toNat =
        (w0.val w).toNat * (pay01.val w).toNat +
          ((w1.val w).toNat * (pay11.val w).toNat + (w2.val w).toNat * (pay21.val w).toNat) := by
      rw [← Nat.add_assoc, ← Nat.add_assoc]; exact hHull1
    exact_mod_cast h1
  · have h2 : ((w0.val w).toNat + ((w1.val w).toNat + (w2.val w).toNat)) * (p2.val w).toNat =
        (w0.val w).toNat * (pay02.val w).toNat +
          ((w1.val w).toNat * (pay12.val w).toNat + (w2.val w).toNat * (pay22.val w).toNat) := by
      rw [← Nat.add_assoc, ← Nat.add_assoc]; exact hHull2
    exact_mod_cast h2

private def supportHyperplaneM
    (oneW debitOut fee cashIn p0 p1 p2 invB0 invB1 invB2 invA0 invA1 invA2 : WWord) :
    SlabM Unit := do
  let debitPlusFee ← addNoOverflowW debitOut fee
  let lhsCash ← mul128W oneW debitPlusFee
  let lhsInv ← dot3U128M p0 p1 p2 invB0 invB1 invB2
  let lhsSup ← add128W lhsCash lhsInv
  let rhsCash ← mul128W oneW cashIn
  let rhsInv ← dot3U128M p0 p1 p2 invA0 invA1 invA2
  let rhsSup ← add128W rhsCash rhsInv
  assertLe128W lhsSup rhsSup

private theorem supportHyperplaneM_sound (w : Nat → BitVec 64)
    (oneW debitOut fee cashIn p0 p1 p2 invB0 invB1 invB2 invA0 invA1 invA2 : WWord)
    (hOneW : oneW.val w = BitVec.ofNat 64 one) :
    SlabSound w
      (supportHyperplaneM oneW debitOut fee cashIn p0 p1 p2 invB0 invB1 invB2 invA0 invA1 invA2)
      (fun _ =>
        one * ((debitOut.val w).toNat + (fee.val w).toNat) +
          ((p0.val w).toNat * (invB0.val w).toNat + (p1.val w).toNat * (invB1.val w).toNat +
           (p2.val w).toNat * (invB2.val w).toNat) ≤
        one * (cashIn.val w).toNat +
          ((p0.val w).toNat * (invA0.val w).toNat + (p1.val w).toNat * (invA1.val w).toNat +
           (p2.val w).toNat * (invA2.val w).toNat)) := by
  unfold supportHyperplaneM
  apply (addNoOverflowW_sound w debitOut fee).step; intro debitPlusFee hDF
  apply (mul128W_sound w oneW debitPlusFee).step; intro lhsCash hLhsC
  apply (dot3U128M_sound w p0 p1 p2 invB0 invB1 invB2).step; intro lhsInv hLhsI
  apply (add128W_sound w lhsCash lhsInv).step; intro lhsSup hLhsS
  apply (mul128W_sound w oneW cashIn).step; intro rhsCash hRhsC
  apply (dot3U128M_sound w p0 p1 p2 invA0 invA1 invA2).step; intro rhsInv hRhsI
  apply (add128W_sound w rhsCash rhsInv).step; intro rhsSup hRhsS
  refine (assertLe128W_sound w lhsSup rhsSup).weaken fun _ hSupLe => ?_
  have hOneNat : (oneW.val w).toNat = one := by rw [hOneW]; decide
  have h1 : (oneW.val w).toNat * (debitPlusFee.val w).toNat =
      one * ((debitOut.val w).toNat + (fee.val w).toNat) := by rw [hOneNat, ← hDF]
  have h2 : (oneW.val w).toNat * (cashIn.val w).toNat = one * (cashIn.val w).toNat := by
    rw [hOneNat]
  omega

private def dispersionFeeM
    (twoConst kappa kappaPrime bpsDenom bpsMinus1 fee
      invB0 invB1 invB2 invA0 invA1 invA2
      shiftW dq0 dq1 dq2 minD maxD rClaim abs0 abs1 abs2 gClaim : WWord) : SlabM Unit := do
  let shL0 ← addNoOverflowW invA0 shiftW
  let shR0 ← addNoOverflowW invB0 dq0
  assertEqW shL0 shR0
  let shL1 ← addNoOverflowW invA1 shiftW
  let shR1 ← addNoOverflowW invB1 dq1
  assertEqW shL1 shR1
  let shL2 ← addNoOverflowW invA2 shiftW
  let shR2 ← addNoOverflowW invB2 dq2
  assertEqW shL2 shR2
  assertLeW minD dq0
  assertLeW minD dq1
  assertLeW minD dq2
  assertLeW dq0 maxD
  assertLeW dq1 maxD
  assertLeW dq2 maxD
  assertAddNoOverflowW minD rClaim maxD
  let dq01 ← addNoOverflowW dq0 dq1
  let sumDq ← addNoOverflowW dq01 dq2
  absDiffBoundM dq0 sumDq abs0
  absDiffBoundM dq1 sumDq abs1
  absDiffBoundM dq2 sumDq abs2
  let abs01 ← addNoOverflowW abs0 abs1
  let absSum ← addNoOverflowW abs01 abs2
  let g2 ← addNoOverflowW gClaim gClaim
  let g3 ← addNoOverflowW g2 gClaim
  let g3Plus2 ← addNoOverflowW g3 twoConst
  assertLeW absSum g3Plus2
  let kg ← mul128W kappa gClaim
  let kr ← mul128W kappaPrime rClaim
  let feeNum ← add128W kg kr
  let bf ← mul128W bpsDenom fee
  let feeCap ← add128U64W bf bpsMinus1
  assertLe128W feeNum feeCap

private theorem dispersionFeeM_sound (w : Nat → BitVec 64)
    (twoConst kappa kappaPrime bpsDenom bpsMinus1 fee
      invB0 invB1 invB2 invA0 invA1 invA2
      shiftW dq0 dq1 dq2 minD maxD rClaim abs0 abs1 abs2 gClaim : WWord)
    (hTwoConst : twoConst.val w = 2#64)
    (hBps : 1 + (bpsMinus1.val w).toNat = (bpsDenom.val w).toNat) :
    SlabSound w
      (dispersionFeeM twoConst kappa kappaPrime bpsDenom bpsMinus1 fee
        invB0 invB1 invB2 invA0 invA1 invA2
        shiftW dq0 dq1 dq2 minD maxD rClaim abs0 abs1 abs2 gClaim)
      (fun _ => dispersionFee (kappa.val w).toNat (kappaPrime.val w).toNat (bpsDenom.val w).toNat
        [((invA0.val w).toNat : Int) - ((invB0.val w).toNat : Int),
         ((invA1.val w).toNat : Int) - ((invB1.val w).toNat : Int),
         ((invA2.val w).toNat : Int) - ((invB2.val w).toNat : Int)] ≤ (fee.val w).toNat) := by
  unfold dispersionFeeM
  apply (addNoOverflowW_sound w invA0 shiftW).step; intro shL0 hShL0
  apply (addNoOverflowW_sound w invB0 dq0).step; intro shR0 hShR0
  apply (assertEqW_sound w shL0 shR0).step; intro _ hShEq0
  apply (addNoOverflowW_sound w invA1 shiftW).step; intro shL1 hShL1
  apply (addNoOverflowW_sound w invB1 dq1).step; intro shR1 hShR1
  apply (assertEqW_sound w shL1 shR1).step; intro _ hShEq1
  apply (addNoOverflowW_sound w invA2 shiftW).step; intro shL2 hShL2
  apply (addNoOverflowW_sound w invB2 dq2).step; intro shR2 hShR2
  apply (assertEqW_sound w shL2 shR2).step; intro _ hShEq2
  apply (assertLeW_sound w minD dq0).step; intro _ hMin0
  apply (assertLeW_sound w minD dq1).step; intro _ hMin1
  apply (assertLeW_sound w minD dq2).step; intro _ hMin2
  apply (assertLeW_sound w dq0 maxD).step; intro _ hMax0
  apply (assertLeW_sound w dq1 maxD).step; intro _ hMax1
  apply (assertLeW_sound w dq2 maxD).step; intro _ hMax2
  apply (assertAddNoOverflowW_sound w minD rClaim maxD).step; intro _ hRClaim
  apply (addNoOverflowW_sound w dq0 dq1).step; intro dq01 hDq01
  apply (addNoOverflowW_sound w dq01 dq2).step; intro sumDq hSumDq
  apply (absDiffBoundM_sound w dq0 sumDq abs0).step; intro _ hAbs0
  apply (absDiffBoundM_sound w dq1 sumDq abs1).step; intro _ hAbs1
  apply (absDiffBoundM_sound w dq2 sumDq abs2).step; intro _ hAbs2
  apply (addNoOverflowW_sound w abs0 abs1).step; intro abs01 hAbs01
  apply (addNoOverflowW_sound w abs01 abs2).step; intro absSum hAbsSum
  apply (addNoOverflowW_sound w gClaim gClaim).step; intro g2 hG2
  apply (addNoOverflowW_sound w g2 gClaim).step; intro g3 hG3
  apply (addNoOverflowW_sound w g3 twoConst).step; intro g3Plus2 hG3P2
  apply (assertLeW_sound w absSum g3Plus2).step; intro _ hAbsLe
  apply (mul128W_sound w kappa gClaim).step; intro kg hKg
  apply (mul128W_sound w kappaPrime rClaim).step; intro kr hKr
  apply (add128W_sound w kg kr).step; intro feeNum hFeeNum
  apply (mul128W_sound w bpsDenom fee).step; intro bf hBf
  apply (add128U64W_sound w bf bpsMinus1).step; intro feeCap hFeeCap
  refine (assertLe128W_sound w feeNum feeCap).weaken fun _ hFeeNumLe => ?_
  have hTwoConstNat : (twoConst.val w).toNat = 2 := by rw [hTwoConst]; decide
  have hsh0 : ((dq0.val w).toNat : Int) =
      (((invA0.val w).toNat : Int) - ((invB0.val w).toNat : Int)) + ((shiftW.val w).toNat : Int) := by
    have := congrArg BitVec.toNat hShEq0; omega
  have hsh1 : ((dq1.val w).toNat : Int) =
      (((invA1.val w).toNat : Int) - ((invB1.val w).toNat : Int)) + ((shiftW.val w).toNat : Int) := by
    have := congrArg BitVec.toNat hShEq1; omega
  have hsh2 : ((dq2.val w).toNat : Int) =
      (((invA2.val w).toNat : Int) - ((invB2.val w).toNat : Int)) + ((shiftW.val w).toNat : Int) := by
    have := congrArg BitVec.toNat hShEq2; omega
  have hmap : [((dq0.val w).toNat : Int), ((dq1.val w).toNat : Int), ((dq2.val w).toNat : Int)] =
      ([((invA0.val w).toNat : Int) - ((invB0.val w).toNat : Int),
        ((invA1.val w).toNat : Int) - ((invB1.val w).toNat : Int),
        ((invA2.val w).toNat : Int) - ((invB2.val w).toNat : Int)]).map
        (· + ((shiftW.val w).toNat : Int)) := by
    simp [hsh0, hsh1, hsh2]
  rw [← dispersionFee_wash_invariant _ _ _ _ ((shiftW.val w).toNat : Int), ← hmap]
  have hG : grossDispersion
      [((dq0.val w).toNat : Int), ((dq1.val w).toNat : Int), ((dq2.val w).toNat : Int)] ≤
      (gClaim.val w).toNat := by
    unfold grossDispersion
    simp only [List.length_cons, List.length_nil, show (3 : Nat) ≠ 0 by decide, ↓reduceIte,
      List.sum_cons, List.sum_nil, Int.add_zero, List.map_cons, List.map_nil, Nat.add_zero]
    have hsumAbs :
        ((3 : Int) * ((dq0.val w).toNat : Int) - ((sumDq.val w).toNat : Int)).natAbs +
        ((3 : Int) * ((dq1.val w).toNat : Int) - ((sumDq.val w).toNat : Int)).natAbs +
        ((3 : Int) * ((dq2.val w).toNat : Int) - ((sumDq.val w).toNat : Int)).natAbs ≤
        3 * (gClaim.val w).toNat + 2 := by
      have ha0 : ((3 : Int) * ((dq0.val w).toNat : Int) - ((sumDq.val w).toNat : Int)).natAbs ≤
          (abs0.val w).toNat := hAbs0
      have ha1 : ((3 : Int) * ((dq1.val w).toNat : Int) - ((sumDq.val w).toNat : Int)).natAbs ≤
          (abs1.val w).toNat := hAbs1
      have ha2 : ((3 : Int) * ((dq2.val w).toNat : Int) - ((sumDq.val w).toNat : Int)).natAbs ≤
          (abs2.val w).toNat := hAbs2
      omega
    have hAssoc : ((dq0.val w).toNat : Int) + (((dq1.val w).toNat : Int) + ((dq2.val w).toNat : Int)) =
        ((sumDq.val w).toNat : Int) := by omega
    rw [hAssoc]
    omega
  have hR : strandResidualSpan
      [((dq0.val w).toNat : Int), ((dq1.val w).toNat : Int), ((dq2.val w).toNat : Int)] ≤
      (rClaim.val w).toNat := by
    simp only [strandResidualSpan, maxInt, minInt]
    omega
  unfold dispersionFee
  have hbpsPos : 0 < (bpsDenom.val w).toNat := by omega
  have hnumLe : (kappa.val w).toNat * grossDispersion
        [((dq0.val w).toNat : Int), ((dq1.val w).toNat : Int), ((dq2.val w).toNat : Int)] +
      (kappaPrime.val w).toNat * strandResidualSpan
        [((dq0.val w).toNat : Int), ((dq1.val w).toNat : Int), ((dq2.val w).toNat : Int)] ≤
      (bpsDenom.val w).toNat * (fee.val w).toNat + ((bpsDenom.val w).toNat - 1) := by
    have hm1 := Nat.mul_le_mul_left (kappa.val w).toNat hG
    have hm2 := Nat.mul_le_mul_left (kappaPrime.val w).toNat hR
    omega
  have hdivLe : ((bpsDenom.val w).toNat * (fee.val w).toNat + ((bpsDenom.val w).toNat - 1)) /
      (bpsDenom.val w).toNat = (fee.val w).toNat := by
    rw [Nat.mul_comm, Nat.add_comm, Nat.add_mul_div_right _ _ hbpsPos,
      Nat.div_eq_of_lt (by omega), Nat.zero_add]
  exact Nat.le_trans (Nat.div_le_div_right hnumLe) (Nat.le_of_eq hdivLe)

private def expBoundM
    (oneW expSumCap b costAfter invA0 invA1 invA2
      pay00 pay01 pay02 pay10 pay11 pay12 pay20 pay21 pay22
      s0 rem0 r0 e0 tb0 bm00 bm01 bm02 bm03 bm04 bm05
      s1 rem1 r1 e1 tb1 bm10 bm11 bm12 bm13 bm14 bm15
      s2 rem2 r2 e2 tb2 bm20 bm21 bm22 bm23 bm24 bm25 : WWord) : SlabM Unit := do
  let twoB ← addNoOverflowW b b
  let threeB ← addNoOverflowW twoB b
  expAtomCheckM oneW b threeB costAfter invA0 invA1 invA2 pay00 pay01 pay02
    s0 rem0 r0 e0 tb0 bm00 bm01 bm02 bm03 bm04 bm05
  expAtomCheckM oneW b threeB costAfter invA0 invA1 invA2 pay10 pay11 pay12
    s1 rem1 r1 e1 tb1 bm10 bm11 bm12 bm13 bm14 bm15
  expAtomCheckM oneW b threeB costAfter invA0 invA1 invA2 pay20 pay21 pay22
    s2 rem2 r2 e2 tb2 bm20 bm21 bm22 bm23 bm24 bm25
  let e01 ← addNoOverflowW e0 e1
  let eSum ← addNoOverflowW e01 e2
  assertLeW eSum expSumCap

private theorem expBoundM_sound (w : Nat → BitVec 64)
    (oneW expSumCap b costAfter invA0 invA1 invA2
      pay00 pay01 pay02 pay10 pay11 pay12 pay20 pay21 pay22
      s0 rem0 r0 e0 tb0 bm00 bm01 bm02 bm03 bm04 bm05
      s1 rem1 r1 e1 tb1 bm10 bm11 bm12 bm13 bm14 bm15
      s2 rem2 r2 e2 tb2 bm20 bm21 bm22 bm23 bm24 bm25 : WWord)
    (hOneW : oneW.val w = BitVec.ofNat 64 one)
    (hExpCap : expSumCap.val w = BitVec.ofNat 64 (one + one / 64))
    (hbPos : 0 < (b.val w).toNat) (hbAdmitted : (b.val w).toNat ≤ one) :
    SlabSound w
      (expBoundM oneW expSumCap b costAfter invA0 invA1 invA2
        pay00 pay01 pay02 pay10 pay11 pay12 pay20 pay21 pay22
        s0 rem0 r0 e0 tb0 bm00 bm01 bm02 bm03 bm04 bm05
        s1 rem1 r1 e1 tb1 bm10 bm11 bm12 bm13 bm14 bm15
        s2 rem2 r2 e2 tb2 bm20 bm21 bm22 bm23 bm24 bm25)
      (fun _ =>
        exp2Neg (b.val w).toNat (stateInventory [(pay00.val w).toNat, (pay01.val w).toNat, (pay02.val w).toNat]
            [(invA0.val w).toNat, (invA1.val w).toNat, (invA2.val w).toNat] + (costAfter.val w).toNat) +
        exp2Neg (b.val w).toNat (stateInventory [(pay10.val w).toNat, (pay11.val w).toNat, (pay12.val w).toNat]
            [(invA0.val w).toNat, (invA1.val w).toNat, (invA2.val w).toNat] + (costAfter.val w).toNat) +
        exp2Neg (b.val w).toNat (stateInventory [(pay20.val w).toNat, (pay21.val w).toNat, (pay22.val w).toNat]
            [(invA0.val w).toNat, (invA1.val w).toNat, (invA2.val w).toNat] + (costAfter.val w).toNat) ≤
          one + one / 64) := by
  unfold expBoundM
  apply (addNoOverflowW_sound w b b).step; intro twoB h2B
  apply (addNoOverflowW_sound w twoB b).step; intro threeB h3B
  have h3BNat : (threeB.val w).toNat = 3 * (b.val w).toNat := by omega
  apply (expAtomCheckM_sound w oneW b threeB costAfter invA0 invA1 invA2 pay00 pay01 pay02
    s0 rem0 r0 e0 tb0 bm00 bm01 bm02 bm03 bm04 bm05 hOneW hbPos hbAdmitted h3BNat).step
  intro _ hExp0
  apply (expAtomCheckM_sound w oneW b threeB costAfter invA0 invA1 invA2 pay10 pay11 pay12
    s1 rem1 r1 e1 tb1 bm10 bm11 bm12 bm13 bm14 bm15 hOneW hbPos hbAdmitted h3BNat).step
  intro _ hExp1
  apply (expAtomCheckM_sound w oneW b threeB costAfter invA0 invA1 invA2 pay20 pay21 pay22
    s2 rem2 r2 e2 tb2 bm20 bm21 bm22 bm23 bm24 bm25 hOneW hbPos hbAdmitted h3BNat).step
  intro _ hExp2
  apply (addNoOverflowW_sound w e0 e1).step; intro e01 hE01
  apply (addNoOverflowW_sound w e01 e2).step; intro eSum hESum
  refine (assertLeW_sound w eSum expSumCap).weaken fun _ hESumLe => ?_
  have hExpCapNat : (expSumCap.val w).toNat = one + one / 64 := by rw [hExpCap]; decide
  omega

/-! None of the parts makes a public word. -/

private theorem solvencyNormM_pubIoRev
    (b bpsDenom bpsMinus1 debitOut cashIn fee cashBefore costBefore cashAfter costAfter invA0 invA1 invA2 : WWord) (st : SlabSt) :
    ((solvencyNormM b bpsDenom bpsMinus1 debitOut cashIn fee cashBefore costBefore cashAfter costAfter invA0 invA1 invA2).run st).2.pubIoRev = st.pubIoRev := rfl

private theorem hullCertM_pubIoRev
    (oneW p0 p1 p2 w0 w1 w2 pay00 pay01 pay02 pay10 pay11 pay12 pay20 pay21 pay22 : WWord) (st : SlabSt) :
    ((hullCertM oneW p0 p1 p2 w0 w1 w2 pay00 pay01 pay02 pay10 pay11 pay12 pay20 pay21 pay22).run st).2.pubIoRev = st.pubIoRev := rfl

private theorem supportHyperplaneM_pubIoRev
    (oneW debitOut fee cashIn p0 p1 p2 invB0 invB1 invB2 invA0 invA1 invA2 : WWord) (st : SlabSt) :
    ((supportHyperplaneM oneW debitOut fee cashIn p0 p1 p2 invB0 invB1 invB2 invA0 invA1 invA2).run st).2.pubIoRev = st.pubIoRev := rfl

private theorem dispersionFeeM_pubIoRev
    (twoConst kappa kappaPrime bpsDenom bpsMinus1 fee invB0 invB1 invB2 invA0 invA1 invA2 shiftW dq0 dq1 dq2 minD maxD rClaim abs0 abs1 abs2 gClaim : WWord) (st : SlabSt) :
    ((dispersionFeeM twoConst kappa kappaPrime bpsDenom bpsMinus1 fee invB0 invB1 invB2 invA0 invA1 invA2 shiftW dq0 dq1 dq2 minD maxD rClaim abs0 abs1 abs2 gClaim).run st).2.pubIoRev = st.pubIoRev := rfl

private theorem expAtomCheckM_pubIoRev
    (oneW b threeB costAfter invA0 invA1 invA2 pay0 pay1 pay2 s rem r e threeBMinusR bm0 bm1 bm2 bm3 bm4 bm5 : WWord) (st : SlabSt) :
    ((expAtomCheckM oneW b threeB costAfter invA0 invA1 invA2 pay0 pay1 pay2 s rem r e threeBMinusR bm0 bm1 bm2 bm3 bm4 bm5).run st).2.pubIoRev = st.pubIoRev := rfl

private theorem expBoundM_pubIoRev
    (oneW expSumCap b costAfter invA0 invA1 invA2 pay00 pay01 pay02 pay10 pay11 pay12 pay20 pay21 pay22 s0 rem0 r0 e0 tb0 bm00 bm01 bm02 bm03 bm04 bm05 s1 rem1 r1 e1 tb1 bm10 bm11 bm12 bm13 bm14 bm15 s2 rem2 r2 e2 tb2 bm20 bm21 bm22 bm23 bm24 bm25 : WWord) (st : SlabSt) :
    ((expBoundM oneW expSumCap b costAfter invA0 invA1 invA2 pay00 pay01 pay02 pay10 pay11 pay12 pay20 pay21 pay22 s0 rem0 r0 e0 tb0 bm00 bm01 bm02 bm03 bm04 bm05 s1 rem1 r1 e1 tb1 bm10 bm11 bm12 bm13 bm14 bm15 s2 rem2 r2 e2 tb2 bm20 bm21 bm22 bm23 bm24 bm25).run st).2.pubIoRev = st.pubIoRev := by
  simp [expBoundM, expAtomCheckM_pubIoRev]

/-- Monadic `SlabM` specification of the full `ScoringDealer` clearing verifier circuit (`K = 3`
basis legs, `A = 3` Carathéodory hull atoms, `15` public words, `44` 64×64->128-bit `SlabMul64Row`
multiplications, two inline `TurboSHAKE256("DRGDEALER1" || ...)` state commitments):
1. Authenticates `(cashBefore, costBefore, invB0..2)` and `(cashAfter, costAfter, invA0..2)`
   against `stateBeforeCommit` and `stateAfterCommit`.
2. Enforces `1 ≤ b ≤ Q62_ONE`, `1 ≤ bpsDenom`, solvency, potential non-decrease, cash conservation,
   fee coverage, and normalized post-trade inventory (`min invAfter = 0`).
3. Enforces exact 128-bit Carathéodory convex-hull equality `mass * p_j = ∑ w_a * pay_{a,j}`
   (`w_a ≥ 1`, `∑ p_j = Q62_ONE`, `∑ pay_{a,j} = Q62_ONE`), certifying the supplied rows. The market version binds them to named outcomes.
4. Enforces the 128-bit hull-priced supporting-hyperplane no-drain bound.
5. Enforces the wash-invariant `κG + κ'R` `dispersionFee ≤ fee` floor on `invAfter - invBefore`.
6. Enforces the in-circuit Padé `[1,1]` `exp2Neg` `costAfter` lower bound
   `∑_{a<3} exp2Neg b (stateInventory pay_a invAfter + costAfter) ≤ one + one / 64`, blocking
   forged low `costAfter` / `costAfter = 0` drains completely. -/
def scoringDealerClearM : SlabM ScoringClearWires := do
  -- 15 public words (`0..14`) + 70 private witness input words (`15..84`):
  let pub ← allocPubVec 15
  let priv ← allocPrivVec 70
  let stateBeforeCommit : WVec 4 := ⟨pub.words.take 4, by simp [pub.len_eq]⟩
  let stateAfterCommit : WVec 4 := ⟨(pub.words.drop 4).take 4, by simp [pub.len_eq]⟩
  let b := vecAt pub 8 (by decide)
  let kappa := vecAt pub 9 (by decide)
  let kappaPrime := vecAt pub 10 (by decide)
  let bpsDenom := vecAt pub 11 (by decide)
  let debitOut := vecAt pub 12 (by decide)
  let cashIn := vecAt pub 13 (by decide)
  let fee := vecAt pub 14 (by decide)
  let cashBefore := vecAt priv 0 (by decide)
  let costBefore := vecAt priv 1 (by decide)
  let invB0 := vecAt priv 2 (by decide)
  let invB1 := vecAt priv 3 (by decide)
  let invB2 := vecAt priv 4 (by decide)
  let cashAfter := vecAt priv 5 (by decide)
  let costAfter := vecAt priv 6 (by decide)
  let invA0 := vecAt priv 7 (by decide)
  let invA1 := vecAt priv 8 (by decide)
  let invA2 := vecAt priv 9 (by decide)
  let p0 := vecAt priv 10 (by decide)
  let p1 := vecAt priv 11 (by decide)
  let p2 := vecAt priv 12 (by decide)
  let w0 := vecAt priv 13 (by decide)
  let w1 := vecAt priv 14 (by decide)
  let w2 := vecAt priv 15 (by decide)
  let pay00 := vecAt priv 16 (by decide)
  let pay01 := vecAt priv 17 (by decide)
  let pay02 := vecAt priv 18 (by decide)
  let pay10 := vecAt priv 19 (by decide)
  let pay11 := vecAt priv 20 (by decide)
  let pay12 := vecAt priv 21 (by decide)
  let pay20 := vecAt priv 22 (by decide)
  let pay21 := vecAt priv 23 (by decide)
  let pay22 := vecAt priv 24 (by decide)
  let bpsMinus1 := vecAt priv 25 (by decide)
  let shiftW := vecAt priv 26 (by decide)
  let dq0 := vecAt priv 27 (by decide)
  let dq1 := vecAt priv 28 (by decide)
  let dq2 := vecAt priv 29 (by decide)
  let minD := vecAt priv 30 (by decide)
  let maxD := vecAt priv 31 (by decide)
  let rClaim := vecAt priv 32 (by decide)
  let abs0 := vecAt priv 33 (by decide)
  let abs1 := vecAt priv 34 (by decide)
  let abs2 := vecAt priv 35 (by decide)
  let gClaim := vecAt priv 36 (by decide)
  let s0 := vecAt priv 37 (by decide); let rem0 := vecAt priv 38 (by decide)
  let r0 := vecAt priv 39 (by decide); let e0 := vecAt priv 40 (by decide)
  let tb0 := vecAt priv 41 (by decide)
  let bm00 := vecAt priv 42 (by decide); let bm01 := vecAt priv 43 (by decide)
  let bm02 := vecAt priv 44 (by decide); let bm03 := vecAt priv 45 (by decide)
  let bm04 := vecAt priv 46 (by decide); let bm05 := vecAt priv 47 (by decide)
  let s1 := vecAt priv 48 (by decide); let rem1 := vecAt priv 49 (by decide)
  let r1 := vecAt priv 50 (by decide); let e1 := vecAt priv 51 (by decide)
  let tb1 := vecAt priv 52 (by decide)
  let bm10 := vecAt priv 53 (by decide); let bm11 := vecAt priv 54 (by decide)
  let bm12 := vecAt priv 55 (by decide); let bm13 := vecAt priv 56 (by decide)
  let bm14 := vecAt priv 57 (by decide); let bm15 := vecAt priv 58 (by decide)
  let s2 := vecAt priv 59 (by decide); let rem2 := vecAt priv 60 (by decide)
  let r2 := vecAt priv 61 (by decide); let e2 := vecAt priv 62 (by decide)
  let tb2 := vecAt priv 63 (by decide)
  let bm20 := vecAt priv 64 (by decide); let bm21 := vecAt priv 65 (by decide)
  let bm22 := vecAt priv 66 (by decide); let bm23 := vecAt priv 67 (by decide)
  let bm24 := vecAt priv 68 (by decide); let bm25 := vecAt priv 69 (by decide)
  let calcBefore ← turboShake1BlockW scoringDealerCommitTag
    (⟨[cashBefore, costBefore, invB0, invB1, invB2], rfl⟩ : WVec 5)
  assertEqVec calcBefore stateBeforeCommit
  let calcAfter ← turboShake1BlockW scoringDealerCommitTag
    (⟨[cashAfter, costAfter, invA0, invA1, invA2], rfl⟩ : WVec 5)
  assertEqVec calcAfter stateAfterCommit
  let (oneW, twoConst, expSumCap) ← solvencyNormM b bpsDenom bpsMinus1 debitOut cashIn fee
    cashBefore costBefore cashAfter costAfter invA0 invA1 invA2
  hullCertM oneW p0 p1 p2 w0 w1 w2 pay00 pay01 pay02 pay10 pay11 pay12 pay20 pay21 pay22
  supportHyperplaneM oneW debitOut fee cashIn p0 p1 p2 invB0 invB1 invB2 invA0 invA1 invA2
  dispersionFeeM twoConst kappa kappaPrime bpsDenom bpsMinus1 fee
    invB0 invB1 invB2 invA0 invA1 invA2
    shiftW dq0 dq1 dq2 minD maxD rClaim abs0 abs1 abs2 gClaim
  expBoundM oneW expSumCap b costAfter invA0 invA1 invA2
    pay00 pay01 pay02 pay10 pay11 pay12 pay20 pay21 pay22
    s0 rem0 r0 e0 tb0 bm00 bm01 bm02 bm03 bm04 bm05
    s1 rem1 r1 e1 tb1 bm10 bm11 bm12 bm13 bm14 bm15
    s2 rem2 r2 e2 tb2 bm20 bm21 bm22 bm23 bm24 bm25
  pure ⟨pub, cashBefore, costBefore, invB0, invB1, invB2, cashAfter, costAfter,
    invA0, invA1, invA2, p0, p1, p2, w0, w1, w2,
    pay00, pay01, pay02, pay10, pay11, pay12, pay20, pay21, pay22⟩

/-- The `ScoringDealer` `(SLBC)` circuit wrapped in `Dsig.Compiler.SlabCall.Circuit`. -/
def scoringDealerCircuit : Dsig.Compiler.SlabCall.Circuit :=
  ⟨SlabM.build scoringDealerClearM, []⟩

/-- Input word indices (`0..84`: 15 public words + 70 private witness inputs). -/
def scoringDealerInputs : List Nat := List.range 85

private structure DefAcc where
  w : Nat
  r : Nat
  m : Nat
  defsRev : List Dsig.Compiler.SlabCall.Def

private def DefAcc.init (nInputs : Nat) : DefAcc := ⟨nInputs, 0, 0, []⟩
private def DefAcc.dTurboShake (st : DefAcc) : DefAcc :=
  { w := st.w + 325, r := st.r + 325, m := st.m
  , defsRev := ((List.range 325).map fun j => .row (st.w + j) (st.r + j)).reverse ++ st.defsRev }
private def DefAcc.dEqVec (n : Nat) (st : DefAcc) : DefAcc := { st with r := st.r + n }
private def DefAcc.dEq (st : DefAcc) : DefAcc := { st with r := st.r + 1 }
private def DefAcc.dConst (st : DefAcc) : DefAcc :=
  { w := st.w + 1, r := st.r + 1, m := st.m, defsRev := .row st.w st.r :: st.defsRev }
private def DefAcc.dNonZero (st : DefAcc) : DefAcc :=
  { w := st.w + 1, r := st.r + 2, m := st.m, defsRev := .carry st.w st.r :: st.defsRev }
private def DefAcc.dLe (st : DefAcc) : DefAcc :=
  { w := st.w + 1, r := st.r + 2, m := st.m, defsRev := .carry st.w st.r :: st.defsRev }
private def DefAcc.dLt (st : DefAcc) : DefAcc :=
  { w := st.w + 1, r := st.r + 2, m := st.m, defsRev := .carry st.w st.r :: st.defsRev }
private def DefAcc.dAdd (st : DefAcc) : DefAcc :=
  { w := st.w + 1, r := st.r + 2, m := st.m, defsRev := .sum st.w st.r :: st.defsRev }
private def DefAcc.dAddCheck (st : DefAcc) : DefAcc := { st with r := st.r + 2 }
private def DefAcc.dIsNonZeroMask (st : DefAcc) : DefAcc :=
  { w := st.w + 2, r := st.r + 2, m := st.m
  , defsRev := .row (st.w + 1) (st.r + 1) :: .carry st.w st.r :: st.defsRev }
private def DefAcc.dAnd (st : DefAcc) : DefAcc :=
  { w := st.w + 1, r := st.r + 1, m := st.m, defsRev := .row st.w st.r :: st.defsRev }
private def DefAcc.dAndZero (st : DefAcc) : DefAcc := { st with r := st.r + 1 }
private def DefAcc.dMul128 (st : DefAcc) : DefAcc :=
  { w := st.w + 2, r := st.r, m := st.m + 1, defsRev := .mul st.m :: st.defsRev }
private def DefAcc.dAdd128 (st : DefAcc) : DefAcc :=
  { w := st.w + 5, r := st.r + 7, m := st.m
  , defsRev := .sum (st.w + 4) (st.r + 5) :: .sum (st.w + 3) (st.r + 3) ::
      .row (st.w + 2) (st.r + 2) :: .row (st.w + 1) (st.r + 1) :: .carry st.w st.r :: st.defsRev }
private def DefAcc.dAdd128U64 (st : DefAcc) : DefAcc :=
  { w := st.w + 4, r := st.r + 5, m := st.m
  , defsRev := .sum (st.w + 3) (st.r + 3) :: .row (st.w + 2) (st.r + 2) ::
      .row (st.w + 1) (st.r + 1) :: .carry st.w st.r :: st.defsRev }
private def DefAcc.dEq128 (st : DefAcc) : DefAcc := { st with r := st.r + 2 }
private def DefAcc.dLe128 (st : DefAcc) : DefAcc :=
  { w := st.w + 2, r := st.r + 3, m := st.m
  , defsRev := .carry (st.w + 1) (st.r + 1) :: .carry st.w st.r :: st.defsRev }
private def DefAcc.dInvPow2 (st : DefAcc) : DefAcc :=
  { w := st.w + 19, r := st.r + 25, m := st.m
  , defsRev := ((List.range 19).map fun j => .row (st.w + j) (st.r + 6 + j)).reverse ++ st.defsRev }
private def DefAcc.dDot3U128 (st : DefAcc) : DefAcc :=
  st.dMul128.dMul128.dMul128.dAdd128.dAdd128
private def DefAcc.dHullLegCheck (st : DefAcc) : DefAcc :=
  st.dMul128.dDot3U128.dEq128
private def DefAcc.dAbsDiffBound (st : DefAcc) : DefAcc :=
  st.dAdd.dAdd.dAdd.dLe.dAdd.dLe
private def DefAcc.dExpAtomCheck (st : DefAcc) : DefAcc :=
  st.dDot3U128.dMul128.dAdd128U64.dEq128.dLt.dAdd.dInvPow2.dLt.dNonZero
    |>.dMul128 |>.dAdd128U64 |>.dEq |>.dLe |>.dAddCheck |>.dAdd |>.dMul128 |>.dMul128 |>.dLe128

/-- Explicit `(SLRN)` witness definition list (`List Dsig.Compiler.SlabCall.Def`), deterministically
computing every derived wire (both `TurboSHAKE256` state hashes, 44 128-bit multiplies, shift-mux
`invPow2W` chains, carries, and sums) from `scoringDealerInputs`. -/
def scoringDealerDefs : List Dsig.Compiler.SlabCall.Def :=
  let st := (DefAcc.init 85)
    -- (1) commitments
    |>.dTurboShake |>.dEqVec 4
    |>.dTurboShake |>.dEqVec 4
    -- (2) constants, bounds, solvency, conservation, normalized invAfter
    |>.dConst |>.dConst |>.dConst |>.dConst
    |>.dNonZero |>.dLe |>.dAddCheck
    |>.dLe |>.dLe
    |>.dAdd |>.dAdd |>.dLe
    |>.dAdd |>.dAdd |>.dEq |>.dLe
    |>.dIsNonZeroMask |>.dIsNonZeroMask |>.dIsNonZeroMask |>.dAnd |>.dAndZero
    -- (3) Carathéodory hull
    |>.dNonZero |>.dNonZero |>.dNonZero
    |>.dAdd |>.dAdd
    |>.dAdd |>.dAdd |>.dEq
    |>.dAdd |>.dAdd |>.dEq
    |>.dAdd |>.dAdd |>.dEq
    |>.dAdd |>.dAdd |>.dEq
    |>.dHullLegCheck |>.dHullLegCheck |>.dHullLegCheck
    -- (4) supporting hyperplane
    |>.dAdd |>.dMul128 |>.dDot3U128 |>.dAdd128
    |>.dMul128 |>.dDot3U128 |>.dAdd128 |>.dLe128
    -- (5) dispersion fee
    |>.dAdd |>.dAdd |>.dEq
    |>.dAdd |>.dAdd |>.dEq
    |>.dAdd |>.dAdd |>.dEq
    |>.dLe |>.dLe |>.dLe |>.dLe |>.dLe |>.dLe |>.dAddCheck
    |>.dAdd |>.dAdd
    |>.dAbsDiffBound |>.dAbsDiffBound |>.dAbsDiffBound
    |>.dAdd |>.dAdd
    |>.dAdd |>.dAdd |>.dAdd |>.dLe
    |>.dMul128 |>.dMul128 |>.dAdd128
    |>.dMul128 |>.dAdd128U64 |>.dLe128
    -- (6) Padé exp2Neg costAfter lower bound
    |>.dAdd |>.dAdd
    |>.dExpAtomCheck |>.dExpAtomCheck |>.dExpAtomCheck
    |>.dAdd |>.dAdd |>.dLe
  st.defsRev.reverse

private theorem contains_insAll_of_mem : ∀ (l : List Nat) (m : Std.HashSet Nat) (a : Nat),
    (a ∈ l ∨ m.contains a = true) → (Dsig.Compiler.SlabCall.insAll m l).contains a = true
  | [], _, _, .inl h => nomatch h
  | [], _, _, .inr h => h
  | i :: l, m, a, h => by
    refine contains_insAll_of_mem l (m.insert i) a ?_
    rcases h with hmem | hcont
    · rcases List.mem_cons.1 hmem with rfl | htail
      · right; rw [Std.HashSet.contains_insert]; simp
      · left; exact htail
    · right; rw [Std.HashSet.contains_insert]; simp [hcont]

private def insBits (known : Nat) : List Nat → Nat
  | [] => known
  | w :: ws => insBits (known ||| 2 ^ w) ws

private theorem testBit_insBits : ∀ (ws : List Nat) (known u : Nat),
    (insBits known ws).testBit u = true → u ∈ ws ∨ known.testBit u = true
  | [], _, _, h => .inr h
  | w :: ws, known, u, h => by
    rcases testBit_insBits ws (known ||| 2 ^ w) u h with hmem | hbit
    · exact .inl (List.mem_cons_of_mem w hmem)
    · rw [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow, decide_eq_true_eq] at hbit
      rcases hbit with hk | heq
      · exact .inr hk
      · subst heq; exact .inl List.mem_cons_self

private def checkBits (x : Dsig.Compiler.SlabCall.Circuit.Ix) (fn : Dsig.Compiler.SlabCall.Fns) :
    Nat → List Dsig.Compiler.SlabCall.Def → Option Nat
  | known, [] => some known
  | known, d :: ds =>
    match x.step fn d with
    | some s =>
      if s.wf && s.reads.all (fun w => known.testBit w) then
        checkBits x fn (insBits known s.dsts) ds
      else none
    | none => none

private theorem checkBits_sound (x : Dsig.Compiler.SlabCall.Circuit.Ix)
    (fn : Dsig.Compiler.SlabCall.Fns) :
    ∀ (ds : List Dsig.Compiler.SlabCall.Def) (kb : Nat) (ks : Std.HashSet Nat) (out : Nat),
      (∀ w, kb.testBit w = true → ks.contains w = true) →
      checkBits x fn kb ds = some out →
      ∃ after, x.check fn ks ds = some after ∧ ∀ w, out.testBit w = true → after.contains w = true
  | [], kb, ks, out, hcov, hchk => by
    simp only [checkBits, Option.some.injEq] at hchk
    subst hchk
    exact ⟨ks, rfl, hcov⟩
  | d :: ds, kb, ks, out, hcov, hchk => by
    simp only [checkBits] at hchk
    cases hs : x.step fn d with
    | none => simp [hs] at hchk
    | some s =>
      simp only [hs] at hchk
      split at hchk
      · rename_i hok
        simp only [Bool.and_eq_true, List.all_eq_true] at hok
        have hreads : s.reads.all ks.contains = true :=
          List.all_eq_true.2 fun w hw => hcov w (hok.2 w hw)
        have hcov' : ∀ w, (insBits kb s.dsts).testBit w = true →
            (Dsig.Compiler.SlabCall.insAll ks s.dsts).contains w = true := by
          intro w hw
          rcases testBit_insBits s.dsts kb w hw with hd | hk
          · exact contains_insAll_of_mem _ _ _ (.inl hd)
          · exact contains_insAll_of_mem _ _ _ (.inr (hcov w hk))
        obtain ⟨after, hrest, hout⟩ := checkBits_sound x fn ds (insBits kb s.dsts)
          (Dsig.Compiler.SlabCall.insAll ks s.dsts) out hcov' hchk
        exact ⟨after, by
          simp only [Dsig.Compiler.SlabCall.Circuit.Ix.check, hs, hok.1, hreads,
            Bool.and_self, ↓reduceIte, hrest], hout⟩
      · cases hchk

private def runOkBits (c : Dsig.Compiler.SlabCall.Circuit) (fn : Dsig.Compiler.SlabCall.Fns)
    (inputs : List Nat) (ds : List Dsig.Compiler.SlabCall.Def) : Bool :=
  match checkBits c.ix fn (insBits 0 inputs) ds with
  | some after => (List.range c.base.numWords).all (fun w => after.testBit w)
  | none => false

private theorem runOkFast_of_runOkBits (c : Dsig.Compiler.SlabCall.Circuit)
    (fn : Dsig.Compiler.SlabCall.Fns) (inputs : List Nat) (ds : List Dsig.Compiler.SlabCall.Def)
    (h : runOkBits c fn inputs ds = true) :
    c.runOkFast fn inputs ds = true := by
  unfold runOkBits at h
  cases hchk : checkBits c.ix fn (insBits 0 inputs) ds with
  | none => simp [hchk] at h
  | some out =>
    simp only [hchk, List.all_eq_true] at h
    have hinit : ∀ w, (insBits 0 inputs).testBit w = true →
        (Dsig.Compiler.SlabCall.insAll {} inputs).contains w = true := by
      intro w hw
      rcases testBit_insBits inputs 0 w hw with hmem | hz
      · exact contains_insAll_of_mem inputs {} w (.inl hmem)
      · simp at hz
    obtain ⟨after, hfast, hout⟩ := checkBits_sound c.ix fn ds (insBits 0 inputs) _ out hinit hchk
    unfold Dsig.Compiler.SlabCall.Circuit.runOkFast
    rw [hfast]
    exact List.all_eq_true.2 fun w hw => hout w (h w hw)

/-- Kernel-checked proof that `(scoringDealerCircuit, scoringDealerDefs)` passes `runOkFast`
across all committed hashes, 128-bit multiplies, shift-mux `invPow2W` chains, and checks. -/
theorem scoringDealerCircuit_runOkFast :
    scoringDealerCircuit.runOkFast (fun _ => none) scoringDealerInputs scoringDealerDefs = true :=
  runOkFast_of_runOkBits scoringDealerCircuit (fun _ => none) scoringDealerInputs scoringDealerDefs
    (by kernel_decide)

/-- A three-leg NURBS market, and the outcomes proposed for the three support atoms. -/
structure DealerMarket where
  spec : NurbsSpec
  x0 : Int
  x1 : Int
  x2 : Int

/-- The public rows are compared in natural numbers, with no truncation to a machine word. -/
def DealerMarket.entries (M : DealerMarket) : List Nat :=
  let p := fun x => valueAt (nurbsBasisQ62 M.spec x)
  [p M.x0 0, p M.x0 1, p M.x0 2, p M.x1 0, p M.x1 1, p M.x1 2, p M.x2 0, p M.x2 1, p M.x2 2]

def DealerMarket.check (M : DealerMarket) (rows : List (BitVec 64)) : Bool :=
  M.spec.valid && decide (M.spec.numLegs = 3) && decide (rows.map BitVec.toNat = M.entries)

/-- Each index is the actual input wire of both the hull and the exponential check. -/
def dealerPayoffWords : List Nat :=
  let a := (scoringDealerClearM.run SlabSt.empty).1
  [a.pay00.idx, a.pay01.idx, a.pay02.idx, a.pay10.idx, a.pay11.idx, a.pay12.idx,
   a.pay20.idx, a.pay21.idx, a.pay22.idx]

private def exposeWords (c : Circuit) (extra : List Nat) : Circuit :=
  { c with base := { c.base with pubIoWords := c.base.pubIoWords ++ extra } }

private theorem exposeWords_sat_iff (c : Circuit) (extra : List Nat)
    {pubIo rows : List (BitVec 64)} {w : Nat → BitVec 64}
    (len : pubIo.length = c.base.pubIoWords.length) :
    (exposeWords c extra).Sat (pubIo ++ rows) w ↔
      c.Sat pubIo w ∧ rows = extra.map w := by
  unfold Circuit.Sat
  rw [sat_iff_pubIo, sat_iff_pubIo]
  constructor
  · rintro ⟨⟨io, rest⟩, calls⟩
    change pubIo ++ rows = (c.base.pubIoWords ++ extra).map w at io
    rw [List.map_append] at io
    obtain ⟨a, b⟩ := List.append_inj io (by rw [List.length_map, len])
    exact ⟨⟨⟨a, rest⟩, calls⟩, b⟩
  · rintro ⟨⟨⟨io, rest⟩, calls⟩, rfl⟩
    refine ⟨⟨?_, rest⟩, calls⟩
    change pubIo ++ _ = (c.base.pubIoWords ++ extra).map w
    rw [List.map_append, io]

/-- Use this public layout for a market guarantee. The 15-word accounting key alone does
not disclose the support. This version also binds the nine entries without changing the
wire assignment or any row of the clearing circuit. -/
def marketScoringDealerCircuit : Dsig.Compiler.SlabCall.Circuit :=
  exposeWords scoringDealerCircuit dealerPayoffWords

/-- Public indices and dimensions shared with the receiver's market descriptor. -/
theorem marketScoringDealerCircuit_layout :
    scoringDealerCircuit.base.pubIoWords.length = 15 ∧
    marketScoringDealerCircuit.base.pubIoWords = List.range 15 ++ [31,32,33,34,35,36,37,38,39] ∧
    marketScoringDealerCircuit.base.numWords = 1109 ∧
    marketScoringDealerCircuit.base.andRows.length = 1131 ∧
    marketScoringDealerCircuit.base.mulRows.length = 44 ∧
    marketScoringDealerCircuit.base.shoutReads.length = 0 ∧
    scoringDealerDefs.length = 980 := by kernel_decide

theorem marketScoringDealerCircuit_runOkFast :
    marketScoringDealerCircuit.runOkFast (fun _ => none) scoringDealerInputs scoringDealerDefs = true :=
  runOkFast_of_runOkBits marketScoringDealerCircuit (fun _ => none) scoringDealerInputs scoringDealerDefs
    (by kernel_decide)

/-- The public suffix is exactly the matrix in the same clearing witness. -/
theorem marketScoringDealerCircuit_sat_iff {pubIo rows : List (BitVec 64)} {w : Nat → BitVec 64}
    (len : pubIo.length = scoringDealerCircuit.base.pubIoWords.length) :
    marketScoringDealerCircuit.Sat (pubIo ++ rows) w ↔
      scoringDealerCircuit.Sat pubIo w ∧ rows = dealerPayoffWords.map w :=
  exposeWords_sat_iff scoringDealerCircuit dealerPayoffWords len

/-- The columns of the market certificate use the same three weights and prices as the
circuit certificate. At each support atom the row is the specified market's evaluation. -/
private theorem DealerMarket.transport (M : DealerMarket)
    {a b c d e f g h i : Nat} {p0 p1 p2 : Int} {w0 w1 w2 : Nat}
    (rows : [a,b,c,d,e,f,g,h,i] = M.entries)
    (cert : checkHullPriceCert (hullMatrixPayoff a b c d e f g h i)
      [p0,p1,p2] 3 [⟨0,w0⟩, ⟨1,w1⟩, ⟨2,w2⟩] = true) :
    checkHullPriceCert (fun x j => (valueAt (nurbsBasisQ62 M.spec x) j : Int))
      [p0,p1,p2] 3 [⟨M.x0,w0⟩, ⟨M.x1,w1⟩, ⟨M.x2,w2⟩] = true := by
  simp only [DealerMarket.entries, List.cons.injEq] at rows
  obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,_⟩ := rows
  simpa only [checkHullPriceCert, List.all_cons, List.all_nil, List.length_cons, List.length_nil,
    List.range_succ, List.range_zero, List.cons_append, List.nil_append, totalInt,
    List.map_cons, List.map_nil, hullMatrixPayoff] using cert

/-- Swapping the first two payoff rows leaves each row normalized. It invalidates the
association with the named outcomes of this market. -/
#tooth tooth_dealer_swapped_payoffs :
    let M : DealerMarket := ⟨⟨1, [0,0,1,2,2], [1,1,1]⟩, 0, 1, 2⟩
    let q := BitVec.ofNat 64 one
    M.check [q,0,0, 0,q,0, 0,0,q] = true ∧
    M.check [0,q,0, q,0,0, 0,0,q] = false := by
  kernel_decide

/-- **Full End-to-End Soundness of `scoringDealerCircuit`**:
With the payoff rows checked at the three named outcomes, every satisfying witness
authenticates both before/after states against their `TurboSHAKE256`
public commitments and simultaneously enforces over `Nat`/`Int` (zero wraparound):
1. `1 ≤ b ≤ one`, `1 ≤ bpsDenom`, solvency before & after, potential non-decrease, cash
   conservation, fee coverage, and normalized post-trade inventory (`listMin invAfter = 0`).
2. An exact Carathéodory certificate over the named NURBS basis and nonnegative price
   for every portfolio safe at every outcome of this basis.
3. Supporting-hyperplane no-drain bound at the certified hull prices.
4. Wash-invariant `κG + κ'R` `dispersionFee ≤ fee` on the actual committed inventory delta
   `invAfter - invBefore`.
5. In-circuit Padé `[1,1]` `exp2Neg` `costAfter` lower bound
   `∑_{a<3} exp2Neg b (stateInventory pay_a invAfter + costAfter) ≤ one + one / 64`. -/
theorem scoringDealerCircuit_sat_sound {pubIo publicRows : List (BitVec 64)} {w : Nat → BitVec 64}
    (M : DealerMarket) (len : pubIo.length = 15)
    (marketSat : marketScoringDealerCircuit.Sat (pubIo ++ publicRows) w)
    (checked : M.check publicRows = true) :
    ∃ (commitB commitA : List (BitVec 64))
      (b kappa kappaPrime bpsDenom debitOut cashIn fee : BitVec 64)
      (cashB costB invB0 invB1 invB2 cashA costA invA0 invA1 invA2 : BitVec 64)
      (p0 p1 p2 w0 w1 w2 pay00 pay01 pay02 pay10 pay11 pay12 pay20 pay21 pay22 : BitVec 64),
      let payFn := hullMatrixPayoff
        pay00.toNat pay01.toNat pay02.toNat
        pay10.toNat pay11.toNat pay12.toNat
        pay20.toNat pay21.toNat pay22.toNat
      let prices := [(p0.toNat : Int), (p1.toNat : Int), (p2.toNat : Int)]
      let basis := fun x j => (valueAt (nurbsBasisQ62 M.spec x) j : Int)
      M.spec.valid = true ∧ M.spec.numLegs = 3 ∧
      publicRows = [pay00, pay01, pay02, pay10, pay11, pay12, pay20, pay21, pay22] ∧
      [pay00.toNat, pay01.toNat, pay02.toNat, pay10.toNat, pay11.toNat, pay12.toNat,
        pay20.toNat, pay21.toNat, pay22.toNat] = M.entries ∧
      checkHullPriceCert basis prices 3 [⟨M.x0, w0.toNat⟩, ⟨M.x1, w1.toNat⟩, ⟨M.x2, w2.toNat⟩] = true ∧
      (∀ position : Nat → Int,
        (∀ x, 0 ≤ totalInt (List.range 3) (fun j => position j * basis x j)) →
        0 ≤ totalInt (List.range 3) (fun j => position j * intAt prices j)) ∧
      pubIo = commitB ++ commitA ++ [b, kappa, kappaPrime, bpsDenom, debitOut, cashIn, fee] ∧
      commitB = turboShake1Block32 scoringDealerCommitTag [cashB, costB, invB0, invB1, invB2] ∧
      commitA = turboShake1Block32 scoringDealerCommitTag [cashA, costA, invA0, invA1, invA2] ∧
      (1 ≤ b.toNat ∧ b.toNat ≤ one ∧ 1 ≤ bpsDenom.toNat) ∧
      (costB.toNat ≤ cashB.toNat ∧ costA.toNat ≤ cashA.toNat ∧
       cashB.toNat + costA.toNat ≤ cashA.toNat + costB.toNat ∧
       cashB.toNat + cashIn.toNat = cashA.toNat + debitOut.toNat ∧
       fee.toNat ≤ cashIn.toNat ∧
       listMin [invA0.toNat, invA1.toNat, invA2.toNat] = 0) ∧
      (p0.toNat + p1.toNat + p2.toNat = one ∧
       checkHullPriceCert payFn
         [(p0.toNat : Int), (p1.toNat : Int), (p2.toNat : Int)] 3
         [⟨0, w0.toNat⟩, ⟨1, w1.toNat⟩, ⟨2, w2.toNat⟩] = true) ∧
      (one * (debitOut.toNat + fee.toNat) +
          (p0.toNat * invB0.toNat + p1.toNat * invB1.toNat + p2.toNat * invB2.toNat) ≤
        one * cashIn.toNat +
          (p0.toNat * invA0.toNat + p1.toNat * invA1.toNat + p2.toNat * invA2.toNat)) ∧
      (dispersionFee kappa.toNat kappaPrime.toNat bpsDenom.toNat
        [(invA0.toNat : Int) - (invB0.toNat : Int),
         (invA1.toNat : Int) - (invB1.toNat : Int),
         (invA2.toNat : Int) - (invB2.toNat : Int)] ≤ fee.toNat) ∧
      (exp2Neg b.toNat (stateInventory [pay00.toNat, pay01.toNat, pay02.toNat]
          [invA0.toNat, invA1.toNat, invA2.toNat] + costA.toNat) +
       exp2Neg b.toNat (stateInventory [pay10.toNat, pay11.toNat, pay12.toNat]
          [invA0.toNat, invA1.toNat, invA2.toNat] + costA.toNat) +
       exp2Neg b.toNat (stateInventory [pay20.toNat, pay21.toNat, pay22.toNat]
          [invA0.toNat, invA1.toNat, invA2.toNat] + costA.toNat) ≤ one + one / 64) := by
  obtain ⟨hsat, rowsEq⟩ := (marketScoringDealerCircuit_sat_iff
    (len.trans marketScoringDealerCircuit_layout.1.symm)).mp marketSat
  rw [rowsEq] at checked
  have hspec : SlabSoundPub w scoringDealerClearM (fun x => x.pub.vals w)
      (fun x =>
        let b := vecAt x.pub 8 (by decide)
        let kappa := vecAt x.pub 9 (by decide)
        let kappaPrime := vecAt x.pub 10 (by decide)
        let bpsDenom := vecAt x.pub 11 (by decide)
        let debitOut := vecAt x.pub 12 (by decide)
        let cashIn := vecAt x.pub 13 (by decide)
        let fee := vecAt x.pub 14 (by decide)
        let payFn := hullMatrixPayoff
          (x.pay00.val w).toNat (x.pay01.val w).toNat (x.pay02.val w).toNat
          (x.pay10.val w).toNat (x.pay11.val w).toNat (x.pay12.val w).toNat
          (x.pay20.val w).toNat (x.pay21.val w).toNat (x.pay22.val w).toNat
        (x.pub.vals w).take 4 = turboShake1Block32 scoringDealerCommitTag
          [x.cashBefore.val w, x.costBefore.val w, x.invB0.val w, x.invB1.val w, x.invB2.val w] ∧
        ((x.pub.vals w).drop 4).take 4 = turboShake1Block32 scoringDealerCommitTag
          [x.cashAfter.val w, x.costAfter.val w, x.invA0.val w, x.invA1.val w, x.invA2.val w] ∧
        (1 ≤ (b.val w).toNat ∧ (b.val w).toNat ≤ one ∧ 1 ≤ (bpsDenom.val w).toNat) ∧
        ((x.costBefore.val w).toNat ≤ (x.cashBefore.val w).toNat ∧
         (x.costAfter.val w).toNat ≤ (x.cashAfter.val w).toNat ∧
         (x.cashBefore.val w).toNat + (x.costAfter.val w).toNat ≤
           (x.cashAfter.val w).toNat + (x.costBefore.val w).toNat ∧
         (x.cashBefore.val w).toNat + (cashIn.val w).toNat =
           (x.cashAfter.val w).toNat + (debitOut.val w).toNat ∧
         (fee.val w).toNat ≤ (cashIn.val w).toNat ∧
         listMin [(x.invA0.val w).toNat, (x.invA1.val w).toNat, (x.invA2.val w).toNat] = 0) ∧
        ((x.p0.val w).toNat + (x.p1.val w).toNat + (x.p2.val w).toNat = one ∧
         checkHullPriceCert payFn
           [((x.p0.val w).toNat : Int), ((x.p1.val w).toNat : Int), ((x.p2.val w).toNat : Int)] 3
           [⟨0, (x.w0.val w).toNat⟩, ⟨1, (x.w1.val w).toNat⟩, ⟨2, (x.w2.val w).toNat⟩] = true) ∧
        (one * ((debitOut.val w).toNat + (fee.val w).toNat) +
            ((x.p0.val w).toNat * (x.invB0.val w).toNat +
             (x.p1.val w).toNat * (x.invB1.val w).toNat +
             (x.p2.val w).toNat * (x.invB2.val w).toNat) ≤
          one * (cashIn.val w).toNat +
            ((x.p0.val w).toNat * (x.invA0.val w).toNat +
             (x.p1.val w).toNat * (x.invA1.val w).toNat +
             (x.p2.val w).toNat * (x.invA2.val w).toNat)) ∧
        (dispersionFee (kappa.val w).toNat (kappaPrime.val w).toNat (bpsDenom.val w).toNat
          [((x.invA0.val w).toNat : Int) - ((x.invB0.val w).toNat : Int),
           ((x.invA1.val w).toNat : Int) - ((x.invB1.val w).toNat : Int),
           ((x.invA2.val w).toNat : Int) - ((x.invB2.val w).toNat : Int)] ≤ (fee.val w).toNat) ∧
        (exp2Neg (b.val w).toNat (stateInventory [(x.pay00.val w).toNat, (x.pay01.val w).toNat, (x.pay02.val w).toNat]
            [(x.invA0.val w).toNat, (x.invA1.val w).toNat, (x.invA2.val w).toNat] + (x.costAfter.val w).toNat) +
         exp2Neg (b.val w).toNat (stateInventory [(x.pay10.val w).toNat, (x.pay11.val w).toNat, (x.pay12.val w).toNat]
            [(x.invA0.val w).toNat, (x.invA1.val w).toNat, (x.invA2.val w).toNat] + (x.costAfter.val w).toNat) +
         exp2Neg (b.val w).toNat (stateInventory [(x.pay20.val w).toNat, (x.pay21.val w).toNat, (x.pay22.val w).toNat]
            [(x.invA0.val w).toNat, (x.invA1.val w).toNat, (x.invA2.val w).toNat] + (x.costAfter.val w).toNat) ≤
          one + one / 64)) := by
    unfold scoringDealerClearM
    refine (allocPubVec_pubSound w 15).step_pub (pub₂ := fun _ _ => [])
      (fun _ s => by
        simp [solvencyNormM_pubIoRev, hullCertM_pubIoRev, supportHyperplaneM_pubIoRev,
          dispersionFeeM_pubIoRev, expBoundM_pubIoRev])
      (fun _ _ => by simp) fun pub _ => ?_
    apply (allocPrivVec_sound w 70).step; intro priv _
    let stateBeforeCommit : WVec 4 := ⟨pub.words.take 4, by simp [pub.len_eq]⟩
    let stateAfterCommit : WVec 4 := ⟨(pub.words.drop 4).take 4, by simp [pub.len_eq]⟩
    let b := vecAt pub 8 (by decide)
    let kappa := vecAt pub 9 (by decide)
    let kappaPrime := vecAt pub 10 (by decide)
    let bpsDenom := vecAt pub 11 (by decide)
    let debitOut := vecAt pub 12 (by decide)
    let cashIn := vecAt pub 13 (by decide)
    let fee := vecAt pub 14 (by decide)
    let cashBefore := vecAt priv 0 (by decide)
    let costBefore := vecAt priv 1 (by decide)
    let invB0 := vecAt priv 2 (by decide)
    let invB1 := vecAt priv 3 (by decide)
    let invB2 := vecAt priv 4 (by decide)
    let cashAfter := vecAt priv 5 (by decide)
    let costAfter := vecAt priv 6 (by decide)
    let invA0 := vecAt priv 7 (by decide)
    let invA1 := vecAt priv 8 (by decide)
    let invA2 := vecAt priv 9 (by decide)
    let p0 := vecAt priv 10 (by decide)
    let p1 := vecAt priv 11 (by decide)
    let p2 := vecAt priv 12 (by decide)
    let w0 := vecAt priv 13 (by decide)
    let w1 := vecAt priv 14 (by decide)
    let w2 := vecAt priv 15 (by decide)
    let pay00 := vecAt priv 16 (by decide)
    let pay01 := vecAt priv 17 (by decide)
    let pay02 := vecAt priv 18 (by decide)
    let pay10 := vecAt priv 19 (by decide)
    let pay11 := vecAt priv 20 (by decide)
    let pay12 := vecAt priv 21 (by decide)
    let pay20 := vecAt priv 22 (by decide)
    let pay21 := vecAt priv 23 (by decide)
    let pay22 := vecAt priv 24 (by decide)
    let bpsMinus1 := vecAt priv 25 (by decide)
    let shiftW := vecAt priv 26 (by decide)
    let dq0 := vecAt priv 27 (by decide)
    let dq1 := vecAt priv 28 (by decide)
    let dq2 := vecAt priv 29 (by decide)
    let minD := vecAt priv 30 (by decide)
    let maxD := vecAt priv 31 (by decide)
    let rClaim := vecAt priv 32 (by decide)
    let abs0 := vecAt priv 33 (by decide)
    let abs1 := vecAt priv 34 (by decide)
    let abs2 := vecAt priv 35 (by decide)
    let gClaim := vecAt priv 36 (by decide)
    let s0 := vecAt priv 37 (by decide); let rem0 := vecAt priv 38 (by decide)
    let r0 := vecAt priv 39 (by decide); let e0 := vecAt priv 40 (by decide)
    let tb0 := vecAt priv 41 (by decide)
    let bm00 := vecAt priv 42 (by decide); let bm01 := vecAt priv 43 (by decide)
    let bm02 := vecAt priv 44 (by decide); let bm03 := vecAt priv 45 (by decide)
    let bm04 := vecAt priv 46 (by decide); let bm05 := vecAt priv 47 (by decide)
    let s1 := vecAt priv 48 (by decide); let rem1 := vecAt priv 49 (by decide)
    let r1 := vecAt priv 50 (by decide); let e1 := vecAt priv 51 (by decide)
    let tb1 := vecAt priv 52 (by decide)
    let bm10 := vecAt priv 53 (by decide); let bm11 := vecAt priv 54 (by decide)
    let bm12 := vecAt priv 55 (by decide); let bm13 := vecAt priv 56 (by decide)
    let bm14 := vecAt priv 57 (by decide); let bm15 := vecAt priv 58 (by decide)
    let s2 := vecAt priv 59 (by decide); let rem2 := vecAt priv 60 (by decide)
    let r2 := vecAt priv 61 (by decide); let e2 := vecAt priv 62 (by decide)
    let tb2 := vecAt priv 63 (by decide)
    let bm20 := vecAt priv 64 (by decide); let bm21 := vecAt priv 65 (by decide)
    let bm22 := vecAt priv 66 (by decide); let bm23 := vecAt priv 67 (by decide)
    let bm24 := vecAt priv 68 (by decide); let bm25 := vecAt priv 69 (by decide)
    apply (turboShake1BlockW_sound w scoringDealerCommitTag
      (⟨[cashBefore, costBefore, invB0, invB1, invB2], rfl⟩ : WVec 5)).step
    intro calcBefore hCalcB
    apply (assertEqVec_sound w calcBefore stateBeforeCommit).step; intro _ hEqB
    apply (turboShake1BlockW_sound w scoringDealerCommitTag
      (⟨[cashAfter, costAfter, invA0, invA1, invA2], rfl⟩ : WVec 5)).step
    intro calcAfter hCalcA
    apply (assertEqVec_sound w calcAfter stateAfterCommit).step; intro _ hEqA
    apply (solvencyNormM_sound w b bpsDenom bpsMinus1 debitOut cashIn fee
      cashBefore costBefore cashAfter costAfter invA0 invA1 invA2).step
    intro cs hSolv
    obtain ⟨hOneW, hTwoConst, hExpCap, hbPos, hbAdmitted, hBps, hSolvB, hSolvA, hPotLe, hBalNat,
      hFeeLe, hMinZero⟩ := hSolv
    apply (hullCertM_sound w cs.1 p0 p1 p2 w0 w1 w2
      pay00 pay01 pay02 pay10 pay11 pay12 pay20 pay21 pay22 hOneW).step
    intro _ hHull
    apply (supportHyperplaneM_sound w cs.1 debitOut fee cashIn p0 p1 p2
      invB0 invB1 invB2 invA0 invA1 invA2 hOneW).step
    intro _ hSup
    apply (dispersionFeeM_sound w cs.2.1 kappa kappaPrime bpsDenom bpsMinus1 fee
      invB0 invB1 invB2 invA0 invA1 invA2
      shiftW dq0 dq1 dq2 minD maxD rClaim abs0 abs1 abs2 gClaim hTwoConst hBps).step
    intro _ hDisp
    apply (expBoundM_sound w cs.1 cs.2.2 b costAfter invA0 invA1 invA2
      pay00 pay01 pay02 pay10 pay11 pay12 pay20 pay21 pay22
      s0 rem0 r0 e0 tb0 bm00 bm01 bm02 bm03 bm04 bm05
      s1 rem1 r1 e1 tb1 bm10 bm11 bm12 bm13 bm14 bm15
      s2 rem2 r2 e2 tb2 bm20 bm21 bm22 bm23 bm24 bm25 hOneW hExpCap hbPos hbAdmitted).step
    intro _ hExp
    refine SlabSound.pure w
      (⟨pub, cashBefore, costBefore, invB0, invB1, invB2, cashAfter, costAfter,
        invA0, invA1, invA2, p0, p1, p2, w0, w1, w2,
        pay00, pay01, pay02, pay10, pay11, pay12, pay20, pay21, pay22⟩ : ScoringClearWires) ?_
    dsimp only
    have hComB : (pub.vals w).take 4 = turboShake1Block32 scoringDealerCommitTag
        [cashBefore.val w, costBefore.val w, invB0.val w, invB1.val w, invB2.val w] := by
      have hsc : stateBeforeCommit.vals w = (pub.vals w).take 4 := by
        simp [stateBeforeCommit, WVec.vals, List.map_take]
      rw [← hsc, ← hEqB]; simpa [WVec.vals] using hCalcB
    have hComA : ((pub.vals w).drop 4).take 4 = turboShake1Block32 scoringDealerCommitTag
        [cashAfter.val w, costAfter.val w, invA0.val w, invA1.val w, invA2.val w] := by
      have hsc : stateAfterCommit.vals w = ((pub.vals w).drop 4).take 4 := by
        simp [stateAfterCommit, WVec.vals, List.map_take, List.map_drop]
      rw [← hsc, ← hEqA]; simpa [WVec.vals] using hCalcA
    exact ⟨hComB, hComA, ⟨hbPos, hbAdmitted, Nat.le.intro hBps⟩,
      ⟨hSolvB, hSolvA, hPotLe, hBalNat, hFeeLe, hMinZero⟩, hHull, hSup, hDisp, hExp⟩
  obtain ⟨hpub, hp⟩ := SlabM.run_sound hspec hsat.1
  let a := (scoringDealerClearM.run SlabSt.empty).1
  have hListSplit : ∀ (l : List (BitVec 64)) (h : l.length = 15),
      l = l.take 4 ++ (l.drop 4).take 4 ++
        [l[8]'(by omega), l[9]'(by omega), l[10]'(by omega), l[11]'(by omega),
         l[12]'(by omega), l[13]'(by omega), l[14]'(by omega)] := by
    intro l h
    match l, h with
    | [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _], _ => rfl
  have hSplit : a.pub.vals w = (a.pub.vals w).take 4 ++ ((a.pub.vals w).drop 4).take 4 ++
      [(vecAt a.pub 8 (by decide)).val w, (vecAt a.pub 9 (by decide)).val w,
       (vecAt a.pub 10 (by decide)).val w, (vecAt a.pub 11 (by decide)).val w,
       (vecAt a.pub 12 (by decide)).val w, (vecAt a.pub 13 (by decide)).val w,
       (vecAt a.pub 14 (by decide)).val w] := by
    simpa [vecAt_val] using hListSplit (a.pub.vals w) (a.pub.vals_length w)
  simp only [DealerMarket.check, Bool.and_eq_true, decide_eq_true_eq] at checked
  obtain ⟨⟨valid, legs⟩, rows⟩ := checked
  change [(a.pay00.val w).toNat, (a.pay01.val w).toNat, (a.pay02.val w).toNat,
    (a.pay10.val w).toNat, (a.pay11.val w).toNat, (a.pay12.val w).toNat,
    (a.pay20.val w).toNat, (a.pay21.val w).toNat, (a.pay22.val w).toNat] = M.entries at rows
  have cert := M.transport rows hp.2.2.2.2.1.2
  exact ⟨(a.pub.vals w).take 4, ((a.pub.vals w).drop 4).take 4,
    (vecAt a.pub 8 (by decide)).val w, (vecAt a.pub 9 (by decide)).val w,
    (vecAt a.pub 10 (by decide)).val w, (vecAt a.pub 11 (by decide)).val w,
    (vecAt a.pub 12 (by decide)).val w, (vecAt a.pub 13 (by decide)).val w,
    (vecAt a.pub 14 (by decide)).val w,
    a.cashBefore.val w, a.costBefore.val w, a.invB0.val w, a.invB1.val w, a.invB2.val w,
    a.cashAfter.val w, a.costAfter.val w, a.invA0.val w, a.invA1.val w, a.invA2.val w,
    a.p0.val w, a.p1.val w, a.p2.val w, a.w0.val w, a.w1.val w, a.w2.val w,
    a.pay00.val w, a.pay01.val w, a.pay02.val w,
    a.pay10.val w, a.pay11.val w, a.pay12.val w,
    a.pay20.val w, a.pay21.val w, a.pay22.val w,
    valid, legs, rowsEq, rows, cert, nurbs_hull_no_dutch_book M.spec cert, hpub.trans hSplit, hp⟩

/-- Canonical `SLBC` binary encoding of `scoringDealerCircuit`. -/
def scoringDealerSlbcBytes : ByteArray :=
  encodeSlabCircuitSlbc scoringDealerCircuit.base

/-- Canonical `SLRN` witness run-order encoding of `scoringDealerCircuit`. -/
def scoringDealerSlrnBytes : ByteArray :=
  Dsig.Compiler.SlabCall.encodeRun scoringDealerCircuit
    (scoringDealerInputs.map fun i => (i, i)) scoringDealerDefs

/-- Deterministic Mosaic Boolean subcube descriptor for `scoringDealerCircuit`. -/
def scoringDealerSubcubeDesc : List UInt8 :=
  "scoring_dealer_clear_v1".toUTF8.data.toList ++
  [scoringDealerCircuit.base.numWords,
   scoringDealerCircuit.base.pubIoWords.length,
   scoringDealerCircuit.base.andRows.length,
   scoringDealerCircuit.base.mulRows.length,
   scoringDealerCircuit.base.shoutReads.length,
   scoringDealerDefs.length].flatMap le8Bytes

/-- Canonical `Π_GBF2` structure root (`TurboSHAKE256` 32-byte commitment to `SLBC || SLRN`). -/
def scoringDealerGbfRoot : List UInt8 :=
  Dsig.Emit.turboShake256List
    (frameBytes scoringDealerSlbcBytes.data.toList ++ frameBytes scoringDealerSlrnBytes.data.toList)
    0x1f 32

/-- Canonical `"SSQMOSVK1"` Mosaic VK digest for `scoringDealerCircuit`. -/
def scoringDealerMosaicVk : Digest :=
  mosaicVkDigest scoringDealerSubcubeDesc scoringDealerGbfRoot

/-- Market proof artifacts expose the nine support entries to the receiver. The original
15-word key remains specific to the accounting statement. -/
def marketScoringDealerSlbcBytes : ByteArray :=
  encodeSlabCircuitSlbc marketScoringDealerCircuit.base

def marketScoringDealerSlrnBytes : ByteArray :=
  Dsig.Compiler.SlabCall.encodeRun marketScoringDealerCircuit
    (scoringDealerInputs.map fun i => (i, i)) scoringDealerDefs

def marketScoringDealerSubcubeDesc : List UInt8 :=
  "scoring_dealer_market_v1".toUTF8.data.toList ++
  [marketScoringDealerCircuit.base.numWords,
   marketScoringDealerCircuit.base.pubIoWords.length,
   marketScoringDealerCircuit.base.andRows.length,
   marketScoringDealerCircuit.base.mulRows.length,
   marketScoringDealerCircuit.base.shoutReads.length,
   scoringDealerDefs.length].flatMap le8Bytes

def marketScoringDealerGbfRoot : List UInt8 :=
  Dsig.Emit.turboShake256List
    (frameBytes marketScoringDealerSlbcBytes.data.toList ++ frameBytes marketScoringDealerSlrnBytes.data.toList)
    0x1f 32

def marketScoringDealerMosaicVk : Digest :=
  mosaicVkDigest marketScoringDealerSubcubeDesc marketScoringDealerGbfRoot

/-! ## 7. Reference Corpus Vectors & Axiom Audit -/

theorem scoring_corpus_vectors :
    exp2Neg (2 ^ 30) 0 = one ∧
    exp2Neg (2 ^ 30) (2 ^ 29) = 3260954456333195553 ∧
    exp2Neg (2 ^ 30) (2 ^ 30 - 1) = 2305843010702216160 ∧
    exp2Neg (2 ^ 30) (3 * 2 ^ 30 + 7) = 576460749698509580 ∧
    exp2Neg (2 ^ 30) (62 * 2 ^ 30) = 1 ∧
    log2Ceil one = 128 ∧
    log2Ceil (2 * one) = 4611686018427388032 ∧
    log2Ceil (5 * one) = 10708003330985790334 ∧
    subsidyOf (2 ^ 30) 2 = 1073741825 ∧
    subsidyOf (2 ^ 30) 5 = 2493151308 ∧
    subsidyOf (2 ^ 20) 3 = 1661954 ∧
    lmsrValue (2 ^ 30)
      [12345, 2 ^ 30 / 3 + 12345, 2 * 2 ^ 30 / 3 + 12345, 2 ^ 30 + 12345, 4 * 2 ^ 30 / 3 + 12345]
      = -1859070063 ∧
    pricesOf (2 ^ 30) one [0, 0] = [2305843009213693952, 2305843009213693952] ∧
    pricesOf (2 ^ 30) one [0, 2 ^ 30] = [3074457345618258603, 1537228672809129301] := by
  kernel_decide

#assert_std_axioms valueAt_cons_succ_map sum_valueAt_range length_mul_value_le_sum table_zero table_step listMin_le listMin_shift
  exponentials_shift one_le_exp2Neg div_add_div_le sum_map_div_le length_addAt sum_addAt valueAt_addAt_ge indexOfMin_lt
  sum_ge_length_of_all_ge_one valueAt_le_sum_sub exponentials_length exponentials_sum_pos sum_map_one_add
#assert_std_axioms raw_sum_le pow_two_pow_succ mul_mul_mul shift_sq succ_pow_mul_le succ_pow_le_two_mul four_mul_of_split succ_pow_le_four_mul
  log2Ceil_eq logPrefix_succ logPrefix_range sq_pow_two log_step_up log_step_up' log_step_down log_step_down' lt_div_succ_mul
  logPrefix_fst_zero logPrefix_snd_zero logPrefix_fst_bit
#assert_std_axioms logPrefix_snd_bit logPrefix_fst_nobit logPrefix_snd_nobit acC acF acG acH splitAA powTwoJoin splitInner joinThree joinTwo
  ac4Swap ac4Pair log2_split_exp log2_zero_exp log2_hexpb log2_hexpn log2_shrink_exp log2_above_exp
#assert_std_axioms log2_near_exp logPrefix_upper logPrefix_lower log2Ceil_x_ge log2Ceil_x_lt log2Ceil_above_of_exp log2Ceil_near_of_exp
  sub_succ_62 add_sub_62 pos_mul_pow_62 table_power_pow fracProductPrefix_zero bitPrefixVal_zero fracProductPrefix_succ_bit
  fracProductPrefix_succ_nobit bitPrefixVal_succ_bit bitPrefixVal_succ_nobit fracProductPrefix_bound mod_two_pow_succ bitPrefixVal_eq_mod
#assert_std_axioms le_of_pow_le_pow_pos fq_lt_one ceil_div_mul_ge exp2Neg_below_of_exp sum_replicate normalizeToTarget_sum
  normalizeToTarget_length zipWith_shift_sum zipWith_replicate_zero_sum map_stateInventory_replicate_zero totalInt_le totalInt_congr
  totalInt_add totalInt_zero totalInt_scale totalInt_exchange mul_err_ge_neg_abs_mul deg2Bernstein_arb_nonneg floorCoord_shift quotient_shift
#assert_std_axioms minInt_shift maxInt_shift sum_int_shift sum_replicate_zero_int sum_map_zero_natAbs minInt_replicate_zero
  maxInt_replicate_zero FillWithFee.effective_admissible DealerRule.legs path_append DealerRule.batch admissiblePath_length
  admissiblePath_normalized mul_pred_succ_add_one sq_sub_one_mul_le padeNum_pos padeDen_pos pade_endpoints pade_log_concave pade_ratio_drop
#assert_std_axioms pade_ratio_drop_chain constW_pubIoRev constW_sound shiftRightConstW_sound andConstW_sound andW_sound toNat_pos_of_ne_zero
  assertAndZeroW_sound xor6W_sound mul128W_sound add128W_sound add128U64W_sound assertEq128W_sound srl63_lsb0_toNat assertLe128W_sound
  xor6_bits_toNat shift6_pow62_toNat invPow2W_sound dot3U128M_sound hullLegCheckM_sound
#assert_std_axioms absDiffBoundM_sound expAtomCheckM_sound vecAt_val solvencyNormM_sound hullCertM_sound supportHyperplaneM_sound
  dispersionFeeM_sound expBoundM_sound solvencyNormM_pubIoRev hullCertM_pubIoRev supportHyperplaneM_pubIoRev dispersionFeeM_pubIoRev
  expAtomCheckM_pubIoRev expBoundM_pubIoRev contains_insAll_of_mem testBit_insBits checkBits_sound runOkFast_of_runOkBits exposeWords_sat_iff
  DealerMarket.transport

end PanZk.Zkvm.ScoringDealer

#assert_std_axioms
  PanZk.Zkvm.ScoringDealer.potential_step
  PanZk.Zkvm.ScoringDealer.potential_life
  PanZk.Zkvm.ScoringDealer.wealth_ge_potential
  PanZk.Zkvm.ScoringDealer.bounded_loss
  PanZk.Zkvm.ScoringDealer.failure_wealth_ge_potential
  PanZk.Zkvm.ScoringDealer.solvent
  PanZk.Zkvm.ScoringDealer.withdraw_floor
  PanZk.Zkvm.ScoringDealer.founded_normalized
  PanZk.Zkvm.ScoringDealer.table_is_the_root_chain
  PanZk.Zkvm.ScoringDealer.table_power_bound
  PanZk.Zkvm.ScoringDealer.lmsrValue_dominated
  PanZk.Zkvm.ScoringDealer.subsidy_is_the_founding_cost
  PanZk.Zkvm.ScoringDealer.lmsrValue_shift
  PanZk.Zkvm.ScoringDealer.pricesOf_sum
  PanZk.Zkvm.ScoringDealer.pricesOf_pos
  PanZk.Zkvm.ScoringDealer.pricesOf_lt
  PanZk.Zkvm.ScoringDealer.log2Ceil_above_the_real_value
  PanZk.Zkvm.ScoringDealer.log2Ceil_near_the_real_value
  PanZk.Zkvm.ScoringDealer.exp2Neg_below_the_real_value
  PanZk.Zkvm.ScoringDealer.pade_pow_ge
  PanZk.Zkvm.ScoringDealer.exp2Neg_le_of_pade
  PanZk.Zkvm.ScoringDealer.bsplineBasisQ62_sum_eq_one
  PanZk.Zkvm.ScoringDealer.nurbsBasisQ62_sum_eq_one
  PanZk.Zkvm.ScoringDealer.nurbs_interior_multiplicity_unity
  PanZk.Zkvm.ScoringDealer.stateInventory_shift
  PanZk.Zkvm.ScoringDealer.hullLmsrValue_shift
  PanZk.Zkvm.ScoringDealer.hullLmsrValue_dominated_state
  PanZk.Zkvm.ScoringDealer.hull_bounded_loss
  PanZk.Zkvm.ScoringDealer.hull_no_dutch_book
  PanZk.Zkvm.ScoringDealer.nurbs_hull_no_dutch_book
  PanZk.Zkvm.ScoringDealer.hull_no_dutch_book_ulp
  PanZk.Zkvm.ScoringDealer.tooth_deg2_bspline_dutch_book_rejected
  PanZk.Zkvm.ScoringDealer.scoreV2Q_wash_invariant
  PanZk.Zkvm.ScoringDealer.falsifier_scoreV1_wash_inflates
  PanZk.Zkvm.ScoringDealer.grossDispersion_wash_invariant
  PanZk.Zkvm.ScoringDealer.strandResidualSpan_wash_invariant
  PanZk.Zkvm.ScoringDealer.dispersionFee_wash_invariant
  PanZk.Zkvm.ScoringDealer.dispersionFee_complete_set_zero
  PanZk.Zkvm.ScoringDealer.effective_fill_coverage
  PanZk.Zkvm.ScoringDealer.DealerRule.check_sound
  PanZk.Zkvm.ScoringDealer.tooth_dealer_fee_cannot_hide_debit
  PanZk.Zkvm.ScoringDealer.keyless_dealer_solvency_and_bounded_loss
  PanZk.Zkvm.ScoringDealer.dealerLegSubAsset_ne_native
  PanZk.Zkvm.ScoringDealer.dealerLegSubAsset_msg_inj
  PanZk.Zkvm.ScoringDealer.scoringDealerCircuit_runOkFast
  PanZk.Zkvm.ScoringDealer.marketScoringDealerCircuit_layout
  PanZk.Zkvm.ScoringDealer.marketScoringDealerCircuit_runOkFast
  PanZk.Zkvm.ScoringDealer.marketScoringDealerCircuit_sat_iff
  PanZk.Zkvm.ScoringDealer.tooth_dealer_swapped_payoffs
  PanZk.Zkvm.ScoringDealer.scoringDealerCircuit_sat_sound
  PanZk.Zkvm.ScoringDealer.scoring_corpus_vectors
