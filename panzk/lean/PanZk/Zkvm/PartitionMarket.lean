-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.BasketMarket
import PanZk.Zkvm.MarketRule
import PanZk.Pool.PoolSpendSlabEmit

/-!
# Claims that add up: markets whose legs divide one hoard, whatever happens

The account `solana_squared::partition_market`. A market has `K` legs and a `Basis`: whatever the outcome, what the legs pay for one set
adds up to `Q`. A set is one of each leg. It is made for `Q` of the market's money and given back for `Q`, so the legs that are out are
always paid for, by money that is there: nobody owes the market anything, and nobody is ever liquidated.

* `Basis.ofCumulative`: a basis is a rising path from `0` to `Q` for each outcome, and every basis is one (`every_basis_is_cumulative`).
  Cells of a range (`ranges`), tranches of a value (`tranches`), a term loan or a collar on collateral (`waterfall`), smooth forecasts by
  splines of any degree (`spline`) and an escrow (`escrow`) are five such paths. Rounding never breaks the sum.
* `hoard_is_claims`, `hoard_solvent_all_outcomes`: along any run a market's hoard is what its legs are worth, at every outcome it can still have.
* `note_is_redeemed`, `every_note_has_an_exit`: a leg is paid whenever its owner comes, whatever the others did; from the deadline on that
  waits for nobody.
* `outcome_unique`, `evidence_or_failure`: a market has one outcome, from its rule's evidence in time or else `failure`, which pays too.
* `settlement`, `payout_is_of_state`, `anyone_settles`: **the outcome is a pure function of the states of chains** (`MarketRule`). Whoever shows
  them settles the market, two who show different parts of them do not settle it at two numbers, and the hoard is what that outcome pays.
  When no chain evidence resolves by `deadline`, `unwind` settles to the funded `fail` basis (`pro_rata_failure_funded`).
* `markets_apart`: a market of a ledger is solvent whatever its neighbours come to.
* `prices_are_a_distribution`, `batch_settles_against_hoard`, `batch_is_surplus_optimal`: a batch of a `BasketMarket` whose sets are made and
  taken back here clears at prices that add up to a set's, and no fills with any other number of sets were worth more.
* `fair_prices_add_up`, `categorical_prices_are_fair`, `tooth_a_price_no_belief_has`: prices are a distribution over the legs. Over outcomes they
  are one for cells, and not for every basis.
-/

namespace PanZk.Zkvm.SolanaSquared.PartitionMarket

open PanZk.Bushel.UnimodularClearing (UnimodularOrder VenueFacility WalrasianCert CertValid VenueCertOk FeasibleAllocs sumGoods
  sumGoods_congr sumGoods_add sumGoods_zero sumGoods_mul_left sumGoods_nonneg sumGoods_le aggAlloc aggSellSupply effectiveSupply
  totalPrimalWelfare totalOrderPayment totalIndirectUtility walrasian_certificate_sound orders_weak_duality_le
  innerProd_aggAlloc_eq_payments)
open PanZk.Pool.PoolSpend (hash32Lo TraceCollision)
open PanZk.Zkvm.SolanaSquared.MarketRule (Rule Seen View Part says_iff_eval says_unique eval_mono)

set_option autoImplicit false

/-! ## Sums -/

/-- `f 0 + ... + f (K - 1)`. -/
def total : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | K + 1, f => total K f + f K

theorem total_congr {f g : Nat → Nat} : ∀ {K : Nat}, (∀ i < K, f i = g i) → total K f = total K g
  | 0, _ => rfl
  | K + 1, h => by simp only [total]; rw [total_congr fun i hi => h i (by omega), h K (by omega)]

theorem total_add (f g : Nat → Nat) : ∀ K : Nat, total K (fun i => f i + g i) = total K f + total K g
  | 0 => rfl
  | K + 1 => by simp only [total, total_add f g K]; omega

theorem total_mul (c : Nat) (f : Nat → Nat) : ∀ K : Nat, total K (fun i => c * f i) = c * total K f
  | 0 => rfl
  | K + 1 => by simp only [total, total_mul c f K, Nat.mul_add]

theorem total_zero : ∀ K : Nat, total K (fun _ => 0) = 0
  | 0 => rfl
  | K + 1 => by simp only [total, total_zero K]

theorem total_one : ∀ K : Nat, total K (fun _ => 1) = K
  | 0 => rfl
  | K + 1 => by simp only [total, total_one K]

theorem total_first (f : Nat → Nat) : ∀ K : Nat, total (K + 1) f = f 0 + total K fun i => f (i + 1)
  | 0 => by simp [total]
  | K + 1 => by rw [total, total_first f K]; simp only [total]; omega

theorem total_split (f : Nat → Nat) (a : Nat) : ∀ b : Nat, total (a + b) f = total a f + total b fun i => f (a + i)
  | 0 => by simp [total]
  | b + 1 => by rw [← Nat.add_assoc]; simp only [total, total_split f a b]; omega

theorem total_single {f : Nat → Nat} {l : Nat} : ∀ {K : Nat}, l < K → (∀ i < K, i ≠ l → f i = 0) → total K f = f l
  | K + 1, hl, h => by
    simp only [total]
    by_cases e : l = K
    · subst e
      rw [total_congr (g := fun _ => 0) fun i hi => h i (by omega) (by omega), total_zero]; omega
    · rw [total_single (K := K) (by omega) fun i hi => h i (by omega), h K (by omega) (by omega)]; rfl

theorem total_mono (f : Nat → Nat) {a b : Nat} (h : a ≤ b) : total a f ≤ total b f := by
  obtain ⟨c, rfl⟩ := Nat.le.dest h
  rw [total_split]; omega

theorem total_cast (f : Nat → Nat) : ∀ K : Nat, ((total K f : Nat) : Int) = sumGoods K fun i => (f i : Int)
  | 0 => rfl
  | K + 1 => by simp only [total, sumGoods, ← total_cast f K]; omega

/-- A path's steps add up to its rise. -/
theorem total_steps (c : Nat → Nat) : ∀ K : Nat, (∀ i < K, c i ≤ c (i + 1)) → total K (fun i => c (i + 1) - c i) + c 0 = c K
  | 0, _ => by simp [total]
  | K + 1, h => by
    have := total_steps c K fun i hi => h i (by omega)
    have := h K (by omega)
    simp only [total]; omega

/-! ## Bases -/

/-- What each of `K` legs of one set pays at each outcome: together `Q`. -/
structure Basis (Ω : Type) (K Q : Nat) where
  pay : Ω → Nat → Nat
  unity : ∀ ω, total K (pay ω) = Q

/-- **A basis is a rising path.** `cum ω i` is what the first `i` legs are paid together. -/
def Basis.ofCumulative {Ω : Type} {K Q : Nat} (cum : Ω → Nat → Nat) (start : ∀ ω, cum ω 0 = 0)
    (rises : ∀ ω, ∀ i < K, cum ω i ≤ cum ω (i + 1)) (stop : ∀ ω, cum ω K = Q) : Basis Ω K Q where
  pay ω i := cum ω (i + 1) - cum ω i
  unity ω := by have := total_steps (cum ω) K (rises ω); rw [start, stop] at this; omega

/-- **And every basis is one.** -/
theorem every_basis_is_cumulative {Ω : Type} {K Q : Nat} (b : Basis Ω K Q) :
    ∃ (cum : Ω → Nat → Nat) (start : ∀ ω, cum ω 0 = 0) (rises : ∀ ω, ∀ i < K, cum ω i ≤ cum ω (i + 1)) (stop : ∀ ω, cum ω K = Q),
      b.pay = (Basis.ofCumulative cum start rises stop).pay := by
  refine ⟨fun ω i => total i (b.pay ω), fun _ => rfl, fun ω i _ => total_mono _ (by omega), b.unity, ?_⟩
  funext ω i
  simp only [Basis.ofCumulative, total]; omega

theorem Basis.pay_le {Ω : Type} {K Q : Nat} (b : Basis Ω K Q) (ω : Ω) {i : Nat} (hi : i < K) : b.pay ω i ≤ Q := by
  have h₁ : total (i + 1) (b.pay ω) ≤ total K (b.pay ω) := total_mono _ (by omega)
  rw [b.unity] at h₁
  simp only [total] at h₁; omega

/-- **Any weights are a basis.** Legs of weights `w ω`, which add up to `W`, are paid their parts of `Q`, rounded along the path. -/
def Basis.ofWeights {Ω : Type} {K : Nat} (Q W : Nat) (w : Ω → Nat → Nat) (pos : 0 < W) (all : ∀ ω, total K (w ω) = W) : Basis Ω K Q :=
  .ofCumulative (fun ω i => Q * total i (w ω) / W) (fun _ => by simp [total])
    (fun _ _ _ => Nat.div_le_div_right (Nat.mul_le_mul_left _ (total_mono _ (by omega)))) fun ω => by
      rw [all, Nat.mul_div_cancel _ pos]

/-- Each leg has its part to less than an atom. -/
theorem ofWeights_near {Ω : Type} {K Q W : Nat} {w : Ω → Nat → Nat} (pos : 0 < W) (all : ∀ ω, total K (w ω) = W) (ω : Ω) (i : Nat) :
    Q * w ω i < (Basis.ofWeights Q W w pos all).pay ω i * W + W ∧ (Basis.ofWeights Q W w pos all).pay ω i * W < Q * w ω i + W := by
  simp only [Basis.ofWeights, Basis.ofCumulative, total, Nat.mul_add]
  generalize Q * total i (w ω) = a
  generalize Q * w ω i = c
  have h₁ := Nat.div_add_mod a W
  have h₂ := Nat.div_add_mod (a + c) W
  have h₃ := Nat.mod_lt a pos
  have h₄ := Nat.mod_lt (a + c) pos
  rw [Nat.sub_mul, Nat.mul_comm (_ / W) W, Nat.mul_comm (a / W) W]
  omega

theorem ofWeights_none {Ω : Type} {K Q W : Nat} {w : Ω → Nat → Nat} (pos : 0 < W) (all : ∀ ω, total K (w ω) = W) {ω : Ω} {i : Nat}
    (h : w ω i = 0) : (Basis.ofWeights Q W w pos all).pay ω i = 0 := by
  simp [Basis.ofWeights, Basis.ofCumulative, total, h]

/-- One leg to each. -/
def even {K : Nat} (Q : Nat) (pos : 0 < K) : Basis Unit K Q := .ofWeights Q K (fun _ _ => 1) pos fun _ => total_one K

/-! ### Cells: one leg is paid all -/

def categorical {Ω : Type} {K : Nat} (Q : Nat) (cell : Ω → Nat) (inside : ∀ ω, cell ω < K) : Basis Ω K Q where
  pay ω i := if i = cell ω then Q else 0
  unity ω := by
    rw [total_single (inside ω) fun i _ ne => by rw [ite_eq_right ne]]
    exact ite_eq_left rfl

/-- The ranges of a number between `cuts`: its leg is how many cuts it has reached. -/
def ranges (Q : Nat) (cuts : List Nat) : Basis Nat (cuts.length + 1) Q :=
  categorical Q (fun v => cuts.countP (· ≤ v)) fun _ => Nat.lt_succ_of_le List.countP_le_length

/-- Two parties and a judge: the second leg is paid when the judge says so, and the first when not. -/
def escrow (Q : Nat) : Basis Bool 2 Q := categorical Q (fun done => if done then 1 else 0) fun ω => by cases ω <;> decide

/-! ### Tranches: a value is paid out from the bottom up -/

/-- Leg `i < K - 1` is paid what the value `v` has between `attach i` and `attach (i + 1)`, and the last leg what is left of `Q`. -/
def tranches {K : Nat} (Q : Nat) (attach : Nat → Nat) (some : 0 < K) (bottom : attach 0 = 0)
    (rises : ∀ i, attach i ≤ attach (i + 1)) : Basis Nat K Q :=
  .ofCumulative (fun v i => if i < K then min (attach i) (min v Q) else Q) (fun v => by simp [some, bottom])
    (fun v i hi => by
      have := rises i
      rw [ite_eq_left hi]
      split <;> omega) fun v => by simp

theorem tranche_pays {K Q : Nat} {attach : Nat → Nat} {some : 0 < K} {bottom : attach 0 = 0} {rises : ∀ i, attach i ≤ attach (i + 1)}
    {v i : Nat} (hi : i + 1 < K) (hv : v ≤ Q) : (tranches Q attach some bottom rises).pay v i = min v (attach (i + 1)) - min v (attach i) := by
  simp only [tranches, Basis.ofCumulative]
  rw [ite_eq_left hi, ite_eq_left (by omega : i < K)]; omega

/-! ### Loans: collateral is paid out from the top down, at the price of one day -/

/-- The atoms of collateral, of `Q`, that are worth `debt` when `unit` atoms are worth `price`: rounded up, and all when they are not enough. -/
def atoms (Q unit debt price : Nat) : Nat :=
  if debt = 0 then 0 else if price = 0 then Q else min Q ((debt * unit + price - 1) / price)

theorem atoms_mono (Q unit price : Nat) {a b : Nat} (h : a ≤ b) : atoms Q unit a price ≤ atoms Q unit b price := by
  have h₁ : a * unit ≤ b * unit := Nat.mul_le_mul_right _ h
  have h₂ : (a * unit + price - 1) / price ≤ (b * unit + price - 1) / price := Nat.div_le_div_right (by omega)
  simp only [atoms]
  generalize (a * unit + price - 1) / price = x at h₂ ⊢
  generalize (b * unit + price - 1) / price = y at h₂ ⊢
  repeat' split
  all_goals omega

/-- A set is `Q` atoms of collateral. The legs before the last are owed, the first of them first, `owed (i + 1) - owed i` of money each; the last
leg, the borrower's, has what is left. The outcome is the price at the term, and no price before it matters. -/
def waterfall {K : Nat} (Q unit : Nat) (owed : Nat → Nat) (some : 0 < K) (bottom : owed 0 = 0) (rises : ∀ i, owed i ≤ owed (i + 1)) :
    Basis Nat K Q :=
  .ofCumulative (fun price i => if i < K then atoms Q unit (owed i) price else Q) (fun v => by simp [some, bottom, atoms])
    (fun price i hi => by
      have h₁ := atoms_mono Q unit price (rises i)
      have h₂ : atoms Q unit (owed i) price ≤ Q := by simp only [atoms]; repeat' split
                                                      all_goals omega
      rw [ite_eq_left hi]
      split <;> omega) fun price => by simp

/-- A lender and a borrower. -/
def termLoan (Q unit debt : Nat) : Basis Nat 2 Q :=
  waterfall Q unit (fun i => if i = 0 then 0 else debt) (by decide) rfl fun i => by
    simp only [Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ite_false]; split <;> omega

/-- Three parts of the price: up to `low`, the holder's floor; from there to `high`, its own; and what is over, which it sold. -/
def collar (Q unit low high : Nat) (h : low ≤ high) : Basis Nat 3 Q :=
  waterfall Q unit (fun i => if i = 0 then 0 else if i = 1 then low else high) (by decide) rfl fun i => by
    simp only [Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ite_false]
    repeat' split
    all_goals omega

/-- **What a loan comes to.** When the collateral covers the debt at the term the lender has the debt's worth, to an atom, and the borrower the
rest; when it does not, the lender has it all. The two together never had less than the collateral, so there was nothing to liquidate. -/
theorem loan_comes_to (Q unit debt price : Nat) (hp : 0 < price) (hd : 0 < debt) :
    (debt * unit ≤ Q * price →
      debt * unit ≤ (termLoan Q unit debt).pay price 0 * price ∧ (termLoan Q unit debt).pay price 0 * price < debt * unit + price) ∧
    (Q * price ≤ debt * unit → (termLoan Q unit debt).pay price 0 = Q) ∧
    (termLoan Q unit debt).pay price 0 + (termLoan Q unit debt).pay price 1 = Q := by
  have lender : (termLoan Q unit debt).pay price 0 = min Q ((debt * unit + price - 1) / price) := by
    simp [termLoan, waterfall, Basis.ofCumulative, atoms, Nat.ne_of_gt hp, Nat.ne_of_gt hd]
  have both := (termLoan Q unit debt).unity price
  simp only [total, Nat.zero_add] at both
  refine ⟨fun h => ?_, fun h => ?_, both⟩
  · have le : (debt * unit + price - 1) / price ≤ Q := by
      rw [← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul hp, Nat.succ_mul]; omega
    rw [lender, Nat.min_eq_right le]
    have h₁ := Nat.div_add_mod (debt * unit + price - 1) price
    have h₂ := Nat.mod_lt (debt * unit + price - 1) hp
    rw [Nat.mul_comm price] at h₁
    omega
  · rw [lender]
    refine Nat.min_eq_left ((Nat.le_div_iff_mul_le hp).2 ?_)
    omega

/-! ### Forecasts: smooth curves over a scale -/

/-- The `d + 1` splines of degree `d` that are not zero at `r` inside a cell of width `h`, over their common denominator: each spline of a degree
gives a part to its left neighbour of the next degree and the rest to its right one. -/
def bumps (h r : Nat) : Nat → Nat → Nat
  | 0, i => if i = 0 then 1 else 0
  | d + 1, i => (if i ≤ d then ((i + 1) * h - r) * bumps h r d i else 0) + (if i = 0 then 0 else (r + (d + 1 - i) * h) * bumps h r d (i - 1))

/-- The denominator: `d! h^d`. -/
def mass (h : Nat) : Nat → Nat
  | 0 => 1
  | d + 1 => (d + 1) * h * mass h d

theorem mass_pos {h : Nat} (hh : 0 < h) : ∀ d, 0 < mass h d
  | 0 => Nat.one_pos
  | d + 1 => Nat.mul_pos (Nat.mul_pos (by omega) hh) (mass_pos hh d)

/-- **Splines add up to one**, at every degree and exactly. -/
theorem bumps_total {h r : Nat} (hr : r ≤ h) : ∀ d, total (d + 1) (bumps h r d) = mass h d
  | 0 => rfl
  | d + 1 => by
    have cut : bumps h r (d + 1) = fun i => (fun i => if i ≤ d then ((i + 1) * h - r) * bumps h r d i else 0) i +
        (fun i => if i = 0 then 0 else (r + (d + 1 - i) * h) * bumps h r d (i - 1)) i := by funext i; rfl
    have last : ¬ (d + 1 ≤ d) := by omega
    rw [cut, total_add, total_first (fun i => if i = 0 then 0 else (r + (d + 1 - i) * h) * bumps h r d (i - 1)), total]
    simp only [last, ite_true, ite_false, Nat.zero_add, Nat.add_zero, Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, Nat.add_sub_cancel]
    rw [← total_add, mass, ← bumps_total hr d, ← total_mul]
    refine total_congr fun i hi => ?_
    rw [ite_eq_left (by omega : i ≤ d), ← Nat.add_mul]
    congr 1
    have h₁ : (i + 1) * h + (d + 1 - (i + 1)) * h = (d + 1) * h := by rw [← Nat.add_mul]; congr 1; omega
    have h₂ : 1 * h ≤ (i + 1) * h := Nat.mul_le_mul_right _ (by omega)
    omega

/-- Where a number is on a scale of `cells` of width `h`: its cell, and how far inside. What is over the scale is at its end. -/
def place (cells h x : Nat) : Nat × Nat :=
  let c := min (x / h) (cells - 1)
  (c, min (x - c * h) h)

/-- `cells + d` legs, each a bump of degree `d` over the scale: cells at degree 0, tents at 1, and smooth from 2 on. -/
def spline (Q cells h d : Nat) (some : 0 < cells) (wide : 0 < h) : Basis Nat (cells + d) Q :=
  .ofWeights Q (mass h d)
    (fun x i => if (place cells h x).1 ≤ i ∧ i ≤ (place cells h x).1 + d then bumps h (place cells h x).2 d (i - (place cells h x).1) else 0)
    (mass_pos wide d) fun x => by
      have hc : (place cells h x).1 < cells := by simp only [place]; omega
      have hr : (place cells h x).2 ≤ h := by simp only [place]; omega
      generalize (place cells h x).1 = c at hc ⊢
      generalize (place cells h x).2 = r at hr ⊢
      obtain ⟨e, he⟩ := Nat.le.dest (show c + (d + 1) ≤ cells + d by omega)
      rw [← he, total_split _ (c + (d + 1)), total_split _ c]
      rw [total_congr (g := fun _ => 0) fun i hi => ite_eq_right (by omega), total_zero]
      rw [total_congr (K := e) (g := fun _ => 0) fun i _ => ite_eq_right (by omega), total_zero]
      rw [total_congr (g := bumps h r d) fun i hi => by rw [ite_eq_left (by omega), Nat.add_sub_cancel_left], bumps_total hr]
      omega

/-- A leg pays near its place and nowhere else. -/
theorem spline_local {Q cells h d : Nat} {some : 0 < cells} {wide : 0 < h} {x i : Nat}
    (far : i < (place cells h x).1 ∨ (place cells h x).1 + d < i) : (spline Q cells h d some wide).pay x i = 0 :=
  ofWeights_none _ _ (ite_eq_right (by omega))

/-! ## The outcome -/

/-- What a market comes to: an outcome of its question, or that nobody could say. -/
inductive Outcome (Ω : Type) where
  | valid (ω : Ω)
  | failure
  deriving DecidableEq, Repr

/-- A basis with what the legs are paid when there is no answer. -/
def Basis.guarded {Ω : Type} {K Q : Nat} (b : Basis Ω K Q) (fail : Basis Unit K Q) : Basis (Outcome Ω) K Q where
  pay | .valid ω => b.pay ω | .failure => fail.pay ()
  unity | .valid ω => b.unity ω | .failure => fail.unity ()

/-! ## The account -/

/-- What a market is under, for good: its legs, its rule and its slots are in its key. -/
structure Market (Ω : Type) where
  K : Nat
  Q : Nat
  worth : 0 < Q
  basis : Basis Ω K Q
  /-- What the legs are paid when nobody could say. -/
  fail : Basis Unit K Q
  /-- How the number is taken from the states of chains (`MarketRule`). -/
  rule : Rule
  /-- The outcome a number is. -/
  decode : Nat → Ω
  /-- Evidence is taken from this slot on. -/
  opens : Nat
  /-- And before this one. -/
  deadline : Nat

/-- What the legs of a set are paid. -/
def Market.pays {Ω : Type} (M : Market Ω) : Basis (Outcome Ω) M.K M.Q := M.basis.guarded M.fail

theorem Market.has_a_leg {Ω : Type} (M : Market Ω) : 0 < M.K := by
  obtain ⟨K, Q, worth, _, fail, _, _, _, _⟩ := M
  cases K with
  | zero => have := fail.unity (); simp only [total] at this; omega
  | succ K => exact Nat.succ_pos K

/-- A shielded note of so many of one leg. -/
structure Note where
  leg : Nat
  amount : Nat
  deriving DecidableEq, Repr

/-- How many of leg `i` are out. -/
def supply : List Note → Nat → Nat
  | [], _ => 0
  | n :: l, i => (if n.leg = i then n.amount else 0) + supply l i

/-- What notes are paid at an outcome. -/
def claims {Ω : Type} (M : Market Ω) (ω : Outcome Ω) : List Note → Nat
  | [] => 0
  | n :: l => n.amount * M.pays.pay ω n.leg + claims M ω l

/-- `sets` and `hoard` are public; of the notes only commitments are. -/
structure State (Ω : Type) where
  notes : List Note
  sets : Nat
  hoard : Int
  outcome : Option (Outcome Ω)

def State.empty {Ω : Type} : State Ω := ⟨[], 0, 0, none⟩

/-- One note of `m` of each leg. -/
def oneOfEach (K m : Nat) : List Note := (List.range K).map fun i => ⟨i, m⟩

/-- One act on a market at slot `now`; `R` is what is known of the chains, and the words of signers. -/
inductive Step {Ω : Type} (R : Seen) (M : Market Ω) (now : Nat) : State Ω → State Ω → Prop
  /-- `m * Q` of money in, and `m` of each leg out. -/
  | split (s : State Ω) (m : Nat) (early : s.outcome = none) :
      Step R M now s ⟨s.notes ++ oneOfEach M.K m, s.sets + m, s.hoard + m * M.Q, s.outcome⟩
  /-- `m` of each leg in, and `m * Q` of money out: before there is an outcome or after. -/
  | merge (s : State Ω) (m : Nat) (after : List Note) (legs : ∀ n ∈ after, n.leg < M.K)
      (burnt : ∀ i < M.K, supply after i + m = supply s.notes i) :
      Step R M now s ⟨after, s.sets - m, s.hoard - m * M.Q, s.outcome⟩
  /-- Notes become other notes of the same legs: a payment, or a trade. -/
  | move (s : State Ω) (after : List Note) (legs : ∀ n ∈ after, n.leg < M.K) (same : ∀ i < M.K, supply after i = supply s.notes i) :
      Step R M now s ⟨after, s.sets, s.hoard, s.outcome⟩
  /-- The rule's number, in time. -/
  | resolve (s : State Ω) (x : Nat) (first : s.outcome = none) (open_ : M.opens ≤ now) (intime : now < M.deadline) (says : M.rule.Says R x) :
      Step R M now s ⟨s.notes, s.sets, s.hoard, some (.valid (M.decode x))⟩
  /-- Anybody, once the time is over. -/
  | unwind (s : State Ω) (first : s.outcome = none) (late : M.deadline ≤ now) :
      Step R M now s ⟨s.notes, s.sets, s.hoard, some .failure⟩
  /-- A note for what it is worth. -/
  | redeem (s : State Ω) (l r : List Note) (n : Note) (ω : Outcome Ω) (there : s.notes = l ++ n :: r) (known : s.outcome = some ω) :
      Step R M now s ⟨l ++ r, s.sets, s.hoard - n.amount * M.pays.pay ω n.leg, s.outcome⟩

inductive Runs {Ω : Type} (R : Seen) (M : Market Ω) : State Ω → State Ω → Prop
  | refl (s : State Ω) : Runs R M s s
  | step {s t u : State Ω} (now : Nat) (h : Step R M now s t) (r : Runs R M t u) : Runs R M s u

/-! ## Notes and sets -/

section
variable {Ω : Type} {M : Market Ω}

theorem supply_append (i : Nat) : ∀ l m : List Note, supply (l ++ m) i = supply l i + supply m i
  | [], m => by simp [supply]
  | n :: l, m => by simp only [List.cons_append, supply, supply_append i l m]; omega

theorem claims_append (ω : Outcome Ω) : ∀ l m : List Note, claims M ω (l ++ m) = claims M ω l + claims M ω m
  | [], m => by simp [claims]
  | n :: l, m => by simp only [List.cons_append, claims, claims_append ω l m]; omega

theorem supply_oneOfEach (m : Nat) {i : Nat} : ∀ {K : Nat}, supply (oneOfEach K m) i = if i < K then m else 0
  | 0 => rfl
  | K + 1 => by
    have : oneOfEach (K + 1) m = oneOfEach K m ++ [⟨K, m⟩] := by simp [oneOfEach, List.range_succ]
    rw [this, supply_append, supply_oneOfEach (K := K)]
    simp only [supply]
    repeat' split
    all_goals omega

/-- What notes are paid, leg by leg. -/
theorem claims_by_leg (ω : Outcome Ω) : ∀ {l : List Note}, (∀ n ∈ l, n.leg < M.K) →
    claims M ω l = total M.K fun i => supply l i * M.pays.pay ω i
  | [], _ => by simp [claims, supply, total_zero]
  | n :: l, h => by
    have h₁ := claims_by_leg ω (l := l) fun x hx => h x (List.mem_cons_of_mem _ hx)
    have h₂ : total M.K (fun i => (if n.leg = i then n.amount else 0) * M.pays.pay ω i) = n.amount * M.pays.pay ω n.leg := by
      rw [total_single (h n List.mem_cons_self) fun i _ ne => by rw [ite_eq_right (Ne.symm ne), Nat.zero_mul], ite_eq_left rfl]
    simp only [claims, supply, Nat.add_mul, total_add, h₁, h₂]

/-- **A set is worth `Q` at every outcome.** -/
theorem sets_are_worth (ω : Outcome Ω) {l : List Note} (h : ∀ n ∈ l, n.leg < M.K) {m : Nat} (all : ∀ i < M.K, supply l i = m) :
    claims M ω l = m * M.Q := by
  rw [claims_by_leg ω h, total_congr fun i hi => by rw [all i hi], total_mul, M.pays.unity]

theorem claims_congr (ω : Outcome Ω) {l l' : List Note} (h : ∀ n ∈ l, n.leg < M.K) (h' : ∀ n ∈ l', n.leg < M.K) {m : Nat}
    (all : ∀ i < M.K, supply l' i + m = supply l i) : claims M ω l = claims M ω l' + m * M.Q := by
  rw [claims_by_leg ω h, claims_by_leg ω h', total_congr fun i hi => by rw [← all i hi, Nat.add_mul], total_add, total_mul, M.pays.unity]

end

/-! ## Runs -/

/-- What holds of a market after any run. -/
structure Sound {Ω : Type} (M : Market Ω) (s : State Ω) : Prop where
  legs : ∀ n ∈ s.notes, n.leg < M.K
  /-- Until there is an outcome, as many are out of each leg as there are sets, and the hoard is the sets' money. -/
  whole : s.outcome = none → (∀ i < M.K, supply s.notes i = s.sets) ∧ s.hoard = s.sets * M.Q
  covered : ∀ ω, s.outcome = none ∨ s.outcome = some ω → s.hoard = claims M ω s.notes

section
variable {Ω : Type} {R : Seen} {M : Market Ω}

theorem empty_sound : Sound M .empty :=
  ⟨nofun, fun _ => ⟨fun _ _ => rfl, by simp [State.empty]⟩, fun _ _ => rfl⟩

theorem Step.sound {now : Nat} {s t : State Ω} (h : Step R M now s t) (g : Sound M s) : Sound M t := by
  cases h with
  | split m early =>
    obtain ⟨each, money⟩ := g.whole early
    have legs : ∀ n ∈ s.notes ++ oneOfEach M.K m, n.leg < M.K := fun n hn => by
      rcases List.mem_append.1 hn with hn | hn
      · exact g.legs n hn
      · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hn
        exact List.mem_range.1 hi
    have each' : ∀ i < M.K, supply (s.notes ++ oneOfEach M.K m) i = s.sets + m := fun i hi => by
      rw [supply_append, supply_oneOfEach, ite_eq_left hi, each i hi]
    have money' : s.hoard + m * M.Q = ((s.sets + m : Nat) : Int) * M.Q := by rw [money, Int.natCast_add, Int.add_mul]
    exact ⟨legs, fun _ => ⟨each', money'⟩, fun ω _ => by
      show s.hoard + m * M.Q = _
      rw [sets_are_worth ω legs each', money', Int.natCast_mul]⟩
  | merge m after legs burnt =>
    refine ⟨legs, fun e => ?_, fun ω hω => ?_⟩
    · obtain ⟨each, money⟩ := g.whole e
      have some_ := burnt 0 M.has_a_leg
      rw [each 0 M.has_a_leg] at some_
      refine ⟨fun i hi => ?_, ?_⟩
      · have := burnt i hi
        rw [each i hi] at this
        show supply after i = s.sets - m
        omega
      · show s.hoard - m * M.Q = ((s.sets - m : Nat) : Int) * M.Q
        rw [money, ← Int.sub_mul]; congr 1; omega
    · show s.hoard - m * M.Q = (claims M ω after : Int)
      rw [g.covered ω hω, claims_congr ω g.legs legs burnt, Int.natCast_add, Int.natCast_mul]; omega
  | move after legs same =>
    refine ⟨legs, fun e => ⟨fun i hi => (same i hi).trans ((g.whole e).1 i hi), (g.whole e).2⟩, fun ω hω => ?_⟩
    show s.hoard = _
    rw [g.covered ω hω, claims_congr (m := 0) ω g.legs legs same]; simp
  | resolve x first _ _ _ => exact ⟨g.legs, nofun, fun ω _ => g.covered ω (.inl first)⟩
  | unwind first _ => exact ⟨g.legs, nofun, fun ω _ => g.covered ω (.inl first)⟩
  | redeem l r n ω there known =>
    refine ⟨fun x hx => g.legs x ?_, fun e => absurd (known.symm.trans e) nofun, fun ω' hω => ?_⟩
    · rw [there]
      rcases List.mem_append.1 hx with hx | hx
      · exact List.mem_append_left _ hx
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ hx)
    · have same : ω' = ω := by
        rcases hω with e | e
        · exact absurd (known.symm.trans e) nofun
        · exact Option.some.inj (e.symm.trans known)
      subst same
      have := g.covered ω' (.inr known)
      rw [there, claims_append] at this
      simp only [claims] at this
      show s.hoard - n.amount * M.pays.pay ω' n.leg = _
      rw [this, claims_append]; omega

theorem Runs.sound {s t : State Ω} (h : Runs R M s t) (g : Sound M s) : Sound M t := by
  induction h with
  | refl => exact g
  | step now h _ ih => exact ih (h.sound g)

/-- **The hoard is the claims**, at every outcome the market can still have: not less, so everybody is paid, and not more, so nothing is stuck. -/
theorem hoard_is_claims {s : State Ω} (h : Runs R M .empty s) (ω : Outcome Ω) (can : s.outcome = none ∨ s.outcome = some ω) :
    s.hoard = claims M ω s.notes := (h.sound empty_sound).covered ω can

/-- **A market is solvent at all outcomes at once**: any part of the notes that are out, whoever holds them, is covered; and until there is an
outcome the public count of sets is the whole account of it. -/
theorem hoard_solvent_all_outcomes {s : State Ω} (h : Runs R M .empty s) :
    (∀ ω, s.outcome = none ∨ s.outcome = some ω → ∀ l r : List Note, s.notes = l ++ r → (claims M ω l : Int) ≤ s.hoard) ∧
    (s.outcome = none → s.hoard = s.sets * M.Q) := by
  refine ⟨fun ω can l r there => ?_, fun e => ((h.sound empty_sound).whole e).2⟩
  rw [hoard_is_claims h ω can, there, claims_append]; omega

/-- **A note is redeemed whenever its owner comes**: there is no last slot, and no other owner to wait for. -/
theorem note_is_redeemed {s : State Ω} (h : Runs R M .empty s) {n : Note} (hn : n ∈ s.notes) {ω : Outcome Ω} (known : s.outcome = some ω)
    (now : Nat) : ∃ t, Step R M now s t ∧ t.hoard = s.hoard - n.amount * M.pays.pay ω n.leg ∧ 0 ≤ t.hoard ∧ t.outcome = some ω := by
  obtain ⟨l, r, there⟩ := List.append_of_mem hn
  refine ⟨_, .redeem s l r n ω there known, rfl, ?_, known⟩
  have := hoard_is_claims h ω (.inr known)
  rw [there, claims_append] at this
  simp only [claims] at this
  show 0 ≤ s.hoard - n.amount * M.pays.pay ω n.leg
  omega

/-- **Nobody's silence strands a note.** From the deadline on its owner is paid in at most two acts that anybody can make. -/
theorem every_note_has_an_exit {s : State Ω} (h : Runs R M .empty s) {n : Note} (hn : n ∈ s.notes) {now : Nat} (late : M.deadline ≤ now) :
    ∃ (ω : Outcome Ω) (t u : State Ω), (t = s ∨ Step R M now s t) ∧ Step R M now t u ∧ (s.outcome = none ∨ s.outcome = some ω) ∧
      u.hoard = s.hoard - n.amount * M.pays.pay ω n.leg := by
  cases e : s.outcome with
  | some ω =>
    obtain ⟨u, step, paid, _⟩ := note_is_redeemed h hn e now
    exact ⟨ω, s, u, .inl rfl, step, .inr rfl, paid⟩
  | none =>
    have over : Step R M now s ⟨s.notes, s.sets, s.hoard, some .failure⟩ := .unwind s e late
    obtain ⟨l, r, there⟩ := List.append_of_mem hn
    exact ⟨.failure, _, _, .inr over, .redeem _ l r n .failure there rfl, .inl rfl, rfl⟩

/-- **A whole set leaves at any time**, before the outcome, after it, or if there never is one. -/
theorem set_leaves_any_time {s : State Ω} (h : Runs R M .empty s) {m : Nat} {rest : List Note} (there : s.notes = oneOfEach M.K m ++ rest)
    (now : Nat) : Step R M now s ⟨rest, s.sets - m, s.hoard - m * M.Q, s.outcome⟩ :=
  .merge s m rest (fun n hn => (h.sound empty_sound).legs n (there ▸ List.mem_append_right _ hn)) fun i hi => by
    rw [there, supply_append, supply_oneOfEach, ite_eq_left hi]; omega

/-- **A market has one outcome.** -/
theorem outcome_unique {s t : State Ω} (h : Runs R M s t) {ω : Outcome Ω} (known : s.outcome = some ω) : t.outcome = some ω := by
  induction h with
  | refl => exact known
  | step now h _ ih =>
    refine ih ?_
    cases h with
    | resolve _ first => rw [known] at first; cases first
    | unwind first => rw [known] at first; cases first
    | _ => exact known

/-- **And it is the rule's word in time, or `failure` after it.** From the deadline on somebody can always say so. -/
theorem evidence_or_failure {now : Nat} {s : State Ω} (first : s.outcome = none) :
    (∀ t ω, Step R M now s t → t.outcome = some ω →
      (M.opens ≤ now ∧ now < M.deadline ∧ ∃ x, M.rule.Says R x ∧ ω = .valid (M.decode x)) ∨ (M.deadline ≤ now ∧ ω = .failure)) ∧
    (M.deadline ≤ now → ∃ t, Step R M now s t ∧ t.outcome = some .failure) := by
  refine ⟨fun t ω h e => ?_, fun late => ⟨_, .unwind s first late, rfl⟩⟩
  cases h with
  | resolve x _ open_ intime says => exact .inl ⟨open_, intime, x, says, (Option.some.inj e).symm⟩
  | unwind _ late => exact .inr ⟨late, (Option.some.inj e).symm⟩
  | redeem _ _ _ _ _ known => rw [known] at first; cases first
  | split => exact absurd (first.symm.trans e) nofun
  | merge => exact absurd (first.symm.trans e) nofun
  | move => exact absurd (first.symm.trans e) nofun

end

/-! ## The settlement -/

section
variable {Ω : Type} {R R' : Seen} {V : View} {M : Market Ω}

/-- What a market's outcome is by the history `V` of the chains: the number of its rule, or that nobody showed it in time. -/
def ByState (M : Market Ω) (V : View) (ω : Outcome Ω) : Prop := ω = .failure ∨ ∃ x, M.rule.eval V = some x ∧ ω = .valid (M.decode x)

theorem Step.by_state {now : Nat} {s t : State Ω} (h : Step R M now s t) (p : M.rule.Proved) (part : Part R.view V)
    (before : ∀ ω, s.outcome = some ω → ByState M V ω) : ∀ ω, t.outcome = some ω → ByState M V ω := by
  cases h with
  | resolve x _ _ _ says => exact fun ω e => .inr ⟨x, eval_mono part ((says_iff_eval p x).1 says), (Option.some.inj e).symm⟩
  | unwind => exact fun ω e => .inl (Option.some.inj e).symm
  | _ => exact before

theorem Runs.by_state {s t : State Ω} (h : Runs R M s t) (p : M.rule.Proved) (part : Part R.view V) (before : ∀ ω, s.outcome = some ω → ByState M V ω) :
    ∀ ω, t.outcome = some ω → ByState M V ω := by
  induction h with
  | refl => exact before
  | step _ h _ ih => exact ih (h.by_state p part before)

/-- **The settlement of a market without signers.** Let `V` be the history of the chains and let whoever acted know any part of it. When the market has an outcome, it is
the number that its rule makes of `V`, or `failure`; what the legs of a set are paid is what they cost; and the hoard is what the notes are paid, to the atom. -/
theorem settlement {s : State Ω} (h : Runs R M .empty s) (p : M.rule.Proved) (part : Part R.view V) {ω : Outcome Ω} (known : s.outcome = some ω) :
    ByState M V ω ∧ total M.K (M.pays.pay ω) = M.Q ∧ s.hoard = claims M ω s.notes :=
  ⟨h.by_state p part (fun _ e => nomatch e) ω known, M.pays.unity ω, hoard_is_claims h ω (.inr known)⟩

/-- **What a leg is paid is a function of the chains.** Two runs of one market by people who knew different parts of one history, each settled by evidence, pay every leg
the same. -/
theorem payout_is_of_state {s t : State Ω} (h : Runs R M .empty s) (h' : Runs R' M .empty t) (p : M.rule.Proved) (part : Part R.view V) (part' : Part R'.view V)
    {a b : Ω} (known : s.outcome = some (.valid a)) (known' : t.outcome = some (.valid b)) (i : Nat) : M.pays.pay (.valid a) i = M.pays.pay (.valid b) i := by
  obtain ⟨x, hx, ex⟩ := (settlement h p part known).1.resolve_left nofun
  obtain ⟨y, hy, ey⟩ := (settlement h' p part' known').1.resolve_left nofun
  rw [ex, ey, Option.some.inj (hx.symm.trans hy)]

/-- **Whoever knows enough of the chains settles the market**: nobody's signature is asked for, and nobody can say another number after. -/
theorem anyone_settles {K : View} {now x : Nat} {s : State Ω} (p : M.rule.Proved := M.rule.proved) (part : Part K R.view) (h : M.rule.eval K = some x) (first : s.outcome = none)
    (open_ : M.opens ≤ now) (intime : now < M.deadline) :
    Step R M now s ⟨s.notes, s.sets, s.hoard, some (.valid (M.decode x))⟩ ∧ ∀ t ω, Step R M now s t → t.outcome = some ω → ω = .valid (M.decode x) := by
  have says := (says_iff_eval p x).2 (eval_mono part h)
  refine ⟨.resolve s x first open_ intime says, fun t ω h' e => ?_⟩
  rcases (evidence_or_failure first).1 t ω h' e with ⟨_, _, y, sy, rfl⟩ | ⟨late, _⟩
  · rw [says_unique (.refl _) (.refl _) p sy says]
  · omega

/-- **Funded fail-base / pro-rata failure fallback (`0025`)**: when chain feeds do not resolve before `M.deadline`,
`Step.unwind` transitions deterministically to `Outcome.failure`, where the configured `M.fail` basis (such as `even M.Q`)
sums to `M.Q` per set and is 100% backed by `s.hoard`. -/
theorem pro_rata_failure_funded {s : State Ω} (h : Runs R M .empty s) (first : s.outcome = none) {now : Nat} (late : M.deadline ≤ now) :
    ∃ t, Step R M now s t ∧ t.outcome = some .failure ∧
      total M.K (M.pays.pay .failure) = M.Q ∧ t.hoard = claims M .failure t.notes :=
  ⟨_, .unwind s first late, rfl, M.fail.unity (), hoard_is_claims h .failure (.inl first)⟩

end

/-! ## Many markets -/

/-- One act on one market of a ledger. -/
def LedgerStep {Ω : Type} (R : Seen) (Ms : Nat → Market Ω) (s t : Nat → State Ω) : Prop :=
  ∃ (now m : Nat), Step R (Ms m) now (s m) (t m) ∧ ∀ k, k ≠ m → t k = s k

inductive LedgerRuns {Ω : Type} (R : Seen) (Ms : Nat → Market Ω) : (Nat → State Ω) → (Nat → State Ω) → Prop
  | refl (s : Nat → State Ω) : LedgerRuns R Ms s s
  | step {s t u : Nat → State Ω} (h : LedgerStep R Ms s t) (r : LedgerRuns R Ms t u) : LedgerRuns R Ms s u

/-- **Markets do not touch each other.** What a ledger does to a market is a run of that market alone, so its hoard is its own claims whatever
the others are, hold or come to. -/
theorem markets_apart {Ω : Type} {R : Seen} {Ms : Nat → Market Ω} {s t : Nat → State Ω} (h : LedgerRuns R Ms s t) (m : Nat) :
    Runs R (Ms m) (s m) (t m) := by
  induction h with
  | refl => exact .refl _
  | step h _ ih =>
    obtain ⟨now, k, step, others⟩ := h
    by_cases e : m = k
    · subst e; exact .step now step ih
    · rw [others m e] at ih; exact ih

/-! ## The legs as assets of the shielded pool -/

/-- `"DRGLEG/1"`. -/
def legTag : List UInt8 := [0x44, 0x52, 0x47, 0x4C, 0x45, 0x47, 0x2F, 0x31]

/-- The asset id a note of leg `i` has, of the market whose digest is `market`. -/
def legAsset (market : List (BitVec 64)) (i : BitVec 64) : List (BitVec 64) := hash32Lo legTag (market ++ [i])

/-- **A note is of one leg of one market**, or the two calls that name its asset collide. -/
theorem leg_asset_names_leg {m m' : List (BitVec 64)} (hm : m.length = 4) (hm' : m'.length = 4) {i i' : BitVec 64}
    (h : legAsset m i = legAsset m' i') : (m = m' ∧ i = i') ∨ TraceCollision [(legTag, m ++ [i]), (legTag, m' ++ [i'])] := by
  by_cases e : m ++ [i] = m' ++ [i']
  · have := List.append_inj e (by omega)
    exact .inl ⟨this.1, by simpa using this.2⟩
  · exact .inr (.pair (by simp [legTag, hm]) (by simp [legTag, hm']) e h)

/-! ## A batch of orders on the legs -/

section
variable {Ω : Type}

/-- The batch market of `M`'s legs: its venue makes and takes back sets at what they cost here. -/
structure Batches (M : Market Ω) where
  book : BasketMarket.Market
  legs : book.K = M.K
  max : Nat
  venue : book.facility = some ⟨(book.lot : Int) * M.Q, max⟩

/-- More sets than all the orders together could give or take. -/
def Batches.Roomy {M : Market Ω} (B : Batches M) (orders : List UnimodularOrder) (alloc : List Nat) : Prop :=
  ∀ k < B.book.K, aggAlloc B.book.K orders alloc k < B.max ∧ aggSellSupply B.book.K orders k < B.max

theorem aggAlloc_nonneg (K : Nat) (k : Nat) : ∀ (os : List UnimodularOrder) (zs : List Nat), 0 ≤ aggAlloc K os zs k
  | [], _ => by simp [aggAlloc]
  | _ :: _, [] => by simp [aggAlloc]
  | o :: os, z :: zs => by
    have := aggAlloc_nonneg K k os zs
    have := Int.mul_nonneg (Int.natCast_nonneg z) (BasketMarket.indicator_nonneg K o.basket k)
    simp only [aggAlloc]; omega

/-- **Prices are a distribution over the legs**: they are not below zero, and a lot of each costs just what a lot of sets does. So a leg's price
over that is the weight the batch gives it, and the certificate that the batch is cleared is the forecast. -/
theorem prices_are_a_distribution {M : Market Ω} (B : Batches M) (some_ : 0 < B.book.lot) {orders : List UnimodularOrder} {c : WalrasianCert}
    (v : CertValid B.book.K orders (fun _ => 0) B.book.facility c) (roomy : B.Roomy orders c.alloc) :
    (∀ k < B.book.K, 0 ≤ c.prices k) ∧ sumGoods B.book.K c.prices = (B.book.lot : Int) * M.Q := by
  refine ⟨v.pricesNonNeg, ?_⟩
  have ok := v.facilityOk
  simp only [B.venue, VenueCertOk] at ok
  obtain ⟨_, lo, hi, upper, lower⟩ := ok
  have pos : (0 : Int) < (B.book.lot : Int) * M.Q := Int.mul_pos (by omega) (by have := M.worth; omega)
  have clears := fun k hk => (v.marketClears k hk).2
  simp only [effectiveSupply] at clears
  have hK := v.posK
  have notLow : -(B.max : Int) < c.venueSets := by
    refine Classical.byContradiction fun h => ?_
    have := clears 0 hK
    have := (roomy 0 hK).2
    have := aggAlloc_nonneg B.book.K 0 orders c.alloc
    omega
  have ge := lower notLow
  refine Int.le_antisymm (upper (Classical.byContradiction fun h => ?_)) ge
  -- With as many sets made as may be, some of every leg would be left over, and no leg would cost anything.
  have free : ∀ k < B.book.K, c.prices k = 0 := fun k hk => by
    refine v.compSlack k hk ?_
    have h₁ := clears k hk
    have h₂ := (roomy k hk).1
    have h₃ : 0 ≤ aggSellSupply B.book.K orders k := aggSell_nonneg _ k orders
    omega
  rw [sumGoods_congr free, sumGoods_zero] at ge
  omega
where
  aggSell_nonneg (K k : Nat) : ∀ os : List UnimodularOrder, 0 ≤ aggSellSupply K os k
    | [] => by simp [aggSellSupply]
    | o :: os => by
      have := aggSell_nonneg K k os
      have := Int.mul_nonneg (Int.natCast_nonneg o.totalLots) (BasketMarket.indicator_nonneg K o.basket k)
      simp only [aggSellSupply]; split <;> omega

/-- **The hoard is the batch's venue.** When a batch is resolved with `y` sets a lot, what crosses its port is the money of `y` lots of sets, to
the atom, and of each leg those sets less what nobody took and no seller had back, which has no price. So a split of as many sets, or a merge, settles
it in the same transaction, and no third party puts anything in. -/
theorem batch_settles_against_hoard {M : Market Ω} (B : Batches M) (some_ : 0 < B.book.lot) {orders : List UnimodularOrder} {c : WalrasianCert}
    (v : CertValid B.book.K orders (fun _ => 0) B.book.facility c) (roomy : B.Roomy orders c.alloc) (spare : Nat → Nat) :
    BasketMarket.cross B.book c spare B.book.money = -((B.book.lot : Int) * c.venueSets * M.Q) ∧
    ∀ k < B.book.K, BasketMarket.cross B.book c spare (B.book.goods k) = (B.book.lot : Int) * c.venueSets - B.book.lot * (c.disposal k - spare k) ∧
      (0 < c.disposal k → c.prices k = 0) := by
  have price := (prices_are_a_distribution B some_ v roomy).2
  constructor
  · simp only [BasketMarket.cross, BasketMarket.Market.worth, ite_true, price]
    rw [sumGoods_congr (g := fun _ => 0) fun k hk => ite_eq_right (B.book.apart k hk), sumGoods_zero, Int.add_zero]
    congr 1
    rw [← Int.mul_assoc, Int.mul_comm c.venueSets]
  · intro k hk
    refine ⟨?_, v.compSlack k hk⟩
    simp only [BasketMarket.cross, BasketMarket.Market.worth]
    rw [ite_eq_right (B.book.apart k hk), Int.zero_add, BasketMarket.sumGoods_single hk fun j hj ne =>
      ite_eq_right fun e => ne (B.book.distinct j hj k hk e), ite_eq_left rfl, Int.mul_sub]

/-- **Nothing were worth more.** Any other fills, with any other number of sets made or taken back, are worth no more to the orders together,
less what those sets cost. -/
theorem batch_is_surplus_optimal {M : Market Ω} (B : Batches M) (some_ : 0 < B.book.lot) {orders : List UnimodularOrder} {c : WalrasianCert}
    (v : CertValid B.book.K orders (fun _ => 0) B.book.facility c) (roomy : B.Roomy orders c.alloc) (alloc : List Nat) (sets : Int)
    (feasible : FeasibleAllocs orders alloc)
    (clears : ∀ k < B.book.K, aggAlloc B.book.K orders alloc k ≤ effectiveSupply B.book.K orders (fun _ => 0) sets k) :
    totalPrimalWelfare orders alloc - sets * (B.book.lot * M.Q) ≤
      totalPrimalWelfare orders c.alloc - c.venueSets * (B.book.lot * M.Q) := by
  have price := (prices_are_a_distribution B some_ v roomy).2
  have strong := (walrasian_certificate_sound v).2.2.2
  have weak := orders_weak_duality_le B.book.K c.prices orders alloc feasible
  have pay : totalOrderPayment B.book.K c.prices orders alloc ≤
      sumGoods B.book.K fun k => c.prices k * effectiveSupply B.book.K orders (fun _ => 0) sets k := by
    rw [← innerProd_aggAlloc_eq_payments]
    exact sumGoods_le _ _ _ fun k hk => Int.mul_le_mul_of_nonneg_left (clears k hk) (v.pricesNonNeg k hk)
  have cut : ∀ y : Int, sumGoods B.book.K (fun k => c.prices k * effectiveSupply B.book.K orders (fun _ => 0) y k) =
      sumGoods B.book.K (fun k => c.prices k * aggSellSupply B.book.K orders k) + y * (B.book.lot * M.Q) := fun y => by
    rw [← price, ← sumGoods_mul_left, ← sumGoods_add]
    refine sumGoods_congr fun k _ => ?_
    simp only [effectiveSupply, Int.zero_add]
    rw [Int.mul_add, Int.mul_comm y]
  rw [cut] at pay strong
  omega

end

/-! ## Prices and beliefs -/

/-- How much weight a list of weighted outcomes has. -/
def weight {Ω : Type} : List (Ω × Nat) → Nat
  | [] => 0
  | w :: l => w.2 + weight l

/-- What leg `i` pays on them. -/
def payout {Ω : Type} {K Q : Nat} (b : Basis Ω K Q) (i : Nat) : List (Ω × Nat) → Nat
  | [] => 0
  | w :: l => w.2 * b.pay w.1 i + payout b i l

/-- Prices of the legs of a set that somebody could have who weighs the outcomes: what each pays on average. -/
def Fair {Ω : Type} {K Q : Nat} (b : Basis Ω K Q) (p : Nat → Nat) : Prop :=
  ∃ belief : List (Ω × Nat), 0 < weight belief ∧ ∀ i < K, weight belief * p i = payout b i belief

theorem payout_total {Ω : Type} {K Q : Nat} (b : Basis Ω K Q) : ∀ l : List (Ω × Nat), total K (fun i => payout b i l) = weight l * Q
  | [] => by simp [payout, weight, total_zero]
  | w :: l => by simp only [payout, weight, total_add, total_mul, b.unity, payout_total b l, Nat.add_mul]

/-- **Whatever one believes, the legs' prices add up to a set's.** -/
theorem fair_prices_add_up {Ω : Type} {K Q : Nat} {b : Basis Ω K Q} {p : Nat → Nat} (h : Fair b p) : total K p = Q := by
  obtain ⟨l, pos, h⟩ := h
  have := payout_total b l
  rw [← total_congr h, total_mul] at this
  exact Nat.eq_of_mul_eq_mul_left pos this

/-- **For cells the converse holds**: any prices that add up are a belief. -/
theorem categorical_prices_are_fair {Ω : Type} {K Q : Nat} (hQ : 0 < Q) (cell : Ω → Nat) (inside : ∀ ω, cell ω < K) (at_ : Nat → Ω)
    (there : ∀ i < K, cell (at_ i) = i) {p : Nat → Nat} (adds : total K p = Q) : Fair (categorical Q cell inside) p := by
  have w : ∀ n, weight ((List.range n).map fun i => (at_ i, p i)) = total n p := fun n => by
    have app : ∀ l m : List (Ω × Nat), weight (l ++ m) = weight l + weight m := fun l m => by
      induction l with
      | nil => simp [weight]
      | cons x l ih => simp only [List.cons_append, weight, ih]; omega
    induction n with
    | zero => rfl
    | succ n ih => rw [List.range_succ, List.map_append, app, ih]; simp [weight, total]
  have o : ∀ i n, payout (categorical Q cell inside) i ((List.range n).map fun j => (at_ j, p j)) =
      total n fun j => p j * if i = cell (at_ j) then Q else 0 := fun i n => by
    have app : ∀ l m : List (Ω × Nat), payout (categorical Q cell inside) i (l ++ m) =
        payout (categorical Q cell inside) i l + payout (categorical Q cell inside) i m := fun l m => by
      induction l with
      | nil => simp [payout]
      | cons x l ih => simp only [List.cons_append, payout, ih]; omega
    induction n with
    | zero => rfl
    | succ n ih => rw [List.range_succ, List.map_append, app, ih]; simp [payout, total, categorical]
  refine ⟨(List.range K).map fun i => (at_ i, p i), by rw [w, adds]; exact hQ, fun i hi => ?_⟩
  rw [w, o, adds, total_single hi fun j hj ne => by rw [ite_eq_right (by rw [there j hj]; exact Ne.symm ne), Nat.mul_zero],
    ite_eq_left (there i hi).symm, Nat.mul_comm]

/-- A value up to `10` in two tranches, the first of `5`. -/
def twoTranches : Basis Nat 2 10 := tranches 10 (fun i => 5 * i) (by decide) rfl fun i => by omega

/-- **Prices can add up and be nobody's belief.** The first tranche never pays over `5`. At `8` and `2` whoever sells it and buys the other gains at every
value. The market stays solvent at such prices; it is the traders who should not take them. -/
theorem tooth_a_price_no_belief_has : (8 + 2 = 10) ∧ ¬ Fair twoTranches fun i => if i = 0 then 8 else 2 := by
  refine ⟨rfl, fun ⟨l, pos, h⟩ => ?_⟩
  have le : ∀ l : List (Nat × Nat), payout twoTranches 0 l ≤ weight l * 5 := fun l => by
    induction l with
    | nil => exact Nat.zero_le _
    | cons w l ih =>
      have : twoTranches.pay w.1 0 ≤ 5 := by simp [twoTranches, tranches, Basis.ofCumulative]; omega
      have := Nat.mul_le_mul_left w.2 this
      simp only [payout, weight, Nat.add_mul]; omega
  have h₀ := h 0 (by decide)
  have := le l
  simp only [ite_true] at h₀
  omega

/-! ## Runs of a market -/

/-- A loan of `300` for sets of `100` atoms worth `price` for `50`: the lender's leg and the borrower's. The price is a
pool's, read under the ledger's own roots: the last of four. -/
def loan : Market Nat where
  K := 2
  Q := 100
  worth := by decide
  basis := termLoan 100 50 300
  fail := even 100 (by decide)
  rule := .path (MarketRule.overPool .last)
  decode := id
  opens := 1000
  deadline := 2000

/-- At `200` the lender's leg is worth `75` atoms and the borrower's `25`; at `100` the lender has all of them; with no price, each half. -/
theorem loan_table : [Outcome.valid 200, .valid 150, .valid 100, .valid 0, .failure].map (fun ω => (loan.pays.pay ω 0, loan.pays.pay ω 1)) =
    [(75, 25), (100, 0), (100, 0), (100, 0), (50, 50)] := by decide

/-- A forecast of a number up to `40`, by quadratic bumps over four cells: six legs, and at `25` three of them pay. -/
theorem forecast_table : (List.range 6).map ((spline 1000 4 10 2 (by decide) (by decide)).pay 25) = [0, 0, 125, 750, 125, 0] := by decide

/-- What the pool's price was, in units that the loan counts in: `200` at the end. -/
def loanSeen : View := fun f t => if f = MarketRule.poolFeed then [(10, 90000), (11, 210), (12, 190), (13, 200)].lookup t |>.map (fun n => n * 2 ^ 32) else none

/-- **A market from its first set to its last note.** Two sets are made, one leaves again, somebody shows the pool's price, and at it the lender and then the borrower
are paid all there is. Nobody signed the price. -/
theorem loan_run :
    let M := { loan with rule := .path { MarketRule.overPool .last with read := .whole ⟨32, 64⟩ } }
    let act := Step ⟨loanSeen⟩ M
    ∃ a b c d s, act 1 .empty a ∧ a = ⟨oneOfEach 2 2, 2, 200, none⟩ ∧
      act 2 a b ∧ b = ⟨oneOfEach 2 1, 1, 100, none⟩ ∧
      act 1500 b c ∧ c = ⟨b.notes, 1, 100, some (.valid 200)⟩ ∧
      act 9000 c d ∧ d = ⟨[⟨1, 1⟩], 1, c.hoard - 75, c.outcome⟩ ∧
      act 9001 d s ∧ s = ⟨[], 1, d.hoard - 25, d.outcome⟩ ∧
      Runs ⟨loanSeen⟩ M .empty s ∧ s.hoard = 0 ∧ s.notes = [] ∧ s.outcome = some (.valid 200) := by
  intro M act
  have a : Step ⟨loanSeen⟩ M 1 .empty _ := .split .empty 2 rfl
  have b : Step ⟨loanSeen⟩ M 2 _ _ := Step.merge (R := ⟨loanSeen⟩) (M := M) ⟨oneOfEach 2 2, 2, 200, none⟩ 1 (oneOfEach 2 1) (by unfold M; decide) (by unfold M; decide)
  have c : Step ⟨loanSeen⟩ M 1500 _ _ := .resolve ⟨oneOfEach 2 1, 1, 100, none⟩ 200 rfl (by unfold M; decide) (by unfold M; decide) (by unfold M; exact (show MarketRule.Path.eval _ _ = _ by decide +kernel))
  have d : Step ⟨loanSeen⟩ M 9000 _ _ := .redeem ⟨oneOfEach 2 1, 1, 100, some (.valid 200)⟩ [] [⟨1, 1⟩] ⟨0, 1⟩ _ rfl rfl
  have e : Step ⟨loanSeen⟩ M 9001 _ _ := .redeem ⟨[⟨1, 1⟩], 1, 25, some (.valid 200)⟩ [] [] ⟨1, 1⟩ _ rfl rfl
  exact ⟨_, _, _, _, _, a, rfl, b, rfl, c, rfl, d, rfl, e, rfl,
    .step 1 a (.step 2 b (.step 1500 c (.step 9000 d (.step 9001 e (.refl _))))), rfl, rfl, rfl⟩

#assert_std_axioms total_congr total_add total_mul total_zero total_one total_first total_split total_single total_mono total_cast total_steps
  Basis.pay_le ofWeights_none tranche_pays atoms_mono mass_pos Market.has_a_leg supply_append claims_append supply_oneOfEach claims_by_leg
  sets_are_worth claims_congr empty_sound Runs.sound Step.by_state Runs.by_state aggAlloc_nonneg payout_total
#assert_std_axioms every_basis_is_cumulative ofWeights_near loan_comes_to bumps_total spline_local settlement payout_is_of_state anyone_settles pro_rata_failure_funded Step.sound hoard_is_claims
  hoard_solvent_all_outcomes note_is_redeemed every_note_has_an_exit set_leaves_any_time outcome_unique evidence_or_failure markets_apart leg_asset_names_leg
  prices_are_a_distribution batch_settles_against_hoard batch_is_surplus_optimal fair_prices_add_up categorical_prices_are_fair
  tooth_a_price_no_belief_has loan_table forecast_table loan_run

end PanZk.Zkvm.SolanaSquared.PartitionMarket
