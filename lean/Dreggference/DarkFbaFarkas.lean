-- SPDX-License-Identifier: Apache-2.0 OR MIT
/-!
# Real-Scale Sealed `Dark FBA` Farkas Optimality, Market Clearing & MEV Underfill Falsifier

Mechanizes uniform-price sealed frequent batch auction (`Dark FBA`) clearing with Farkas LP dual
certificates (`dreggference-darkfba/src/lib.rs`, `MAX_ORDERS = 2000`, `64`-tick `FBA1` wire book
and arbitrary-precision integer limit prices):

1. **Exact Base & Quote Conservation (`market_clears_exact`)**:
   Total filled base volume on the buy side equals total filled base volume on the sell side
   (`buyFilled = sellFilled`), and total uniform-price quote flow `∑_{buy} p* f_i - ∑_{sell} p* f_i`
   identically balances to `0` (zero token creation, zero dust leakage).
2. **Individual Rationality & Strict Price-Priority (`individual_rationality_of_farkas` &
   `strict_in_the_money_fully_filled`)**:
   No filled buyer ever pays above their limit price (`f_i > 0 → p* ≤ p_i`), no filled seller ever
   receives below their limit price (`f_i > 0 → p_i ≤ p*`), out-of-the-money orders receive `f_i = 0`,
   and every strictly in-the-money order (`p_i > p*` for buy, `p_i < p*` for sell) is **100% filled**
   (`f_i = max_qty_i`).
3. **Global Welfare Optimality via Farkas Strong Duality (`farkas_certified_global_surplus_optimal`)**:
   Proves Weak & Strong LP Duality over arbitrary `N`-order books: `Surplus(f) = ∑_i u_i * max_qty_i`,
   and for EVERY primal-feasible balanced allocation `f'`, `Surplus(f') ≤ Surplus(f)` (no strictly
   better surplus allocation exists).
4. **Adversarial MEV Falsifier (`omitting_dual_nonnegativity_allows_mev_underfill`)**:
   Constructively proves that omitting dual non-negativity (`v_i ≥ 0`) allows a malicious matcher
   to set `v_0 = -20 < 0`, underfill a strictly in-the-money buyer (`p_0 = 120 > p* = 100`, `f_0 = 0`),
   fill its own at-the-money order (`p_1 = 100`, `f_1 = 100`), and extract `2,000` units of MEV —
   whereas `ValidFarkasClearing` strictly rejects every underfilling certificate.
-/

namespace Dreggference.DarkFbaFarkas

set_option autoImplicit false

/-! ## 1. Deployed `dreggference-darkfba` Parameters & Order Book Structures -/

/-- Constants matching `dreggference-darkfba/src/lib.rs:12-16`. -/
def fbaStateSize : Nat := 77
def fbaMaxOrders : Nat := 2000
def fbaNumTicks  : Nat := 64
def fbaEmptyTick : Nat := 64

/-- Order side (`sell = 0`, `buy = 1` matching `dreggference-darkfba/src/lib.rs:40,45`). -/
inductive Side where
  | sell
  | buy
  deriving DecidableEq, Repr

def Side.toBit : Side → Nat
  | .sell => 0
  | .buy  => 1

/-- A sealed limit order `(side, limitPrice, maxQty)`. -/
structure SealedOrder where
  side : Side
  limitPrice : Int
  maxQty : Int
  deriving DecidableEq, Repr

/-- Per-order Farkas primal-dual witness `(fill, capDual u_i, floorDual v_i)`. -/
structure OrderFarkasWitness where
  fill : Int
  capDual : Int
  floorDual : Int
  deriving DecidableEq, Repr

/-- Reduced marginal surplus of `o` at uniform clearing price `pStar`:
    `p_i - p*` for a buy order, `p* - p_i` for a sell order. -/
def orderMargin (o : SealedOrder) (pStar : Int) : Int :=
  match o.side with
  | .buy  => o.limitPrice - pStar
  | .sell => pStar - o.limitPrice

/-- Declared welfare contribution of filling `f` units of order `o`:
    `+p_i * f` for a buyer, `-p_i * f` for a seller. -/
def orderSurplusTerm (o : SealedOrder) (f : Int) : Int :=
  match o.side with
  | .buy  => o.limitPrice * f
  | .sell => -(o.limitPrice * f)

/-- Signed base-token flow of filling `f` units (`+f` to buyer, `-f` from seller). -/
def orderBaseFlow (o : SealedOrder) (f : Int) : Int :=
  match o.side with
  | .buy  => f
  | .sell => -f

/-- Signed quote-token payment at uniform clearing price `pStar` (`+p* * f` paid by buyer,
    `-p* * f` received by seller). -/
def orderQuoteFlow (o : SealedOrder) (pStar f : Int) : Int :=
  match o.side with
  | .buy  => pStar * f
  | .sell => -(pStar * f)

theorem orderQuoteFlow_eq_price_mul_baseFlow (o : SealedOrder) (pStar f : Int) :
    orderQuoteFlow o pStar f = pStar * orderBaseFlow o f := by
  cases h : o.side <;> simp [orderQuoteFlow, orderBaseFlow, h, Int.mul_neg]

/-- Exact Lagrangian decomposition of an order's surplus term at uniform price `pStar`:
    `orderSurplusTerm o f = orderQuoteFlow o pStar f + orderMargin o pStar * f`. -/
theorem orderSurplusTerm_lagrangian_decomp (o : SealedOrder) (pStar f : Int) :
    orderSurplusTerm o f = orderQuoteFlow o pStar f + orderMargin o pStar * f := by
  cases h : o.side <;> simp only [orderSurplusTerm, orderQuoteFlow, orderMargin, h]
  · -- sell: -(limit * f) = -(pStar * f) + (pStar - limit) * f
    rw [Int.sub_mul]
    omega
  · -- buy: limit * f = pStar * f + (limit - pStar) * f
    rw [Int.sub_mul]
    omega

/-! ## 2. Book-Wide Aggregations & Conservation Laws -/

def buyFilled : List SealedOrder → List Int → Int
  | o :: os, f :: fs => (if o.side == .buy then f else 0) + buyFilled os fs
  | _, _ => 0

def sellFilled : List SealedOrder → List Int → Int
  | o :: os, f :: fs => (if o.side == .sell then f else 0) + sellFilled os fs
  | _, _ => 0

def netBaseFlow : List SealedOrder → List Int → Int
  | o :: os, f :: fs => orderBaseFlow o f + netBaseFlow os fs
  | _, _ => 0

def totalQuoteFlow (pStar : Int) : List SealedOrder → List Int → Int
  | o :: os, f :: fs => orderQuoteFlow o pStar f + totalQuoteFlow pStar os fs
  | _, _ => 0

def totalSurplus : List SealedOrder → List Int → Int
  | o :: os, f :: fs => orderSurplusTerm o f + totalSurplus os fs
  | _, _ => 0

def dualObjective : List SealedOrder → List OrderFarkasWitness → Int
  | o :: os, w :: ws => w.capDual * o.maxQty + dualObjective os ws
  | _, _ => 0

theorem netBaseFlow_eq_buy_sub_sell :
    ∀ (orders : List SealedOrder) (fills : List Int),
      netBaseFlow orders fills = buyFilled orders fills - sellFilled orders fills
  | [], _ => rfl
  | _ :: _, [] => rfl
  | o :: os, f :: fs => by
    simp only [netBaseFlow, buyFilled, sellFilled, netBaseFlow_eq_buy_sub_sell os fs]
    cases h : o.side <;> simp [orderBaseFlow, h] <;> omega

theorem totalQuoteFlow_eq_price_mul_netBaseFlow (pStar : Int) :
    ∀ (orders : List SealedOrder) (fills : List Int),
      totalQuoteFlow pStar orders fills = pStar * netBaseFlow orders fills
  | [], _ => by simp [totalQuoteFlow, netBaseFlow]
  | _ :: _, [] => by simp [totalQuoteFlow, netBaseFlow]
  | o :: os, f :: fs => by
    simp only [totalQuoteFlow, netBaseFlow, orderQuoteFlow_eq_price_mul_baseFlow,
      totalQuoteFlow_eq_price_mul_netBaseFlow pStar os fs, Int.mul_add]

/-! ## 3. Primal Feasibility & Farkas KKT Optimality Conditions -/

/-- Primal feasibility of an allocation `fills` for `orders`:
    box capacity bounds `0 ≤ f_i ≤ maxQty_i` for every order and exact buy/sell volume balance. -/
def OrderBoxFeasible : List SealedOrder → List Int → Prop
  | [], [] => True
  | o :: os, f :: fs => 0 ≤ f ∧ f ≤ o.maxQty ∧ OrderBoxFeasible os fs
  | _, _ => False

def PrimalFeasible (orders : List SealedOrder) (fills : List Int) : Prop :=
  OrderBoxFeasible orders fills ∧ buyFilled orders fills = sellFilled orders fills

/-- Per-order Farkas KKT certificate conditions at uniform clearing price `pStar`:
    1. Primal box bounds `0 ≤ f_i ≤ q_i`;
    2. Dual non-negativity `0 ≤ u_i` and `0 ≤ v_i`;
    3. Dual stationarity `u_i - v_i = orderMargin o pStar`;
    4. Complementary slackness `u_i * (q_i - f_i) = 0` and `v_i * f_i = 0`. -/
def ValidOrderFarkas (o : SealedOrder) (pStar : Int) (w : OrderFarkasWitness) : Prop :=
  0 ≤ w.fill ∧ w.fill ≤ o.maxQty ∧
  0 ≤ w.capDual ∧ 0 ≤ w.floorDual ∧
  w.capDual - w.floorDual = orderMargin o pStar ∧
  w.capDual * (o.maxQty - w.fill) = 0 ∧
  w.floorDual * w.fill = 0

instance (o : SealedOrder) (pStar : Int) (w : OrderFarkasWitness) :
    Decidable (ValidOrderFarkas o pStar w) := by
  unfold ValidOrderFarkas; infer_instance

def AllOrdersFarkasValid (pStar : Int) : List SealedOrder → List OrderFarkasWitness → Prop
  | [], [] => True
  | o :: os, w :: ws => ValidOrderFarkas o pStar w ∧ AllOrdersFarkasValid pStar os ws
  | _, _ => False

def decAllOrdersFarkasValid (pStar : Int) :
    (os : List SealedOrder) → (ws : List OrderFarkasWitness) → Decidable (AllOrdersFarkasValid pStar os ws)
  | [], [] => isTrue trivial
  | [], _ :: _ => isFalse False.elim
  | _ :: _, [] => isFalse False.elim
  | o :: os, w :: ws =>
    let _ := decAllOrdersFarkasValid pStar os ws
    inferInstanceAs (Decidable (ValidOrderFarkas o pStar w ∧ AllOrdersFarkasValid pStar os ws))

instance (pStar : Int) (os : List SealedOrder) (ws : List OrderFarkasWitness) :
    Decidable (AllOrdersFarkasValid pStar os ws) :=
  decAllOrdersFarkasValid pStar os ws

/-- Full `N`-order Farkas clearing certificate at uniform price `pStar`. -/
def ValidFarkasClearing (orders : List SealedOrder) (pStar : Int)
    (witnesses : List OrderFarkasWitness) : Prop :=
  let fills := witnesses.map OrderFarkasWitness.fill
  0 ≤ pStar ∧
  AllOrdersFarkasValid pStar orders witnesses ∧
  buyFilled orders fills = sellFilled orders fills

instance (orders : List SealedOrder) (pStar : Int) (witnesses : List OrderFarkasWitness) :
    Decidable (ValidFarkasClearing orders pStar witnesses) := by
  unfold ValidFarkasClearing; infer_instance

/-- **Apex Theorem 3A — Exact Base & Quote Conservation (`market_clears_exact`)**:
    Under any `ValidFarkasClearing` over `N` sealed orders:
    1. Filled buy base volume equals filled sell base volume (`buyFilled = sellFilled`);
    2. Net base flow across all participants is `0`;
    3. Total uniform-price quote-token flow `∑_{buy} p* f_i - ∑_{sell} p* f_i` is identically `0`! -/
theorem market_clears_exact (orders : List SealedOrder) (pStar : Int)
    (witnesses : List OrderFarkasWitness)
    (hValid : ValidFarkasClearing orders pStar witnesses) :
    let fills := witnesses.map OrderFarkasWitness.fill
    buyFilled orders fills = sellFilled orders fills ∧
    netBaseFlow orders fills = 0 ∧
    totalQuoteFlow pStar orders fills = 0 := by
  intro fills
  have hBal : buyFilled orders fills = sellFilled orders fills := hValid.2.2
  have hNet : netBaseFlow orders fills = 0 := by
    rw [netBaseFlow_eq_buy_sub_sell, hBal, Int.sub_self]
  have hQuote : totalQuoteFlow pStar orders fills = 0 := by
    rw [totalQuoteFlow_eq_price_mul_netBaseFlow, hNet, Int.mul_zero]
  exact ⟨hBal, hNet, hQuote⟩

/-! ## 4. Individual Rationality & Strict Price-Priority -/

/-- **Individual Rationality & Out-of-the-Money Zero Fill (`individual_rationality_of_farkas`)**:
    For every order `(o, w)` in a valid Farkas clearing:
    1. Any positively filled buyer (`0 < w.fill`, `o.side = .buy`) pays at most their limit (`pStar ≤ o.limitPrice`);
    2. Any positively filled seller (`0 < w.fill`, `o.side = .sell`) receives at least their limit (`o.limitPrice ≤ pStar`);
    3. Any strictly out-of-the-money order (`orderMargin o pStar < 0`) receives `w.fill = 0`! -/
theorem individual_rationality_of_farkas {o : SealedOrder} {pStar : Int} {w : OrderFarkasWitness}
    (h : ValidOrderFarkas o pStar w) :
    (0 < w.fill → o.side = .buy → pStar ≤ o.limitPrice) ∧
    (0 < w.fill → o.side = .sell → o.limitPrice ≤ pStar) ∧
    (orderMargin o pStar < 0 → w.fill = 0) := by
  rcases h with ⟨hF0, _, hU0, hV0, hStat, _, hCompV⟩
  have hVZ : 0 < w.fill → w.floorDual = 0 := by
    intro hPos
    rcases Int.mul_eq_zero.mp hCompV with hv | hf
    · exact hv
    · omega
  refine ⟨?_, ?_, ?_⟩
  · intro hPos hBuy
    have hv := hVZ hPos
    unfold orderMargin at hStat
    rw [hBuy, hv] at hStat
    dsimp only [] at hStat
    omega
  · intro hPos hSell
    have hv := hVZ hPos
    unfold orderMargin at hStat
    rw [hSell, hv] at hStat
    dsimp only [] at hStat
    omega
  · intro hNeg
    by_cases hPos : 0 < w.fill
    · have hv := hVZ hPos
      omega
    · omega

/-- **Apex Theorem 3B — Strict Price-Priority (`strict_in_the_money_fully_filled`)**:
    Every strictly in-the-money order (`pStar < o.limitPrice` for a buyer, or `o.limitPrice < pStar`
    for a seller) MUST be **100% filled** (`w.fill = o.maxQty`)! -/
theorem strict_in_the_money_fully_filled {o : SealedOrder} {pStar : Int} {w : OrderFarkasWitness}
    (h : ValidOrderFarkas o pStar w) :
    ((o.side = .buy ∧ pStar < o.limitPrice) → w.fill = o.maxQty) ∧
    ((o.side = .sell ∧ o.limitPrice < pStar) → w.fill = o.maxQty) := by
  rcases h with ⟨_, _, _, hV0, hStat, hCompU, _⟩
  constructor
  · rintro ⟨hBuy, hLt⟩
    unfold orderMargin at hStat
    rw [hBuy] at hStat
    dsimp only [] at hStat
    have hUPos : 0 < w.capDual := by omega
    rcases Int.mul_eq_zero.mp hCompU with hu | hq
    · omega
    · omega
  · rintro ⟨hSell, hLt⟩
    unfold orderMargin at hStat
    rw [hSell] at hStat
    dsimp only [] at hStat
    have hUPos : 0 < w.capDual := by omega
    rcases Int.mul_eq_zero.mp hCompU with hu | hq
    · omega
    · omega

/-! ## 5. Weak & Strong LP Duality: Global Welfare Optimality Over Arbitrary `N` Orders -/

/-- Per-order Weak Duality inequality: for ANY `f'` with `0 ≤ f' ≤ o.maxQty`,
    `orderMargin o pStar * f' ≤ w.capDual * o.maxQty`! -/
theorem per_order_margin_le_dual {o : SealedOrder} {pStar : Int} {w : OrderFarkasWitness}
    (h : ValidOrderFarkas o pStar w) {f' : Int} (hf0 : 0 ≤ f') (hfq : f' ≤ o.maxQty) :
    orderMargin o pStar * f' ≤ w.capDual * o.maxQty := by
  rcases h with ⟨_, _, hU0, hV0, hStat, _, _⟩
  rw [← hStat, Int.sub_mul]
  have hvf : 0 ≤ w.floorDual * f' := Int.mul_nonneg hV0 hf0
  have huf : w.capDual * f' ≤ w.capDual * o.maxQty := Int.mul_le_mul_of_nonneg_left hfq hU0
  omega

/-- Per-order Strong Duality equality: at the certified `w.fill`, complementary slackness yields
    `orderMargin o pStar * w.fill = w.capDual * o.maxQty`! -/
theorem per_order_margin_eq_dual {o : SealedOrder} {pStar : Int} {w : OrderFarkasWitness}
    (h : ValidOrderFarkas o pStar w) :
    orderMargin o pStar * w.fill = w.capDual * o.maxQty := by
  rcases h with ⟨_, _, _, _, hStat, hCompU, hCompV⟩
  rw [← hStat, Int.sub_mul, hCompV, Int.sub_zero]
  have hDiff : w.capDual * o.maxQty - w.capDual * w.fill = 0 := by
    rw [← Int.mul_sub]
    exact hCompU
  omega

/-- Book-wide Weak Duality bound over arbitrary `N` orders. -/
theorem weak_duality_sum_bound (pStar : Int) :
    ∀ (orders : List SealedOrder) (witnesses : List OrderFarkasWitness) (altFills : List Int),
      AllOrdersFarkasValid pStar orders witnesses →
      OrderBoxFeasible orders altFills →
      totalSurplus orders altFills ≤ totalQuoteFlow pStar orders altFills + dualObjective orders witnesses
  | [], [], [], _, _ => by simp [totalSurplus, totalQuoteFlow, dualObjective]
  | [], _ :: _, _, hW, _ => by cases hW
  | _ :: _, [], _, hW, _ => by cases hW
  | _ :: _, _ :: _, [], _, hF => by cases hF
  | [], _, _ :: _, _, hF => by cases hF
  | o :: os, w :: ws, f' :: fs, hW, hF => by
    rcases hW with ⟨hw, hws⟩
    rcases hF with ⟨hf0, hfq, hfs⟩
    simp only [totalSurplus, totalQuoteFlow, dualObjective]
    rw [orderSurplusTerm_lagrangian_decomp o pStar f']
    have hHead := per_order_margin_le_dual hw hf0 hfq
    have hTail := weak_duality_sum_bound pStar os ws fs hws hfs
    omega

/-- Book-wide Strong Duality identity over arbitrary `N` orders. -/
theorem strong_duality_sum_eq (pStar : Int) :
    ∀ (orders : List SealedOrder) (witnesses : List OrderFarkasWitness),
      AllOrdersFarkasValid pStar orders witnesses →
      let fills := witnesses.map OrderFarkasWitness.fill
      totalSurplus orders fills = totalQuoteFlow pStar orders fills + dualObjective orders witnesses
  | [], [], _ => rfl
  | [], _ :: _, hW => by cases hW
  | _ :: _, [], hW => by cases hW
  | o :: os, w :: ws, hW => by
    rcases hW with ⟨hw, hws⟩
    dsimp only [List.map, totalSurplus, totalQuoteFlow, dualObjective]
    rw [orderSurplusTerm_lagrangian_decomp o pStar w.fill, per_order_margin_eq_dual hw,
      strong_duality_sum_eq pStar os ws hws]
    omega

/-- **Apex Theorem 3C — Farkas Strong Duality & Global Welfare Optimality
    (`farkas_certified_global_surplus_optimal`)**:
    For ANY sealed limit-order book `orders` of arbitrary size `N`, if `ValidFarkasClearing orders pStar witnesses`
    holds with `fills = witnesses.map OrderFarkasWitness.fill`, then:
    1. `PrimalFeasible orders fills` holds;
    2. Strong Duality holds (`totalSurplus orders fills = dualObjective orders witnesses`);
    3. **Global Optimality**: For EVERY primal-feasible allocation `altFills`,
       `totalSurplus orders altFills ≤ totalSurplus orders fills`
       (no strictly higher-surplus balanced allocation exists)! -/
theorem farkas_certified_global_surplus_optimal
    (orders : List SealedOrder) (pStar : Int) (witnesses : List OrderFarkasWitness)
    (hCert : ValidFarkasClearing orders pStar witnesses) :
    let fills := witnesses.map OrderFarkasWitness.fill
    PrimalFeasible orders fills ∧
    totalSurplus orders fills = dualObjective orders witnesses ∧
    ∀ altFills : List Int,
      PrimalFeasible orders altFills →
      totalSurplus orders altFills ≤ totalSurplus orders fills := by
  intro fills
  have hCapBounds : ∀ (os : List SealedOrder) (ws : List OrderFarkasWitness),
      AllOrdersFarkasValid pStar os ws → OrderBoxFeasible os (ws.map OrderFarkasWitness.fill) := by
    intro os
    induction os with
    | nil =>
      intro ws hW; cases ws with
      | nil => trivial
      | cons _ _ => cases hW
    | cons o rest ih =>
      intro ws hW; cases ws with
      | nil => cases hW
      | cons w wrest =>
        exact ⟨hW.1.1, hW.1.2.1, ih wrest hW.2⟩
  have hPrimal : PrimalFeasible orders fills := ⟨hCapBounds orders witnesses hCert.2.1, hCert.2.2⟩
  have hQuoteZ : totalQuoteFlow pStar orders fills = 0 :=
    (market_clears_exact orders pStar witnesses hCert).2.2
  have hStrong : totalSurplus orders fills = dualObjective orders witnesses := by
    have hs := strong_duality_sum_eq pStar orders witnesses hCert.2.1
    dsimp only [] at hs
    change totalSurplus orders fills = totalQuoteFlow pStar orders fills + dualObjective orders witnesses at hs
    rw [hQuoteZ, Int.zero_add] at hs
    exact hs
  refine ⟨hPrimal, hStrong, ?_⟩
  intro altFills hAlt
  have hAltQuoteZ : totalQuoteFlow pStar orders altFills = 0 := by
    rw [totalQuoteFlow_eq_price_mul_netBaseFlow, netBaseFlow_eq_buy_sub_sell, hAlt.2,
      Int.sub_self, Int.mul_zero]
  have hWeak := weak_duality_sum_bound pStar orders witnesses altFills hCert.2.1 hAlt.1
  rw [hAltQuoteZ, Int.zero_add, ← hStrong] at hWeak
  exact hWeak

/-! ## 6. Adversarial Falsifier: Omitting Dual Non-Negativity Permits MEV Underfilling -/

/-- Buggy Farkas verifier that checks primal box bounds, market balance, stationarity
    `u_i - v_i = orderMargin o pStar`, and complementary slackness, **OMITTING `0 ≤ v_i`**! -/
def BuggyOrderWitnessNoSign (o : SealedOrder) (pStar : Int) (w : OrderFarkasWitness) : Prop :=
  0 ≤ w.fill ∧ w.fill ≤ o.maxQty ∧
  0 ≤ w.capDual ∧
  -- MISSING: `0 ≤ w.floorDual`!
  w.capDual - w.floorDual = orderMargin o pStar ∧
  w.capDual * (o.maxQty - w.fill) = 0 ∧
  w.floorDual * w.fill = 0

instance (o : SealedOrder) (pStar : Int) (w : OrderFarkasWitness) :
    Decidable (BuggyOrderWitnessNoSign o pStar w) := by
  unfold BuggyOrderWitnessNoSign; infer_instance

def BuggyClearingNoDualNonneg (orders : List SealedOrder) (pStar : Int)
    (witnesses : List OrderFarkasWitness) : Prop :=
  let fills := witnesses.map OrderFarkasWitness.fill
  0 ≤ pStar ∧
  orders.length = witnesses.length ∧
  (∀ p ∈ orders.zip witnesses, BuggyOrderWitnessNoSign p.1 pStar p.2) ∧
  buyFilled orders fills = sellFilled orders fills

instance (orders : List SealedOrder) (pStar : Int) (witnesses : List OrderFarkasWitness) :
    Decidable (BuggyClearingNoDualNonneg orders pStar witnesses) := by
  unfold BuggyClearingNoDualNonneg; infer_instance

/-- Concrete 3-order book:
    - Order 0 (Victim Buyer): `Buy` up to `100` units at limit price `120` (strictly in-the-money at `p* = 100`!)
    - Order 1 (Matcher MEV Bot): `Buy` up to `100` units at limit price `100`
    - Order 2 (Seller): `Sell` up to `100` units at limit price `90` -/
def mevExampleBook : List SealedOrder :=
  [ ⟨.buy,  120, 100⟩,
    ⟨.buy,  100, 100⟩,
    ⟨.sell,  90, 100⟩ ]

/-- Honest Farkas-optimal witness at `p* = 100`: Buyer 0 gets `100`, MEV bot gets `0`, Seller gets `100`,
    total declared surplus `= (120 - 90) * 100 = 3,000`. -/
def honestOptimalWitnesses : List OrderFarkasWitness :=
  [ ⟨100, 20, 0⟩,
    ⟨0,    0, 0⟩,
    ⟨100, 10, 0⟩ ]

/-- Malicious MEV witness at `p* = 100` exploiting negative `floorDual = -20 < 0` on Order 0:
    underfills strictly in-the-money Buyer 0 (`fill = 0 < 100`), fills MEV Bot (`fill = 100`),
    extracting `(120 - 100) * 100 = 2,000` of resale MEV and slashing social surplus from `3,000` to `1,000`! -/
def mevUnderfillWitnesses : List OrderFarkasWitness :=
  [ ⟨0,    0, -20⟩,
    ⟨100,  0,   0⟩,
    ⟨100, 10,   0⟩ ]

/-- **Apex Theorem 3D — Adversarial Falsifier (`omitting_dual_nonnegativity_allows_mev_underfill`)**:
    1. `honestOptimalWitnesses` passes `ValidFarkasClearing` with surplus `3,000`;
    2. `mevUnderfillWitnesses` **PASSES** `BuggyClearingNoDualNonneg` while leaving strictly
       in-the-money Buyer 0 (`120 > 100`) at `fill = 0` and degrading surplus to `1,000 < 3,000`;
    3. `ValidFarkasClearing` **REJECTS** every witness vector at `p* = 100` that underfills Buyer 0
       (`w0.fill < 100`)! -/
theorem omitting_dual_nonnegativity_allows_mev_underfill :
    ValidFarkasClearing mevExampleBook 100 honestOptimalWitnesses ∧
    BuggyClearingNoDualNonneg mevExampleBook 100 mevUnderfillWitnesses ∧
    totalSurplus mevExampleBook (mevUnderfillWitnesses.map OrderFarkasWitness.fill) = 1000 ∧
    totalSurplus mevExampleBook (honestOptimalWitnesses.map OrderFarkasWitness.fill) = 3000 ∧
    (∀ ws : List OrderFarkasWitness,
      ValidFarkasClearing mevExampleBook 100 ws →
      ∀ w0 ∈ ws.head?, w0.fill = 100) := by
  refine ⟨by decide, by decide, by decide, by decide, ?_⟩
  intro ws hValid w0 hw0
  cases ws with
  | nil => cases hw0
  | cons hd tl =>
    simp only [List.head?, Option.mem_def, Option.some.injEq] at hw0
    subst hw0
    have hOrder0 : ValidOrderFarkas ⟨.buy, 120, 100⟩ 100 hd := hValid.2.1.1
    exact (strict_in_the_money_fully_filled hOrder0).1 ⟨rfl, by decide⟩

/-- info: 'Dreggference.DarkFbaFarkas.market_clears_exact' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms market_clears_exact

/-- info: 'Dreggference.DarkFbaFarkas.individual_rationality_of_farkas' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms individual_rationality_of_farkas

/-- info: 'Dreggference.DarkFbaFarkas.strict_in_the_money_fully_filled' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms strict_in_the_money_fully_filled

/-- info: 'Dreggference.DarkFbaFarkas.farkas_certified_global_surplus_optimal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms farkas_certified_global_surplus_optimal

/-- info: 'Dreggference.DarkFbaFarkas.omitting_dual_nonnegativity_allows_mev_underfill' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms omitting_dual_nonnegativity_allows_mev_underfill

end Dreggference.DarkFbaFarkas
