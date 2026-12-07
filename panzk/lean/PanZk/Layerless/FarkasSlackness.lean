/-!
# `PanZk.Layerless.FarkasSlackness` — per-order complementary slackness for batch clearing

A batch auction clears one pair at a single certified dual price `ν` (quote per base, in integer
ticks). Liquidity is limit orders and constant-price positions: each position is a sell leg and a
buy leg at the same price. Every order is then exactly linear on its range. The clearing LP is
exact, with `ε = 0`, and needs no square roots.

An order's *margin* at `ν` is `limit − ν` for a buyer and `ν − limit` for a seller. Its conjugate
(best surplus at `ν`) is `max(0, margin) · cap`. Per-order complementary slackness at `ν` (`CS`)
has three branches:
* margin `> 0`: fill the whole capacity (sell branch, or the reverse branch for a buyer);
* margin `< 0`: fill nothing;
* margin `= 0`: the deadzone, where any fill in `[0, cap]` is allowed.

Main results:
* `welfare_le_conj`, `cs_welfare_eq_conj`, `cs_optimal`: for market-clearing fills, welfare is
  at most the summed conjugate, with equality under `CS`. So `CS` fills are welfare-optimal
  (`ε = 0` LP duality).
* `zero_gap_implies_cs`: a zero aggregate gap forces `CS` on every order's *fill*.
* `aggregate_gap_alone_permits_surplus_theft`: the aggregate certificate constrains fills, not
  payments. A solver's inserted zero-capacity order takes all price improvement, both users get
  exactly their limit, and the aggregate surplus is unchanged.
* `uniform_price_cs_best_execution`: with payments fixed at the certified uniform `ν` and `CS`,
  every order's surplus equals its conjugate, the most it could get at `ν`, and is nonnegative.
  `uniform_price_rejects_theft` shows the theft settlement fails the uniform-price check at every `ν`.
* `position_three_branch`: `CS` on a constant-price position's two legs is exactly the
  sell / deadzone / reverse case split.
-/

namespace PanZk.Layerless.Farkas

set_option autoImplicit false

inductive Side where
  | buy
  | sell
  deriving DecidableEq, Repr

structure LOrder where
  side : Side
  limit : Int
  cap : Nat
  deriving DecidableEq, Repr

/-- Margin of an order at price `ν`. -/
def margin (ν : Int) (o : LOrder) : Int :=
  match o.side with
  | .buy => o.limit - ν
  | .sell => ν - o.limit

/-- Gains-from-trade contribution of filling `x` units: a buyer values them at `limit · x`, a seller
gives up `limit · x`. -/
def value (o : LOrder) (x : Nat) : Int :=
  match o.side with
  | .buy => o.limit * x
  | .sell => -(o.limit * x)

/-- Signed base flow: `+x` for a buyer, `-x` for a seller. -/
def flow (o : LOrder) (x : Nat) : Int :=
  match o.side with
  | .buy => x
  | .sell => -(x : Int)

/-- Best surplus at `ν`: `max(0, margin) · cap`. -/
def conj (ν : Int) (o : LOrder) : Int := max 0 (margin ν o) * o.cap

/-- Per-order complementary slackness at `ν`. -/
def CS (ν : Int) (o : LOrder) (x : Nat) : Prop :=
  x ≤ o.cap ∧ (0 < margin ν o → x = o.cap) ∧ (margin ν o < 0 → x = 0)

def welfare : List (LOrder × Nat) → Int
  | [] => 0
  | (o, x) :: r => value o x + welfare r

def netFlow : List (LOrder × Nat) → Int
  | [] => 0
  | (o, x) :: r => flow o x + netFlow r

def conjSum (ν : Int) : List (LOrder × Nat) → Int
  | [] => 0
  | (o, _) :: r => conj ν o + conjSum ν r

/-- Fills within capacity that clear (base bought equals base sold). -/
def Feasible (l : List (LOrder × Nat)) : Prop := (∀ p ∈ l, p.2 ≤ p.1.cap) ∧ netFlow l = 0

theorem value_eq (ν : Int) (o : LOrder) (x : Nat) : value o x = margin ν o * x + ν * flow o x := by
  cases h : o.side
  · simp only [value, margin, flow, h]; rw [Int.sub_mul]; omega
  · simp only [value, margin, flow, h]; rw [Int.sub_mul, Int.mul_neg]; omega

theorem welfare_eq (ν : Int) : ∀ l : List (LOrder × Nat),
    welfare l = (l.map fun p => margin ν p.1 * p.2).sum + ν * netFlow l
  | [] => by simp [welfare, netFlow]
  | (o, x) :: r => by
    simp only [welfare, netFlow, List.map_cons, List.sum_cons]
    rw [value_eq ν, welfare_eq ν r, Int.mul_add]
    omega

theorem margin_mul_le_conj (ν : Int) (o : LOrder) (x : Nat) (hx : x ≤ o.cap) :
    margin ν o * x ≤ conj ν o := by
  unfold conj
  have hx' : (x : Int) ≤ o.cap := by exact_mod_cast hx
  by_cases hm : 0 ≤ margin ν o
  · rw [Int.max_eq_right hm]
    exact Int.mul_le_mul_of_nonneg_left hx' hm
  · rw [Int.max_eq_left (by omega)]
    have : margin ν o * x ≤ 0 :=
      Int.mul_nonpos_of_nonpos_of_nonneg (by omega) (Int.natCast_nonneg x)
    simpa using this

theorem cs_margin_eq_conj (ν : Int) (o : LOrder) (x : Nat) (h : CS ν o x) :
    margin ν o * x = conj ν o := by
  obtain ⟨_, hpos, hneg⟩ := h
  unfold conj
  rcases Int.lt_trichotomy (margin ν o) 0 with hm | hm | hm
  · rw [hneg hm, Int.max_eq_left (by omega)]; simp
  · rw [hm]; simp
  · rw [hpos hm, Int.max_eq_right (by omega)]

theorem marginSum_le (ν : Int) : ∀ l : List (LOrder × Nat), (∀ p ∈ l, p.2 ≤ p.1.cap) →
    (l.map fun p => margin ν p.1 * p.2).sum ≤ conjSum ν l
  | [], _ => by simp [conjSum]
  | (o, x) :: r, hcap => by
    simp only [List.map_cons, List.sum_cons, conjSum]
    have h1 := margin_mul_le_conj ν o x (hcap (o, x) List.mem_cons_self)
    have h2 := marginSum_le ν r (fun q hq => hcap q (List.mem_cons_of_mem _ hq))
    omega

/-- **Weak duality (`welfare_le_conj`).** -/
theorem welfare_le_conj (ν : Int) (l : List (LOrder × Nat)) (hf : Feasible l) :
    welfare l ≤ conjSum ν l := by
  rw [welfare_eq ν, hf.2, Int.mul_zero, Int.add_zero]
  exact marginSum_le ν l hf.1

theorem marginSum_eq_of_cs (ν : Int) : ∀ l : List (LOrder × Nat), (∀ p ∈ l, CS ν p.1 p.2) →
    (l.map fun p => margin ν p.1 * p.2).sum = conjSum ν l
  | [], _ => by simp [conjSum]
  | (o, x) :: r, hcs => by
    simp only [List.map_cons, List.sum_cons, conjSum]
    rw [cs_margin_eq_conj ν o x (hcs (o, x) List.mem_cons_self),
      marginSum_eq_of_cs ν r (fun q hq => hcs q (List.mem_cons_of_mem _ hq))]

/-- **Complementary slackness closes the gap (`cs_welfare_eq_conj`).** -/
theorem cs_welfare_eq_conj (ν : Int) (l : List (LOrder × Nat)) (hclear : netFlow l = 0)
    (hcs : ∀ p ∈ l, CS ν p.1 p.2) : welfare l = conjSum ν l := by
  rw [welfare_eq ν, hclear, Int.mul_zero, Int.add_zero]
  exact marginSum_eq_of_cs ν l hcs

theorem margin_eq_conj_cs (ν : Int) (o : LOrder) (x : Nat) (hx : x ≤ o.cap)
    (h : margin ν o * x = conj ν o) : CS ν o x := by
  unfold conj at h
  have hx' : (x : Int) ≤ o.cap := by exact_mod_cast hx
  refine ⟨hx, fun hm => ?_, fun hm => ?_⟩
  · rw [Int.max_eq_right (by omega)] at h
    have : margin ν o * (o.cap - x) = 0 := by rw [Int.mul_sub]; omega
    rcases Int.mul_eq_zero.mp this with h0 | h0
    · omega
    · omega
  · rw [Int.max_eq_left (by omega), Int.zero_mul] at h
    rcases Int.mul_eq_zero.mp h with h0 | h0
    · omega
    · exact_mod_cast h0

/-- The orders of a settlement. -/
def orders (l : List (LOrder × Nat)) : List LOrder := l.map Prod.fst

theorem conjSum_orders (ν : Int) : ∀ l l' : List (LOrder × Nat), orders l = orders l' →
    conjSum ν l = conjSum ν l'
  | [], [], _ => rfl
  | (o, _) :: r, (o', _) :: r', h => by
    simp only [orders, List.map_cons, List.cons.injEq] at h
    simp only [conjSum, h.1, conjSum_orders ν r r' h.2]
  | [], _ :: _, h => by simp [orders] at h
  | _ :: _, [], h => by simp [orders] at h

/-- **`CS` fills are welfare-optimal, `ε = 0` (`cs_optimal`).** -/
theorem cs_optimal (ν : Int) (l l' : List (LOrder × Nat)) (hsame : orders l = orders l')
    (hclear : netFlow l = 0) (hcs : ∀ p ∈ l, CS ν p.1 p.2) (hf' : Feasible l') :
    welfare l' ≤ welfare l := by
  rw [cs_welfare_eq_conj ν l hclear hcs, conjSum_orders ν l l' hsame]
  exact welfare_le_conj ν l' hf'

theorem termwise_eq_of_sum_eq (ν : Int) : ∀ l : List (LOrder × Nat), (∀ p ∈ l, p.2 ≤ p.1.cap) →
    (l.map fun p => margin ν p.1 * p.2).sum = conjSum ν l →
      ∀ p ∈ l, margin ν p.1 * p.2 = conj ν p.1
  | [], _, _, p, hp => nomatch hp
  | (o, x) :: r, hcap, hsum, p, hp => by
    simp only [List.map_cons, List.sum_cons, conjSum] at hsum
    have h1 := margin_mul_le_conj ν o x (hcap (o, x) List.mem_cons_self)
    have hcap' : ∀ q ∈ r, q.2 ≤ q.1.cap := fun q hq => hcap q (List.mem_cons_of_mem _ hq)
    have h2 := marginSum_le ν r hcap'
    rcases List.mem_cons.mp hp with rfl | hm
    · show margin ν o * x = conj ν o
      omega
    · exact termwise_eq_of_sum_eq ν r hcap' (by omega) p hm

/-- **A zero aggregate gap forces per-order `CS` on fills (`zero_gap_implies_cs`).** Every order's
realized margin equals its conjugate, which is `CS` (`margin_eq_conj_cs`). -/
theorem zero_gap_implies_cs (ν : Int) (l : List (LOrder × Nat)) (hf : Feasible l)
    (hgap : welfare l = conjSum ν l) : ∀ p ∈ l, CS ν p.1 p.2 := by
  rw [welfare_eq ν, hf.2, Int.mul_zero, Int.add_zero] at hgap
  intro p hp
  exact margin_eq_conj_cs ν p.1 p.2 (hf.1 p hp) (termwise_eq_of_sum_eq ν l hf.1 hgap p hp)

/-! ## Payments: what the aggregate certificate does not see -/

/-- A settled entry: order, fill, and cash credited to its owner (negative: paid). A solver's own
inserted order is an entry with capacity `0`. -/
structure Entry where
  o : LOrder
  x : Nat
  pay : Int
  deriving DecidableEq, Repr

/-- Owner surplus: goods valued at the limit plus cash. -/
def entrySurplus (e : Entry) : Int := value e.o e.x + e.pay

def entryWelfare (es : List Entry) : Int := (es.map fun e => value e.o e.x).sum
def entryPay (es : List Entry) : Int := (es.map Entry.pay).sum
def entryFlow (es : List Entry) : Int := (es.map fun e => flow e.o e.x).sum

/-- Uniform-price payments at `ν`: a buyer pays `ν·x`, a seller receives `ν·x`. -/
def UniformAt (ν : Int) (e : Entry) : Prop := e.pay = -(ν * flow e.o e.x)

def buyer : LOrder := ⟨.buy, 20, 1⟩
def seller : LOrder := ⟨.sell, 10, 1⟩
def solverOrder : LOrder := ⟨.buy, 0, 0⟩

def fairSettlement : List Entry := [⟨buyer, 1, -15⟩, ⟨seller, 1, 15⟩, ⟨solverOrder, 0, 0⟩]
def theftSettlement : List Entry := [⟨buyer, 1, -20⟩, ⟨seller, 1, 10⟩, ⟨solverOrder, 0, 10⟩]

/-- **The aggregate certificate permits surplus theft
(`aggregate_gap_alone_permits_surplus_theft`).** Both settlements have identical fills, clear,
balance their budgets, and reach the optimal aggregate surplus `10`. In the theft settlement the
two users get exactly their limits and the solver's zero-capacity order takes all `10`. -/
theorem aggregate_gap_alone_permits_surplus_theft :
    entryWelfare fairSettlement = entryWelfare theftSettlement ∧
      entryWelfare theftSettlement = 10 ∧
      entryFlow theftSettlement = 0 ∧ entryPay fairSettlement = 0 ∧ entryPay theftSettlement = 0 ∧
      (fairSettlement.map entrySurplus) = [5, 5, 0] ∧
      (theftSettlement.map entrySurplus) = [0, 0, 10] := by
  decide

/-- **No uniform price explains the theft (`uniform_price_rejects_theft`).** -/
theorem uniform_price_rejects_theft (ν : Int) : ¬ ∀ e ∈ theftSettlement, UniformAt ν e := by
  intro h
  have h1 := h ⟨buyer, 1, -20⟩ (by decide)
  have h2 := h ⟨seller, 1, 10⟩ (by decide)
  simp [UniformAt, flow, buyer, seller] at h1 h2
  omega

/-- **Uniform price plus `CS` is best execution for every order
(`uniform_price_cs_best_execution`).** Each order's surplus equals its conjugate at `ν`, which is
nonnegative and at least the surplus of any other fill within its capacity at the same price. -/
theorem uniform_price_cs_best_execution (ν : Int) (e : Entry) (hu : UniformAt ν e)
    (hcs : CS ν e.o e.x) :
    entrySurplus e = conj ν e.o ∧ 0 ≤ entrySurplus e ∧
      ∀ x' ≤ e.o.cap, value e.o x' - ν * flow e.o x' ≤ entrySurplus e := by
  have hs : entrySurplus e = margin ν e.o * e.x := by
    rw [entrySurplus, value_eq ν, hu]; omega
  have hc := cs_margin_eq_conj ν e.o e.x hcs
  refine ⟨hs.trans hc, ?_, fun x' hx' => ?_⟩
  · rw [hs, hc]; unfold conj
    exact Int.mul_nonneg (Int.le_max_left _ _) (Int.natCast_nonneg _)
  · rw [value_eq ν, hs, hc]
    have := margin_mul_le_conj ν e.o x' hx'
    omega

/-! ## Constant-price positions -/

/-- A constant-price position at price `p` holding `rX` base and enough quote to buy `rB` base:
a sell leg and a buy leg at the same price. -/
def positionLegs (p : Int) (rX rB : Nat) : LOrder × LOrder := (⟨.sell, p, rX⟩, ⟨.buy, p, rB⟩)

/-- **Three branches (`position_three_branch`).** `CS` on both legs at `ν` is: above the
position's price it sells all its base and buys none; below it buys its full capacity and sells
none; at the price (deadzone) any fills within capacity. -/
theorem position_three_branch (ν p : Int) (rX rB sold bought : Nat) :
    (CS ν (positionLegs p rX rB).1 sold ∧ CS ν (positionLegs p rX rB).2 bought) ↔
      (sold ≤ rX ∧ bought ≤ rB) ∧
      (p < ν → sold = rX ∧ bought = 0) ∧
      (ν < p → sold = 0 ∧ bought = rB) := by
  simp only [CS, positionLegs, margin]
  constructor
  · rintro ⟨⟨h1, h2, h3⟩, ⟨h4, h5, h6⟩⟩
    refine ⟨⟨h1, h4⟩, fun h => ⟨h2 (by omega), h6 (by omega)⟩, fun h => ⟨h3 (by omega), h5 (by omega)⟩⟩
  · rintro ⟨⟨h1, h4⟩, ha, hb⟩
    refine ⟨⟨h1, fun h => (ha (by omega)).1, fun h => (hb (by omega)).1⟩,
      ⟨h4, fun h => (hb (by omega)).2, fun h => (ha (by omega)).2⟩⟩

end PanZk.Layerless.Farkas
