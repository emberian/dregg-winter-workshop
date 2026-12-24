-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Bushel.UnimodularClearing
import Dsig.Tactics.StdAxioms

/-!
# Plans that serve a demand together at the least cost

`T` periods and `B` buses, any of them. A plant is on one bus and runs at a level from `0` to `4` in each period; which level may follow which, and what a
level costs, are tables of its own. A dispatch asks for so many units at each bus in each period, and is cleared by a price for each.

* `bound_of_bellman`: a table with one inequality for each legal step bounds what any plan of a plant could cost at the prices.
* `parts_dispatch`: plans that serve the demand and are together within `epsilon` of such bounds are a dispatch (`Dispatched`): no other plans of these
  plants that serve it cost less but for `epsilon`, nobody would rather have run otherwise at the prices but for `epsilon`, and what the plants are paid together
  is what the demand is worth.
* `serves_of_words`: the demand of five buses is one word of twelve bits each, and words that add up are demands that are served.
-/

namespace PanZk.Zkvm.SolanaSquared.ShieldedDispatch

open PanZk.Bushel.UnimodularClearing (sumGoods sumGoods_congr sumGoods_add sumGoods_zero sumGoods_mul_left sumGoods_nonneg sumGoods_le)

set_option autoImplicit false

/-! ## Sums -/

theorem sumGoods_one {f : Nat → Int} {l : Nat} : ∀ {K : Nat}, l < K → (∀ k < K, k ≠ l → f k = 0) → sumGoods K f = f l
  | K + 1, hl, h => by
    simp only [sumGoods]
    by_cases e : l = K
    · subst e
      rw [sumGoods_congr (g := fun _ => 0) fun k hk => h k (by omega) (by omega), sumGoods_zero]; omega
    · rw [sumGoods_one (K := K) (by omega) fun k hk => h k (by omega), h K (by omega) (by omega)]; omega

theorem sumGoods_swap (f : Nat → Nat → Int) (m : Nat) : ∀ n : Nat,
    sumGoods n (fun i => sumGoods m (f i)) = sumGoods m fun j => sumGoods n fun i => f i j
  | 0 => by simp [sumGoods, sumGoods_zero]
  | n + 1 => by simp only [sumGoods]; rw [sumGoods_swap f m n, sumGoods_add]

theorem one_le_sum {n : Nat} {f : Nat → Int} (pos : ∀ i < n, 0 ≤ f i) {i : Nat} (hi : i < n) : f i ≤ sumGoods n f := by
  induction n with
  | zero => omega
  | succ n ih =>
    have h₁ := sumGoods_nonneg (K := n) (f := f) fun j hj => pos j (by omega)
    have h₂ := pos n (by omega)
    simp only [sumGoods]
    by_cases e : i = n
    · subst e; omega
    · have := ih (fun j hj => pos j (by omega)) (by omega); omega

theorem sum_le_const {n : Nat} {f : Nat → Int} {c : Int} (h : ∀ i < n, f i ≤ c) : sumGoods n f ≤ n * c := by
  induction n with
  | zero => simp [sumGoods]
  | succ n ih =>
    have := ih fun i hi => h i (by omega)
    have := h n (by omega)
    simp only [sumGoods, Int.natCast_add, Int.add_mul]; omega

theorem sum_const (n : Nat) (c : Int) : sumGoods n (fun _ => c) = n * c := by
  induction n with
  | zero => simp [sumGoods]
  | succ n ih => simp only [sumGoods, ih, Int.natCast_add, Int.add_mul]; omega

/-! ## Plants -/

/-- Periods, and buses in each. -/
structure Shape where
  T : Nat
  B : Nat
  deriving DecidableEq, Repr

/-- The steps to level `0` from any level: what a plant does in a period it is not there. -/
def idle : BitVec 64 := 0x108421#64

/-- Its bus, the level it comes from, and its words. Bit `5 p + n` of `on` says that level `n` may follow level `p`; of `start`, that it may in a period before
which the plant was not there. Bit `t` of `avail`: it is there in period `t`. `cost` has what each level from `1` on costs, sixteen bits each. -/
structure Plant where
  bus : Nat
  init : Nat
  on : BitVec 64
  start : BitVec 64
  avail : BitVec 64
  cost : BitVec 64

/-- The steps of period `t`. -/
def Plant.steps (v : Plant) (t : Nat) : BitVec 64 :=
  if v.avail.getLsbD t then (if t = 0 ∨ v.avail.getLsbD (t - 1) = true then v.on else v.start) else idle

def StepOk (v : Plant) (t p n : Nat) : Prop := (v.steps t).getLsbD (5 * p + n) = true

/-- What a period at level `n` costs. -/
def Plant.costOf (v : Plant) (n : Nat) : Nat := if n = 0 then 0 else v.cost.toNat / 2 ^ (16 * (n - 1)) % 2 ^ 16

theorem Plant.costOf_lt (v : Plant) (n : Nat) : v.costOf n < 2 ^ 16 := by
  unfold Plant.costOf; split
  · decide
  · exact Nat.mod_lt _ (by decide)

/-- The level before period `t`. -/
def before (v : Plant) (q : Nat → Nat) (t : Nat) : Nat := if t = 0 then v.init else q (t - 1)

/-- Every step of the plan is one the plant can make. -/
def Legal (S : Shape) (v : Plant) (q : Nat → Nat) : Prop := ∀ t < S.T, q t < 5 ∧ StepOk v t (before v q t) (q t)

def planCost (S : Shape) (v : Plant) (q : Nat → Nat) : Int := sumGoods S.T fun t => (v.costOf (q t) : Int)

/-- What a plan is paid at the prices. -/
def credit (S : Shape) (v : Plant) (price : Nat → Nat → Nat) (q : Nat → Nat) : Int := sumGoods S.T fun t => (q t : Int) * price t v.bus

/-- What a plant puts into bus `b` in period `t`. -/
def puts (v : Plant) (q : Nat → Nat) (t b : Nat) : Nat := if v.bus = b then q t else 0

/-- What the demand is worth at the prices. -/
def revenue (S : Shape) (demand price : Nat → Nat → Nat) : Int := sumGoods S.T fun t => sumGoods S.B fun b => (price t b : Int) * demand t b

theorem credit_by_bus (S : Shape) {v : Plant} (hb : v.bus < S.B) (price : Nat → Nat → Nat) (q : Nat → Nat) :
    credit S v price q = sumGoods S.T fun t => sumGoods S.B fun b => (price t b : Int) * puts v q t b := by
  refine sumGoods_congr fun t _ => ?_
  rw [sumGoods_one hb fun b _ ne => by simp [puts, Ne.symm ne]]
  simp [puts, Int.mul_comm]

theorem credit_nonneg (S : Shape) (v : Plant) (price : Nat → Nat → Nat) (q : Nat → Nat) : 0 ≤ credit S v price q :=
  sumGoods_nonneg fun _ _ => Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)

theorem revenue_mono {S : Shape} {demand p r : Nat → Nat → Nat} (h : ∀ t < S.T, ∀ b < S.B, p t b ≤ r t b) : revenue S demand p ≤ revenue S demand r :=
  sumGoods_le _ _ _ fun t ht => sumGoods_le _ _ _ fun b hb => Int.mul_le_mul_of_nonneg_right (by have := h t ht b hb; omega) (Int.natCast_nonneg _)

theorem revenue_nonneg (S : Shape) (demand price : Nat → Nat → Nat) : 0 ≤ revenue S demand price :=
  sumGoods_nonneg fun _ _ => sumGoods_nonneg fun _ _ => Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)

/-! ## A bound on every plan -/

/-- What keeps the bounds above zero, a period: four units at the highest price a cell may have. -/
def shift : Nat := 2 ^ 17

/-- The inequality of each legal step. -/
def Bellman (S : Shape) (v : Plant) (price : Nat → Nat → Nat) (dp : Nat → Nat → Nat) : Prop :=
  ∀ t < S.T, ∀ p < 5, ∀ n < 5, StepOk v t p n → dp t p + n * price t v.bus ≤ v.costOf n + shift + if t + 1 < S.T then dp (t + 1) n else 0

/-- What a plan costs over what it is paid, and over a bound `low`. -/
def regret (S : Shape) (v : Plant) (price : Nat → Nat → Nat) (low : Nat) (q : Nat → Nat) : Int :=
  planCost S v q + S.T * shift - credit S v price q - low

/-- **No plan beats the table**: every plan of the plant costs at least the first entry, less what it is paid. -/
theorem bound_of_bellman {S : Shape} {v : Plant} {price : Nat → Nat → Nat} {dp : Nat → Nat → Nat} (some_ : 0 < S.T) (hi : v.init < 5)
    (bell : Bellman S v price dp) {r : Nat → Nat} (legal : Legal S v r) : 0 ≤ regret S v price (dp 0 v.init) r := by
  have go : ∀ t ≤ S.T, (dp 0 v.init : Int) ≤ sumGoods t (fun s => (v.costOf (r s) : Int)) + t * shift - sumGoods t (fun s => (r s : Int) * price s v.bus) +
      if t < S.T then (dp t (before v r t) : Int) else 0 := by
    intro t
    induction t with
    | zero => intro _; simp [sumGoods, some_, before]
    | succ t ih =>
      intro ht
      have h := ih (by omega)
      rw [ite_eq_left (show t < S.T by omega)] at h
      obtain ⟨small, ok⟩ := legal t (by omega)
      have from_ : before v r t < 5 := by
        unfold before; split
        · exact hi
        · exact (legal (t - 1) (by omega)).1
      have b := bell t (by omega) _ from_ _ small ok
      have next : before v r (t + 1) = r t := by simp [before]
      rw [next]
      simp only [sumGoods, Int.natCast_add, Int.add_mul, Int.natCast_one, Int.one_mul]
      have cast : ((r t * price t v.bus : Nat) : Int) = (r t : Int) * price t v.bus := Int.natCast_mul _ _
      by_cases e : t + 1 < S.T
      · rw [ite_eq_left e] at b ⊢; omega
      · rw [ite_eq_right e] at b ⊢; omega
  have := go S.T (Nat.le_refl _)
  rw [ite_eq_right (Nat.lt_irrefl _)] at this
  simp only [regret, planCost, credit]; omega

/-! ## A dispatch -/

/-- The plans `q` of the plants `v` serve the demand, bus by bus and period by period. -/
def Serves (S : Shape) (n : Nat) (v : Nat → Plant) (q : Nat → Nat → Nat) (demand : Nat → Nat → Nat) : Prop :=
  ∀ t < S.T, ∀ b < S.B, sumGoods n (fun i => (puts (v i) (q i) t b : Int)) = demand t b

def allCost (S : Shape) (n : Nat) (v : Nat → Plant) (q : Nat → Nat → Nat) : Int := sumGoods n fun i => planCost S (v i) (q i)

theorem credits_are_revenue {S : Shape} {n : Nat} {v : Nat → Plant} {q : Nat → Nat → Nat} {demand : Nat → Nat → Nat} (price : Nat → Nat → Nat)
    (hb : ∀ i < n, (v i).bus < S.B) (h : Serves S n v q demand) : sumGoods n (fun i => credit S (v i) price (q i)) = revenue S demand price := by
  rw [sumGoods_congr fun i hi => credit_by_bus S (hb i hi) price (q i), sumGoods_swap]
  refine sumGoods_congr fun t ht => ?_
  rw [sumGoods_swap]
  exact sumGoods_congr fun b hb => by rw [sumGoods_mul_left, h t ht b hb]

/-- **What a dispatch is.** -/
structure Dispatched (S : Shape) (demand price : Nat → Nat → Nat) (epsilon : Nat) (n : Nat) (v : Nat → Plant) (q : Nat → Nat → Nat) : Prop where
  /-- Each plant can do its part. -/
  legal : ∀ i < n, Legal S (v i) (q i)
  /-- The demand is served exactly. -/
  serves : Serves S n v q demand
  /-- **No other plans of these plants that serve it cost less**, but for `epsilon`. -/
  cheap : ∀ r : Nat → Nat → Nat, (∀ i < n, Legal S (v i) (r i)) → Serves S n v r demand → allCost S n v q ≤ allCost S n v r + epsilon
  /-- **Nobody would rather have run otherwise** at these prices, but for `epsilon`: they are what each could have acted on alone. -/
  content : ∀ i < n, ∀ r, Legal S (v i) r →
    credit S (v i) price r - planCost S (v i) r ≤ credit S (v i) price (q i) - planCost S (v i) (q i) + epsilon
  /-- **What the providers are paid is what the demand is worth**, to the unit. -/
  conserves : sumGoods n (fun i => credit S (v i) price (q i)) = revenue S demand price

/-- What a provider's proof shows of its plant and its plan: a bound on all its plans, and how far this one is from it. -/
structure Part (S : Shape) (price : Nat → Nat → Nat) (v : Plant) (q : Nat → Nat) (low over : Nat) : Prop where
  bus : v.bus < S.B
  runs : Legal S v q
  least : ∀ r, Legal S v r → 0 ≤ regret S v price low r
  far : regret S v price low q = over

/-- **Parts that fit are a dispatch.** -/
theorem parts_dispatch {S : Shape} {demand price : Nat → Nat → Nat} {epsilon n : Nat} {v : Nat → Plant} {q : Nat → Nat → Nat} {low over : Nat → Nat}
    (parts : ∀ i < n, Part S price (v i) (q i) (low i) (over i)) (serves : Serves S n v q demand)
    (near : sumGoods n (fun i => (over i : Int)) ≤ epsilon) : Dispatched S demand price epsilon n v q := by
  have hb := fun i hi => (parts i hi).bus
  have conserves := credits_are_revenue price hb serves
  have over_sum : ∀ r : Nat → Nat → Nat, Serves S n v r demand → sumGoods n (fun i => regret S (v i) price (low i) (r i)) =
      allCost S n v r + n * (S.T * shift) - revenue S demand price - sumGoods n fun i => (low i : Int) := fun r hr => by
    rw [← credits_are_revenue price hb hr]
    have split_ : ∀ m : Nat, sumGoods m (fun i => regret S (v i) price (low i) (r i)) = sumGoods m (fun i => planCost S (v i) (r i)) +
        m * (S.T * shift) - sumGoods m (fun i => credit S (v i) price (r i)) - sumGoods m fun i => (low i : Int) := by
      intro m
      induction m with
      | zero => simp [sumGoods]
      | succ m ih =>
        simp only [regret] at ih ⊢
        simp only [sumGoods, Int.natCast_add, Int.add_mul, Int.natCast_one, Int.one_mul]; omega
    exact split_ n
  have mine : sumGoods n (fun i => regret S (v i) price (low i) (q i)) ≤ epsilon := by
    rw [sumGoods_congr fun i hi => (parts i hi).far]; exact near
  refine ⟨fun i hi => (parts i hi).runs, serves, fun r hr sr => ?_, fun i hi r hr => ?_, conserves⟩
  · have h₁ := over_sum q serves
    have h₂ := over_sum r sr
    have h₃ : 0 ≤ sumGoods n fun i => regret S (v i) price (low i) (r i) := sumGoods_nonneg fun i hi => (parts i hi).least _ (hr i hi)
    omega
  · have h₁ := one_le_sum (f := fun i => regret S (v i) price (low i) (q i)) (fun j hj => (parts j hj).least _ (parts j hj).runs) hi
    have h₂ := (parts i hi).least r hr
    simp only [regret] at h₁ h₂ mine
    omega

/-! ## Demands in words -/

/-- Words of a period: one for five buses. -/
def Shape.groups (S : Shape) : Nat := (S.B + 4) / 5

/-- What a plant puts into the buses from `5 g` on in period `t`, twelve bits a bus. -/
def lane (v : Plant) (q : Nat → Nat) (t g : Nat) : Nat := if v.bus / 5 = g then q t * 4096 ^ (v.bus % 5) else 0

/-- The demand of those buses. -/
def wanted (S : Shape) (demand : Nat → Nat → Nat) (t g : Nat) : Nat :=
  let d j := if 5 * g + j < S.B then demand t (5 * g + j) else 0
  d 0 + 4096 * d 1 + 4096 ^ 2 * d 2 + 4096 ^ 3 * d 3 + 4096 ^ 4 * d 4

theorem lane_eq (v : Plant) (q : Nat → Nat) (t g : Nat) : (lane v q t g : Int) = puts v q t (5 * g) + 4096 * puts v q t (5 * g + 1) +
    4096 ^ 2 * puts v q t (5 * g + 2) + 4096 ^ 3 * puts v q t (5 * g + 3) + 4096 ^ 4 * puts v q t (5 * g + 4) := by
  unfold lane puts
  by_cases e : v.bus / 5 = g
  · rw [ite_eq_left e]
    have hm : v.bus % 5 = 0 ∨ v.bus % 5 = 1 ∨ v.bus % 5 = 2 ∨ v.bus % 5 = 3 ∨ v.bus % 5 = 4 := by omega
    rcases hm with h | h | h | h | h
    · have hb : v.bus = 5 * g := by omega
      simp [hb]
    · have hb : v.bus = 5 * g + 1 := by omega
      simp [hb, Int.mul_comm]
    · have hb : v.bus = 5 * g + 2 := by omega
      simp [hb, Int.mul_comm]
    · have hb : v.bus = 5 * g + 3 := by omega
      simp [hb, Int.mul_comm]
    · have hb : v.bus = 5 * g + 4 := by omega
      simp [hb, Int.mul_comm]
  · have no : ∀ j < 5, v.bus ≠ 5 * g + j := fun j hj h => e (by omega)
    have h0 := no 0 (by decide)
    have h1 := no 1 (by decide)
    have h2 := no 2 (by decide)
    have h3 := no 3 (by decide)
    have h4 := no 4 (by decide)
    simp [e, h1, h2, h3, h4, show v.bus ≠ 5 * g by omega]

theorem lane_small {v : Plant} {q : Nat → Nat} {t : Nat} (h : q t < 5) (g : Nat) : lane v q t g ≤ 4 * 4096 ^ 4 := by
  unfold lane; split
  · exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by decide) (by omega))
  · exact Nat.zero_le _

/-- Providers of one dispatch. -/
def most : Nat := 1023

/-- **Words that add up are demands that are served**, by as many plants as a lane of twelve bits counts. -/
theorem serves_of_words {S : Shape} {demand : Nat → Nat → Nat} {n : Nat} {v : Nat → Plant} {q : Nat → Nat → Nat} (few : n ≤ most)
    (small : ∀ t < S.T, ∀ b < S.B, demand t b < 4096) (hb : ∀ i < n, (v i).bus < S.B) (low : ∀ i < n, ∀ t < S.T, q i t < 5)
    (adds : ∀ t < S.T, ∀ g < S.groups, sumGoods n (fun i => (lane (v i) (q i) t g : Int)) = wanted S demand t g) : Serves S n v q demand := by
  intro t ht b hB
  let c (j : Nat) : Int := sumGoods n fun i => (puts (v i) (q i) t (5 * (b / 5) + j) : Int)
  have sum : sumGoods n (fun i => (lane (v i) (q i) t (b / 5) : Int)) = c 0 + 4096 * c 1 + 4096 ^ 2 * c 2 + 4096 ^ 3 * c 3 + 4096 ^ 4 * c 4 := by
    rw [sumGoods_congr fun i _ => lane_eq (v i) (q i) t (b / 5)]
    simp only [sumGoods_add, sumGoods_mul_left, c, Nat.add_zero]
  have lo : ∀ j, 0 ≤ c j := fun j => sumGoods_nonneg fun _ _ => Int.natCast_nonneg _
  have hi : ∀ j, c j ≤ 4092 := fun j => by
    have : c j ≤ n * 4 := sum_le_const fun i hi => by have := low i hi t ht; simp only [puts]; split <;> omega
    unfold most at few; omega
  have off : ∀ j, ¬ 5 * (b / 5) + j < S.B → c j = 0 := fun j h => by
    show sumGoods n _ = 0
    rw [sumGoods_congr (g := fun _ => 0) fun i hi => by have := hb i hi; simp only [puts]; rw [ite_eq_right (by omega)]; rfl, sumGoods_zero]
  have want := adds t ht (b / 5) (by unfold Shape.groups; omega)
  rw [sum] at want
  let d (j : Nat) : Nat := if 5 * (b / 5) + j < S.B then demand t (5 * (b / 5) + j) else 0
  have w : wanted S demand t (b / 5) = d 0 + 4096 * d 1 + 4096 ^ 2 * d 2 + 4096 ^ 3 * d 3 + 4096 ^ 4 * d 4 := rfl
  have dlt : ∀ j, d j < 4096 := fun j => by
    show (if _ then _ else _) < _
    split
    · rename_i h; exact small t ht _ h
    · decide
  rw [w] at want
  have all : c 0 = d 0 ∧ c 1 = d 1 ∧ c 2 = d 2 ∧ c 3 = d 3 ∧ c 4 = d 4 := by
    have l0 := lo 0; have l1 := lo 1; have l2 := lo 2; have l3 := lo 3; have l4 := lo 4
    have h0 := hi 0; have h1 := hi 1; have h2 := hi 2; have h3 := hi 3; have h4 := hi 4
    have d0 := dlt 0; have d1 := dlt 1; have d2 := dlt 2; have d3 := dlt 3; have d4 := dlt 4
    clear w dlt off hi lo sum
    clear_value c d
    generalize c 0 = c0 at *; generalize c 1 = c1 at *; generalize c 2 = c2 at *; generalize c 3 = c3 at *; generalize c 4 = c4 at *
    generalize d 0 = e0 at *; generalize d 1 = e1 at *; generalize d 2 = e2 at *; generalize d 3 = e3 at *; generalize d 4 = e4 at *
    simp only [Nat.reducePow, Int.reducePow, Int.natCast_add, Int.natCast_mul, Int.cast_ofNat_Int] at want
    omega
  have at_ : ∀ j < 5, c j = d j := fun j hj => by
    obtain ⟨a0, a1, a2, a3, a4⟩ := all
    obtain rfl | rfl | rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
    all_goals assumption
  have := at_ (b % 5) (by omega)
  have back : 5 * (b / 5) + b % 5 = b := by omega
  simp only [c, d, back, hB, ite_true] at this
  exact this

#assert_std_axioms bound_of_bellman credits_are_revenue parts_dispatch serves_of_words

end PanZk.Zkvm.SolanaSquared.ShieldedDispatch
