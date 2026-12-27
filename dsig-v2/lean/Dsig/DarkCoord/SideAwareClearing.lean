-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Piop.Core
import Dsig.Tooth
import Dsig.Tactics.StdAxioms

/-! # `Dsig.DarkCoord.SideAwareClearing` — every crossing unit at the price trades

The clamp of `crates/dsig-dark-coord/src/side_aware_clear.rs`. A seller of `q` units at limit `L`
is a holder of `q` units who bids `L` to keep them, so every order ends up holding some units `x`:
a buyer has bought `x`, a seller has sold `q - x`. At price `p` the bids above `p` are served, and
the bids at `p` are served from what is left: the buyers' in slot order, then the sellers' in
reverse slot order (`bids`). `R_k` is what is left before place `k` (`sideResiduals`), and place `k`
is served `max(R_k, 0) - max(R_{k+1}, 0)` (`falls`).

* `sideAware_exact_conservation`: at an equilibrium price no unit is lost.
* `sideAware_maximal_crossing_volume`: the volume is the shorter of the two curves, and the shorter
  side fills completely.
* `sideAware_slot_priority`: on either side, no order at the price is served after one left short.
* `least_price_is_equilibrium`: the least price at which the bids above it are covered is one.
* `fill_equations_unique`: the equations that the fill certificate combines have one solution, the
  clamp's fills.
* `nonzero_linear_comb_roots_bound`: a false equation survives at most `(Q - 1)^m` of the
  `(Q - 1)^(m+1)` nonzero weight vectors.
-/

namespace Dsig.DarkCoord.SideAwareClearing

set_option autoImplicit false

/-! ## 1. Orders, the residual sequence and the fills -/

/-- `qty` units at limit `limit`, to sell or to buy. -/
structure SideOrder where
  limit : Nat
  qty : Nat
  sell : Bool
deriving Repr, DecidableEq, Inhabited

/-- Units bid strictly above `p`. -/
def strictUnits (p : Nat) (o : SideOrder) : Nat := if p < o.limit then o.qty else 0
/-- Units bid at `p`. -/
def atUnits (p : Nat) (o : SideOrder) : Nat := if o.limit = p then o.qty else 0
/-- Units a seller bids at `p` for its own units. -/
def atSell (p : Nat) (o : SideOrder) : Nat := if o.sell then atUnits p o else 0
/-- Units a buyer bids at `p`. -/
def atBuy (p : Nat) (o : SideOrder) : Nat := atUnits p o - atSell p o
/-- Units the order puts up for sale. -/
def supplyUnits (o : SideOrder) : Nat := if o.sell then o.qty else 0

def total (f : SideOrder → Nat) (os : List SideOrder) : Nat := (os.map f).sum

/-- What the bids above `p` leave of the units for sale, `added` of them the venue's. -/
def leftAt (added : Int) (os : List SideOrder) (p : Nat) : Int :=
  added + total supplyUnits os - total (strictUnits p) os

/-- The bids at `p` in the order they are served. -/
def bids (os : List SideOrder) (p : Nat) : List Nat := os.map (atBuy p) ++ (os.map (atSell p)).reverse

/-- `r`, then what is left after each bid. -/
def residuals (r : Int) : List Nat → List Int
  | [] => [r]
  | y :: ys => r :: residuals (r - y) ys

/-- `R_0, …, R_{2M}`. -/
def sideResiduals (added : Int) (os : List SideOrder) (p : Nat) : List Int :=
  residuals (leftAt added os p) (bids os p)

def clampSeq (rs : List Int) : List Nat := rs.map (fun r => r.toNat)

/-- Consecutive differences. -/
def falls : List Nat → List Nat
  | a :: b :: rest => (a - b) :: falls (b :: rest)
  | _ => []

/-- The units served at each of the `2M` places. -/
def served (added : Int) (os : List SideOrder) (p : Nat) : List Nat :=
  falls (clampSeq (sideResiduals added os p))

/-- The units order `o` ends up holding. -/
def heldAt (added : Int) (os : List SideOrder) (p o : Nat) : Nat :=
  strictUnits p (os.getD o default) + (served added os p).getD o 0
    + (served added os p).getD (2 * os.length - 1 - o) 0

def sideAwareFill (added : Int) (os : List SideOrder) (p : Nat) : List Nat :=
  (List.range os.length).map (heldAt added os p)

/-- Units bought, less units sold. -/
def netTrade (added : Int) (os : List SideOrder) (p o : Nat) : Int :=
  heldAt added os p o - supplyUnits (os.getD o default)

def bought (added : Int) (os : List SideOrder) (p o : Nat) : Nat :=
  if (os.getD o default).sell then 0 else heldAt added os p o

def sold (added : Int) (os : List SideOrder) (p o : Nat) : Nat :=
  if (os.getD o default).sell then (os.getD o default).qty - heldAt added os p o else 0

/-- `B(≥ p)`, the units buyers bid at `p` or above. -/
def buyDemand (os : List SideOrder) (p : Nat) : Nat :=
  total (fun o => if !o.sell && decide (p ≤ o.limit) then o.qty else 0) os
/-- `A(≤ p)`, the units sellers ask at most `p` for. -/
def sellSupply (os : List SideOrder) (p : Nat) : Nat :=
  total (fun o => if o.sell && decide (o.limit ≤ p) then o.qty else 0) os

/-! ## 2. The residual sequence -/

/-- **Telescoped clamp.** What a place is served is the lesser of its bid and what is left. -/
theorem telescoped_clamp_eq_min_max (R y : Int) (hy : 0 ≤ y) :
    max R 0 - max (R - y) 0 = min (max R 0) y := by omega

theorem residuals_length (r : Int) (ys : List Nat) : (residuals r ys).length = ys.length + 1 := by
  induction ys generalizing r with
  | nil => rfl
  | cons y ys ih => simp [residuals, ih]

theorem residuals_getD (ys : List Nat) : ∀ (r : Int) (k : Nat), k ≤ ys.length →
    (residuals r ys).getD k 0 = r - ((ys.take k).sum : Nat) := by
  induction ys with
  | nil =>
    intro r k hk
    have : k = 0 := by simpa using hk
    subst this; simp [residuals]
  | cons y ys ih =>
    intro r k hk
    cases k with
    | zero => simp [residuals]
    | succ k =>
      have := ih (r - y) k (by simpa using hk)
      simp only [residuals, List.getD_cons_succ, List.take_succ_cons, List.sum_cons]
      omega

theorem bids_length (os : List SideOrder) (p : Nat) : (bids os p).length = 2 * os.length := by
  simp [bids]; omega

theorem sideResiduals_length (added : Int) (os : List SideOrder) (p : Nat) :
    (sideResiduals added os p).length = 2 * os.length + 1 := by
  simp [sideResiduals, residuals_length, bids_length]

theorem sum_take_succ (ys : List Nat) (k : Nat) :
    (ys.take (k + 1)).sum = (ys.take k).sum + ys.getD k 0 := by
  induction ys generalizing k with
  | nil => simp
  | cons y ys ih =>
    cases k with
    | zero => simp
    | succ k => simp only [List.take_succ_cons, List.sum_cons, ih k, List.getD_cons_succ]; omega

/-- Place `k` starts with what the bids before it left. -/
def R (added : Int) (os : List SideOrder) (p k : Nat) : Int :=
  leftAt added os p - ((bids os p).take k).sum

theorem sideResiduals_getD (added : Int) (os : List SideOrder) (p k : Nat) (hk : k ≤ 2 * os.length) :
    (sideResiduals added os p).getD k 0 = R added os p k :=
  residuals_getD _ _ _ (by rw [bids_length]; exact hk)

theorem R_succ (added : Int) (os : List SideOrder) (p k : Nat) :
    R added os p (k + 1) = R added os p k - (bids os p).getD k 0 := by
  unfold R; rw [sum_take_succ]; omega

theorem R_antitone (added : Int) (os : List SideOrder) (p : Nat) {j k : Nat} (h : j ≤ k) :
    R added os p k ≤ R added os p j := by
  induction h with
  | refl => exact Int.le_refl _
  | step _ ih => rw [Nat.succ_eq_add_one, R_succ]; omega

/-- **What is left only falls**: `R_{k+1} ≤ R_k`. -/
theorem sideResiduals_nonincreasing (added : Int) (os : List SideOrder) (p k : Nat)
    (hk : k < 2 * os.length) :
    (sideResiduals added os p).getD (k + 1) 0 ≤ (sideResiduals added os p).getD k 0 := by
  rw [sideResiduals_getD _ _ _ _ (by omega), sideResiduals_getD _ _ _ _ (by omega)]
  exact R_antitone _ _ _ (Nat.le_succ k)

theorem falls_getD (ms : List Nat) : ∀ k, k + 1 < ms.length →
    (falls ms).getD k 0 = ms.getD k 0 - ms.getD (k + 1) 0 := by
  induction ms with
  | nil => intro k hk; simp at hk
  | cons a rest ih =>
    intro k hk
    cases rest with
    | nil => simp at hk
    | cons b rest =>
      cases k with
      | zero => simp [falls]
      | succ k =>
        have := ih k (by simpa using hk)
        simp only [falls, List.getD_cons_succ] at this ⊢
        exact this

theorem clampSeq_getD (rs : List Int) (k : Nat) : (clampSeq rs).getD k 0 = (rs.getD k 0).toNat := by
  simp only [clampSeq, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases rs[k]? <;> rfl

theorem served_getD (added : Int) (os : List SideOrder) (p k : Nat) (hk : k < 2 * os.length) :
    (served added os p).getD k 0 = (R added os p k).toNat - (R added os p (k + 1)).toNat := by
  unfold served
  rw [falls_getD _ k (by simp only [clampSeq, List.length_map, sideResiduals_length]; omega),
    clampSeq_getD, clampSeq_getD, sideResiduals_getD _ _ _ _ (by omega),
    sideResiduals_getD _ _ _ _ (by omega)]

/-! ## 3. Sums over the slots -/

def sumTo (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => sumTo f n + f n

theorem sum_range_map (f : Nat → Nat) (n : Nat) : ((List.range n).map f).sum = sumTo f n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.range_succ, ih, sumTo]

theorem sumTo_congr {f g : Nat → Nat} {n : Nat} (h : ∀ k, k < n → f k = g k) :
    sumTo f n = sumTo g n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumTo, ih (fun k hk => h k (by omega)), h n (by omega)]

theorem sumTo_add (f g : Nat → Nat) (n : Nat) :
    sumTo (fun k => f k + g k) n = sumTo f n + sumTo g n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumTo, ih]; omega

theorem sumTo_split (f : Nat → Nat) (m n : Nat) :
    sumTo f (m + n) = sumTo f m + sumTo (fun k => f (m + k)) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.add_succ]; simp only [sumTo, ih]; omega

theorem sumTo_reverse (n : Nat) : ∀ f : Nat → Nat, sumTo (fun k => f (n - 1 - k)) n = sumTo f n := by
  induction n with
  | zero => intro f; rfl
  | succ n ih =>
    intro f
    have hs := sumTo_split f 1 n
    have hr := ih (fun k => f (1 + k))
    have hc : sumTo (fun k => f (n + 1 - 1 - k)) n = sumTo (fun k => f (1 + (n - 1 - k))) n :=
      sumTo_congr fun k hk => congrArg f (by omega)
    simp only [sumTo] at hs ⊢
    rw [hc, hr]
    rw [Nat.add_comm 1 n] at hs
    simp only [sumTo] at hs
    simp only [Nat.add_sub_cancel, Nat.sub_self]
    omega

theorem total_eq_sumTo (f : SideOrder → Nat) (os : List SideOrder) :
    total f os = sumTo (fun o => f (os.getD o default)) os.length := by
  rw [← sum_range_map]
  unfold total
  congr 1
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    have : i < os.length := by simpa using h1
    simp [List.getD_eq_getElem?_getD, this]

/-- The served units add up to the fall of the clamped residual. -/
theorem sumTo_served (added : Int) (os : List SideOrder) (p m : Nat) :
    ∀ n, m + n ≤ 2 * os.length →
      sumTo (fun k => (served added os p).getD (m + k) 0) n
        = (R added os p m).toNat - (R added os p (m + n)).toNat := by
  intro n
  induction n with
  | zero => intro _; simp [sumTo]
  | succ n ih =>
    intro h
    have h1 := R_antitone added os p (Nat.le_add_right m n)
    have h2 := R_antitone added os p (Nat.le_succ (m + n))
    simp only [sumTo]
    rw [ih (by omega), served_getD _ _ _ _ (by omega)]
    simp only [Nat.succ_eq_add_one, Nat.add_assoc] at h2 ⊢
    omega

/-! ## 4. The two halves of the sequence -/

theorem atBuy_add_atSell (p : Nat) (o : SideOrder) : atBuy p o + atSell p o = atUnits p o := by
  unfold atBuy atSell; split <;> omega

theorem bids_buy (os : List SideOrder) (p o : Nat) (h : o < os.length) :
    (bids os p).getD o 0 = atBuy p (os.getD o default) := by
  simp [bids, List.getD_eq_getElem?_getD, List.getElem?_append, h]

theorem bids_sell (os : List SideOrder) (p o : Nat) (h : o < os.length) :
    (bids os p).getD (2 * os.length - 1 - o) 0 = atSell p (os.getD o default) := by
  have h1 : ¬ 2 * os.length - 1 - o < os.length := by omega
  have h2 : 2 * os.length - 1 - o - os.length < os.length := by omega
  have h3 : os.length - 1 - (2 * os.length - 1 - o - os.length) = o := by omega
  simp [bids, List.getD_eq_getElem?_getD, List.getElem?_append, h1, h2, h3, h]

theorem R_zero (added : Int) (os : List SideOrder) (p : Nat) : R added os p 0 = leftAt added os p := by
  simp [R]

theorem R_mid (added : Int) (os : List SideOrder) (p : Nat) :
    R added os p os.length = leftAt added os p - total (atBuy p) os := by
  have : (bids os p).take os.length = os.map (atBuy p) := by
    unfold bids
    rw [List.take_append_of_le_length (by simp)]
    exact List.take_of_length_le (by simp)
  rw [R, this, total]

theorem R_end (added : Int) (os : List SideOrder) (p : Nat) :
    R added os p (2 * os.length) = leftAt added os p - total (atUnits p) os := by
  have h1 : (bids os p).take (2 * os.length) = bids os p :=
    List.take_of_length_le (by rw [bids_length]; exact Nat.le_refl _)
  have h2 : (bids os p).sum = total (atUnits p) os := by
    clear h1
    simp only [bids, List.sum_append, List.sum_reverse, total]
    induction os with
    | nil => rfl
    | cons o os ih =>
      have := atBuy_add_atSell p o
      simp only [List.map_cons, List.sum_cons] at ih ⊢
      omega
  rw [R, h1, h2]

/-- `S - D(> p) = A(≤ p) - B(> p)`. -/
theorem supply_split (os : List SideOrder) (p : Nat) :
    total supplyUnits os + buyDemand os (p + 1) = sellSupply os p + total (strictUnits p) os := by
  unfold buyDemand sellSupply total
  induction os with
  | nil => rfl
  | cons o os ih =>
    have : supplyUnits o + (if !o.sell && decide (p + 1 ≤ o.limit) then o.qty else 0)
        = (if o.sell && decide (o.limit ≤ p) then o.qty else 0) + strictUnits p o := by
      unfold supplyUnits strictUnits
      cases o.sell <;> by_cases h : p < o.limit <;>
        simp [h, Nat.not_le.mpr, Nat.not_lt.mp, Nat.succ_le_iff] <;> omega
    simp only [List.map_cons, List.sum_cons] at ih ⊢
    omega

/-- `B(≥ p) = B(> p) + B(= p)`. -/
theorem buyDemand_split (os : List SideOrder) (p : Nat) :
    buyDemand os p = buyDemand os (p + 1) + total (atBuy p) os := by
  unfold buyDemand total
  induction os with
  | nil => rfl
  | cons o os ih =>
    have : (if !o.sell && decide (p ≤ o.limit) then o.qty else 0)
        = (if !o.sell && decide (p + 1 ≤ o.limit) then o.qty else 0) + atBuy p o := by
      unfold atBuy atSell atUnits
      cases o.sell
      · by_cases h : p ≤ o.limit <;> by_cases h' : p + 1 ≤ o.limit <;> by_cases h'' : o.limit = p <;>
          simp [h, h', h''] <;> omega
      · by_cases h'' : o.limit = p <;> simp [h'']
    simp only [List.map_cons, List.sum_cons] at ih ⊢
    omega

theorem leftAt_eq (added : Int) (os : List SideOrder) (p : Nat) :
    leftAt added os p = added + sellSupply os p - buyDemand os (p + 1) := by
  have := supply_split os p
  unfold leftAt; omega

theorem R_mid_eq (added : Int) (os : List SideOrder) (p : Nat) :
    R added os p os.length = added + sellSupply os p - buyDemand os p := by
  have := buyDemand_split os p
  rw [R_mid, leftAt_eq]; omega

theorem served_eq_zero_of_bid (added : Int) (os : List SideOrder) (p k : Nat) (hk : k < 2 * os.length)
    (h : (bids os p).getD k 0 = 0) : (served added os p).getD k 0 = 0 := by
  rw [served_getD _ _ _ _ hk, R_succ, h]; simp

theorem served_buy_of_sell (added : Int) (os : List SideOrder) (p o : Nat) (h : o < os.length)
    (hs : (os.getD o default).sell = true) : (served added os p).getD o 0 = 0 := by
  apply served_eq_zero_of_bid _ _ _ _ (by omega)
  rw [bids_buy _ _ _ h]; unfold atBuy atSell; rw [hs]; simp

theorem served_sell_of_buy (added : Int) (os : List SideOrder) (p o : Nat) (h : o < os.length)
    (hs : (os.getD o default).sell = false) :
    (served added os p).getD (2 * os.length - 1 - o) 0 = 0 := by
  apply served_eq_zero_of_bid _ _ _ _ (by omega)
  rw [bids_sell _ _ _ h]; unfold atSell; rw [hs]; simp

theorem heldAt_buy (added : Int) (os : List SideOrder) (p o : Nat) (h : o < os.length)
    (hs : (os.getD o default).sell = false) :
    heldAt added os p o = strictUnits p (os.getD o default) + (served added os p).getD o 0 := by
  unfold heldAt; rw [served_sell_of_buy added os p o h hs]; omega

theorem heldAt_sell (added : Int) (os : List SideOrder) (p o : Nat) (h : o < os.length)
    (hs : (os.getD o default).sell = true) :
    heldAt added os p o = strictUnits p (os.getD o default)
      + (served added os p).getD (2 * os.length - 1 - o) 0 := by
  unfold heldAt; rw [served_buy_of_sell added os p o h hs]; omega

/-- No order holds more than its quantity. -/
theorem heldAt_le (added : Int) (os : List SideOrder) (p o : Nat) (h : o < os.length) :
    heldAt added os p o ≤ (os.getD o default).qty := by
  have place : ∀ k, k < 2 * os.length → (served added os p).getD k 0 ≤ (bids os p).getD k 0 := by
    intro k hk
    rw [served_getD _ _ _ _ hk, R_succ]; omega
  have hu : strictUnits p (os.getD o default) + atUnits p (os.getD o default)
      ≤ (os.getD o default).qty := by
    unfold strictUnits atUnits; split <;> split <;> omega
  have hsum := atBuy_add_atSell p (os.getD o default)
  cases hs : (os.getD o default).sell
  · rw [heldAt_buy _ _ _ _ h hs]
    have := place o (by omega)
    rw [bids_buy _ _ _ h] at this; omega
  · rw [heldAt_sell _ _ _ _ h hs]
    have := place (2 * os.length - 1 - o) (by omega)
    rw [bids_sell _ _ _ h] at this; omega

/-! ## 5. Conservation, volume and priority -/

theorem fill_sum (added : Int) (os : List SideOrder) (p : Nat) (h0 : 0 ≤ leftAt added os p) :
    ((sideAwareFill added os p).sum : Int) + (R added os p (2 * os.length)).toNat
      = total supplyUnits os + added := by
  have hsum : (sideAwareFill added os p).sum = total (strictUnits p) os
      + (sumTo (fun k => (served added os p).getD (0 + k) 0) os.length
        + sumTo (fun k => (served added os p).getD (os.length + k) 0) os.length) := by
    unfold sideAwareFill
    rw [sum_range_map, total_eq_sumTo,
      ← sumTo_reverse os.length (fun k => (served added os p).getD (os.length + k) 0),
      ← sumTo_add, ← sumTo_add]
    apply sumTo_congr
    intro o ho
    have e : os.length + (os.length - 1 - o) = 2 * os.length - 1 - o := by omega
    unfold heldAt
    simp only [Nat.zero_add, e]
    omega
  rw [sumTo_served _ _ _ _ _ (by omega), sumTo_served _ _ _ _ _ (by omega), Nat.zero_add,
    ← Nat.two_mul] at hsum
  have h1 := R_antitone added os p (Nat.zero_le os.length)
  have h2 := R_antitone added os p (show os.length ≤ 2 * os.length by omega)
  rw [R_zero] at hsum h1
  have hl : leftAt added os p = added + total supplyUnits os - total (strictUnits p) os := rfl
  omega

/-- **Conservation.** If the bids above `p` are covered (`0 ≤ R_0`) and the bids at `p` or above
take everything (`R_{2M} ≤ 0`), the orders together hold exactly the units for sale. -/
theorem sideAware_exact_conservation (added : Int) (os : List SideOrder) (p : Nat)
    (h0 : 0 ≤ (sideResiduals added os p).getD 0 0)
    (hend : (sideResiduals added os p).getD (2 * os.length) 0 ≤ 0) :
    ((sideAwareFill added os p).sum : Int) = total supplyUnits os + added := by
  rw [sideResiduals_getD _ _ _ _ (by omega), R_zero] at h0
  rw [sideResiduals_getD _ _ _ _ (Nat.le_refl _)] at hend
  have := fill_sum added os p h0
  omega

theorem bought_add_kept (added : Int) (os : List SideOrder) (p : Nat) :
    (sideAwareFill added os p).sum + sumTo (sold added os p) os.length
      = sumTo (bought added os p) os.length + total supplyUnits os := by
  unfold sideAwareFill
  rw [sum_range_map, total_eq_sumTo, ← sumTo_add, ← sumTo_add]
  apply sumTo_congr
  intro o ho
  have := heldAt_le added os p o ho
  unfold bought sold supplyUnits
  generalize os.getD o default = x at this ⊢
  cases x.sell <;> simp only [Bool.false_eq_true, ite_true, ite_false] <;> omega

/-- **Conservation, side by side**: what is bought is what is sold and what the venue adds. -/
theorem sideAware_bought_eq_sold (added : Int) (os : List SideOrder) (p : Nat)
    (h0 : 0 ≤ (sideResiduals added os p).getD 0 0)
    (hend : (sideResiduals added os p).getD (2 * os.length) 0 ≤ 0) :
    (sumTo (bought added os p) os.length : Int) = sumTo (sold added os p) os.length + added := by
  have h1 := sideAware_exact_conservation added os p h0 hend
  have h2 := bought_add_kept added os p
  omega

/-- **Maximal volume.** When the bids above `p` are covered, the buyers buy the lesser of the
demand at `p` and the units for sale at `p`. If the demand is the lesser, every buyer at `p` or
above fills completely; if the supply is, every seller at `p` or below sells everything. -/
theorem sideAware_maximal_crossing_volume (added : Int) (os : List SideOrder) (p : Nat)
    (h0 : 0 ≤ (sideResiduals added os p).getD 0 0) :
    (sumTo (bought added os p) os.length : Int) = min (buyDemand os p : Int) (sellSupply os p + added)
    ∧ ((buyDemand os p : Int) ≤ sellSupply os p + added →
        ∀ o, o < os.length → (os.getD o default).sell = false → p ≤ (os.getD o default).limit →
          bought added os p o = (os.getD o default).qty)
    ∧ ((sellSupply os p : Int) + added ≤ buyDemand os p →
        ∀ o, o < os.length → (os.getD o default).sell = true → (os.getD o default).limit ≤ p →
          sold added os p o = (os.getD o default).qty) := by
  rw [sideResiduals_getD _ _ _ _ (by omega), R_zero] at h0
  have hmid := R_mid_eq added os p
  have hleft := leftAt_eq added os p
  refine ⟨?_, ?_, ?_⟩
  · have hsum : sumTo (bought added os p) os.length = buyDemand os (p + 1)
        + sumTo (fun k => (served added os p).getD (0 + k) 0) os.length := by
      unfold buyDemand
      rw [total_eq_sumTo, ← sumTo_add]
      apply sumTo_congr
      intro o ho
      unfold bought
      cases hs : (os.getD o default).sell
      · rw [heldAt_buy _ _ _ _ ho hs]
        by_cases h : p < (os.getD o default).limit <;> simp [strictUnits, Nat.succ_le_iff]
      · have := served_buy_of_sell added os p o ho hs
        simp only [Nat.zero_add]; rw [this]; simp
    rw [sumTo_served _ _ _ _ _ (by omega), Nat.zero_add, R_zero] at hsum
    have := R_antitone added os p (Nat.zero_le os.length)
    have := buyDemand_split os p
    rw [R_zero] at *
    omega
  · intro hle o ho hs hp
    unfold bought
    rw [hs, heldAt_buy _ _ _ _ ho hs, served_getD _ _ _ _ (by omega)]
    have h1 := R_antitone added os p (show o + 1 ≤ os.length by omega)
    have h2 := R_succ added os p o
    rw [bids_buy _ _ _ ho] at h2
    have hu : atBuy p (os.getD o default) + strictUnits p (os.getD o default)
        = (os.getD o default).qty := by
      unfold atBuy atSell atUnits strictUnits
      generalize os.getD o default = x at hs hp ⊢
      rw [hs]; simp only [Bool.false_eq_true, ite_false]
      split <;> split <;> omega
    simp only [Bool.false_eq_true, ite_false]
    omega
  · intro hle o ho hs hp
    unfold sold
    rw [hs, heldAt_sell _ _ _ _ ho hs, served_getD _ _ _ _ (by omega)]
    have h1 := R_antitone added os p (show os.length ≤ 2 * os.length - 1 - o by omega)
    have hz : strictUnits p (os.getD o default) = 0 := by
      unfold strictUnits; rw [ite_eq_right (by omega)]
    rw [hz]
    simp only [ite_true]
    omega

/-- **Slot order.** Among the buyers at the price, if a later one buys anything an earlier one is
full; among the sellers at the price, if a later one sells anything an earlier one sells all. -/
theorem sideAware_slot_priority (added : Int) (os : List SideOrder) (p i j : Nat)
    (hij : i < j) (hj : j < os.length)
    (hi : (os.getD i default).limit = p) (hj' : (os.getD j default).limit = p)
    (hs : (os.getD i default).sell = (os.getD j default).sell) :
    (0 < bought added os p j → bought added os p i = (os.getD i default).qty)
    ∧ (0 < sold added os p j → sold added os p i = (os.getD i default).qty) := by
  have hi' : i < os.length := by omega
  have zero : ∀ o, (os.getD o default).limit = p → strictUnits p (os.getD o default) = 0 := by
    intro o h; unfold strictUnits; rw [ite_eq_right (by omega)]
  cases hsj : (os.getD j default).sell
  · rw [hsj] at hs
    refine ⟨?_, by unfold sold; rw [hsj]; simp⟩
    unfold bought
    rw [hs, hsj, heldAt_buy _ _ _ _ hj hsj, heldAt_buy _ _ _ _ hi' hs, zero _ hi, zero _ hj',
      served_getD _ _ _ _ (by omega), served_getD _ _ _ _ (by omega)]
    have h1 := R_antitone added os p (show i + 1 ≤ j by omega)
    have h2 := R_succ added os p i
    have h3 : atBuy p (os.getD i default) = (os.getD i default).qty := by
      unfold atBuy atSell atUnits; rw [hs, ite_eq_left hi]; simp
    rw [bids_buy _ _ _ hi', h3] at h2
    simp only [Bool.false_eq_true, ite_false]
    omega
  · rw [hsj] at hs
    refine ⟨by unfold bought; rw [hsj]; simp, ?_⟩
    unfold sold
    rw [hs, hsj, heldAt_sell _ _ _ _ hj hsj, heldAt_sell _ _ _ _ hi' hs, zero _ hi, zero _ hj',
      served_getD _ _ _ _ (by omega), served_getD _ _ _ _ (by omega)]
    have h1 := R_antitone added os p (show 2 * os.length - 1 - j + 1 ≤ 2 * os.length - 1 - i by omega)
    have h2 := R_succ added os p (2 * os.length - 1 - j)
    have h3 : atSell p (os.getD j default) = (os.getD j default).qty := by
      unfold atSell atUnits; rw [hsj, ite_eq_left hj']; simp
    rw [bids_sell _ _ _ hj, h3] at h2
    simp only [ite_true]
    omega

theorem strict_succ (os : List SideOrder) (p : Nat) :
    total (strictUnits p) os = total (strictUnits (p + 1)) os + total (atUnits (p + 1)) os := by
  unfold total
  induction os with
  | nil => rfl
  | cons o os ih =>
    have : strictUnits p o = strictUnits (p + 1) o + atUnits (p + 1) o := by
      unfold strictUnits atUnits; split <;> split <;> split <;> omega
    simp only [List.map_cons, List.sum_cons] at ih ⊢
    omega

/-- **The least covered price is an equilibrium**: if the bids above `p` are covered and those
above any lower price are not, the bids at `p` or above take everything, as long as the venue adds
nothing or `p` is positive. At price 0 the units the venue adds may be left over. -/
theorem least_price_is_equilibrium (added : Int) (os : List SideOrder) (p : Nat)
    (hleast : ∀ q, q < p → leftAt added os q < 0) (hp : 0 < p ∨ added ≤ 0) :
    (sideResiduals added os p).getD (2 * os.length) 0 ≤ 0 := by
  rw [sideResiduals_getD _ _ _ _ (Nat.le_refl _), R_end]
  cases p with
  | succ p =>
    have h1 := hleast p (Nat.lt_succ_self p)
    have h2 := strict_succ os p
    unfold leftAt at h1 ⊢
    omega
  | zero =>
    have h : total supplyUnits os ≤ total (strictUnits 0) os + total (atUnits 0) os := by
      unfold total
      induction os with
      | nil => exact Nat.le_refl 0
      | cons o os ih =>
        have : supplyUnits o ≤ strictUnits 0 o + atUnits 0 o := by
          unfold supplyUnits strictUnits atUnits; split <;> split <;> split <;> omega
        have := ih (by omega)
        simp only [List.map_cons, List.sum_cons]
        omega
    unfold leftAt
    omega

/-! ## 6. The naive clamp -/

/-- Rationing all bids at `p` in slot order, a seller's bid for its own units taking its turn. -/
def naiveFill (added : Int) (os : List SideOrder) (p : Nat) : List Nat :=
  List.zipWith (fun o t => strictUnits p o + t) os
    (falls (clampSeq (residuals (leftAt added os p) (os.map (atUnits p)))))

/-- A seller of five at 4, ahead of a buyer of five at 4. -/
def crossingBook : List SideOrder := [⟨4, 5, true⟩, ⟨4, 5, false⟩]

/-- In slot order the seller keeps its five units and the buyer gets none; served by side, all five
change hands. -/
#tooth tooth_naive_klemperer_clamp_trades_zero :
    naiveFill 0 crossingBook 4 = [5, 0]
    ∧ sideAwareFill 0 crossingBook 4 = [0, 5]
    ∧ sold 0 crossingBook 4 0 = 5 ∧ bought 0 crossingBook 4 1 = 5
    ∧ netTrade 0 crossingBook 4 0 = -5 ∧ netTrade 0 crossingBook 4 1 = 5 := by decide

/-- Conservation and whole fills do not tell the two apart: both hand out the five units for sale,
each bid served whole or not at all. -/
#tooth tooth_conservation_admits_the_naive_fill :
    (naiveFill 0 crossingBook 4).sum = total supplyUnits crossingBook
    ∧ (sideAwareFill 0 crossingBook 4).sum = total supplyUnits crossingBook
    ∧ ∀ o, o < 2 → (naiveFill 0 crossingBook 4).getD o 0
        * ((crossingBook.getD o default).qty - (naiveFill 0 crossingBook 4).getD o 0) = 0 := by
  decide

/-! ## 7. The equations of the certificate -/

/-- For places `(y, t)` (units bid, units served) and `left` units over: a place is served whole or
not at all, and a place not served whole is followed by nothing served and nothing left. -/
def PlacesOK (left : Int) : List (Nat × Int) → Prop
  | [] => True
  | (y, t) :: rest =>
    t * ((y : Int) - t) = 0 ∧ ((y : Int) - t) * ((rest.map Prod.snd).sum + left) = 0
      ∧ PlacesOK left rest

theorem falls_residuals_cons (r : Int) (y : Nat) (ys : List Nat) :
    falls (clampSeq (residuals r (y :: ys)))
      = (r.toNat - (r - y).toNat) :: falls (clampSeq (residuals (r - y) ys)) := by
  cases ys <;> rfl

theorem places_nonneg (left : Int) : ∀ ps : List (Nat × Int), PlacesOK left ps →
    0 ≤ (ps.map Prod.snd).sum ∧ ((ps.map Prod.snd).sum = 0 → ∀ q ∈ ps, q.2 = 0) := by
  intro ps
  induction ps with
  | nil => intro _; simp
  | cons q rest ih =>
    obtain ⟨y, t⟩ := q
    intro ⟨h1, _, h3⟩
    obtain ⟨hn, hz⟩ := ih h3
    have ht : 0 ≤ t := by rcases Int.mul_eq_zero.mp h1 with h | h <;> omega
    simp only [List.map_cons, List.sum_cons]
    refine ⟨by omega, fun h q hq => ?_⟩
    rcases List.mem_cons.mp hq with rfl | hq
    · show t = 0; omega
    · exact hz (by omega) q hq

theorem falls_of_nonpos : ∀ (ys : List Nat) (r : Int), r ≤ 0 →
    falls (clampSeq (residuals r ys)) = ys.map (fun _ => 0) := by
  intro ys
  induction ys with
  | nil => intro r _; rfl
  | cons y ys ih =>
    intro r hr
    rw [falls_residuals_cons, ih (r - y) (by omega)]
    simp; omega

/-- **The certificate's equations have one solution.** Places served and units left over that add
up to `r`, with `PlacesOK`, are the clamp's: place by place the fall of the clamped residual. -/
theorem fill_equations_unique (left : Int) (hleft : 0 ≤ left) :
    ∀ (ps : List (Nat × Int)) (r : Int), PlacesOK left ps → (ps.map Prod.snd).sum + left = r →
      ps.map Prod.snd = (falls (clampSeq (residuals r (ps.map Prod.fst)))).map (Int.ofNat ·) := by
  intro ps
  induction ps with
  | nil => intro r _ _; rfl
  | cons q rest ih =>
    obtain ⟨y, t⟩ := q
    intro r ⟨h1, h2, h3⟩ hsum
    obtain ⟨hn, hz⟩ := places_nonneg left rest h3
    simp only [List.map_cons, List.sum_cons] at hsum ⊢
    rw [falls_residuals_cons, List.map_cons]
    rcases Int.mul_eq_zero.mp h2 with h | h
    · -- served whole
      rw [ih (r - y) h3 (by omega)]
      congr 1
      simp only [Int.ofNat_eq_natCast]; omega
    · -- nothing after this place
      rcases Int.mul_eq_zero.mp h1 with ht | ht
      · rw [falls_of_nonpos _ (r - y) (by omega)]
        congr 1
        · simp only [Int.ofNat_eq_natCast]; omega
        · rw [List.map_map, List.map_map]
          apply List.map_congr_left
          intro q hq
          exact hz (by omega) q hq
      · rw [ih (r - y) h3 (by omega)]
        congr 1
        simp only [Int.ofNat_eq_natCast]; omega

/-! ## 8. A random nonzero combination -/

section Weights
open Dsig.Piop Dsig.Piop.CommRingOps Dsig.Piop.LawfulCommRing

variable {F : Type} [LawfulIntegralDomain F] [DecidableEq F]

/-- `Σ γ_i e_i`. -/
def comb : List F → List F → F
  | g :: gs, e :: es => add (mul g e) (comb gs es)
  | _, _ => zero

/-- Every vector of `n` weights from `U`. -/
def tuples (U : List F) : Nat → List (List F)
  | 0 => [[]]
  | n + 1 => U.flatMap fun u => (tuples U n).map (u :: ·)

omit [LawfulIntegralDomain F] [DecidableEq F] in
theorem tuples_length (U : List F) (n : Nat) : (tuples U n).length = U.length ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have : ∀ V : List F, (V.flatMap fun u => (tuples U n).map (u :: ·)).length = V.length * U.length ^ n := by
      intro V
      induction V with
      | nil => simp
      | cons v V ihV => simp only [List.flatMap_cons, List.length_append, List.length_map, ihV, ih,
          List.length_cons, Nat.succ_mul]; omega
    rw [tuples, this, Nat.pow_succ, Nat.mul_comm]

omit [LawfulIntegralDomain F] [DecidableEq F] in
/-- `tuples U n` lists exactly the vectors of `n` entries of `U`. -/
theorem mem_tuples (U : List F) : ∀ (n : Nat) (g : List F),
    g ∈ tuples U n ↔ g.length = n ∧ ∀ u ∈ g, u ∈ U := by
  intro n
  induction n with
  | zero => intro g; cases g <;> simp [tuples]
  | succ n ih =>
    intro g
    simp only [tuples, List.mem_flatMap, List.mem_map]
    constructor
    · rintro ⟨u, hu, g', hg', rfl⟩
      obtain ⟨h1, h2⟩ := (ih g').mp hg'
      refine ⟨by simp [h1], fun v hv => ?_⟩
      rcases List.mem_cons.mp hv with rfl | hv
      · exact hu
      · exact h2 v hv
    · intro ⟨h1, h2⟩
      cases g with
      | nil => simp at h1
      | cons u g' =>
        exact ⟨u, h2 u List.mem_cons_self, g', (ih g').mpr
          ⟨by simpa using h1, fun v hv => h2 v (List.mem_cons_of_mem _ hv)⟩, rfl⟩

omit [DecidableEq F] in
theorem comb_zero_errors : ∀ (es gs : List F), (∀ e ∈ es, e = zero) → comb gs es = zero := by
  intro es
  induction es with
  | nil => intro gs _; cases gs <;> rfl
  | cons e es ih =>
    intro gs h
    cases gs with
    | nil => rfl
    | cons g gs =>
      rw [comb, h e List.mem_cons_self, mul_zero, zero_add]
      exact ih gs fun x hx => h x (List.mem_cons_of_mem _ hx)

omit [LawfulIntegralDomain F] [DecidableEq F] in
theorem filter_flatMap_length_le (P : List F → Bool) (T : List (List F)) (B : Nat) :
    ∀ V : List F, (∀ u ∈ V, ((T.map (u :: ·)).filter P).length ≤ B) →
      ((V.flatMap fun u => T.map (u :: ·)).filter P).length ≤ V.length * B := by
  intro V
  induction V with
  | nil => intro _; simp
  | cons v V ih =>
    intro h
    have h1 := h v List.mem_cons_self
    have h2 := ih fun u hu => h u (List.mem_cons_of_mem _ hu)
    simp only [List.flatMap_cons, List.filter_append, List.length_append, List.length_cons,
      Nat.succ_mul]
    omega

/-- For any target `c`: at most `|U|^m` of the `|U|^(m+1)` weight vectors combine a nonzero error
vector of `m + 1` entries to `c`. -/
theorem linear_comb_fiber_bound (U : List F) (hU : U.Nodup) :
    ∀ (es : List F) (c : F), (∃ e ∈ es, e ≠ zero) →
      ((tuples U es.length).filter fun g => decide (comb g es = c)).length
        ≤ U.length ^ (es.length - 1) := by
  intro es
  induction es with
  | nil => intro c h; obtain ⟨_, h, _⟩ := h; cases h
  | cons e es ih =>
    intro c hne
    simp only [List.length_cons, Nat.add_sub_cancel, tuples]
    by_cases hes : ∃ x ∈ es, x ≠ zero
    · have hpos : es.length = es.length - 1 + 1 := by
        obtain ⟨x, hx, _⟩ := hes
        have := List.length_pos_of_mem hx; omega
      have hstep := filter_flatMap_length_le (fun g => decide (comb g (e :: es) = c))
        (tuples U es.length) (U.length ^ (es.length - 1)) U (by
          intro u _
          rw [List.filter_map, List.length_map]
          refine Nat.le_trans (Nat.le_of_eq ?_) (ih (sub c (mul u e)) hes)
          congr 1
          apply List.filter_congr
          intro g _
          apply decide_eq_decide.mpr
          show add (mul u e) (comb g es) = c ↔ comb g es = sub c (mul u e)
          constructor
          · intro h
            rw [← h, sub_eq_add_neg, add_comm (mul u e), add_assoc, add_right_neg, add_zero]
          · intro h
            rw [h, sub_eq_add_neg, add_comm c, ← add_assoc, add_right_neg, zero_add])
      rw [hpos, Nat.pow_succ, Nat.mul_comm, ← hpos]
      exact hstep
    · have hzero : ∀ x ∈ es, x = zero := fun x hx =>
        Decidable.byContradiction fun h => hes ⟨x, hx, h⟩
      have he : e ≠ zero := by
        obtain ⟨x, hx, hx0⟩ := hne
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hx0
        · exact absurd (hzero x hx) hx0
      -- Only the weight of `e` matters, and at most one value of it gives `c`.
      have hval : ∀ u g, comb (u :: g) (e :: es) = mul u e := by
        intro u g; rw [comb, comb_zero_errors es g hzero, add_zero]
      have key : ∀ V : List F, V.Nodup →
          ((V.flatMap fun u => (tuples U es.length).map (u :: ·)).filter
            fun g => decide (comb g (e :: es) = c)).length ≤ U.length ^ es.length := by
        intro V
        induction V with
        | nil => intro _; simp
        | cons v V ihV =>
          intro hV
          obtain ⟨hv, hV⟩ := List.nodup_cons.mp hV
          simp only [List.flatMap_cons, List.filter_append, List.length_append]
          by_cases hc : mul v e = c
          · have hrest : ((V.flatMap fun u => (tuples U es.length).map (u :: ·)).filter
                fun g => decide (comb g (e :: es) = c)) = [] := by
              apply List.filter_eq_nil_iff.mpr
              intro g hg
              obtain ⟨u, hu, hg⟩ := List.mem_flatMap.mp hg
              obtain ⟨g', _, rfl⟩ := List.mem_map.mp hg
              rw [hval]
              intro h
              have : u = v := LawfulIntegralDomain.mul_right_cancel he
                ((of_decide_eq_true h).trans hc.symm)
              exact hv (this ▸ hu)
            rw [hrest, List.length_nil, Nat.add_zero, ← tuples_length U es.length]
            exact Nat.le_trans (List.length_filter_le _ _) (by simp)
          · have hhead : (((tuples U es.length).map (v :: ·)).filter
                fun g => decide (comb g (e :: es) = c)) = [] := by
              apply List.filter_eq_nil_iff.mpr
              intro g hg
              obtain ⟨g', _, rfl⟩ := List.mem_map.mp hg
              rw [hval]
              intro h
              exact hc (of_decide_eq_true h)
            rw [hhead, List.length_nil, Nat.zero_add]
            exact ihV hV
      exact key U hU

/-- The nonzero elements of a listed field. -/
def units (all : List F) : List F := all.filter fun x => decide (x ≠ zero)

theorem units_length (all : List F) (hnd : all.Nodup) (hall : ∀ x : F, x ∈ all) :
    (units all).length = all.length - 1 := by
  have h1 : (all.filter fun x => decide (x = zero)).length = 1 := by
    have hle := (List.nodup_iff_count.mp hnd) zero
    have hpos : 0 < all.count zero := List.count_pos_iff.mpr (hall zero)
    have hone : all.count zero = 1 := by omega
    rw [← hone, List.count_eq_length_filter]
    congr 1
  have h2 : ∀ l : List F,
      (l.filter fun x => decide (x = zero)).length + (units l).length = l.length := by
    intro l
    unfold units
    induction l with
    | nil => rfl
    | cons x l ih => by_cases h : x = zero <;> simp [h] <;> simp at ih <;> omega
  have := h2 all
  omega

/-- **A random nonzero combination catches a nonzero error.** Over a field (or finite domain) of
`Q` elements, listed once each by `all`, an error vector of `m + 1` entries that are not all zero is
combined to zero by at most `(Q - 1)^m` of the `(Q - 1)^(m+1)` vectors of nonzero weights: a
fraction of at most `1 / (Q - 1)`. -/
theorem nonzero_linear_comb_roots_bound (all : List F) (hnd : all.Nodup) (hall : ∀ x : F, x ∈ all)
    (es : List F) (m : Nat) (hm : es.length = m + 1) (hne : ∃ e ∈ es, e ≠ zero) :
    ((tuples (units all) (m + 1)).filter fun g => decide (comb g es = zero)).length
        ≤ (all.length - 1) ^ m
    ∧ (tuples (units all) (m + 1)).length = (all.length - 1) ^ (m + 1) := by
  have h := linear_comb_fiber_bound (units all) (hnd.filter _) es zero hne
  rw [units_length all hnd hall, hm] at h
  exact ⟨h, by rw [tuples_length, units_length all hnd hall]⟩

end Weights

#assert_std_axioms sideResiduals_nonincreasing telescoped_clamp_eq_min_max heldAt_le
  sideAware_exact_conservation sideAware_bought_eq_sold sideAware_maximal_crossing_volume
  sideAware_slot_priority least_price_is_equilibrium fill_equations_unique mem_tuples
  linear_comb_fiber_bound nonzero_linear_comb_roots_bound tooth_naive_klemperer_clamp_trades_zero
  tooth_conservation_admits_the_naive_fill


/-- Scan the places right to left, returning the reconstructed initial
residual only when both equations at every place pass. -/
def readPlaces (left : Int) : List (Nat × Int) → Option Int
  | [] => some left
  | (y, t) :: rest =>
    match readPlaces left rest with
    | none => none
    | some r => if t * ((y : Int) - t) = 0 ∧ ((y : Int) - t) * r = 0 then some (t + r) else none

theorem places_of_read {left r : Int} {ps : List (Nat × Int)} (h : readPlaces left ps = some r) :
    PlacesOK left ps ∧ (ps.map Prod.snd).sum + left = r := by
  induction ps generalizing r with
  | nil => simp [readPlaces, PlacesOK] at h ⊢; exact h
  | cons pair rest ih =>
    obtain ⟨y,t⟩ := pair
    cases e : readPlaces left rest with
    | none => simp [readPlaces, e] at h
    | some v =>
      obtain ⟨ho, hv⟩ := ih e
      simp only [readPlaces, e] at h
      split at h
      · rename_i he
        exact ⟨⟨he.1, by rw [hv]; exact he.2, ho⟩,
          by simp only [List.map_cons, List.sum_cons, Int.add_assoc, hv]; exact Option.some.inj h⟩
      · contradiction

theorem readPlaces_unique (left : Int) (hleft : 0 ≤ left) (ps : List (Nat × Int)) (r : Int)
    (h : readPlaces left ps = some r) :
    ps.map Prod.snd = (falls (clampSeq (residuals r (ps.map Prod.fst)))).map (Int.ofNat ·) :=
  fill_equations_unique left hleft ps r (places_of_read h).1 (places_of_read h).2

end Dsig.DarkCoord.SideAwareClearing
