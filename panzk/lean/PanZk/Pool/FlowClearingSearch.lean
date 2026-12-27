-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Pool.FlowKeeperSettle

/-!
# Seven comparisons for the keeper's first clearing tick

The query at m counts buyers strictly above m minus sellers at or below m.
The last positive and last nonpositive answers give both adjacent differences.
The only further readings are the two inclusive totals at the chosen tick.
All statements about observations here concern rounded integers.
-/

namespace PanZk.Pool.FlowClearingSearch

open PanZk.Pool.FlowCurve
open PanZk.Pool.FlowKeeperSettle
open PanZk.Pool.SwapClear (Word)

set_option autoImplicit false

private def tick (i : Nat) : Fin 128 := ⟨min i 127, by omega⟩

def gap (s : FlowStepSchedule) (i : Nat) : Int :=
  (demandPast s (tick i) : Int) - sellSupplyByTick s (tick i)

private theorem decreasing (os : List FlowStepSchedule) (i j : Nat) (ij : i ≤ j) :
    gap (sumSchedules os) j ≤ gap (sumSchedules os) i := by
  have h := (prefix_sum_excess_demand_exact_and_monotone os).2.2
  have le : (tick i).val ≤ (tick j).val := by simp only [tick]; omega
  have hs := (h _ _ le).2.1
  unfold gap demandPast
  split
  · next hj =>
    rw [dite_eq_left (by omega : (tick i).val + 1 < 128)]
    have hb := (h ⟨(tick i).val + 1, by omega⟩ ⟨(tick j).val + 1, hj⟩ (by simp [le])).1
    omega
  · omega

/-- Scan all the boundaries below the sentinel, retaining the tick after the
last strictly positive boundary. On a decreasing curve this is the first hit. -/
def scan (q : Nat → Int) : Nat → Nat
  | 0 => 0
  | n + 1 => if 0 < q n then n + 1 else scan q n

private theorem scan_spec (q : Nat → Int) (h : ∀ i j, i ≤ j → q j ≤ q i) (k : Nat) :
    scan q k ≤ k ∧ ∀ i, i < k → (0 < q i ↔ i < scan q k) := by
  induction k with
  | zero => simp [scan]
  | succ k ih =>
    rw [scan]
    split
    · next pos =>
      refine ⟨Nat.le_refl _, fun i hi => ?_⟩
      have := h i k (by omega)
      omega
    · refine ⟨by omega, fun i hi => ?_⟩
      by_cases e : i = k
      · subst i; omega
      · exact ih.2 i (by omega)

def first (s : FlowStepSchedule) : Nat := scan (gap s) 127

/-- The very first hit, including equality plateaus and the upper sentinel. -/
theorem first_spec (os : List FlowStepSchedule) :
    let s := sumSchedules os
    first s ≤ 127 ∧ gap s (first s) ≤ 0 ∧ ∀ i, i < first s → 0 < gap s i := by
  intro s
  obtain ⟨b, h⟩ := scan_spec (gap s) (decreasing os) 127
  unfold first
  refine ⟨b, ?_, fun i hi => (h i (by omega)).mpr hi⟩
  by_cases e : scan (gap s) 127 = 127
  · rw [e, gap, demandPast, dite_eq_right (by decide : ¬(tick 127).val + 1 < 128)]
    omega
  · have := h (scan (gap s) 127) (by omega)
    omega

/-- The observed indices in order. At each split only the current answer is used. -/
def probes (q : Nat → Int) : Nat → Nat → Nat → List Nat
  | 0, _, _ => []
  | k + 1, lo, hi =>
    let m := (lo + hi) / 2
    m :: if 0 < q m then probes q k (m + 1) hi else probes q k lo m

def path (s : FlowStepSchedule) := probes (gap s) 7 0 127

private def left (q : Nat → Int) (t : Nat) := if t = 0 then 0 else q (t - 1)
private def right (q : Nat → Int) (t : Nat) := if t = 127 then 0 else q t

/-- Replay only integer answers. The two saved differences start as endpoint sentinels. -/
def replay : List Int → Nat → Nat → Int → Int → Nat × Int × Int
  | [], lo, _, a, b => (lo, a, b)
  | x :: xs, lo, hi, a, b =>
    let m := (lo + hi) / 2
    if 0 < x then replay xs (m + 1) hi x b else replay xs lo m a x

private theorem bisect (q : Nat → Int) (t : Nat)
    (cut : ∀ m, m < 127 → (0 < q m ↔ m < t)) (k lo hi : Nat)
    (size : hi + 1 = lo + 2 ^ k) (low : lo ≤ t) (high : t ≤ hi) (cap : hi ≤ 127) :
    let p := probes q k lo hi
    p.length = k ∧ (∀ m ∈ p, m < 127) ∧
    replay (p.map q) lo hi (left q lo) (right q hi) = (t, left q t, right q t) := by
  induction k generalizing lo hi with
  | zero =>
    simp only [Nat.pow_zero] at size
    obtain rfl : lo = t := by omega
    obtain rfl : hi = lo := by omega
    exact ⟨rfl, by simp [probes], rfl⟩
  | succ k ih =>
    rw [Nat.pow_succ] at size
    have pos : 0 < 2 ^ k := Nat.pow_pos (by decide)
    let m := (lo + hi) / 2
    have hm : m < 127 := by unfold m; omega
    have mid : m + 1 = lo + 2 ^ k := by unfold m; omega
    by_cases e : 0 < q m
    · obtain ⟨len, valid, eq⟩ := ih (m + 1) hi (by omega) ((cut m hm).mp e) high cap
      have a : left q (m + 1) = q m := by simp [left]
      rw [a] at eq
      simp only [probes, ← show m = (lo + hi) / 2 from rfl, ite_eq_left e, List.length_cons, len,
        List.map_cons, replay, eq, List.mem_cons]
      exact ⟨trivial, fun i h => h.elim (fun g => g.symm ▸ hm) (valid i), trivial⟩
    · obtain ⟨len, valid, eq⟩ := ih lo m mid low (by have := cut m hm; omega) (by omega)
      have b : right q m = q m := by simp [right, Nat.ne_of_lt hm]
      rw [b] at eq
      simp only [probes, ← show m = (lo + hi) / 2 from rfl, ite_eq_right e, List.length_cons, len,
        List.map_cons, replay, eq, List.mem_cons]
      exact ⟨trivial, fun i h => h.elim (fun g => g.symm ▸ hm) (valid i), trivial⟩

structure View where
  answers : List Int
  buy : Nat
  sell : Nat
  deriving DecidableEq

def observe (s : FlowStepSchedule) : View :=
  let xs := (path s).map (gap s)
  let t := tick (replay xs 0 127 0 0).1
  ⟨xs, buyDemandByTick s t, sellSupplyByTick s t⟩

structure At where
  t : Nat
  buy : Nat
  sell : Nat
  pastBuy : Nat
  pastSell : Nat
  deriving DecidableEq

def readView (v : View) : At :=
  let (t, a, b) := replay v.answers 0 127 0 0
  ⟨t, v.buy, v.sell, if t = 127 then 0 else (v.sell + b : Int).toNat,
    if t = 0 then 0 else (v.buy - a : Int).toNat⟩

def full (s : FlowStepSchedule) : At :=
  let t := tick (first s)
  ⟨first s, buyDemandByTick s t, sellSupplyByTick s t, demandPast s t, supplyPast s t⟩

private theorem walk_spec (os : List FlowStepSchedule) :
    let s := sumSchedules os
    (path s).length = 7 ∧ (∀ m ∈ path s, m < 127) ∧
    replay ((path s).map (gap s)) 0 127 0 0 =
      (first s, left (gap s) (first s), right (gap s) (first s)) := by
  intro s
  obtain ⟨ht, h⟩ := scan_spec (gap s) (decreasing os) 127
  exact bisect (gap s) (first s) h 7 0 127 (by decide) (Nat.zero_le _) ht (by decide)

theorem read_exact (os : List FlowStepSchedule) :
    let s := sumSchedules os
    (observe s).answers.length = 7 ∧ readView (observe s) = full s := by
  intro s
  obtain ⟨len, _, eq⟩ := walk_spec os
  change replay ((path s).map (gap s)) 0 127 0 0 = (first s, left (gap s) (first s), right (gap s) (first s)) at eq
  refine ⟨by simp only [observe, List.length_map]; exact len, ?_⟩
  simp only [readView, observe, eq, full, right, left]
  have ht : first s ≤ 127 := (first_spec os).1
  have tv : (tick (first s)).val = first s := Nat.min_eq_left ht
  congr 1
  · by_cases h : first s = 127
    · rw [ite_eq_left h, demandPast, dite_eq_right (by omega : ¬(tick (first s)).val + 1 < 128)]
    · rw [ite_eq_right h, ite_eq_right h, gap]; omega
  · unfold supplyPast
    by_cases h : first s = 0
    · rw [ite_eq_left h, ite_eq_right (by omega : ¬0 < (tick (first s)).val)]
    · rw [ite_eq_right h, ite_eq_right h, ite_eq_left (by omega : 0 < (tick (first s)).val), gap, demandPast,
        dite_eq_left (by simp only [tick]; omega : (tick (first s - 1)).val + 1 < 128)]
      have e : (⟨(tick (first s - 1)).val + 1, by simp only [tick]; omega⟩ : Fin 128) =
          tick (first s) := Fin.ext (by simp only [tick]; omega)
      have f : tick (first s - 1) = ⟨(tick (first s)).val - 1, by omega⟩ :=
        Fin.ext (by simp only [tick]; omega)
      rw [e, f]; omega

/-- Ordered lower and upper grain choices. Price and size are supplied by a
valid ladder. The empty list is important even if the comparison path exists. -/
def At.candidates (a : At) (price : Nat → Word) (size : Word) : List Clear :=
  let buysLong := decide (a.sell ≤ a.buy)
  let (long, past, short) := if buysLong then (a.buy, a.pastBuy, a.sell) else (a.sell, a.pastSell, a.buy)
  if short = 0 ∨ a.t ≥ 128 ∨ price a.t = 0#64 ∨ size = 0#64 then [] else
    let num := grains * (short - past)
    let den := long - past
    let k := if den = 0 then grains else num / den
    let ks := if den = 0 ∨ num % den = 0 then [k] else [k, k + 1]
    (ks.filter (· ≤ grains)).map fun r =>
      ⟨BitVec.ofNat 64 a.t, price a.t, size, BitVec.ofNat 64 (if buysLong then r else grains),
        BitVec.ofNat 64 (if buysLong then grains else r)⟩

/-- Owner settlement records a zero-ration clearing when the keeper's
candidate list is empty and neither side makes a strictly better trade. -/
def At.clearings (a : At) (price : Nat → Word) (size : Word) (reserve : Bool) : List Clear :=
  let cs := a.candidates price size
  if reserve ∧ cs.isEmpty ∧ a.t < 128 ∧ price a.t ≠ 0#64 ∧ size ≠ 0#64 ∧
      a.pastBuy = 0 ∧ a.pastSell = 0 then
    [⟨BitVec.ofNat 64 a.t, price a.t, size, 0#64, 0#64⟩]
  else cs

/-- Every candidate in priority order, including each order's fill and both
grains totals used to choose among candidates with the same public venue. -/
theorem same_clearing_and_fills (os : List FlowStepSchedule) (price : Nat → Word)
    (size : Word) (reserve : Bool) (o : Order) :
    let s := sumSchedules os
    let a := readView (observe s)
    a.t = first s ∧
    ((a.clearings price size reserve).map fun c =>
      (c, o.fill c, grains * a.pastBuy + c.kBuy.toNat * (a.buy - a.pastBuy),
        grains * a.pastSell + c.kSell.toNat * (a.sell - a.pastSell))) =
    ((full s).clearings price size reserve).map fun c =>
      (c, o.fill c, boughtOf s (tick (first s)) c.kBuy.toNat, soldOf s (tick (first s)) c.kSell.toNat) := by
  intro s a
  have he : a = full s := (read_exact os).2
  rw [he]
  exact ⟨rfl, rfl⟩

private theorem probes_congr {q r : Nat → Int} {k lo hi : Nat}
    (h : ∀ m ∈ probes q k lo hi, q m = r m) :
    probes q k lo hi = probes r k lo hi := by
  induction k generalizing lo hi with
  | zero => rfl
  | succ k ih =>
    simp only [probes, List.mem_cons] at h ⊢
    rw [← h _ (.inl rfl)]
    by_cases b : 0 < q ((lo + hi) / 2) <;> simp only [b, ↓reduceIte] at h ⊢ <;>
      exact congrArg (List.cons _) (ih fun m hm => h m (.inr hm))

/-- Exact equivalence classes of the rounded tape. Only one path occurs
on the right. Agreement there forces the other market to take that path. -/
theorem same_view_iff (s u : FlowStepSchedule) :
    let t := tick (replay (observe s).answers 0 127 0 0).1
    observe s = observe u ↔
      (∀ m ∈ path s, gap s m = gap u m) ∧
      buyDemandByTick s t = buyDemandByTick u t ∧
      sellSupplyByTick s t = sellSupplyByTick u t := by
  intro t
  have recover (q r : Nat → Int) (k lo hi : Nat)
      (h : (probes q k lo hi).map q = (probes r k lo hi).map r) :
      ∀ m ∈ probes q k lo hi, q m = r m := by
    induction k generalizing lo hi with
    | zero => simp [probes]
    | succ k ih =>
      simp only [probes, List.map_cons, List.cons.injEq, List.mem_cons] at h ⊢
      obtain ⟨ehead, etail⟩ := h
      rw [← ehead] at etail
      intro m hm
      rcases hm with e | mem
      · exact e.symm ▸ ehead
      · split at mem <;> rename_i b
        · simp only [ite_eq_left b] at etail
          exact ih _ _ etail m mem
        · simp only [ite_eq_right b] at etail
          exact ih _ _ etail m mem
  simp only [t, observe, View.mk.injEq]
  constructor
  · rintro ⟨h, hd, hs⟩
    rw [← h] at hd hs
    exact ⟨recover _ _ _ _ _ h, hd, hs⟩
  · rintro ⟨h, hd, hs⟩
    have e : path s = path u := probes_congr h
    have eq : (path s).map (gap s) = (path u).map (gap u) := by
      rw [← e]; exact List.map_congr_left h
    rw [← eq]
    exact ⟨rfl, hd, hs⟩

/-- The tick alone reproduces every index and every branch bit. -/
theorem bits_from_tick (os : List FlowStepSchedule) :
    let s := sumSchedules os
    let model := fun m => if m < first s then (1 : Int) else 0
    let bits := fun q : Nat → Int => (probes q 7 0 127).map fun m => (m, decide (0 < q m))
    bits (gap s) = bits model := by
  intro s model bits
  have cut (m : Nat) (hm : m < 127) : (0 < gap s m ↔ 0 < model m) := by
    simp only [model, (scan_spec (gap s) (decreasing os) 127).2 m hm, first]
    by_cases b : m < scan (gap s) 127 <;> simp [b]
  have go (k lo hi : Nat) (valid : ∀ m ∈ probes (gap s) k lo hi, m < 127) :
      (probes (gap s) k lo hi).map (fun m => (m, decide (0 < gap s m))) =
      (probes model k lo hi).map (fun m => (m, decide (0 < model m))) := by
    induction k generalizing lo hi with
    | zero => rfl
    | succ k ih =>
      simp only [probes, List.map_cons, List.mem_cons] at valid ⊢
      have same := cut _ (valid _ (.inl rfl))
      by_cases b : 0 < gap s ((lo + hi) / 2)
      · have c := same.mp b
        simp only [b, c, decide_true, ↓reduceIte] at valid ⊢
        exact congrArg (List.cons _) (ih _ _ fun i h => valid i (.inr h))
      · have c := mt same.mpr b
        simp only [b, c, decide_false, ↓reduceIte] at valid ⊢
        exact congrArg (List.cons _) (ih _ _ fun i h => valid i (.inr h))
  exact go 7 0 127 (walk_spec os).2.1

/-- A fresh deal, at most 48 single-limit orders, at most 252 flood
summands per coefficient. The bound is on signed terms after interpolation. -/
def perSlot : Nat :=
  48 * orderNoiseBound 8192 8192 8 (2 ^ 16) (2 ^ 18) + 252 * 2 ^ 64

theorem projected_exact (m : Int) (errors : List Int) (len : errors.length ≤ 128)
    (bounded : ∀ e ∈ errors, e.natAbs ≤ perSlot) (vol : m.natAbs ≤ 48 * 2 ^ 30) :
    let z := (flowDelta : Int) * m + errors.sum
    errors.sum.natAbs < 2 ^ 80 ∧ 2 * z.natAbs < modulusQ ∧ roundDeltaInt z = m := by
  have h := Nat.le_trans (natAbs_sum_map_le errors id perSlot bounded) (Nat.mul_le_mul_right perSlot len)
  have budget : 128 * perSlot < 2 ^ 80 := by decide
  rw [List.map_id] at h
  have he : errors.sum.natAbs < 2 ^ 80 := by omega
  intro z
  refine ⟨he, ?_, ?_⟩
  · unfold z modulusQ flowDelta q0 q1
    omega
  · unfold roundDeltaInt z flowDelta
    omega

/-- Extra public input to the clearing fee on venues with a reserve. -/
def tape (reserve : Bool) (s : FlowStepSchedule) : View × Option Nat :=
  let v := observe s
  (v, if reserve then some (if (readView v).t = 0 then v.buy else buyDemandByTick s 0) else none)

/-- At zero the fee reuses the terminal buy opening. The result is exact
before applying the same amount, overflow and reserve policy on either side. -/
theorem fee_input (os : List FlowStepSchedule) :
    let s := sumSchedules os
    (tape true s).2 = some (buyDemandByTick s 0) := by
  intro s
  have eq : readView (observe s) = full s := (read_exact os).2
  have buy : (observe s).buy = buyDemandByTick s (tick (first s)) :=
    congrArg At.buy eq
  simp only [tape, ↓reduceIte, eq, full, buy]
  by_cases h : first s = 0
  · rw [ite_eq_left h, h]; rfl
  · rw [ite_eq_right h]

private def pair (bid : Fin 128) : FlowStepSchedule :=
  ⟨fun i => if i = bid then 2 else 0, fun i => if i = 1 then 3 else 0⟩

set_option maxRecDepth 4096 in
/-- A crossing with a partial seller. Moving the bid within a band stays
hidden, moving it across the first probe can be seen at the very same price. -/
theorem distinct_books :
    (pair 125).buySteps 125 ≠ (pair 126).buySteps 125 ∧
    tape true (pair 125) = tape true (pair 126) ∧
    observe (pair 125) ≠ observe (pair 31) ∧
    readView (observe (pair 125)) = ⟨1, 2, 3, 2, 0⟩ ∧
    readView (observe (pair 31)) = ⟨1, 2, 3, 2, 0⟩ := by decide +kernel

private def seller : Order :=
  ⟨true, 768#64, 3#64, 1#64, 256#64, List.replicate 4 0#64, List.replicate 3 0#64,
    List.replicate 4 0#64, List.replicate 4 0#64, List.replicate 3 0#64⟩

set_option maxRecDepth 4096 in
/-- Both feasible grain roundings give actual different fills. An extra bid
below all boundaries changes the reserve fee without changing any probe. -/
theorem two_rations_and_fee :
    let s := pair 125
    let u : FlowStepSchedule := ⟨fun i => if i = 0 then 1 else s.buySteps i, s.sellSteps⟩
    let a := readView (observe s)
    ((a.candidates (fun _ => 1#64) 1#64).map fun c =>
      (c.kSell.toNat, seller.fill c, boughtOf s 1 c.kBuy.toNat, soldOf s 1 c.kSell.toNat)) =
      [(170, 510, 512, 510), (171, 513, 512, 513)] ∧
    observe s = observe u ∧ (tape true s).2 = some 2 ∧ (tape true u).2 = some 3 := by
  decide +kernel

set_option maxRecDepth 4096 in
/-- No match, with two asks at one. Only an owner-settled book records a refund. -/
theorem no_match_refund :
    let s : FlowStepSchedule := ⟨fun _ => 0, fun i => if i = 1 then 2 else 0⟩
    let a := readView (observe s)
    (a.clearings (fun _ => 1#64) 1#64 false).length = 0 ∧
    ((a.clearings (fun _ => 1#64) 1#64 true).map fun c =>
      (c.tick.toNat, c.kBuy.toNat, c.kSell.toNat, seller.fill c)) = [(0, 0, 0, 0)] := by
  decide +kernel

#assert_std_axioms first_spec read_exact same_clearing_and_fills same_view_iff bits_from_tick
  projected_exact distinct_books two_rations_and_fee fee_input no_match_refund

end PanZk.Pool.FlowClearingSearch
