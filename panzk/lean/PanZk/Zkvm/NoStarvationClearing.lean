-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Tactics.StdAxioms
import Dsig.Tactics.KernelDecide
import Dsig.Compiler.SlabRun
import Dsig.Compiler.SlabKeccak
import Dsig.DarkCoord.DarkMechanismAndOpt
import PanZk.Bushel.Spec

/-!
# `PanZk.Zkvm.NoStarvationClearing`: a clearing that leaves the clearer nothing to choose

A verifier that only asks whether the fills it is shown balance lets a clearer take an order into the log and
give it nothing. Here the price and the fills are determined by the log and a drawn tie order.

* **The window** (`foldOrderWindow`, `windowOk`). The chain over the entries `settled .. next` of the log, in the
  blocks of a log entry `[to, data, (1, n, kind, 0)]`. Two windows with the same ends and the same chain are the
  same orders, or two different blocks among those hashed have one digest (`foldOrderWindow_binds`).
* **The certificate** (`checkNoStarveKktCert`, `NoStarve`), for a rational price `p` and fills `a`:
  1. an order whose limit is better than the price is filled whole;
  2. an order whose limit is worse gets nothing;
  3. of two marginal orders on the same bundle, the later in the tie order gets something only when the earlier is full;
  4. two marginal orders on opposite bundles are not both left with room;
  5. a good with a price clears exactly.

  Rules 1 to 3 do not determine the fills. A marginal buyer and a marginal seller can be matched or left
  out together at no change of surplus (`crossing_rule_is_needed`), which rule 4 settles. Without rule 5 the
  surplus need not be the greatest (`priced_rule_is_needed`).
* **What it gives.** The duality gap is zero (`no_starve_kkt_implies_optimal_surplus`), so no feasible allocation has
  more surplus (`no_starve_maximizes_surplus`). On one good with orders of one unit a lot and distinct tie keys, the price
  and what the venue supplies of the good determine the fills (`unique_marginal_allocation_on_single_good`); for a good with
  a price that supply is the number of sets (`unique_allocation_of_priced_good`).
* **The price** (`canonicalClearingPrice`). Of the whole prices that clear the window, the one in the middle, the lower of
  two. Which of them it is moves money between the two sides and nothing else: the fills are the same at every price that
  clears (`fills_same_at_every_price`), and so is the volume.
* **For a window of the log**: every logged order that is strictly in the money is filled whole, and two accepted
  settlements have the same price and the same fills (`logged_order_never_starved`, `window_settlement_unique`), each up to
  a collision among the blocks hashed.
* **The circuit** (`clearingCircuit n`). Its public words are 18, whatever `n` is (`windowStatement`): scale, price, volume,
  verdict, where the window begins, market, the chain before and after, the beacon. The orders are private; the circuit
  hashes them into the chain and draws their tie keys, five compressions an order, and finds the price from the two ends of
  the range that clears. A satisfying witness contains a settlement that `checkWindow` accepts
  (`clearingCircuit_accepts_window`), and what the statement says is what the log says (`proved_statement_is_the_logs`).
  `clearingCircuit4_runOkFast` is the order in which the words for four orders are computed. A witness exists only while the
  capacities on each side add up to less than `2^64`.
-/

namespace PanZk.Zkvm.NoStarvationClearing

open PanZk.Bushel (Hash256 Block64 Sponge64 CollisionAmong)
open Dsig.DarkCoord
open Dsig.Compiler.SlabCircuit Dsig.Compiler.SlabGadgets Dsig.Compiler.SlabDsl
open Dsig.Compiler.SlabCall (Circuit Def Fns Step carryStep carryWord insAll rowDefines rowReads rowVal rowWords linWords)
open Dsig.Compiler.SlabKeccak (keccakP12 emitTurboShake12OneBlock turboShake12OneBlock_out keccakRounds_congr rc12 chiRow roundRows bLin
  thetaLin colLin piSrc_lt)

set_option autoImplicit false

/-! ## Finite sums -/

private theorem total_cons {α : Type} (x : α) (xs : List α) (f : α → Int) :
    total (x :: xs) f = f x + total xs f := by simp [total]

private theorem total_congr {α : Type} : ∀ (xs : List α) {f g : α → Int}, (∀ x ∈ xs, f x = g x) →
    total xs f = total xs g
  | [], _, _, _ => rfl
  | x :: xs, f, g, h => by
    rw [total_cons, total_cons, h x List.mem_cons_self,
      total_congr xs fun y hy => h y (List.mem_cons_of_mem x hy)]

private theorem total_zero {α : Type} : ∀ xs : List α, total xs (fun _ => 0) = 0
  | [] => rfl
  | x :: xs => by rw [total_cons, total_zero xs]; rfl

private theorem total_add {α : Type} (f g : α → Int) : ∀ xs : List α,
    total xs (fun x => f x + g x) = total xs f + total xs g
  | [] => rfl
  | x :: xs => by simp only [total_cons, total_add f g xs]; omega

private theorem total_sub {α : Type} (f g : α → Int) : ∀ xs : List α,
    total xs (fun x => f x - g x) = total xs f - total xs g
  | [] => rfl
  | x :: xs => by simp only [total_cons, total_sub f g xs]; omega

private theorem total_scale {α : Type} (a : Int) (f : α → Int) : ∀ xs : List α,
    total xs (fun x => a * f x) = a * total xs f
  | [] => (Int.mul_zero _).symm
  | x :: xs => by simp only [total_cons, total_scale a f xs, Int.mul_add]

private theorem total_exchange {α β : Type} (ys : List β) (f : α → β → Int) : ∀ xs : List α,
    total xs (fun x => total ys (f x)) = total ys (fun y => total xs (fun x => f x y))
  | [] => (total_zero ys).symm
  | x :: xs => by simp only [total_cons, total_exchange ys f xs, total_add]

private theorem total_nonneg {α : Type} (f : α → Int) : ∀ xs : List α, (∀ x ∈ xs, 0 ≤ f x) → 0 ≤ total xs f
  | [], _ => Int.le_refl _
  | x :: xs, h => by
    rw [total_cons]
    have h1 := h x List.mem_cons_self
    have h2 := total_nonneg f xs fun y hy => h y (List.mem_cons_of_mem x hy)
    omega

private theorem total_pos {α : Type} (f : α → Int) : ∀ xs : List α, (∀ x ∈ xs, 0 ≤ f x) →
    (∃ x ∈ xs, 0 < f x) → 0 < total xs f
  | [], _, h => by simp at h
  | x :: xs, h, ⟨y, hy, hpos⟩ => by
    rw [total_cons]
    have h1 := h x List.mem_cons_self
    have h2 := total_nonneg f xs fun z hz => h z (List.mem_cons_of_mem x hz)
    rcases List.mem_cons.1 hy with rfl | hy
    · omega
    · have h3 := total_pos f xs (fun z hz => h z (List.mem_cons_of_mem x hz)) ⟨y, hy, hpos⟩
      omega

private theorem total_range_succ (f : Nat → Int) (n : Nat) :
    total (List.range (n + 1)) f = total (List.range n) f + f n := by
  simp [total, List.range_succ, List.sum_append]

/-! ## The certificate -/

/-- The order's limit is the price of its bundle. -/
abbrev Marginal (b : Book) (p : RatPrice) (i : Nat) : Prop :=
  (p.denom : Int) * b.limit i = quote b p.num i

abbrev SameBundle (b : Book) (i k : Nat) : Prop :=
  ∀ j ∈ List.range b.outcomes, b.flow i j = b.flow k j

abbrev OppositeBundle (b : Book) (i k : Nat) : Prop :=
  ∀ j ∈ List.range b.outcomes, b.flow i j = -b.flow k j

def checkPriced (b : Book) (p : RatPrice) (a : Allocation) : Bool :=
  (List.range b.outcomes).all fun j => decide (0 < atN p.num j → net b a j = a.sets)

def checkBands (b : Book) (p : RatPrice) (a : Allocation) : Bool :=
  (List.range b.orders).all fun i =>
    decide ((quote b p.num i < (p.denom : Int) * b.limit i → a.lots i = b.capacity i) ∧
      ((p.denom : Int) * b.limit i < quote b p.num i → a.lots i = 0))

def checkRank (b : Book) (key : Nat → Nat) (p : RatPrice) (a : Allocation) : Bool :=
  (List.range b.orders).all fun i => (List.range b.orders).all fun k =>
    decide (Marginal b p i → Marginal b p k → SameBundle b i k → key i < key k → 0 < a.lots k →
      a.lots i = b.capacity i)

def checkCrossing (b : Book) (p : RatPrice) (a : Allocation) : Bool :=
  (List.range b.orders).all fun i => (List.range b.orders).all fun k =>
    decide (Marginal b p i → Marginal b p k → OppositeBundle b i k →
      a.lots i = b.capacity i ∨ a.lots k = b.capacity k)

/-- The certificate that nobody is left out: fills `a` at price `p`, with the tie order `key` (lower first). -/
def checkNoStarveKktCert (b : Book) (key : Nat → Nat) (p : RatPrice) (a : Allocation) : Bool :=
  simplexRat b p && feasible b a && checkPriced b p a && checkBands b p a && checkRank b key p a &&
    checkCrossing b p a

/-- What `checkNoStarveKktCert` decides. -/
structure NoStarve (b : Book) (key : Nat → Nat) (p : RatPrice) (a : Allocation) : Prop where
  simplex : simplexRat b p = true
  fits : feasible b a = true
  priced : ∀ j < b.outcomes, 0 < atN p.num j → net b a j = a.sets
  full : ∀ i < b.orders, quote b p.num i < (p.denom : Int) * b.limit i → a.lots i = b.capacity i
  none : ∀ i < b.orders, (p.denom : Int) * b.limit i < quote b p.num i → a.lots i = 0
  rank : ∀ i < b.orders, ∀ k < b.orders, Marginal b p i → Marginal b p k → SameBundle b i k →
    key i < key k → 0 < a.lots k → a.lots i = b.capacity i
  crossing : ∀ i < b.orders, ∀ k < b.orders, Marginal b p i → Marginal b p k → OppositeBundle b i k →
    a.lots i = b.capacity i ∨ a.lots k = b.capacity k

theorem checkNoStarveKktCert_iff (b : Book) (key : Nat → Nat) (p : RatPrice) (a : Allocation) :
    checkNoStarveKktCert b key p a = true ↔ NoStarve b key p a := by
  unfold checkNoStarveKktCert checkPriced checkBands checkRank checkCrossing
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩
    exact ⟨h1, h2, fun j hj => h3 j (List.mem_range.2 hj), fun i hi => (h4 i (List.mem_range.2 hi)).1,
      fun i hi => (h4 i (List.mem_range.2 hi)).2,
      fun i hi k hk => h5 i (List.mem_range.2 hi) k (List.mem_range.2 hk),
      fun i hi k hk => h6 i (List.mem_range.2 hi) k (List.mem_range.2 hk)⟩
  · intro h
    exact ⟨⟨⟨⟨⟨h.simplex, h.fits⟩, fun j hj => h.priced j (List.mem_range.1 hj)⟩,
      fun i hi => ⟨h.full i (List.mem_range.1 hi), h.none i (List.mem_range.1 hi)⟩⟩,
      fun i hi k hk => h.rank i (List.mem_range.1 hi) k (List.mem_range.1 hk)⟩,
      fun i hi k hk => h.crossing i (List.mem_range.1 hi) k (List.mem_range.1 hk)⟩

theorem NoStarve.lots_le {b : Book} {key : Nat → Nat} {p : RatPrice} {a : Allocation}
    (h : NoStarve b key p a) {i : Nat} (hi : i < b.orders) : a.lots i ≤ b.capacity i := by
  have hf := h.fits
  simp only [feasible, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hf
  exact hf.1 i (List.mem_range.2 hi)

/-! ## Zero duality gap -/

/-- A certified allocation attains the dual bound of `weak_duality_rat`. -/
theorem no_starve_kkt_implies_optimal_surplus (b : Book) (key : Nat → Nat) (p : RatPrice) (a : Allocation)
    (ok : checkNoStarveKktCert b key p a = true) :
    (p.denom : Int) * surplus b a = scaledDualObjective b p := by
  have h := (checkNoStarveKktCert_iff b key p a).1 ok
  have hs := h.simplex
  simp only [simplexRat, Bool.and_eq_true, decide_eq_true_eq] at hs
  have paid : total (List.range b.orders) (fun i => (a.lots i : Int) * quote b p.num i) =
      a.sets * ((p.denom : Int) * b.scale) := calc
    _ = total (List.range b.orders) (fun i => total (List.range b.outcomes)
          (fun j => (atN p.num j : Int) * ((a.lots i : Int) * b.flow i j))) := by
      apply total_congr; intro i _
      unfold quote; rw [← total_scale]
      apply total_congr; intro j _; exact Int.mul_left_comm ..
    _ = total (List.range b.outcomes) (fun j => (atN p.num j : Int) * net b a j) := by
      rw [total_exchange]; apply total_congr; intro j _; apply total_scale
    _ = total (List.range b.outcomes) (fun j => a.sets * (atN p.num j : Int)) := by
      apply total_congr; intro j hj
      by_cases hp : 0 < atN p.num j
      · rw [h.priced j (List.mem_range.1 hj) hp, Int.mul_comm]
      · have hz : atN p.num j = 0 := by omega
        simp [hz]
    _ = _ := by rw [total_scale, hs.1.2.2]
  have rows : total (List.range b.orders) (fun i => (p.denom : Int) * ((a.lots i : Int) * b.limit i)) =
      total (List.range b.orders) (fun i => (a.lots i : Int) * quote b p.num i) + scaledDualObjective b p := by
    unfold scaledDualObjective
    rw [← total_add]
    apply total_congr; intro i hi
    have hi := List.mem_range.1 hi
    rw [Int.mul_left_comm]
    rcases Int.lt_trichotomy (quote b p.num i) ((p.denom : Int) * b.limit i) with hlt | heq | hgt
    · rw [h.full i hi hlt, Int.max_eq_right (by omega), Int.mul_sub]
      omega
    · rw [← heq, Int.sub_self]
      simp
    · rw [h.none i hi hgt, Int.max_eq_left (by omega)]
      simp
  have split : (p.denom : Int) * surplus b a =
      total (List.range b.orders) (fun i => (p.denom : Int) * ((a.lots i : Int) * b.limit i)) -
        (p.denom : Int) * (a.sets * b.scale) := by
    unfold surplus; rw [Int.mul_sub, total_scale]
  have assoc : (p.denom : Int) * (a.sets * b.scale) = a.sets * ((p.denom : Int) * b.scale) :=
    Int.mul_left_comm ..
  omega

/-- No feasible allocation has more surplus than a certified one. -/
theorem no_starve_maximizes_surplus (b : Book) (key : Nat → Nat) (p : RatPrice) (a : Allocation)
    (ok : checkNoStarveKktCert b key p a = true) (other : Allocation) (hf : feasible b other = true) :
    surplus b other ≤ surplus b a := by
  have hs := ((checkNoStarveKktCert_iff b key p a).1 ok).simplex
  have hle := weak_duality_rat b other p hs hf
  rw [← no_starve_kkt_implies_optimal_surplus b key p a ok] at hle
  simp only [simplexRat, Bool.and_eq_true, decide_eq_true_eq] at hs
  exact Int.le_of_mul_le_mul_left hle (by have := hs.1.1; omega)

/-- An order whose limit is better than the price is filled whole by every certified allocation. -/
theorem strictly_in_the_money_never_starved (b : Book) (key : Nat → Nat) (p : RatPrice) (a : Allocation)
    (ok : checkNoStarveKktCert b key p a = true) (i : Nat) (hi : i < b.orders)
    (better : quote b p.num i < (p.denom : Int) * b.limit i) : a.lots i = b.capacity i :=
  ((checkNoStarveKktCert_iff b key p a).1 ok).full i hi better

/-- The same as a refusal: whatever the price and the tie order, less than the whole is not certified. -/
theorem underfilled_order_is_refused (b : Book) (key : Nat → Nat) (p : RatPrice) (a : Allocation) (i : Nat)
    (hi : i < b.orders) (better : quote b p.num i < (p.denom : Int) * b.limit i)
    (less : a.lots i < b.capacity i) : checkNoStarveKktCert b key p a = false := by
  cases hc : checkNoStarveKktCert b key p a with
  | false => rfl
  | true => have := strictly_in_the_money_never_starved b key p a hc i hi better; omega

/-! ## One good: nothing is left to choose -/

/-- Every order buys or sells one unit of the good `g` a lot, and no other good. -/
structure OneGood (b : Book) (g : Nat) : Prop where
  good : g < b.outcomes
  unit : ∀ i < b.orders, b.flow i g = 1 ∨ b.flow i g = -1
  alone : ∀ i < b.orders, ∀ j < b.outcomes, j ≠ g → b.flow i j = 0

private theorem marginal_of_ne {b : Book} {key : Nat → Nat} {p : RatPrice} {a a' : Allocation}
    (h : NoStarve b key p a) (h' : NoStarve b key p a') {i : Nat} (hi : i < b.orders)
    (hne : a.lots i ≠ a'.lots i) : Marginal b p i := by
  rcases Int.lt_trichotomy ((p.denom : Int) * b.limit i) (quote b p.num i) with hlt | heq | hgt
  · exact absurd ((h.none i hi hlt).trans (h'.none i hi hlt).symm) hne
  · exact heq
  · exact absurd ((h.full i hi hgt).trans (h'.full i hi hgt).symm) hne

/-- Two certified allocations cannot differ in opposite directions on two orders of the same bundle. -/
private theorem same_bundle_clash {b : Book} {key : Nat → Nat} {p : RatPrice} {a a' : Allocation}
    (distinct : ∀ i < b.orders, ∀ k < b.orders, key i = key k → i = k)
    (h : NoStarve b key p a) (h' : NoStarve b key p a') {i k : Nat} (hi : i < b.orders) (hk : k < b.orders)
    (same : SameBundle b i k) (gi : a'.lots i < a.lots i) (gk : a.lots k < a'.lots k) : False := by
  have mi := marginal_of_ne h h' hi (by omega)
  have mk := marginal_of_ne h h' hk (by omega)
  have ci := h.lots_le hi
  have ck := h'.lots_le hk
  rcases Nat.lt_trichotomy (key i) (key k) with hlt | heq | hgt
  · have := h'.rank i hi k hk mi mk same hlt (by omega)
    omega
  · have := distinct i hi k hk heq
    subst this
    omega
  · have := h.rank k hk i hi mk mi (fun j hj => (same j hj).symm) hgt (by omega)
    omega

/-- Two certified allocations that take the same net amount of the good from the venue: `a` is nowhere further along the good than `a'`. -/
private theorem not_further {b : Book} {g : Nat} (one : OneGood b g) {key : Nat → Nat} {p : RatPrice}
    {a a' : Allocation} (distinct : ∀ i < b.orders, ∀ k < b.orders, key i = key k → i = k)
    (h : NoStarve b key p a) (h' : NoStarve b key p a') (supply : net b a g = net b a' g) (i : Nat) (hi : i < b.orders)
    (pos : 0 < ((a.lots i : Int) - a'.lots i) * b.flow i g) : False := by
  have bundle : ∀ x < b.orders, ∀ y < b.orders, b.flow x g = b.flow y g → SameBundle b x y := by
    intro x hx y hy hxy j hj
    by_cases hjg : j = g
    · rw [hjg, hxy]
    · rw [one.alone x hx j (List.mem_range.1 hj) hjg, one.alone y hy j (List.mem_range.1 hj) hjg]
  have against : ∀ x < b.orders, ∀ y < b.orders, b.flow x g = 1 → b.flow y g = -1 → OppositeBundle b x y := by
    intro x hx y hy hx1 hy1 j hj
    by_cases hjg : j = g
    · rw [hjg, hx1, hy1]; rfl
    · rw [one.alone x hx j (List.mem_range.1 hj) hjg, one.alone y hy j (List.mem_range.1 hj) hjg]; rfl
  have all : ∀ k ∈ List.range b.orders, 0 ≤ ((a.lots k : Int) - a'.lots k) * b.flow k g := by
    intro k hk
    have hk := List.mem_range.1 hk
    apply Classical.byContradiction
    intro neg
    rcases one.unit i hi with fi | fi <;> rcases one.unit k hk with fk | fk <;>
      rw [fi] at pos <;> rw [fk] at neg
    · exact same_bundle_clash distinct h h' hi hk (bundle i hi k hk (fi.trans fk.symm)) (by omega) (by omega)
    · have ci := h.lots_le hi
      have ck := h.lots_le hk
      have := h'.crossing i hi k hk (marginal_of_ne h h' hi (by omega)) (marginal_of_ne h h' hk (by omega))
        (against i hi k hk fi fk)
      omega
    · have ci := h'.lots_le hi
      have ck := h'.lots_le hk
      have := h.crossing k hk i hi (marginal_of_ne h h' hk (by omega)) (marginal_of_ne h h' hi (by omega))
        (against k hk i hi fk fi)
      omega
    · exact same_bundle_clash distinct h h' hk hi (bundle k hk i hi (fk.trans fi.symm)) (by omega) (by omega)
  have further : 0 < net b a g - net b a' g := by
    have e : net b a g - net b a' g =
        total (List.range b.orders) (fun k => ((a.lots k : Int) - a'.lots k) * b.flow k g) := by
      unfold net; rw [← total_sub]
      apply total_congr; intro k _; exact (Int.sub_mul ..).symm
    rw [e]
    exact total_pos _ _ all ⟨i, List.mem_range.2 hi, pos⟩
  omega

/-- On one good with distinct tie keys, the price and the net amount the venue supplies determine every fill. -/
theorem unique_marginal_allocation_on_single_good {b : Book} {g : Nat} (one : OneGood b g) (key : Nat → Nat)
    (distinct : ∀ i < b.orders, ∀ k < b.orders, key i = key k → i = k) (p : RatPrice) (a₁ a₂ : Allocation)
    (supply : net b a₁ g = net b a₂ g) (ok₁ : checkNoStarveKktCert b key p a₁ = true)
    (ok₂ : checkNoStarveKktCert b key p a₂ = true) : ∀ i < b.orders, a₁.lots i = a₂.lots i := by
  have h₁ := (checkNoStarveKktCert_iff b key p a₁).1 ok₁
  have h₂ := (checkNoStarveKktCert_iff b key p a₂).1 ok₂
  intro i hi
  apply Classical.byContradiction
  intro ne
  by_cases pos : 0 < ((a₁.lots i : Int) - a₂.lots i) * b.flow i g
  · exact not_further one distinct h₁ h₂ supply i hi pos
  · refine not_further one distinct h₂ h₁ supply.symm i hi ?_
    rcases one.unit i hi with f | f <;> rw [f] at pos ⊢ <;> omega

/-- For a good with a price the certificate says what the venue supplies: its complete sets. -/
theorem unique_allocation_of_priced_good {b : Book} {g : Nat} (one : OneGood b g) (key : Nat → Nat)
    (distinct : ∀ i < b.orders, ∀ k < b.orders, key i = key k → i = k) (p : RatPrice) (priced : 0 < atN p.num g)
    (a₁ a₂ : Allocation) (sets : a₁.sets = a₂.sets) (ok₁ : checkNoStarveKktCert b key p a₁ = true)
    (ok₂ : checkNoStarveKktCert b key p a₂ = true) : ∀ i < b.orders, a₁.lots i = a₂.lots i :=
  unique_marginal_allocation_on_single_good one key distinct p a₁ a₂
    ((((checkNoStarveKktCert_iff b key p a₁).1 ok₁).priced g one.good priced).trans (sets.trans
      (((checkNoStarveKktCert_iff b key p a₂).1 ok₂).priced g one.good priced).symm)) ok₁ ok₂

/-! ## A ladder: one good against cash -/

structure LadderRow where
  sell : Bool
  limit : Nat
  capacity : Nat
  deriving DecidableEq, Repr

/-- The good is outcome 0, its complement outcome 1. A buyer's limit is the most it pays a lot, a seller's the
least it takes. -/
def ladderBook (scale n : Nat) (row : Nat → LadderRow) : Book where
  outcomes := 2
  orders := n
  scale := scale
  preSupply := fun _ => 0
  preLocked := 0
  limit i := if (row i).sell then -((row i).limit : Int) else (row i).limit
  capacity i := (row i).capacity
  flow i j := if j = 0 then (if (row i).sell then -1 else 1) else 0

theorem ladderBook_oneGood (scale n : Nat) (row : Nat → LadderRow) : OneGood (ladderBook scale n row) 0 where
  good := by simp [ladderBook]
  unit i _ := by
    simp only [ladderBook, ↓reduceIte]
    split
    · exact .inr rfl
    · exact .inl rfl
  alone i _ j _ hj := by simp [ladderBook, hj]

theorem quote_ladder (scale n : Nat) (row : Nat → LadderRow) (p q i : Nat) :
    quote (ladderBook scale n row) [p, q] i = if (row i).sell then -(p : Int) else p := by
  simp only [quote, ladderBook, total, List.range_succ, List.range_zero, atN]
  cases (row i).sell <;> simp

/-- Two marginal orders, one on each side, and no other: matched or both left out, the surplus is the same and
every rule but the crossing rule passes. So that rule is what takes this choice from the clearer. -/
theorem crossing_rule_is_needed :
    let b := ladderBook 10 2 fun i => ⟨i == 1, 5, 1⟩
    let p : RatPrice := ⟨[5, 5], 1⟩
    let matched : Allocation := ⟨fun _ => 1, 0⟩
    let idle : Allocation := ⟨fun _ => 0, 0⟩
    checkNoStarveKktCert b id p matched = true ∧
    (simplexRat b p && feasible b idle && checkPriced b p idle && checkBands b p idle && checkRank b id p idle) =
      true ∧
    checkCrossing b p idle = false ∧ surplus b matched = surplus b idle := by
  kernel_decide

/-- A set minted for nobody: the bands, the tie order and the crossing rule pass, and the surplus is below that of
doing nothing. -/
theorem priced_rule_is_needed :
    let b := ladderBook 10 0 fun _ => ⟨false, 0, 0⟩
    let p : RatPrice := ⟨[5, 5], 1⟩
    let wasteful : Allocation := ⟨fun _ => 0, 1⟩
    (simplexRat b p && feasible b wasteful && checkBands b p wasteful && checkRank b id p wasteful &&
      checkCrossing b p wasteful) = true ∧
    checkPriced b p wasteful = false ∧ surplus b wasteful < surplus b ⟨fun _ => 0, 0⟩ := by
  kernel_decide

/-- Two buyers at the price and one lot to have: the first in the tie order has it. -/
theorem priority_inversion_is_refused :
    let b := ladderBook 10 3 fun i => ⟨i == 2, 5, 1⟩
    let p : RatPrice := ⟨[5, 5], 1⟩
    checkNoStarveKktCert b id p ⟨fun i => if i = 1 then 0 else 1, 0⟩ = true ∧
    checkNoStarveKktCert b id p ⟨fun i => if i = 0 then 0 else 1, 0⟩ = false := by
  kernel_decide

/-- Fills that balance, with an order better than the price left out. -/
theorem starved_order_is_refused :
    let b := ladderBook 10 4 fun i => ⟨i % 2 == 1, if i % 2 == 1 then 4 else 6, 1⟩
    let p : RatPrice := ⟨[5, 5], 1⟩
    feasible b ⟨fun i => if i < 2 then 1 else 0, 0⟩ = true ∧
    checkNoStarveKktCert b id p ⟨fun i => if i < 2 then 1 else 0, 0⟩ = false ∧
    checkNoStarveKktCert b id p ⟨fun _ => 1, 0⟩ = true := by
  kernel_decide

/-! ## The price -/

/-- What a buyer above `p` wants. -/
def lotsAbove (row : Nat → LadderRow) (p i : Nat) : Int :=
  if (row i).sell then 0 else if p < (row i).limit then (row i).capacity else 0

/-- What a seller offers at `p`. -/
def lotsUpTo (row : Nat → LadderRow) (p i : Nat) : Int :=
  if (row i).sell then (if (row i).limit ≤ p then (row i).capacity else 0) else 0

/-- Lots strictly wanted above `p` less those offered up to it. -/
def excess (n : Nat) (row : Nat → LadderRow) (p : Nat) : Int :=
  total (List.range n) (lotsAbove row p) - total (List.range n) (lotsUpTo row p)

theorem excess_antitone (n : Nat) (row : Nat → LadderRow) {p q : Nat} (h : p ≤ q) :
    excess n row q ≤ excess n row p := by
  have hs : 0 ≤ total (List.range n) (fun i =>
      (lotsAbove row p i - lotsUpTo row p i) - (lotsAbove row q i - lotsUpTo row q i)) := by
    apply total_nonneg
    intro i _
    simp only [lotsAbove, lotsUpTo]
    split <;> split <;> split <;> omega
  rw [total_sub, total_sub, total_sub] at hs
  unfold excess
  omega

/-- The price of a ladder: the middle of the whole prices from 0 to `scale` that clear it, the lower of two. They go from
the least at which no more is wanted above than is offered up to it, to the first at which more is offered up to it than
wanted above, or to `scale`. `none` when more is wanted above `scale` than is offered at all. -/
def canonicalClearingPrice (scale n : Nat) (row : Nat → LadderRow) : Option Nat :=
  ((List.range (scale + 1)).find? fun p => decide (excess n row p ≤ 0)).map fun least =>
    (least + ((List.range scale).find? fun p => decide (excess n row p < 0)).getD scale) / 2

/-- The two ends, each by itself and its neighbour. -/
theorem canonicalClearingPrice_of_ends {scale n least greatest : Nat} {row : Nat → LadderRow}
    (l1 : least ≤ scale) (l2 : excess n row least ≤ 0) (l3 : least = 0 ∨ 0 < excess n row (least - 1))
    (g1 : greatest ≤ scale) (g2 : greatest = 0 ∨ 0 ≤ excess n row (greatest - 1))
    (g3 : greatest = scale ∨ excess n row greatest < 0) :
    canonicalClearingPrice scale n row = some ((least + greatest) / 2) := by
  have hl : (List.range (scale + 1)).find? (fun p => decide (excess n row p ≤ 0)) = some least := by
    rw [List.find?_range_eq_some]
    refine ⟨by simpa using l2, List.mem_range.2 (by omega), fun j hj => ?_⟩
    have := excess_antitone n row (show j ≤ least - 1 by omega)
    have : ¬ excess n row j ≤ 0 := by omega
    simpa using this
  have before : ∀ j < greatest, ¬ excess n row j < 0 := fun j hj => by
    have := excess_antitone n row (show j ≤ greatest - 1 by omega)
    omega
  have hg : ((List.range scale).find? fun p => decide (excess n row p < 0)).getD scale = greatest := by
    by_cases he : greatest = scale
    · rw [List.find?_eq_none.2 (fun j hj => by simpa using before j (he ▸ List.mem_range.1 hj))]
      exact he.symm
    · have : (List.range scale).find? (fun p => decide (excess n row p < 0)) = some greatest := by
        rw [List.find?_range_eq_some]
        exact ⟨by simpa using g3.resolve_left he, List.mem_range.2 (by omega), fun j hj => by simpa using before j hj⟩
      rw [this]; rfl
  unfold canonicalClearingPrice
  rw [hl, hg]; rfl

/-- **The fills are the same at every price that clears.** At two certified prices, as many lots bought as sold at each, every
order has the same: going up, no buyer gets more and no seller sells less. -/
theorem fills_same_at_every_price {scale n p q p' q' : Nat} {row : Nat → LadderRow} {key : Nat → Nat} {a a' : Allocation}
    (h : NoStarve (ladderBook scale n row) key ⟨[p, q], 1⟩ a) (h' : NoStarve (ladderBook scale n row) key ⟨[p', q'], 1⟩ a')
    (bal : net (ladderBook scale n row) a 0 = 0) (bal' : net (ladderBook scale n row) a' 0 = 0) (lt : p < p') :
    ∀ i < n, a.lots i = a'.lots i := by
  have all : ∀ i ∈ List.range n, 0 ≤ ((a.lots i : Int) - a'.lots i) * (ladderBook scale n row).flow i 0 := by
    intro i hi
    have hi : i < (ladderBook scale n row).orders := List.mem_range.1 hi
    have c := h.lots_le hi
    have c' := h'.lots_le hi
    have f := h.full i hi
    have z := h.none i hi
    have f' := h'.full i hi
    have z' := h'.none i hi
    simp only [quote_ladder] at f z f' z'
    simp only [ladderBook, ↓reduceIte] at c c' f z f' z' ⊢
    cases hs : (row i).sell <;> simp only [hs, Bool.false_eq_true, ↓reduceIte] at f z f' z' ⊢ <;> omega
  intro i hi
  apply Classical.byContradiction
  intro ne
  have pos : 0 < total (List.range n) (fun i => ((a.lots i : Int) - a'.lots i) * (ladderBook scale n row).flow i 0) := by
    refine total_pos _ _ all ⟨i, List.mem_range.2 hi, ?_⟩
    have := all i (List.mem_range.2 hi)
    simp only [ladderBook, ↓reduceIte] at this ⊢
    cases hs : (row i).sell <;> simp only [hs, Bool.false_eq_true, ↓reduceIte] at this ⊢ <;> omega
  have e : total (List.range n) (fun i => ((a.lots i : Int) - a'.lots i) * (ladderBook scale n row).flow i 0) =
      net (ladderBook scale n row) a 0 - net (ladderBook scale n row) a' 0 := by
    unfold net; rw [← total_sub]
    apply total_congr; intro k _; exact Int.sub_mul ..
  omega

/-! ## The window of the log -/

/-- An order as the log has it. -/
structure SequencedOrder where
  logSeq : BitVec 64
  ticketId : Hash256
  market : BitVec 64
  sell : Bool
  limit : BitVec 64
  capacity : BitVec 64
  deriving DecidableEq, Repr

def pair (a b : Hash256) : Block64 :=
  (a.1, a.2.1, a.2.2.1, a.2.2.2, b.1, b.2.1, b.2.2.1, b.2.2.2)

theorem pair_inj {a b c d : Hash256} (h : pair a b = pair c d) : a = c ∧ b = d := by
  obtain ⟨a0, a1, a2, a3⟩ := a
  obtain ⟨b0, b1, b2, b3⟩ := b
  obtain ⟨c0, c1, c2, c3⟩ := c
  obtain ⟨d0, d1, d2, d3⟩ := d
  simp only [pair, Prod.mk.injEq] at h ⊢
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := h
  exact ⟨⟨h0, h1, h2, h3⟩, h4, h5, h6, h7⟩

def sideWord (sell : Bool) : BitVec 64 := if sell then 1#64 else 0#64

/-- `"SSQORDR1"`, little-endian. -/
def domOrder : BitVec 64 := 0x315244524F515353#64

def bodyBlock (o : SequencedOrder) : Block64 :=
  (domOrder, o.logSeq, o.market, sideWord o.sell, o.limit, 0#64, 0#64, 0#64)

/-- The last block of an entry taken in: the tag 1, its amount, the kind of an order (4), zero. -/
def entryTail (o : SequencedOrder) : Hash256 := (1#64, o.capacity, 4#64, 0#64)

/-- The chain after an entry: its three blocks `to`, `data` and `(tag, n, kind, 0)`, one compression each. -/
def entryStep (H : Sponge64) (x : Hash256) (o : SequencedOrder) : Hash256 :=
  H (pair (H (pair (H (pair x o.ticketId)) (H (bodyBlock o)))) (entryTail o))

/-- The chain over the orders of a window, from the chain before it. -/
def foldOrderWindow (H : Sponge64) (prevChain : Hash256) (orders : List SequencedOrder) : Hash256 :=
  orders.foldl (entryStep H) prevChain

def entryBlocks (H : Sponge64) (x : Hash256) (o : SequencedOrder) : List Block64 :=
  [bodyBlock o, pair x o.ticketId, pair (H (pair x o.ticketId)) (H (bodyBlock o)),
    pair (H (pair (H (pair x o.ticketId)) (H (bodyBlock o)))) (entryTail o)]

/-- The blocks `foldOrderWindow` hashes. -/
def windowBlocks (H : Sponge64) : Hash256 → List SequencedOrder → List Block64
  | _, [] => []
  | x, o :: os => entryBlocks H x o ++ windowBlocks H (entryStep H x o) os

private theorem order_ext {o o' : SequencedOrder} (hb : bodyBlock o = bodyBlock o')
    (ht : o.ticketId = o'.ticketId) (he : entryTail o = entryTail o') : o = o' := by
  obtain ⟨s, t, m, d, l, c⟩ := o
  obtain ⟨s', t', m', d', l', c'⟩ := o'
  simp only [bodyBlock, entryTail, Prod.mk.injEq] at hb ht he
  obtain ⟨_, rfl, rfl, hd, rfl, _⟩ := hb
  obtain ⟨_, rfl, _⟩ := he
  subst ht
  have : d = d' := by cases d <;> cases d' <;> first | rfl | exact absurd hd (by decide)
  rw [this]

theorem entryStep_binds (H : Sponge64) (x y : Hash256) (o o' : SequencedOrder)
    (h : entryStep H x o = entryStep H y o') :
    (x = y ∧ o = o') ∨ CollisionAmong H (fun b => b ∈ entryBlocks H x o ∨ b ∈ entryBlocks H y o') := by
  by_cases h3 : pair (H (pair (H (pair x o.ticketId)) (H (bodyBlock o)))) (entryTail o) =
      pair (H (pair (H (pair y o'.ticketId)) (H (bodyBlock o')))) (entryTail o')
  · obtain ⟨e2, et⟩ := pair_inj h3
    by_cases h2 : pair (H (pair x o.ticketId)) (H (bodyBlock o)) = pair (H (pair y o'.ticketId)) (H (bodyBlock o'))
    · obtain ⟨e1, e0⟩ := pair_inj h2
      by_cases h1 : pair x o.ticketId = pair y o'.ticketId
      · obtain ⟨ex, eo⟩ := pair_inj h1
        by_cases h0 : bodyBlock o = bodyBlock o'
        · exact .inl ⟨ex, order_ext h0 eo et⟩
        · exact .inr ⟨_, _, .inl (by simp [entryBlocks]), .inr (by simp [entryBlocks]), h0, e0⟩
      · exact .inr ⟨_, _, .inl (by simp [entryBlocks]), .inr (by simp [entryBlocks]), h1, e1⟩
    · exact .inr ⟨_, _, .inl (by simp [entryBlocks]), .inr (by simp [entryBlocks]), h2, e2⟩
  · exact .inr ⟨_, _, .inl (by simp [entryBlocks]), .inr (by simp [entryBlocks]), h3, h⟩

theorem CollisionAmong.mono {H : Sponge64} {P Q : Block64 → Prop} (hPQ : ∀ b, P b → Q b)
    (h : CollisionAmong H P) : CollisionAmong H Q := by
  obtain ⟨b₁, b₂, h₁, h₂, hne, he⟩ := h
  exact ⟨b₁, b₂, hPQ _ h₁, hPQ _ h₂, hne, he⟩

/-- Chains of equally many orders that end alike began alike and took the same orders, or two different blocks
among those hashed have one digest. -/
theorem foldOrderWindow_binds (H : Sponge64) : ∀ (os os' : List SequencedOrder) (x y : Hash256),
    os.length = os'.length → foldOrderWindow H x os = foldOrderWindow H y os' →
    (x = y ∧ os = os') ∨ CollisionAmong H (fun b => b ∈ windowBlocks H x os ∨ b ∈ windowBlocks H y os')
  | [], [], _, _, _, h => .inl ⟨h, rfl⟩
  | [], _ :: _, _, _, hl, _ => by simp at hl
  | _ :: _, [], _, _, hl, _ => by simp at hl
  | o :: os, o' :: os', x, y, hl, h => by
    rcases foldOrderWindow_binds H os os' (entryStep H x o) (entryStep H y o') (by simpa using hl) h with
      ⟨hs, rfl⟩ | hc
    · rcases entryStep_binds H x y o o' hs with ⟨rfl, rfl⟩ | hc
      · exact .inl ⟨rfl, rfl⟩
      · exact .inr (CollisionAmong.mono (fun b hb => by
          simp only [windowBlocks, List.mem_append]
          exact hb.imp .inl .inl) hc)
    · exact .inr (CollisionAmong.mono (fun b hb => by
        simp only [windowBlocks, List.mem_append]
        exact hb.imp .inr .inr) hc)

/-- The orders are those numbered `settled, settled + 1, .., next - 1`, and at most `2^32` of them. -/
def windowOk (settled next : Nat) (orders : List SequencedOrder) : Bool :=
  decide (orders.map (·.logSeq.toNat) = List.range' settled (next - settled) ∧ next - settled ≤ 2 ^ 32)

theorem windowOk_length {settled next : Nat} {orders : List SequencedOrder}
    (h : windowOk settled next orders = true) : orders.length = next - settled := by
  simp only [windowOk, decide_eq_true_eq] at h
  simpa using congrArg List.length h.1

theorem windowOk_seq {settled next : Nat} {orders : List SequencedOrder}
    (h : windowOk settled next orders = true) {i : Nat} {o : SequencedOrder} (ho : orders[i]? = some o) :
    o.logSeq.toNat = settled + i := by
  have hl := windowOk_length h
  obtain ⟨hi, _⟩ := List.getElem?_eq_some_iff.1 ho
  simp only [windowOk, decide_eq_true_eq] at h
  have e := congrArg (fun l => l[i]?) h.1
  simp only [List.getElem?_map, ho, Option.map_some] at e
  rw [List.getElem?_range' (by omega)] at e
  simpa using e

/-! ## The tie order -/

/-- A ticket's draw against the beacon of its batch. -/
def tieDraw (H : Sponge64) (beacon ticketId : Hash256) : Hash256 := H (pair ticketId beacon)

/-- The place of an order among those tied with it, lower first: 32 bits of its draw, then its place in the window.
Whoever orders the log does not know the draws, and the place in the window makes the keys distinct. -/
def tieKey (settled : Nat) (logSeq : BitVec 64) (draw : Hash256) : Nat :=
  draw.1.toNat / 2 ^ 32 * 2 ^ 32 + (logSeq.toNat - settled)

theorem tieKey_lt {settled : Nat} {logSeq : BitVec 64} {draw : Hash256} (h : logSeq.toNat - settled < 2 ^ 32) :
    tieKey settled logSeq draw < 2 ^ 64 := by
  have := draw.1.isLt
  unfold tieKey
  omega

/-! ## Settling a window -/

/-- The row of an order in the book of `market`. An order of another market has no capacity there. -/
def SequencedOrder.row (market : BitVec 64) (o : SequencedOrder) : LadderRow :=
  ⟨o.sell, o.limit.toNat, if o.market = market then o.capacity.toNat else 0⟩

def rowAt (market : BitVec 64) (orders : List SequencedOrder) (i : Nat) : LadderRow :=
  (orders[i]?.map (SequencedOrder.row market)).getD ⟨false, 0, 0⟩

def windowBook (market scale : BitVec 64) (orders : List SequencedOrder) : Book :=
  ladderBook scale.toNat orders.length (rowAt market orders)

def windowKey (H : Sponge64) (settled : Nat) (beacon : Hash256) (orders : List SequencedOrder) (i : Nat) : Nat :=
  (orders[i]?.map fun o => tieKey settled o.logSeq (tieDraw H beacon o.ticketId)).getD 0

theorem windowKey_distinct {H : Sponge64} {settled next : Nat} {beacon : Hash256} {orders : List SequencedOrder}
    (h : windowOk settled next orders = true) {i k : Nat} (hi : i < orders.length) (hk : k < orders.length)
    (e : windowKey H settled beacon orders i = windowKey H settled beacon orders k) : i = k := by
  have hl := windowOk_length h
  have si := windowOk_seq h (List.getElem?_eq_getElem hi)
  have sk := windowOk_seq h (List.getElem?_eq_getElem hk)
  simp only [windowOk, decide_eq_true_eq] at h
  simp only [windowKey, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hk, Option.map_some,
    Option.getD_some, tieKey, si, sk] at e
  omega

/-- What a clearer hands in: the price of the good and the lots of each order. -/
structure Settlement where
  price : BitVec 64
  lots : List (BitVec 64)
  deriving DecidableEq, Repr

def Settlement.ratPrice (scale : BitVec 64) (s : Settlement) : RatPrice :=
  ⟨[s.price.toNat, scale.toNat - s.price.toNat], 1⟩

def Settlement.lotsAt (s : Settlement) (i : Nat) : BitVec 64 := (s.lots[i]?).getD 0#64

def Settlement.allocation (s : Settlement) : Allocation := ⟨fun i => (s.lotsAt i).toNat, 0⟩

/-- The lots bought, which are the lots sold. -/
def Settlement.volume (market : BitVec 64) (orders : List SequencedOrder) (s : Settlement) : Int :=
  total (List.range orders.length) fun i => if (rowAt market orders i).sell then 0 else (s.lotsAt i).toNat

/-- A settlement of the window `settled .. next` of the log whose chain is `chain`, at the price the window decides. As many
lots are bought as sold, also when the good is free. -/
def checkWindow (H : Sponge64) (settled next : Nat) (prevChain chain beacon : Hash256) (market scale : BitVec 64)
    (orders : List SequencedOrder) (s : Settlement) : Bool :=
  windowOk settled next orders && decide (foldOrderWindow H prevChain orders = chain) &&
    decide (s.lots.length = orders.length) &&
    checkNoStarveKktCert (windowBook market scale orders) (windowKey H settled beacon orders) (s.ratPrice scale)
      s.allocation && decide (net (windowBook market scale orders) s.allocation 0 = 0) &&
    decide (canonicalClearingPrice scale.toNat orders.length (rowAt market orders) = some s.price.toNat)

/-- Whatever orders a clearer shows, they are the ones in the log, or there is a collision. -/
theorem window_is_the_log (H : Sponge64) (settled next : Nat) (prevChain beacon : Hash256)
    (market scale : BitVec 64) (log orders : List SequencedOrder) (s : Settlement)
    (hlog : windowOk settled next log = true)
    (ok : checkWindow H settled next prevChain (foldOrderWindow H prevChain log) beacon market scale orders s = true) :
    orders = log ∨ CollisionAmong H
      (fun b => b ∈ windowBlocks H prevChain orders ∨ b ∈ windowBlocks H prevChain log) := by
  simp only [checkWindow, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨hw, hc⟩, _⟩, _⟩, _⟩, _⟩ := ok
  exact (foldOrderWindow_binds H orders log prevChain prevChain
    ((windowOk_length hw).trans (windowOk_length hlog).symm) hc).imp_left (·.2)

/-- A buy order of the log above the price, and a sell order below it, is filled whole by every settlement that is
accepted, or there is a collision among the blocks of the two windows. -/
theorem logged_order_never_starved (H : Sponge64) (settled next : Nat) (prevChain beacon : Hash256)
    (market scale : BitVec 64) (log orders : List SequencedOrder) (s : Settlement)
    (hlog : windowOk settled next log = true)
    (ok : checkWindow H settled next prevChain (foldOrderWindow H prevChain log) beacon market scale orders s = true)
    (i : Nat) (o : SequencedOrder) (ho : log[i]? = some o) (hm : o.market = market)
    (better : if o.sell then o.limit.toNat < s.price.toNat else s.price.toNat < o.limit.toNat) :
    s.lots[i]? = some o.capacity ∨ CollisionAmong H
      (fun b => b ∈ windowBlocks H prevChain orders ∨ b ∈ windowBlocks H prevChain log) := by
  refine (window_is_the_log H settled next prevChain beacon market scale log orders s hlog ok).imp_left ?_
  rintro rfl
  simp only [checkWindow, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨_, hlen⟩, hk⟩, _⟩, _⟩ := ok
  obtain ⟨hi, _⟩ := List.getElem?_eq_some_iff.1 ho
  have hrow : rowAt market orders i = ⟨o.sell, o.limit.toNat, o.capacity.toNat⟩ := by
    simp [rowAt, ho, SequencedOrder.row, hm]
  have hf := strictly_in_the_money_never_starved _ _ _ _ hk i hi (by
    simp only [windowBook, Settlement.ratPrice]
    rw [quote_ladder]
    simp only [ladderBook, hrow]
    cases hs : o.sell <;> simp only [hs, Bool.false_eq_true, ↓reduceIte] at better ⊢ <;> omega)
  have hi' : i < s.lots.length := by omega
  simp only [windowBook, ladderBook, hrow, Settlement.allocation, Settlement.lotsAt,
    List.getElem?_eq_getElem hi', Option.getD_some] at hf
  rw [List.getElem?_eq_getElem hi', BitVec.eq_of_toNat_eq hf]

/-- **The log leaves nothing to choose.** Two settlements of one window of the log, accepted, have the same price and the same
fills, or there is a collision among the blocks of the two windows. -/
theorem window_settlement_unique (H : Sponge64) (settled next : Nat) (prevChain chain beacon : Hash256)
    (market scale : BitVec 64) (orders₁ orders₂ : List SequencedOrder) (s₁ s₂ : Settlement)
    (ok₁ : checkWindow H settled next prevChain chain beacon market scale orders₁ s₁ = true)
    (ok₂ : checkWindow H settled next prevChain chain beacon market scale orders₂ s₂ = true) :
    (orders₁ = orders₂ ∧ s₁ = s₂) ∨ CollisionAmong H
      (fun b => b ∈ windowBlocks H prevChain orders₁ ∨ b ∈ windowBlocks H prevChain orders₂) := by
  simp only [checkWindow, Bool.and_eq_true, decide_eq_true_eq] at ok₁ ok₂
  obtain ⟨⟨⟨⟨⟨w₁, c₁⟩, l₁⟩, k₁⟩, n₁⟩, p₁⟩ := ok₁
  obtain ⟨⟨⟨⟨⟨w₂, c₂⟩, l₂⟩, k₂⟩, n₂⟩, p₂⟩ := ok₂
  refine (foldOrderWindow_binds H orders₁ orders₂ prevChain prevChain
    ((windowOk_length w₁).trans (windowOk_length w₂).symm) (c₁.trans c₂.symm)).imp_left ?_
  rintro ⟨_, rfl⟩
  refine ⟨rfl, ?_⟩
  have samePrice : s₁.price = s₂.price := BitVec.eq_of_toNat_eq (Option.some.inj (p₁.symm.trans p₂))
  have hp : s₂.ratPrice scale = s₁.ratPrice scale := by simp [Settlement.ratPrice, samePrice]
  rw [hp] at k₂
  have hu := unique_marginal_allocation_on_single_good (ladderBook_oneGood _ _ _) _
    (fun i hi k hk e => windowKey_distinct w₁ hi hk e) _ s₁.allocation s₂.allocation (n₁.trans n₂.symm) k₁ k₂
  have hlots : s₁.lots = s₂.lots := by
    apply List.ext_getElem (by omega)
    intro i h₁ h₂
    have := hu i (show i < orders₁.length by omega)
    simp only [Settlement.allocation, Settlement.lotsAt, List.getElem?_eq_getElem h₁,
      List.getElem?_eq_getElem h₂, Option.getD_some] at this
    exact BitVec.eq_of_toNat_eq this
  obtain ⟨_, _⟩ := s₁
  obtain ⟨_, _⟩ := s₂
  simp only at samePrice hlots
  rw [samePrice, hlots]

/-! ## The rules row by row -/

/-- The rule for one order whose good is worth `hi` to it and costs it `lo`. At the price its side is full (`all`), or
it is on the side that has room (`some`), where the cut `T` in the tie order says who has something. -/
def Band (lo hi fill cap key T : Nat) (all some : Prop) : Prop :=
  (lo < hi ∧ fill = cap) ∨ (hi < lo ∧ fill = 0) ∨
    (lo = hi ∧ ((all ∧ fill = cap) ∨ (some ∧ ((key < T ∧ fill = cap) ∨ key = T ∨ (T < key ∧ fill = 0)))))

/-- One cut in the tie order, on one side of the book, gives the certificate of a ladder. -/
theorem noStarve_of_bands {n scale d p q mode T : Nat} {row : Nat → LadderRow} {key lots : Nat → Nat}
    (hd : 0 < d) (hsum : p + q = d * scale)
    (balance : total (List.range n) (fun i => (lots i : Int) * (if (row i).sell then -1 else 1)) = 0)
    (cap : ∀ i < n, lots i ≤ (row i).capacity)
    (buy : ∀ i < n, (row i).sell = false →
      Band p (d * (row i).limit) (lots i) (row i).capacity (key i) T (mode = 0) (mode = 1))
    (sell : ∀ i < n, (row i).sell = true →
      Band (d * (row i).limit) p (lots i) (row i).capacity (key i) T (mode = 1) (mode = 0)) :
    NoStarve (ladderBook scale n row) key ⟨[p, q], d⟩ ⟨lots, 0⟩ := by
  have net0 : ∀ j < 2, net (ladderBook scale n row) ⟨lots, 0⟩ j = 0 := by
    intro j hj
    simp only [net, ladderBook]
    by_cases h0 : j = 0
    · simp only [h0, ↓reduceIte]; exact balance
    · simp only [h0, ↓reduceIte, Int.mul_zero]; exact total_zero _
  have worth : ∀ i, (d : Int) * (ladderBook scale n row).limit i =
      if (row i).sell then -((d * (row i).limit : Nat) : Int) else ((d * (row i).limit : Nat) : Int) := by
    intro i
    simp only [ladderBook]
    cases (row i).sell <;> simp [Int.mul_neg]
  have marginal : ∀ i, Marginal (ladderBook scale n row) ⟨[p, q], d⟩ i → d * (row i).limit = p := by
    intro i h
    unfold Marginal at h
    rw [worth, quote_ladder] at h
    cases hs : (row i).sell <;> simp only [hs, Bool.false_eq_true, ↓reduceIte] at h <;> omega
  have at0 : (0 : Nat) ∈ List.range (ladderBook scale n row).outcomes := by simp [ladderBook]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [simplexRat, ladderBook, Bool.and_eq_true, decide_eq_true_eq, List.all_cons, List.all_nil,
      Bool.and_true, List.length_cons, List.length_nil]
    refine ⟨⟨hd, trivial, ?_⟩, decide_eq_true (Nat.le.intro hsum),
      decide_eq_true (Nat.le.intro ((Nat.add_comm q p).trans hsum))⟩
    simp only [total, List.range_succ, List.range_zero, atN, List.nil_append, List.cons_append, List.map_cons,
      List.map_nil, List.sum_cons, List.sum_nil, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
    have : ((p + q : Nat) : Int) = ((d * scale : Nat) : Int) := by rw [hsum]
    rw [Int.natCast_mul] at this
    omega
  · simp only [feasible, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
    refine ⟨fun i hi => cap i (List.mem_range.1 hi), fun j hj => ?_⟩
    rw [net0 j (List.mem_range.1 hj)]
    exact Int.le_refl _
  · intro j hj _
    exact net0 j hj
  · intro i hi h
    simp only at h ⊢
    rw [worth, quote_ladder] at h
    cases hs : (row i).sell <;> simp only [hs, Bool.false_eq_true, ↓reduceIte] at h
    · have := buy i hi hs; unfold Band at this; simp only [ladderBook]; omega
    · have := sell i hi hs; unfold Band at this; simp only [ladderBook]; omega
  · intro i hi h
    simp only at h ⊢
    rw [worth, quote_ladder] at h
    cases hs : (row i).sell <;> simp only [hs, Bool.false_eq_true, ↓reduceIte] at h
    · have := buy i hi hs; unfold Band at this; omega
    · have := sell i hi hs; unfold Band at this; omega
  · intro i hi k hk mi mk same hkey hpos
    have mi := marginal i mi
    have mk := marginal k mk
    have f := same 0 at0
    simp only [ladderBook, ↓reduceIte] at f ⊢
    simp only at hpos
    cases hs : (row i).sell <;> cases ht : (row k).sell <;>
      simp only [hs, ht, Bool.false_eq_true, ↓reduceIte] at f
    · have h1 := buy i hi hs; have h2 := buy k hk ht; unfold Band at h1 h2; omega
    · omega
    · omega
    · have h1 := sell i hi hs; have h2 := sell k hk ht; unfold Band at h1 h2; omega
  · intro i hi k hk mi mk opp
    have mi := marginal i mi
    have mk := marginal k mk
    have f := opp 0 at0
    simp only [ladderBook, ↓reduceIte] at f ⊢
    cases hs : (row i).sell <;> cases ht : (row k).sell <;>
      simp only [hs, ht, Bool.false_eq_true, ↓reduceIte] at f
    · omega
    · have h1 := buy i hi hs; have h2 := sell k hk ht; unfold Band at h1 h2; omega
    · have h1 := sell i hi hs; have h2 := buy k hk ht; unfold Band at h1 h2; omega
    · omega

/-! ## One compression as rows

`ts12` is the compression of the log's chain: a 64-byte message as one block of 12-round TurboSHAKE256, 32 bytes out. -/

/-- The block of a 64-byte message: its words, the domain byte after them and the last bit of the rate. -/
def blockState (m : Block64) (j : Nat) : BitVec 64 :=
  [m.1, m.2.1, m.2.2.1, m.2.2.2.1, m.2.2.2.2.1, m.2.2.2.2.2.1, m.2.2.2.2.2.2.1, m.2.2.2.2.2.2.2, 0x1F#64, 0#64, 0#64, 0#64,
    0#64, 0#64, 0#64, 0#64, 0x8000000000000000#64].getD j 0#64

def ts12 : Sponge64 := fun m =>
  let out := keccakP12 (blockState m)
  (out 0, out 1, out 2, out 3)

private theorem val_word (w : Nat → BitVec 64) (i : Nat) : (Op.word i).val w = w i := eval_word w i
private theorem val_const (w : Nat → BitVec 64) (c : BitVec 64) : (Op.const c).val w = c := rfl

/-- The operands of a block, for the eight of its message. -/
def blockOps (m : List Op) (j : Nat) : Op :=
  (m ++ [Op.const 0x1F#64, .const 0#64, .const 0#64, .const 0#64, .const 0#64, .const 0#64, .const 0#64, .const 0#64,
    .const 0x8000000000000000#64]).getD j (.const 0#64)

/-- 325 rows over the 325 words from `base` on: the block of `m`, and the 12 rounds. The digest is at `base + 300`. -/
def hashRows (base : Nat) (m : List Op) : List SlabAndRow :=
  (List.range 25).map (fun j => ⟨SlabLin.zero, SlabLin.zero, (SlabLin.word (base + j)).xor (blockOps m j).lin⟩) ++
    emitTurboShake12OneBlock base

/-- Four words in a row. -/
def quadAt (w : Nat → BitVec 64) (i : Nat) : Hash256 := (w i, w (i + 1), w (i + 2), w (i + 3))

def quad (i : Nat) : List Op := [.word i, .word (i + 1), .word (i + 2), .word (i + 3)]

theorem ts12_of_rows {base : Nat} {o0 o1 o2 o3 o4 o5 o6 o7 : Op} {w : Nat → BitVec 64}
    (h : ∀ r ∈ hashRows base [o0, o1, o2, o3, o4, o5, o6, o7], r.Sat w) :
    quadAt w (base + 300) =
      ts12 (o0.val w, o1.val w, o2.val w, o3.val w, o4.val w, o5.val w, o6.val w, o7.val w) := by
  have h0 : ∀ j, j < 25 → w (base + j) =
      blockState (o0.val w, o1.val w, o2.val w, o3.val w, o4.val w, o5.val w, o6.val w, o7.val w) j := by
    intro j hj
    have hr := h _ (List.mem_append.2 (.inl (List.mem_map.2 ⟨j, List.mem_range.2 hj, rfl⟩)))
    have e := (eqLin_sat_iff w _ _).1 hr
    rw [eval_word] at e
    rw [e]
    show (blockOps _ j).val w = _
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨
      j = 13 ∨ j = 14 ∨ j = 15 ∨ j = 16 ∨ j = 17 ∨ j = 18 ∨ j = 19 ∨ j = 20 ∨ j = 21 ∨ j = 22 ∨ j = 23 ∨ j = 24 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  have hout := turboShake12OneBlock_out base w fun r hr => h r (List.mem_append.2 (.inr hr))
  have out : ∀ i, i < 25 → w (base + 300 + i) = keccakP12
      (blockState (o0.val w, o1.val w, o2.val w, o3.val w, o4.val w, o5.val w, o6.val w, o7.val w)) i := fun i hi =>
    (hout i hi).trans (keccakRounds_congr h0 12 i hi)
  simp only [quadAt, ts12]
  rw [← out 0 (by decide), ← out 1 (by decide), ← out 2 (by decide), ← out 3 (by decide)]

/-! ## The circuit

Public words: `scale, price, volume, verdict, settled, market`, then four each of the chain before the window, the chain after
it and the beacon. Private: the price of the complement, which side has room (`mode` 0: the buyers at the price are full; 1: the
sellers), the cut, the two ends of the prices that clear with their sum, twice the price and the price before each end; for each
order its words; ten columns of running sums, of the lots bought and sold and of what is wanted above and offered up to four
prices; and five compressions an order. -/

def statementN : Nat := 18
def prevW : Nat := 6
def chainW : Nat := 10
def beaconW : Nat := 14
def modeW : Nat := 19
def cutW : Nat := 20
def leastW : Nat := 21
def greatestW : Nat := 22

/-- Word `c` of order `i`. -/
def orderW (i c : Nat) : Nat := 27 + 12 * i + c
def sideW (i : Nat) : Nat := orderW i 0
def limitW (i : Nat) : Nat := orderW i 1
/-- What it may get in this market. -/
def capW (i : Nat) : Nat := orderW i 2
def lotsW (i : Nat) : Nat := orderW i 3
def keyW (i : Nat) : Nat := orderW i 4
def seqW (i : Nat) : Nat := orderW i 5
def marketW (i : Nat) : Nat := orderW i 6
/-- What it has in the log. -/
def amountW (i : Nat) : Nat := orderW i 7
def ticketW (i : Nat) : Nat := orderW i 8

/-- Column `c` of the running sums after `k` orders. -/
def sumW (n c k : Nat) : Nat := 27 + 12 * n + (n + 1) * c + k
def hashBase (n : Nat) : Nat := 27 + 12 * n + 10 * (n + 1)
/-- Compression `b` of order `i`. -/
def hashW (n i b : Nat) : Nat := hashBase n + 325 * (5 * i + b)
def baseN (n : Nat) : Nat := hashBase n + 1625 * n

/-- Where the chain is after `k` orders. -/
def linkW (n : Nat) : Nat → Nat
  | 0 => prevW
  | k + 1 => hashW n k 3 + 300

/-- The four prices something is counted at: the ends, and the price before each. -/
def pointW (j : Nat) : Nat := [leastW, 25, greatestW, 26].getD j 0

def headRow (n : Nat) : MuxRow where
  common := [.add (.word 1) (.word 18) (.word 0), .eq (.word 3) (.const 1#64),
    .eq (.word (sumW n 0 0)) (.const 0#64), .eq (.word (sumW n 1 0)) (.const 0#64),
    .eq (.word (sumW n 0 n)) (.word 2), .eq (.word (sumW n 1 n)) (.word 2),
    .eq (.word chainW) (.word (linkW n n)), .eq (.word (chainW + 1)) (.word (linkW n n + 1)),
    .eq (.word (chainW + 2)) (.word (linkW n n + 2)), .eq (.word (chainW + 3)) (.word (linkW n n + 3))]
  kinds := []

/-- The price is the middle of the two ends. -/
def middleRow : MuxRow where
  common := [.le (.word leastW) (.word 0), .le (.word greatestW) (.word 0),
    .add (.word leastW) (.word greatestW) (.word 23), .add (.word 1) (.word 1) (.word 24)]
  kinds := [[.eq (.word 23) (.word 24)], [.add (.word 24) (.const 1#64) (.word 23)]]

def leastRow (n : Nat) : MuxRow where
  common := [.le (.word (sumW n 2 n)) (.word (sumW n 3 n))]
  kinds := [[.eq (.word leastW) (.const 0#64)],
    [.add (.word 25) (.const 1#64) (.word leastW), .lt (.word (sumW n 5 n)) (.word (sumW n 4 n))]]

def greatestRow (n : Nat) : MuxRow where
  common := []
  kinds := [[.eq (.word greatestW) (.word 0)], [.lt (.word (sumW n 6 n)) (.word (sumW n 7 n))]]

def beforeGreatestRow (n : Nat) : MuxRow where
  common := []
  kinds := [[.eq (.word greatestW) (.const 0#64)],
    [.add (.word 26) (.const 1#64) (.word greatestW), .le (.word (sumW n 9 n)) (.word (sumW n 8 n))]]

/-- The sums at price `j` begin at zero. -/
def startRow (n j : Nat) : MuxRow where
  common := [.eq (.word (sumW n (2 + 2 * j) 0)) (.const 0#64), .eq (.word (sumW n (3 + 2 * j) 0)) (.const 0#64)]
  kinds := []

def sumRow (n i : Nat) : MuxRow where
  common := [.le (.word (lotsW i)) (.word (capW i))]
  kinds := [
    [.eq (.word (sideW i)) (.const 0#64), .add (.word (sumW n 0 i)) (.word (lotsW i)) (.word (sumW n 0 (i + 1))),
      .eq (.word (sumW n 1 (i + 1))) (.word (sumW n 1 i))],
    [.eq (.word (sideW i)) (.const 1#64), .add (.word (sumW n 1 i)) (.word (lotsW i)) (.word (sumW n 1 (i + 1))),
      .eq (.word (sumW n 0 (i + 1))) (.word (sumW n 0 i))]]

/-- What order `i` adds at price `j`. -/
def countRow (n j i : Nat) : MuxRow where
  common := []
  kinds := [
    [.eq (.word (sideW i)) (.const 0#64), .lt (.word (pointW j)) (.word (limitW i)),
      .add (.word (sumW n (2 + 2 * j) i)) (.word (capW i)) (.word (sumW n (2 + 2 * j) (i + 1))),
      .eq (.word (sumW n (3 + 2 * j) (i + 1))) (.word (sumW n (3 + 2 * j) i))],
    [.eq (.word (sideW i)) (.const 0#64), .le (.word (limitW i)) (.word (pointW j)),
      .eq (.word (sumW n (2 + 2 * j) (i + 1))) (.word (sumW n (2 + 2 * j) i)),
      .eq (.word (sumW n (3 + 2 * j) (i + 1))) (.word (sumW n (3 + 2 * j) i))],
    [.eq (.word (sideW i)) (.const 1#64), .le (.word (limitW i)) (.word (pointW j)),
      .eq (.word (sumW n (2 + 2 * j) (i + 1))) (.word (sumW n (2 + 2 * j) i)),
      .add (.word (sumW n (3 + 2 * j) i)) (.word (capW i)) (.word (sumW n (3 + 2 * j) (i + 1)))],
    [.eq (.word (sideW i)) (.const 1#64), .lt (.word (pointW j)) (.word (limitW i)),
      .eq (.word (sumW n (2 + 2 * j) (i + 1))) (.word (sumW n (2 + 2 * j) i)),
      .eq (.word (sumW n (3 + 2 * j) (i + 1))) (.word (sumW n (3 + 2 * j) i))]]

/-- The cases of `Band` for an order of the side `side`. -/
def bandKinds (i : Nat) (side : BitVec 64) (lo hi : Nat) (all some : BitVec 64) : List (List Atom) :=
  [[.eq (.word (sideW i)) (.const side), .lt (.word lo) (.word hi), .eq (.word (lotsW i)) (.word (capW i))],
   [.eq (.word (sideW i)) (.const side), .lt (.word hi) (.word lo), .eq (.word (lotsW i)) (.const 0#64)],
   [.eq (.word (sideW i)) (.const side), .eq (.word lo) (.word hi), .eq (.word modeW) (.const all),
     .eq (.word (lotsW i)) (.word (capW i))],
   [.eq (.word (sideW i)) (.const side), .eq (.word lo) (.word hi), .eq (.word modeW) (.const some),
     .lt (.word (keyW i)) (.word cutW), .eq (.word (lotsW i)) (.word (capW i))],
   [.eq (.word (sideW i)) (.const side), .eq (.word lo) (.word hi), .eq (.word modeW) (.const some),
     .eq (.word (keyW i)) (.word cutW)],
   [.eq (.word (sideW i)) (.const side), .eq (.word lo) (.word hi), .eq (.word modeW) (.const some),
     .lt (.word cutW) (.word (keyW i)), .eq (.word (lotsW i)) (.const 0#64)]]

def bandRow (i : Nat) : MuxRow where
  common := []
  kinds := bandKinds i 0#64 1 (limitW i) 0#64 1#64 ++ bandKinds i 1#64 (limitW i) 1 1#64 0#64

/-- Its number in the log, and no capacity in another market. -/
def entryRow (i : Nat) : MuxRow where
  common := [.add (.word 4) (.const (BitVec.ofNat 64 i)) (.word (seqW i))]
  kinds := [[.eq (.word (marketW i)) (.word 5), .eq (.word (capW i)) (.word (amountW i))],
    [.ne (.word (marketW i)) (.word 5), .eq (.word (capW i)) (.const 0#64)]]

def orderMuxRows (n i : Nat) : List MuxRow :=
  [sumRow n i, bandRow i, entryRow i, countRow n 0 i, countRow n 1 i, countRow n 2 i, countRow n 3 i]

def clearingRows (n : Nat) : List MuxRow :=
  [headRow n, middleRow, leastRow n, greatestRow n, beforeGreatestRow n, startRow n 0, startRow n 1, startRow n 2,
    startRow n 3] ++ (List.range n).flatMap (orderMuxRows n)

def drawMask : BitVec 64 := 0xFFFFFFFF00000000#64

/-- The entry of order `i` in the chain, its draw, and its place in the tie order. -/
def orderHashRows (n i : Nat) : List SlabAndRow :=
  hashRows (hashW n i 0) [.const domOrder, .word (seqW i), .word (marketW i), .word (sideW i), .word (limitW i),
      .const 0#64, .const 0#64, .const 0#64] ++
  (hashRows (hashW n i 1) (quad (linkW n i) ++ quad (ticketW i)) ++
  (hashRows (hashW n i 2) (quad (hashW n i 1 + 300) ++ quad (hashW n i 0 + 300)) ++
  (hashRows (hashW n i 3) (quad (hashW n i 2 + 300) ++ [.const 1#64, .word (amountW i), .const 4#64, .const 0#64]) ++
  (hashRows (hashW n i 4) (quad (ticketW i) ++ quad beaconW) ++
  [⟨SlabLin.word (hashW n i 4 + 300), SlabLin.const drawMask,
    (SlabLin.word (keyW i)).xor (SlabLin.const (BitVec.ofNat 64 i))⟩]))))

def clearingProg (n : Nat) : RowProg := ⟨baseN n, List.range statementN, [], clearingRows n⟩

/-- The clearing of a window of `n` orders. -/
def clearingCircuit (n : Nat) : Circuit :=
  ⟨{ compileRowProg (clearingProg n) with
      andRows := (List.range n).flatMap (orderHashRows n) ++ (compileRowProg (clearingProg n)).andRows }, []⟩

theorem clearingCircuit_rows {n : Nat} {pubIo : List (BitVec 64)} {w : Nat → BitVec 64}
    (h : (clearingCircuit n).Sat pubIo w) :
    pubIo = (List.range statementN).map w ∧ (∀ r ∈ clearingRows n, r.Holds [] w) ∧
      ∀ i < n, ∀ r ∈ orderHashRows n i, r.Sat w := by
  obtain ⟨⟨hl, hio, hand, _, hrd⟩, _⟩ := h
  have hand' : ∀ r ∈ (List.range n).flatMap (orderHashRows n) ++ (compileRowProg (clearingProg n)).andRows, r.Sat w := hand
  have hs : (compileRowProg (clearingProg n)).Sat pubIo w :=
    ⟨hl, hio, fun r hr => hand' r (List.mem_append.2 (.inr hr)), by intro r hr; simp [compileRowProg] at hr, hrd⟩
  exact ⟨(compileRowProg_sound hs).1, (compileRowProg_sound hs).2, fun i hi r hr =>
    hand' r (List.mem_append.2 (.inl (List.mem_flatMap.2 ⟨i, List.mem_range.2 hi, hr⟩)))⟩

private theorem mem_order_row {n i : Nat} (hi : i < n) {r : MuxRow} (hr : r ∈ orderMuxRows n i) : r ∈ clearingRows n :=
  List.mem_append.2 (.inr (List.mem_flatMap.2 ⟨i, List.mem_range.2 hi, hr⟩))

/-! ## What a witness contains -/

def witnessOrder (w : Nat → BitVec 64) (i : Nat) : SequencedOrder where
  logSeq := w (seqW i)
  ticketId := quadAt w (ticketW i)
  market := w (marketW i)
  sell := w (sideW i) == 1#64
  limit := w (limitW i)
  capacity := w (amountW i)

/-- The orders in a witness. -/
def witnessOrders (n : Nat) (w : Nat → BitVec 64) : List SequencedOrder := (List.range n).map (witnessOrder w)

/-- The settlement in a witness. -/
def witnessSettlement (n : Nat) (w : Nat → BitVec 64) : Settlement := ⟨w 1, (List.range n).map fun i => w (lotsW i)⟩

private theorem witnessOrders_get {n i : Nat} (w : Nat → BitVec 64) (hi : i < n) :
    (witnessOrders n w)[i]? = some (witnessOrder w i) := by
  simp [witnessOrders, List.getElem?_map, List.getElem?_range hi]

private theorem side_of_rows {n i : Nat} {w : Nat → BitVec 64} (hrows : ∀ r ∈ clearingRows n, r.Holds [] w) (hi : i < n) :
    w (sideW i) = sideWord (witnessOrder w i).sell := by
  rcases (hrows (sumRow n i) (mem_order_row hi (by simp [orderMuxRows]))).2 with hn | ⟨as, has, hall⟩
  · simp [sumRow] at hn
  simp only [sumRow, List.mem_cons, List.not_mem_nil, or_false] at has
  rcases has with rfl | rfl <;>
    (have e := hall _ List.mem_cons_self
     simp only [Atom.Holds, val_word, val_const] at e
     simp [witnessOrder, sideWord, e])

/-- The chain rows fold the orders. -/
theorem witness_chain {n : Nat} {w : Nat → BitVec 64} (hrows : ∀ r ∈ clearingRows n, r.Holds [] w)
    (hhash : ∀ i < n, ∀ r ∈ orderHashRows n i, r.Sat w) :
    ∀ k ≤ n, foldOrderWindow ts12 (quadAt w prevW) (witnessOrders k w) = quadAt w (linkW n k) := by
  intro k
  induction k with
  | zero => intro _; rfl
  | succ k ih =>
    intro hk
    have hh := hhash k (by omega)
    simp only [orderHashRows, List.forall_mem_append] at hh
    obtain ⟨h0, h1, h2, h3, _⟩ := hh
    have e0 := ts12_of_rows h0
    have e1 := ts12_of_rows h1
    have e2 := ts12_of_rows h2
    have e3 := ts12_of_rows h3
    simp only [val_word, val_const] at e0 e1 e2 e3
    have side := side_of_rows hrows (show k < n by omega)
    have hs : witnessOrders (k + 1) w = witnessOrders k w ++ [witnessOrder w k] := by
      simp [witnessOrders, List.range_succ]
    rw [hs]
    unfold foldOrderWindow at ih ⊢
    rw [List.foldl_append, ih (by omega)]
    show entryStep ts12 _ (witnessOrder w k) = quadAt w (hashW n k 3 + 300)
    have b0 : ts12 (bodyBlock (witnessOrder w k)) = quadAt w (hashW n k 0 + 300) := by
      rw [e0, side]; rfl
    have b1 : ts12 (pair (quadAt w (linkW n k)) (witnessOrder w k).ticketId) = quadAt w (hashW n k 1 + 300) := by
      rw [e1]; rfl
    have b2 : ts12 (pair (quadAt w (hashW n k 1 + 300)) (quadAt w (hashW n k 0 + 300))) = quadAt w (hashW n k 2 + 300) := by
      rw [e2]; rfl
    unfold entryStep
    rw [b0, b1, b2, e3]
    rfl

/-- The upper half of a draw with a place below it. -/
theorem tieKey_word {d k : BitVec 64} {i : Nat} (hi : i < 2 ^ 32) (h : (d &&& drawMask) ^^^ (k ^^^ BitVec.ofNat 64 i) = 0#64) :
    k.toNat = d.toNat / 2 ^ 32 * 2 ^ 32 + i := by
  have hk : k = (d &&& drawMask) ^^^ BitVec.ofNat 64 i := by
    have e := BitVec.xor_eq_zero_iff.1 h
    rw [e, BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]
  have hm : ∀ j < 64, drawMask.getLsbD j = decide (32 ≤ j) := by decide
  have hd := d.isLt
  have hsum : d.toNat / 2 ^ 32 * 2 ^ 32 + i = (d.toNat >>> 32) <<< 32 ||| i := by
    rw [← Nat.shiftLeft_add_eq_or_of_lt hi, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  have e : k = BitVec.ofNat 64 ((d.toNat >>> 32) <<< 32 ||| i) := by
    rw [hk]
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    rw [BitVec.getLsbD_xor, BitVec.getLsbD_and, hm j hj, BitVec.getLsbD_ofNat, BitVec.getLsbD_ofNat, Nat.testBit_or,
      Nat.testBit_shiftLeft, Nat.testBit_shiftRight, decide_eq_true hj, Bool.true_and, Bool.true_and]
    by_cases h32 : 32 ≤ j
    · have hz : i.testBit j = false := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hi (Nat.pow_le_pow_right (by decide) h32))
      rw [hz, show 32 + (j - 32) = j by omega]
      simp [h32, BitVec.getLsbD]
    · simp [h32]
  rw [e, BitVec.toNat_ofNat, ← hsum]
  apply Nat.mod_eq_of_lt
  omega

private theorem witness_seq {n i : Nat} {w : Nat → BitVec 64} (hrows : ∀ r ∈ clearingRows n, r.Holds [] w)
    (hn : n ≤ 2 ^ 32) (hi : i < n) : (w (seqW i)).toNat = (w 4).toNat + i := by
  have := (hrows (entryRow i) (mem_order_row hi (by simp [orderMuxRows]))).1 _ List.mem_cons_self
  simp only [Atom.Holds, val_word, val_const, BitVec.toNat_ofNat] at this
  rw [Nat.mod_eq_of_lt (by omega)] at this
  exact this.symm

/-- The draw rows give the tie keys. -/
theorem witness_key {n : Nat} {w : Nat → BitVec 64} (hrows : ∀ r ∈ clearingRows n, r.Holds [] w)
    (hhash : ∀ i < n, ∀ r ∈ orderHashRows n i, r.Sat w) (hn : n ≤ 2 ^ 32) (i : Nat) (hi : i < n) :
    (w (keyW i)).toNat = windowKey ts12 (w 4).toNat (quadAt w beaconW) (witnessOrders n w) i := by
  have hh := hhash i hi
  simp only [orderHashRows, List.forall_mem_append] at hh
  obtain ⟨_, _, _, _, h4, h5⟩ := hh
  have e4 := ts12_of_rows h4
  simp only [val_word] at e4
  have hk := h5 _ List.mem_cons_self
  simp only [SlabAndRow.Sat, eval_xor, eval_word, eval_const] at hk
  rw [tieKey_word (by omega) hk]
  simp only [windowKey, witnessOrders_get w hi, Option.map_some, Option.getD_some, tieKey]
  have hd : tieDraw ts12 (quadAt w beaconW) (witnessOrder w i).ticketId = quadAt w (hashW n i 4 + 300) := e4.symm
  rw [hd]
  show _ = (w (hashW n i 4 + 300)).toNat / 2 ^ 32 * 2 ^ 32 + ((w (seqW i)).toNat - (w 4).toNat)
  rw [witness_seq hrows hn hi]
  omega

/-- The words of a witness are those of its orders' book. -/
private theorem witness_reads {n i : Nat} {w : Nat → BitVec 64} (hrows : ∀ r ∈ clearingRows n, r.Holds [] w) (hi : i < n) :
    w (sideW i) = sideWord (rowAt (w 5) (witnessOrders n w) i).sell ∧
    (w (limitW i)).toNat = (rowAt (w 5) (witnessOrders n w) i).limit ∧
    (w (capW i)).toNat = (rowAt (w 5) (witnessOrders n w) i).capacity := by
  have hr : rowAt (w 5) (witnessOrders n w) i = SequencedOrder.row (w 5) (witnessOrder w i) := by
    simp [rowAt, witnessOrders_get w hi]
  rw [hr]
  refine ⟨side_of_rows hrows hi, rfl, ?_⟩
  rcases (hrows (entryRow i) (mem_order_row hi (by simp [orderMuxRows]))).2 with hn | ⟨as, has, hall⟩
  · simp [entryRow] at hn
  simp only [entryRow, List.mem_cons, List.not_mem_nil, or_false] at has
  rcases has with rfl | rfl <;>
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true, Atom.Holds, val_word,
      val_const] at hall <;>
    simp [SequencedOrder.row, witnessOrder, hall.1, hall.2]

/-- The sums at price `j`. -/
private theorem witness_excess {n j : Nat} (hj : j < 4) {w : Nat → BitVec 64} (hrows : ∀ r ∈ clearingRows n, r.Holds [] w)
    (row : Nat → LadderRow)
    (reads : ∀ i < n, w (sideW i) = sideWord (row i).sell ∧ (w (limitW i)).toNat = (row i).limit ∧
      (w (capW i)).toNat = (row i).capacity) :
    excess n row (w (pointW j)).toNat = ((w (sumW n (2 + 2 * j) n)).toNat : Int) - (w (sumW n (3 + 2 * j) n)).toNat := by
  have hstart : (startRow n j).Holds [] w := hrows _ (List.mem_append.2 (.inl (by
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by omega) with rfl | rfl | rfl | rfl <;> simp)))
  have start := hstart.1
  simp only [startRow, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true, Atom.Holds, val_word,
    val_const] at start
  have run : ∀ k ≤ n, total (List.range k) (lotsAbove row (w (pointW j)).toNat) = ((w (sumW n (2 + 2 * j) k)).toNat : Int) ∧
      total (List.range k) (lotsUpTo row (w (pointW j)).toNat) = ((w (sumW n (3 + 2 * j) k)).toNat : Int) := by
    intro k
    induction k with
    | zero => intro _; rw [start.1, start.2]; exact ⟨rfl, rfl⟩
    | succ k ih =>
      intro hk
      obtain ⟨ihw, iho⟩ := ih (by omega)
      rw [total_range_succ, total_range_succ, ihw, iho]
      obtain ⟨hside, hlimit, hcap⟩ := reads k (by omega)
      have hrow : (countRow n j k).Holds [] w := hrows _ (mem_order_row (show k < n by omega) (by
        rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by omega) with rfl | rfl | rfl | rfl <;> simp [orderMuxRows]))
      rcases hrow.2 with hn | ⟨as, has, hall⟩
      · simp [countRow] at hn
      simp only [countRow, List.mem_cons, List.not_mem_nil, or_false] at has
      simp only [lotsAbove, lotsUpTo]
      rcases has with rfl | rfl | rfl | rfl <;>
        simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true, Atom.Holds,
          val_word, val_const] at hall <;>
        obtain ⟨h1, h2, h3, h4⟩ := hall <;> rw [hside] at h1 <;> rw [hlimit] at h2 <;>
        cases hs : (row k).sell <;> simp only [hs, sideWord, Bool.false_eq_true, ↓reduceIte] at h1 ⊢ <;>
        first
        | exact absurd h1 (by decide)
        | (try rw [h4]) <;> (try rw [h3]) <;> (try rw [hcap] at h3) <;> (try rw [hcap] at h4) <;>
            constructor <;> first | omega | (split <;> omega)
  unfold excess
  rw [(run n (Nat.le_refl n)).1, (run n (Nat.le_refl n)).2]

/-- The price of a witness is the one its orders decide. -/
theorem witness_price {n : Nat} {w : Nat → BitVec 64} (hrows : ∀ r ∈ clearingRows n, r.Holds [] w) (row : Nat → LadderRow)
    (reads : ∀ i < n, w (sideW i) = sideWord (row i).sell ∧ (w (limitW i)).toNat = (row i).limit ∧
      (w (capW i)).toNat = (row i).capacity) :
    canonicalClearingPrice (w 0).toNat n row = some (w 1).toNat := by
  have e0 := witness_excess (j := 0) (by decide) hrows row reads
  have e1 := witness_excess (j := 1) (by decide) hrows row reads
  have e2 := witness_excess (j := 2) (by decide) hrows row reads
  have e3 := witness_excess (j := 3) (by decide) hrows row reads
  simp only [show pointW 0 = leastW from rfl, show pointW 1 = 25 from rfl, show pointW 2 = greatestW from rfl,
    show pointW 3 = 26 from rfl, Nat.reduceMul, Nat.reduceAdd] at e0 e1 e2 e3
  have one : (1#64).toNat = 1 := rfl
  have zero : (0#64).toNat = 0 := rfl
  have hm := hrows middleRow (by simp [clearingRows])
  have hl := hrows (leastRow n) (by simp [clearingRows])
  have hg := hrows (greatestRow n) (by simp [clearingRows])
  have hb := hrows (beforeGreatestRow n) (by simp [clearingRows])
  have mc := hm.1
  simp only [middleRow, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true, Atom.Holds,
    val_word] at mc
  have lc := hl.1 _ List.mem_cons_self
  simp only [Atom.Holds, val_word] at lc
  have middle : (w 1).toNat = ((w leastW).toNat + (w greatestW).toNat) / 2 := by
    rcases hm.2 with hn | ⟨as, has, hall⟩
    · simp [middleRow] at hn
    simp only [middleRow, List.mem_cons, List.not_mem_nil, or_false] at has
    rcases has with rfl | rfl <;> have := hall _ List.mem_cons_self <;>
      simp only [Atom.Holds, val_word, val_const] at this
    · rw [this] at mc; omega
    · omega
  rw [middle]
  refine canonicalClearingPrice_of_ends mc.1 (by omega) ?_ mc.2.1 ?_ ?_
  · rcases hl.2 with hn | ⟨as, has, hall⟩
    · simp [leastRow] at hn
    simp only [leastRow, List.mem_cons, List.not_mem_nil, or_false] at has
    rcases has with rfl | rfl <;>
      simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true, Atom.Holds, val_word,
        val_const] at hall
    · exact .inl (by rw [hall]; rfl)
    · right
      rw [show (w leastW).toNat - 1 = (w 25).toNat by omega]
      omega
  · rcases hb.2 with hn | ⟨as, has, hall⟩
    · simp [beforeGreatestRow] at hn
    simp only [beforeGreatestRow, List.mem_cons, List.not_mem_nil, or_false] at has
    rcases has with rfl | rfl <;>
      simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true, Atom.Holds, val_word,
        val_const] at hall
    · exact .inl (by rw [hall]; rfl)
    · right
      rw [show (w greatestW).toNat - 1 = (w 26).toNat by omega]
      omega
  · rcases hg.2 with hn | ⟨as, has, hall⟩
    · simp [greatestRow] at hn
    simp only [greatestRow, List.mem_cons, List.not_mem_nil, or_false] at has
    rcases has with rfl | rfl <;>
      simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true, Atom.Holds, val_word] at hall
    · exact .inl (by rw [hall])
    · right; omega

private theorem bandKinds_sound {i lo hi : Nat} {side all some : BitVec 64} {w : Nat → BitVec 64}
    {as : List Atom} (has : as ∈ bandKinds i side lo hi all some) (h : ∀ a ∈ as, a.Holds [] w) :
    w (sideW i) = side ∧ Band (w lo).toNat (w hi).toNat (w (lotsW i)).toNat (w (capW i)).toNat
      (w (keyW i)).toNat (w cutW).toNat (w modeW = all) (w modeW = some) := by
  simp only [bandKinds, List.mem_cons, List.not_mem_nil, or_false] at has
  rcases has with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true, Atom.Holds, val_word,
      val_const] at h
  · exact ⟨h.1, .inl ⟨h.2.1, by rw [h.2.2]⟩⟩
  · exact ⟨h.1, .inr (.inl ⟨h.2.1, by rw [h.2.2]; rfl⟩)⟩
  · exact ⟨h.1, .inr (.inr ⟨by rw [h.2.1], .inl ⟨h.2.2.1, by rw [h.2.2.2]⟩⟩)⟩
  · exact ⟨h.1, .inr (.inr ⟨by rw [h.2.1], .inr ⟨h.2.2.1, .inl ⟨h.2.2.2.1, by rw [h.2.2.2.2]⟩⟩⟩)⟩
  · exact ⟨h.1, .inr (.inr ⟨by rw [h.2.1], .inr ⟨h.2.2.1, .inr (.inl (by rw [h.2.2.2]))⟩⟩)⟩
  · exact ⟨h.1, .inr (.inr ⟨by rw [h.2.1], .inr ⟨h.2.2.1, .inr (.inr ⟨h.2.2.2.1, by rw [h.2.2.2.2]; rfl⟩)⟩⟩)⟩

/-- The fills of a witness are certified at its price, with as many lots bought as sold, and both are its volume. -/
theorem witness_fills {n : Nat} {w : Nat → BitVec 64} (hrows : ∀ r ∈ clearingRows n, r.Holds [] w) (row : Nat → LadderRow)
    (key lots : Nat → Nat)
    (reads : ∀ i < n, w (sideW i) = sideWord (row i).sell ∧ (w (limitW i)).toNat = (row i).limit ∧
      (w (capW i)).toNat = (row i).capacity)
    (keys : ∀ i < n, (w (keyW i)).toNat = key i) (fills : ∀ i < n, (w (lotsW i)).toNat = lots i) :
    checkNoStarveKktCert (ladderBook (w 0).toNat n row) key ⟨[(w 1).toNat, (w 0).toNat - (w 1).toNat], 1⟩ ⟨lots, 0⟩ = true ∧
    net (ladderBook (w 0).toNat n row) ⟨lots, 0⟩ 0 = 0 ∧
    total (List.range n) (fun i => if (row i).sell then 0 else (lots i : Int)) = ((w 2).toNat : Int) := by
  have head := (hrows (headRow n) (by simp [clearingRows])).1
  simp only [headRow, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true, Atom.Holds,
    val_word, val_const] at head
  obtain ⟨hq, _, hb0, hs0, hbn, hsn, _⟩ := head
  have hsumRow : ∀ i < n, (sumRow n i).Holds [] w := fun i hi => hrows _ (mem_order_row hi (by simp [orderMuxRows]))
  have hbandRow : ∀ i < n, (bandRow i).Holds [] w := fun i hi => hrows _ (mem_order_row hi (by simp [orderMuxRows]))
  have run : ∀ k ≤ n, total (List.range k) (fun i => if (row i).sell then 0 else (lots i : Int)) =
        ((w (sumW n 0 k)).toNat : Int) ∧
      total (List.range k) (fun i => (lots i : Int) * (if (row i).sell then -1 else 1)) =
        ((w (sumW n 0 k)).toNat : Int) - (w (sumW n 1 k)).toNat := by
    intro k
    induction k with
    | zero => intro _; rw [hb0, hs0]; exact ⟨rfl, rfl⟩
    | succ k ih =>
      intro hk
      rw [total_range_succ, total_range_succ, (ih (by omega)).1, (ih (by omega)).2]
      obtain ⟨hside, _, _⟩ := reads k (by omega)
      have hlots := fills k (by omega)
      rcases (hsumRow k (by omega)).2 with hn | ⟨as, has, hall⟩
      · simp [sumRow] at hn
      simp only [sumRow, List.mem_cons, List.not_mem_nil, or_false] at has
      rcases has with rfl | rfl <;>
        simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true, Atom.Holds,
          val_word, val_const] at hall <;>
        obtain ⟨h1, h2, h3⟩ := hall <;> rw [hside] at h1 <;> rw [h3] <;> rw [hlots] at h2 <;>
        cases hs : (row k).sell <;> simp only [hs, sideWord, Bool.false_eq_true, ↓reduceIte] at h1 ⊢
      · omega
      · exact absurd h1 (by decide)
      · exact absurd h1 (by decide)
      · omega
  have band : ∀ i < n,
      ((row i).sell = false → Band (w 1).toNat (1 * (row i).limit) (lots i) (row i).capacity (key i)
        (w cutW).toNat ((w modeW).toNat = 0) ((w modeW).toNat = 1)) ∧
      ((row i).sell = true → Band (1 * (row i).limit) (w 1).toNat (lots i) (row i).capacity (key i)
        (w cutW).toNat ((w modeW).toNat = 1) ((w modeW).toNat = 0)) := by
    intro i hi
    obtain ⟨hside, hlimit, hcap⟩ := reads i hi
    have m0 : (w modeW = 0#64) = ((w modeW).toNat = 0) :=
      propext ⟨fun e => by rw [e]; rfl, fun e => BitVec.eq_of_toNat_eq e⟩
    have m1 : (w modeW = 1#64) = ((w modeW).toNat = 1) :=
      propext ⟨fun e => by rw [e]; rfl, fun e => BitVec.eq_of_toNat_eq e⟩
    rw [Nat.one_mul, ← hlimit, ← hcap, ← fills i hi, ← keys i hi, ← m0, ← m1]
    rcases (hbandRow i hi).2 with hn | ⟨as, has, hall⟩
    · simp [bandRow, bandKinds] at hn
    simp only [bandRow, List.mem_append] at has
    rcases has with has | has
    · obtain ⟨e, hb⟩ := bandKinds_sound has hall
      rw [hside] at e
      exact ⟨fun _ => hb, fun ht => by rw [ht] at e; exact absurd e (by decide)⟩
    · obtain ⟨e, hb⟩ := bandKinds_sound has hall
      rw [hside] at e
      exact ⟨fun hf => by rw [hf] at e; exact absurd e (by decide), fun _ => hb⟩
  have balance : total (List.range n) (fun i => (lots i : Int) * (if (row i).sell then -1 else 1)) = 0 := by
    rw [(run n (Nat.le_refl n)).2, hbn, hsn]; omega
  refine ⟨?_, by simp only [net, ladderBook, ↓reduceIte]; exact balance, by rw [(run n (Nat.le_refl n)).1, hbn]⟩
  rw [checkNoStarveKktCert_iff]
  refine noStarve_of_bands (d := 1) (mode := (w modeW).toNat) (T := (w cutW).toNat) (by decide) (by omega) balance ?_
    (fun i hi => (band i hi).1) (fun i hi => (band i hi).2)
  intro i hi
  have := (hsumRow i hi).1 (.le (.word (lotsW i)) (.word (capW i))) (by simp [sumRow])
  simp only [Atom.Holds, val_word] at this
  rw [(reads i hi).2.2, fills i hi] at this
  exact this

/-! ## The statement -/

/-- The public words of a cleared window. -/
def windowStatement (settled market scale price volume : BitVec 64) (prevChain chain beacon : Hash256) : List (BitVec 64) :=
  [scale, price, volume, 1#64, settled, market,
    prevChain.1, prevChain.2.1, prevChain.2.2.1, prevChain.2.2.2, chain.1, chain.2.1, chain.2.2.1, chain.2.2.2,
    beacon.1, beacon.2.1, beacon.2.2.1, beacon.2.2.2]

/-- **What a proof of a window shows.** The witness contains orders and a settlement of them that `checkWindow` accepts for
the window of the statement, at the statement's price and of its volume. -/
theorem clearingCircuit_accepts_window {n : Nat} (hn : n ≤ 2 ^ 32) {settled market scale price volume : BitVec 64}
    {prevChain chain beacon : Hash256} {w : Nat → BitVec 64}
    (h : (clearingCircuit n).Sat (windowStatement settled market scale price volume prevChain chain beacon) w) :
    checkWindow ts12 settled.toNat (settled.toNat + n) prevChain chain beacon market scale (witnessOrders n w)
      (witnessSettlement n w) = true ∧
    (witnessSettlement n w).price = price ∧
    (witnessSettlement n w).volume market (witnessOrders n w) = volume.toNat := by
  obtain ⟨hio, hrows, hhash⟩ := clearingCircuit_rows h
  simp only [windowStatement, statementN, List.range_succ, List.range_zero, List.nil_append, List.cons_append, List.map_cons,
    List.map_nil, List.cons.injEq, and_true] at hio
  obtain ⟨h0, h1, h2, _, h4, h5, p0, p1, p2, p3, c0, c1, c2, c3, b0, b1, b2, b3⟩ := hio
  have hp : prevChain = quadAt w prevW := by
    obtain ⟨_, _, _, _⟩ := prevChain; simp only at p0 p1 p2 p3; rw [p0, p1, p2, p3]; rfl
  have hc : chain = quadAt w chainW := by
    obtain ⟨_, _, _, _⟩ := chain; simp only at c0 c1 c2 c3; rw [c0, c1, c2, c3]; rfl
  have hb : beacon = quadAt w beaconW := by
    obtain ⟨_, _, _, _⟩ := beacon; simp only at b0 b1 b2 b3; rw [b0, b1, b2, b3]; rfl
  subst h0 h1 h2 h4 h5 hp hc hb
  have hlen : (witnessOrders n w).length = n := by simp [witnessOrders]
  have head := (hrows (headRow n) (by simp [clearingRows])).1
  simp only [headRow, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true, Atom.Holds,
    val_word, val_const] at head
  obtain ⟨_, _, _, _, _, _, l0, l1, l2, l3⟩ := head
  have hchain : foldOrderWindow ts12 (quadAt w prevW) (witnessOrders n w) = quadAt w chainW := by
    rw [witness_chain hrows hhash n (Nat.le_refl n)]
    simp only [quadAt]
    rw [l0, l1, l2, l3]
  have hwindow : windowOk (w 4).toNat ((w 4).toNat + n) (witnessOrders n w) = true := by
    simp only [windowOk, decide_eq_true_eq]
    refine ⟨List.ext_getElem (by simp [witnessOrders]) fun i h1 _ => ?_, by omega⟩
    have hi : i < n := by simpa [witnessOrders] using h1
    simp only [witnessOrders, List.getElem_map, List.getElem_range, List.getElem_range', Nat.one_mul]
    exact witness_seq hrows hn hi
  have lotsAt : ∀ i < n, (w (lotsW i)).toNat = ((witnessSettlement n w).lotsAt i).toNat := by
    intro i hi
    simp [Settlement.lotsAt, witnessSettlement, List.getElem?_map, List.getElem?_range hi]
  have reads := fun i (hi : i < n) => witness_reads hrows hi
  obtain ⟨cert, bal, vol⟩ := witness_fills hrows _ _ _ reads (witness_key hrows hhash hn) lotsAt
  have price := witness_price hrows _ reads
  refine ⟨?_, rfl, ?_⟩
  · simp only [checkWindow, Bool.and_eq_true, decide_eq_true_eq, windowBook, hlen]
    exact ⟨⟨⟨⟨⟨hwindow, hchain⟩, by simp [witnessSettlement]⟩, cert⟩, bal⟩, price⟩
  · unfold Settlement.volume
    rw [hlen]
    exact vol

/-- **The statement is the log's.** Whoever has the log can settle its window; a proof for the same window states that price
and that volume, or the blocks of the log and those of the orders in the witness have a collision. -/
theorem proved_statement_is_the_logs {n : Nat} (hn : n ≤ 2 ^ 32) {settled market scale price volume : BitVec 64}
    {prevChain chain beacon : Hash256} {w : Nat → BitVec 64}
    (h : (clearingCircuit n).Sat (windowStatement settled market scale price volume prevChain chain beacon) w)
    (log : List SequencedOrder) (s : Settlement)
    (ok : checkWindow ts12 settled.toNat (settled.toNat + n) prevChain chain beacon market scale log s = true) :
    (price = s.price ∧ (volume.toNat : Int) = s.volume market log) ∨ CollisionAmong ts12
      (fun b => b ∈ windowBlocks ts12 prevChain (witnessOrders n w) ∨ b ∈ windowBlocks ts12 prevChain log) := by
  obtain ⟨hw, hp, hv⟩ := clearingCircuit_accepts_window hn h
  refine (window_settlement_unique _ _ _ _ _ _ _ _ _ _ _ _ hw ok).imp_left ?_
  rintro ⟨eo, es⟩
  rw [← hp, ← hv, es, eo]
  exact ⟨rfl, rfl⟩

/-- An order of the log that is better than the stated price is filled whole in the witness, or there is a collision. -/
theorem proved_order_never_starved {n : Nat} (hn : n ≤ 2 ^ 32) {settled market scale price volume : BitVec 64}
    {prevChain beacon : Hash256} {w : Nat → BitVec 64} (log : List SequencedOrder)
    (hlog : windowOk settled.toNat (settled.toNat + n) log = true)
    (h : (clearingCircuit n).Sat
      (windowStatement settled market scale price volume prevChain (foldOrderWindow ts12 prevChain log) beacon) w)
    (i : Nat) (o : SequencedOrder) (ho : log[i]? = some o) (hm : o.market = market)
    (better : if o.sell then o.limit.toNat < price.toNat else price.toNat < o.limit.toNat) :
    (witnessSettlement n w).lots[i]? = some o.capacity ∨ CollisionAmong ts12
      (fun b => b ∈ windowBlocks ts12 prevChain (witnessOrders n w) ∨ b ∈ windowBlocks ts12 prevChain log) := by
  obtain ⟨hw, hp, _⟩ := clearingCircuit_accepts_window hn h
  exact logged_order_never_starved _ _ _ _ _ _ _ log _ _ hlog hw i o ho hm (by rw [hp]; exact better)

/-! ## The order in which the words are computed -/

/-- The selector words of rows laid out from `e`: the prover says which case each order is in. -/
def selectorWords : List MuxRow → Nat → List Nat
  | [], _ => []
  | r :: rs, e => r.sels e ++ selectorWords rs (e + r.width)

/-- Words that a hash row defines: the states of the compressions and the tie keys. -/
def hashed (n i : Nat) : Bool :=
  (decide (hashBase n ≤ i) && decide (i < baseN n)) ||
    (decide (27 ≤ i) && decide (i < 27 + 12 * n) && decide ((i - 27) % 12 = 4))

/-- What the prover gives: the public words, the private words of the program but the tie keys, and the selectors. -/
def clearingInputs (n : Nat) : List Nat :=
  (List.range (hashBase n)).filter (fun i => !hashed n i) ++ selectorWords (clearingRows n) (baseN n)

/-- The definition a row gives, if it gives one: of the carry word of a comparison or a sum, or of a word that `own` says is
computed by its row. -/
def rowDef (own : Nat → Bool) (idx : Nat) (r : SlabAndRow) : Option (Def × Step) :=
  match r.c.terms with
  | (dst, _) :: _ =>
    if own dst then (if rowDefines dst r then some (.row dst idx, .row dst r) else none)
    else if (carryStep dst r).wf then some (.carry dst idx, carryStep dst r) else none
  | [] => none

/-- A part of the circuit's rows: twelve rounds, or rows one by one. -/
inductive Part where
  | rounds (base : Nat)
  | rows (rs : List SlabAndRow)

/-- The words that the rounds from `base` on compute, each with its row. -/
def roundPairs (base : Nat) : List (Nat × SlabAndRow) :=
  (List.range' 0 12).flatMap fun k => (List.range 25).map fun i =>
    (base + 25 * k + 25 + i, chiRow (base + 25 * k) (rc12 k) i)

def Part.andRows : Part → List SlabAndRow
  | .rounds base => (roundPairs base).map (·.2)
  | .rows rs => rs

def pairDefs : Nat → List (Nat × SlabAndRow) → List Def
  | _, [] => []
  | idx, p :: ps => .row p.1 idx :: pairDefs (idx + 1) ps

def rowDefs (own : Nat → Bool) : Nat → List SlabAndRow → List Def
  | _, [] => []
  | idx, r :: rs => ((rowDef own idx r).map (·.1)).toList ++ rowDefs own (idx + 1) rs

def partDefs (own : Nat → Bool) : Nat → List Part → List Def
  | _, [] => []
  | idx, .rounds base :: ps => pairDefs idx (roundPairs base) ++ partDefs own (idx + 300) ps
  | idx, .rows rs :: ps => rowDefs own idx rs ++ partDefs own (idx + rs.length) ps

/-- The rows of `hashRows`. -/
def hashParts (base : Nat) (m : List Op) : List Part :=
  [.rows ((List.range 25).map fun j =>
    ⟨SlabLin.zero, SlabLin.zero, (SlabLin.word (base + j)).xor (blockOps m j).lin⟩), .rounds base]

/-- The rows of `orderHashRows`. -/
def orderParts (n i : Nat) : List Part :=
  hashParts (hashW n i 0) [.const domOrder, .word (seqW i), .word (marketW i), .word (sideW i), .word (limitW i),
      .const 0#64, .const 0#64, .const 0#64] ++
  (hashParts (hashW n i 1) (quad (linkW n i) ++ quad (ticketW i)) ++
  (hashParts (hashW n i 2) (quad (hashW n i 1 + 300) ++ quad (hashW n i 0 + 300)) ++
  (hashParts (hashW n i 3) (quad (hashW n i 2 + 300) ++ [.const 1#64, .word (amountW i), .const 4#64, .const 0#64]) ++
  (hashParts (hashW n i 4) (quad (ticketW i) ++ quad beaconW) ++
  [.rows [⟨SlabLin.word (hashW n i 4 + 300), SlabLin.const drawMask,
    (SlabLin.word (keyW i)).xor (SlabLin.const (BitVec.ofNat 64 i))⟩]]))))

def clearingParts (n : Nat) : List Part :=
  (List.range n).flatMap (orderParts n) ++ [.rows (compileRowProg (clearingProg n)).andRows]

theorem roundPairs_rows (base : Nat) : (roundPairs base).map (·.2) = emitTurboShake12OneBlock base := by
  simp [roundPairs, emitTurboShake12OneBlock, roundRows, List.map_flatMap, List.range_eq_range', Function.comp_def]

theorem hashParts_rows (base : Nat) (m : List Op) : (hashParts base m).flatMap Part.andRows = hashRows base m := by
  simp [hashParts, hashRows, Part.andRows, roundPairs_rows]

theorem clearingParts_rows (n : Nat) : (clearingParts n).flatMap Part.andRows = (clearingCircuit n).base.andRows := by
  have h : ∀ i, (orderParts n i).flatMap Part.andRows = orderHashRows n i := fun i => by
    simp only [orderParts, orderHashRows, List.flatMap_append, hashParts_rows]
    rfl
  simp only [clearingParts, clearingCircuit, List.flatMap_append, List.flatMap_assoc, h]
  simp [Part.andRows]

def clearingDefs (n : Nat) : List Def := partDefs (hashed n) 0 (clearingParts n)

/-! ### A round reads the state before it and gives the next -/

private theorem chi_words {b i : Nat} {t : Nat × SlabShiftOp} (h : t ∈ (bLin b i).terms) : b ≤ t.1 ∧ t.1 < b + 25 := by
  have hp := piSrc_lt i
  simp only [bLin, thetaLin, colLin, SlabLin.xor, SlabLin.shift, List.mem_append, List.mem_cons, List.not_mem_nil,
    or_false] at h
  rcases h with rfl | (rfl | rfl | rfl | rfl | rfl) | (rfl | rfl | rfl | rfl | rfl) <;> simp only <;> omega

private theorem chi_defines (b i : Nat) (rc : BitVec 64) :
    rowDefines (b + 25 + i) (chiRow b rc i) = true ∧
      ∀ x ∈ rowReads (b + 25 + i) (chiRow b rc i), b ≤ x ∧ x < b + 25 := by
  have words : ∀ j, ∀ x ∈ linWords (bLin b j), b ≤ x ∧ x < b + 25 := fun j x hx => by
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hx
    exact chi_words ht
  have hc : (chiRow b rc i).c.terms = (b + 25 + i, SlabShiftOp.id) :: (bLin b i).terms := by
    simp [chiRow, SlabLin.xor, SlabLin.word, SlabLin.const]
  have ha : linWords (chiRow b rc i).a = linWords (bLin b ((i + 1) % 5 + 5 * (i / 5))) := by
    simp [chiRow, SlabLin.not, linWords]
  have hb : linWords (chiRow b rc i).b = linWords (bLin b ((i + 2) % 5 + 5 * (i / 5))) := rfl
  constructor
  · unfold rowDefines
    rw [ha, hb, hc]
    have none : (bLin b i).terms.filter (fun t => t.1 == b + 25 + i) = [] :=
      List.filter_eq_nil_iff.2 fun t ht => by have := chi_words ht; simp only [beq_iff_eq]; omega
    have no : ∀ j, (linWords (bLin b j)).contains (b + 25 + i) = false := fun j => by
      rw [List.contains_eq_mem, decide_eq_false_iff_not]
      intro h; have := words j _ h; omega
    rw [no, no, List.filter_cons, none]
    simp
  · intro x hx
    simp only [rowReads, rowWords, List.mem_filter, List.mem_append, ha, hb] at hx
    obtain ⟨(h | h) | h, hne⟩ := hx
    · exact words _ x h
    · exact words _ x h
    · rw [linWords, hc] at h
      rcases List.mem_cons.1 h with rfl | h
      · simp at hne
      · obtain ⟨t, ht, rfl⟩ := List.mem_map.1 h
        exact chi_words ht

/-! ### One pass over the parts -/

private theorem insAll_mono : ∀ (l : List Nat) (m : Std.HashSet Nat) (a : Nat), a ∈ l ∨ m.contains a = true →
    (insAll m l).contains a = true
  | [], _, _, h => h.resolve_left (by simp)
  | i :: l, m, a, h => by
    refine insAll_mono l (m.insert i) a ?_
    rw [Std.HashSet.contains_insert]
    rcases h with h | h
    · rcases List.mem_cons.1 h with rfl | h
      · right; simp
      · exact .inl h
    · right; simp [h]

private theorem check_append (x : Circuit.Ix) (fn : Fns) : ∀ (ds es : List Def) (m : Std.HashSet Nat),
    x.check fn m (ds ++ es) = (x.check fn m ds).bind fun m' => x.check fn m' es
  | [], _, _ => rfl
  | d :: ds, es, m => by
    simp only [List.cons_append, Circuit.Ix.check]
    split
    · split
      · exact check_append x fn ds es _
      · rfl
    · rfl

private theorem check_pairs (c : Circuit) (fn : Fns) : ∀ (ps : List (Nat × SlabAndRow)) (pre post : List SlabAndRow)
    (m : Std.HashSet Nat), c.base.andRows = pre ++ (ps.map (·.2) ++ post) →
    (∀ p ∈ ps, rowDefines p.1 p.2 = true ∧ ∀ x ∈ rowReads p.1 p.2, m.contains x = true) →
    c.ix.check fn m (pairDefs pre.length ps) = some (insAll m (ps.map (·.1)))
  | [], _, _, _, _, _ => rfl
  | p :: ps, pre, post, m, hc, h => by
    have hr : c.base.andRows[pre.length]? = some p.2 := by rw [hc]; simp
    have hstep : c.ix.step fn (.row p.1 pre.length) = some (.row p.1 p.2) := by
      rw [Circuit.ix_step]; simp [Circuit.step, hr]
    obtain ⟨hd, hreads⟩ := h p List.mem_cons_self
    have hok : ((Step.row p.1 p.2).wf && (Step.row p.1 p.2).reads.all m.contains) = true := by
      rw [Bool.and_eq_true]; exact ⟨hd, List.all_eq_true.2 hreads⟩
    have ih := check_pairs c fn ps (pre ++ [p.2]) post (m.insert p.1) (by rw [hc]; simp) fun q hq =>
      ⟨(h q (List.mem_cons_of_mem _ hq)).1, fun x hx => by
        rw [Std.HashSet.contains_insert, (h q (List.mem_cons_of_mem _ hq)).2 x hx, Bool.or_true]⟩
    rw [List.length_append] at ih
    simp only [pairDefs, Circuit.Ix.check, hstep, hok, ↓reduceIte]
    exact ih

private theorem pairDefs_append : ∀ (ps qs : List (Nat × SlabAndRow)) (idx : Nat),
    pairDefs idx (ps ++ qs) = pairDefs idx ps ++ pairDefs (idx + ps.length) qs
  | [], _, _ => rfl
  | p :: ps, qs, idx => by
    simp only [List.cons_append, pairDefs, pairDefs_append ps qs, List.length_cons]
    rw [show idx + 1 + ps.length = idx + (ps.length + 1) by omega]

private theorem check_rounds (c : Circuit) (fn : Fns) (base : Nat) : ∀ (count k : Nat) (pre post : List SlabAndRow)
    (m : Std.HashSet Nat),
    c.base.andRows = pre ++ (((List.range' k count).flatMap fun k => (List.range 25).map fun i =>
      (base + 25 * k + 25 + i, chiRow (base + 25 * k) (rc12 k) i)).map (·.2) ++ post) →
    (∀ x, base ≤ x → x < base + 25 * k + 25 → m.contains x = true) →
    ∃ after, c.ix.check fn m (pairDefs pre.length ((List.range' k count).flatMap fun k => (List.range 25).map fun i =>
        (base + 25 * k + 25 + i, chiRow (base + 25 * k) (rc12 k) i))) = some after ∧
      (∀ x, m.contains x = true → after.contains x = true) ∧
      ∀ x, base ≤ x → x < base + 25 * (k + count) + 25 → after.contains x = true
  | 0, _, _, _, m, _, hm => ⟨m, rfl, fun _ h => h, hm⟩
  | count + 1, k, pre, post, m, hc, hm => by
    rw [List.range'_succ, List.flatMap_cons] at hc ⊢
    rw [List.map_append, List.append_assoc] at hc
    have h1 := check_pairs c fn _ pre _ m hc (by
      intro p hp
      obtain ⟨i, _, rfl⟩ := List.mem_map.1 hp
      obtain ⟨hd, hr⟩ := chi_defines (base + 25 * k) i (rc12 k)
      exact ⟨hd, fun x hx => by have := hr x hx; exact hm x (by omega) (by omega)⟩)
    rw [← List.append_assoc] at hc
    obtain ⟨after, h2, h3, h4⟩ := check_rounds c fn base count (k + 1) _ post
        (insAll m (((List.range 25).map fun i => (base + 25 * k + 25 + i, chiRow (base + 25 * k) (rc12 k) i)).map (·.1))) hc (by
      intro x hx hlt
      apply insAll_mono
      by_cases hold : x < base + 25 * k + 25
      · exact .inr (hm x hx hold)
      · left
        exact List.mem_map.2 ⟨_, List.mem_map.2 ⟨x - (base + 25 * k + 25), List.mem_range.2 (by omega), rfl⟩,
          by simp only; omega⟩)
    refine ⟨after, ?_, fun x hx => h3 x (insAll_mono _ _ _ (.inr hx)), fun x hx hlt => h4 x hx (by omega)⟩
    rw [pairDefs_append, check_append, h1]
    rw [List.length_append] at h2
    simpa using h2

private theorem rowDef_spec {own : Nat → Bool} {idx : Nat} {r : SlabAndRow} {d : Def} {s : Step}
    (h : rowDef own idx r = some (d, s)) (c : Circuit) (fn : Fns) (hr : c.base.andRows[idx]? = some r) :
    c.ix.step fn d = some s ∧ s.wf = true := by
  unfold rowDef at h
  split at h
  · split at h
    · split at h
      · rename_i hd
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨by rw [Circuit.ix_step]; simp [Circuit.step, hr], hd⟩
      · cases h
    · split at h
      · rename_i hw
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨by rw [Circuit.ix_step]; simp [Circuit.step, hr], hw⟩
      · cases h
  · cases h

private theorem rowDef_idx (own : Nat → Bool) (r : SlabAndRow) (i j : Nat) :
    (rowDef own i r).map (·.2) = (rowDef own j r).map (·.2) := by
  unfold rowDef
  split
  · split <;> split <;> rfl
  · rfl

/-- `Circuit.Ix.check` of `rowDefs`, the known words the bits of a number. -/
private def checkRows (own : Nat → Bool) : Nat → List SlabAndRow → Option Nat
  | known, [] => some known
  | known, r :: rs =>
    match rowDef own 0 r with
    | some (_, s) => if s.reads.all known.testBit then checkRows own (s.dsts.foldl (fun b i => b ||| 2 ^ i) known) rs else none
    | none => checkRows own known rs

private theorem insAll_bits : ∀ (l : List Nat) (b : Nat) (m : Std.HashSet Nat),
    (∀ i, b.testBit i = true → m.contains i = true) →
    ∀ i, (l.foldl (fun b i => b ||| 2 ^ i) b).testBit i = true → (insAll m l).contains i = true
  | [], _, _, h => h
  | j :: l, b, m, h => by
    refine insAll_bits l (b ||| 2 ^ j) (m.insert j) fun i hi => ?_
    rw [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow, decide_eq_true_eq] at hi
    simp only [Std.HashSet.contains_insert, Bool.or_eq_true, beq_iff_eq]
    exact hi.symm.imp_right (h i)

private theorem checkRows_sound (own : Nat → Bool) (c : Circuit) (fn : Fns) : ∀ (rs pre post : List SlabAndRow)
    (known out : Nat) (m : Std.HashSet Nat), c.base.andRows = pre ++ (rs ++ post) →
    (∀ i, known.testBit i = true → m.contains i = true) → checkRows own known rs = some out →
    ∃ after, c.ix.check fn m (rowDefs own pre.length rs) = some after ∧
      ∀ i, out.testBit i = true → after.contains i = true
  | [], _, _, known, out, m, _, hm, h => by
    simp only [checkRows, Option.some.injEq] at h
    subst h
    exact ⟨m, rfl, hm⟩
  | r :: rs, pre, post, known, out, m, hc, hm, h => by
    have hc' : c.base.andRows = (pre ++ [r]) ++ (rs ++ post) := by rw [hc]; simp
    have hlen : (pre ++ [r]).length = pre.length + 1 := by simp
    have hr : c.base.andRows[pre.length]? = some r := by rw [hc]; simp
    have hi := rowDef_idx own r 0 pre.length
    unfold checkRows at h
    unfold rowDefs
    rw [← hlen]
    cases hd : rowDef own pre.length r with
    | none =>
      rw [hd] at hi
      have h0 : rowDef own 0 r = none := by simpa using hi
      rw [h0] at h
      exact checkRows_sound own c fn rs (pre ++ [r]) post known out m hc' hm h
    | some ds =>
      obtain ⟨d, s⟩ := ds
      rw [hd] at hi
      obtain ⟨⟨d0, s0⟩, h0, hs0⟩ : ∃ x, rowDef own 0 r = some x ∧ x.2 = s := by simpa using hi
      simp only at hs0
      subst hs0
      rw [h0] at h
      simp only at h
      split at h
      · rename_i hreads
        obtain ⟨hstep, hwf⟩ := rowDef_spec hd c fn hr
        obtain ⟨after, h1, h2⟩ := checkRows_sound own c fn rs (pre ++ [r]) post _ out (insAll m s0.dsts) hc'
          (insAll_bits s0.dsts known m hm) h
        refine ⟨after, ?_, h2⟩
        have hr' : s0.reads.all m.contains = true :=
          List.all_eq_true.2 fun i hi => hm i (List.all_eq_true.1 hreads i hi)
        simp only [Option.map_some, Option.toList_some, List.cons_append, List.nil_append, Circuit.Ix.check, hstep, hwf, hr',
          Bool.and_self, ↓reduceIte]
        exact h1
      · cases h

/-- The rounds from `base` on need the state there and give all 325 words. -/
private def checkParts (own : Nat → Bool) : Nat → List Part → Option Nat
  | known, [] => some known
  | known, .rounds base :: ps =>
    if (List.range 25).all (fun j => known.testBit (base + j)) then checkParts own (known ||| (2 ^ 325 - 1) <<< base) ps else none
  | known, .rows rs :: ps => (checkRows own known rs).bind fun known => checkParts own known ps

private theorem roundPairs_length (base : Nat) : (roundPairs base).length = 300 := by
  simp only [roundPairs, List.length_flatMap, List.length_map, List.length_range]
  rfl

set_option exponentiation.threshold 400 in
private theorem checkParts_sound (own : Nat → Bool) (c : Circuit) (fn : Fns) : ∀ (ps : List Part) (pre : List SlabAndRow)
    (known out : Nat) (m : Std.HashSet Nat), c.base.andRows = pre ++ ps.flatMap Part.andRows →
    (∀ i, known.testBit i = true → m.contains i = true) → checkParts own known ps = some out →
    ∃ after, c.ix.check fn m (partDefs own pre.length ps) = some after ∧
      ∀ i, out.testBit i = true → after.contains i = true
  | [], _, known, out, m, _, hm, h => by
    simp only [checkParts, Option.some.injEq] at h
    subst h
    exact ⟨m, rfl, hm⟩
  | .rounds base :: ps, pre, known, out, m, hc, hm, h => by
    simp only [checkParts] at h
    split at h
    · rename_i hst
      rw [List.flatMap_cons] at hc
      obtain ⟨m', h1, h2, h3⟩ := check_rounds c fn base 12 0 pre _ m hc (fun x hx hlt => by
        have := List.all_eq_true.1 hst (x - base) (List.mem_range.2 (by omega))
        rw [show base + (x - base) = x by omega] at this
        exact hm x this)
      rw [← List.append_assoc] at hc
      obtain ⟨after, h4, h5⟩ := checkParts_sound own c fn ps _ _ out m' hc (fun i hi => by
        rw [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq,
          Nat.testBit_two_pow_sub_one, decide_eq_true_eq] at hi
        rcases hi with hi | hi
        · exact h2 i (hm i hi)
        · exact h3 i hi.1 (by omega)) h
      refine ⟨after, ?_, h5⟩
      rw [List.length_append] at h4
      simp only [Part.andRows, List.length_map, roundPairs_length] at h4
      simp only [partDefs]
      rw [check_append]
      show (c.ix.check fn m (pairDefs pre.length (roundPairs base))).bind _ = _
      rw [show c.ix.check fn m (pairDefs pre.length (roundPairs base)) = some m' from h1]
      exact h4
    · cases h
  | .rows rs :: ps, pre, known, out, m, hc, hm, h => by
    simp only [checkParts, Option.bind_eq_some_iff] at h
    obtain ⟨known', h0, h⟩ := h
    rw [List.flatMap_cons] at hc
    obtain ⟨m', h1, h2⟩ := checkRows_sound own c fn rs pre _ known known' m hc hm h0
    rw [← List.append_assoc] at hc
    obtain ⟨after, h3, h4⟩ := checkParts_sound own c fn ps _ known' out m' hc h2 h
    refine ⟨after, ?_, h4⟩
    rw [List.length_append] at h3
    simp only [partDefs]
    rw [check_append, h1]
    exact h3

private def runOkBits (n : Nat) : Bool :=
  match checkParts (hashed n) ((clearingInputs n).foldl (fun b i => b ||| 2 ^ i) 0) (clearingParts n) with
  | some out => (List.range (clearingCircuit n).base.numWords).all out.testBit
  | none => false

private theorem runOkFast_of_bits {n : Nat} {fn : Fns} (h : runOkBits n = true) :
    (clearingCircuit n).runOkFast fn (clearingInputs n) (clearingDefs n) = true := by
  unfold runOkBits at h
  split at h
  · rename_i out hout
    obtain ⟨after, h1, h2⟩ := checkParts_sound (hashed n) (clearingCircuit n) fn (clearingParts n) [] _ out
      (insAll {} (clearingInputs n)) (clearingParts_rows n).symm
      (insAll_bits (clearingInputs n) 0 {} (fun i hi => by simp at hi)) hout
    simp only [List.length_nil] at h1
    simp only [Circuit.runOkFast, clearingDefs, h1]
    exact List.all_eq_true.2 fun i hi => h2 i (List.all_eq_true.1 h i hi)
  · cases h

private theorem clearingCircuit4_bits : runOkBits 4 = true := by kernel_decide

/-- For four orders, every word is computed from the prover's words in the order `clearingDefs 4`. -/
theorem clearingCircuit4_runOkFast :
    (clearingCircuit 4).runOkFast (fun _ => none) (clearingInputs 4) (clearingDefs 4) = true :=
  runOkFast_of_bits clearingCircuit4_bits

/-! ## Windows the circuit takes

What it refuses is `clearingCircuit_accepts_window`. -/

private def atomTest (w : Nat → BitVec 64) : Atom → Bool
  | .eq a b => a.val w == b.val w
  | .ne a b => a.val w != b.val w
  | .lt a b => decide ((a.val w).toNat < (b.val w).toNat)
  | .le a b => decide ((a.val w).toNat ≤ (b.val w).toNat)
  | .add a b c => (a.val w).toNat + (b.val w).toNat == (c.val w).toNat
  | _ => false

/-- The selector of the first case that holds in each row. -/
private def selected (w : Nat → BitVec 64) : List MuxRow → Nat → List Nat
  | [], _ => []
  | r :: rs, e => ((r.kinds.findIdx? (·.all (atomTest w))).map (e + ·)).toList ++ selected w rs (e + r.width)

/-- The words of `a` with those that the rows define. -/
private def filled (own : Nat → Bool) (rows : List SlabAndRow) (a : Array (BitVec 64)) : Array (BitVec 64) :=
  rows.foldl (fun a r =>
    match rowDef own 0 r with
    | some (_, .row dst r) => let v := rowVal dst r (fun i => a.getD i 0#64); a.setIfInBounds dst v
    | some (_, .carry dst A B cin _) =>
      let v := carryWord (A.eval fun i => a.getD i 0#64) (B.eval fun i => a.getD i 0#64)
        ((cin.eval fun i => a.getD i 0#64).getLsbD 0)
      a.setIfInBounds dst v
    | _ => a) a

/-- The statement of a window of orders `(sell, limit, capacity, market, lots)` numbered from 700 in market 9, order `i` with the
ticket `(i + 1, 2, 3, 4)`, after the chain `(5, 6, 7, 8)` and with the beacon `(11, 12, 13, 14)`, when the witness computed for it
with these ends of the price, this side with room and the order `last` at the cut satisfies every row. -/
private def takes (scale price least greatest mode last : Nat) (orders : List (Nat × Nat × Nat × Nat × Nat)) :
    Option (List (BitVec 64)) :=
  let n := orders.length
  let c := clearingCircuit n
  let cap (o : Nat × Nat × Nat × Nat × Nat) := if o.2.2.2.1 = 9 then o.2.2.1 else 0
  let sums (f : Nat × Nat × Nat × Nat × Nat → Nat) := (List.range (n + 1)).map fun k => ((orders.take k).map f).sum
  let above (p : Nat) := sums fun o => if o.1 = 0 ∧ p < o.2.1 then cap o else 0
  let upTo (p : Nat) := sums fun o => if o.1 = 1 ∧ o.2.1 ≤ p then cap o else 0
  let side (d : Nat) := sums fun o => if o.1 = d then o.2.2.2.2 else 0
  let words := [scale, price, (side 0).getLastD 0, 1, 700, 9, 5, 6, 7, 8, 0, 0, 0, 0, 11, 12, 13, 14] ++
    [scale - price, mode, 0, least, greatest, least + greatest, 2 * price, least - 1, greatest - 1] ++
    orders.zipIdx.flatMap (fun (o, i) => [o.1, o.2.1, cap o, o.2.2.2.2, 0, 700 + i, o.2.2.2.1, o.2.2.1, i + 1, 2, 3, 4]) ++
    side 0 ++ side 1 ++ [least, least - 1, greatest, greatest - 1].flatMap fun p => above p ++ upTo p
  let given := (words.map (BitVec.ofNat 64)).toArray
  let given := given ++ Array.replicate (c.base.numWords - given.size) 0#64
  let given := filled (hashed n) ((List.range n).flatMap (orderHashRows n)) given
  let given := (List.range 4).foldl (fun a j => a.setIfInBounds (chainW + j) (a.getD (linkW n n + j) 0#64)) given
  let given := given.setIfInBounds cutW (given.getD (keyW last) 0#64)
  let given := (selected (fun i => given.getD i 0#64) (clearingRows n) (baseN n)).foldl
    (fun a i => a.setIfInBounds i (BitVec.allOnes 64)) given
  let full := filled (hashed n) (compileRowProg (clearingProg n)).andRows given
  let w := fun i => full.getD i 0#64
  if c.base.andRows.all fun r => (r.a.eval w &&& r.b.eval w) ^^^ r.c.eval w == 0#64 then
    some ((List.range statementN).map w) else none

-- Buyers at 6 and 5, one of another market, and a seller at 4: the price is 5 and the buyer at 5 has what is left. The same words
-- are in the Rust test `the_statement_is_leans`.
#guard takes 10 5 5 5 1 1 [(0, 6, 2, 9, 2), (0, 5, 3, 9, 1), (0, 9, 1, 8, 0), (1, 4, 3, 9, 3)] ==
  some (windowStatement 700 9 10 5 3 (5, 6, 7, 8)
    (8948119820727306691, 3852691811875356240, 15026739598997680711, 16954930192338354432) (11, 12, 13, 14))
-- 4, 5 and 6 clear, and the middle is taken; no orders at all.
#guard (takes 10 5 4 6 0 0 [(0, 6, 1, 9, 1), (1, 4, 1, 9, 1)]).isSome
#guard (takes 10 5 0 10 0 0 []).isSome
-- Not at 4, whether the ends are said as they are or so that 4 is their middle.
#guard (takes 10 4 4 6 0 0 [(0, 6, 1, 9, 1), (1, 4, 1, 9, 1)]).isNone
#guard (takes 10 4 4 4 0 0 [(0, 6, 1, 9, 1), (1, 4, 1, 9, 1)]).isNone
-- Fills that balance, and the buyer at 6 has none of them.
#guard (takes 10 5 5 5 1 1 [(0, 6, 2, 9, 0), (0, 5, 3, 9, 3), (0, 9, 1, 8, 0), (1, 4, 3, 9, 3)]).isNone

#assert_std_axioms
  checkNoStarveKktCert_iff
  NoStarve.lots_le
  no_starve_kkt_implies_optimal_surplus
  no_starve_maximizes_surplus
  strictly_in_the_money_never_starved
  underfilled_order_is_refused
  unique_marginal_allocation_on_single_good
  unique_allocation_of_priced_good
  ladderBook_oneGood
  quote_ladder
  crossing_rule_is_needed
  priced_rule_is_needed
  priority_inversion_is_refused
  starved_order_is_refused
  excess_antitone
  canonicalClearingPrice_of_ends
  fills_same_at_every_price
  pair_inj
  entryStep_binds
  CollisionAmong.mono
  foldOrderWindow_binds
  windowOk_length
  windowOk_seq
  tieKey_lt
  windowKey_distinct
  window_is_the_log
  logged_order_never_starved
  window_settlement_unique
  noStarve_of_bands
  ts12_of_rows
  tieKey_word
  clearingCircuit_rows
  witness_chain
  witness_key
  witness_price
  witness_fills
  clearingCircuit_accepts_window
  proved_statement_is_the_logs
  proved_order_never_starved
  roundPairs_rows
  hashParts_rows
  clearingParts_rows
  clearingCircuit4_runOkFast

end PanZk.Zkvm.NoStarvationClearing
