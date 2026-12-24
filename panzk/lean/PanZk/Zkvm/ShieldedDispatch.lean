-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.DarkCoord.DispatchLocalSound
import PanZk.Bushel.UnimodularClearing
import PanZk.Zkvm.CredentialGate

/-!
# Providers that meet a demand together, each telling nobody its plant

The account `solana_squared::shielded_dispatch`. A cell asks for energy, or for hours of machines, on two buses over three periods.
Providers come in by a credential, each with one plant whose limits and costs are behind a seal (`Dsig.DarkCoord.DispatchLocal`). The cell is
cleared by prices, a proof of each provider that its plan is one its plant can run, with a bound on what the plant could have cost at the prices,
and one proof that the plans serve the demand and cost no more than `epsilon` over all the bounds (`DispatchBalance`).

* `parts_dispatch`: such parts are a dispatch (`Dispatched`): the demand is served to the unit, no other plans of these plants that serve it cost
  less but for `epsilon`, nobody would rather have run otherwise at the prices but for `epsilon`, and what the providers are paid together is what
  the demand is worth, which is public without any of them.
* `accepted_dispatch`: so are the two circuits' proofs, when the receiver put the same port digests into both. Otherwise the seal has one digest
  for the two openings that the proofs themselves have of one named port (`PortsBreak`).
* `escrow_is_credits`, `cell_has_an_exit`: the cell holds just what it owes, whoever took what before; at its deadline an ask that was not
  answered goes back.
* `one_plant_a_credential`, `no_more_plants_than_enrolled`: a credential has one plant in a cell.
* `port_hides_plan`: what is public of a provider is the seal's value at one point, which has its salt in it. Another plan has the same place in
  the same view of another seal, which differs from this one at those two points alone.

What an observer learns is the ask and its prices, how many providers there are and whether the cell was cleared. The three custodians that make the
balance's proof hold shares of the ports: any two of them together learn the plans and the costs, so the cell is shielded, not dark
(`degg-research/docs/PRIVACY_MODES.md`), against them.
-/

namespace PanZk.Zkvm.SolanaSquared.ShieldedDispatch

open Dsig.Piop
open Dsig.DarkCoord
open Dsig.DarkCoord.R1csBuilder
open Dsig.DarkCoord.Dispatch
open PanZk.Bushel.UnimodularClearing (sumGoods sumGoods_congr sumGoods_add sumGoods_zero sumGoods_mul_left sumGoods_nonneg sumGoods_le)

set_option autoImplicit false

/-! ## What a plan does -/

/-- What a plant puts into bus `b` in period `t`. -/
def puts (v : PlantVals) (q : Nat → Nat) (t b : Nat) : Nat := if v.bus = b then q t else 0

/-- Every step of the plan is one the plant can make. -/
def Legal (v : PlantVals) (q : Nat → Nat) : Prop := ∀ t < 3, StepOk v t (prevLevel v q t) (q t)

/-- What a plan is paid at the prices. -/
def credit (v : PlantVals) (price : Nat → Nat → Int) (q : Nat → Nat) : Int :=
  q 0 * busPrice price v.bus 0 + q 1 * busPrice price v.bus 1 + q 2 * busPrice price v.bus 2

/-- What the demand is worth at the prices. -/
def revenue (demand : Nat → Nat) (price : Nat → Nat → Int) : Int :=
  price 0 0 * demand 0 + price 0 1 * demand 1 + price 1 0 * demand 2 + price 1 1 * demand 3 + price 2 0 * demand 4 + price 2 1 * demand 5

/-- Prices the circuits take. -/
def Small (price : Nat → Nat → Int) : Prop := ∀ t < 3, ∀ b < 2, -2 ^ 15 ≤ price t b ∧ price t b < 2 ^ 15

theorem busPrice_small {price : Nat → Nat → Int} (h : Small price) (b : Nat) {t : Nat} (ht : t < 3) :
    -2 ^ 15 ≤ busPrice price b t ∧ busPrice price b t < 2 ^ 15 := by
  unfold busPrice; split
  · exact h t ht 1 (by decide)
  · exact h t ht 0 (by decide)

theorem credit_by_bus {v : PlantVals} (hb : v.bus ≤ 1) (price : Nat → Nat → Int) (q : Nat → Nat) : credit v price q =
    price 0 0 * puts v q 0 0 + price 0 1 * puts v q 0 1 + price 1 0 * puts v q 1 0 + price 1 1 * puts v q 1 1 +
      price 2 0 * puts v q 2 0 + price 2 1 * puts v q 2 1 := by
  have : v.bus = 0 ∨ v.bus = 1 := by omega
  rcases this with e | e <;> simp [credit, busPrice, puts, e, Int.mul_comm]

/-- The certificate's reduced cost of a plan is what it costs less what it is paid, over a constant. -/
theorem reducedCost_eq {v : PlantVals} {price : Nat → Nat → Int} (hp : Small price) {q : Nat → Nat} (hq : ∀ t < 3, q t ≤ 4) :
    (reducedCost v price q : Int) = planCost v q + 3 * costShift - credit v price q := by
  have one : ∀ t < 3, (shiftNat (q t) (busPrice price v.bus t) : Int) = costShift - q t * busPrice price v.bus t := fun t ht => by
    have hz := busPrice_small hp v.bus ht
    have h4 := hq t ht
    generalize busPrice price v.bus t = z at hz ⊢
    generalize q t = k at h4 ⊢
    unfold shiftNat costShift
    obtain rfl | rfl | rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
    all_goals omega
  have h0 := one 0 (by decide)
  have h1 := one 1 (by decide)
  have h2 := one 2 (by decide)
  simp only [reducedCost, planCost, credit, Int.natCast_add]
  rw [h0, h1, h2]; omega

theorem legal_le {v : PlantVals} (hc : v.cap ≤ 4) {q : Nat → Nat} (h : Legal v q) : ∀ t < 3, q t ≤ 4 := fun t ht => by
  rcases inStepNat_false_le (h t ht) with h | h <;> omega

/-- A port that is sealed for a plan says what the plan puts where. -/
theorem cells_are_puts {v : PlantVals} {q : Nat → Nat} {o : PortOpen} (hb : v.bus ≤ 1) (hq : ∀ t < 3, q t < 8) (len : o.cells.length = 6)
    (small : ∀ c ∈ o.cells, c < 8) (same : o.packed = planInj v q) : ∀ t < 3, ∀ b < 2, o.cells.getD (2 * t + b) 0 = puts v q t b := by
  obtain ⟨a, b, c, d, e, f, hl⟩ := list_six len
  simp only [PortOpen.packed, planInj, injAdd, hl, hornerNat] at same
  rw [hl] at small ⊢
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at small
  have h0 := hq 0 (by decide)
  have h1 := hq 1 (by decide)
  have h2 := hq 2 (by decide)
  simp only [Nat.reduceMul, Nat.reducePow] at same
  have hbus : v.bus = 0 ∨ v.bus = 1 := by omega
  intro t ht k hk
  obtain rfl | rfl | rfl : t = 0 ∨ t = 1 ∨ t = 2 := by omega
  all_goals obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
  all_goals rcases hbus with e' | e' <;> simp [e', puts] at same ⊢ <;> omega

/-! ## Sums over providers -/

theorem sum_first (f : Nat → Int) : ∀ n : Nat, sumGoods (n + 1) f = f 0 + sumGoods n fun i => f (i + 1)
  | 0 => by simp [sumGoods]
  | n + 1 => by rw [sumGoods, sum_first f n]; simp only [sumGoods]; omega

theorem sumAt_eq (k : Nat) (d : PortOpen) : ∀ l : List PortOpen,
    ((sumAt l k : Nat) : Int) = sumGoods l.length fun i => ((l[i]?.getD d).adds.getD k 0 : Nat)
  | [] => rfl
  | o :: l => by
    have := sumAt_eq k d l
    simp only [sumAt, List.map_cons, List.sum_cons, Int.natCast_add, List.length_cons] at this ⊢
    rw [sum_first, this]; simp

theorem sum_le_const {n : Nat} {f : Nat → Int} {c : Int} (h : ∀ i < n, f i ≤ c) : sumGoods n f ≤ n * c := by
  induction n with
  | zero => simp [sumGoods]
  | succ n ih =>
    have := ih fun i hi => h i (by omega)
    have := h n (by omega)
    simp only [sumGoods, Int.natCast_add, Int.add_mul]; omega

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

/-! ## The field's words as numbers -/

theorem fpOfInt_val (z : Int) : ((fpOfInt z).val : Int) = z % (p61 : Nat) := by
  unfold fpOfInt
  split
  · rename_i h
    show ((z.toNat % p61 : Nat) : Int) = _
    rw [Int.natCast_emod, Int.toNat_of_nonneg h]
  · rename_i h
    simp only [CommRingOps.neg, Fp61.neg_val, Fp61.ofNat, p61_val]
    omega

/-- A gap the circuit shows small is a number that small. -/
theorem gap_holds {G C L : Int} {slack : Nat} (hs : slack < 2 ^ 52) (hG : -2 ^ 52 < G ∧ G < 2 ^ 52) {c l : Nat} (hc : (c : Int) = C)
    (hl : (l : Int) = L) (bc : C < 2 ^ 40) (bl : L < 2 ^ 40)
    (h : CommRingOps.sub (fpOfInt G) (CommRingOps.sub (Fp61.ofNat c) (Fp61.ofNat l)) = Fp61.ofNat slack) : C - L ≤ G := by
  have hv := congrArg Fp61.val h
  have hg := fpOfInt_val G
  simp only [CommRingOps.sub, Fp61.sub_val, Fp61.ofNat] at hv
  generalize (fpOfInt G).val = g at hv hg
  rw [p61_val] at hv hg
  omega

/-- What demand is worth is far from the field's size. -/
theorem revenue_small {demand : Nat → Nat} {price : Nat → Nat → Int} (hp : Small price) (hd : ∀ k < 6, demand k < 2 ^ 32) :
    -(6 * 2 ^ 47) ≤ revenue demand price ∧ revenue demand price ≤ 6 * 2 ^ 47 := by
  have one : ∀ t < 3, ∀ b < 2, ∀ k < 6, -2 ^ 47 ≤ price t b * demand k ∧ price t b * demand k ≤ 2 ^ 47 := fun t ht b hb k hk => by
    obtain ⟨lo, hi⟩ := hp t ht b hb
    have hd := hd k hk
    have h₁ : price t b * demand k ≤ 2 ^ 15 * demand k := Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
    have h₂ : -2 ^ 15 * (demand k : Int) ≤ price t b * demand k := Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
    omega
  have := one 0 (by decide) 0 (by decide) 0 (by decide)
  have := one 0 (by decide) 1 (by decide) 1 (by decide)
  have := one 1 (by decide) 0 (by decide) 2 (by decide)
  have := one 1 (by decide) 1 (by decide) 3 (by decide)
  have := one 2 (by decide) 0 (by decide) 4 (by decide)
  have := one 2 (by decide) 1 (by decide) 5 (by decide)
  unfold revenue; omega

/-! ## A dispatch -/

/-- What a cell asks and what it is answered: the demand of bus `b` in period `t` is `demand (2 t + b)`. -/
structure Ask where
  epoch : List Nat
  demand : Nat → Nat
  price : Nat → Nat → Int
  /-- How far from the least cost the dispatch may be. -/
  epsilon : Nat

structure Ask.WF (a : Ask) : Prop where
  epoch4 : a.epoch.length = 4
  epoch32 : ∀ x ∈ a.epoch, x < 2 ^ 32
  demand32 : ∀ k < 6, a.demand k < 2 ^ 32
  price16 : Small a.price
  epsilon32 : a.epsilon < 2 ^ 32

/-- The cap the balance circuit is given for the gap between what the plans cost and what the certificates allow. -/
def Ask.gap (a : Ask) (n : Nat) : Int := a.epsilon + revenue a.demand a.price - n * 3 * costShift

/-- The plans `q` of the plants `v` serve the demand, bus by bus and period by period. -/
def Serves (n : Nat) (v : Nat → PlantVals) (q : Nat → Nat → Nat) (demand : Nat → Nat) : Prop :=
  ∀ t < 3, ∀ b < 2, sumGoods n (fun i => (puts (v i) (q i) t b : Nat)) = demand (2 * t + b)

def allCost (n : Nat) (v : Nat → PlantVals) (q : Nat → Nat → Nat) : Int := sumGoods n fun i => (planCost (v i) (q i) : Nat)

/-- **What a dispatch is.** -/
structure Dispatched (a : Ask) (n : Nat) (v : Nat → PlantVals) (q : Nat → Nat → Nat) : Prop where
  /-- Each plant can do its part. -/
  legal : ∀ i < n, Legal (v i) (q i)
  /-- The demand is served exactly. -/
  serves : Serves n v q a.demand
  /-- **No other plans of these plants that serve it cost less**, but for `epsilon`. -/
  cheap : ∀ r : Nat → Nat → Nat, (∀ i < n, Legal (v i) (r i)) → Serves n v r a.demand → allCost n v q ≤ allCost n v r + a.epsilon
  /-- **Nobody would rather have run otherwise** at these prices, but for `epsilon`: they are what each could have acted on alone. -/
  content : ∀ i < n, ∀ r, Legal (v i) r →
    credit (v i) a.price r - planCost (v i) r ≤ credit (v i) a.price (q i) - planCost (v i) (q i) + a.epsilon
  /-- **What the providers are paid is what the demand is worth**, to the unit. -/
  conserves : sumGoods n (fun i => credit (v i) a.price (q i)) = revenue a.demand a.price

theorem credits_are_revenue {n : Nat} {v : Nat → PlantVals} {q : Nat → Nat → Nat} {demand : Nat → Nat} (price : Nat → Nat → Int)
    (hb : ∀ i < n, (v i).bus ≤ 1) (h : Serves n v q demand) : sumGoods n (fun i => credit (v i) price (q i)) = revenue demand price := by
  rw [sumGoods_congr fun i hi => credit_by_bus (hb i hi) price (q i)]
  simp only [sumGoods_add, sumGoods_mul_left]
  rw [h 0 (by decide) 0 (by decide), h 0 (by decide) 1 (by decide), h 1 (by decide) 0 (by decide), h 1 (by decide) 1 (by decide),
    h 2 (by decide) 0 (by decide), h 2 (by decide) 1 (by decide)]
  rfl

/-- What a provider's proof shows of it. -/
structure Part (price : Nat → Nat → Int) (o : LocalOpen) : Prop where
  bus : o.plant.bus ≤ 1
  cap : o.plant.cap ≤ 4
  runs : ∀ t < 3, o.q t < 8 ∧ StepOk o.plant t (prevLevel o.plant o.q t) (o.q t)
  least : ∀ r, Legal o.plant r → o.dp o.plant.init ≤ reducedCost o.plant price r

theorem part_of_spec {w : Nat → Fp61} {price : Nat → Nat → Int} {epoch : List Nat} {slot : Nat} {o : LocalOpen}
    (ok : PlantOk w epoch slot o.plant) (runs : ∀ t < 3, o.q t < 8 ∧ StepOk o.plant t (prevLevel o.plant o.q t) (o.q t))
    (bell : ∀ t < 3, ∀ next ≤ 4, ∀ prior ≤ 4, StepOk o.plant t prior next →
      o.dp (5 * t + prior) ≤ rhsNat o.plant.width o.plant.m0 o.plant.m1 o.dp t next (busPrice price o.plant.bus t)) : Part price o := by
  have ok' := ok
  obtain ⟨bus, _, _, _, _, _, _, _, _, _, _, _, _, _, cap, _⟩ := ok'
  exact ⟨bus, cap, runs, localSpec_lower_le ok bell⟩

/-- **Parts that fit are a dispatch.** Each provider's certificate is a lower bound on what its plant costs at the prices, and the balance bounds
by `epsilon` what all the plans cost over all the bounds. When the balance was made of the ports the providers sealed, that is the gap between the
dispatch and the best one. -/
theorem parts_dispatch {a : Ask} (wf : a.WF) {n : Nat} (hn : n ≤ 65535) {L : Nat → LocalOpen} (parts : ∀ i < n, Part a.price (L i))
    {opens : List PortOpen} (len : opens.length = n)
    (ports : ∀ (i : Nat) (o : PortOpen), opens[i]? = some o → o.cells.length = 6 ∧ (∀ c ∈ o.cells, c < 8) ∧ o.cost < 2 ^ 16 ∧ o.lower < 2 ^ 23)
    (same : ∀ (i : Nat) (o : PortOpen), opens[i]? = some o → o.body = (L i).portBody)
    (served : ∀ k < 6, Fp61.ofNat (a.demand k) = Fp61.ofNat (sumAt opens k))
    (gap : ∃ slack < 2 ^ 52, CommRingOps.sub (fpOfInt (a.gap n))
      (CommRingOps.sub (Fp61.ofNat (sumAt opens 6)) (Fp61.ofNat (sumAt opens 7))) = Fp61.ofNat slack) :
    Dispatched a n (fun i => (L i).plant) fun i => (L i).q := by
  let d : PortOpen := ⟨[], 0, 0, 0, []⟩
  have at_ : ∀ i < n, ∃ o, opens[i]? = some o ∧ opens[i]?.getD d = o := fun i hi =>
    ⟨opens[i]'(by omega), List.getElem?_eq_getElem (by omega), by rw [List.getElem?_eq_getElem (by omega)]; rfl⟩
  have words : ∀ i < n, ∀ o, opens[i]? = some o →
      o.packed = planInj (L i).plant (L i).q ∧ o.cost = planCost (L i).plant (L i).q ∧ o.lower = (L i).dp (L i).plant.init := fun i _ o ho => by
    have := same i o ho
    simp only [PortOpen.body, LocalOpen.portBody, List.cons_append, List.nil_append, List.cons.injEq, Prod.mk.injEq, and_true] at this
    exact ⟨this.1, this.2.1, this.2.2.1⟩
  have cell : ∀ t < 3, ∀ b < 2, ∀ i < n, (opens[i]?.getD d).adds.getD (2 * t + b) 0 = puts (L i).plant (L i).q t b := fun t ht b hb i hi => by
    obtain ⟨o, ho, e⟩ := at_ i hi
    obtain ⟨h6, h8, _⟩ := ports i o ho
    rw [e, PortOpen.adds, List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega), ← List.getD_eq_getElem?_getD]
    exact cells_are_puts (parts i hi).bus (fun t ht => ((parts i hi).runs t ht).1) h6 h8 (words i hi o ho).1 t ht b hb
  have tail : ∀ i < n, (opens[i]?.getD d).adds.getD 6 0 = planCost (L i).plant (L i).q ∧
      (opens[i]?.getD d).adds.getD 7 0 = (L i).dp (L i).plant.init ∧ planCost (L i).plant (L i).q < 2 ^ 16 ∧
      (L i).dp (L i).plant.init < 2 ^ 23 := fun i hi => by
    obtain ⟨o, ho, e⟩ := at_ i hi
    obtain ⟨h6, _, hc, hl⟩ := ports i o ho
    obtain ⟨_, wc, wl⟩ := words i hi o ho
    rw [e]
    refine ⟨?_, ?_, wc ▸ hc, wl ▸ hl⟩
    · rw [← wc, PortOpen.adds, List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), h6]; rfl
    · rw [← wl, PortOpen.adds, List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), h6]; rfl
  have legal : ∀ i < n, Legal (L i).plant (L i).q := fun i hi t ht => ((parts i hi).runs t ht).2
  -- The demand.
  have serves : Serves n (fun i => (L i).plant) (fun i => (L i).q) a.demand := fun t ht b hb => by
    have sum : ((sumAt opens (2 * t + b) : Nat) : Int) = sumGoods n fun i => (puts (L i).plant (L i).q t b : Nat) := by
      rw [sumAt_eq _ d, len]
      exact sumGoods_congr fun i hi => by rw [cell t ht b hb i hi]
    have le : sumGoods n (fun i => ((puts (L i).plant (L i).q t b : Nat) : Int)) ≤ n * 4 := sum_le_const fun i hi => by
      have := legal_le (parts i hi).cap (legal i hi) t ht
      simp only [puts]; split <;> omega
    have hv := congrArg Fp61.val (served (2 * t + b) (by omega))
    have hd := wf.demand32 (2 * t + b) (by omega)
    simp only [Fp61.ofNat, p61_val] at hv
    show sumGoods n (fun i => ((puts (L i).plant (L i).q t b : Nat) : Int)) = _
    omega
  have conserves := credits_are_revenue a.price (fun i hi => (parts i hi).bus) serves
  -- The gap.
  have costs : ((sumAt opens 6 : Nat) : Int) = allCost n (fun i => (L i).plant) fun i => (L i).q := by
    rw [sumAt_eq _ d, len]; exact sumGoods_congr fun i hi => by rw [(tail i hi).1]
  have lowers : ((sumAt opens 7 : Nat) : Int) = sumGoods n fun i => ((L i).dp (L i).plant.init : Nat) := by
    rw [sumAt_eq _ d, len]; exact sumGoods_congr fun i hi => by rw [(tail i hi).2.1]
  have costs_le : allCost n (fun i => (L i).plant) (fun i => (L i).q) ≤ n * 2 ^ 16 := sum_le_const fun i hi => by
    have := (tail i hi).2.2.1
    show ((planCost (L i).plant (L i).q : Nat) : Int) ≤ 2 ^ 16
    omega
  have lowers_le : sumGoods n (fun i => (((L i).dp (L i).plant.init : Nat) : Int)) ≤ n * 2 ^ 23 :=
    sum_le_const fun i hi => by have := (tail i hi).2.2.2; omega
  obtain ⟨slack, hs, hgap⟩ := gap
  have hrev := revenue_small wf.price16 wf.demand32
  have heps := wf.epsilon32
  have small := gap_holds hs (by simp only [Ask.gap, costShift]; omega) costs lowers (by omega) (by omega) hgap
  -- Each provider's part of it.
  let over (i : Nat) (r : Nat → Nat) : Int := planCost (L i).plant r + 3 * costShift - credit (L i).plant a.price r - (L i).dp (L i).plant.init
  have over_nonneg : ∀ i < n, ∀ r, Legal (L i).plant r → 0 ≤ over i r := fun i hi r hr => by
    have h₁ := (parts i hi).least r hr
    have h₂ := reducedCost_eq (v := (L i).plant) wf.price16 (legal_le (parts i hi).cap hr)
    simp only [over]; omega
  have over_sum : ∀ r : Nat → Nat → Nat, Serves n (fun i => (L i).plant) r a.demand → sumGoods n (fun i => over i (r i)) =
      allCost n (fun i => (L i).plant) r + n * 3 * costShift - revenue a.demand a.price -
        sumGoods n fun i => ((L i).dp (L i).plant.init : Nat) := fun r hr => by
    have hc := credits_are_revenue a.price (fun i hi => (parts i hi).bus) hr
    have split_ : ∀ m : Nat, sumGoods m (fun i => over i (r i)) = sumGoods m (fun i => (planCost (L i).plant (r i) : Nat)) +
        m * 3 * costShift - sumGoods m (fun i => credit (L i).plant a.price (r i)) - sumGoods m fun i => ((L i).dp (L i).plant.init : Nat) := by
      intro m
      induction m with
      | zero => simp [sumGoods]
      | succ m ih => simp only [sumGoods, ih, over, Int.natCast_add, Int.add_mul]; omega
    rw [split_ n]; simp only [allCost]; rw [← hc]
  have all := over_sum _ serves
  have within : sumGoods n (fun i => over i (L i).q) ≤ a.epsilon := by simp only [Ask.gap] at small; omega
  refine ⟨legal, serves, fun r hr sr => ?_, fun i hi r hr => ?_, conserves⟩
  · have h₁ := over_sum r sr
    have h₂ : 0 ≤ sumGoods n fun i => over i (r i) := sumGoods_nonneg fun i hi => over_nonneg i hi _ (hr i hi)
    omega
  · have h₁ := one_le_sum (f := fun i => over i (L i).q) (fun j hj => over_nonneg j hj _ (legal j hj)) hi
    have h₂ := over_nonneg i hi r hr
    simp only [over] at h₁ h₂ within
    omega

/-! ## What the receiver has checked -/

/-- The statement of provider `i`'s proof. -/
def localStmt (a : Ask) (plants ports : List (List Nat)) (i : Nat) : LocalStmt := ⟨a.epoch, i, a.price, plants.getD i [], ports.getD i []⟩

/-- The statement of the balance. -/
def balanceStmt (a : Ask) (n : Nat) (ports : List (List Nat)) : BalanceStmt := ⟨a.epoch, (List.range 6).map a.demand, fpOfInt (a.gap n), ports⟩

/-- Digests as the receiver reads them: thirteen limbs each. -/
def Digests (n : Nat) (l : List (List Nat)) : Prop := l.length = n ∧ ∀ d ∈ l, d.length = 13 ∧ ∀ x ∈ d, x < p61

/-- What satisfies the circuits of one clearing. The receiver laid the statements itself, from the ask and one list of ports. -/
structure Accepted (a : Ask) (n : Nat) (plants ports : List (List Nat)) where
  ask : a.WF
  few : n ≤ 65535
  plantsOk : Digests n plants
  portsOk : Digests n ports
  part : Nat → Nat → Fp61
  balance : Nat → Fp61
  parts : ∀ i < n, evalR1csTape (instTape (localStmt a plants ports i).params localCircuit.tape) (part i) = true
  balances : evalR1csTape (instTape ((balanceStmt a n ports).params n) (balanceCircuit n).tape) balance = true

section
variable {a : Ask} {n : Nat} {plants ports : List (List Nat)}

theorem Digests.at_ {l : List (List Nat)} (h : Digests n l) {i : Nat} (hi : i < n) : (l.getD i []).length = 13 ∧ ∀ x ∈ l.getD i [], x < p61 := by
  have hl : i < l.length := by rw [h.1]; exact hi
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl, Option.getD_some]
  exact h.2 _ (List.getElem_mem hl)

theorem Accepted.localWF (A : Accepted a n plants ports) {i : Nat} (hi : i < n) : (localStmt a plants ports i).WF := by
  obtain ⟨p₁, p₂⟩ := A.plantsOk.at_ hi
  obtain ⟨q₁, q₂⟩ := A.portsOk.at_ hi
  exact ⟨A.ask.epoch4, A.ask.epoch32, Nat.lt_of_lt_of_le hi (Nat.le_trans A.few (by decide)), A.ask.price16, p₁, p₂, q₁, q₂⟩

theorem Accepted.balanceWF (A : Accepted a n plants ports) : (balanceStmt a n ports).WF n := by
  refine ⟨A.ask.epoch4, A.ask.epoch32, by simp [balanceStmt], fun x hx => ?_, A.portsOk.1, A.portsOk.2⟩
  obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hx
  have := A.ask.demand32 k (List.mem_range.1 hk)
  rw [p61_val]; omega

/-- The opening provider `i`'s proof has. -/
noncomputable def Accepted.opening (A : Accepted a n plants ports) (i : Nat) (hi : i < n) : LocalOpen :=
  Classical.choose (localInst_sound _ (A.localWF hi) _ (A.parts i hi)).1

/-- The openings the balance has, of all the ports. -/
noncomputable def Accepted.openings (A : Accepted a n plants ports) : List PortOpen :=
  Classical.choose (balanceInst_sound n _ A.balanceWF _ A.balances).1

/-- **Where the seal would have failed**: at a port of which the provider's proof has one opening and the balance another, of one digest. -/
def Accepted.PortsBreak (A : Accepted a n plants ports) : Prop :=
  ∃ (i : Nat) (hi : i < n) (o : PortOpen), A.openings[i]? = some o ∧ (A.opening i hi).portBody ≠ o.body ∧
    ∀ l < 13, atNat (sealWordsNat (localHeaderNat a.epoch i portTag) (A.opening i hi).portBody) l =
      atNat (sealWordsNat (localHeaderNat a.epoch i portTag) o.body) l

/-- The plant and the plan of provider `i`. -/
noncomputable def Accepted.plant (A : Accepted a n plants ports) (i : Nat) : PlantVals :=
  if hi : i < n then (A.opening i hi).plant else ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, []⟩

noncomputable def Accepted.plan (A : Accepted a n plants ports) (i : Nat) : Nat → Nat := if hi : i < n then (A.opening i hi).q else fun _ => 0

/-- **A cell whose proofs were accepted is dispatched**, by plants that are the ones sealed when the providers came in. -/
theorem accepted_dispatch (A : Accepted a n plants ports) :
    A.PortsBreak ∨ (Dispatched a n A.plant A.plan ∧ ∀ i < n, ∀ l < 13, (plants.getD i []).getD l 0 =
      atNat (sealWordsNat (localHeaderNat a.epoch i plantTag) ([((A.plant i).lo, (A.plant i).hi)] ++ saltPairsNat (A.plant i).salts)) l) := by
  refine Classical.or_iff_not_imp_left.2 fun whole => ?_
  have hb := balanceInst_sound n _ A.balanceWF _ A.balances
  have known : A.openings.length = n ∧
      (∀ (i : Nat) (o : PortOpen), A.openings[i]? = some o →
        PortOk (paramEnv ((balanceStmt a n ports).params n) A.balance) (balanceStmt a n ports).epoch i o) ∧
      (∀ k < 6, paramEnv ((balanceStmt a n ports).params n) A.balance k = Fp61.ofNat (sumAt A.openings k)) ∧
      ∃ slack < 2 ^ 52, CommRingOps.sub (paramEnv ((balanceStmt a n ports).params n) A.balance 6)
        (CommRingOps.sub (Fp61.ofNat (sumAt A.openings 6)) (Fp61.ofNat (sumAt A.openings 7))) = Fp61.ofNat slack :=
    Classical.choose_spec hb.1
  obtain ⟨len, ports_, served, gap⟩ := known
  obtain ⟨_, hdemand, hgap, hports⟩ := hb
  let L : Nat → LocalOpen := fun i => if hi : i < n then A.opening i hi else ⟨A.plant i, A.plan i, fun _ => 0, []⟩
  have hL : ∀ i (hi : i < n), L i = A.opening i hi := fun i hi => dite_eq_left hi
  have hv : ∀ i, (L i).plant = A.plant i := fun i => by simp only [L, Accepted.plant]; split <;> rfl
  have hq : ∀ i, (L i).q = A.plan i := fun i => by simp only [L, Accepted.plan]; split <;> rfl
  have spec := fun i (hi : i < n) => Classical.choose_spec (localInst_sound _ (A.localWF hi) _ (A.parts i hi)).1
  have words := fun i (hi : i < n) => (localInst_sound _ (A.localWF hi) _ (A.parts i hi)).2
  have small : ∀ i < n, i < p61 := fun i hi => by have := A.few; rw [p61_val]; omega
  constructor
  · have := parts_dispatch A.ask A.few (L := L) (opens := A.openings) (fun i hi => ?_) len (fun i o ho => ?_) (fun i o ho => ?_) (fun k hk => ?_) ?_
    · rwa [show (fun i => (L i).plant) = A.plant from funext hv, show (fun i => (L i).q) = A.plan from funext hq] at this
    · rw [hL i hi]
      obtain ⟨ok, runs, _, bell, _⟩ := spec i hi
      exact part_of_spec ok runs bell
    · obtain ⟨h₁, h₂, _, h₄, h₅, _⟩ := ports_ i o ho
      exact ⟨h₁, h₂, h₄, h₅⟩
    · have hi : i < n := by
        have := (List.getElem?_eq_some_iff.1 ho).1
        rw [show A.openings.length = n from len] at this; exact this
      rw [hL i hi]
      refine Classical.byContradiction fun ne => whole ⟨i, hi, o, ho, fun e => ne e.symm, fun l hl => ?_⟩
      obtain ⟨_, _, _, _, _, shut⟩ := spec i hi
      obtain ⟨_, _, _, _, _, _, shut'⟩ := ports_ i o ho
      have h₁ := (shut l hl).symm.trans ((words i hi).2 l hl)
      have h₂ := (shut' l hl).symm.trans (hports i hi l hl)
      rw [show portHeaderNat (balanceStmt a n ports).epoch i = localHeaderNat a.epoch i portTag by
        simp only [portHeaderNat, localHeaderNat, balanceStmt, Nat.mod_eq_of_lt (small i hi)]] at h₂
      exact h₁.trans h₂.symm
    · rw [← served k hk, hdemand k hk]
      congr 1
      simp [balanceStmt, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hk]
    · rw [hgap] at gap; exact gap
  · intro i hi l hl
    rw [← hv i, hL i hi]
    obtain ⟨ok, _⟩ := spec i hi
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, shut, _⟩ := ok
    exact ((words i hi).1 l hl).symm.trans (shut l hl)

end

/-! ## The cell -/

open CredentialGate (Book CredentialPolicy Act enrolledCount SybilBreak sybil_bound_by_enrolled_humans)

/-- What a cell is under. Its prices are not below zero and not over `cap`. -/
structure Cell where
  epoch : List Nat
  demand : Nat → Nat
  epsilon : Nat
  cap : Nat
  /-- Whose credentials it takes, and the name under which each acts once. -/
  policy : CredentialPolicy
  scope : List (BitVec 64)
  /-- Providers come in before this slot. -/
  freezes : Nat
  /-- From this one on it is not cleared any more. -/
  deadline : Nat

def Cell.ask (C : Cell) (price : Nat → Nat → Int) : Ask := ⟨C.epoch, C.demand, price, C.epsilon⟩

/-- What the asker pays in: the demand at the highest price. -/
def Cell.budget (C : Cell) : Int := revenue C.demand fun _ _ => C.cap

/-- A provider in the cell: its credential's tag for the cell, and its sealed plant. -/
structure Entry where
  tag : List (BitVec 64)
  plant : List Nat

inductive Phase where
  | open_
  /-- Cleared: the credits that wait for their providers, and what goes back to the asker. -/
  | cleared (credits : List Int) (back : Int)
  | dead (back : Int)

structure State where
  book : Book
  entries : List Entry
  escrow : Int
  phase : Phase

/-- An ask that was paid in. -/
def State.asked (C : Cell) : State := ⟨.empty, [], C.budget, .open_⟩

/-- What the cell owes. -/
def Phase.owes (C : Cell) : Phase → Int
  | .open_ => C.budget
  | .cleared credits back => sumGoods credits.length (fun i => credits.getD i 0) + back
  | .dead back => back

/-- One act on a cell at slot `now`. -/
inductive Step (C : Cell) (now : Nat) : State → State → Prop
  /-- A presentation the gate admitted (`CredentialGate.Admits`) brings a sealed plant. -/
  | enroll (s : State) (e : Entry) (b : Book) (early : now < C.freezes) (waits : s.phase = .open_) (once : s.book.act C.scope e.tag = some b) :
      Step C now s ⟨b, s.entries ++ [e], s.escrow, .open_⟩
  /-- Prices and proofs, of all who came in. -/
  | clear (s : State) (price : Nat → Nat → Int) (v : Nat → PlantVals) (q : Nat → Nat → Nat) (late : C.freezes ≤ now) (intime : now < C.deadline)
      (waits : s.phase = .open_) (prices : ∀ t < 3, ∀ b < 2, 0 ≤ price t b ∧ price t b ≤ C.cap)
      (done : Dispatched (C.ask price) s.entries.length v q) :
      Step C now s ⟨s.book, s.entries, s.escrow,
        .cleared ((List.range s.entries.length).map fun i => credit (v i) price (q i)) (C.budget - revenue C.demand price)⟩
  /-- Provider `i` takes its credit, in a note of its own. -/
  | collect (s : State) (credits : List Int) (back : Int) (i : Nat) (hi : i < credits.length) (done : s.phase = .cleared credits back) :
      Step C now s ⟨s.book, s.entries, s.escrow - credits.getD i 0, .cleared (credits.set i 0) back⟩
  /-- The asker takes what it did not spend. -/
  | refund (s : State) (credits : List Int) (back : Int) (done : s.phase = .cleared credits back) :
      Step C now s ⟨s.book, s.entries, s.escrow - back, .cleared credits 0⟩
  | expire (s : State) (late : C.deadline ≤ now) (waits : s.phase = .open_) : Step C now s ⟨s.book, s.entries, s.escrow, .dead C.budget⟩
  | reclaim (s : State) (back : Int) (over : s.phase = .dead back) : Step C now s ⟨s.book, s.entries, s.escrow - back, .dead 0⟩

inductive Runs (C : Cell) : State → State → Prop
  | refl (s : State) : Runs C s s
  | step {s t u : State} (now : Nat) (h : Step C now s t) (r : Runs C t u) : Runs C s u

theorem sum_set : ∀ (l : List Int) (i : Nat), i < l.length → sumGoods (l.set i 0).length (fun j => (l.set i 0).getD j 0) =
    sumGoods l.length (fun j => l.getD j 0) - l.getD i 0
  | [], i, h => absurd h (Nat.not_lt_zero i)
  | x :: l, 0, _ => by simp only [List.set, List.length_cons, sum_first, List.getD_cons_zero, List.getD_cons_succ]; omega
  | x :: l, i + 1, h => by
    have := sum_set l i (by simpa using h)
    simp only [List.set, List.length_cons, sum_first, List.getD_cons_zero, List.getD_cons_succ] at this ⊢
    rw [this]; omega

theorem revenue_mono {demand : Nat → Nat} {p r : Nat → Nat → Int} (h : ∀ t < 3, ∀ b < 2, p t b ≤ r t b) : revenue demand p ≤ revenue demand r := by
  have one : ∀ t < 3, ∀ b < 2, ∀ k, p t b * demand k ≤ r t b * demand k := fun t ht b hb k =>
    Int.mul_le_mul_of_nonneg_right (h t ht b hb) (Int.natCast_nonneg _)
  have := one 0 (by decide) 0 (by decide) 0
  have := one 0 (by decide) 1 (by decide) 1
  have := one 1 (by decide) 0 (by decide) 2
  have := one 1 (by decide) 1 (by decide) 3
  have := one 2 (by decide) 0 (by decide) 4
  have := one 2 (by decide) 1 (by decide) 5
  unfold revenue; omega

/-- What nobody is owed less than. -/
def Phase.Fair : Phase → Prop
  | .open_ => True
  | .cleared credits back => (∀ x ∈ credits, 0 ≤ x) ∧ 0 ≤ back
  | .dead back => 0 ≤ back

/-- What holds of a cell after any run. -/
structure Sound (C : Cell) (s : State) : Prop where
  covered : s.escrow = s.phase.owes C
  fair : s.phase.Fair
  tags : ∃ l : List (List (BitVec 64)), Book.actAll C.scope .empty l = some s.book ∧ l = s.entries.map (·.tag)

theorem actAll_snoc {scope : List (BitVec 64)} {t : List (BitVec 64)} {c : Book} : ∀ {l : List (List (BitVec 64))} {a b : Book},
    Book.actAll scope a l = some b → b.act scope t = some c → Book.actAll scope a (l ++ [t]) = some c
  | [], a, b, h, h' => by
    simp only [Book.actAll, Option.some.injEq] at h
    subst h; simp [Book.actAll, h']
  | x :: l, a, b, h, h' => by
    simp only [Book.actAll, List.cons_append] at h ⊢
    cases e : a.act scope x with
    | none => rw [e] at h; cases h
    | some y => rw [e] at h; exact actAll_snoc (l := l) h h'

theorem credit_nonneg {v : PlantVals} {price : Nat → Nat → Int} (h : ∀ t < 3, ∀ b < 2, 0 ≤ price t b) (q : Nat → Nat) : 0 ≤ credit v price q := by
  have one : ∀ t < 3, 0 ≤ (q t : Int) * busPrice price v.bus t := fun t ht => Int.mul_nonneg (Int.natCast_nonneg _) (by
    unfold busPrice; split
    · exact h t ht 1 (by decide)
    · exact h t ht 0 (by decide))
  have := one 0 (by decide)
  have := one 1 (by decide)
  have := one 2 (by decide)
  unfold credit; omega

theorem Step.sound {C : Cell} {now : Nat} {s t : State} (h : Step C now s t) (g : Sound C s) : Sound C t := by
  have hc := g.covered
  have hf := g.fair
  cases h with
  | enroll e b _ waits once =>
    obtain ⟨l, hl, rfl⟩ := g.tags
    rw [waits] at hc
    exact ⟨hc, trivial, _, actAll_snoc hl once, by simp⟩
  | clear price v q _ _ waits prices done =>
    rw [waits] at hc
    refine ⟨?_, ⟨fun x hx => ?_, ?_⟩, g.tags⟩
    · have := done.conserves
      show s.escrow = sumGoods _ _ + _
      rw [List.length_map, List.length_range, sumGoods_congr (g := fun i => credit (v i) price (q i)) fun i hi => by
        rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi]; rfl]
      rw [show sumGoods s.entries.length (fun i => credit (v i) price (q i)) = revenue C.demand price from this, hc]
      show C.budget = _; omega
    · obtain ⟨i, _, rfl⟩ := List.mem_map.1 hx
      exact credit_nonneg (fun t ht b hb => (prices t ht b hb).1) _
    · have := revenue_mono (demand := C.demand) (r := fun _ _ => (C.cap : Int)) fun t ht b hb => (prices t ht b hb).2
      show 0 ≤ C.budget - revenue C.demand price
      unfold Cell.budget; omega
  | collect credits back i hi done =>
    rw [done] at hc hf
    refine ⟨?_, ⟨fun x hx => ?_, hf.2⟩, g.tags⟩
    · have := sum_set credits i hi
      show s.escrow - credits.getD i 0 = sumGoods _ _ + back
      rw [this, hc]; simp only [Phase.owes]; omega
    · rcases List.mem_or_eq_of_mem_set hx with hx | rfl
      · exact hf.1 x hx
      · exact Int.le_refl 0
  | refund credits back done =>
    rw [done] at hc hf
    refine ⟨?_, ⟨hf.1, Int.le_refl 0⟩, g.tags⟩
    show s.escrow - back = sumGoods _ _ + 0
    rw [hc]; simp only [Phase.owes]; omega
  | expire _ waits =>
    rw [waits] at hc
    exact ⟨hc, revenue_cap_nonneg C, g.tags⟩
  | reclaim back over =>
    rw [over] at hc
    refine ⟨?_, Int.le_refl 0, g.tags⟩
    show s.escrow - back = 0
    rw [hc]; simp only [Phase.owes]; omega
where
  revenue_cap_nonneg (C : Cell) : 0 ≤ C.budget := by
    have := revenue_mono (demand := C.demand) (p := fun _ _ => 0) (r := fun _ _ => (C.cap : Int)) fun _ _ _ _ => Int.natCast_nonneg _
    have z : revenue C.demand (fun _ _ => 0) = 0 := by simp [revenue]
    unfold Cell.budget; omega

theorem Runs.sound {C : Cell} {s t : State} (h : Runs C s t) (g : Sound C s) : Sound C t := by
  induction h with
  | refl => exact g
  | step now h _ ih => exact ih (h.sound g)

theorem asked_sound (C : Cell) : Sound C (.asked C) := ⟨rfl, trivial, [], rfl, rfl⟩

/-- **The escrow is what the cell owes**, after any run. -/
theorem escrow_is_credits {C : Cell} {s : State} (h : Runs C (.asked C) s) : s.escrow = s.phase.owes C := (h.sound (asked_sound C)).covered

/-- **Every credit is there**, whoever was paid before. -/
theorem credit_is_paid {C : Cell} {s : State} (h : Runs C (.asked C) s) {credits : List Int} {back : Int} (done : s.phase = .cleared credits back)
    {i : Nat} (hi : i < credits.length) (now : Nat) :
    0 ≤ credits.getD i 0 ∧ credits.getD i 0 ≤ s.escrow ∧
      Step C now s ⟨s.book, s.entries, s.escrow - credits.getD i 0, .cleared (credits.set i 0) back⟩ := by
  have g := h.sound (asked_sound C)
  have hc := g.covered
  have hf := g.fair
  rw [done] at hc hf
  have each : ∀ j < credits.length, 0 ≤ credits.getD j 0 := fun j hj => by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]; exact hf.1 _ (List.getElem_mem hj)
  have := one_le_sum each hi
  simp only [Phase.owes] at hc
  have := hf.2
  exact ⟨each i hi, by omega, .collect s credits back i hi done⟩

/-- **An ask that nobody answers comes back**: from the deadline on by two acts that wait for nobody. -/
theorem cell_has_an_exit {C : Cell} {s : State} (h : Runs C (.asked C) s) (waits : s.phase = .open_) {now : Nat} (late : C.deadline ≤ now) :
    ∃ t u, Step C now s t ∧ Step C now t u ∧ s.escrow - u.escrow = C.budget ∧ u.escrow = 0 := by
  have hc := escrow_is_credits h
  rw [waits] at hc
  refine ⟨_, _, .expire s late waits, .reclaim _ C.budget rfl, ?_, ?_⟩
  · show s.escrow - (s.escrow - C.budget) = _; omega
  · show s.escrow - C.budget = 0; rw [hc]; simp only [Phase.owes]; omega

/-- **A credential has one plant in a cell.** -/
theorem one_plant_a_credential {C : Cell} {s : State} (h : Runs C (.asked C) s) : (s.entries.map (·.tag)).Nodup := by
  obtain ⟨l, hl, rfl⟩ := (h.sound (asked_sound C)).tags
  exact (Book.actAll_nodup C.scope _ _ _ hl).1

/-- **There are no more plants than credentials that were given out**: `acts` is what the gate's proofs show of whoever brought the entries
(`CredentialGate.admitted_holds_credential`). Otherwise the credentials' hash failed at calls the acts name. -/
theorem no_more_plants_than_enrolled {C : Cell} {s : State} (h : Runs C (.asked C) s) (issuer : C.policy.issuerPkDigest.length = 4)
    (enrolled : PanZk.Pool.PoolSpend.Pool) (acts : List (Act C.policy enrolled C.scope)) (who : acts.map (·.tag) = s.entries.map (·.tag)) :
    s.entries.length ≤ enrolledCount C.policy.dCred enrolled ∨ SybilBreak C.policy enrolled C.scope acts := by
  obtain ⟨l, hl, rfl⟩ := (h.sound (asked_sound C)).tags
  have same : acts.length = s.entries.length := by simpa using congrArg List.length who
  rw [← same]
  exact sybil_bound_by_enrolled_humans C.policy issuer enrolled C.scope acts .empty s.book (by rw [who]; exact hl)

/-! ## What is seen -/

/-- A seal: a digest for each header and body. -/
abbrev Seal := List (Nat × Nat) × List (Nat × Nat) → List Nat

/-- What is public of the ports of a cell, by the seal `H`. -/
def view (H : Seal) (epoch : List Nat) (bodies : List (List (Nat × Nat))) : List (List Nat) :=
  bodies.zipIdx.map fun x => H (localHeaderNat epoch x.2 portTag, x.1)

/-- `H` with its values at `p` and `q` exchanged. -/
def exchange (H : Seal) (p q : List (Nat × Nat) × List (Nat × Nat)) : Seal := fun x => if x = p then H q else if x = q then H p else H x

/-- Exchanging twice is nothing: it is a bijection of seals. -/
theorem exchange_twice (H : Seal) (p q : List (Nat × Nat) × List (Nat × Nat)) : exchange (exchange H p q) p q = H := by
  funext x
  by_cases hp : x = p
  · subst hp
    by_cases hq : q = x
    · subst hq; simp [exchange]
    · simp [exchange, hq]
  · by_cases hq : x = q
    · subst hq; simp [exchange, hp]
    · simp [exchange, hp, hq]

/-- **A port says nothing of its plan.** Put another body at one place, any plan and cost with a salt of its own. The view is the one that the
seal with two values exchanged gives of the first bodies. So over a random seal the two views have one distribution, for whoever does not ask the
seal at a point that has a provider's salt in it. -/
theorem port_hides_plan (H : Seal) (epoch : List Nat) (l r : List (List (Nat × Nat))) (x y : List (Nat × Nat)) :
    view (exchange H (localHeaderNat epoch l.length portTag, x) (localHeaderNat epoch l.length portTag, y)) epoch (l ++ x :: r) =
      view H epoch (l ++ y :: r) := by
  have slot : ∀ {i j : Nat}, localHeaderNat epoch i portTag = localHeaderNat epoch j portTag → i = j := fun h => by
    simpa [localHeaderNat] using h
  have other : ∀ (b : List (Nat × Nat)) (i : Nat), i ≠ l.length →
      exchange H (localHeaderNat epoch l.length portTag, x) (localHeaderNat epoch l.length portTag, y) (localHeaderNat epoch i portTag, b) =
        H (localHeaderNat epoch i portTag, b) := fun b i ne => by
    simp only [exchange]
    rw [ite_eq_right fun h => ne (slot (Prod.mk.inj h).1), ite_eq_right fun h => ne (slot (Prod.mk.inj h).1)]
  simp only [view, List.zipIdx_append, List.zipIdx_cons, List.map_append, List.map_cons, Nat.zero_add]
  congr 1
  · refine List.map_congr_left fun p hp => other _ _ ?_
    have := List.snd_lt_of_mem_zipIdx hp
    omega
  · congr 1
    · simp [exchange]
    · refine List.map_congr_left fun p hp => other _ _ ?_
      have := List.le_snd_of_mem_zipIdx hp
      omega

#assert_std_axioms parts_dispatch accepted_dispatch Step.sound escrow_is_credits credit_is_paid cell_has_an_exit one_plant_a_credential
  no_more_plants_than_enrolled exchange_twice port_hides_plan

end PanZk.Zkvm.SolanaSquared.ShieldedDispatch
