-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.ShieldedFlowDeferred
import PanZk.Pool.FlowOrderNoise
import PanZk.Pool.FlowClearingSearch

/-!
# The sum a deferred clearing needs

The same ordered list supplies the wire ciphertexts and the escrow
commitments of the spends. The original wire theorem takes the four linked
draws of each admission, a bounded opening of that sum and the opened
spend traces. It derives the reserve-free port equations, with the
exceptional cases of those checkers explicit. Commitments are compared
on the public side. There is no equality of private openings as a premise.

The common step takes the successful branch of either admission proof.
It takes no draw count and allows the admission equations to be checked
outside the order circuit. It still requires an admitted order and exact
agreement of its wire entry. A caller with an exceptional draw must keep
that branch separately.

A verifier still has to authenticate the key, establish the mask relation
for the opening shares and check the draws and the clearing policy. The
statement is independent of how those checks are split across proofs.
-/

namespace PanZk.Zkvm.ShieldedFlowOpening

open PanZk.Pool
open PanZk.Pool.FlowCurve
open PanZk.Pool.MultiVenueSuperposition
open PanZk.Pool.FlowKeeperSettle (Market Order Clear grains boughtOf soldOf)
open PanZk.Pool.FlowOrderAdmission (Ladder)
open PanZk.Pool.NoteLedger
open PanZk.Pool.Pool5Spend (note5Tag)
open PanZk.Pool.SwapClear (Each)
open PanZk.Zkvm.ShieldedPublicLiquidity
open PanZk.Zkvm.ShieldedFlowFrozenExit
open PanZk.Zkvm.ShieldedFlowDeferred
open Dsig.Spine.PrimeField (PField)

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 640

variable {d : Nat} {scope : List Word} {m : Market}

structure Priced (l : Ladder) (c : Clear) : Prop where
  price : c.price.toNat = l.base.toNat + l.step.toNat * c.tick.toNat
  size : c.size = l.size
  buy : c.kBuy.toNat ≤ grains
  sell : c.kSell.toNat ≤ grains

theorem enough {l : Ladder} {c : Clear} (h : Priced l c) {o : Order}
    (least : grains * l.unit o ≤ o.collateral.toNat)
    (funded : o.qty.toNat * o.collateral.toNat ≤ o.amount.toNat) :
    o.spent c ≤ o.amount.toNat := by
  refine Order.funded funded ?_ (fun live => Nat.le_trans (Nat.mul_le_mul_left _ ?_) least)
  · have buy := h.buy
    have := h.sell
    unfold Order.share
    split <;> split <;> (try split) <;> omega
  · cases side : o.sell
    · have le : c.tick.toNat ≤ o.tick.toNat := by
        apply Nat.le_of_not_gt
        intro bad
        exact live (by simp [Order.share, side, Nat.not_lt.mpr (Nat.le_of_lt bad), Nat.ne_of_lt bad])
      simp only [Ladder.unit, side, Bool.false_eq_true, ite_false, h.price]
      exact Nat.add_le_add_left (Nat.mul_le_mul_left _ le) _
    · simp [Ladder.unit, side, h.size]

/-- Commitment matching also fixes how many spends there are and their order. -/
theorem matched {Q : Asked} (hm : m.Shaped) :
    ∀ {xs : List SpendPub} {os : List (SpendOpen d scope)} {l : List Order},
      Each SpendOpen.Of xs os →
      (∀ z ∈ os, Q note5Tag z.intent.block) →
      (∀ o ∈ l, o.Shaped ∧ Q note5Tag (escrowNote m o).block) →
      xs.map SpendPub.intent = l.map (fun o => o.note m) →
      os.map (·.intent) = l.map (escrowNote m) ∨ Collide Q
  | _, _, [], .nil, _, _, _ => .inl rfl
  | _, _, _ :: _, .nil, _, _, e => by cases e
  | _ :: _, _ :: _, [], .cons _ _, _, _, e => by cases e
  | _ :: _, z :: os, o :: l, .cons hz rest, qz, qo, e => by
    obtain ⟨head, tail⟩ := List.cons.inj e
    obtain ⟨shape, asked⟩ := qo o List.mem_cons_self
    rcases Note.cm_inj hz.shaped.1 (escrowNote_shaped hm shape)
        (qz z List.mem_cons_self) asked (hz.cms.1.trans head) with eq | collision
    · exact (matched hm rest (fun y hy => qz y (List.mem_cons_of_mem _ hy))
        (fun y hy => qo y (List.mem_cons_of_mem _ hy)) tail).imp
        (fun t => by simp only [List.map_cons, eq, t]) id
    · exact .inr collision

abbrev Row := WireFlowOrder × WireDraws

def orders {α : Type} (rs : List (WireFlowOrder × α)) : List Order := rs.map fun p => p.1.ord

/-- What the receiver decodes, computed from the submitted ciphertexts. -/
def opened {α : Type} (rs : List (WireFlowOrder × α)) (mask : CrtPoly) : FlowStepSchedule :=
  decodeAggregate (crtSub (crtSumBatch (rs.map fun p => p.1.w)) mask)

/-- In the absence of a reserve, `flow_route` takes the first candidate
that the venue pays in full. A quote is a deterministic function of the
venue state and requested crossing. Its authentication is a separate
obligation. A balanced crossing requires no quote. -/
def choose (l : Ladder) (quote : Clear → Nat → Nat → Option Nat)
    (s : FlowStepSchedule) : Option Clear :=
  let prices := fun t => BitVec.ofNat 64 (l.base.toNat + l.step.toNat * t)
  let choices := (FlowClearingSearch.full s).clearings prices l.size true
  choices.find? fun c =>
    let i : Fin 128 := ⟨min c.tick.toNat 127, by omega⟩
    let b := boughtOf s i c.kBuy.toNat
    let u := soldOf s i c.kSell.toNat
    (poolMoves c b u (quote c b u)).isSome

/-- The port covers both notes and waiting orders even if every owner
collects after a crossing, in any order. The venue can improve its quote. -/
theorem port_cover {b u : Nat} {lam tok : Int} {c : Clear}
    {cash₀ cash₁ stock₀ stock₁ : Nat} {portMoney portGoods : Int}
    (price : AtPrice c b u lam tok)
    (a : cash₁ + b * c.price.toNat = cash₀ + u * c.price.toNat)
    (g : stock₁ + u * c.size.toNat = stock₀ + b * c.size.toNat)
    (old : (cash₀ : Int) ≤ portMoney ∧ (stock₀ : Int) ≤ portGoods) :
    (cash₁ : Int) ≤ portMoney + lam ∧ (stock₁ : Int) ≤ portGoods + tok := by
  rcases price with ⟨rfl, rfl, rfl⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> omega

/-- Use the successful entry relation, including when compact admission
supplies `Admitted ... []` and has checked the sums separately. The proof
links the exact submitted ciphertext list to the schedules used for issue. -/
theorem clear_from_entries {α : Type} {a : Fin flowRank → CrtVecFlow} {s pk : FlowCoeffs} {K : Nat}
    (hs : KeyBound K s) (hp : KeyBound K pk) (cap : K ≤ 2 ^ 40)
    (hm : m.Shaped) (ne : m.money ≠ m.goods) {l : Ladder} (most : l.most.toNat ≤ 2 ^ 30)
    {rs : List (WireFlowOrder × α)}
    (count : 2 ≤ rs.length ∧ rs.length ≤ 48)
    (passed : ∀ p ∈ rs, ∃ cm fee dg eqs,
      FlowOrderAdmission.Admitted m l cm fee dg eqs p.1.ord p.1.bs)
    (linked : ∀ p ∈ rs, p.1.matchesEntry a s pk)
    {flood : Fin 256 → Int} (hf : IntNormLe (2048 * 2 ^ 64) flood)
    {mask : CrtPoly}
    (shares : mask = crtAdd (keyMask (flowHat s) (crtVecSumBatch (rs.map fun p => p.1.u))) (encodeIntPoly flood))
    {c : Clear} {i : Fin 128} (tick : c.tick.toNat = i.val) (price : Priced l c)
    {quote : Clear → Nat → Nat → Option Nat}
    (policy : choose l quote (opened rs mask) = some c)
    {Q : Asked} {L M : Notes} (g : Good Q d scope L)
    {xs : List SpendPub} {os : List (SpendOpen d scope)} (ops : Each SpendOpen.Of xs os)
    (bound : xs.map SpendPub.intent = (orders rs).map (fun o => o.note m))
    (qz : ∀ z ∈ os, Q note5Tag z.intent.block)
    (qo : ∀ o ∈ orders rs, Q note5Tag (escrowNote m o).block)
    {t : Act d scope} (ins : t.ins = os.flatMap fun o => [o.in₀, o.in₁])
    (change : t.outs = os.flatMap fun o => [o.keep₀, o.keep₁])
    (hq : t.Hashed Q) (step : L.act t = some M) (old : List Waits) :
    let b := boughtOf (opened rs mask) i c.kBuy.toNat
    let u := soldOf (opened rs mask) i c.kSell.toNat
    (choose l quote (sumSchedules ((orders rs).map Order.schedule)) = some c ∧
      Issued m c i ((orders rs).zip os) xs t ∧ Good Q d scope M ∧
      cash m M (waiting c (orders rs) ++ old) + b * c.price.toNat = cash m L old + u * c.price.toNat ∧
      stock m M (waiting c (orders rs) ++ old) + u * c.size.toNat = stock m L old + b * c.size.toNat) ∨
      (∃ x ∈ t.ins, Break Q d L.made x) ∨ Collide Q := by
  have exactSum : OpensExactly (flowHat s) (rs.map fun p => p.1.toSuperposition s pk) flood := by
    have same : rs.map (fun p => p.1.toSuperposition s pk) =
        (rs.map fun p => (p.1.ord, p.1.bs)).map (admissionEntry a s pk) := by
      rw [List.map_map]
      apply List.map_congr_left
      intro p h
      obtain ⟨hu, hw⟩ := linked p h
      unfold WireFlowOrder.toSuperposition
      rw [hu, hw]
      rfl
    rw [same]
    refine computed_batch_exact (B := 48) (market := m) a hs hp cap most _ ?_
      (Nat.le_refl 48) ?_ flood hf
    · simpa only [List.length_map] using count.2
    · intro y hy
      obtain ⟨p, mem, rfl⟩ := List.mem_map.mp hy
      exact passed p mem
  have eq : opened rs mask = sumSchedules ((orders rs).map Order.schedule) := by
    rw [opened, shares]
    simpa only [orders, List.map_map, Function.comp_def, WireFlowOrder.toSuperposition_wide] using! exactSum.2
  have terms : ∀ o ∈ orders rs, o.Shaped ∧ o.tick.toNat < 128 ∧ o.spent c ≤ o.amount.toNat := by
    intro o mem
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp mem
    obtain ⟨_, _, _, _, ok⟩ := passed p hp
    exact ⟨ok.shaped, ok.tick, enough price ok.least ok.funded⟩
  rcases matched hm ops qz (fun o ho => ⟨(terms o ho).1, qo o ho⟩) bound with e | coll
  · have len := congrArg List.length e
    simp only [List.length_map] at len
    have issue : Issued m c i ((orders rs).zip os) xs t := by
      constructor
      · exact tick
      · rw [List.map_fst_zip (by omega)]
        exact fun o ho => (terms o ho).2.1
      · rw [List.map_fst_zip (by omega)]
        exact fun o ho => (terms o ho).2.2
      · rw [List.map_snd_zip (by omega)]
        exact ops
      · rw [List.map_fst_zip (by omega), List.map_snd_zip (by omega)]
        exact e
      · rw [List.map_snd_zip (by omega)]
        exact ins
      · rw [List.map_snd_zip (by omega)]
        exact change
    rw [eq] at policy ⊢
    exact (clear_balance g ne tick (fun o ho => (terms o ho).2.1)
      (fun o ho => (terms o ho).2.2) ops e ins change hq step old).imp (fun h => ⟨policy, issue, h⟩) Or.inl
  · exact .inr (.inr coll)

theorem clear_from_wire {a : Fin flowRank → CrtVecFlow} {s pk : FlowCoeffs} {K : Nat}
    (hs : KeyBound K s) (hp : KeyBound K pk) (cap : K ≤ 2 ^ 40)
    (hm : m.Shaped) (ne : m.money ≠ m.goods) {l : Ladder} (most : l.most.toNat ≤ 2 ^ 30)
    {S0 : List (PField q0)} {S1 : List (PField q1)} {rs : List Row}
    (count : 2 ≤ rs.length ∧ rs.length ≤ 48)
    (passed : ∀ p ∈ rs, WireAdmitted m l a s pk S0 S1 p.1 p.2)
    {flood : Fin 256 → Int} (hf : IntNormLe (2048 * 2 ^ 64) flood)
    {mask : CrtPoly}
    (shares : mask = crtAdd (keyMask (flowHat s) (crtVecSumBatch (rs.map fun p => p.1.u))) (encodeIntPoly flood))
    {c : Clear} {i : Fin 128} (tick : c.tick.toNat = i.val) (price : Priced l c)
    {quote : Clear → Nat → Nat → Option Nat}
    (policy : choose l quote (opened rs mask) = some c)
    {Q : Asked} {L M : Notes} (g : Good Q d scope L)
    {xs : List SpendPub} {os : List (SpendOpen d scope)} (ops : Each SpendOpen.Of xs os)
    (bound : xs.map SpendPub.intent = (orders rs).map (fun o => o.note m))
    (qz : ∀ z ∈ os, Q note5Tag z.intent.block)
    (qo : ∀ o ∈ orders rs, Q note5Tag (escrowNote m o).block)
    {t : Act d scope} (ins : t.ins = os.flatMap fun o => [o.in₀, o.in₁])
    (change : t.outs = os.flatMap fun o => [o.keep₀, o.keep₁])
    (hq : t.Hashed Q) (step : L.act t = some M) (old : List Waits) :
    let b := boughtOf (opened rs mask) i c.kBuy.toNat
    let u := soldOf (opened rs mask) i c.kSell.toNat
    (choose l quote (sumSchedules ((orders rs).map Order.schedule)) = some c ∧
      Issued m c i ((orders rs).zip os) xs t ∧ Good Q d scope M ∧
      cash m M (waiting c (orders rs) ++ old) + b * c.price.toNat = cash m L old + u * c.price.toNat ∧
      stock m M (waiting c (orders rs) ++ old) + u * c.size.toNat = stock m L old + b * c.size.toNat) ∨
      (∃ x ∈ t.ins, Break Q d L.made x) ∨ Collide Q ∨
      (∃ p ∈ rs, WireBadDraw a s pk S0 S1 p.1 p.2) := by
  rcases admitted_batch_exact a hs hp cap most rs count.2 (Nat.le_refl 48) passed flood hf with
    ⟨linked, _⟩ | bad
  · have entry : ∀ p ∈ rs, ∃ cm fee dg eqs,
        FlowOrderAdmission.Admitted m l cm fee dg eqs p.1.ord p.1.bs := by
      intro p mem
      obtain ⟨_, _, _, _, _, _, _, _, ok, _⟩ := passed p mem
      exact ⟨_, _, _, _, ok⟩
    exact (clear_from_entries hs hp cap hm ne most count entry linked hf shares tick price policy
      g ops bound qz qo ins change hq step old).imp id (fun h => h.imp id Or.inl)
  · exact .inr (.inr (.inr bad))

#assert_std_axioms clear_from_entries clear_from_wire port_cover

end PanZk.Zkvm.ShieldedFlowOpening
