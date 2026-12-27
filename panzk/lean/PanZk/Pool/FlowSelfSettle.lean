-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Pool.FlowKeeperSettle
import Dsig.Compiler.SlabMulWords

/-!
# An order of a flow curve that its owner settles

An order whose owner gave nobody its opening is in the sum of its batch as every other is, and the block that clears the batch cannot pay it. That
block records what the batch cleared at beside the order's escrow commitment (`Pending`). In a later block the owner proves that two notes are what the
rule of `FlowKeeperSettle` makes of that escrow at that clearing.

**The statement has no grains in it.** `settleCircuit` names the grains that the venue gave and took, which for one order are its fill. `selfCircuit`
is the same body with these two words in the witness: public are the market, the clearing and three commitments (`selfPublics`).

**What it does not say.** `SelfOk` conserves within the order, against a venue whose part nobody sees. That the parts of all orders come to what the
venue traded holds when the escrow's order is the one that was summed (`Hybrid.crossed`). An escrow whose ciphertext says something else breaks that, so an
order without an opening has to be shown to be the one it encrypts before it is summed.
-/

namespace PanZk.Pool.FlowSelfSettle

open Dsig.Compiler.SlabCircuit Dsig.Compiler.SlabGadgets Dsig.Compiler.SlabDsl
open PanZk.Pool.PoolSpend (TraceCollision)
open PanZk.Pool.SwapClear (Word Each none4)
open PanZk.Pool.FlowCurve (FlowStepSchedule sumSchedules)
open PanZk.Pool.FlowKeeperSettle

set_option autoImplicit false

/-! ## A batch of both kinds -/

/-- The orders of a batch: those a keeper settles, and those that wait for their owners. -/
structure Hybrid where
  kept : List Order
  waiting : List Order

def Hybrid.orders (b : Hybrid) : List Order := b.kept ++ b.waiting
def Hybrid.sums (b : Hybrid) : FlowStepSchedule := sumSchedules (b.orders.map Order.schedule)

theorem sumSchedules_perm {l l' : List FlowStepSchedule} (h : l.Perm l') : sumSchedules l = sumSchedules l' := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp only [sumSchedules, ih]
  | swap a b l => simp only [sumSchedules, FlowStepSchedule.mk.injEq]; constructor <;> funext t <;> omega
  | trans _ _ a b => exact a.trans b

/-- **Who settles which order changes nothing of the clearing**: the sums are the same, and all that is read off them. -/
theorem clearing_invariant {b b' : Hybrid} (h : b.orders.Perm b'.orders) : b.sums = b'.sums := sumSchedules_perm (h.map _)

/-- **What the two parts trade is what the sums say**: the grains of the kept orders and of the waiting ones come to `boughtOf` and `soldOf`. -/
theorem Hybrid.crossed {b : Hybrid} {c : Clear} {t : Fin 128} (hc : c.tick.toNat = t.val) (ht : ∀ o ∈ b.orders, o.tick.toNat < 128) :
    (b.kept.map (buys c)).sum + (b.waiting.map (buys c)).sum = boughtOf b.sums t c.kBuy.toNat ∧
    (b.kept.map (sells c)).sum + (b.waiting.map (sells c)).sum = soldOf b.sums t c.kSell.toNat := by
  have x := bought_of_aggregate hc ht
  have y := sold_of_aggregate hc b.orders
  rw [total_some] at x y
  simp only [Hybrid.orders, List.map_append, List.sum_append] at x y
  exact ⟨by simpa only [Hybrid.sums, Hybrid.orders, List.map_append] using x, by simpa only [Hybrid.sums, Hybrid.orders, List.map_append] using y⟩

/-! ## Orders that meet nobody

At the tick that clears (`Clears`) there may be nobody on one side. Such a batch clears too, with no grain for the orders at the tick (`FlowClear::nothing`): it is one of the clearings that a sum makes, so whoever
opens the sum comes to it, and no order of an opened sum is left in between. -/

theorem zero_of_sum {A : Type} (f : A → Nat) : ∀ {l : List A}, (l.map f).sum = 0 → ∀ a ∈ l, f a = 0
  | [], _, _, h => nomatch h
  | x :: l, z, a, h => by
    simp only [List.map_cons, List.sum_cons] at z
    rcases List.mem_cons.1 h with rfl | h
    · omega
    · exact zero_of_sum f (by omega) a h

/-- **Orders that meet nobody have all of it back**: where one side of the clearing tick is empty, the clearing without a grain for the orders at the tick gives no grain to any order of the batch, crosses none with the
venue, and pays each its whole escrow. -/
theorem orders_that_meet_nobody_have_all_back {c : Clear} {t : Fin 128} (hc : c.tick.toNat = t.val) (kb : c.kBuy.toNat = 0) (ks : c.kSell.toNat = 0) {l : List Order}
    (ht : ∀ o ∈ l, o.tick.toNat < 128) (clears : Clears (sumSchedules (l.map Order.schedule)) t)
    (alone : FlowCurve.buyDemandByTick (sumSchedules (l.map Order.schedule)) t = 0 ∨ FlowCurve.sellSupplyByTick (sumSchedules (l.map Order.schedule)) t = 0) :
    boughtOf (sumSchedules (l.map Order.schedule)) t c.kBuy.toNat = 0 ∧ soldOf (sumSchedules (l.map Order.schedule)) t c.kSell.toNat = 0 ∧
      ∀ o ∈ l, o.mint c = if o.sell then (0, o.amount.toNat) else (o.amount.toNat, 0) := by
  have mono := (FlowCurve.prefix_sum_excess_demand_exact_and_monotone (l.map Order.schedule)).2.2
  have x := bought_of_aggregate hc ht
  have y := sold_of_aggregate hc l
  rw [total_some] at x y
  generalize sumSchedules (l.map Order.schedule) = s at *
  have past : demandPast s t = 0 ∧ supplyPast s t = 0 := by
    obtain ⟨a, b⟩ := clears
    have d : demandPast s t ≤ FlowCurve.buyDemandByTick s t := by
      unfold demandPast; split
      · exact (mono t _ (Nat.le_succ _)).1
      · exact Nat.zero_le _
    have u : supplyPast s t ≤ FlowCurve.sellSupplyByTick s t := by
      unfold supplyPast; split
      · exact (mono _ t (Nat.sub_le _ _)).2.1
      · exact Nat.zero_le _
    omega
  have b : boughtOf s t c.kBuy.toNat = 0 := by simp [boughtOf, past.1, kb]
  have g : soldOf s t c.kSell.toNat = 0 := by simp [soldOf, past.2, ks]
  refine ⟨b, g, fun o ho => ?_⟩
  have h₁ := zero_of_sum _ (x.trans b) o ho
  have h₂ := zero_of_sum _ (y.trans g) o ho
  have z : o.fill c = 0 := by
    unfold buys at h₁; unfold sells at h₂
    cases e : o.sell <;> simp only [e, ite_true, ite_false, Bool.false_eq_true] at h₁ h₂ <;> assumption
  simp only [Order.mint, Order.got, Order.spent, z, Nat.zero_mul, Nat.sub_zero]

/-! ## The circuit -/

/-- The public words of an order that its owner settles. -/
def selfPublics (m : Market) (c : Clear) (s : Slot) : List Word :=
  m.venue ++ m.money ++ m.goods ++ [c.tick, c.price, c.size, c.kBuy, c.kSell] ++ (s.1 ++ s.2.1 ++ s.2.2)

def PubWires.selfWords (p : PubWires) (w : Nat → Word) : List Word :=
  p.venue.vals w ++ p.money.vals w ++ p.goods.vals w ++ [p.tick.val w, p.price.val w, p.size.val w, p.kBuy.val w, p.kSell.val w]

/-- The words of `allocPub`, the grains of the venue in the witness. -/
def allocSelf : SlabM (PubWires × SlotWires) := do
  let venue ← allocPubVec 4
  let money ← allocPubVec 4
  let goods ← allocPubVec 4
  let tick ← allocPubWord
  let price ← allocPubWord
  let size ← allocPubWord
  let kBuy ← allocPubWord
  let kSell ← allocPubWord
  let escrow ← allocPubVec 4
  let toMoney ← allocPubVec 4
  let toGoods ← allocPubVec 4
  let into ← allocPrivWord
  let out ← allocPrivWord
  return ({ venue, money, goods, tick, price, size, kBuy, kSell, into, out }, ⟨escrow, toMoney, toGoods⟩)

def selfM : SlabM (PubWires × SlotWires) := do
  let x ← allocSelf
  bodyM x.1 [x.2]
  return x

def selfCircuit : SlabCircuit := SlabM.build selfM

/-- What an accepted proof says of the escrow, whoever made it. -/
def SelfOk (m : Market) (c : Clear) (s : Slot) : Prop := ∃ o, SlotOk m c s o

theorem allocSelf_sound (w : Nat → Word) :
    SlabSoundPub w allocSelf (fun x => PubWires.selfWords x.1 w ++ (x.2.escrow.vals w ++ x.2.money.vals w ++ x.2.goods.vals w)) (fun _ => True) where
  pub_map s := by simp [allocSelf, allocPubVec, allocPubWord, allocPrivWord, PubWires.selfWords, WWord.val, List.append_assoc]
  sound := ⟨fun _ _ => trivial⟩

theorem selfM_sound (w : Nat → Word) :
    SlabSoundPub w selfM (fun x => PubWires.selfWords x.1 w ++ (x.2.escrow.vals w ++ x.2.money.vals w ++ x.2.goods.vals w))
      (fun x => SelfOk (x.1.market w) (x.1.clear w) (x.2.vals w)) where
  pub_map s := by
    simp only [selfM, SlabM.run_bind, SlabM.run_pure, bodyM_pub]
    exact (allocSelf_sound w).pub_map s
  sound := by
    unfold selfM
    apply (allocSelf_sound w).sound.step; intro x _
    apply (bodyM_sound w x.1 [x.2]).step; intro _ ⟨os, ok⟩
    apply SlabSound.pure
    have e := ok.each
    simp only [List.map_cons, List.map_nil] at e
    cases e with
    | cons h _ => exact ⟨_, h⟩

/-- **A satisfying trace is a settlement of that escrow at that clearing.** -/
theorem selfCircuit_sound {m : Market} {c : Clear} {s : Slot} (hm : m.Shaped) (hs : Slot.Shaped s) {w : Nat → Word}
    (sat : selfCircuit.Sat (selfPublics m c s) w) : SelfOk m c s := by
  obtain ⟨hio, ok⟩ := SlabM.run_sound (selfM_sound w) sat
  generalize (selfM.run SlabSt.empty).1 = x at hio ok
  obtain ⟨s₁, s₂, s₃⟩ := s
  obtain ⟨h₁, h₂, h₃⟩ := hs
  simp only [selfPublics, PubWires.selfWords, List.append_assoc] at hio h₁ h₂ h₃
  obtain ⟨e₁, hio⟩ := List.append_inj hio (by simp [hm.venue])
  obtain ⟨e₂, hio⟩ := List.append_inj hio (by simp [hm.money])
  obtain ⟨e₃, hio⟩ := List.append_inj hio (by simp [hm.goods])
  obtain ⟨e₄, hio⟩ := List.append_inj hio rfl
  obtain ⟨e₅, hio⟩ := List.append_inj hio (by simp [h₁])
  obtain ⟨e₆, e₇⟩ := List.append_inj hio (by simp [h₂])
  simp only [List.cons.injEq, and_true] at e₄
  obtain ⟨q₁, q₂, q₃, q₄, q₅⟩ := e₄
  obtain ⟨mv, mm, mg⟩ := m; obtain ⟨ct, cp, cs, cb, ck⟩ := c
  simp only at e₁ e₂ e₃ q₁ q₂ q₃ q₄ q₅
  subst e₁ e₂ e₃ q₁ q₂ q₃ q₄ q₅ e₅ e₆ e₇
  exact ok

/-- **The owner is paid what a keeper would have paid it.** Beside the escrow of `o` an accepted proof has the two notes that `keeper_zero_theft_authority`
finds in a keeper's settlement at the same clearing, or two of the hashed blocks collide. -/
theorem self_settle_payout_eq_keeper_payout {m : Market} {c : Clear} (hm : m.Shaped) {o : Order} (ho : o.Shaped) {x y : List Word}
    (hx : x.length = 4) (hy : y.length = 4) {w : Nat → Word} (sat : selfCircuit.Sat (selfPublics m c (o.note m, x, y)) w) :
    (o.note m, x, y) = o.slot m c ∨ o.note m = none4 ∨ ∃ j : Order, TraceCollision (o.queries m ++ j.queries m) := by
  obtain ⟨f, h⟩ := selfCircuit_sound hm ⟨rfl, hx, hy⟩ sat
  cases f with
  | none => exact .inr (.inl (Prod.mk.inj h).1)
  | some j =>
    obtain ⟨hj, _, a, b, ha, hb, e⟩ := h
    obtain ⟨e₁, e⟩ := Prod.mk.inj e
    obtain ⟨e₂, e₃⟩ := Prod.mk.inj e
    rcases Order.note_inj hm ho hj e₁ with rfl | t
    · have a' : a = BitVec.ofNat 64 (o.mint c).1 := by rw [← ha, BitVec.ofNat_toNat, BitVec.setWidth_eq]
      have b' : b = BitVec.ofNat 64 (o.mint c).2 := by rw [← hb, BitVec.ofNat_toNat, BitVec.setWidth_eq]
      subst a' b' e₂ e₃
      exact .inl rfl
    · exact .inr (.inr ⟨j, t⟩)

/-! ## The orders that wait -/

/-- The escrows that wait for their owners, each with what its batch cleared at. -/
abbrev Pending := List (List Word × Clear)

/-- Settle the escrow `cm`: what it cleared at, and those that still wait. -/
def Pending.take (cm : List Word) : Pending → Option (Clear × Pending)
  | [] => none
  | e :: l => if e.1 = cm then some (e.2, l) else (Pending.take cm l).map fun r => (r.1, e :: r.2)

def Pending.names (p : Pending) : List (List Word) := p.map Prod.fst

theorem Pending.take_spec {cm : List Word} : ∀ {p : Pending} {c : Clear} {q : Pending}, p.take cm = some (c, q) →
    (cm, c) ∈ p ∧ p.names.Perm (cm :: q.names)
  | [], _, _, h => by simp [Pending.take] at h
  | e :: l, c, q, h => by
    unfold Pending.take at h
    split at h
    · next he =>
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      subst he
      exact ⟨List.mem_cons_self, List.Perm.refl _⟩
    · obtain ⟨⟨c', q'⟩, h', e'⟩ := Option.map_eq_some_iff.1 h
      simp only [Prod.mk.injEq] at e'
      obtain ⟨rfl, rfl⟩ := e'
      obtain ⟨a, b⟩ := Pending.take_spec h'
      exact ⟨List.mem_cons_of_mem _ a, (b.cons _).trans (List.Perm.swap _ _ _)⟩

theorem Pending.take_none {cm : List Word} : ∀ {p : Pending}, cm ∉ p.names → p.take cm = none
  | [], _ => rfl
  | e :: l, h => by
    simp only [Pending.names, List.map_cons, List.mem_cons, not_or] at h
    unfold Pending.take
    rw [ite_eq_right (Ne.symm h.1), Pending.take_none h.2]; rfl

/-- **An escrow is settled once.** The names of a table without a repeated one stay so, the settled escrow is not among them, and settling it again is
refused. An escrow that a keeper settled was never in the table, so its owner is refused as well (`Pending.take_none`). -/
theorem self_settle_nullifier_prevents_double_claim {p q : Pending} {cm : List Word} {c : Clear} (once : p.names.Nodup) (h : p.take cm = some (c, q)) :
    q.names.Nodup ∧ cm ∉ q.names ∧ q.take cm = none := by
  have n := (Pending.take_spec h).2.nodup_iff.1 once
  rw [List.nodup_cons] at n
  exact ⟨n.2, n.1, Pending.take_none n.1⟩

/-! ## What is seen -/

/-- **An observer has the commitments and no word of the order.** What anybody computes from the public words of a settlement is a function of the market, the
clearing and the order's three commitments, and all orders have as many words. A keeper's settlement of the order alone names its grains, by which its fill
is read: `d.into` is what a buyer got and `d.out` what a seller gave. -/
theorem deferred_order_zero_plaintext_observer_leak (m : Market) (c : Clear) {A : Type} (see : List Word → A) :
    (∃ f : List Word → List Word → List Word → A, ∀ o : Order,
      see (selfPublics m c (o.slot m c)) = f (o.note m) (o.paidMoney m c).commit (o.paidGoods m c).commit) ∧
    (∀ o o' : Order, (selfPublics m c (o.slot m c)).length = (selfPublics m c (o'.slot m c)).length) ∧
    ∀ (o : Order) (d : Border), SettleOk m c d [o.slot m c] [some o] → buys c o + d.out.toNat = sells c o + d.into.toNat := by
  refine ⟨⟨fun x y z => see (selfPublics m c (x, y, z)), fun _ => rfl⟩, fun o o' => ?_, fun o d h => ?_⟩
  · have len : ∀ o : Order, (o.slot m c).1.length = 4 ∧ (o.slot m c).2.1.length = 4 ∧ (o.slot m c).2.2.length = 4 := fun _ => ⟨rfl, rfl, rfl⟩
    simp only [selfPublics, List.length_append, len o, len o']
  · simpa only [total, Nat.add_zero] using h.even

/-! ## The circuit that is proved -/

/-- Eliminate linear words of any `SlabCircuit`, keeping the index map back to its original words. -/
def elimKey (c : SlabCircuit) : Option (SlabCircuit × Array Nat) :=
  match Dsig.Compiler.SlabLinElim.elimCompact [] ⟨c, []⟩ with
  | some (k, kept) => if k.calls.isEmpty then some (k.base, kept) else none
  | none => none

theorem elimKey_spec {c key : SlabCircuit} {kept : Array Nat} (h : elimKey c = some (key, kept)) :
    Dsig.Compiler.SlabLinElim.elimCompact [] ⟨c, []⟩ = some (⟨key, []⟩, kept) := by
  unfold elimKey at h
  split at h
  · next k ks e =>
    split at h
    · next hc =>
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨base, calls⟩ := k
      obtain rfl : calls = [] := by simpa using hc
      exact e
    · exact absurd h (by simp)
  · exact absurd h (by simp)

/-- `selfCircuit` without the words that are linear in others, and for each of its words the word of `selfCircuit` it is. -/
def selfKey : Option (SlabCircuit × Array Nat) := elimKey selfCircuit

theorem selfKey_spec {key : SlabCircuit} {kept : Array Nat} (h : selfKey = some (key, kept)) :
    Dsig.Compiler.SlabLinElim.elimCompact [] ⟨selfCircuit, []⟩ = some (⟨key, []⟩, kept) :=
  elimKey_spec h

theorem selfKey_sound {key : SlabCircuit} {kept : Array Nat} (h : selfKey = some (key, kept)) {pubIo : List Word} {w : Nat → Word}
    (sat : key.Sat pubIo w) : ∃ v, selfCircuit.Sat pubIo v :=
  ⟨_, (Dsig.Compiler.SlabLinElim.elimCompact_sound (selfKey_spec h) pubIo w ⟨sat, by simp⟩).1⟩

/-- A trace of `selfCircuit`, read at the kept words, satisfies the key: what the prover does. -/
theorem selfKey_complete {key : SlabCircuit} {kept : Array Nat} (h : selfKey = some (key, kept)) {pubIo : List Word}
    {w : Nat → Word} (sat : selfCircuit.Sat pubIo w) : key.Sat pubIo fun k => w (kept.getD k 0) :=
  (Dsig.Compiler.SlabLinElim.elimCompact_complete (selfKey_spec h) pubIo w ⟨sat, by simp⟩).1

/-- **An accepted key's trace settles that escrow at that clearing.** -/
theorem selfKey_settles {key : SlabCircuit} {kept : Array Nat} (h : selfKey = some (key, kept)) {m : Market} {c : Clear}
    {s : Slot} (hm : m.Shaped) (hs : Slot.Shaped s) {w : Nat → Word}
    (sat : key.Sat (selfPublics m c s) w) : SelfOk m c s :=
  let ⟨_, v⟩ := selfKey_sound h sat
  selfCircuit_sound hm hs v

/-- `selfCircuit` for the verifier that runs as a program: its three products are word rows (`SlabMulWords.expand`). -/
def selfWordKey : Option (SlabCircuit × Array Nat) := (Dsig.Compiler.SlabMulWords.expand selfCircuit).bind elimKey

/-- **An accepted trace of the word key settles that escrow at that clearing**, as one of `selfKey` does. -/
theorem selfWordKey_settles {key : SlabCircuit} {kept : Array Nat} (h : selfWordKey = some (key, kept)) {m : Market} {c : Clear}
    {s : Slot} (hm : m.Shaped) (hs : Slot.Shaped s) {w : Nat → Word}
    (sat : key.Sat (selfPublics m c s) w) : SelfOk m c s :=
  let ⟨_, e, k⟩ := Option.bind_eq_some_iff.1 h
  selfCircuit_sound hm hs
    (Dsig.Compiler.SlabMulWords.expand_sound e (Dsig.Compiler.SlabLinElim.elimCompact_sound (elimKey_spec k) _ w ⟨sat, by simp⟩).1)

end PanZk.Pool.FlowSelfSettle

#assert_std_axioms
  PanZk.Pool.FlowSelfSettle.clearing_invariant
  PanZk.Pool.FlowSelfSettle.Hybrid.crossed
  PanZk.Pool.FlowSelfSettle.orders_that_meet_nobody_have_all_back
  PanZk.Pool.FlowSelfSettle.selfCircuit_sound
  PanZk.Pool.FlowSelfSettle.selfKey_settles
  PanZk.Pool.FlowSelfSettle.selfWordKey_settles
  PanZk.Pool.FlowSelfSettle.selfKey_complete
  PanZk.Pool.FlowSelfSettle.self_settle_payout_eq_keeper_payout
  PanZk.Pool.FlowSelfSettle.self_settle_nullifier_prevents_double_claim
  PanZk.Pool.FlowSelfSettle.deferred_order_zero_plaintext_observer_leak
