-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.ShieldedFrozenExit
import PanZk.Pool.FlowKeeperSettle
import PanZk.Pool.FrozenEscape

/-!
# Orders of a flow curve, and a vault that is frozen

An order of a flow curve is a spend its owner proved: of a note of the account into an *escrow note*, whose tag names the order, and change. The leg
that clears a batch (`Op::Flow`) spends the source notes. An order whose opening a keeper has is paid by two notes without a tag in that leg. One whose owner gave its opening to nobody
is recorded beside what the batch cleared at (`Pending`), and in a later leg its owner proves the two notes. The escrow's commitment is no note of the tree (`FlowPub.made`).
So when a vault is frozen an order is in one of three states, and `the_three_states_are_apart` says that it is in no two of them:

* it was not cleared: nothing of it is in the settled state, and its source note is there as if there had been no order;
* it was cleared and nobody settled it: its source note is spent, and its escrow waits in the state with its clearing. It leaves by its legs, each once (`a_pending_order_leaves_with_its_fill`);
* it was cleared and settled, by a keeper or by its owner: its source note is spent, its escrow does not wait, and its two notes are in the tree.

`Pool5Spend` takes no note with a tag, and it does not have to: no order leaves one behind.

* `flow_is_an_act`: the proofs of such a leg are a leg of the notes' ledger that adds up in every asset, by the key that settles (`settleKey`) and
  that of the spends. So it is one of the legs that `ShieldedFrozenExit.covered_at_the_freeze` is of.
* `a_flow_leg_keeps_the_notes_covered`: what the account's port covered before the leg it covers after it.
* `an_uncleared_order_leaves_whole`: a frozen vault takes the exit of an uncleared order's source note, whoever left before, and pays what the escrow
  and the change would have held.
* `a_cleared_order_does_not_leave_again`: it takes no exit of the source note of an order that a settled batch cleared.
* `tooth_escrow_kept_in_the_tree`: a leg that added an escrow to the tree beside what pays it would not add up.

What the vault pays is lamports. A source note of the account's token is as unspent as one of lamports, but a vault owes nothing of any other asset
(`only_lamports_are_owed`), so what an uncleared order to sell gave is worth nothing on Solana, as every token of the ledger's own then is. That an owner has a trace for the exit
of a note it holds is the prover's (`Shielded::leave`), which its tests run.
-/

namespace PanZk.Zkvm.ShieldedFlowFrozenExit

open PanZk.Pool
open PanZk.Pool.NoteLedger
open PanZk.Pool.Pool5Spend (pool5SpendCircuit note5Tag)
open PanZk.Pool.SwapClear (Each Pair none4)
open PanZk.Pool.FlowKeeperSettle (Market Clear Order SettleOk SlotOk settleKey settleKey_settles)
open PanZk.Zkvm.SolanaSquared (Asset native)
open PanZk.Zkvm.ShieldedPublicLiquidity
open PanZk.Zkvm.ShieldedFrozenExit
open PanZk.Zkvm.ShieldedIntentReclaim (act_spent acts_spent)

set_option autoImplicit false

variable {d : Nat} {scope : List Word}

/-! ## A leg that clears a batch -/

/-- Where the account's orders trade: its pool, for lamports and the account's token. -/
def marketOf (venue : List Word) (token : Asset) : Market := ⟨venue, noteAsset native, noteAsset token⟩

theorem marketOf_shaped {venue : List Word} (hv : venue.length = 4) {token : Asset} (ne : token ≠ native) : (marketOf venue token).Shaped :=
  ⟨hv, rfl, rfl, pairOf_ne ne⟩

theorem marketOf_pick (venue : List Word) (token : Asset) (b : Bool) : (marketOf venue token).pick b = (pairOf token).pick b := by
  cases b <;> rfl

/-- The orders that one proof settles: the spends that make their escrows, the money note and the goods note of each, the grains that came from
outside of them and went there, and how many orders the proof's circuit has room for. -/
structure FlowRun where
  spends : List SpendPub
  notes : List (List Word × List Word)
  into : Word
  out : Word
  size : Nat

def FlowRun.slots (r : FlowRun) : List FlowKeeperSettle.Slot :=
  (r.spends.zip r.notes).map (fun x => (x.1.intent, x.2.1, x.2.2)) ++ List.replicate (r.size - r.spends.length) (none4, none4, none4)

/-- A batch: its runs, what it cleared at, and what the account moves of lamports and of its token by the one order to the pool. -/
structure FlowPub where
  runs : List FlowRun
  clear : Clear
  lam : Int
  tok : Int

def FlowPub.spends (f : FlowPub) : List SpendPub := f.runs.flatMap (·.spends)
def FlowPub.into (f : FlowPub) : Nat := (f.runs.map (·.into.toNat)).sum
def FlowPub.out (f : FlowPub) : Nat := (f.runs.map (·.out.toNat)).sum

/-- The notes that the leg adds to the tree: the two of each order, then each spend's change. The escrows (`SpendPub.intent`) are not among them. -/
def FlowPub.made (f : FlowPub) : List (List Word) :=
  (f.runs.flatMap (·.notes)).flatMap (fun y => [y.1, y.2]) ++ f.spends.flatMap fun x => [x.keep₀, x.keep₁]

/-- What the account trades with the pool for the grains that the batch lacks or has too many of: at the batch's price, or better. -/
def AtPrice (c : Clear) (into out : Nat) (lam tok : Int) : Prop :=
  into = out ∧ lam = 0 ∧ tok = 0 ∨
  out < into ∧ lam + (into * c.price.toNat : Nat) = (out * c.price.toNat : Nat) ∧ ((into * c.size.toNat : Nat) : Int) ≤ tok + (out * c.size.toNat : Nat) ∨
  into < out ∧ tok + (out * c.size.toNat : Nat) = (into * c.size.toNat : Nat) ∧ ((out * c.price.toNat : Nat) : Int) ≤ lam + (into * c.price.toNat : Nat)

/-- **What a receiver checked**: a proof of each order's spend and one of each run's settlement, each of a satisfying trace. `bind` is what an order's
spend is bound to. -/
structure FlowShown (d : Nat) (token : Asset) (venue scope : List Word) (bind : SpendPub → List Word) (f : FlowPub) : Prop where
  lengths : scope.length = 4 ∧ venue.length = 4 ∧ ∀ x, (bind x).length = 4
  sized : ∀ r ∈ f.runs, r.notes.length = r.spends.length ∧ r.spends.length ≤ r.size
  shaped : ∀ r ∈ f.runs, (∀ x ∈ r.spends, x.Shaped) ∧ ∀ y ∈ r.notes, y.1.length = 4 ∧ y.2.length = 4
  spend : ∀ r ∈ f.runs, ∀ x ∈ r.spends, ∃ w, (pool5SpendCircuit d).Sat (x.words scope (bind x)) w
  settle : ∀ r ∈ f.runs, ∃ key kept w, settleKey r.size = some (key, kept) ∧
    key.Sat (FlowKeeperSettle.publics (marketOf venue token) f.clear ⟨r.into, r.out⟩ r.slots) w
  pool : AtPrice f.clear f.into f.out f.lam f.tok

/-- The net leg for a batch paid in full. As in `flow_ask` and `FlowPaid::moves`, an
even batch has no pool payment. Otherwise the pool must pay at least the quote. -/
def poolMoves (c : Clear) (into out : Nat) (paid : Option Nat) : Option (Int × Int) :=
  match paid with
  | none => if into = out then some (0, 0) else none
  | some n =>
    if out < into ∧ (into - out) * c.size.toNat ≤ n then
      some (-((into - out) * c.price.toNat : Nat), n)
    else if into < out ∧ (out - into) * c.price.toNat ≤ n then
      some (n, -((out - into) * c.size.toNat : Nat))
    else none

theorem atPrice_of_moves {c : Clear} {into out : Nat} {paid : Option Nat} {lam tok : Int}
    (h : poolMoves c into out paid = some (lam, tok)) : AtPrice c into out lam tok := by
  cases paid with
  | none =>
    simp only [poolMoves] at h
    split at h
    · rename_i he
      cases h
      exact .inl ⟨he, rfl, rfl⟩
    · contradiction
  | some n =>
    simp only [poolMoves] at h
    split at h
    · rename_i he
      cases h
      refine .inr (.inl ⟨he.1, ?_, ?_⟩)
      · have e := Nat.add_mul (into - out) out c.price.toNat
        rw [Nat.sub_add_cancel (Nat.le_of_lt he.1)] at e
        omega
      · have e := Nat.add_mul (into - out) out c.size.toNat
        rw [Nat.sub_add_cancel (Nat.le_of_lt he.1)] at e
        omega
    · split at h
      · rename_i he
        cases h
        refine .inr (.inr ⟨he.1, ?_, ?_⟩)
        · have e := Nat.add_mul (out - into) into c.size.toNat
          rw [Nat.sub_add_cancel (Nat.le_of_lt he.1)] at e
          omega
        · have e := Nat.add_mul (out - into) into c.price.toNat
          rw [Nat.sub_add_cancel (Nat.le_of_lt he.1)] at e
          omega
      · contradiction

#tooth tooth_pool_underpays : ∀ (c : Clear) (into out n : Nat),
    out < into → n < (into - out) * c.size.toNat → poolMoves c into out (some n) = none := by
  intro c into out n hi low
  simp [poolMoves, Nat.not_le_of_lt low, Nat.not_lt_of_ge (Nat.le_of_lt hi)]

/-- Check the two lists separately before zipping them. A short list of payouts
would otherwise silently drop the last escrow from the settlement statement. -/
def FlowRun.checkLayout (r : FlowRun) : Bool :=
  decide (r.notes.length = r.spends.length ∧ r.spends.length ≤ r.size) &&
  r.spends.all (fun x => decide (x.anchor.length = 4 ∧ x.nf₀.length = 4 ∧ x.nf₁.length = 4 ∧
    x.intent.length = 4 ∧ x.keep₀.length = 4 ∧ x.keep₁.length = 4)) &&
  r.notes.all (fun y => decide (y.1.length = 4 ∧ y.2.length = 4))

/-- Turn full spend and settlement traces into the receiver's statement. The
settlement circuit runs before linear elimination. Its projection onto the
emitted key uses the compiler's kept indices for this run's exact capacity. -/
theorem flowShown_of_traces {token : Asset} (venue account : Vector Word 4) (bind : SpendPub → Vector Word 4)
    {f : FlowPub} {paid : Option Nat} (moves : poolMoves f.clear f.into f.out paid = some (f.lam, f.tok))
    (layout : f.runs.all FlowRun.checkLayout = true)
    (emitted : ∀ r ∈ f.runs, (settleKey r.size).isSome = true)
    (spends : SpendPub → Nat → Word) (settles : FlowRun → Nat → Word)
    (hs : ∀ x ∈ f.spends, (pool5SpendCircuit d).Sat (x.words account.toList (bind x).toList) (spends x))
    (ht : ∀ r ∈ f.runs, (FlowKeeperSettle.settleCircuit r.size).Sat
      (FlowKeeperSettle.publics (marketOf venue.toList token) f.clear ⟨r.into, r.out⟩ r.slots) (settles r)) :
    FlowShown d token venue.toList account.toList (fun x => (bind x).toList) f := by
  simp only [List.all_eq_true, FlowRun.checkLayout, Bool.and_eq_true, decide_eq_true_eq] at layout
  refine ⟨⟨by simp, by simp, by intro x; simp⟩, fun r hr => (layout r hr).1.1,
    fun r hr => ⟨?_, (layout r hr).2⟩, ?_, ?_, atPrice_of_moves moves⟩
  · intro x hx
    obtain ⟨a, b, c, e, g, h⟩ := (layout r hr).1.2 x hx
    exact ⟨a, b, c, e, g, h⟩
  · intro r hr x hx
    exact ⟨spends x, hs x (List.mem_flatMap.mpr ⟨r, hr, hx⟩)⟩
  · intro r hr
    obtain ⟨⟨k, kept⟩, hk⟩ := Option.isSome_iff_exists.mp (emitted r hr)
    exact ⟨k, kept, _, hk, FlowKeeperSettle.settleKey_complete hk (ht r hr)⟩

#tooth tooth_missing_payout : ∀ (r : FlowRun), r.notes.length < r.spends.length → r.checkLayout = false := by
  intro r h
  simp [FlowRun.checkLayout, Nat.ne_of_lt h]

/-! ## Orders as notes -/

def escrowNote (m : Market) (o : Order) : Note := ⟨m.pick o.sell, o.amount, o.owner, o.flowTag m, o.saltIn⟩
def moneyNote (m : Market) (o : Order) (x : Word) : Note := ⟨m.money, x, o.moneyOwner, none4, o.saltOut⟩
def goodsNote (m : Market) (o : Order) (y : Word) : Note := ⟨m.goods, y, o.goodsOwner, none4, o.saltOut⟩

theorem escrowNote_cm (m : Market) (o : Order) : (escrowNote m o).cm = o.note m := rfl
theorem moneyNote_cm (m : Market) (o : Order) (x : Word) : (moneyNote m o x).cm = o.moneyNote m x := rfl
theorem goodsNote_cm (m : Market) (o : Order) (y : Word) : (goodsNote m o y).cm = o.goodsNote m y := rfl

/-- An order that was paid, and the amounts of its two notes. -/
structure Paid where
  order : Order
  money : Word
  goods : Word

def Paid.notes (m : Market) (p : Paid) : List Note := [moneyNote m p.order p.money, goodsNote m p.order p.goods]

/-- It is paid by the rule. -/
structure Paid.Ok (c : Clear) (p : Paid) : Prop where
  shaped : p.order.Shaped
  money : p.money.toNat = (p.order.mint c).1
  goods : p.goods.toNat = (p.order.mint c).2

theorem escrowNote_shaped {m : Market} (hm : m.Shaped) {o : Order} (h : o.Shaped) : (escrowNote m o).Shaped :=
  ⟨by cases e : o.sell <;> simp [escrowNote, Market.pick, e, hm.money, hm.goods], h.owner, rfl, h.saltIn⟩

theorem Paid.notes_shaped {m : Market} (hm : m.Shaped) {p : Paid} (h : p.order.Shaped) : ∀ n ∈ p.notes m, n.Shaped := by
  intro n hn
  simp only [Paid.notes, List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl
  · exact ⟨hm.money, h.moneyOwner, rfl, h.saltOut⟩
  · exact ⟨hm.goods, h.goodsOwner, rfl, h.saltOut⟩

/-- What a settlement's trace hashed of its notes. -/
def SettleHashed (Q : Asked) (m : Market) (c : Clear) (l : List (Option Order)) : Prop := ∀ o, some o ∈ l →
  Q note5Tag (escrowNote m o).block ∧ ∀ p : Paid, p.order = o → p.Ok c → ∀ n ∈ p.notes m, Q note5Tag n.block

/-! ## Sums -/

theorem settled_append (g : Order → Nat) : ∀ l l' : List (Option Order),
    FlowKeeperSettle.total g (l ++ l') = FlowKeeperSettle.total g l + FlowKeeperSettle.total g l'
  | [], _ => by simp [FlowKeeperSettle.total]
  | none :: l, l' => settled_append g l l'
  | some o :: l, l' => by simp only [List.cons_append, FlowKeeperSettle.total, settled_append g l l']; omega

theorem escrows_total {m : Market} (ne : m.money ≠ m.goods) : ∀ ps : List Paid,
    total m.money (ps.map fun p => escrowNote m p.order) = FlowKeeperSettle.total FlowKeeperSettle.moneyIn (ps.map fun p => some p.order) ∧
    total m.goods (ps.map fun p => escrowNote m p.order) = FlowKeeperSettle.total FlowKeeperSettle.goodsIn (ps.map fun p => some p.order)
  | [] => ⟨rfl, rfl⟩
  | p :: ps => by
    obtain ⟨a, b⟩ := escrows_total ne ps
    have one : ∀ x l, total x (escrowNote m p.order :: l) = (if m.pick p.order.sell = x then p.order.amount.toNat else 0) + total x l := fun _ _ => rfl
    rw [List.map_cons, List.map_cons, one, one, a, b]
    simp only [FlowKeeperSettle.total, Market.pick, FlowKeeperSettle.moneyIn, FlowKeeperSettle.goodsIn]
    cases p.order.sell <;> simp [ne, Ne.symm ne]

theorem pays_total {m : Market} (ne : m.money ≠ m.goods) {c : Clear} : ∀ ps : List Paid, (∀ p ∈ ps, p.Ok c) →
    total m.money (ps.flatMap (Paid.notes m)) = FlowKeeperSettle.total (fun o => (o.mint c).1) (ps.map fun p => some p.order) ∧
    total m.goods (ps.flatMap (Paid.notes m)) = FlowKeeperSettle.total (fun o => (o.mint c).2) (ps.map fun p => some p.order)
  | [], _ => ⟨rfl, rfl⟩
  | p :: ps, h => by
    obtain ⟨a, b⟩ := pays_total ne ps fun q hq => h q (List.mem_cons_of_mem _ hq)
    have ok := h p List.mem_cons_self
    simp only [List.flatMap_cons, List.map_cons, Paid.notes, List.cons_append, List.nil_append, total, FlowKeeperSettle.total, moneyNote, goodsNote,
      ne, Ne.symm ne, ite_true, ite_false, ← ok.money, ← ok.goods] at a b ⊢
    omega

/-! ## Runs, matched with the orders they settle -/

/-- A slot without an order pays none. -/
theorem empty_slots {Q : Asked} {m : Market} {c : Clear} : ∀ {n : Nat} {l : List (Option Order)},
    Each (SlotOk m c) (List.replicate n (none4, none4, none4)) l → SettleHashed Q m c l → (∀ g, FlowKeeperSettle.total g l = 0) ∨ Collide Q
  | 0, _, h, _ => by cases h; exact .inl fun _ => rfl
  | n + 1, l, h, hq => by
    rw [List.replicate_succ] at h
    cases h with
    | @cons _ o _ l h t =>
      cases o with
      | none => exact (empty_slots t fun o m => hq o (List.mem_cons_of_mem _ m)).imp (fun z g => z g) id
      | some o =>
        obtain ⟨_, _, _, _, _, _, e⟩ := h
        exact .inr (.inr ⟨_, _, (hq o List.mem_cons_self).1, (Prod.mk.inj e).1.symm⟩)

/-- Every spend's escrow is the one that its slot settles. -/
theorem escrows_match {Q : Asked} {m : Market} (hm : m.Shaped) {c : Clear} : ∀ {xs : List SpendPub} {os : List (SpendOpen d scope)}
    {ys : List (List Word × List Word)} {l : List (Option Order)}, Each SpendOpen.Of xs os → ys.length = xs.length →
    Each (SlotOk m c) ((xs.zip ys).map fun x => (x.1.intent, x.2.1, x.2.2)) l → (∀ o ∈ os, o.Hashed Q) → SettleHashed Q m c l →
    (∃ ps : List Paid, (∀ p ∈ ps, p.Ok c) ∧ os.map (·.intent) = ps.map (fun p => escrowNote m p.order) ∧
      (ps.flatMap (Paid.notes m)).map Note.cm = ys.flatMap (fun y => [y.1, y.2]) ∧ l = ps.map fun p => some p.order) ∨ Collide Q
  | [], _, [], _, .nil, _, h, _, _ => by
    simp only [List.zip_nil_left, List.map_nil] at h
    cases h; exact .inl ⟨[], fun _ h => absurd h List.not_mem_nil, rfl, rfl, rfl⟩
  | x :: xs, o :: os, y :: ys, s :: l, .cons ho hos, len, .cons h t, hq, hs => by
    rcases escrows_match hm hos (Nat.succ.inj len) t (fun o m => hq o (List.mem_cons_of_mem _ m)) (fun o m => hs o (List.mem_cons_of_mem _ m)) with
      ⟨ps, ok, e₁, e₂, e₃⟩ | c
    rotate_left
    · exact .inr c
    have qi := (hq o List.mem_cons_self).intent
    cases s with
    | none => exact .inr (.inr ⟨_, _, qi, ho.cms.1.trans (Prod.mk.inj h).1⟩)
    | some r =>
      obtain ⟨hr, _, u, v, hu, hv, e⟩ := h
      obtain ⟨ei, e⟩ := Prod.mk.inj e
      obtain ⟨em, eg⟩ := Prod.mk.inj e
      rcases Note.cm_inj ho.shaped.1 (escrowNote_shaped hm hr) qi (hs r List.mem_cons_self).1 (ho.cms.1.trans ei) with same | c
      rotate_left
      · exact .inr c
      refine .inl ⟨⟨r, u, v⟩ :: ps, fun p hp => ?_, ?_, ?_, ?_⟩
      · rcases List.mem_cons.1 hp with rfl | hp
        · exact ⟨hr, hu, hv⟩
        · exact ok p hp
      · rw [List.map_cons, List.map_cons, same, e₁]
      · rw [List.flatMap_cons, List.flatMap_cons, List.map_append, e₂]
        have em : y.1 = r.moneyNote m u := em
        have eg : y.2 = r.goodsNote m v := eg
        rw [em, eg]; rfl
      · rw [List.map_cons, ← e₃]

/-- What the traces of a run open to: its spends, and the orders it settles. -/
def RunOpened (m : Market) (c : Clear) (r : FlowRun) (z : List (SpendOpen d scope) × List (Option Order)) : Prop :=
  Each SpendOpen.Of r.spends z.1 ∧ SettleOk m c ⟨r.into, r.out⟩ r.slots z.2

/-- What those traces hashed. -/
def RunHashed (Q : Asked) (m : Market) (c : Clear) (z : List (SpendOpen d scope) × List (Option Order)) : Prop :=
  (∀ o ∈ z.1, o.Hashed Q) ∧ SettleHashed Q m c z.2

/-! ## A finite record of the hash queries used below -/

open PanZk.Pool.PoolSpend (SpongeQuery)
open PanZk.Pool.Pool5Spend (pk5Tag own5Tag pkPrf5)

def spendQueries (o : SpendOpen d scope) : List SpongeQuery :=
  [(pk5Tag, o.in₀.opened.skSpend), (own5Tag, pkPrf5 o.in₀.opened.skSpend ++ o.in₀.opened.guardRoot),
   (note5Tag, o.in₀.note.block), (pk5Tag, o.in₁.opened.skSpend),
   (own5Tag, pkPrf5 o.in₁.opened.skSpend ++ o.in₁.opened.guardRoot), (note5Tag, o.in₁.note.block),
   (note5Tag, o.intent.block), (note5Tag, o.keep₀.block), (note5Tag, o.keep₁.block)]

/-- Include each live order's escrow and both payouts, computed directly
from the clearing rule. A padding slot has no order. -/
def settlementQueries (m : Market) (c : Clear) (l : List (Option Order)) : List SpongeQuery :=
  l.flatMap fun
    | none => []
    | some o =>
      [(note5Tag, (escrowNote m o).block),
       (note5Tag, (moneyNote m o (BitVec.ofNat 64 (o.mint c).1)).block),
       (note5Tag, (goodsNote m o (BitVec.ofNat 64 (o.mint c).2)).block)]

def runQueries (m : Market) (c : Clear) (z : List (SpendOpen d scope) × List (Option Order)) : List SpongeQuery :=
  z.1.flatMap spendQueries ++ settlementQueries m c z.2

theorem settleHashed_of_queries {Q : Asked} {m : Market} {c : Clear} {l : List (Option Order)}
    (h : ∀ q ∈ settlementQueries m c l, Q q.1 q.2) : SettleHashed Q m c l := by
  intro o ho
  refine ⟨h (_, _) (List.mem_flatMap.mpr ⟨some o, ho, List.mem_cons_self⟩), ?_⟩
  intro p hp ok n hn
  subst o
  have a : p.money = BitVec.ofNat 64 (p.order.mint c).1 := by
    rw [← ok.money, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have b : p.goods = BitVec.ofNat 64 (p.order.mint c).2 := by
    rw [← ok.goods, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  simp only [Paid.notes, List.mem_cons, List.not_mem_nil, or_false] at hn
  refine h (note5Tag, n.block) (List.mem_flatMap.mpr ⟨some p.order, ho, ?_⟩)
  rcases hn with rfl | rfl
  · rw [a]
    exact List.mem_cons_of_mem _ List.mem_cons_self
  · rw [b]
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)

theorem runHashed_of_queries {Q : Asked} {m : Market} {c : Clear}
    {z : List (SpendOpen d scope) × List (Option Order)}
    (h : ∀ q ∈ runQueries m c z, Q q.1 q.2) : RunHashed Q m c z := by
  refine ⟨?_, settleHashed_of_queries (fun q hq => h q (List.mem_append_right _ hq))⟩
  intro o ho
  have seen : ∀ q ∈ spendQueries o, Q q.1 q.2 :=
    fun q hq => h q (List.mem_append_left _ (List.mem_flatMap.mpr ⟨o, ho, hq⟩))
  simp only [spendQueries, List.forall_mem_cons] at seen
  obtain ⟨a, b, c, e, f, g, i, j, k, _⟩ := seen
  exact ⟨⟨a, b, c⟩, ⟨e, f, g⟩, i, j, k⟩

#tooth tooth_unrecorded_escrow : ∀ {Q : Asked} {m : Market} {c : Clear} {o : Order} {l : List (Option Order)},
    some o ∈ l → ¬ Q note5Tag (escrowNote m o).block → ¬ SettleHashed Q m c l := by
  intro Q m c o l ho absent covered
  exact absent (covered o ho).1

/-- The notes that some runs pay, with the grains they were given, are their escrows and the grains that were taken of them. -/
theorem runs_add_up {Q : Asked} {m : Market} (hm : m.Shaped) {c : Clear} : ∀ {rs : List FlowRun} {zs : List (List (SpendOpen d scope) × List (Option Order))},
    Each (RunOpened m c) rs zs → (∀ r ∈ rs, r.notes.length = r.spends.length) → (∀ z ∈ zs, RunHashed Q m c z) →
    (∃ ps : List Paid, (∀ p ∈ ps, p.Ok c ∧ ∀ n ∈ p.notes m, Q note5Tag n.block) ∧
      (zs.flatMap (·.1)).map (·.intent) = ps.map (fun p => escrowNote m p.order) ∧
      (ps.flatMap (Paid.notes m)).map Note.cm = (rs.flatMap (·.notes)).flatMap (fun y => [y.1, y.2]) ∧
      total m.money (ps.flatMap (Paid.notes m)) + (rs.map (·.into.toNat)).sum * c.price.toNat =
        total m.money (ps.map fun p => escrowNote m p.order) + (rs.map (·.out.toNat)).sum * c.price.toNat ∧
      total m.goods (ps.flatMap (Paid.notes m)) + (rs.map (·.out.toNat)).sum * c.size.toNat =
        total m.goods (ps.map fun p => escrowNote m p.order) + (rs.map (·.into.toNat)).sum * c.size.toNat) ∨ Collide Q
  | _, _, .nil, _, _ => .inl ⟨[], fun _ h => absurd h List.not_mem_nil, rfl, rfl, rfl, rfl⟩
  | r :: rs, z :: zs, .cons h t, len, hq => by
    rcases runs_add_up hm t (fun r m => len r (List.mem_cons_of_mem _ m)) (fun z m => hq z (List.mem_cons_of_mem _ m)) with ⟨ps, ok, e₁, e₂, a, b⟩ | c
    rotate_left
    · exact .inr c
    obtain ⟨hz, hs⟩ := hq z List.mem_cons_self
    obtain ⟨l₁, l₂, e, s₁, s₂⟩ := Each.split h.2.each
    rcases empty_slots s₂ fun o m => hs o (e ▸ List.mem_append_right _ m) with none_ | c
    rotate_left
    · exact .inr c
    rcases escrows_match hm h.1 (len r List.mem_cons_self) s₁ hz fun o m => hs o (e ▸ List.mem_append_left _ m) with ⟨qs, ok', f₁, f₂, f₃⟩ | c
    rotate_left
    · exact .inr c
    have sums : ∀ g, FlowKeeperSettle.total g z.2 = FlowKeeperSettle.total g (qs.map fun p => some p.order) := fun g => by
      rw [e, settled_append, none_ g, f₃, Nat.add_zero]
    obtain ⟨u, v⟩ := h.2.conserves
    rw [sums, sums] at u v
    rw [← (pays_total hm.ne qs ok').1, ← (escrows_total hm.ne qs).1] at u
    rw [← (pays_total hm.ne qs ok').2, ← (escrows_total hm.ne qs).2] at v
    simp only at u v
    refine .inl ⟨qs ++ ps, fun p hp => ?_, ?_, ?_, ?_, ?_⟩
    · rcases List.mem_append.1 hp with hp | hp
      · refine ⟨ok' p hp, (hs p.order ?_).2 p rfl (ok' p hp)⟩
        rw [e, f₃]; exact List.mem_append_left _ (List.mem_map_of_mem (f := fun p : Paid => some p.order) hp)
      · exact ok p hp
    · simp only [List.flatMap_cons, List.map_append, f₁, e₁]
    · simp only [List.flatMap_append, List.flatMap_cons, List.map_append, f₂, e₂]
    · simp only [List.flatMap_append, List.map_append, total_append, List.map_cons, List.sum_cons, Nat.add_mul]; omega
    · simp only [List.flatMap_append, List.map_append, total_append, List.map_cons, List.sum_cons, Nat.add_mul]; omega

/-! ## The leg adds up -/

theorem Each.append {A B : Type} {P : A → B → Prop} {l l' : List A} {m m' : List B} (h : Each P l m) (h' : Each P l' m') : Each P (l ++ l') (m ++ m') := by
  induction h with
  | nil => exact h'
  | cons h _ ih => exact .cons h ih

theorem runs_spends {m : Market} {c : Clear} : ∀ {rs : List FlowRun} {zs : List (List (SpendOpen d scope) × List (Option Order))},
    Each (RunOpened m c) rs zs → Each SpendOpen.Of (rs.flatMap (·.spends)) (zs.flatMap (·.1))
  | _, _, .nil => .nil
  | _, _, .cons h t => by
    simp only [List.flatMap_cons]; exact Each.append h.1 (runs_spends t)

theorem keeps_shaped {xs : List SpendPub} {os : List (SpendOpen d scope)} (h : Each SpendOpen.Of xs os) : ∀ o ∈ os, o.keep₀.Shaped ∧ o.keep₁.Shaped := by
  induction h with
  | nil => intro o h; cases h
  | cons h _ ih =>
    intro o m
    rcases List.mem_cons.1 m with rfl | m
    · exact h.shaped.2
    · exact ih o m

/-- The leg of the notes' ledger that a cleared batch is, where `os` are its spends. -/
structure IsFlow (m : Market) (p : Pair) (f : FlowPub) (os : List (SpendOpen d scope)) (t : Act d scope) : Prop where
  ins : t.ins = os.flatMap fun o => [o.in₀, o.in₁]
  made : t.outs.map Note.cm = f.made
  /-- Each escrow is paid by two notes without a tag, for the amounts of the rule; beside them there is the spends' change, and no escrow. -/
  paid : ∃ ps : List Paid, (∀ p ∈ ps, p.Ok f.clear) ∧ os.map (·.intent) = ps.map (fun p => escrowNote m p.order) ∧
    t.outs = ps.flatMap (Paid.notes m) ++ os.flatMap fun o => [o.keep₀, o.keep₁]
  moved : t.moved = movedOf p f.lam f.tok
  even : t.Even

/-- The traces of a leg, opened. -/
theorem FlowShown.opens (hd : 2 * d < 64) {token : Asset} (ne : token ≠ native) {venue : List Word} {bind : SpendPub → List Word} {f : FlowPub}
    (h : FlowShown d token venue scope bind f) :
    ∃ zs : List (List (SpendOpen d scope) × List (Option Order)), Each (RunOpened (marketOf venue token) f.clear) f.runs zs := by
  have spends : ∀ l : List SpendPub, (∀ x ∈ l, x.Shaped) → (∀ x ∈ l, ∃ w, (pool5SpendCircuit d).Sat (x.words scope (bind x)) w) →
      ∃ os : List (SpendOpen d scope), Each SpendOpen.Of l os := by
    intro l
    induction l with
    | nil => intro _ _; exact ⟨[], .nil⟩
    | cons x l ih =>
      intro hl sat
      obtain ⟨w, s⟩ := sat x List.mem_cons_self
      obtain ⟨o, ho⟩ := spend_opens hd (hl x List.mem_cons_self) h.lengths.1 (h.lengths.2.2 x) s
      obtain ⟨os, hos⟩ := ih (fun y m => hl y (List.mem_cons_of_mem _ m)) fun y m => sat y (List.mem_cons_of_mem _ m)
      exact ⟨o :: os, .cons ho hos⟩
  have one : ∀ r ∈ f.runs, ∃ z : List (SpendOpen d scope) × List (Option Order), RunOpened (marketOf venue token) f.clear r z := by
    intro r hr
    obtain ⟨os, ho⟩ := spends r.spends (h.shaped r hr).1 (h.spend r hr)
    obtain ⟨key, kept, w, hk, sat⟩ := h.settle r hr
    obtain ⟨len, le⟩ := h.sized r hr
    have hn : r.slots.length = r.size := by
      simp only [FlowRun.slots, List.length_append, List.length_map, List.length_zip, List.length_replicate]; omega
    have hs : ∀ s ∈ r.slots, FlowKeeperSettle.Slot.Shaped s := by
      intro s hs
      rcases List.mem_append.1 hs with hs | hs
      · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hs
        have := (h.shaped r hr).2 _ (List.of_mem_zip hy).2
        exact ⟨((h.shaped r hr).1 _ (List.of_mem_zip hy).1).intent, this.1, this.2⟩
      · rw [List.eq_of_mem_replicate hs]; exact ⟨rfl, rfl, rfl⟩
    obtain ⟨l, ok⟩ := settleKey_settles hk (marketOf_shaped h.lengths.2.1 ne) hn hs sat
    exact ⟨(os, l), ho, ok⟩
  generalize f.runs = rs at one
  induction rs with
  | nil => exact ⟨[], .nil⟩
  | cons r rs ih =>
    obtain ⟨z, hz⟩ := one r List.mem_cons_self
    obtain ⟨zs, hzs⟩ := ih fun r m => one r (List.mem_cons_of_mem _ m)
    exact ⟨z :: zs, .cons hz hzs⟩

/-- **The proofs of a cleared batch are a leg that adds up.** The traces have openings of every spend and an order of every slot. For whatever blocks
`Q` cover what they hashed, the leg spends the orders' source notes, pays each escrow by the rule and conserves every asset, or `Q` has a collision. -/
theorem flow_is_an_act (hd : 2 * d < 64) {token : Asset} (ne : token ≠ native) {venue : List Word} {bind : SpendPub → List Word} {f : FlowPub}
    (h : FlowShown d token venue scope bind f) : ∃ zs : List (List (SpendOpen d scope) × List (Option Order)),
      Each (RunOpened (marketOf venue token) f.clear) f.runs zs ∧
      ∀ Q : Asked, (∀ z ∈ zs, RunHashed Q (marketOf venue token) f.clear z) →
        (∃ t : Act d scope, IsFlow (marketOf venue token) (pairOf token) f (zs.flatMap (·.1)) t ∧ t.Hashed Q) ∨ Collide Q := by
  obtain ⟨zs, hz⟩ := h.opens hd ne
  refine ⟨zs, hz, fun Q hq => ?_⟩
  have hm := marketOf_shaped h.lengths.2.1 ne
  have np := pairOf_ne ne
  rcases runs_add_up hm hz (fun r m => (h.sized r m).1) hq with ⟨ps, ok, e₁, e₂, a, b⟩ | c
  rotate_left
  · exact .inr c
  have ho := runs_spends hz
  have hqo : ∀ o ∈ zs.flatMap (·.1), o.Hashed Q := fun o m => by
    obtain ⟨z, mz, m⟩ := List.mem_flatMap.1 m; exact (hq z mz).1 o m
  generalize zs.flatMap (·.1) = os at e₁ ho hqo
  have a : total (pairOf token).a (ps.flatMap (Paid.notes (marketOf venue token))) + f.into * f.clear.price.toNat =
      total (pairOf token).a (ps.map fun p => escrowNote (marketOf venue token) p.order) + f.out * f.clear.price.toNat := a
  have b : total (pairOf token).b (ps.flatMap (Paid.notes (marketOf venue token))) + f.out * f.clear.size.toNat =
      total (pairOf token).b (ps.map fun p => escrowNote (marketOf venue token) p.order) + f.into * f.clear.size.toNat := b
  obtain ⟨ra, ea⟩ : ∃ ra : Nat, (ra : Int) + (f.out * f.clear.price.toNat : Nat) = f.lam + (f.into * f.clear.price.toNat : Nat) := by
    refine ⟨(f.lam + (f.into * f.clear.price.toNat : Nat) - (f.out * f.clear.price.toNat : Nat)).toNat, ?_⟩
    rcases h.pool with ⟨e, l, _⟩ | ⟨_, l, _⟩ | ⟨_, _, l⟩
    · rw [e, l]; omega
    · omega
    · omega
  obtain ⟨rb, eb⟩ : ∃ rb : Nat, (rb : Int) + (f.into * f.clear.size.toNat : Nat) = f.tok + (f.out * f.clear.size.toNat : Nat) := by
    refine ⟨(f.tok + (f.out * f.clear.size.toNat : Nat) - (f.into * f.clear.size.toNat : Nat)).toNat, ?_⟩
    rcases h.pool with ⟨e, _, l⟩ | ⟨_, _, l⟩ | ⟨_, l, _⟩
    · rw [e, l]; omega
    · omega
    · omega
  let t : Act d scope :=
    { ins := os.flatMap fun o => [o.in₀, o.in₁]
      outs := ps.flatMap (Paid.notes (marketOf venue token)) ++ os.flatMap fun o => [o.keep₀, o.keep₁]
      moved := movedOf (pairOf token) f.lam f.tok
      rest := restOf (pairOf token) ra rb }
  refine .inl ⟨t, ⟨rfl, ?_, ⟨ps, fun p hp => (ok p hp).1, e₁, rfl⟩, rfl, fun x => ?_⟩, fun x hx => ?_, fun n hn => ?_⟩
  · show (_ ++ _ : List Note).map Note.cm = _
    rw [List.map_append, e₂, keeps_cm ho]; rfl
  · show (taken x _ : Int) + movedOf _ _ _ x = total x (_ ++ _) + (restOf _ ra rb x : Int)
    rw [total_intents x ho, total_append, e₁]
    unfold movedOf restOf
    by_cases ha : x = (pairOf token).a
    · subst ha; simp only [ite_true]; omega
    · by_cases hb : x = (pairOf token).b
      · subst hb; simp only [ha, ite_false, ite_true]; omega
      · simp only [ha, hb, ite_false]
        have z₁ := total_other ha hb (ps.map fun p => escrowNote (marketOf venue token) p.order) fun n hn => by
          obtain ⟨p, _, rfl⟩ := List.mem_map.1 hn; exact ⟨p.order.sell, marketOf_pick venue token _⟩
        have z₂ := total_other ha hb (ps.flatMap (Paid.notes (marketOf venue token))) fun n hn => by
          obtain ⟨p, _, hn⟩ := List.mem_flatMap.1 hn
          simp only [Paid.notes, List.mem_cons, List.not_mem_nil, or_false] at hn
          rcases hn with rfl | rfl
          · exact ⟨false, rfl⟩
          · exact ⟨true, rfl⟩
        rw [z₁, z₂]; omega
  · obtain ⟨o, mo, hx⟩ := List.mem_flatMap.1 hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact (hqo o mo).in₀
    · exact (hqo o mo).in₁
  · rcases List.mem_append.1 hn with hn | hn
    · obtain ⟨p, mp, hn⟩ := List.mem_flatMap.1 hn
      exact ⟨Paid.notes_shaped hm (ok p mp).1.shaped n hn, (ok p mp).2 n hn⟩
    · obtain ⟨o, mo, hn⟩ := List.mem_flatMap.1 hn
      have so := keeps_shaped ho o mo
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
      rcases hn with rfl | rfl
      · exact ⟨so.1, (hqo o mo).keep₀⟩
      · exact ⟨so.2, (hqo o mo).keep₁⟩

/-- The cleared batch supplies its own finite hash record. Any collision
alternative is confined to the opened spends, escrows and payouts. -/
theorem flow_is_an_act_on_record (hd : 2 * d < 64) {token : Asset} (ne : token ≠ native)
    {venue : List Word} {bind : SpendPub → List Word} {f : FlowPub}
    (h : FlowShown d token venue scope bind f) : ∃ zs : List (List (SpendOpen d scope) × List (Option Order)),
      Each (RunOpened (marketOf venue token) f.clear) f.runs zs ∧
      let Q : Asked := fun tag block => (tag, block) ∈ zs.flatMap (runQueries (marketOf venue token) f.clear)
      (∃ t : Act d scope, IsFlow (marketOf venue token) (pairOf token) f (zs.flatMap (·.1)) t ∧ t.Hashed Q) ∨ Collide Q := by
  obtain ⟨zs, hz, act⟩ := flow_is_an_act hd ne h
  refine ⟨zs, hz, act _ ?_⟩
  intro z hmem
  exact runHashed_of_queries (fun q hq => List.mem_flatMap.mpr ⟨z, hmem, hq⟩)

/-- **What the port covered before a cleared batch it covers after it**, in every asset. So whenever the vault is frozen, the notes that orders were
paid by are covered as all others are, and `frozen_notes_stay_covered` and `the_port_refuses_no_exit` are of them too. -/
theorem a_flow_leg_keeps_the_notes_covered {Q : Asked} {m : Market} {p : Pair} {f : FlowPub} {os : List (SpendOpen d scope)} {t : Act d scope}
    (flow : IsFlow m p f os t) (hq : t.Hashed Q) {L M : Notes} (g : Good Q d scope L) {port : List Word → Int}
    (covered : ∀ a, (L.live a : Int) ≤ port a) (h : L.act t = some M) :
    (Good Q d scope M ∧ ∀ a, (M.live a : Int) ≤ port a + movedOf p f.lam f.tok a) ∨ ∃ x ∈ t.ins, Break Q d L.made x := by
  refine (act_ok g hq h).imp (fun ⟨gM, v⟩ => ⟨gM, fun a => ?_⟩) id
  have v := v a
  have e := flow.even a
  have c := covered a
  rw [flow.moved] at e
  omega

/-! ## Orders at the freeze -/

/-- **An order that no settled batch cleared leaves whole.** `o` opens the spend `x` that its owner gave for it. The settled state has not the
nullifier of its source note, and no exit used it since. Then the vault takes the exit `y` of that note, whoever left before, and has paid all of the note:
where the order's spend had no other input, that is what its escrow and its change would have held. Its owner asks nobody who had the order. -/
theorem an_uncleared_order_leaves_whole {Q : Asked} {L₀ L : Notes} {port : Nat} (covered : L₀.live lamports ≤ port) {F : Left}
    (b : Behind Q d scope L₀ F L) {x : SpendPub} {o : SpendOpen d scope} (order : SpendOpen.Of x o) (uncleared : x.nf₀ ∉ L₀.spent) (here : x.nf₀ ∉ F.marks)
    {y : SpendPub} {out : Word} {e : ExitOpen d scope} (of : ExitOpen.Of y out e) (same : e.in₀ = o.in₀) (alone : e.in₁.value = 0#64) (all : e.dropped = 0)
    (h₀ : e.in₀.Hashed Q) (h₁ : e.in₁.Hashed Q) (known : y.anchor ∈ L₀.anchors) (fresh : y.nf₁ ∉ L₀.spent ∧ y.nf₁ ∉ F.marks) :
    (∃ G, takes L₀ port F y out = some G ∧ G.paid = F.paid + o.in₀.value.toNat ∧
        (o.in₁.value = 0#64 → G.paid = F.paid + (o.intent.amount.toNat + o.keep₀.amount.toNat + o.keep₁.amount.toNat))) ∨
      ∃ z ∈ [e.in₀, e.in₁], Break Q d L₀.made z := by
  have nf : y.nf₀ = x.nf₀ := by rw [← of.nfs.1, same, order.nfs.1]
  rcases the_port_refuses_no_exit covered b of h₀ h₁ known ⟨nf ▸ uncleared, fresh.1⟩ ⟨nf ▸ here, fresh.2⟩ with ⟨G, t⟩ | br
  · obtain ⟨rfl, _⟩ := takes_some t
    have v := of.value
    have w := order.value
    rw [alone, all, same] at v
    simp only [BitVec.toNat_ofNat, Nat.zero_mod, Nat.add_zero] at v
    refine .inl ⟨_, t, by simp only; omega, fun z => ?_⟩
    rw [z] at w
    simp only [BitVec.toNat_ofNat, Nat.zero_mod, Nat.add_zero] at w
    simp only; omega
  · exact .inr br

/-- **An order that a settled batch cleared does not leave by its source note.** Whatever legs came after the one that spent the note, and whatever left
since, the vault takes no exit that names the note's nullifier. Its owner leaves with the notes that the batch paid it. -/
theorem a_cleared_order_does_not_leave_again {L M L₀ : Notes} {m : Market} {p : Pair} {f : FlowPub} {os : List (SpendOpen d scope)} {t : Act d scope}
    (flow : IsFlow m p f os t) (cleared : L.act t = some M) {ts : List (Act d scope)} {port port' : List Word → Int} (more : M.acts port ts = some (L₀, port'))
    {o : SpendOpen d scope} (order : o ∈ os) {y : SpendPub} (again : y.nf₀ = o.in₀.nf ∨ y.nf₁ = o.in₀.nf) {held : Nat} {F : Left} {out : Word} :
    takes L₀ held F y out = none := by
  have mem : o.in₀ ∈ t.ins := by rw [flow.ins]; exact List.mem_flatMap.2 ⟨o, order, List.mem_cons_self⟩
  have old := acts_spent ts more _ ((act_spent cleared).2.1 _ mem)
  simp only [takes]
  split
  · rename_i c
    rcases again with e | e
    · exact absurd (e ▸ old) c.2.1.1
    · exact absurd (e ▸ old) c.2.1.2
  · rfl

/-- **An escrow in the tree would be value made of nothing.** A leg that pays its orders and also leaves one of their escrows in the tree does not add
up, for the same movement of the port. -/
#tooth tooth_escrow_kept_in_the_tree : ∀ {t : Act d scope} {n : Note}, t.Even → n.amount ≠ 0#64 → ¬ ({ t with outs := t.outs ++ [n] } : Act d scope).Even := by
  intro t n e pos bad
  have x := e n.asset
  have y := bad n.asset
  simp only [total_append, total, ite_true, Nat.add_zero] at x y
  have : n.amount.toNat ≠ 0 := fun h => pos (BitVec.eq_of_toNat_eq h)
  omega

/-! ## Escrows that wait, at the freeze

A vault takes an item once, under one id (`SolanaLift.Vault.Clean`): a note under its nullifier, and a leg of a waiting escrow under a digest of the escrow and of which leg it is. -/

open PanZk.Pool.FlowSelfSettle (Pending)
open PanZk.Pool.FrozenEscape (legCircuit legPublics leg_is_the_fill fillOf payeeOf legNote)
open PanZk.Pool.PoolSpend (TraceCollision)

/-- What the vault is asked to pay: a note by its nullifier, or the money that a waiting escrow is owed. -/
inductive Item where
  | note (nf : List Word)
  | leg (escrow : List Word)
  deriving DecidableEq

/-- Of a frozen account: the items that left, and the lamports they were paid. -/
structure Gone where
  items : List Item
  paid : Nat

/-- The vault takes an item: it did not leave before, and there are lamports for it. The rest is what an accepted proof of the item says of the frozen state. -/
def leaves (port : Nat) (G : Gone) (i : Item) (out : Nat) : Option Gone :=
  if i ∉ G.items ∧ G.paid + out ≤ port then some ⟨i :: G.items, G.paid + out⟩ else none

/-- The waiting escrows of the frozen state, each with the order that made it. Nobody but its owner knows it: this is what stands behind the state and is in no check. -/
structure Waits where
  order : Order
  clear : Clear

def Waits.entry (m : Market) (x : Waits) : List Word × Clear := (x.order.note m, x.clear)
/-- The money that a waiting order is owed. -/
def Waits.money (x : Waits) : Nat := (x.order.mint x.clear).1

/-- The money of the waiting orders that did not leave. -/
def owed (m : Market) (G : Gone) : List Waits → Nat
  | [] => 0
  | x :: l => (if Item.leg (x.order.note m) ∈ G.items then 0 else x.money) + owed m G l

/-- The ledger behind what the vault keeps: the settled notes with those that left spent, the settled escrows, and what both are worth yet. -/
structure Stands (Q : Asked) (d : Nat) (scope : List Word) (m : Market) (L₀ : Notes) (W : List Waits) (port : Nat) (G : Gone) (L : Notes) : Prop where
  good : Good Q d scope L
  made : L.made = L₀.made
  anchors : L.anchors = L₀.anchors
  spent : ∀ n, n ∈ L.spent ↔ Item.note n ∈ G.items ∨ n ∈ L₀.spent
  worth : L.live lamports + owed m G W + G.paid ≤ port

theorem owed_nothing_gone (m : Market) : ∀ W : List Waits, owed m ⟨[], 0⟩ W = (W.map Waits.money).sum
  | [] => rfl
  | x :: l => by simp [owed, owed_nothing_gone m l]

/-- At the freeze: the port has what the unspent notes and the waiting orders are worth. -/
theorem stands_at_the_freeze {Q : Asked} {m : Market} {L₀ : Notes} (g : Good Q d scope L₀) {W : List Waits} {port : Nat}
    (covered : L₀.live lamports + (W.map Waits.money).sum ≤ port) : Stands Q d scope m L₀ W port ⟨[], 0⟩ L₀ :=
  ⟨g, rfl, rfl, fun n => by simp, by rw [owed_nothing_gone]; simpa using covered⟩

theorem owed_note (m : Market) (G : Gone) (nf : List Word) (p : Nat) : ∀ W : List Waits, owed m ⟨.note nf :: G.items, p⟩ W = owed m G W
  | [] => rfl
  | x :: l => by simp [owed, owed_note m G nf p l]

theorem owed_leg_other (m : Market) (G : Gone) (cm : List Word) (p : Nat) : ∀ W : List Waits, cm ∉ W.map (fun x => x.order.note m) →
    owed m ⟨.leg cm :: G.items, p⟩ W = owed m G W
  | [], _ => rfl
  | x :: l, h => by
    simp only [List.map_cons, List.mem_cons, not_or] at h
    have e : ¬ x.order.note m = cm := fun e => h.1 e.symm
    simp [owed, e, owed_leg_other m G cm p l h.2]

/-- A leg that leaves takes what its order was owed, and nothing of another's. -/
theorem owed_leg (m : Market) (G : Gone) (p : Nat) : ∀ {W : List Waits} {x : Waits}, (W.map fun x => x.order.note m).Nodup → x ∈ W →
    Item.leg (x.order.note m) ∉ G.items → owed m ⟨.leg (x.order.note m) :: G.items, p⟩ W + x.money = owed m G W
  | y :: l, x, once, h, new => by
    simp only [List.map_cons, List.nodup_cons] at once
    rcases List.mem_cons.1 h with rfl | h
    · have r := owed_leg_other m G (x.order.note m) p l once.1
      rw [owed, owed, ite_eq_left (List.mem_cons_self : Item.leg (x.order.note m) ∈ Item.leg (x.order.note m) :: G.items), ite_eq_right new, r]; omega
    · have r := owed_leg m G p once.2 h new
      have there := List.mem_map_of_mem (f := fun x : Waits => x.order.note m) h
      have e : ¬ y.order.note m = x.order.note m := by
        intro e
        rw [e] at once
        exact once.1 there
      simp only [owed, List.mem_cons, Item.leg.injEq, e, false_or]; omega

/-- **A note leaves whole, whatever left before.** One proof is of one real note (`FrozenEscape.noteCircuit_sound`). Under a root that the frozen state keeps, with a nullifier that the state
has not and that did not leave, the vault takes it, and whoever has yet to leave is covered as before. -/
theorem a_note_leaves_whole {Q : Asked} {m : Market} {L₀ L : Notes} {W : List Waits} {port : Nat} {G : Gone} (b : Stands Q d scope m L₀ W port G L)
    {x : Input d scope} (hx : x.Hashed Q) (asset : x.asset = lamports) (known : x.anchor ∈ L₀.anchors) (unspent : x.nf ∉ L₀.spent) (here : Item.note x.nf ∉ G.items) :
    (∃ H M, leaves port G (.note x.nf) x.value.toNat = some H ∧ Stands Q d scope m L₀ W port H M) ∨ Break Q d L₀.made x := by
  have fresh : x.nf ∉ L.spent := fun h => ((b.spent _).1 h).elim here unspent
  rcases consume_ok b.good x hx (b.anchors ▸ known) fresh with ⟨g, v⟩ | br
  rotate_left
  · exact .inr (b.made ▸ br)
  have v := v lamports
  rw [asset] at v
  simp only [ite_true] at v
  have w := b.worth
  refine .inl ⟨⟨.note x.nf :: G.items, G.paid + x.value.toNat⟩, L.spend x, ite_eq_left ⟨here, by omega⟩, g, b.made, b.anchors, fun n => ?_, ?_⟩
  · show n ∈ x.nf :: L.spent ↔ Item.note n ∈ Item.note x.nf :: G.items ∨ n ∈ L₀.spent
    simp only [List.mem_cons, Item.note.injEq, b.spent n, or_assoc]
  · rw [owed_note]
    show (L.spend x).live lamports + owed m G W + (G.paid + x.value.toNat) ≤ port
    omega

/-- **An order that a settled batch cleared and nobody settled leaves with its fill.** Its owner shows the opening and its key for the money of the escrow. The vault takes it whoever left before, and pays
exactly what a keeper would have paid it (`Order.mint`); whoever has yet to leave is covered as before. Otherwise the escrow's commitment is that of nothing, or two hashed blocks collide. -/
theorem a_pending_order_leaves_with_its_fill {Q : Asked} {m : Market} (hm : m.Shaped) {L₀ L : Notes} {W : List Waits} {port : Nat} {G : Gone} (b : Stands Q d scope m L₀ W port G L)
    (once : (W.map fun x => x.order.note m).Nodup) {x : Waits} (waits : x ∈ W) (ho : x.order.Shaped) (here : Item.leg (x.order.note m) ∉ G.items)
    {out : Word} {binding : List Word} {w : Nat → Word} (sat : legCircuit.Sat (legPublics m x.clear (x.order.note m) false out binding) w) :
    (∃ H, leaves port G (.leg (x.order.note m)) out.toNat = some H ∧ H.paid = G.paid + (x.order.mint x.clear).1 ∧ Stands Q d scope m L₀ W port H L ∧
      ∃ sk guard, sk.length = 4 ∧ guard.length = 4 ∧ x.order.moneyOwner = PanZk.Pool.Pool5Spend.ownerRoot5 (PanZk.Pool.Pool5Spend.pkPrf5 sk) guard) ∨
    x.order.note m = none4 ∨ (∃ j : Order, TraceCollision (x.order.queries m ++ j.queries m)) ∨
      ∃ z : PanZk.Pool.FlowKeeperSettle.Opened, TraceCollision [z.query, (legNote m x.clear x.order false).query] := by
  rcases leg_is_the_fill hm ho sat with ⟨e, _, key⟩ | r
  rotate_left
  · exact .inr r
  have e : out.toNat = x.money := e
  have o := owed_leg m G (G.paid + out.toNat) once waits here
  have w := b.worth
  refine .inl ⟨⟨.leg (x.order.note m) :: G.items, G.paid + out.toNat⟩, ite_eq_left ⟨here, by omega⟩, by rw [e]; rfl,
    ⟨b.good, b.made, b.anchors, fun n => ?_, ?_⟩, key⟩
  · rw [b.spent n]; simp only [List.mem_cons, reduceCtorEq, false_or]
  · show L.live lamports + owed m ⟨.leg (x.order.note m) :: G.items, G.paid + out.toNat⟩ W + (G.paid + out.toNat) ≤ port
    omega

/-- **An item leaves once**, whatever left between. -/
theorem no_item_leaves_twice {port : Nat} {G H : Gone} {i : Item} {out : Nat} (t : leaves port G i out = some H) {K : Gone} (more : ∀ j ∈ H.items, j ∈ K.items) (out' : Nat) :
    leaves port K i out' = none := by
  unfold leaves at t
  split at t
  · obtain rfl := Option.some.inj t
    exact ite_eq_right fun c => c.1 (more i List.mem_cons_self)
  · cases t

/-! ## The three states -/

/-- The settled state: the notes, and the escrows that wait. -/
structure Settled where
  notes : Notes
  waits : Pending

/-- The steps of an account. `src` is what stands behind an escrow: the nullifier of a note that its order spent. A leg may let some of its orders wait, each of which spent its source in
that leg; and an owner settles one that waits. -/
inductive Step (d : Nat) (scope : List Word) (src : List Word → List Word) : Settled → Settled → Prop
  | leg {S : Settled} {M : Notes} (t : Act d scope) (h : S.notes.act t = some M) (new : Pending) (once : (new.names ++ S.waits.names).Nodup)
      (spends : ∀ cm ∈ new.names, ∃ x ∈ t.ins, x.nf = src cm) : Step d scope src S ⟨M, new ++ S.waits⟩
  | settle {S : Settled} {cm : List Word} {c : Clear} {P : Pending} (l : List Note) (h : S.waits.take cm = some (c, P)) :
      Step d scope src S ⟨{ S.notes with made := S.notes.made ++ l, anchors := PanZk.Pool.Pool5Spend.pool5Root d (leavesOf (S.notes.made ++ l)) :: S.notes.anchors }, P⟩

inductive Steps (d : Nat) (scope : List Word) (src : List Word → List Word) : Settled → Settled → Prop
  | refl (S : Settled) : Steps d scope src S S
  | tail {S T U : Settled} (h : Steps d scope src S T) (s : Step d scope src T U) : Steps d scope src S U

/-- No escrow waits twice, and the source of each that waits is spent. -/
structure Apart (src : List Word → List Word) (S : Settled) : Prop where
  once : S.waits.names.Nodup
  spent : ∀ cm ∈ S.waits.names, src cm ∈ S.notes.spent

theorem Step.spent {src : List Word → List Word} {S T : Settled} (s : Step d scope src S T) : ∀ n ∈ S.notes.spent, n ∈ T.notes.spent := by
  cases s with
  | leg t h new once spends => exact (act_spent h).1
  | settle l h => exact fun _ h => h

theorem Step.apart {src : List Word → List Word} {S T : Settled} (s : Step d scope src S T) (a : Apart src S) : Apart src T := by
  cases s with
  | leg t h new once spends =>
    refine ⟨by simpa [Pending.names] using once, fun cm m => ?_⟩
    have m : cm ∈ new.names ∨ cm ∈ S.waits.names := by simpa [Pending.names] using m
    rcases m with m | m
    · obtain ⟨x, hx, e⟩ := spends cm m
      exact e ▸ (act_spent h).2.1 x hx
    · exact (act_spent h).1 _ (a.spent cm m)
  | settle l h =>
    refine ⟨(PanZk.Pool.FlowSelfSettle.self_settle_nullifier_prevents_double_claim a.once h).1, fun x m => a.spent x ?_⟩
    exact (Pending.take_spec h).2.symm.subset (List.mem_cons_of_mem _ m)

theorem Steps.apart {src : List Word → List Word} {S T : Settled} (s : Steps d scope src S T) (a : Apart src S) : Apart src T := by
  induction s with
  | refl => exact a
  | tail _ s ih => exact s.apart ih

theorem Steps.spent {src : List Word → List Word} {S T : Settled} (s : Steps d scope src S T) : ∀ n ∈ S.notes.spent, n ∈ T.notes.spent := by
  induction s with
  | refl => exact fun _ h => h
  | tail _ s ih => exact fun n h => s.spent n (ih n h)

/-- **An order is in one state.** Take any settled state that an account without waiting escrows comes to, and an escrow `cm`.

* While it waits its source does not leave: the state has the source's nullifier, so whatever proof names it is refused. (Not cleared and waiting are apart.)
* When its owner settles it, in the leg that adds the two notes it is taken out of the table: it does not wait beside its notes, no second settlement is taken, and its source stays spent
  whatever comes after. (Waiting and settled are apart, and so are not cleared and settled.) -/
theorem the_three_states_are_apart {src : List Word → List Word} {L : Notes} {S : Settled} (run : Steps d scope src ⟨L, []⟩ S) {cm : List Word} (waits : cm ∈ S.waits.names) :
    (∀ {held : Nat} {F : Left} {y : SpendPub} {out : Word}, y.nf₀ = src cm ∨ y.nf₁ = src cm → takes S.notes held F y out = none) ∧
    ∃ c P, S.waits.take cm = some (c, P) ∧ ∀ l : List Note, ∃ T : Settled, Step d scope src S T ∧ T.notes.made = S.notes.made ++ l ∧
      cm ∉ T.waits.names ∧ T.waits.take cm = none ∧ ∀ U, Steps d scope src T U → src cm ∈ U.notes.spent := by
  have a : Apart src S := run.apart ⟨List.nodup_nil, fun _ h => nomatch h⟩
  have old := a.spent cm waits
  refine ⟨fun again => ?_, ?_⟩
  · simp only [takes]
    split
    · rename_i c
      rcases again with e | e
      · exact absurd (e ▸ old) c.2.1.1
      · exact absurd (e ▸ old) c.2.1.2
    · rfl
  · have found : ∀ P : Pending, cm ∈ P.names → ∃ c Q, P.take cm = some (c, Q) := by
      intro P
      induction P with
      | nil => intro h; cases h
      | cons e l ih =>
        intro h
        unfold Pending.take
        by_cases q : e.1 = cm
        · exact ⟨_, _, ite_eq_left q⟩
        · obtain ⟨c, Q, r⟩ := ih ((List.mem_cons.1 h).resolve_left fun x => q x.symm)
          exact ⟨c, e :: Q, by rw [ite_eq_right q, r]; rfl⟩
    obtain ⟨c, P, h⟩ := found _ waits
    have one := PanZk.Pool.FlowSelfSettle.self_settle_nullifier_prevents_double_claim a.once h
    exact ⟨c, P, h, fun l => ⟨_, .settle l h, rfl, one.2.1, one.2.2, fun U more => more.spent _ old⟩⟩

/-- **A settlement moves value from the table to the tree and makes none**: what the notes and the waiting orders are worth together stays, when the owner's two notes are what the rule makes of the
escrow (`self_settle_payout_eq_keeper_payout`). So the covering that `stands_at_the_freeze` asks for is not lost by it. -/
theorem a_settlement_keeps_the_covering {Q : Asked} {m : Market} (money : m.money = lamports) (ne : m.money ≠ m.goods) {L : Notes} (g : Good Q d scope L) {W W' : List Waits} {x : Waits}
    (taken : W.Perm (x :: W')) {p : Paid} (of : p.order = x.order) (ok : p.Ok x.clear) {port : Nat} (covered : L.live lamports + (W.map Waits.money).sum ≤ port) :
    ({ L with made := L.made ++ p.notes m } : Notes).live lamports + (W'.map Waits.money).sum ≤ port := by
  have e := (taken.map Waits.money).sum_nat
  simp only [List.map_cons, List.sum_cons] at e
  have v := liveFrom_append L.used lamports L.made (p.notes m) 0 g.used_lt
  have t : total lamports (p.notes m) = x.money := by
    have ne' : ¬ m.goods = lamports := fun e => ne (money.trans e.symm)
    simp only [Paid.notes, total, moneyNote, goodsNote, money, ite_true, ne', ite_false, Nat.add_zero, ok.money, of]; rfl
  show liveFrom L.used lamports 0 (L.made ++ p.notes m) + _ ≤ port
  rw [v, t]
  simp only [Notes.live] at covered
  omega

/-- **A waiting escrow whose legs could leave by the opening alone would be a keeper's.** The key is asked for: where nobody has one for whom the order pays, no trace is one of its money. -/
#tooth tooth_a_leg_without_its_key : ∀ {m : Market} {x : Waits} {out : Word} {binding : List Word} {w : Nat → Word}, m.Shaped → x.order.Shaped →
    (∀ sk guard, x.order.moneyOwner ≠ PanZk.Pool.Pool5Spend.ownerRoot5 (PanZk.Pool.Pool5Spend.pkPrf5 sk) guard) → x.order.note m ≠ none4 →
    legCircuit.Sat (legPublics m x.clear (x.order.note m) false out binding) w →
    (∃ j : Order, TraceCollision (x.order.queries m ++ j.queries m)) ∨
      ∃ z : PanZk.Pool.FlowKeeperSettle.Opened, TraceCollision [z.query, (legNote m x.clear x.order false).query] := by
  intro m x out binding w hm ho nokey live sat
  exact PanZk.Pool.FrozenEscape.keeper_has_no_key (goods := false) hm ho nokey live sat

#assert_std_axioms stands_at_the_freeze a_note_leaves_whole a_pending_order_leaves_with_its_fill no_item_leaves_twice Step.apart Steps.apart Steps.spent the_three_states_are_apart
  a_settlement_keeps_the_covering tooth_a_leg_without_its_key

#assert_std_axioms atPrice_of_moves tooth_pool_underpays flowShown_of_traces tooth_missing_payout settleHashed_of_queries runHashed_of_queries
  tooth_unrecorded_escrow flow_is_an_act_on_record escrows_total pays_total empty_slots escrows_match runs_add_up FlowShown.opens flow_is_an_act a_flow_leg_keeps_the_notes_covered
  an_uncleared_order_leaves_whole a_cleared_order_does_not_leave_again tooth_escrow_kept_in_the_tree

end PanZk.Zkvm.ShieldedFlowFrozenExit
