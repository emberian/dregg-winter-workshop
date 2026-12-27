-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.ShieldedFlowFrozenExit

/-!
# Clearing without a payout

The public table is still `FlowSelfSettle.Pending`. Its entries are
`Waits.entry`, an escrow commitment and one clearing. The orders in this
file are witnesses. In particular the two demand numbers in `clear_balance`
are computed from the schedules of the very escrows spent. The verifier
must establish this relation. Owner payout proofs alone do not establish it.

Only the two change notes of each spend enter the tree on the account whose
legs Solana checks. There are no fees or reserve draws on this account.
The custodian of a frozen account owes only the money component.
-/

namespace PanZk.Zkvm.ShieldedFlowDeferred

open PanZk.Pool
open PanZk.Pool.NoteLedger
open PanZk.Pool.SwapClear (Each)
open PanZk.Pool.FlowKeeperSettle (Market Order Clear boughtOf soldOf moneyIn goodsIn)
open PanZk.Pool.FlowSelfSettle (Pending)
open PanZk.Zkvm.ShieldedPublicLiquidity
open PanZk.Zkvm.ShieldedFrozenExit
open PanZk.Zkvm.ShieldedFlowFrozenExit
open PanZk.Zkvm.ShieldedIntentReclaim (act_spent)

set_option autoImplicit false

variable {d : Nat} {scope : List Word} {m : Market}

def table (m : Market) (w : List Waits) : Pending := w.map (Waits.entry m)

def goods (x : Waits) : Nat := (x.order.mint x.clear).2

def cash (m : Market) (L : Notes) (w : List Waits) := L.live m.money + (w.map Waits.money).sum
def stock (m : Market) (L : Notes) (w : List Waits) := L.live m.goods + (w.map goods).sum

def waiting (c : Clear) (l : List Order) : List Waits := l.map fun o => ⟨o, c⟩

theorem escrow_totals (ne : m.money ≠ m.goods) (l : List Order) :
    total m.money (l.map (escrowNote m)) = (l.map moneyIn).sum ∧
    total m.goods (l.map (escrowNote m)) = (l.map goodsIn).sum := by
  induction l with
  | nil => exact ⟨rfl, rfl⟩
  | cons o l ih =>
    simp only [List.map_cons, List.sum_cons, total, ih.1, ih.2]
    cases h : o.sell <;> simp [escrowNote, FlowKeeperSettle.Market.pick, moneyIn, goodsIn, h, ne, Ne.symm ne]

/-- A clearing spends the admitted inputs and puts only change into the
tree. Old entitlements survive it. These are exact equalities before any
surplus of a pool crossing. No witness of a payout is required. -/
theorem clear_balance {Q : Asked} {L M : Notes} (g : Good Q d scope L)
    (ne : m.money ≠ m.goods) {c : Clear} {i : Fin 128} (tick : c.tick.toNat = i.val)
    {l : List Order} (ticks : ∀ o ∈ l, o.tick.toNat < 128)
    (funded : ∀ o ∈ l, o.spent c ≤ o.amount.toNat)
    {xs : List SpendPub} {os : List (SpendOpen d scope)} (ops : Each SpendOpen.Of xs os)
    (bound : os.map (·.intent) = l.map (escrowNote m))
    {t : Act d scope} (ins : t.ins = os.flatMap fun o => [o.in₀, o.in₁])
    (change : t.outs = os.flatMap fun o => [o.keep₀, o.keep₁])
    (hq : t.Hashed Q) (step : L.act t = some M) (old : List Waits) :
    let sum := FlowCurve.sumSchedules (l.map Order.schedule)
    let b := boughtOf sum i c.kBuy.toNat
    let s := soldOf sum i c.kSell.toNat
    (Good Q d scope M ∧
      cash m M (waiting c l ++ old) + b * c.price.toNat = cash m L old + s * c.price.toNat ∧
      stock m M (waiting c l ++ old) + s * c.size.toNat = stock m L old + b * c.size.toNat) ∨
      ∃ x ∈ t.ins, Break Q d L.made x := by
  refine (act_ok g hq step).imp (fun ⟨gM, v⟩ => ⟨gM, ?_, ?_⟩) id
  all_goals
    have n : ∀ a, M.live a + total a (l.map (escrowNote m)) = L.live a := by
      intro a
      have e := v a
      rw [ins, total_intents a ops, bound, change] at e
      omega
    have a := n m.money
    have b := n m.goods
    rw [(escrow_totals ne l).1] at a
    rw [(escrow_totals ne l).2] at b
    obtain ⟨p, q, _⟩ := FlowKeeperSettle.exact_fill_or_full_refund_conservation tick ticks funded
    simp only [cash, stock, waiting, List.map_append, List.sum_append, List.map_map,
      Function.comp_def, Waits.money, goods]
    omega

/-- Delivery substitutes two notes for one entitlement. The other claims
may move in the sorted table when its leaf is deleted. -/
theorem collect_balance {Q : Asked} {L : Notes} (g : Good Q d scope L)
    (ne : m.money ≠ m.goods) {w r : List Waits} {x : Waits} (take : w.Perm (x :: r))
    {p : Paid} (of : p.order = x.order) (ok : p.Ok x.clear) :
    let M : Notes := { L with made := L.made ++ p.notes m }
    cash m M r = cash m L w ∧ stock m M r = stock m L w := by
  have a := (take.map Waits.money).sum_nat
  have b := (take.map goods).sum_nat
  have val : total m.money (p.notes m) = x.money ∧ total m.goods (p.notes m) = goods x := by
    simp [Paid.notes, moneyNote, goodsNote, total, ne, Ne.symm ne, ok.money, ok.goods, of, Waits.money, goods]
  simp only [List.map_cons, List.sum_cons] at a b
  simp only [cash, stock, Notes.live, liveFrom_append _ _ _ _ _ g.used_lt, val.1, val.2]
  omega

theorem freeze {Q : Asked} {L : Notes} (g : Good Q d scope L) (money : m.money = lamports)
    {w : List Waits} {port : Nat} (cover : cash m L w ≤ port) :
    Stands Q d scope m L w port ⟨[], 0⟩ L := by
  unfold cash at cover
  rw [money] at cover
  exact stands_at_the_freeze g cover

/-! A receipt is identified in the history by its funding spend and its
escrow. The source is a ghost field of the history, absent from the pending
leaf. Re-funding identical terms with a new spend is a different order. -/

structure Receipt where
  item : Waits
  source : List Word

def name (m : Market) (x : Receipt) := x.item.order.note m

def entries (m : Market) (w : List Receipt) : Pending := table m (w.map Receipt.item)

structure State where
  notes : Notes
  waits : List Receipt

def issue (c : Clear) (b : List (Order × SpendOpen d scope)) : List Receipt :=
  b.map fun p => ⟨⟨p.1, c⟩, p.2.in₀.nf⟩

/-- The first input identifies the spend in this history. A different
copy of a commitment cannot reuse that input. -/
structure Issued (m : Market) (c : Clear) (i : Fin 128) (b : List (Order × SpendOpen d scope))
    (xs : List SpendPub) (t : Act d scope) : Prop where
  tick : c.tick.toNat = i.val
  ticks : ∀ o ∈ b.map Prod.fst, o.tick.toNat < 128
  funded : ∀ o ∈ b.map Prod.fst, o.spent c ≤ o.amount.toNat
  ops : Each SpendOpen.Of xs (b.map Prod.snd)
  bound : (b.map Prod.snd).map (·.intent) = (b.map Prod.fst).map (escrowNote m)
  ins : t.ins = (b.map Prod.snd).flatMap fun o => [o.in₀, o.in₁]
  change : t.outs = (b.map Prod.snd).flatMap fun o => [o.keep₀, o.keep₁]

variable {c : Clear} {i : Fin 128} {b : List (Order × SpendOpen d scope)}
  {xs : List SpendPub} {t : Act d scope}

theorem Issued.source (a : Issued m c i b xs t) {x : Receipt} (h : x ∈ issue c b) :
    ∃ y ∈ t.ins, y.nf = x.source := by
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp h
  refine ⟨p.2.in₀, ?_, rfl⟩
  rw [a.ins]
  exact List.mem_flatMap.mpr ⟨p.2, List.mem_map_of_mem hp, List.mem_cons_self⟩

def items (S : State) := S.waits.map Receipt.item

theorem Issued.balance (a : Issued m c i b xs t) {S : State} {M : Notes} {w : List Receipt}
    (step : S.notes.act t = some M) (sort : w.Perm (issue c b ++ S.waits))
    {Q : Asked} (g : Good Q d scope S.notes) (ne : m.money ≠ m.goods) (hq : t.Hashed Q) :
    let sum := FlowCurve.sumSchedules ((b.map Prod.fst).map Order.schedule)
    let buys := boughtOf sum i c.kBuy.toNat
    let sells := soldOf sum i c.kSell.toNat
    (Good Q d scope M ∧
      cash m M (w.map Receipt.item) + buys * c.price.toNat =
        cash m S.notes (items S) + sells * c.price.toNat ∧
      stock m M (w.map Receipt.item) + sells * c.size.toNat =
        stock m S.notes (items S) + buys * c.size.toNat) ∨
      ∃ x ∈ t.ins, Break Q d S.notes.made x := by
  have e : (w.map Receipt.item).Perm (waiting c (b.map Prod.fst) ++ items S) := by
    simpa [issue, items, waiting, Function.comp_def] using sort.map Receipt.item
  have h := clear_balance g ne a.tick a.ticks a.funded a.ops a.bound a.ins a.change hq step (items S)
  unfold cash stock at *
  rw [(e.map Waits.money).sum_nat, (e.map goods).sum_nat]
  exact h

def deliver (d : Nat) (m : Market) (L : Notes) (p : Paid) : Notes :=
  let made := L.made ++ p.notes m
  { L with made := made, anchors := Pool5Spend.pool5Root d (leavesOf made) :: L.anchors }

structure Claim (S : State) (x : Receipt) (r : List Receipt) (p : Paid) : Prop where
  take : S.waits.Perm (x :: r)
  same : p.order = x.item.order
  ok : p.Ok x.item.clear

theorem Claim.balance {S : State} {x : Receipt} {r : List Receipt} {p : Paid} (a : Claim S x r p)
    {Q : Asked} (g : Good Q d scope S.notes) (ne : m.money ≠ m.goods) :
    (deliver d m S.notes p).made = S.notes.made ++ p.notes m ∧ (p.notes m).length = 2 ∧
    cash m (deliver d m S.notes p) (r.map Receipt.item) = cash m S.notes (items S) ∧
    stock m (deliver d m S.notes p) (r.map Receipt.item) = stock m S.notes (items S) :=
  ⟨rfl, rfl, collect_balance g ne (x := x.item) (r := r.map Receipt.item)
    (a.take.map Receipt.item) a.same a.ok⟩

structure Valid (m : Market) (S : State) : Prop where
  once : (S.waits.map (name m)).Nodup
  funded : ∀ x ∈ S.waits, x.source ∈ S.notes.spent

/-- No transition resumes trade after the freeze. An unrelated trade
preserves the pending table. An unrelated frozen withdrawal extends Gone. -/
inductive Phase where
  | live (S : State)
  | frozen (S : State) (port : Nat) (G : Gone)

inductive Move (m : Market) (d : Nat) (scope : List Word) : Phase → Option Receipt → Phase → Prop
  | clear {S : State} {M : Notes} {t : Act d scope} {c i b xs w}
      (a : Issued m c i b xs t) (step : S.notes.act t = some M)
      (sort : List.Perm w (issue c b ++ S.waits)) (once : (w.map (name m)).Nodup) :
      Move m d scope (.live S) none (.live ⟨M, w⟩)
  | other {S : State} {M : Notes} (spent : S.notes.spent ⊆ M.spent) :
      Move m d scope (.live S) none (.live ⟨M, S.waits⟩)
  | collect {S x r p} (a : Claim S x r p) :
      Move m d scope (.live S) (some x) (.live ⟨deliver d m S.notes p, r⟩)
  | halt {S port} : Move m d scope (.live S) none (.frozen S port ⟨[], 0⟩)
  | note {S port G H nf out} (pay : leaves port G (.note nf) out = some H) :
      Move m d scope (.frozen S port G) none (.frozen S port H)
  | escape {S : State} {port G H} {x : Receipt} (mem : x ∈ S.waits)
      (pay : leaves port G (.leg (name m x)) x.item.money = some H) :
      Move m d scope (.frozen S port G) (some x) (.frozen S port H)

def Sound (m : Market) : Phase → Prop
  | .live S | .frozen S _ _ => Valid m S

def Waiting (m : Market) (x : Receipt) : Phase → Prop
  | .live S => x ∈ S.waits
  | .frozen S _ G => x ∈ S.waits ∧ Item.leg (name m x) ∉ G.items

def PaidOut (m : Market) (x : Receipt) : Phase → Prop
  | .live S => x ∉ S.waits ∧ x.source ∈ S.notes.spent
  | .frozen S _ G => x ∉ S.waits ∨ Item.leg (name m x) ∈ G.items

variable {A B C : Phase} {x : Receipt} {e : Option Receipt}

theorem paid_item {port : Nat} {G H : Gone} {j : Item} {out : Nat}
    (h : leaves port G j out = some H) : j ∉ G.items ∧ H.items = j :: G.items := by
  unfold leaves at h
  split at h
  · rename_i ok
    obtain rfl := Option.some.inj h
    exact ⟨ok.1, rfl⟩
  · cases h

theorem Move.sound (h : Move m d scope A e B) (v : Sound m A) : Sound m B := by
  cases h with
  | clear a step sort once =>
    refine ⟨once, fun x hx => ?_⟩
    rcases List.mem_append.mp (sort.subset hx) with hn | hold
    · obtain ⟨y, hy, eq⟩ := a.source hn
      exact eq ▸ (act_spent step).2.1 y hy
    · exact (act_spent step).1 _ (v.funded x hold)
  | other spent => exact ⟨v.once, fun y hy => spent (v.funded y hy)⟩
  | collect a =>
    have nd := (a.take.map (name m)).nodup_iff.mp v.once
    exact ⟨(List.nodup_cons.mp nd).2, fun y hy =>
      v.funded _ (a.take.symm.subset (List.mem_cons_of_mem _ hy))⟩
  | halt | note | escape => exact v

theorem Move.pays (h : Move m d scope A (some x) B) (v : Sound m A) :
    Waiting m x A ∧ PaidOut m x B := by
  cases h with
  | collect a =>
    have mem := a.take.symm.subset List.mem_cons_self
    have nd := (a.take.map (name m)).nodup_iff.mp v.once
    exact ⟨mem, fun hx => (List.nodup_cons.mp nd).1 (List.mem_map_of_mem hx), v.funded _ mem⟩
  | escape mem pay =>
    obtain ⟨fresh, items⟩ := paid_item pay
    exact ⟨⟨mem, fresh⟩, Or.inr (items.symm ▸ List.mem_cons_self)⟩

theorem Move.stays_paid (h : Move m d scope A e B) (paid : PaidOut m x A) : PaidOut m x B := by
  cases h with
  | clear a step sort once =>
    refine ⟨fun hx => ?_, (act_spent step).1 _ paid.2⟩
    rcases List.mem_append.mp (sort.subset hx) with hn | hold
    · obtain ⟨y, hy, eq⟩ := a.source hn
      exact (act_spent step).2.2 y hy (eq.symm ▸ paid.2)
    · exact paid.1 hold
  | other spent => exact ⟨paid.1, spent paid.2⟩
  | collect a => exact ⟨fun hx => paid.1 (a.take.symm.subset (List.mem_cons_of_mem _ hx)), paid.2⟩
  | halt => exact Or.inl paid.1
  | note pay | escape _ pay =>
    exact Or.imp_right (fun hz => (paid_item pay).2.symm ▸ List.mem_cons_of_mem _ hz) paid

inductive Run (m : Market) (d : Nat) (scope : List Word) : Phase → List Receipt → Phase → Prop
  | refl (A : Phase) : Run m d scope A [] A
  | tail {A B C es e} (r : Run m d scope A es B) (h : Move m d scope B e C) :
      Run m d scope A (es ++ e.toList) C

/-- Both paths consume the same funded entitlement and exclude any later
payment of it, even across arbitrary intervening moves and the freeze. -/
theorem paid_once {es : List Receipt} (v : Sound m A) (first : Move m d scope A (some x) B)
    (later : Run m d scope B es C) {D : Phase} : ¬ Move m d scope C (some x) D := by
  have inv : Sound m C ∧ PaidOut m x C := by
    induction later with
    | refl => exact ⟨first.sound v, (first.pays v).2⟩
    | tail _ h ih => exact ⟨h.sound ih.1, h.stays_paid ih.2⟩
  intro second
  have w := (second.pays inv.1).1
  cases C with
  | live => exact inv.2.1 w
  | frozen => exact inv.2.elim (fun hn => hn w.1) (fun hp => w.2 hp)

/-- A receipt remains available through any number of changes of the
note root, a resorting of the table, and a freeze. The only excluded
events are payouts with its escrow name. -/
theorem still_waiting {es : List Receipt} (r : Run m d scope A es B)
    (w : Waiting m x A) (unpaid : name m x ∉ es.map (name m)) : Waiting m x B := by
  induction r with
  | refl => exact w
  | tail _ h ih =>
    rw [List.map_append] at unpaid
    have old := ih (fun hx => unpaid (List.mem_append_left _ hx))
    cases h with
    | clear _ _ sort _ => exact sort.symm.subset (List.mem_append_right _ old)
    | other _ => exact old
    | collect a =>
      rcases List.mem_cons.mp (a.take.subset old) with rfl | mem
      · exact absurd (List.mem_append_right _ List.mem_cons_self) unpaid
      · exact mem
    | halt => exact ⟨old, List.not_mem_nil⟩
    | note pay =>
      refine ⟨old.1, ?_⟩
      rw [(paid_item pay).2]
      simp [old.2]
    | escape _ pay =>
      refine ⟨old.1, ?_⟩
      rw [(paid_item pay).2, List.mem_cons]
      rintro (eq | mem)
      · exact unpaid (List.mem_append_right _ (List.mem_cons.mpr (.inl (Item.leg.inj eq))))
      · exact old.2 mem

/-- Pull back the public commitments to the two actual notes of this
claim. The all-zero padding slot cannot collect a live escrow. -/
theorem claim_of_trace {S : State} {r : List Receipt} (take : S.waits.Perm (x :: r))
    (hm : m.Shaped) (ho : x.item.order.Shaped) {u v : List Word}
    (hu : u.length = 4) (hv : v.length = 4) {z : Nat → Word}
    (sat : FlowSelfSettle.selfCircuit.Sat
      (FlowSelfSettle.selfPublics m x.item.clear (name m x, u, v)) z) :
    (∃ p, Claim S x r p ∧ (p.notes m).map Note.cm = [u, v]) ∨
    name m x = SwapClear.none4 ∨
    ∃ j : Order, PoolSpend.TraceCollision (x.item.order.queries m ++ j.queries m) := by
  obtain ⟨f, h⟩ := FlowSelfSettle.selfCircuit_sound hm ⟨rfl, hu, hv⟩ sat
  cases f with
  | none => exact .inr (.inl (Prod.mk.inj h).1)
  | some j =>
    obtain ⟨hj, _, a, b, ha, hb, eq⟩ := h
    obtain ⟨e₁, e⟩ := Prod.mk.inj eq
    obtain ⟨e₂, e₃⟩ := Prod.mk.inj e
    rcases Order.note_inj hm ho hj e₁ with rfl | t
    · exact .inl ⟨⟨_, a, b⟩, ⟨take, rfl, ho, ha, hb⟩, by rw [e₂, e₃]; rfl⟩
    · exact .inr (.inr ⟨j, t⟩)

#assert_std_axioms Issued.balance Claim.balance claim_of_trace paid_once still_waiting freeze

end PanZk.Zkvm.ShieldedFlowDeferred
