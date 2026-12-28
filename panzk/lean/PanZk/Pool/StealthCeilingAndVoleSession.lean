-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Pool.CompactDarkOrder
import PanZk.Pool.FlowZeroLeakRss
import Dsig.Tactics.StdAxioms
import Dsig.Tooth

/-!
# Passive horizon replay and a private trading pocket

The book fixes the ordered clearing rows, the original ladder and the unique spent
escrow. A tick can be rescaled across batches. Its absolute price at admission
remains the trader's limit. Rations come only from opposing human flow after the
crowd check. No per-order volume is public. Execution on replicated shares and
the MVH1 implementation are separate from the arithmetic relations proved here.
-/

namespace PanZk.Pool.StealthCeilingAndVoleSession

open PanZk.Pool.PoolSpend (hash32Lo SpongeQuery TraceCollision TraceCollision.pair TraceCollision.mono)
open PanZk.Pool.SwapClear (Word none4)
open PanZk.Pool.FlowKeeperSettle (Market Opened grains)
open PanZk.Pool.CompactDarkOrder (OrderTerms maxOrderLots packOrderQ1 packOrderQ1_lt_q1
  unpackOrderQ1 unpackOrderQ1_packOrderQ1)
open PanZk.Pool.FlowCurve (q1)

set_option autoImplicit false

structure PriceLadder where
  price : Nat → Nat
  size : Nat

structure StealthCeilingTerms where
  order : OrderTerms
  maxLotsPerBatch : Word
  startBatch : Word
  horizonBatches : Word
  passiveCowOnly : Bool
  locked : PriceLadder

def ValidHorizon (n : Nat) : Prop := n = 8 ∨ n = 16 ∨ n = 64 ∨ n = 256

def limitPrice (t : StealthCeilingTerms) := t.locked.price t.order.limitTick.toNat
def principal (t : StealthCeilingTerms) := t.order.lots.toNat * grains

structure Funded (t : StealthCeilingTerms) : Prop where
  tick : t.order.limitTick.toNat < 128
  lots : 0 < t.order.lots.toNat ∧ t.order.lots.toNat ≤ maxOrderLots
  cap : 0 < t.maxLotsPerBatch.toNat ∧ t.maxLotsPerBatch.toNat ≤ t.order.lots.toNat
  passive : t.passiveCowOnly = true
  limitFits : limitPrice t < 2^64
  unit : t.order.collateralPerLot.toNat =
    grains * (if t.order.sell then t.locked.size else limitPrice t)
  amount : t.order.escrowAmount.toNat =
    principal t * (if t.order.sell then t.locked.size else limitPrice t)

structure Clear where
  batch : Nat
  tick : Nat
  price : Nat
  size : Nat
  kPassiveBuy : Nat
  kPassiveSell : Nat
  crowdOk : Bool

def CrowdGuard (ok : Bool) (buy sell : Nat) : Prop :=
  ok = false → buy = 0 ∧ sell = 0

structure Priced (t : StealthCeilingTerms) (c : Clear) : Prop where
  tick : c.tick < 128
  price : 0 < c.price
  size : c.size = t.locked.size
  buy : c.kPassiveBuy ≤ grains
  sell : c.kPassiveSell ≤ grains
  crowd : CrowdGuard c.crowdOk c.kPassiveBuy c.kPassiveSell

structure State where
  remainingGrains : Nat
  filledGrains : Nat
  tradedMoney : Nat
  tradedGoods : Nat

def initial (t : StealthCeilingTerms) : State := ⟨principal t, 0, 0, 0⟩

def offered (t : StealthCeilingTerms) (s : State) :=
  min (s.remainingGrains / grains) t.maxLotsPerBatch.toNat

def rate (t : StealthCeilingTerms) (c : Clear) :=
  if t.order.sell then
    if limitPrice t ≤ c.price then c.kPassiveSell else 0
  else if c.price ≤ limitPrice t then c.kPassiveBuy else 0

def filled (t : StealthCeilingTerms) (s : State) (c : Clear) := offered t s * rate t c

def step (t : StealthCeilingTerms) (s : State) (c : Clear) : State :=
  let f := filled t s c
  ⟨s.remainingGrains - f, s.filledGrains + f, s.tradedMoney + f * c.price,
    s.tradedGoods + f * c.size⟩

def runStealthCeiling (t : StealthCeilingTerms) (tape : List Clear) :=
  tape.foldl (step t) (initial t)

def payout (t : StealthCeilingTerms) (s : State) : Nat × Nat :=
  if t.order.sell then (s.tradedMoney, t.order.escrowAmount.toNat - s.tradedGoods)
  else (t.order.escrowAmount.toNat - s.tradedMoney, s.tradedGoods)

/-- Private outputs of active crossing fixed by the authenticated book.
Eligible passive counts exclude slices on the wrong side of spot. -/
structure BookRow where
  batch : Nat
  tick : Nat
  price : Nat
  size : Nat
  activeBuy : Nat
  activeSell : Nat
  passiveBuyLots : Nat
  passiveSellLots : Nat
  qualifyingOrders : Nat
  minCrowd : Nat

def passiveRate (b : BookRow) (excess lots : Nat) :=
  if 2 ≤ b.minCrowd ∧ b.minCrowd ≤ b.qualifyingOrders then min grains (excess / lots) else 0

def bookClear (b : BookRow) : Clear :=
  ⟨b.batch, b.tick, b.price, b.size,
    passiveRate b (b.activeSell - b.activeBuy) b.passiveBuyLots,
    passiveRate b (b.activeBuy - b.activeSell) b.passiveSellLots,
    decide (2 ≤ b.minCrowd ∧ b.minCrowd ≤ b.qualifyingOrders)⟩

/-- Clipping and the crowd rule are consequences of the book's computation.
Only the tick, price and lot size have to be checked at the row boundary. -/
theorem bookClear_priced {t : StealthCeilingTerms} {b : BookRow}
    (tick : b.tick < 128) (price : 0 < b.price) (size : b.size = t.locked.size) :
    Priced t (bookClear b) := by
  have cap (x n : Nat) : passiveRate b x n ≤ grains := by
    unfold passiveRate
    split
    · exact Nat.min_le_left _ _
    · exact Nat.zero_le _
  refine ⟨tick, price, size, cap _ _, cap _ _, ?_⟩
  unfold CrowdGuard bookClear
  simp only [decide_eq_false_iff_not]
  intro missing
  simp [passiveRate, missing]

theorem passive_rate_backed (b : BookRow) (excess lots : Nat) :
    lots * passiveRate b excess lots ≤ excess := by
  rw [Nat.mul_comm]
  unfold passiveRate
  split
  · exact Nat.le_trans (Nat.mul_le_mul_right lots (Nat.min_le_right _ _))
      (Nat.div_mul_le_self _ _)
  · simp

/-- The book certifies this inequality privately. Zero opposing demand cannot be
inferred from the clearing tick, which can be above the floor in an empty batch. -/
def Backed (t : StealthCeilingTerms) (s : State) (c : Clear) (opposingGrains : Nat) :=
  offered t s * (if t.order.sell then c.kPassiveSell else c.kPassiveBuy) ≤ opposingGrains

/-- Extra reserve change from routing a residual of this order to the curve.
Other participants can independently move the market. -/
def afterResidual (sell : Bool) (reserve : Nat × Nat) (c : Clear) (residual : Nat) : Nat × Nat :=
  if sell then (reserve.1 - residual * c.price, reserve.2 + residual * c.size)
  else (reserve.1 + residual * c.price, reserve.2 - residual * c.size)

private theorem quiet_of_backed
    (t : StealthCeilingTerms) (s : State) (c : Clear) (quiet : Backed t s c 0)
    (reserve : Nat × Nat) (spot : Nat × Nat → Nat) :
    filled t s c = 0 ∧ step t s c = s ∧
    afterResidual t.order.sell reserve c (filled t s c) = reserve ∧
    spot (afterResidual t.order.sell reserve c (filled t s c)) = spot reserve := by
  have bound : rate t c ≤ (if t.order.sell then c.kPassiveSell else c.kPassiveBuy) := by
    unfold rate
    cases t.order.sell <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> split <;> omega
  have z : filled t s c = 0 :=
    Nat.eq_zero_of_le_zero (Nat.le_trans (Nat.mul_le_mul_left (offered t s) bound) quiet)
  refine ⟨z, ?_, ?_, ?_⟩
  · simp [step, z]
  · simp [afterResidual, z]
  · simp [afterResidual, z]

/-- Zero opposing active demand forces zero ration, even if the crowd
bit is true and the public tick would otherwise improve the order. -/
theorem stealth_ceiling_quiet_batch_zero_impact
    (t : StealthCeilingTerms) (s : State) (b : BookRow)
    (quiet : (if t.order.sell then b.activeBuy else b.activeSell) = 0)
    (reserve : Nat × Nat) (spot : Nat × Nat → Nat) :
    let c := bookClear b
    filled t s c = 0 ∧ step t s c = s ∧
    afterResidual t.order.sell reserve c (filled t s c) = reserve ∧
    spot (afterResidual t.order.sell reserve c (filled t s c)) = spot reserve := by
  refine quiet_of_backed t s (bookClear b) ?_ reserve spot
  cases e : t.order.sell <;> simp [e] at quiet <;> simp [Backed, bookClear, e, passiveRate, quiet]

theorem filled_bounds {t : StealthCeilingTerms} {c : Clear} (hp : Priced t c) (s : State) :
    filled t s c ≤ s.remainingGrains ∧
    filled t s c ≤ t.maxLotsPerBatch.toNat * grains ∧
    (0 < filled t s c →
      (t.order.sell = true → limitPrice t ≤ c.price) ∧
      (t.order.sell = false → c.price ≤ limitPrice t)) := by
  have hr : rate t c ≤ grains := by
    have hb := hp.buy
    have hs := hp.sell
    unfold rate
    split <;> split <;> omega
  have h := Nat.mul_le_mul_left (offered t s) hr
  refine ⟨Nat.le_trans h ?_, Nat.le_trans h (Nat.mul_le_mul_right _ (Nat.min_le_right _ _)), ?_⟩
  · exact Nat.le_trans (Nat.mul_le_mul_right grains (Nat.min_le_left _ _))
      (Nat.div_mul_le_self _ _)
  · intro pos
    constructor
    · intro sell
      apply Nat.le_of_not_lt
      intro lt
      simp [filled, rate, sell, Nat.not_le_of_gt lt] at pos
    · intro buy
      apply Nat.le_of_not_lt
      intro lt
      simp [filled, rate, buy, Nat.not_le_of_gt lt] at pos

structure Balanced (t : StealthCeilingTerms) (s : State) : Prop where
  lots : s.remainingGrains + s.filledGrains = principal t
  goods : s.tradedGoods = s.filledGrains * t.locked.size
  floor : t.order.sell = true → s.filledGrains * limitPrice t ≤ s.tradedMoney
  ceiling : t.order.sell = false → s.tradedMoney ≤ s.filledGrains * limitPrice t

private theorem step_balanced {t : StealthCeilingTerms} {s : State} {c : Clear}
    (hs : Balanced t s) (hp : Priced t c) : Balanced t (step t s c) := by
  obtain ⟨le, _, safe⟩ := filled_bounds hp s
  have lots := hs.lots
  constructor
  · simp only [step]; omega
  · simp only [step, hp.size, hs.goods, Nat.add_mul]
  · intro sell
    simp only [step, Nat.add_mul]
    apply Nat.add_le_add (hs.floor sell)
    cases Nat.eq_zero_or_pos (filled t s c) with
    | inl h => simp [h]
    | inr h => exact Nat.mul_le_mul_left _ ((safe h).1 sell)
  · intro buy
    simp only [step, Nat.add_mul]
    apply Nat.add_le_add (hs.ceiling buy)
    cases Nat.eq_zero_or_pos (filled t s c) with
    | inl h => simp [h]
    | inr h => exact Nat.mul_le_mul_left _ ((safe h).2 buy)

private theorem fold_balanced {t : StealthCeilingTerms} (tape : List Clear)
    (hp : ∀ c ∈ tape, Priced t c) (s : State) (hs : Balanced t s) :
    Balanced t (tape.foldl (step t) s) := by
  induction tape generalizing s with
  | nil => exact hs
  | cons c cs ih =>
    exact ih (fun d hd => hp d (List.mem_cons_of_mem _ hd)) (step t s c)
      (step_balanced hs (hp c (List.mem_cons_self ..)))

/-- This statement works for any horizon. The admission policy below restricts
the set of observable settlement dates. Both credit equations are exact. -/
theorem stealth_ceiling_horizon_conserves_and_respects_limit
    (t : StealthCeilingTerms) (tape : List Clear) (hf : Funded t)
    (hp : ∀ c ∈ tape, Priced t c) :
    let s := runStealthCeiling t tape
    Balanced t s ∧
    (t.order.sell = true → (payout t s).1 = s.tradedMoney ∧
      (payout t s).2 = s.remainingGrains * t.locked.size ∧
      (payout t s).2 + s.tradedGoods = t.order.escrowAmount.toNat) ∧
    (t.order.sell = false → (payout t s).2 = s.tradedGoods ∧
      (payout t s).1 + s.tradedMoney = t.order.escrowAmount.toNat) := by
  intro s
  have h : Balanced t s := fold_balanced tape hp (initial t) (by constructor <;> simp [initial])
  have lots := h.lots
  have funded := hf.amount
  refine ⟨h, ?_, ?_⟩
  · intro sell
    simp only [sell, ↓reduceIte] at funded
    rw [← lots, Nat.add_mul, ← h.goods] at funded
    simp only [payout, sell, ↓reduceIte]
    exact ⟨True.intro, by omega, by omega⟩
  · intro buy
    simp only [buy, Bool.false_eq_true, ↓reduceIte] at funded
    have spent := Nat.le_trans (h.ceiling buy)
      (Nat.mul_le_mul_right (limitPrice t) (show s.filledGrains ≤ principal t by omega))
    simp only [payout, buy, Bool.false_eq_true, ↓reduceIte]
    exact ⟨True.intro, by omega⟩

/-- DRGCEIL1 wraps the existing compact digest, including both view-only
recipients, blinding, salt, escrow owner, market, side, lots and limit. -/
def ceilingTag : List UInt8 := [0x44,0x52,0x47,0x43,0x45,0x49,0x4c,0x31]

def intentWords (m : Market) (t : StealthCeilingTerms) : List Word :=
  t.maxLotsPerBatch :: t.startBatch :: t.horizonBatches ::
  (if t.passiveCowOnly then 1#64 else 0#64) ::
  BitVec.ofNat 64 (limitPrice t) :: CompactDarkOrder.intentCommitment m t.order

def intentCommitment (m : Market) (t : StealthCeilingTerms) :=
  hash32Lo ceilingTag (intentWords m t)

def escrow (m : Market) (t : StealthCeilingTerms) : Opened :=
  ⟨m.pick t.order.sell, t.order.escrowAmount, t.order.escrowOwner,
    intentCommitment m t, t.order.saltIn⟩

def queries (m : Market) (t : StealthCeilingTerms) : List SpongeQuery :=
  (escrow m t).query :: (ceilingTag, intentWords m t) :: t.order.intentQueries m

private theorem escrow_shaped {m : Market} (hm : m.Shaped) {t : StealthCeilingTerms}
    (h : t.order.Shaped) : (escrow m t).Shaped := by
  refine ⟨?_, h.escrowOwner, ?_, h.saltIn⟩
  · cases e : t.order.sell <;> simp [escrow, e, Market.pick, hm.money, hm.goods]
  · simp [escrow, intentCommitment, hash32Lo]

private theorem intent_len (m : Market) (t : StealthCeilingTerms) :
    ceilingTag.length + 8 * (intentWords m t).length ≤ 135 := by
  simp [ceilingTag, intentWords, CompactDarkOrder.intentCommitment, hash32Lo]

theorem escrow_binding {m : Market} (hm : m.Shaped) {a b : StealthCeilingTerms}
    (ha : a.order.Shaped) (hb : b.order.Shaped) (ladder : a.locked = b.locked)
    (eq : (escrow m a).commit = (escrow m b).commit) :
    a = b ∨ TraceCollision (queries m a ++ queries m b) := by
  rcases Opened.commit_inj (escrow_shaped hm ha) (escrow_shaped hm hb) eq with same | collision
  · have hi : intentCommitment m a = intentCommitment m b := congrArg Opened.tag same
    by_cases words : intentWords m a = intentWords m b
    · simp only [intentWords, List.cons.injEq] at words
      obtain ⟨cap, start, horizon, mode, _, core⟩ := words
      have passive : a.passiveCowOnly = b.passiveCowOnly := by
        cases ea : a.passiveCowOnly <;> cases eb : b.passiveCowOnly <;>
          simp [ea, eb] at mode ⊢
      rcases CompactDarkOrder.intentCommitment_inj ha hb core with order | collision
      · left
        cases a; cases b
        simp only [StealthCeilingTerms.mk.injEq]
        exact ⟨order, cap, start, horizon, passive, ladder⟩
      · refine .inr (collision.mono fun q hq => ?_)
        simp only [queries, List.mem_append, List.mem_cons] at hq ⊢
        rcases hq with h | h
        · exact .inl (.inr (.inr h))
        · exact .inr (.inr (.inr h))
    · refine .inr ((TraceCollision.pair (intent_len m a) (intent_len m b) words hi).mono fun q hq => ?_)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl <;> simp [queries]
  · refine .inr (collision.mono fun q hq => ?_)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl <;> simp [queries]

def moneyOutput (m : Market) (t : StealthCeilingTerms) (amount : Word) : Opened :=
  ⟨m.money, amount, t.order.moneyOwner, none4, t.order.saltOut⟩

def goodsOutput (m : Market) (t : StealthCeilingTerms) (amount : Word) : Opened :=
  ⟨m.goods, amount, t.order.goodsOwner, none4, t.order.saltOut⟩

/-- The book supplies the tape, the locked ladder and escrow, the settlement
height and the two claimed note commitments. The witness supplies only openings.
Checking toNat in this direction rules out truncating a large payout. -/
structure Settlement (m : Market) (tape : List Clear) (height : Nat)
    (locked : PriceLadder) (escrowCm moneyCm goodsCm : List Word)
    (t : StealthCeilingTerms) (money goods : Word) : Prop where
  shaped : t.order.Shaped
  funded : Funded t
  priceTable : t.locked = locked
  escrowEq : (escrow m t).commit = escrowCm
  horizon : ValidHorizon t.horizonBatches.toNat
  length : tape.length = t.horizonBatches.toNat
  ordered : tape.map Clear.batch = List.range' t.startBatch.toNat tape.length
  heightEq : height = t.startBatch.toNat + t.horizonBatches.toNat
  priced : ∀ c ∈ tape, Priced t c
  replay : (money.toNat, goods.toNat) = payout t (runStealthCeiling t tape)
  moneyEq : moneyCm = (moneyOutput m t money).commit
  goodsEq : goodsCm = (goodsOutput m t goods).commit

/-! ### Constructing a close in the arithmetic model

The book and height are inputs. Authentication of the book and consumption of
the reserved note are separate. Derive the two words, refusing a lossy cast. -/

def checkFunding (t : StealthCeilingTerms) : Bool :=
  let unit := grains * (if t.order.sell then t.locked.size else limitPrice t)
  decide (t.order.limitTick.toNat < 128 ∧
    0 < t.order.lots.toNat ∧ t.order.lots.toNat ≤ maxOrderLots ∧
    0 < t.maxLotsPerBatch.toNat ∧ t.maxLotsPerBatch.toNat ≤ t.order.lots.toNat ∧
    t.passiveCowOnly = true ∧ limitPrice t < 2^64 ∧
    t.order.collateralPerLot.toNat = unit ∧ t.order.escrowAmount.toNat = t.order.lots.toNat * unit)

theorem funded_of_check {t : StealthCeilingTerms} (ok : checkFunding t = true) : Funded t := by
  unfold checkFunding at ok
  obtain ⟨tick, lo, hi, pos, cap, mode, fits, unit, amount⟩ := of_decide_eq_true ok
  exact ⟨tick, ⟨lo, hi⟩, ⟨pos, cap⟩, mode, fits, unit, by rw [amount, principal, Nat.mul_assoc]⟩

def settleBook (t : StealthCeilingTerms) (book : List BookRow) (height : Nat) :
    Option (Word × Word) :=
  let n := t.horizonBatches.toNat
  let tape := book.map bookClear
  let pay := payout t (runStealthCeiling t tape)
  if CompactDarkOrder.checkOrderShaped t.order = true ∧ checkFunding t = true ∧
      n ∈ [8, 16, 64, 256] ∧ tape.length = n ∧
      tape.map Clear.batch = List.range' t.startBatch.toNat tape.length ∧
      height = t.startBatch.toNat + n ∧ height < 2^64 ∧
      book.all (fun b => decide (b.tick < 128 ∧ 0 < b.price ∧ b.size = t.locked.size ∧
        2 ≤ b.minCrowd)) = true ∧ pay.1 < 2^64 ∧ pay.2 < 2^64 then
    some (BitVec.ofNat 64 pay.1, BitVec.ofNat 64 pay.2)
  else none

theorem settleBook_sound (m : Market) {t : StealthCeilingTerms} {book : List BookRow}
    {height : Nat} {money goods : Word} (ok : settleBook t book height = some (money, goods)) :
    Settlement m (book.map bookClear) height t.locked (escrow m t).commit
      (moneyOutput m t money).commit (goodsOutput m t goods).commit t money goods := by
  unfold settleBook at ok
  dsimp only at ok
  split at ok
  · rename_i valid
    obtain ⟨shape, fund, horizon, len, ordered, due, _, rows, cash, stock⟩ := valid
    cases ok
    refine ⟨OrderTerms.shaped_of_check shape, funded_of_check fund, rfl, rfl,
      by simpa [ValidHorizon] using horizon, len, ordered, due, ?_, ?_, rfl, rfl⟩
    · intro c hc
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hc
      obtain ⟨tick, price, size, _⟩ := of_decide_eq_true (List.all_eq_true.mp rows b hb)
      exact bookClear_priced tick price size
    · rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt cash, Nat.mod_eq_of_lt stock]
  · contradiction

/-- No assumption about the committee. Any accepted alternative intent opens two
explicit colliding sponge calls. Alternative note openings likewise give the two
note queries. The separate conservation theorem applies to the exact replay. -/
theorem stealth_ceiling_no_theft_under_dishonest_committee
    {m : Market} (hm : m.Shaped) {a b : StealthCeilingTerms} (ha : a.order.Shaped)
    {tape : List Clear} {height : Nat} {mc gc : List Word} {money goods : Word}
    (ok : Settlement m tape height a.locked (escrow m a).commit mc gc b money goods) :
    (a = b ∧ Balanced a (runStealthCeiling a tape) ∧
     height = a.startBatch.toNat + a.horizonBatches.toNat ∧
     (money.toNat, goods.toNat) = payout a (runStealthCeiling a tape) ∧
     mc = (moneyOutput m a money).commit ∧ gc = (goodsOutput m a goods).commit ∧
     (∀ z : Opened, z.Shaped → z.commit = mc → z = moneyOutput m a money ∨
       TraceCollision [z.query, (moneyOutput m a money).query]) ∧
     (∀ z : Opened, z.Shaped → z.commit = gc → z = goodsOutput m a goods ∨
       TraceCollision [z.query, (goodsOutput m a goods).query])) ∨
    TraceCollision (queries m a ++ queries m b) := by
  rcases escrow_binding hm ha ok.shaped ok.priceTable.symm ok.escrowEq.symm with rfl | bad
  · have balance := (stealth_ceiling_horizon_conserves_and_respects_limit _ tape ok.funded ok.priced).1
    refine .inl ⟨rfl, balance, ok.heightEq, ok.replay, ok.moneyEq, ok.goodsEq, ?_, ?_⟩
    · intro z hz eq
      exact Opened.commit_inj hz ⟨hm.money, ha.moneyOwner, rfl, ha.saltOut⟩ (eq.trans ok.moneyEq)
    · intro z hz eq
      exact Opened.commit_inj hz ⟨hm.goods, ha.goodsOwner, rfl, ha.saltOut⟩ (eq.trans ok.goodsEq)
  · exact .inr bad

/-- Direct composition with the book output as a parameter. A committee
cannot choose a different tape and then recompute a digest of its choice. -/
theorem book_settlement_exact {m : Market} (hm : m.Shaped) {a b : StealthCeilingTerms}
    (ha : a.order.Shaped) (book : List BookRow) {height : Nat} {mc gc : List Word}
    {money goods : Word}
    (ok : Settlement m (book.map bookClear) height a.locked (escrow m a).commit mc gc b money goods) :
    ((money.toNat, goods.toNat) = payout a (runStealthCeiling a (book.map bookClear)) ∧
      mc = (moneyOutput m a money).commit ∧ gc = (goodsOutput m a goods).commit) ∨
    TraceCollision (queries m a ++ queries m b) := by
  rcases stealth_ceiling_no_theft_under_dishonest_committee hm ha ok with exactPay | bad
  · obtain ⟨_, _, _, replay, moneyEq, goodsEq, _, _⟩ := exactPay
    exact .inl ⟨replay, moneyEq, goodsEq⟩
  · exact .inr bad

/-! ## One funded resting note in the private launch book

The active counts of each row come from the locked book after active priority.
The offer checks use cyclic replicas modulo q1. Only a close consumes a note.
The lists below describe just this escrow's contribution to the ledger. -/

structure TrioWord where
  left : Fin 3 → Nat
  right : Fin 3 → Nat

def TrioWord.value (w : TrioWord) : Nat := (w.left 0 + w.left 1 + w.left 2) % q1

def TrioWord.Agrees (w : TrioWord) (x : Nat) : Prop :=
  (∀ i, w.left i < q1 ∧ w.right i = w.left (i + 1)) ∧ w.value = x

structure ActiveEntry where
  sell : Bool
  grainsFilled : Nat
  moneyIn : Nat
  moneyOut : Nat
  goodsIn : Nat
  goodsOut : Nat

def volume (entries : List ActiveEntry) (proj : ActiveEntry → Nat) := (entries.map proj).sum

structure PrivateSlice where
  pre : Nat × Nat
  post : Nat × Nat
  entries : List ActiveEntry
  issued : List (List Word)
  escrowCm : List Word
  batch : Nat
  sell : TrioWord
  tick : TrioWord
  lots : TrioWord
  book : BookRow

def PrivateSlice.clear (r : PrivateSlice) := bookClear r.book

structure SliceCheck (m : Market) (t : StealthCeilingTerms) (s : State) (r : PrivateSlice) : Prop where
  escrowEq : r.escrowCm = (escrow m t).commit
  clock : r.batch = r.book.batch
  side : r.sell.Agrees (if t.order.sell then 1 else 0)
  tick : r.tick.Agrees t.order.limitTick.toNat
  amount : r.lots.Agrees (offered t s)
  threshold : 2 ≤ r.book.minCrowd
  activeBuys : r.book.activeBuy = volume r.entries (fun e => if e.sell then 0 else e.grainsFilled)
  activeSells : r.book.activeSell = volume r.entries (fun e => if e.sell then e.grainsFilled else 0)
  noMint : r.issued = []
  cash : r.pre.1 + volume r.entries ActiveEntry.moneyIn + (payout t s).1 =
    r.post.1 + volume r.entries ActiveEntry.moneyOut + (payout t (step t s r.clear)).1
  goods : r.pre.2 + volume r.entries ActiveEntry.goodsIn + (payout t s).2 =
    r.post.2 + volume r.entries ActiveEntry.goodsOut + (payout t (step t s r.clear)).2
  sells : r.book.passiveSellLots =
    if t.order.sell = true ∧ limitPrice t ≤ r.book.price ∧ 64 ≤ r.book.tick
      then r.lots.value else 0
  buys : r.book.passiveBuyLots =
    if t.order.sell = false ∧ r.book.price ≤ limitPrice t ∧ r.book.tick ≤ 64
      then r.lots.value else 0

def netOpposing (t : StealthCeilingTerms) (b : BookRow) : Nat :=
  if t.order.sell then b.activeBuy - b.activeSell else b.activeSell - b.activeBuy

theorem checked_slice_backed {m : Market} {t : StealthCeilingTerms} {s : State} {r : PrivateSlice}
    (ok : SliceCheck m t s r) :
    filled t s r.clear ≤ netOpposing t r.book := by
  have amount := ok.amount.2
  cases side : t.order.sell
  · by_cases h : r.book.passiveBuyLots = 0
    · simp [filled, rate, PrivateSlice.clear, bookClear, side, h, passiveRate]
    have eq := ok.buys
    split at eq
    · have le := passive_rate_backed r.book (r.book.activeSell - r.book.activeBuy) r.book.passiveBuyLots
      rw [eq, amount] at le
      simp only [filled, rate, PrivateSlice.clear, bookClear, netOpposing, side,
        Bool.false_eq_true, ↓reduceIte, eq, amount]
      split
      · exact le
      · simp
    · exact False.elim (h eq)
  · by_cases h : r.book.passiveSellLots = 0
    · simp [filled, rate, PrivateSlice.clear, bookClear, side, h, passiveRate]
    have eq := ok.sells
    split at eq
    · have le := passive_rate_backed r.book (r.book.activeBuy - r.book.activeSell) r.book.passiveSellLots
      rw [eq, amount] at le
      simp only [filled, rate, PrivateSlice.clear, bookClear, netOpposing, side, ↓reduceIte, eq, amount]
      split
      · exact le
      · simp
    · exact False.elim (h eq)

/-- Only private inventory and proceeds move at a slice. The note journal
is threaded unchanged through the constructors for all intermediate batches. -/
inductive Window (m : Market) (t : StealthCeilingTerms) :
    State → List PrivateSlice → List (List Word) → Prop where
  | done (s : State) : Window m t s [] []
  | more {s : State} {r : PrivateSlice} {rs : List PrivateSlice} {journal : List (List Word)}
      (check : SliceCheck m t s r)
      (tail : Window m t (step t s r.clear) rs journal) :
      Window m t s (r :: rs) (r.issued ++ journal)

def BackedWindow (t : StealthCeilingTerms) : State → List PrivateSlice → Prop
  | _, [] => True
  | s, r :: rs =>
    filled t s r.clear ≤ netOpposing t r.book ∧ BackedWindow t (step t s r.clear) rs

theorem window_no_interim_payout {m : Market} {t : StealthCeilingTerms} {s : State}
    {rs : List PrivateSlice} {journal : List (List Word)} (run : Window m t s rs journal) :
    journal = [] ∧ BackedWindow t s rs := by
  induction run with
  | done => exact ⟨rfl, True.intro⟩
  | more check _ ih => exact ⟨by simp [check.noMint, ih.1], checked_slice_backed check, ih.2⟩

/-- Telescope the two independent batch checks. The private balances on
opposite sides of each interior boundary cancel. Entries are active orders
only. On a buy, include the fee on both sides as a separate payment leg. -/
def totals (rows : List PrivateSlice) (proj : ActiveEntry → Nat) : Nat :=
  (rows.map fun r => volume r.entries proj).sum

def Connected : (Nat × Nat) → List PrivateSlice → (Nat × Nat) → Prop
  | pre, [], post => pre = post
  | pre, r :: rs, post => pre = r.pre ∧ Connected r.post rs post

theorem window_conservation {m : Market} {t : StealthCeilingTerms} {s : State}
    {rs : List PrivateSlice} {journal : List (List Word)} (run : Window m t s rs journal)
    {pre post : Nat × Nat} (chain : Connected pre rs post) :
    let last := (rs.map PrivateSlice.clear).foldl (step t) s
    pre.1 + totals rs ActiveEntry.moneyIn + (payout t s).1 =
      post.1 + totals rs ActiveEntry.moneyOut + (payout t last).1 ∧
    pre.2 + totals rs ActiveEntry.goodsIn + (payout t s).2 =
      post.2 + totals rs ActiveEntry.goodsOut + (payout t last).2 := by
  induction run generalizing pre with
  | done =>
    have same : pre = post := chain
    simp [same, totals]
  | @more s r rs journal check tail ih =>
    obtain ⟨head, rest⟩ := (show pre = r.pre ∧ Connected r.post rs post from chain)
    have next := ih rest
    have cash := check.cash
    have goods := check.goods
    simp only [head, totals, List.map_cons, List.foldl_cons, List.sum_cons] at next ⊢
    constructor <;> omega

theorem close_conserves_both_assets {m : Market} {t : StealthCeilingTerms}
    {rs : List PrivateSlice} {journal : List (List Word)}
    {height : Nat} {mc gc : List Word} {money goods : Word}
    (run : Window m t (initial t) rs journal)
    (ok : Settlement m (rs.map PrivateSlice.clear) height t.locked (escrow m t).commit mc gc t money goods)
    {pre post : Nat × Nat} (chain : Connected pre rs post) :
    journal = [] ∧
    pre.1 + totals rs ActiveEntry.moneyIn + (if t.order.sell then 0 else t.order.escrowAmount.toNat) =
      post.1 + totals rs ActiveEntry.moneyOut + money.toNat ∧
    pre.2 + totals rs ActiveEntry.goodsIn + (if t.order.sell then t.order.escrowAmount.toNat else 0) =
      post.2 + totals rs ActiveEntry.goodsOut + goods.toNat := by
  have h := window_conservation run chain
  dsimp only at h
  have start : payout t (initial t) =
      (if t.order.sell then 0 else t.order.escrowAmount.toNat,
       if t.order.sell then t.order.escrowAmount.toNat else 0) := by
    cases e : t.order.sell <;> simp [payout, initial, e]
  refine ⟨(window_no_interim_payout run).1, ?_⟩
  rw [start, ← show (money.toNat, goods.toNat) =
    payout t ((rs.map PrivateSlice.clear).foldl (step t) (initial t)) from ok.replay] at h
  exact h

/-! ### From private active fills and replicated offers to a connected window

The venue supplies the active entries, tick, price and crowd counts. The three
replicas here are a private witness. This is a cleartext specification, with
no protocol for delivering shares or authenticating the venue's inputs. -/

structure SliceInput where
  batch : Nat
  tick : Nat
  price : Nat
  qualifyingOrders : Nat
  minCrowd : Nat
  entries : List ActiveEntry
  sell : TrioWord
  limit : TrioWord
  lots : TrioWord

def SliceInput.row (i : SliceInput) (t : StealthCeilingTerms) : BookRow :=
  ⟨i.batch, i.tick, i.price, t.locked.size,
    volume i.entries (fun e => if e.sell then 0 else e.grainsFilled),
    volume i.entries (fun e => if e.sell then e.grainsFilled else 0),
    if t.order.sell = false ∧ i.price ≤ limitPrice t ∧ i.tick ≤ 64 then i.lots.value else 0,
    if t.order.sell = true ∧ limitPrice t ≤ i.price ∧ 64 ≤ i.tick then i.lots.value else 0,
    i.qualifyingOrders, i.minCrowd⟩

def TrioWord.check (w : TrioWord) (x : Nat) : Bool :=
  decide ((∀ i, w.left i < q1 ∧ w.right i = w.left (i + 1)) ∧ w.value = x)

private def sideBit (t : StealthCeilingTerms) : Nat := if t.order.sell then 1 else 0

def makeSlice (m : Market) (t : StealthCeilingTerms) (s : State) (pre : Nat × Nat)
    (i : SliceInput) : Option PrivateSlice :=
  let b := i.row t
  let next := payout t (step t s (bookClear b))
  let cash := pre.1 + volume i.entries ActiveEntry.moneyIn + (payout t s).1
  let goods := pre.2 + volume i.entries ActiveEntry.goodsIn + (payout t s).2
  let cashOut := volume i.entries ActiveEntry.moneyOut + next.1
  let goodsOut := volume i.entries ActiveEntry.goodsOut + next.2
  if i.sell.check (sideBit t) = true ∧
      i.limit.check t.order.limitTick.toNat = true ∧ i.lots.check (offered t s) = true ∧
      2 ≤ i.minCrowd ∧ cashOut ≤ cash ∧ goodsOut ≤ goods then
    some ⟨pre, (cash - cashOut, goods - goodsOut), i.entries, [], (escrow m t).commit,
      i.batch, i.sell, i.limit, i.lots, b⟩
  else none

private theorem residual_exact {balance outgoing credit : Nat} (ok : outgoing + credit ≤ balance) :
    balance = balance - (outgoing + credit) + outgoing + credit := by omega

theorem makeSlice_sound {m : Market} {t : StealthCeilingTerms} {s : State}
    {pre : Nat × Nat} {i : SliceInput} {r : PrivateSlice} (ok : makeSlice m t s pre i = some r) :
    SliceCheck m t s r ∧ pre = r.pre := by
  unfold makeSlice at ok
  dsimp only at ok
  split at ok
  · rename_i valid
    obtain ⟨side, tick, lots, threshold, cash, goods⟩ := valid
    simp only [TrioWord.check, decide_eq_true_eq] at side tick lots
    cases ok
    exact ⟨⟨rfl, rfl, side, tick, lots, threshold, rfl, rfl, rfl,
      residual_exact cash, residual_exact goods, rfl, rfl⟩, rfl⟩
  · contradiction

/-- The next row starts with the balances and remaining quantity computed for
the previous one. A failed check rejects the whole window. -/
def makeWindow (m : Market) (t : StealthCeilingTerms) :
    State → Nat × Nat → List SliceInput → Option (List PrivateSlice × Nat × Nat)
  | _, pre, [] => some ([], pre)
  | s, pre, i :: is => do
    let r ← makeSlice m t s pre i
    let (rs, post) ← makeWindow m t (step t s r.clear) r.post is
    return (r :: rs, post)

theorem makeWindow_sound {m : Market} {t : StealthCeilingTerms} {s : State}
    {pre post : Nat × Nat} {inputs : List SliceInput} {rs : List PrivateSlice}
    (ok : makeWindow m t s pre inputs = some (rs, post)) :
    Window m t s rs [] ∧ Connected pre rs post := by
  induction inputs generalizing s pre rs with
  | nil =>
    simp only [makeWindow, Option.some.injEq, Prod.mk.injEq] at ok
    obtain ⟨rfl, rfl⟩ := ok
    exact ⟨.done _, rfl⟩
  | cons i is ih =>
    rw [makeWindow] at ok
    obtain ⟨r, first, more⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨⟨tail, last⟩, rest, result⟩ := Option.bind_eq_some_iff.mp more
    change some (r :: tail, last) = some (rs, post) at result
    cases result
    obtain ⟨check, head⟩ := makeSlice_sound first
    obtain ⟨run, chain⟩ := ih rest
    exact ⟨by simpa only [check.noMint, List.nil_append] using Window.more check run,
      head, chain⟩

/-- Both assets balance at close, with each passive fill backed by net active
flow. Neither a balance equation nor a link between batches is an input. -/
theorem made_window_conserves {m : Market} {t : StealthCeilingTerms} {pre post : Nat × Nat}
    {inputs : List SliceInput} {rs : List PrivateSlice} {height : Nat} {money goods : Word}
    (made : makeWindow m t (initial t) pre inputs = some (rs, post))
    (paid : settleBook t (rs.map PrivateSlice.book) height = some (money, goods)) :
    BackedWindow t (initial t) rs ∧
    pre.1 + totals rs ActiveEntry.moneyIn + (if t.order.sell then 0 else t.order.escrowAmount.toNat) =
      post.1 + totals rs ActiveEntry.moneyOut + money.toNat ∧
    pre.2 + totals rs ActiveEntry.goodsIn + (if t.order.sell then t.order.escrowAmount.toNat else 0) =
      post.2 + totals rs ActiveEntry.goodsOut + goods.toNat := by
  obtain ⟨run, chain⟩ := makeWindow_sound made
  have close := settleBook_sound m paid
  rw [List.map_map] at close
  exact ⟨(window_no_interim_payout run).2, (close_conserves_both_assets run close chain).2⟩

#tooth slice_mint_rejected : ∀ (m : Market) (t : StealthCeilingTerms) (s : State) (r : PrivateSlice)
    (_issued : r.issued ≠ []), ¬ SliceCheck m t s r := by
  intro m t s r issued ok
  exact issued ok.noMint

structure NoteLedger where
  reserved : Option (List Word)
  outputs : List (List Word)

def closeOnce (ledger : NoteLedger) (input mc gc : List Word) : Option NoteLedger :=
  if ledger.reserved = some input then some ⟨none, ledger.outputs ++ [mc, gc]⟩ else none

theorem one_escrow_window {m : Market} (hm : m.Shaped) {a b : StealthCeilingTerms}
    (ha : a.order.Shaped) {rs : List PrivateSlice} {journal : List (List Word)}
    {height : Nat} {mc gc : List Word} {money goods : Word}
    (run : Window m b (initial b) rs journal)
    (ok : Settlement m (rs.map PrivateSlice.clear) height a.locked (escrow m a).commit mc gc b money goods) :
    (journal = [] ∧ BackedWindow a (initial a) rs ∧
      (money.toNat, goods.toNat) = payout a (runStealthCeiling a (rs.map PrivateSlice.clear)) ∧
      mc = (moneyOutput m a money).commit ∧ gc = (goodsOutput m a goods).commit ∧
      closeOnce ⟨some (escrow m a).commit, journal⟩ (escrow m a).commit mc gc = some ⟨none, [mc,gc]⟩ ∧
      (∀ i x y, closeOnce ⟨none, [mc,gc]⟩ i x y = none)) ∨
    TraceCollision (queries m a ++ queries m b) := by
  rcases stealth_ceiling_no_theft_under_dishonest_committee hm ha ok with exactPay | bad
  · obtain ⟨same, _, _, replay, me, ge, _, _⟩ := exactPay
    subst b
    obtain ⟨nil, backed⟩ := window_no_interim_payout run
    exact .inl ⟨nil, backed, replay, me, ge, by simp [closeOnce, nil], by simp [closeOnce]⟩
  · exact .inr bad

/-- Use the original reservation and the venue's independent book, even if a
different opening was submitted. The pair returned by replay is the only pair
issued by the modeled ledger, up to a collision on these particular openings. -/
theorem made_window_closes_once {m : Market} (hm : m.Shaped) {a b : StealthCeilingTerms}
    (ha : a.order.Shaped) {book : List BookRow} {height : Nat} {money goods : Word}
    {inputs : List SliceInput} {pre post : Nat × Nat} {rs : List PrivateSlice}
    (made : makeWindow m b (initial b) pre inputs = some (rs, post))
    (rows : rs.map PrivateSlice.book = book) (locked : b.locked = a.locked)
    (reserved : (escrow m b).commit = (escrow m a).commit)
    (paid : settleBook b book height = some (money, goods)) :
    let mc := (moneyOutput m b money).commit
    let gc := (goodsOutput m b goods).commit
    (BackedWindow a (initial a) rs ∧
      (money.toNat, goods.toNat) = payout a (runStealthCeiling a (book.map bookClear)) ∧
      mc = (moneyOutput m a money).commit ∧ gc = (goodsOutput m a goods).commit ∧
      closeOnce ⟨some (escrow m a).commit, []⟩ (escrow m a).commit mc gc = some ⟨none, [mc, gc]⟩ ∧
      (∀ i x y, closeOnce ⟨none, [mc, gc]⟩ i x y = none)) ∨
    TraceCollision (queries m a ++ queries m b) := by
  have close := settleBook_sound m paid
  rw [← rows, List.map_map, locked, reserved] at close
  rw [← rows, List.map_map]
  rcases one_escrow_window hm ha (makeWindow_sound made).1 close with good | collision
  · exact .inl good.2
  · exact .inr collision

#tooth already_spent_rejected : ∀ (old : List (List Word)) (i x y : List Word),
    closeOnce ⟨none,old⟩ i x y = none := by
  simp [closeOnce]

/-! ## Session admission

The only public words of the witness relation are the old, successor, escrow and order
digests. The ladder, market and authorized time window are verifier parameters.
A separate ledger check must consume the old commitment once. There is no balance or
per-order amount field in the public statement.
-/

structure SessionPublic where
  market : Market
  escrowCm : List Word
  sessionCm : List Word
  nextSessionCm : List Word
  orderCm : List Word

structure Balances where
  money : Nat
  tokens : Nat
  nonce : Nat
  salt : List Word

def Balances.Shaped (b : Balances) : Prop :=
  b.money < 2^62 ∧ b.tokens < 2^62 ∧ b.nonce < 2^64 ∧ b.salt.length = 4

def sessionKey (secret : List Word) :=
  hash32Lo [0x44,0x52,0x47,0x4b,0x45,0x59,0x30,0x31] secret

def sessionTag : List UInt8 := [0x44,0x52,0x47,0x53,0x45,0x53,0x53,0x31]

def sessionWords (secret : List Word) (b : Balances) :=
  sessionKey secret ++ [BitVec.ofNat 64 b.money, BitVec.ofNat 64 b.tokens, BitVec.ofNat 64 b.nonce] ++ b.salt

def sessionCm (secret : List Word) (b : Balances) :=
  hash32Lo sessionTag (sessionWords secret b)

structure PrivateOrder where
  sell : Bool
  tick : Nat
  lots : Nat
  blind : List Word

def active (o : PrivateOrder) (i : Nat) : Bool :=
  if o.sell then decide (o.tick ≤ i) else decide (i ≤ o.tick)

def stepVector (o : PrivateOrder) (i : Fin 128) := if active o i.val then o.lots else 0

def mask64 (o : PrivateOrder) (base : Nat) : Word :=
  BitVec.ofNat 64 (((List.range 64).map fun j => if active o (base+j) then 2^j else 0).sum)

def orderCm (o : PrivateOrder) (cm : List Word) :=
  hash32Lo [0x44,0x52,0x47,0x4f,0x52,0x44,0x30,0x31]
    ([BitVec.ofNat 64 (packOrderQ1 o.sell o.tick o.lots), mask64 o 0, mask64 o 64] ++ o.blind ++ cm)

def collateral (l : PriceLadder) (o : PrivateOrder) :=
  grains * (if o.sell then l.size else l.price o.tick)

def fee (o : PrivateOrder) : Nat := if o.sell then 0 else 5000

def available (o : PrivateOrder) (b : Balances) := if o.sell then b.tokens else b.money

structure SessionWitness where
  funded : OrderTerms
  secret : List Word
  before : Balances
  after : Balances
  order : PrivateOrder
  packed : Nat
  curve : Fin 128 → Nat
  unit : Nat

structure PrivateSessionOrderRelation (l : PriceLadder) (p : SessionPublic)
    (w : SessionWitness) : Prop where
  secretLength : w.secret.length = 4
  beforeRange : w.before.Shaped
  afterRange : w.after.Shaped
  old : p.sessionCm = sessionCm w.secret w.before
  fresh : p.nextSessionCm = sessionCm w.secret w.after
  changed : p.sessionCm ≠ p.nextSessionCm
  advance : w.before.nonce + 1 = w.after.nonce
  tick : w.order.tick < 128
  lots : 1 ≤ w.order.lots ∧ w.order.lots ≤ maxOrderLots
  blind : w.order.blind.length = 4
  opening : w.funded.Shaped
  escrowBound : p.escrowCm = w.funded.escrowNote p.market
  sellBound : w.funded.sell = w.order.sell
  limitBound : w.funded.limitTick.toNat = w.order.tick
  lotsBound : w.funded.lots.toNat = w.order.lots
  blindBound : w.funded.blinding = w.order.blind
  unitBound : w.funded.collateralPerLot.toNat = w.unit
  amountBound : w.funded.escrowAmount.toNat = w.order.lots * w.unit
  orderBound : p.orderCm = orderCm w.order p.escrowCm
  pack : w.packed = packOrderQ1 w.order.sell w.order.tick w.order.lots
  vector : ∀ i : Fin 128, w.curve i = stepVector w.order i
  table : w.unit = collateral l w.order
  unitRange : 0 < w.unit ∧ w.unit + fee w.order < 2^32
  money : w.after.money + (if w.order.sell then 0 else w.order.lots * (w.unit + fee w.order)) =
    w.before.money
  tokens : w.after.tokens + (if w.order.sell then w.order.lots * (w.unit + fee w.order) else 0) =
    w.before.tokens

theorem private_session_order_solvency_and_nonce_monotonicity
    {l : PriceLadder} {p : SessionPublic} {w : SessionWitness}
    (ok : PrivateSessionOrderRelation l p w) :
    w.order.lots * collateral l w.order ≤ available w.order w.before ∧
    available w.order w.after + w.order.lots * (collateral l w.order + fee w.order) =
      available w.order w.before ∧
    w.after.nonce = w.before.nonce + 1 ∧ w.before.nonce < w.after.nonce ∧
    w.after.nonce < 2^64 ∧ w.packed < q1 ∧
    unpackOrderQ1 w.packed = (w.order.sell, w.order.tick, w.order.lots) ∧
    ∀ i : Fin 128, w.curve i = if active w.order i.val then w.order.lots else 0 := by
  have debit : available w.order w.after + w.order.lots * (collateral l w.order + fee w.order) =
      available w.order w.before := by
    cases e : w.order.sell
    · simpa only [available, e, Bool.false_eq_true, ↓reduceIte, ok.table] using ok.money
    · simpa only [available, e, ↓reduceIte, ok.table] using ok.tokens
  refine ⟨?_, debit, ok.advance.symm, ?_, ok.afterRange.2.2.1, ?_, ?_, ok.vector⟩
  · rw [← debit]
    exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.le_add_right _ _)) (Nat.le_add_left _ _)
  · rw [← ok.advance]; omega
  · rw [ok.pack]; exact packOrderQ1_lt_q1 ok.tick ok.lots.2
  · rw [ok.pack]; exact unpackOrderQ1_packOrderQ1 _ ok.tick _

theorem session_debit_funds_escrow {l : PriceLadder} {p : SessionPublic} {w : SessionWitness}
    (ok : PrivateSessionOrderRelation l p w) :
    p.escrowCm = w.funded.escrowNote p.market ∧
    available w.order w.before = available w.order w.after +
      w.funded.escrowAmount.toNat + w.order.lots * fee w.order := by
  have h := (private_session_order_solvency_and_nonce_monotonicity ok).2.1
  rw [← ok.table, Nat.mul_add, ← ok.amountBound, ← Nat.add_assoc] at h
  exact ⟨ok.escrowBound, h.symm⟩

/-! A constructor for the formal admission relation. It starts with a compact
order opening and an old private balance. There is no funded-session circuit
or running admission path claimed here. In particular this does not check
membership or spend the old commitment in a ledger. -/

def sessionOrder (o : OrderTerms) : PrivateOrder :=
  ⟨o.sell, o.limitTick.toNat, o.lots.toNat, o.blinding⟩

def debitSession (b : Balances) (o : PrivateOrder) (unit : Nat) (salt : List Word) : Balances :=
  let charge := o.lots * (unit + fee o)
  ⟨b.money - (if o.sell then 0 else charge), b.tokens - (if o.sell then charge else 0),
   b.nonce + 1, salt⟩

def admitSession (l : PriceLadder) (m : Market) (funded : OrderTerms) (secret salt : List Word)
    (before : Balances) : Option (SessionPublic × SessionWitness) :=
  let o := sessionOrder funded
  let unit := collateral l o
  let after := debitSession before o unit salt
  let escrowCm := funded.escrowNote m
  if CompactDarkOrder.checkOrderShaped funded = true ∧ secret.length = 4 ∧
      before.money < 2^62 ∧ before.tokens < 2^62 ∧ before.salt.length = 4 ∧
      before.nonce + 1 < 2^64 ∧ salt.length = 4 ∧ o.tick < 128 ∧
      1 ≤ o.lots ∧ o.lots ≤ maxOrderLots ∧ 0 < unit ∧ unit + fee o < 2^32 ∧
      funded.collateralPerLot.toNat = unit ∧ funded.escrowAmount.toNat = o.lots * unit ∧
      o.lots * (unit + fee o) ≤ available o before ∧ sessionCm secret before ≠ sessionCm secret after then
    some (⟨m, escrowCm, sessionCm secret before, sessionCm secret after, orderCm o escrowCm⟩,
      ⟨funded, secret, before, after, o, packOrderQ1 o.sell o.tick o.lots, stepVector o, unit⟩)
  else none

theorem admitSession_sound {l : PriceLadder} {m : Market} {funded : OrderTerms}
    {secret salt : List Word} {before : Balances} {p : SessionPublic} {w : SessionWitness}
    (ok : admitSession l m funded secret salt before = some (p, w)) :
    PrivateSessionOrderRelation l p w ∧ p.market = m ∧ w.funded = funded ∧
      w.before = before ∧ w.order = sessionOrder funded := by
  unfold admitSession at ok
  dsimp only at ok
  split at ok
  · rename_i valid
    obtain ⟨shape, key, cash, stock, oldSalt, nonce, newSalt, tick, lo, hi, pos, fits,
      unit, amount, budget, changed⟩ := valid
    have opening := OrderTerms.shaped_of_check shape
    cases ok
    refine ⟨?_, rfl, rfl, rfl, rfl⟩
    refine ⟨key, ⟨cash, stock, by dsimp only; omega, oldSalt⟩,
      ⟨Nat.lt_of_le_of_lt (Nat.sub_le _ _) cash, Nat.lt_of_le_of_lt (Nat.sub_le _ _) stock,
        nonce, newSalt⟩, rfl, rfl, changed, rfl, tick, ⟨lo, hi⟩, opening.blinding, opening,
      rfl, rfl, rfl, rfl, rfl, unit, amount, rfl, rfl, fun _ => rfl, rfl, ⟨pos, fits⟩, ?_, ?_⟩
    all_goals
      apply Nat.sub_add_cancel
      cases side : (sessionOrder funded).sell <;>
        simp only [available, side, Bool.false_eq_true, ↓reduceIte] at budget ⊢ <;>
        first | exact budget | exact Nat.zero_le _
  · contradiction

theorem admitted_session_funds_escrow {l : PriceLadder} {m : Market} {funded : OrderTerms}
    {secret salt : List Word} {before : Balances} {p : SessionPublic} {w : SessionWitness}
    (ok : admitSession l m funded secret salt before = some (p, w)) :
    p.escrowCm = funded.escrowNote m ∧
    available (sessionOrder funded) before = available (sessionOrder funded) w.after +
      funded.escrowAmount.toNat + funded.lots.toNat * fee (sessionOrder funded) ∧
    before.nonce < w.after.nonce ∧ w.after.nonce < 2^64 := by
  obtain ⟨rel, market, order, old, side⟩ := admitSession_sound ok
  obtain ⟨esc, debit⟩ := session_debit_funds_escrow rel
  obtain ⟨_, _, _, advance, bound, _⟩ := private_session_order_solvency_and_nonce_monotonicity rel
  rw [market, order] at esc
  rw [side, old, order] at debit
  rw [old] at advance
  exact ⟨esc, debit, advance, bound⟩

#tooth over_budget_rejected : ∀ (l : PriceLadder) (p : SessionPublic) (w : SessionWitness)
    (_bad : available w.order w.before < w.order.lots * collateral l w.order),
    ¬ PrivateSessionOrderRelation l p w := by
  intro l p w bad ok
  exact Nat.not_le_of_gt bad (private_session_order_solvency_and_nonce_monotonicity ok).1

#tooth nonce_replay_rejected : ∀ (l : PriceLadder) (p : SessionPublic) (w : SessionWitness)
    (_replay : w.after.nonce = w.before.nonce), ¬ PrivateSessionOrderRelation l p w := by
  intro l p w replay ok
  have h := ok.advance
  omega

#tooth horizon_underpayment_rejected : ∀ (m : Market) (tape : List Clear) (height : Nat)
    (l : PriceLadder) (e x y : List Word) (t : StealthCeilingTerms) (money goods : Word)
    (_skim : money.toNat < (payout t (runStealthCeiling t tape)).1 ∨
      goods.toNat < (payout t (runStealthCeiling t tape)).2),
    ¬ Settlement m tape height l e x y t money goods := by
  intro m tape height l e x y t money goods skim ok
  rw [← ok.replay] at skim
  exact skim.elim (Nat.lt_irrefl _) (Nat.lt_irrefl _)

#tooth seven_batches_rejected : ¬ ValidHorizon 7 := by
  unfold ValidHorizon
  omega

#tooth single_probe_rejected : ¬ CrowdGuard (decide (2 ≤ (1 : Nat))) 0 1 := by
  intro h
  have bad : (1 : Nat) = 0 := (h rfl).2
  contradiction

namespace Example

open CompactDarkOrder.Example (buyFull market tag4)

private def terms : StealthCeilingTerms :=
  ⟨buyFull, 1#64, 7#64, 8#64, true, ⟨fun n => 10 + n, 10⟩⟩

private def replicas (n : Nat) : TrioWord :=
  let x := fun j : Fin 3 => if j = 0 then n else 0
  ⟨x, fun j => x (j + 1)⟩

private def crossing (batch : Nat) : SliceInput :=
  ⟨batch, 60, 70, 2, 2, [⟨true, 256, 0, 17920, 2560, 0⟩],
    replicas 0, replicas 70, replicas 1⟩

/-- An active seller fills the resting bid. The next seven rows stand idle.
At 70 instead of 80 per grain, the buyer receives both change and goods. -/
private def horizon : List SliceInput :=
  crossing 7 :: (List.range' 8 7).map fun n =>
    { crossing n with entries := [], lots := replicas 0, qualifyingOrders := 0 }

theorem full_window_pays_change :
    (do
      let (rs, post) ← makeWindow market terms (initial terms) (0, 0) horizon
      let credit ← settleBook terms (rs.map PrivateSlice.book) 15
      return (post, credit)) = some ((0, 0), 2560#64, 2560#64) := by decide

#tooth one_extra_atom_rejected :
    (makeSlice market terms (initial terms) (0, 0)
      { crossing 7 with entries := [⟨true, 256, 0, 17921, 2560, 0⟩] }).isNone := by decide

#tooth repeated_batch_rejected :
    (settleBook terms (List.replicate 8 ((crossing 7).row terms)) 15).isNone := by decide

#tooth bad_replica_rejected :
    (makeSlice market terms (initial terms) (0, 0)
      { crossing 7 with lots := { replicas 1 with right := fun _ => 0 } }).isNone := by decide

/-- At the exact budget (20480 in escrow and 5000 in fees) the buyer gets
a successor. The only other outcome identifies the two colliding calls. -/
theorem exact_budget_admits_or_collision (seed : Nat) :
    let secret := tag4 seed
    let old : Balances := ⟨25480, 10000, 1, tag4 2⟩
    let next : Balances := ⟨0, 10000, 2, tag4 1⟩
    (∃ p w, admitSession terms.locked market buyFull secret (tag4 1) old = some (p, w) ∧
      PrivateSessionOrderRelation terms.locked p w ∧ w.after = next) ∨
    TraceCollision [(sessionTag, sessionWords secret old), (sessionTag, sessionWords secret next)] := by
  intro secret old next
  by_cases same : sessionCm secret old = sessionCm secret next
  · right
    refine TraceCollision.pair (by simp [sessionTag, sessionWords, sessionKey, hash32Lo, old, tag4])
      (by simp [sessionTag, sessionWords, sessionKey, hash32Lo, next, tag4]) ?_ same
    intro eq
    unfold sessionWords at eq
    rw [List.append_assoc, List.append_assoc] at eq
    have different := List.append_cancel_left eq
    exact (by decide : [25480#64, 10000#64, 1#64] ++ tag4 2 ≠
      [0#64, 10000#64, 2#64] ++ tag4 1) different
  · left
    have made : ∃ p w, admitSession terms.locked market buyFull secret (tag4 1) old = some (p, w) ∧
        w.after = next := by
      unfold admitSession
      dsimp only [old]
      rw [ite_eq_left (by
        refine ⟨?_, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, same⟩ <;> decide)]
      exact ⟨_, _, rfl, rfl⟩
    obtain ⟨p, w, ok, after⟩ := made
    exact ⟨p, w, ok, (admitSession_sound ok).1, after⟩

#tooth fee_short_rejected :
    (admitSession terms.locked market buyFull (tag4 0) (tag4 1) ⟨25479, 10000, 1, tag4 2⟩).isNone := by
  decide

end Example

/-! ## A clocked window

The quorum authenticates the slot and the disposition of every locked member.
The clock may skip arbitrarily far ahead. Refusal and failure to open leave the
original note unspent. Accepted active entries give one pair. The separate
reservation stays pending until its fixed due slot, including after a timeout.
The progress statement is conditional on those quorum inputs and an advancing
clock. It makes no claim that a quorum will form. -/

namespace Lifecycle

abbrev Id := List Word

inductive Disposition where
  | absent
  | refused
  | accepted (money goods : Id)

inductive Receipt where
  | unspent
  | pair (money goods : Id)

def receipt : Disposition → Receipt
  | .absent | .refused => .unspent
  | .accepted x y => .pair x y

structure Lock where
  members : List Id
  unique : members.Nodup
  reserved : Id
  separate : reserved ∉ members
  opening : Nat
  due : Nat

structure Quorum where
  atSlot : Nat
  result : Id → Disposition
  timedOut : Bool

def journal (q : Quorum) (ids : List Id) : List (Id × Receipt) :=
  ids.map fun i => (i, receipt (q.result i))

def forKey (i : Id) (entries : List (Id × Receipt)) :=
  entries.filter fun e => decide (e.1 = i)

theorem journal_once (q : Quorum) (ids : List Id) (nd : ids.Nodup) (i : Id) :
    forKey i (journal q ids) =
      if i ∈ ids then [(i, receipt (q.result i))] else [] := by
  induction ids with
  | nil => simp [forKey, journal]
  | cons a xs ih =>
    obtain ⟨fresh, tail⟩ := List.nodup_cons.mp nd
    have recEq := ih tail
    unfold forKey journal at recEq ⊢
    by_cases eq : a = i
    · subst a
      simp [recEq, fresh]
    · simp [eq, Ne.symm eq, recEq]

inductive Phase where
  | locked
  | retired
  | pending (nextSlot : Nat) (active : List (Id × Receipt))
  | settled (nextSlot : Nat) (entries : List (Id × Receipt))

/-- A missing opening can be classified by the quorum at timeout without
requiring a second response from that member. No pending pair pays early. -/
def advance (k : Lock) (q : Quorum) (clock : Nat) (mc gc : Id) : Phase → Option Phase
  | .locked =>
      if q.timedOut then
        if k.opening < q.atSlot then some .retired else none
      else if k.opening ≤ q.atSlot then some (.pending (q.atSlot + 1) (journal q k.members))
      else none
  | .retired =>
      if k.opening < q.atSlot then some (.pending (q.atSlot + 1) (journal q k.members)) else none
  | .pending n entries =>
      if k.due ≤ clock ∧ q.atSlot ≤ clock then
        some (.settled n ((k.reserved, .pair mc gc) :: entries))
      else none
  | .settled _ _ => none

def resolve (k : Lock) (q : Quorum) (clock : Nat) (mc gc : Id) : Option Phase := do
  let outcome ← advance k q clock mc gc .locked
  let pending ← if q.timedOut then advance k q clock mc gc outcome else some outcome
  advance k q clock mc gc pending

/-- A quorum that reports at or after opening, and after opening for a
timeout, suffices. The next opening uses the actual slot of resolution. -/
theorem live_window_ends_once (k : Lock) (q : Quorum) (clock : Nat) (mc gc : Id)
    (live : k.opening ≤ q.atSlot) (timeout : q.timedOut = true → k.opening < q.atSlot)
    (reached : k.due ≤ clock ∧ q.atSlot ≤ clock) :
    ∃ log, resolve k q clock mc gc = some (.settled (q.atSlot + 1) log) ∧
      forKey k.reserved log = [(k.reserved, .pair mc gc)] ∧
      (∀ i ∈ k.members, forKey i log = [(i, receipt (q.result i))]) ∧
      (∀ (q' : Quorum) (later : Nat) (x y : Id),
        advance k q' later x y (.settled (q.atSlot + 1) log) = none) := by
  refine ⟨(k.reserved, .pair mc gc) :: journal q k.members, ?_, ?_, ?_, ?_⟩
  · cases e : q.timedOut with
    | false => simp [resolve, advance, e, live, reached.1, reached.2]
    | true => simp [resolve, advance, e, timeout e, reached.1, reached.2]
  · have rest := journal_once q k.members k.unique k.reserved
    unfold forKey at rest ⊢
    simp [rest, k.separate]
  · intro i hi
    have ne : k.reserved ≠ i := fun eq => k.separate (eq.symm ▸ hi)
    have rest := journal_once q k.members k.unique i
    unfold forKey at rest ⊢
    simp [ne, rest, hi]
  · intros; rfl

/-- A retirement freezes exactly the already checked prefix. The equality
uses the same private balance invariant as a full run. -/
theorem retired_prefix_conserves {m : Market} {t : StealthCeilingTerms} {rs : List PrivateSlice}
    {issued : List (List Word)} (run : Window m t (initial t) rs issued)
    {pre post : Nat × Nat} (chain : Connected pre rs post)
    {money goods : Word} (credit : (money.toNat, goods.toNat) =
      payout t (runStealthCeiling t (rs.map PrivateSlice.clear))) :
    issued = [] ∧
      pre.1 + totals rs ActiveEntry.moneyIn + (payout t (initial t)).1 =
        post.1 + totals rs ActiveEntry.moneyOut + money.toNat ∧
      pre.2 + totals rs ActiveEntry.goodsIn + (payout t (initial t)).2 =
        post.2 + totals rs ActiveEntry.goodsOut + goods.toNat := by
  have h := window_conservation run chain
  dsimp only at h
  unfold runStealthCeiling at credit
  rw [← credit] at h
  exact ⟨(window_no_interim_payout run).1, h⟩

end Lifecycle

end PanZk.Pool.StealthCeilingAndVoleSession

#assert_std_axioms
  PanZk.Pool.StealthCeilingAndVoleSession.bookClear_priced
  PanZk.Pool.StealthCeilingAndVoleSession.funded_of_check
  PanZk.Pool.StealthCeilingAndVoleSession.settleBook_sound
  PanZk.Pool.StealthCeilingAndVoleSession.makeSlice_sound
  PanZk.Pool.StealthCeilingAndVoleSession.makeWindow_sound
  PanZk.Pool.StealthCeilingAndVoleSession.made_window_conserves
  PanZk.Pool.StealthCeilingAndVoleSession.made_window_closes_once
  PanZk.Pool.StealthCeilingAndVoleSession.admitSession_sound
  PanZk.Pool.StealthCeilingAndVoleSession.admitted_session_funds_escrow
  PanZk.Pool.StealthCeilingAndVoleSession.Example.full_window_pays_change
  PanZk.Pool.StealthCeilingAndVoleSession.Example.bad_replica_rejected
  PanZk.Pool.StealthCeilingAndVoleSession.Example.one_extra_atom_rejected
  PanZk.Pool.StealthCeilingAndVoleSession.Example.repeated_batch_rejected
  PanZk.Pool.StealthCeilingAndVoleSession.Example.exact_budget_admits_or_collision
  PanZk.Pool.StealthCeilingAndVoleSession.Example.fee_short_rejected
  PanZk.Pool.StealthCeilingAndVoleSession.Lifecycle.journal_once
  PanZk.Pool.StealthCeilingAndVoleSession.Lifecycle.live_window_ends_once
  PanZk.Pool.StealthCeilingAndVoleSession.Lifecycle.retired_prefix_conserves
  PanZk.Pool.StealthCeilingAndVoleSession.close_conserves_both_assets
  PanZk.Pool.StealthCeilingAndVoleSession.session_debit_funds_escrow
  PanZk.Pool.StealthCeilingAndVoleSession.window_conservation
  PanZk.Pool.StealthCeilingAndVoleSession.slice_mint_rejected
  PanZk.Pool.StealthCeilingAndVoleSession.already_spent_rejected
  PanZk.Pool.StealthCeilingAndVoleSession.one_escrow_window
  PanZk.Pool.StealthCeilingAndVoleSession.checked_slice_backed
  PanZk.Pool.StealthCeilingAndVoleSession.window_no_interim_payout
  PanZk.Pool.StealthCeilingAndVoleSession.passive_rate_backed
  PanZk.Pool.StealthCeilingAndVoleSession.book_settlement_exact
  PanZk.Pool.StealthCeilingAndVoleSession.stealth_ceiling_quiet_batch_zero_impact
  PanZk.Pool.StealthCeilingAndVoleSession.filled_bounds
  PanZk.Pool.StealthCeilingAndVoleSession.stealth_ceiling_horizon_conserves_and_respects_limit
  PanZk.Pool.StealthCeilingAndVoleSession.escrow_binding
  PanZk.Pool.StealthCeilingAndVoleSession.stealth_ceiling_no_theft_under_dishonest_committee
  PanZk.Pool.StealthCeilingAndVoleSession.private_session_order_solvency_and_nonce_monotonicity
  PanZk.Pool.StealthCeilingAndVoleSession.over_budget_rejected
  PanZk.Pool.StealthCeilingAndVoleSession.nonce_replay_rejected
  PanZk.Pool.StealthCeilingAndVoleSession.horizon_underpayment_rejected
  PanZk.Pool.StealthCeilingAndVoleSession.seven_batches_rejected
  PanZk.Pool.StealthCeilingAndVoleSession.single_probe_rejected
