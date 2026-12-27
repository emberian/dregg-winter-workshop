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

#tooth already_spent_rejected : ∀ (old : List (List Word)) (i x y : List Word),
    closeOnce ⟨none,old⟩ i x y = none := by
  simp [closeOnce]

/-! ## Session admission

The only public words of the witness relation are the old, successor, escrow and order
digests. The ladder, market and authorized time window are verifier parameters.
A fresh ledger check consumes the old commitment once. There is no balance or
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

def sessionCm (secret : List Word) (b : Balances) :=
  hash32Lo [0x44,0x52,0x47,0x53,0x45,0x53,0x53,0x31]
    (sessionKey secret ++
      [BitVec.ofNat 64 b.money, BitVec.ofNat 64 b.tokens, BitVec.ofNat 64 b.nonce] ++ b.salt)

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
