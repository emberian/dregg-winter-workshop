-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Pool.CompactDarkOrder

/-!
One fill-or-kill portfolio in a locked batch of SOL markets. A leg uses only the
side, lots and limit of a compact order. Its cash is an internal transfer, never
an independent escrow or a payout. The only trader notes are the initial vector
and the final balances. The batch theorem works with arbitrary peer lists and
one-sided curve borders. Admission, completeness of the lock, membership and
the choice of the uniform clear belong to the caller.
-/
namespace PanZk.Pool.DarkPortfolioRotation

open PanZk.Pool.FlowKeeperSettle (Market Clear Border Opened grains)
open PanZk.Pool.CompactDarkOrder
open PanZk.Pool.SwapClear (Word)
set_option autoImplicit false

abbrev Asset := List Word
def sol : Asset := List.replicate 4 0#64

structure CrossLimit (m : Nat) where
  source : Fin m
  target : Fin m
  numerator : Nat
  denominator : Nat

structure PortfolioIntent (m k : Nat) where
  inputs : Fin k → Opened
  market : Fin m → Market
  leg : Fin m → OrderTerms
  rate : CrossLimit m
  minChange : Nat
  owner : List Word
  salts : Fin 9 → List Word

variable {m k : Nat}

def total (f : Fin m → Nat) := ((List.finRange m).map f).sum

def principal (p : PortfolioIntent m k) (a : Asset) : Nat :=
  total fun i => if (p.inputs i).asset = a then (p.inputs i).amount.toNat else 0

/-- The portfolio may have multiple notes of the same asset. Each asset
has exactly one final balance, including the optional initial SOL balance. -/
structure Admitted (p : PortfolioIntent m k) : Prop where
  width : 2 ≤ m ∧ m ≤ 8
  count : 0 < k ∧ k ≤ 8
  distinct : Function.Injective fun i => (p.market i).goods
  venues : Function.Injective fun i => (p.market i).venue
  common : ∀ i, (p.market i).money = sol ∧ (p.market i).goods ≠ sol
  fits : ∀ a, principal p a < 2^64
  payout : p.owner.length = 4 ∧ (∀ j, (p.salts j).length = 3) ∧ Function.Injective p.salts
  shaped : ∀ j, (p.inputs j).Shaped
  spentOnce : ((List.finRange k).map fun j => (p.inputs j).commit).Nodup
  covered : ∀ j, (p.inputs j).asset = sol ∨ ∃ i, (p.inputs j).asset = (p.market i).goods
  sides : (p.leg p.rate.source).sell = true ∧ (p.leg p.rate.target).sell = false
  lots : ∀ i, 0 < (p.leg i).lots.toNat ∧ (p.leg i).lots.toNat ≤ maxOrderLots

def wanted (p : PortfolioIntent m k) (i : Fin m) := (p.leg i).lots.toNat * grains

def sold (p : PortfolioIntent m k) (f : Fin m → Nat) (i : Fin m) :=
  if (p.leg i).sell then f i else 0

def bought (p : PortfolioIntent m k) (f : Fin m → Nat) (i : Fin m) :=
  if (p.leg i).sell then 0 else f i

def proceeds (p : PortfolioIntent m k) (c : Fin m → Clear) (f : Fin m → Nat) :=
  total fun i => sold p f i * (c i).price.toNat

def cost (p : PortfolioIntent m k) (c : Fin m → Clear) (f : Fin m → Nat) :=
  total fun i => bought p f i * (c i).price.toNat

/-- Compare prices per token atom even when the grain sizes differ. -/
def rateOk (r : CrossLimit m) (c : Fin m → Clear) : Bool :=
  let s := c r.source
  let b := c r.target
  decide (0 < r.denominator ∧
    b.price.toNat * s.size.toNat * r.numerator ≤
    s.price.toNat * b.size.toNat * r.denominator)

def legOk (p : PortfolioIntent m k) (c : Fin m → Clear) (i : Fin m) : Bool :=
  let a := principal p (p.market i).goods
  let give := sold p (wanted p) i * (c i).size.toNat
  let take := bought p (wanted p) i * (c i).size.toNat
  decide (0 < (c i).price.toNat ∧ 0 < (c i).size.toNat ∧
    (p.leg i).fillGrains (c i) .active = wanted p i ∧
    give ≤ a ∧ a + take - give < 2^64)

def CoupledLimitOk (p : PortfolioIntent m k) (clears : Fin m → Clear) : Bool :=
  let available := principal p sol + proceeds p clears (wanted p)
  let due := cost p clears (wanted p)
  rateOk p.rate clears && (List.finRange m).all (legOk p clears) &&
    decide (due + p.minChange ≤ available ∧ available - due < 2^64)

def fill (p : PortfolioIntent m k) (c : Fin m → Clear) : Fin m → Nat :=
  if CoupledLimitOk p c then wanted p else fun _ => 0

def change (p : PortfolioIntent m k) (c : Fin m → Clear) :=
  principal p sol + proceeds p c (fill p c) - cost p c (fill p c)

def goods (p : PortfolioIntent m k) (c : Fin m → Clear) (i : Fin m) :=
  principal p (p.market i).goods + bought p (fill p c) i * (c i).size.toNat -
    sold p (fill p c) i * (c i).size.toNat

private theorem sum_zero : total (m := m) (fun _ => 0) = 0 := by
  unfold total
  induction List.finRange m with
  | nil => rfl
  | cons _ _ ih => simp [ih]

theorem trader_balance (p : PortfolioIntent m k) (c : Fin m → Clear) :
    principal p sol + proceeds p c (fill p c) = cost p c (fill p c) + change p c ∧
    ∀ i, goods p c i + sold p (fill p c) i * (c i).size.toNat =
      principal p (p.market i).goods + bought p (fill p c) i * (c i).size.toNat := by
  cases h : CoupledLimitOk p c with
  | false =>
    simp [fill, h, goods, change, cost, proceeds, sold, bought, sum_zero]
  | true =>
    have ok := h
    simp only [CoupledLimitOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at ok
    simp only [fill, h, ↓reduceIte, goods, change]
    constructor
    · exact (Nat.add_sub_of_le (Nat.le_trans (Nat.le_add_right _ _) ok.2.1)).symm
    · intro i
      have leg := ok.1.2 i (List.mem_finRange i)
      simp only [legOk, decide_eq_true_eq] at leg
      exact Nat.sub_add_cancel (Nat.le_trans leg.2.2.2.1 (Nat.le_add_right _ _))

/-- For the zero-input-SOL case the proceeds pay for all buys plus exactly
one final balance. No independently payable intermediate money leg exists. -/
theorem atomic_cross_venue_all_or_nothing (p : PortfolioIntent m k)
    (c : Fin m → Clear) (adm : Admitted p) :
    (CoupledLimitOk p c = true ∧ rateOk p.rate c = true ∧
      (∀ i, 0 < fill p c i ∧ fill p c i = wanted p i ∧
        fill p c i = (p.leg i).fillGrains (c i) .active) ∧
      principal p sol + proceeds p c (wanted p) = cost p c (wanted p) + change p c ∧
      p.minChange ≤ change p c) ∨
    (CoupledLimitOk p c = false ∧ change p c = principal p sol ∧
      ∀ i, fill p c i = 0 ∧ goods p c i = principal p (p.market i).goods) := by
  cases h : CoupledLimitOk p c with
  | false =>
    right
    simp [fill, h, goods, change, cost, proceeds, sold, bought, sum_zero]
  | true =>
    have ok := h
    simp only [CoupledLimitOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at ok
    have hf : fill p c = wanted p := by simp [fill, h]
    have cash := (trader_balance p c).1
    rw [hf] at cash
    refine Or.inl ⟨rfl, ok.1.1, ?_, cash, ?_⟩
    · intro i
      have leg := ok.1.2 i (List.mem_finRange i)
      simp only [legOk, decide_eq_true_eq] at leg
      rw [hf]
      exact ⟨Nat.mul_pos (adm.lots i).1 (by decide : 0 < grains), rfl, leg.2.2.1.symm⟩
    · have budget := ok.2.1
      omega

theorem zero_input_sol (p : PortfolioIntent m k) (c : Fin m → Clear)
    (zero : principal p sol = 0) :
    proceeds p c (fill p c) = cost p c (fill p c) + change p c := by
  simpa [zero] using (trader_balance p c).1

/-- A single ticket has two possible participation states. Rejected tickets
do not re-enter this window at a different indicative price. -/
def retain (p : PortfolioIntent m k) (c : Fin m → Clear) (active : Bool) : Bool :=
  active && CoupledLimitOk p c

theorem greatest_stable_participation (p : PortfolioIntent m k) (c : Fin m → Clear) :
    retain p c (CoupledLimitOk p c) = CoupledLimitOk p c ∧
    (∀ active, retain p c active = active → active = true → CoupledLimitOk p c = true) := by
  simp [retain]

/-- Standard Pool5 openings, with a zero of the source asset in every
unused slot and in the change slot when all cash crossed internally. -/
def output (p : PortfolioIntent m k) (c : Fin m → Clear) (j : Fin 9) : Opened :=
  let pad := (p.market p.rate.source).goods
  let make := fun a n => Opened.mk a (BitVec.ofNat 64 n) p.owner sol (p.salts j)
  if h : j.val < m then make (p.market ⟨j.val, h⟩).goods (goods p c ⟨j.val, h⟩)
  else if j.val = 8 ∧ 0 < change p c then make sol (change p c)
  else make pad 0

private theorem fits (p : PortfolioIntent m k) (c : Fin m → Clear) (a : Admitted p) :
    change p c < 2^64 ∧ ∀ i, goods p c i < 2^64 := by
  cases h : CoupledLimitOk p c with
  | false =>
    simp only [fill, h, Bool.false_eq_true, ↓reduceIte, goods, change, cost, proceeds,
      sold, bought, ite_self, Nat.zero_mul, sum_zero, Nat.add_zero, Nat.sub_zero]
    exact ⟨a.fits sol, fun i => a.fits (p.market i).goods⟩
  | true =>
    have ok := h
    simp only [CoupledLimitOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at ok
    simp only [goods, change, fill, h, ↓reduceIte]
    refine ⟨ok.2.2, fun i => ?_⟩
    have leg := ok.1.2 i (List.mem_finRange i)
    simp only [legOk, decide_eq_true_eq] at leg
    exact leg.2.2.2.2

theorem uniform_nine_note_outputs (p : PortfolioIntent m k) (c : Fin m → Clear) (a : Admitted p) :
    ((List.finRange 9).map fun j => (output p c j).commit).length = 9 ∧
    (∀ i : Fin m, ∃ j : Fin 9, (output p c j).asset = (p.market i).goods ∧
      (output p c j).amount.toNat = goods p c i) ∧
    (output p c ⟨8, by decide⟩).amount.toNat = change p c ∧
    (change p c = 0 → ∀ j, (output p c j).asset ≠ sol) := by
  have width := a.width.2
  obtain ⟨cash, tokens⟩ := fits p c a
  refine ⟨by simp, ?_, ?_, ?_⟩
  · intro i
    refine ⟨⟨i.val, by omega⟩, ?_⟩
    simp [output, i.isLt, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (tokens i)]
  · have hi : ¬ 8 < m := by omega
    by_cases z : change p c = 0
    · simp [output, hi, z]
    · have pos := Nat.pos_of_ne_zero z
      simp [output, hi, pos, BitVec.toNat_ofNat, Nat.mod_eq_of_lt cash]
  · intro zero j
    by_cases h : j.val < m
    · simpa [output, h] using (a.common ⟨j.val, h⟩).2
    · simpa [output, h, zero] using (a.common p.rate.source).2

/-- Physical reserves only. Virtual launch liquidity does not back payouts. -/
structure CurveBorder where
  cash : Nat
  stock : Nat
  capacity : Border
  used : Border

def cashAfter (b : CurveBorder) (c : Clear) :=
  b.cash + b.used.into.toNat * c.price.toNat - b.used.out.toNat * c.price.toNat

def stockAfter (b : CurveBorder) (c : Clear) :=
  b.stock + b.used.out.toNat * c.size.toNat - b.used.into.toNat * c.size.toNat

/-- One grain equation per venue. Peers pay and receive the actual compact
payouts. The portfolio's internal money never appears as a peer escrow. -/
structure BookOk (p : PortfolioIntent m k) (c : Fin m → Clear) (i : Fin m)
    (es : List BatchEntry) (b : CurveBorder) : Prop where
  each : ∀ e ∈ es, e.terms.spent (c i) e.status ≤ e.terms.escrowAmount.toNat ∧
    e.outMoneyWord.toNat = (e.terms.mintNotes (c i) e.status).1 ∧
    e.outGoodsWord.toNat = (e.terms.mintNotes (c i) e.status).2
  oneSide : b.used.into = 0#64 ∨ b.used.out = 0#64
  cap : b.used.into.toNat ≤ b.capacity.into.toNat ∧ b.used.out.toNat ≤ b.capacity.out.toNat
  solvent : b.used.out.toNat * (c i).price.toNat ≤ b.cash ∧
    b.used.into.toNat * (c i).size.toNat ≤ b.stock
  even : totalBuyGrains (c i) es + bought p (fill p c) i + b.used.out.toNat =
    totalSellGrains (c i) es + sold p (fill p c) i + b.used.into.toNat

private theorem peers_balance (c : Clear) (es : List BatchEntry)
    (ok : ∀ e ∈ es, e.terms.spent c e.status ≤ e.terms.escrowAmount.toNat ∧
      e.outMoneyWord.toNat = (e.terms.mintNotes c e.status).1 ∧
      e.outGoodsWord.toNat = (e.terms.mintNotes c e.status).2) :
    totalMoneyOut es + totalBuyGrains c es * c.price.toNat =
      totalMoneyIn es + totalSellGrains c es * c.price.toNat ∧
    totalGoodsOut es + totalSellGrains c es * c.size.toNat =
      totalGoodsIn es + totalBuyGrains c es * c.size.toNat := by
  induction es with
  | nil => simp [totalMoneyOut, totalMoneyIn, totalGoodsOut, totalGoodsIn, totalBuyGrains, totalSellGrains]
  | cons e es ih =>
    have tail := ih fun x hx => ok x (List.mem_cons_of_mem _ hx)
    obtain ⟨le, hm, hg⟩ := ok e List.mem_cons_self
    have head := OrderTerms.balance le
    simp only [totalMoneyOut, totalMoneyIn, totalGoodsOut, totalGoodsIn,
      totalBuyGrains, totalSellGrains, List.map_cons, List.sum_cons, Nat.add_mul] at tail ⊢
    omega

private theorem sum_even (a b x y : Fin m → Nat) (h : ∀ i, a i + b i = x i + y i) :
    total a + total b = total x + total y := by
  unfold total
  induction List.finRange m with
  | nil => rfl
  | cons i _ ih =>
    have hi := h i
    simp only [List.map_cons, List.sum_cons]
    omega

/-- The single SOL equation sums the peers and all physical vaults.
Each non-SOL asset gets a separate equation at its own grain size. -/
theorem multi_venue_batch_conserves_all_assets
    (p : PortfolioIntent m k) (c : Fin m → Clear) (es : Fin m → List BatchEntry)
    (b : Fin m → CurveBorder) (adm : Admitted p) (ok : ∀ i, BookOk p c i (es i) (b i)) :
    (principal p sol + total (fun i => totalMoneyIn (es i) + (b i).cash) =
      change p c + total (fun i => totalMoneyOut (es i) + cashAfter (b i) (c i))) ∧
    (∀ i, (p.market i).goods ≠ sol ∧
      principal p (p.market i).goods + totalGoodsIn (es i) + (b i).stock =
      goods p c i + totalGoodsOut (es i) + stockAfter (b i) (c i)) := by
  obtain ⟨money, tokens⟩ := trader_balance p c
  constructor
  · have net := sum_even (fun i => totalMoneyOut (es i) + cashAfter (b i) (c i))
        (fun i => sold p (fill p c) i * (c i).price.toNat)
        (fun i => totalMoneyIn (es i) + (b i).cash)
        (fun i => bought p (fill p c) i * (c i).price.toNat) (by
          intro i
          have peers := (peers_balance (c i) (es i) (ok i).each).1
          have even := congrArg (· * (c i).price.toNat) (ok i).even
          have cap := (ok i).solvent.1
          simp only [Nat.add_mul] at even
          unfold cashAfter
          omega)
    unfold proceeds cost at money
    omega
  · intro i
    refine ⟨(adm.common i).2, ?_⟩
    have peers := (peers_balance (c i) (es i) (ok i).each).2
    have even := congrArg (· * (c i).size.toNat) (ok i).even
    have cap := (ok i).solvent.2
    have trader := tokens i
    simp only [Nat.add_mul] at even
    unfold stockAfter
    omega

#tooth no_orphan_sell : ∀ (p : PortfolioIntent m k) (c : Fin m → Clear) (_ : Admitted p),
    ¬ (0 < fill p c p.rate.source ∧ fill p c p.rate.target = 0) := by
  intro p c a bad
  rcases atomic_cross_venue_all_or_nothing p c a with yes | no
  · exact (Nat.ne_of_gt (yes.2.2.1 p.rate.target).1) bad.2
  · exact (Nat.ne_of_gt bad.1) (no.2.2 p.rate.source).1

#tooth no_skim_on_rate_miss : ∀ (p : PortfolioIntent m k) (c : Fin m → Clear) (_ : Admitted p)
    (_ : rateOk p.rate c = false) (i : Fin m),
    ¬ (goods p c i < principal p (p.market i).goods) := by
  intro p c a miss i
  rcases atomic_cross_venue_all_or_nothing p c a with yes | no
  · rw [yes.2.1] at miss
    contradiction
  · rw [(no.2.2 i).2]
    exact Nat.lt_irrefl _

#tooth no_extra_lamport : ∀ (p : PortfolioIntent m k) (c : Fin m → Clear)
    (es : Fin m → List BatchEntry) (b : Fin m → CurveBorder)
    (_ : Admitted p) (_ : ∀ i, BookOk p c i (es i) (b i)),
    ¬ (principal p sol + total (fun i => totalMoneyIn (es i) + (b i).cash) =
      change p c + 1 + total (fun i => totalMoneyOut (es i) + cashAfter (b i) (c i))) := by
  intro p c es b a ok
  have h := (multi_venue_batch_conserves_all_assets p c es b a ok).1
  omega

#assert_std_axioms greatest_stable_participation uniform_nine_note_outputs
  zero_input_sol trader_balance atomic_cross_venue_all_or_nothing
  multi_venue_batch_conserves_all_assets no_orphan_sell no_skim_on_rate_miss no_extra_lamport

end PanZk.Pool.DarkPortfolioRotation
