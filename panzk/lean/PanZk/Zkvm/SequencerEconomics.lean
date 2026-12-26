-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.FractalSolanaSquared
import Dsig.Tooth
import Dsig.Tactics.StdAxioms

/-!
# What an action pays, and how much a bonded sequencer may promise

1. **Fees** (`quote`, `shares_add_up`). An action pays, in the asset its payer holds, for the bytes it publishes, the
   bits it commits in the prover, a margin over the two and a tip. The parts go to whoever settles on L1, the prover,
   the bonded seat and the committee, and add up to the fee. What a ledger collected, more than was quoted or less, is shared the same way with the work
   paid first (`split`, `split_adds_up`, `split_work_first`).
2. **Capacity** (`headroom_iff_law`, `book_stays_covered`, `covered_is_deterred`). The value of what a sequencer has
   promised and not settled stays within the audit probability times what a slash burns of its bond
   (`capacity_law_on_burn`). The bond is `$DREGG` and the promises are lamports, so the bond is counted at a price
   less a haircut, and the law holds until the price has fallen by the haircut
   (`tooth_without_a_haircut_a_price_drop_breaks_the_law`).
-/

namespace PanZk.Zkvm.SequencerEconomics

set_option autoImplicit false

open PanZk.Zkvm.FractalSolanaSquared (Bond burnOf bountyOf CapacityLaw capacity_law_on_burn)

/-! ## Fees -/

/-- Lamports a published byte, and millionths of a lamport a committed bit; the margin is in basis points. -/
structure Prices where
  byte : Nat
  bit : Nat
  margin : Nat

structure Usage where
  bytes : Nat
  bits : Nat

/-- Round up. -/
def up (a b : Nat) : Nat := (a + (b - 1)) / b

/-- What a fee pays for. -/
structure Quote where
  data : Nat
  proving : Nat
  margin : Nat
  tip : Nat

def Quote.total (q : Quote) : Nat := q.data + q.proving + q.margin + q.tip

def quote (p : Prices) (u : Usage) (tip : Nat) : Quote :=
  let data := u.bytes * p.byte
  let proving := up (u.bits * p.bit) 1000000
  ⟨data, proving, up ((data + proving) * p.margin) 10000, tip⟩

/-- Who gets it. The seat takes `seatBps` of margin and tip, and the committee the rest. -/
structure Shares where
  settler : Nat
  prover : Nat
  seat : Nat
  committee : Nat

def share (seatBps : Nat) (q : Quote) : Shares :=
  let y := q.margin + q.tip
  ⟨q.data, q.proving, y * seatBps / 10000, y - y * seatBps / 10000⟩

/-- **A fee is shared to the last lamport.** -/
theorem shares_add_up (seatBps : Nat) (h : seatBps ≤ 10000) (q : Quote) :
    (share seatBps q).settler + (share seatBps q).prover + (share seatBps q).seat + (share seatBps q).committee = q.total := by
  have le : (q.margin + q.tip) * seatBps / 10000 ≤ q.margin + q.tip :=
    Nat.div_le_of_le_mul (by rw [Nat.mul_comm 10000]; exact Nat.mul_le_mul_left _ h)
  simp only [share, Quote.total]
  omega

/-- What a fee of `fee` lamports gives each, where the work it pays for is quoted at `q`. Whoever settles is paid for the data first, then the prover, and what is
left is the seat's and the committee's. The fee may be more than the quote or less: a ledger collects what its payers offered. -/
def split (seatBps : Nat) (q : Quote) (fee : Nat) : Shares :=
  let settler := min fee q.data
  let prover := min (fee - settler) q.proving
  let y := fee - settler - prover
  ⟨settler, prover, y * seatBps / 10000, y - y * seatBps / 10000⟩

/-- **Whatever was collected is shared to the last lamport**, enough for the work or not. -/
theorem split_adds_up (seatBps : Nat) (h : seatBps ≤ 10000) (q : Quote) (fee : Nat) :
    (split seatBps q fee).settler + (split seatBps q fee).prover + (split seatBps q fee).seat + (split seatBps q fee).committee = fee := by
  have le : ∀ y : Nat, y * seatBps / 10000 ≤ y := fun y =>
    Nat.div_le_of_le_mul (by rw [Nat.mul_comm 10000]; exact Nat.mul_le_mul_left _ h)
  have := le (fee - min fee q.data - min (fee - min fee q.data) q.proving)
  simp only [split]
  omega

/-- **Nobody is paid for work before those who did it**: the seat and the committee have nothing of a fee that does not cover the data and the proof. -/
theorem split_work_first (seatBps : Nat) (q : Quote) {fee : Nat} (short : fee ≤ q.data + q.proving) :
    (split seatBps q fee).seat = 0 ∧ (split seatBps q fee).committee = 0 := by
  have z : fee - min fee q.data - min (fee - min fee q.data) q.proving = 0 := by omega
  simp only [split, z, Nat.zero_mul, Nat.zero_div, Nat.sub_self, and_self]

/-- A fee that is the quote's own total is shared as the quote is. -/
theorem split_of_total (seatBps : Nat) (q : Quote) : split seatBps q q.total = share seatBps q := by
  have a : min q.total q.data = q.data := by simp only [Quote.total]; omega
  have b : min (q.total - q.data) q.proving = q.proving := by simp only [Quote.total]; omega
  have c : q.total - q.data - q.proving = q.margin + q.tip := by simp only [Quote.total]; omega
  simp only [split, share, a, b, c]

theorem up_mono {a a' : Nat} (b : Nat) (h : a ≤ a') : up a b ≤ up a' b :=
  Nat.div_le_div_right (Nat.add_le_add_right h _)

theorem up_covers (a : Nat) {b : Nat} (hb : 0 < b) : a ≤ up a b * b := by
  have h := Nat.lt_div_mul_add (a := a + (b - 1)) hb
  unfold up; omega

/-- Fewer bytes and fewer bits never cost more. -/
theorem quote_mono (p : Prices) {u u' : Usage} (tip : Nat) (hy : u.bytes ≤ u'.bytes) (hi : u.bits ≤ u'.bits) :
    (quote p u tip).total ≤ (quote p u' tip).total := by
  have d : u.bytes * p.byte ≤ u'.bytes * p.byte := Nat.mul_le_mul_right _ hy
  have b : up (u.bits * p.bit) 1000000 ≤ up (u'.bits * p.bit) 1000000 := up_mono _ (Nat.mul_le_mul_right _ hi)
  have m := up_mono 10000 (Nat.mul_le_mul_right p.margin (Nat.add_le_add d b))
  simp only [quote, Quote.total]
  omega

/-- The settler and the prover are paid at least what the prices say, however the parts round. -/
theorem quote_covers (p : Prices) (u : Usage) (tip : Nat) :
    u.bytes * p.byte ≤ (quote p u tip).data ∧ u.bits * p.bit ≤ (quote p u tip).proving * 1000000 :=
  ⟨Nat.le_refl _, up_covers _ (by decide)⟩

/-- A transfer by two conservation steps commits 32,768 trace bits and a run of the token program's bytecode `2^23`. At a
millionth of a lamport a bit the proving parts are 1 and 9 lamports. -/
#tooth tooth_a_flat_fee_overcharges_a_transfer :
    (quote ⟨0, 1, 0⟩ ⟨0, 32768⟩ 0).total = 1 ∧ (quote ⟨0, 1, 0⟩ ⟨0, 2 ^ 23⟩ 0).total = 9 := by
  decide

/-! ## Capacity -/

/-- Lamports for `10^9` units of `$DREGG`. -/
abbrev Price := Nat

/-- What a slash burns, in lamports, at the price less `haircut` basis points. -/
def worth (b : Bond) (price : Price) (haircut : Nat) : Nat := burnOf b.slashable * (price * (10000 - haircut)) / (10000 * 1000000000)

/-- The value at risk is covered: `VaR ≤ p · worth`, with the audit probability `p` in basis points. -/
abbrev Covered (vaR p : Nat) (b : Bond) (price : Price) (haircut : Nat) : Prop := 10000 * vaR ≤ p * worth b price haircut

/-- What may still be promised. -/
def headroom (vaR p : Nat) (b : Bond) (price : Price) (haircut : Nat) : Nat := p * worth b price haircut / 10000 - vaR

/-- Admission by the headroom is the law on the promises with the new one. -/
theorem headroom_iff_law {vaR p : Nat} {b : Bond} {price haircut : Nat} (h : Covered vaR p b price haircut) (v : Nat) :
    v ≤ headroom vaR p b price haircut ↔ Covered (vaR + v) p b price haircut := by
  have e := Nat.le_div_iff_mul_le (k := 10000) (x := vaR + v) (y := p * worth b price haircut) (by decide)
  have e₀ := Nat.le_div_iff_mul_le (k := 10000) (x := vaR) (y := p * worth b price haircut) (by decide)
  unfold headroom
  constructor
  · intro hv
    have : vaR + v ≤ p * worth b price haircut / 10000 := by omega
    have := e.mp this
    omega
  · intro hv
    have := e.mpr (by omega)
    omega

/-- The sequencer's book: what it promised and has not settled, and its bond. -/
structure Book where
  vaR : Nat
  bond : Bond

inductive Event where
  /-- A pre-confirmation, or a withdrawal a gate lets go on a bond, worth `v` lamports. -/
  | promise (v : Nat)
  /-- `v` lamports of promises settled on L1, or lapsed. -/
  | settled (v : Nat)
  /-- Some of the bond asks to leave. It stays slashable. -/
  | unbond (n : Nat)
  /-- What asked to leave has waited, and leaves. -/
  | release
  | bond (n : Nat)

/-- The book after an event, whether or not it is covered. -/
def after (k : Book) : Event → Book
  | .promise v => { k with vaR := k.vaR + v }
  | .settled v => { k with vaR := k.vaR - v }
  | .unbond n => { k with bond := ⟨k.bond.bonded - n, k.bond.unbonding + min n k.bond.bonded⟩ }
  | .release => { k with bond := ⟨k.bond.bonded, 0⟩ }
  | .bond n => { k with bond := ⟨k.bond.bonded + n, k.bond.unbonding⟩ }

/-- A step of the book, refused where the law would not hold after it. -/
def step (p : Nat) (price : Price) (haircut : Nat) (k : Book) (e : Event) : Book :=
  if Covered (after k e).vaR p (after k e).bond price haircut then after k e else k

/-- **The book stays covered**, whatever is asked of it. -/
theorem book_stays_covered (p : Nat) (price : Price) (haircut : Nat) : ∀ (es : List Event) (k : Book),
    Covered k.vaR p k.bond price haircut →
      Covered (es.foldl (step p price haircut) k).vaR p (es.foldl (step p price haircut) k).bond price haircut
  | [], _, h => h
  | e :: es, k, h => by
    refine book_stays_covered p price haircut es _ ?_
    unfold step
    split
    · assumption
    · exact h

/-- What is lost for good to a slash, in lamports at a price. -/
def burnValue (b : Bond) (price : Price) : Nat := burnOf b.slashable * price / 1000000000

/-- **Covered is deterred**, for as long as the price is above what the haircut allows: a sequencer that breaks promises
of any worth up to its value at risk, and takes the bounty on itself, gains in expectation no more than the audit
probability times what it loses. -/
theorem covered_is_deterred {vaR p gain : Nat} {b : Bond} {price now haircut : Nat} (h : Covered vaR p b price haircut)
    (hp : price * (10000 - haircut) ≤ now * 10000) (hg : gain ≤ vaR) : 10000 * gain ≤ p * burnValue b now := by
  have w : worth b price haircut ≤ burnValue b now := by
    unfold worth burnValue
    have : burnOf b.slashable * now / 1000000000 = burnOf b.slashable * (now * 10000) / (10000 * 1000000000) := by
      rw [← Nat.mul_assoc, Nat.mul_comm _ 10000, Nat.mul_div_mul_left _ _ (by decide)]
    rw [this]
    exact Nat.div_le_div_right (Nat.mul_le_mul_left _ hp)
  exact Nat.le_trans (Nat.mul_le_mul_left 10000 hg) (Nat.le_trans h (Nat.mul_le_mul_left p w))

/-- At a price of one lamport a unit and no haircut the law here is the one of `capacity_law_on_burn`. -/
theorem covered_at_par {vaR p : Nat} {b : Bond} (h : Covered vaR p b 1000000000 0) {recovered : Nat}
    (hr : recovered ≤ bountyOf b.slashable) : CapacityLaw vaR p b recovered := by
  refine capacity_law_on_burn vaR p recovered b ?_ hr
  have e : worth b 1000000000 0 = burnOf b.slashable := by
    unfold worth
    rw [show (1000000000 * (10000 - 0) : Nat) = 10000 * 1000000000 from rfl, Nat.mul_div_cancel _ (by decide)]
  unfold Covered at h
  rw [e] at h
  exact h

/-- **Without a haircut** a book at its limit is broken by any fall of the price: 900 lamports promised against a burn of
900, and the price a tenth lower. With a haircut of a fifth the book never took more than 720. -/
#tooth tooth_without_a_haircut_a_price_drop_breaks_the_law :
    let b : Bond := ⟨1000, 0⟩
    Covered 900 10000 b 1000000000 0 ∧ ¬ (10000 * 900 ≤ 10000 * burnValue b 900000000) ∧
      ¬ Covered 721 10000 b 1000000000 2000 ∧ Covered 720 10000 b 1000000000 2000 ∧
      10000 * 720 ≤ 10000 * burnValue b 800000000 := by
  decide

/-- **A release that is not checked** leaves promises with no bond behind them. -/
#tooth tooth_unchecked_release_uncovers_the_book :
    Covered 900 10000 ⟨0, 1000⟩ 1000000000 0 ∧ ¬ Covered 900 10000 ⟨0, 0⟩ 1000000000 0 ∧
      (step 10000 1000000000 0 ⟨900, ⟨0, 1000⟩⟩ .release).bond.unbonding = 1000 := by
  decide

#assert_std_axioms shares_add_up split_adds_up split_work_first split_of_total up_mono up_covers quote_mono quote_covers headroom_iff_law book_stays_covered
  covered_is_deterred covered_at_par tooth_a_flat_fee_overcharges_a_transfer
  tooth_without_a_haircut_a_price_drop_breaks_the_law tooth_unchecked_release_uncovers_the_book

end PanZk.Zkvm.SequencerEconomics
