-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Pool.CoReceiptFillSlabEmit
import Dsig.Compiler.SlabLinElim
import Dsig.Tooth

/-!
# Clearing a batch of shielded swap intents at one price

`clearCircuit n` takes up to `n` *intent notes* and makes a *payout note* for each it fills. Both are `DRGPOOL5` notes
(`note5Commit`), so a `Pool5Spend` proof makes the first and spends the second.

**An intent note** holds what its owner gives, and its `appTag` is the digest of the terms (`termsTag`): who is paid, in
which asset, the least it takes and the salt of the payout. `Pool5Spend` takes notes with an `appTag` of zero alone, so
an intent note is good for nothing but this circuit; and whoever clears it can change none of its terms.

**What the circuit says** (`ClearOk`), at one rate for all of one direction and one for all of the other. The two are inverse but where
somebody has to pay for the batch itself: then what lies between them does:

* an intent that is filled is paid `⌊take * rate⌋` in the other asset, and all it gives would be paid at least what its owner takes;
* an intent that is passed over would be paid no more than what its owner takes and `near` units. So nobody is passed over whom
  the rate serves, and the circuit names those it passed over by their commitments, as it names those it filled;
* one intent, the first, may be filled in part, where the rate is within `near` units of its limit. The rest goes back to its owner
  as a note, `back`. There is always such a note, of nothing when nothing is left, so nobody sees whether there was a rest;
* in each asset, what the filled intents gave and what came in is what they were paid, what went out, and a rest below a public bound.

Public are the notes' commitments, the rate, `near` and the four sums that crossed the pool's border. Amounts, directions, owners and
limits are not. `SwapClearBest` has what follows of the batch as a whole: no other fills of it are worth more.

* `clearCircuit_sound`: a satisfying trace has intents with `ClearOk`.
* `clearKey`: the circuit that is proved, without the words that are linear in others; `clearKey_clears` is the same for it.
* `tooth_underpaid_note`, `tooth_limit_violated`, `tooth_passed_over`, `tooth_unbacked_payout`: no trace pays less than the rate, less
  than the limit, passes over an intent that the rate serves, or pays more than came in.
-/

namespace PanZk.Pool.SwapClear

open Dsig.Compiler.SlabCircuit Dsig.Compiler.SlabGadgets Dsig.Compiler.SlabDsl
open PanZk.Pool.PoolSpend (hash32Lo poolDomain SpongeQuery TraceCollision TraceCollision.pair
  TraceCollision.mono)
open PanZk.Pool.Pool5Spend (note5Tag note5Words note5Commit pool5_distinct_note_openings_collision)
open PanZk.Pool.CoReceiptFill (selectMaskVec selectMaskVec_sound assertZeroWhenMaskZeroW assertZeroWhenMaskZeroW_sound
  assertGatedLeW assertGatedLeW_sound turboShake1Block32_eq_hash32Lo)

set_option autoImplicit false

abbrev Word := BitVec 64

/-! ## The statement -/

/-- `"DRGSWAP/1"`. -/
def termsTagBytes : List UInt8 := [0x44, 0x52, 0x47, 0x53, 0x57, 0x41, 0x50, 0x2F, 0x31]

/-- What the owner of an intent asks: the payout note's owner and salt, its asset, and the least amount. -/
def termsTag (owner : List Word) (least : Word) (saltOut want : List Word) : List Word :=
  hash32Lo termsTagBytes (owner ++ [least] ++ saltOut ++ want)

/-- The preimage has 105 bytes: one block. -/
theorem termsTag_bytes (owner saltOut want : List Word) (least : Word) (ho : owner.length = 4) (hs : saltOut.length = 3)
    (hw : want.length = 4) : termsTagBytes.length + 8 * (owner ++ [least] ++ saltOut ++ want).length = 105 := by
  have : termsTagBytes.length = 9 := rfl
  simp only [List.length_append, List.length_singleton]; omega

/-- An intent. `gives` is `false` for asset `A` and `true` for `B`; it is paid in the other. -/
structure Intent where
  gives : Bool
  amount : Word
  owner : List Word
  least : Word
  saltIn : List Word
  saltOut : List Word

/-- Its fields have the lengths of a note's. -/
def Intent.Shaped (i : Intent) : Prop := i.owner.length = 4 ∧ i.saltIn.length = 3 ∧ i.saltOut.length = 3

/-- The two assets. -/
structure Pair where
  a : List Word
  b : List Word

def Pair.pick (p : Pair) (b : Bool) : List Word := if b then p.b else p.a

/-- The commitment of the intent note. -/
def Intent.note (p : Pair) (i : Intent) : List Word :=
  note5Commit (p.pick i.gives) i.amount i.owner (termsTag i.owner i.least i.saltOut (p.pick (!i.gives))) i.saltIn

/-- The commitment of a payout note of `paid`: a standard note of the intent's owner. -/
def Intent.payout (p : Pair) (i : Intent) (paid : Word) : List Word :=
  note5Commit (p.pick (!i.gives)) paid i.owner (List.replicate 4 0#64) i.saltOut

/-- Who gives `a` units of `A` is paid `b` units of `B`, and who gives `d` of `B` is paid `c` of `A`. -/
structure Rate where
  a : Word
  b : Word
  c : Word
  d : Word

/-- What `amount` of one asset comes to in the other: rounded down. -/
def Rate.pays (r : Rate) (gives : Bool) (amount : Nat) : Nat :=
  if gives then amount * r.c.toNat / r.d.toNat else amount * r.b.toNat / r.a.toNat

/-- The commitment of the note of what is left of an intent: its owner's, of the asset it gives. -/
def Intent.back (p : Pair) (i : Intent) (left : Word) : List Word :=
  note5Commit (p.pick i.gives) left i.owner (List.replicate 4 0#64) i.saltIn

/-- The commitments of a slot: its intent note and its payout note. -/
abbrev Slot := List Word × List Word

/-- What stands for no note. -/
abbrev none4 : List Word := List.replicate 4 0#64

/-- What became of a slot: nothing was in it, its intent was passed over, or `take` of it was paid `paid`. -/
inductive Lot where
  | empty
  | passed (i : Intent)
  | filled (i : Intent) (take paid : Word)

/-- What the circuit says of one slot. An empty slot has no notes, and an intent that was passed over no payout. -/
def LotOk (p : Pair) (r : Rate) (near : Nat) (s : Slot) : Lot → Prop
  | .empty => s = (none4, none4)
  | .passed i => i.Shaped ∧ s = (i.note p, none4) ∧ r.pays i.gives i.amount.toNat ≤ i.least.toNat + near
  | .filled i take paid => i.Shaped ∧ s = (i.note p, i.payout p paid) ∧ paid.toNat = r.pays i.gives take.toNat ∧ take.toNat ≤ i.amount.toNat ∧
      i.least.toNat ≤ r.pays i.gives i.amount.toNat ∧ (take = i.amount ∨ r.pays i.gives i.amount.toNat ≤ i.least.toNat + near)

/-- Nothing of its intent is left if it was filled. -/
def Lot.Whole : Lot → Prop
  | .filled i take _ => take = i.amount
  | _ => True

/-- `back` is the note of what is left of the intent of a slot, or a note of nothing. -/
def BackOk (p : Pair) (back : List Word) : Lot → Prop
  | .filled i take _ => ∃ left : Word, take.toNat + left.toNat = i.amount.toNat ∧ back = i.back p left
  | _ => ∃ i : Intent, i.Shaped ∧ back = i.back p 0#64

/-- The filled intents gave this much of an asset. -/
def gave (b : Bool) : List Lot → Nat
  | [] => 0
  | .filled i take _ :: l => (if i.gives = b then take.toNat else 0) + gave b l
  | _ :: l => gave b l

/-- The filled intents were paid this much of an asset. -/
def got (b : Bool) : List Lot → Nat
  | [] => 0
  | .filled i _ paid :: l => (if i.gives = b then 0 else paid.toNat) + got b l
  | _ :: l => got b l

/-- What crossed the border of the notes in one asset, and the bound of the rest. -/
structure Border where
  into : Word
  out : Word
  slack : Word

/-- One asset adds up: the rest is what rounding left. -/
def Border.even (d : Border) (gave got : Nat) : Prop :=
  ∃ rest, rest ≤ d.slack.toNat ∧ gave + d.into.toNat = got + d.out.toNat + rest

/-- `P` of the entries of two lists, one by one. -/
inductive Each {A B : Type} (P : A → B → Prop) : List A → List B → Prop where
  | nil : Each P [] []
  | cons {a : A} {b : B} {l : List A} {m : List B} (h : P a b) (t : Each P l m) : Each P (a :: l) (b :: m)

/-- **What an accepted clearing says.** Only the intent of the first slot may be filled in part. -/
structure ClearOk (p : Pair) (r : Rate) (near : Nat) (da db : Border) (back : List Word) (slots : List Slot) (fs : List Lot) : Prop where
  each : Each (LotOk p r near) slots fs
  whole : ∀ f ∈ fs.tail, f.Whole
  back : ∀ f ∈ fs.head?, BackOk p back f
  evenA : da.even (gave false fs) (got false fs)
  evenB : db.even (gave true fs) (got true fs)
  rate : r.a ≠ 0#64 ∧ r.d ≠ 0#64

/-! ## Division -/

/-- `(q, r) = (⌊x * n / d⌋, (x * n) % d)`, with `r < d`: two products of 128 bits that differ by the remainder. -/
def divModW (x n d : WWord) : SlabM (WWord × WWord) := do
  let q ← allocPrivWord
  let r ← allocPrivWord
  let l₁ ← allocPrivWord
  let h₁ ← allocPrivWord
  let l₂ ← allocPrivWord
  let h₂ ← allocPrivWord
  let c ← allocPrivWord
  let k ← allocPrivWord
  emitMulRow ⟨x.lin, n.lin, l₁.lin, h₁.lin⟩
  emitMulRow ⟨q.lin, d.lin, l₂.lin, h₂.lin⟩
  emitRows
    [ carryRow l₂.lin r.lin SlabLin.zero c.idx
    , SlabAndRow.eqLin ((l₂.lin.xor r.lin).xor ((sl1 c.idx).xor SlabLin.zero)) l₁.lin
    , carryRow h₂.lin SlabLin.zero (sr63 c.idx) k.idx
    , SlabAndRow.eqLin ((h₂.lin.xor SlabLin.zero).xor ((sl1 k.idx).xor (sr63 c.idx))) h₁.lin
    , topBitRow .always k.idx 0#64 ]
  assertLtW r d
  return (q, r)

@[simp] theorem divModW_pubIoRev (x n d : WWord) (s : SlabSt) : ((divModW x n d).run s).2.pubIoRev = s.pubIoRev := by
  simp [divModW]

/-- `q = ⌊x * n / d⌋`, with a remainder below `d`. -/
def divideW (x n d : WWord) : SlabM WWord := do
  let (q, _) ← divModW x n d
  return q

@[simp] theorem divideW_pubIoRev (x n d : WWord) (s : SlabSt) : ((divideW x n d).run s).2.pubIoRev = s.pubIoRev := by
  simp [divideW]

/-- The top bit is one bit. -/
theorem top_bits (c : Word) : ∀ i, 0 < i → (c >>> 63).getLsbD i = false := by
  intro i hi
  rw [BitVec.getLsbD_ushiftRight]
  exact BitVec.getLsbD_of_ge _ _ (by omega)

theorem top_bit (c : Word) : ((c >>> 63).getLsbD 0).toNat = (c >>> 63).toNat := by
  have h : (c >>> 63).toNat < 2 := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; have := c.isLt; omega
  generalize c >>> 63 = d at h ⊢
  rw [BitVec.getLsbD, Nat.testBit_zero]
  by_cases e : d.toNat % 2 = 1
  · rw [decide_eq_true e, Bool.toNat_true]; omega
  · rw [decide_eq_false e, Bool.toNat_false]; omega

theorem divModW_sound (w : Nat → Word) (x n d : WWord) :
    SlabSound w (divModW x n d) (fun qr =>
      (qr.1.val w).toNat = (x.val w).toNat * (n.val w).toNat / (d.val w).toNat ∧
      (qr.2.val w).toNat = (x.val w).toNat * (n.val w).toNat % (d.val w).toNat ∧
      0 < (d.val w).toNat) := by
  unfold divModW
  apply (allocPrivWord_sound w).step; intro q _
  apply (allocPrivWord_sound w).step; intro r _
  apply (allocPrivWord_sound w).step; intro l₁ _
  apply (allocPrivWord_sound w).step; intro h₁ _
  apply (allocPrivWord_sound w).step; intro l₂ _
  apply (allocPrivWord_sound w).step; intro h₂ _
  apply (allocPrivWord_sound w).step; intro c _
  apply (allocPrivWord_sound w).step; intro k _
  apply (emitMulRow_sound w _).step; intro _ m₁
  apply (emitMulRow_sound w _).step; intro _ m₂
  apply (emitRows_sound w _).step; intro _ rows
  apply (assertLtW_sound w r d).step; intro _ lt
  apply SlabSound.pure
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at rows
  obtain ⟨r₁, r₂, r₃, r₄, r₅⟩ := rows
  simp only [SlabMul64Row.Sat, WWord.eval_lin] at m₁ m₂
  have s₁ := carryRow_spec (by rw [eval_zero]; exact zero_bits) r₁
  have s₃ := carryRow_spec (by rw [eval_sr63]; exact top_bits _) r₃
  rw [eqLin_sat_iff] at r₂ r₄
  have t := topBitRow_sound r₅ trivial
  simp only [eval_xor, eval_sl1, eval_sr63, eval_zero, WWord.eval_lin] at r₂ r₄ s₁ s₃
  rw [r₂] at s₁
  rw [r₄, t, top_bit] at s₃
  simp only [show ((0#64).getLsbD 0).toNat = 0 from rfl, show (0#64).toNat = 0 from rfl, Nat.add_zero] at s₁ s₃
  obtain ⟨a₁, a₂⟩ := s₁
  obtain ⟨b₁, b₂⟩ := s₃
  have := (l₁.val w).isLt
  have := (l₂.val w).isLt
  have := (r.val w).isLt
  have := (h₂.val w).isLt
  have hc : 2 ^ 64 * (w c.idx >>> 63).toNat + (l₁.val w).toNat = (l₂.val w).toNat + (r.val w).toNat := by
    rw [a₁, a₂]; split <;> omega
  have hh : (h₁.val w).toNat = (h₂.val w).toNat + (w c.idx >>> 63).toNat := by
    split at b₁
    · cases b₁
    · omega
  have heq : (x.val w).toNat * (n.val w).toNat = (r.val w).toNat + (q.val w).toNat * (d.val w).toNat := by
    rw [m₁, m₂, hh, Nat.mul_add]; omega
  dsimp only
  refine ⟨(Nat.div_eq_of_lt_le ?_ ?_).symm, ?_, by omega⟩
  · omega
  · rw [Nat.succ_mul]; omega
  · rw [heq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt lt]

theorem divideW_sound (w : Nat → Word) (x n d : WWord) :
    SlabSound w (divideW x n d) (fun q => (q.val w).toNat = (x.val w).toNat * (n.val w).toNat / (d.val w).toNat ∧
      0 < (d.val w).toNat) := by
  unfold divideW
  apply (divModW_sound w x n d).step; intro qr hqr
  exact SlabSound.pure w qr.1 ⟨hqr.1, hqr.2.2⟩

/-! ## The circuit -/

structure PubWires where
  assetA : WVec 4
  assetB : WVec 4
  rateA : WWord
  rateB : WWord
  rateC : WWord
  rateD : WWord
  intoA : WWord
  outA : WWord
  slackA : WWord
  intoB : WWord
  outB : WWord
  slackB : WWord
  near : WWord
  back : WVec 4

def PubWires.words (p : PubWires) (w : Nat → Word) : List Word :=
  p.assetA.vals w ++ p.assetB.vals w ++ [p.rateA.val w, p.rateB.val w, p.rateC.val w, p.rateD.val w, p.intoA.val w, p.outA.val w, p.slackA.val w, p.intoB.val w,
    p.outB.val w, p.slackB.val w, p.near.val w] ++ p.back.vals w

def PubWires.pair (p : PubWires) (w : Nat → Word) : Pair := ⟨p.assetA.vals w, p.assetB.vals w⟩
def PubWires.rate (p : PubWires) (w : Nat → Word) : Rate := ⟨p.rateA.val w, p.rateB.val w, p.rateC.val w, p.rateD.val w⟩

def allocPub : SlabM PubWires := do
  let assetA ← allocPubVec 4
  let assetB ← allocPubVec 4
  let rateA ← allocPubWord
  let rateB ← allocPubWord
  let rateC ← allocPubWord
  let rateD ← allocPubWord
  let intoA ← allocPubWord
  let outA ← allocPubWord
  let slackA ← allocPubWord
  let intoB ← allocPubWord
  let outB ← allocPubWord
  let slackB ← allocPubWord
  let near ← allocPubWord
  let back ← allocPubVec 4
  return { assetA, assetB, rateA, rateB, rateC, rateD, intoA, outA, slackA, intoB, outB, slackB, near, back }

abbrev SlotWires := WVec 4 × WVec 4

def slotWords (w : Nat → Word) (l : List SlotWires) : List Word := l.flatMap fun s => s.1.vals w ++ s.2.vals w

def slotVals (w : Nat → Word) (l : List SlotWires) : List Slot := l.map fun s => (s.1.vals w, s.2.vals w)

def allocSlots : Nat → SlabM (List SlotWires)
  | 0 => pure []
  | n + 1 => do
    let i ← allocPubVec 4
    let o ← allocPubVec 4
    let l ← allocSlots n
    return (i, o) :: l

/-- Running sums: gave `A`, gave `B`, got `A`, got `B`. -/
structure Sums where
  gaveA : WWord
  gaveB : WWord
  gotA : WWord
  gotB : WWord

/-- A slot's intent, and what all of it comes to at the rate. `fill`: it is filled. -/
structure Asks where
  live : WWord
  side : WWord
  fill : WWord
  amount : WWord
  least : WWord
  /-- Its limit and what the rate may be off it when some of it is not filled. -/
  most : WWord
  owner : WVec 4
  saltIn : WVec 3
  saltOut : WVec 3
  num : WWord
  den : WWord
  worth : WWord

/-- An intent, its price, and that it is not filled below its limit. -/
def asksM (p : PubWires) : SlabM Asks := do
  let live ← allocPrivWord
  let side ← allocPrivWord
  let fill ← allocPrivWord
  let amount ← allocPrivWord
  let least ← allocPrivWord
  let owner ← allocPrivVec 4
  let saltIn ← allocPrivVec 3
  let saltOut ← allocPrivVec 3
  assertBoolW live
  assertBoolW side
  assertBoolW fill
  assertZeroWhenMaskZeroW live amount
  assertZeroWhenMaskZeroW live fill
  -- The price: what one unit given comes to.
  let num ← selectMaskW side p.rateC p.rateB
  let den ← selectMaskW side p.rateD p.rateA
  let worth ← divideW amount num den
  assertGatedLeW fill least worth
  let most ← addNoOverflowW least p.near
  return { live, side, fill, amount, least, most, owner, saltIn, saltOut, num, den, worth }

/-- The notes of a slot of which `take` is paid `paid` when it is filled, and the sums with it. `zero` is a zero word and `none4` four of them. -/
def lotM (p : PubWires) (zero : WWord) (none4 : WVec 4) (s : SlotWires) (t : Sums) (a : Asks) (take paid : WWord) : SlabM Sums := do
  let give ← selectMaskVec a.side p.assetB p.assetA
  let want ← selectMaskVec a.side p.assetA p.assetB
  let tag ← turboShake1BlockW termsTagBytes (a.owner ++w WVec.ofSingle a.least ++w a.saltOut ++w want) poolDomain
  let cmIn ← turboShake1BlockW note5Tag (give ++w WVec.ofSingle a.amount ++w a.owner ++w tag ++w a.saltIn) poolDomain
  let cmOut ← turboShake1BlockW note5Tag (want ++w WVec.ofSingle paid ++w a.owner ++w none4 ++w a.saltOut) poolDomain
  assertGatedEqVec a.live s.1 cmIn
  assertGatedEqVec a.fill s.2 cmOut
  assertZeroWhenMaskZeroVec a.live s.1
  assertZeroWhenMaskZeroVec a.fill s.2
  -- The sums.
  let gives ← selectMaskW a.fill take zero
  let gets ← selectMaskW a.fill paid zero
  let ga ← selectMaskW a.side zero gives
  let gb ← selectMaskW a.side gives zero
  let ta ← selectMaskW a.side gets zero
  let tb ← selectMaskW a.side zero gets
  let gaveA ← addNoOverflowW t.gaveA ga
  let gaveB ← addNoOverflowW t.gaveB gb
  let gotA ← addNoOverflowW t.gotA ta
  let gotB ← addNoOverflowW t.gotB tb
  return { gaveA, gaveB, gotA, gotB }

/-- One slot: its intent is filled whole, or passed over at a rate that is not past its limit. -/
def slotM (p : PubWires) (zero : WWord) (none4 : WVec 4) (s : SlotWires) (t : Sums) : SlabM Sums := do
  let a ← asksM p
  let passed ← allocPrivWord
  emitRow (SlabAndRow.eqLin passed.lin (a.live.lin.xor a.fill.lin))
  assertGatedLeW passed a.worth a.most
  lotM p zero none4 s t a a.amount a.worth

/-- The first slot: `left` of its intent goes back to its owner. -/
def headM (p : PubWires) (zero : WWord) (none4 : WVec 4) (s : SlotWires) (t : Sums) : SlabM Sums := do
  let a ← asksM p
  let take ← allocPrivWord
  let left ← allocPrivWord
  let part ← allocPrivWord
  let passed ← allocPrivWord
  assertAddNoOverflowW take left a.amount
  assertBoolW part
  emitRow (SlabAndRow.eqLin passed.lin (a.live.lin.xor a.fill.lin))
  -- Nothing is left of what is not filled; and where something is not filled the rate is at the limit.
  assertZeroWhenMaskZeroW a.fill left
  assertZeroWhenMaskZeroW part left
  assertZeroWhenMaskZeroW part passed
  assertGatedLeW part a.worth a.most
  let paid ← divideW take a.num a.den
  let give ← selectMaskVec a.side p.assetB p.assetA
  let cmBack ← turboShake1BlockW note5Tag (give ++w WVec.ofSingle left ++w a.owner ++w none4 ++w a.saltIn) poolDomain
  assertEqVec p.back cmBack
  lotM p zero none4 s t a take paid

def slotsM (p : PubWires) (zero : WWord) (none4 : WVec 4) : List SlotWires → Sums → SlabM Sums
  | [], t => pure t
  | s :: l, t => do
    let t' ← slotM p zero none4 s t
    slotsM p zero none4 l t'

def allM (p : PubWires) (zero : WWord) (none4 : WVec 4) : List SlotWires → Sums → SlabM Sums
  | [], t => pure t
  | s :: l, t => do
    let t' ← headM p zero none4 s t
    slotsM p zero none4 l t'

/-- `gave + into = got + out + rest`, `rest ≤ slack`. -/
def evenM (gave into got out slack : WWord) : SlabM Unit := do
  let l ← addNoOverflowW gave into
  let r ← addNoOverflowW got out
  let rest ← allocPrivWord
  assertAddNoOverflowW r rest l
  assertLeW rest slack

def bodyM (p : PubWires) (slots : List SlotWires) : SlabM Unit := do
  let zero ← allocPrivWord
  assertEqConstW zero 0#64
  let none4 ← allocPrivVec 4
  assertZeroVec none4
  assertNonZeroW p.rateA
  assertNonZeroW p.rateD
  let t ← allM p zero none4 slots ⟨zero, zero, zero, zero⟩
  evenM t.gaveA p.intoA t.gotA p.outA p.slackA
  evenM t.gaveB p.intoB t.gotB p.outB p.slackB

def clearM (n : Nat) : SlabM (PubWires × List SlotWires) := do
  let p ← allocPub
  let slots ← allocSlots n
  bodyM p slots
  return (p, slots)

/-- The clearing of up to `n` intents. -/
def clearCircuit (n : Nat) : SlabCircuit := SlabM.build (clearM n)

/-! ## Soundness -/

@[simp] theorem asksM_pub (p : PubWires) (st : SlabSt) : ((asksM p).run st).2.pubIoRev = st.pubIoRev := by
  simp [asksM]

@[simp] theorem lotM_pub (p : PubWires) (zero : WWord) (none4 : WVec 4) (s : SlotWires) (t : Sums) (a : Asks) (take paid : WWord) (st : SlabSt) :
    ((lotM p zero none4 s t a take paid).run st).2.pubIoRev = st.pubIoRev := by
  simp [lotM]

theorem slotM_pub (p : PubWires) (zero : WWord) (none4 : WVec 4) (s : SlotWires) (t : Sums) (st : SlabSt) :
    ((slotM p zero none4 s t).run st).2.pubIoRev = st.pubIoRev := by
  simp [slotM]

theorem headM_pub (p : PubWires) (zero : WWord) (none4 : WVec 4) (s : SlotWires) (t : Sums) (st : SlabSt) :
    ((headM p zero none4 s t).run st).2.pubIoRev = st.pubIoRev := by
  simp [headM]

theorem slotsM_pub (p : PubWires) (zero : WWord) (none4 : WVec 4) : ∀ (l : List SlotWires) (t : Sums) (st : SlabSt),
    ((slotsM p zero none4 l t).run st).2.pubIoRev = st.pubIoRev
  | [], _, _ => rfl
  | s :: l, t, st => by simp only [slotsM, SlabM.run_bind, slotsM_pub p zero none4 l, slotM_pub]

theorem allM_pub (p : PubWires) (zero : WWord) (none4 : WVec 4) (l : List SlotWires) (t : Sums) (st : SlabSt) :
    ((allM p zero none4 l t).run st).2.pubIoRev = st.pubIoRev := by
  cases l with
  | nil => rfl
  | cons s l => simp only [allM, SlabM.run_bind, slotsM_pub, headM_pub]

theorem bodyM_pub (p : PubWires) (slots : List SlotWires) (st : SlabSt) : ((bodyM p slots).run st).2.pubIoRev = st.pubIoRev := by
  simp [bodyM, evenM, allM_pub]

theorem allocPub_sound (w : Nat → Word) : SlabSoundPub w allocPub (fun p => p.words w) (fun _ => True) where
  pub_map s := by simp [allocPub, allocPubVec, allocPubWord, PubWires.words, WWord.val, List.append_assoc]
  sound := ⟨fun _ _ => trivial⟩

theorem allocSlots_pub (w : Nat → Word) : ∀ (n : Nat) (s : SlabSt),
    (((allocSlots n).run s).2.pubIoRev.reverse).map w = (s.pubIoRev.reverse).map w ++ slotWords w ((allocSlots n).run s).1
  | 0, s => by simp [allocSlots, slotWords]
  | n + 1, s => by
    simp only [allocSlots, SlabM.run_bind, SlabM.run_pure]
    rw [allocSlots_pub w n, (allocPubVec_pubSound w 4).pub_map, (allocPubVec_pubSound w 4).pub_map]
    simp [slotWords, List.append_assoc]

theorem allocSlots_length : ∀ (n : Nat) (s : SlabSt), ((allocSlots n).run s).1.length = n
  | 0, _ => rfl
  | n + 1, s => by simp [allocSlots, allocSlots_length n]

/-- The sums' values. -/
structure Sums.Are (t : Sums) (w : Nat → Word) (a b c d : Nat) : Prop where
  gaveA : (t.gaveA.val w).toNat = a
  gaveB : (t.gaveB.val w).toNat = b
  gotA : (t.gotA.val w).toNat = c
  gotB : (t.gotB.val w).toNat = d

/-- An intent of a slot, as its words have it. -/
def Asks.intent (a : Asks) (w : Nat → Word) (g : Bool) : Intent :=
  ⟨g, a.amount.val w, a.owner.vals w, a.least.val w, a.saltIn.vals w, a.saltOut.vals w⟩

theorem Asks.intent_shaped (a : Asks) (w : Nat → Word) (g : Bool) : (a.intent w g).Shaped :=
  ⟨a.owner.vals_length w, a.saltIn.vals_length w, a.saltOut.vals_length w⟩

/-- What `asksM` leaves: which side the intent is of (`g`), and its price. -/
structure Asks.Ok (a : Asks) (w : Nat → Word) (p : PubWires) (g : Bool) : Prop where
  side : a.side.val w = if g then BitVec.allOnes 64 else 0#64
  fill : a.fill.val w = 0#64 ∨ a.fill.val w = BitVec.allOnes 64
  live : a.live.val w = 0#64 ∨ a.live.val w = BitVec.allOnes 64
  nothing : a.live.val w = 0#64 → a.fill.val w = 0#64
  num : (a.num.val w) = if g then p.rateC.val w else p.rateB.val w
  den : (a.den.val w) = if g then p.rateD.val w else p.rateA.val w
  worth : (a.worth.val w).toNat = (p.rate w).pays g (a.amount.val w).toNat
  least : a.fill.val w = BitVec.allOnes 64 → (a.least.val w).toNat ≤ (a.worth.val w).toNat
  most : (a.most.val w).toNat = (a.least.val w).toNat + (p.near.val w).toNat

theorem pays_of {w : Nat → Word} {p : PubWires} {g : Bool} {num den : Word} {q n : Nat} (hn : num = if g then p.rateC.val w else p.rateB.val w)
    (hd : den = if g then p.rateD.val w else p.rateA.val w) (h : q = n * num.toNat / den.toNat) : q = (p.rate w).pays g n := by
  subst hn hd h; cases g <;> rfl

theorem asksM_sound (w : Nat → Word) (p : PubWires) : SlabSound w (asksM p) (fun a => ∃ g, a.Ok w p g) := by
  unfold asksM
  apply (allocPrivWord_sound w).step; intro live _
  apply (allocPrivWord_sound w).step; intro side _
  apply (allocPrivWord_sound w).step; intro fill _
  apply (allocPrivWord_sound w).step; intro amount _
  apply (allocPrivWord_sound w).step; intro least _
  apply (allocPrivVec_sound w 4).step; intro owner _
  apply (allocPrivVec_sound w 3).step; intro saltIn _
  apply (allocPrivVec_sound w 3).step; intro saltOut _
  apply (assertBoolW_sound w live).step; intro _ hl
  apply (assertBoolW_sound w side).step; intro _ hs
  apply (assertBoolW_sound w fill).step; intro _ hf
  apply (assertZeroWhenMaskZeroW_sound w live amount).step; intro _ _
  apply (assertZeroWhenMaskZeroW_sound w live fill).step; intro _ hlf
  apply (selectMaskW_sound w side p.rateC p.rateB).step; intro num ⟨_, n₁, n₀⟩
  apply (selectMaskW_sound w side p.rateD p.rateA).step; intro den ⟨_, d₁, d₀⟩
  apply (divideW_sound w amount num den).step; intro worth ⟨hp, _⟩
  apply (assertGatedLeW_sound w fill least worth).step; intro _ hle
  apply (addNoOverflowW_sound w least p.near).step; intro most hm
  apply SlabSound.pure
  rcases hs with h | h
  · have hn : num.val w = if false then p.rateC.val w else p.rateB.val w := n₀ h
    have hd : den.val w = if false then p.rateD.val w else p.rateA.val w := d₀ h
    exact ⟨false, h, hf, hl, hlf, hn, hd, pays_of hn hd hp, hle, hm.symm⟩
  · have hn : num.val w = if true then p.rateC.val w else p.rateB.val w := n₁ h
    have hd : den.val w = if true then p.rateD.val w else p.rateA.val w := d₁ h
    exact ⟨true, h, hf, hl, hlf, hn, hd, pays_of hn hd hp, hle, hm.symm⟩

/-- What a slot is, by its two masks. -/
def Asks.lot (a : Asks) (w : Nat → Word) (g : Bool) (take paid : Word) : Lot :=
  if a.fill.val w = 0#64 then if a.live.val w = 0#64 then .empty else .passed (a.intent w g) else .filled (a.intent w g) take paid

/-- **A slot's notes and sums**: `take` of its intent is paid `paid`. The three last conditions are its caller's. -/
theorem lotM_sound (w : Nat → Word) (p : PubWires) (zero : WWord) (none4 : WVec 4) (s : SlotWires) (t : Sums)
    (hz : zero.val w = 0#64) (hn : none4.vals w = List.replicate 4 0#64) {x y c d : Nat} (ht : t.Are w x y c d) {a : Asks} {g : Bool}
    (ok : a.Ok w p g) {take paid : WWord} (hp : (paid.val w).toNat = (p.rate w).pays g (take.val w).toNat)
    (hk : (take.val w).toNat ≤ (a.amount.val w).toNat)
    (open_ : a.fill.val w = 0#64 ∧ a.live.val w ≠ 0#64 ∨ take.val w ≠ a.amount.val w → (a.worth.val w).toNat ≤ (a.most.val w).toNat) :
    SlabSound w (lotM p zero none4 s t a take paid) (fun t' =>
      LotOk (p.pair w) (p.rate w) (p.near.val w).toNat (s.1.vals w, s.2.vals w) (a.lot w g (take.val w) (paid.val w)) ∧
      t'.Are w (x + gave false [a.lot w g (take.val w) (paid.val w)]) (y + gave true [a.lot w g (take.val w) (paid.val w)])
        (c + got false [a.lot w g (take.val w) (paid.val w)]) (d + got true [a.lot w g (take.val w) (paid.val w)])) := by
  unfold lotM
  apply (selectMaskVec_sound w a.side p.assetB p.assetA).step; intro give ⟨g₁, g₀⟩
  apply (selectMaskVec_sound w a.side p.assetA p.assetB).step; intro want ⟨w₁, w₀⟩
  apply (turboShake1BlockW_sound w termsTagBytes _ poolDomain).step; intro tag htag
  apply (turboShake1BlockW_sound w note5Tag _ poolDomain).step; intro cmIn hin
  apply (turboShake1BlockW_sound w note5Tag _ poolDomain).step; intro cmOut hout
  apply (assertGatedEqVec_sound w a.live s.1 cmIn).step; intro _ ein
  apply (assertGatedEqVec_sound w a.fill s.2 cmOut).step; intro _ eout
  apply (assertZeroWhenMaskZeroVec_sound w a.live s.1).step; intro _ zin
  apply (assertZeroWhenMaskZeroVec_sound w a.fill s.2).step; intro _ zout
  apply (selectMaskW_sound w a.fill take zero).step; intro gives ⟨_, gs₁, gs₀⟩
  apply (selectMaskW_sound w a.fill paid zero).step; intro gets ⟨_, gt₁, gt₀⟩
  apply (selectMaskW_sound w a.side zero gives).step; intro ga ⟨_, ga₁, ga₀⟩
  apply (selectMaskW_sound w a.side gives zero).step; intro gb ⟨_, gb₁, gb₀⟩
  apply (selectMaskW_sound w a.side gets zero).step; intro ta ⟨_, ta₁, ta₀⟩
  apply (selectMaskW_sound w a.side zero gets).step; intro tb ⟨_, tb₁, tb₀⟩
  apply (addNoOverflowW_sound w t.gaveA ga).step; intro x₁ s₁
  apply (addNoOverflowW_sound w t.gaveB gb).step; intro x₂ s₂
  apply (addNoOverflowW_sound w t.gotA ta).step; intro x₃ s₃
  apply (addNoOverflowW_sound w t.gotB tb).step; intro x₄ s₄
  apply SlabSound.pure
  obtain ⟨q₁, q₂, q₃, q₄⟩ := ht
  simp only [WVec.vals_append, WVec.vals_ofSingle, turboShake1Block32_eq_hash32Lo] at htag hin hout
  rw [hn] at hout
  have z : (0#64).toNat = 0 := rfl
  have one : BitVec.allOnes 64 ≠ 0#64 := by decide
  -- The note, whatever becomes of it.
  have note : a.live.val w = BitVec.allOnes 64 → s.1.vals w = (a.intent w g).note (p.pair w) := fun l => by
    rw [ein l, hin, htag]
    have side := ok.side
    cases g with
    | false => rw [g₀ side, w₀ side]; simp only [Intent.note, Pair.pick, PubWires.pair, Asks.intent, termsTag, note5Commit, note5Words, List.append_assoc,
        Bool.not_false, ite_true, Bool.false_eq_true, ite_false]
    | true => rw [g₁ side, w₁ side]; simp only [Intent.note, Pair.pick, PubWires.pair, Asks.intent, termsTag, note5Commit, note5Words, List.append_assoc,
        Bool.not_true, ite_true, Bool.false_eq_true, ite_false]
  rcases ok.fill with f₀ | f₁
  · -- Nothing is given and nothing paid.
    have sums : x₁.val w = t.gaveA.val w ∧ x₂.val w = t.gaveB.val w ∧ x₃.val w = t.gotA.val w ∧ x₄.val w = t.gotB.val w := by
      have e₁ := (gs₀ f₀).trans hz
      have e₂ := (gt₀ f₀).trans hz
      have side := ok.side
      cases g with
      | false =>
        rw [ga₀ side, e₁, z] at s₁; rw [gb₀ side, hz, z] at s₂; rw [ta₀ side, hz, z] at s₃; rw [tb₀ side, e₂, z] at s₄
        exact ⟨BitVec.eq_of_toNat_eq (by omega), BitVec.eq_of_toNat_eq (by omega), BitVec.eq_of_toNat_eq (by omega), BitVec.eq_of_toNat_eq (by omega)⟩
      | true =>
        rw [ga₁ side, hz, z] at s₁; rw [gb₁ side, e₁, z] at s₂; rw [ta₁ side, e₂, z] at s₃; rw [tb₁ side, hz, z] at s₄
        exact ⟨BitVec.eq_of_toNat_eq (by omega), BitVec.eq_of_toNat_eq (by omega), BitVec.eq_of_toNat_eq (by omega), BitVec.eq_of_toNat_eq (by omega)⟩
    obtain ⟨u₁, u₂, u₃, u₄⟩ := sums
    rcases ok.live with l₀ | l₁
    · have e : a.lot w g (take.val w) (paid.val w) = .empty := by rw [Asks.lot, ite_eq_left f₀, ite_eq_left l₀]
      rw [e]
      exact ⟨by simp only [LotOk, zin l₀, zout f₀], ⟨by rw [u₁, q₁]; rfl, by rw [u₂, q₂]; rfl, by rw [u₃, q₃]; rfl, by rw [u₄, q₄]; rfl⟩⟩
    · have l := fun h => one (l₁.symm.trans h)
      have e : a.lot w g (take.val w) (paid.val w) = .passed (a.intent w g) := by rw [Asks.lot, ite_eq_left f₀, ite_eq_right l]
      rw [e]
      refine ⟨⟨a.intent_shaped w g, by rw [note l₁, zout f₀], ?_⟩, ⟨by rw [u₁, q₁]; rfl, by rw [u₂, q₂]; rfl, by rw [u₃, q₃]; rfl, by rw [u₄, q₄]; rfl⟩⟩
      have := open_ (.inl ⟨f₀, l⟩)
      rw [ok.worth, ok.most] at this; exact this
  · have f := fun h => one (f₁.symm.trans h)
    have l₁ : a.live.val w = BitVec.allOnes 64 := ok.live.resolve_left fun h => f (ok.nothing h)
    have e : a.lot w g (take.val w) (paid.val w) = .filled (a.intent w g) (take.val w) (paid.val w) := by rw [Asks.lot, ite_eq_right f]
    have e₁ := gs₁ f₁
    have e₂ := gt₁ f₁
    rw [e]
    refine ⟨⟨a.intent_shaped w g, Prod.ext (note l₁) ?_, hp, hk, by have := ok.least f₁; rwa [ok.worth] at this, ?_⟩, ?_⟩
    · show s.2.vals w = _
      rw [eout f₁, hout]
      have side := ok.side
      cases g with
      | false => rw [w₀ side]; simp only [Intent.payout, Pair.pick, PubWires.pair, Asks.intent, note5Commit, note5Words, List.append_assoc, Bool.not_false,
          ite_true]
      | true => rw [w₁ side]; simp only [Intent.payout, Pair.pick, PubWires.pair, Asks.intent, note5Commit, note5Words, List.append_assoc, Bool.not_true,
          Bool.false_eq_true, ite_false]
    · by_cases h : take.val w = a.amount.val w
      · exact .inl h
      · have := open_ (.inr h)
        rw [ok.worth, ok.most] at this; exact .inr this
    · have side := ok.side
      cases g with
      | false =>
        rw [ga₀ side, e₁] at s₁; rw [gb₀ side, hz, z] at s₂; rw [ta₀ side, hz, z] at s₃; rw [tb₀ side, e₂] at s₄
        constructor <;> simp only [gave, got, Asks.intent, Bool.false_eq_true, ite_true, ite_false] <;> omega
      | true =>
        rw [ga₁ side, hz, z] at s₁; rw [gb₁ side, e₁] at s₂; rw [ta₁ side, e₂] at s₃; rw [tb₁ side, hz, z] at s₄
        constructor <;> simp only [gave, got, Asks.intent, Bool.true_eq_false, ite_true, ite_false] <;> omega

/-- The masks' difference is the mask of what was passed over. -/
theorem passed_mask {live fill v : Word} (h : v = live ^^^ fill) : fill = 0#64 → live = BitVec.allOnes 64 → v = BitVec.allOnes 64 := fun f l => by
  subst h f l; decide

theorem slotM_sound (w : Nat → Word) (p : PubWires) (zero : WWord) (none4 : WVec 4) (s : SlotWires) (t : Sums)
    (hz : zero.val w = 0#64) (hn : none4.vals w = List.replicate 4 0#64) {a b c d : Nat} (ht : t.Are w a b c d) :
    SlabSound w (slotM p zero none4 s t) (fun t' => ∃ f : Lot,
      (LotOk (p.pair w) (p.rate w) (p.near.val w).toNat (s.1.vals w, s.2.vals w) f ∧ f.Whole) ∧
      t'.Are w (a + gave false [f]) (b + gave true [f]) (c + got false [f]) (d + got true [f])) := by
  unfold slotM
  apply (asksM_sound w p).step; intro k ⟨g, ok⟩
  apply (allocPrivWord_sound w).step; intro passed _
  apply (emitRow_sound w _).step; intro _ row
  apply (assertGatedLeW_sound w passed k.worth k.most).step; intro _ hle
  rw [eqLin_sat_iff] at row
  simp only [eval_xor, WWord.eval_lin] at row
  refine (lotM_sound w p zero none4 s t hz hn ht ok ok.worth (Nat.le_refl _) fun h => ?_).weaken fun t' h => ⟨_, ⟨h.1, ?_⟩, h.2⟩
  · rcases h with ⟨f, l⟩ | h
    · exact hle (passed_mask row f (ok.live.resolve_left l))
    · exact absurd rfl h
  · unfold Asks.lot
    by_cases f : k.fill.val w = 0#64
    · by_cases l : k.live.val w = 0#64
      · rw [ite_eq_left f, ite_eq_left l]; trivial
      · rw [ite_eq_left f, ite_eq_right l]; trivial
    · rw [ite_eq_right f]; rfl

theorem headM_sound (w : Nat → Word) (p : PubWires) (zero : WWord) (none4 : WVec 4) (s : SlotWires) (t : Sums)
    (hz : zero.val w = 0#64) (hn : none4.vals w = List.replicate 4 0#64) {a b c d : Nat} (ht : t.Are w a b c d) :
    SlabSound w (headM p zero none4 s t) (fun t' => ∃ f : Lot,
      (LotOk (p.pair w) (p.rate w) (p.near.val w).toNat (s.1.vals w, s.2.vals w) f ∧ BackOk (p.pair w) (p.back.vals w) f) ∧
      t'.Are w (a + gave false [f]) (b + gave true [f]) (c + got false [f]) (d + got true [f])) := by
  unfold headM
  apply (asksM_sound w p).step; intro k ⟨g, ok⟩
  apply (allocPrivWord_sound w).step; intro take _
  apply (allocPrivWord_sound w).step; intro left _
  apply (allocPrivWord_sound w).step; intro part _
  apply (allocPrivWord_sound w).step; intro passed _
  apply (assertAddNoOverflowW_sound w take left k.amount).step; intro _ parts
  apply (assertBoolW_sound w part).step; intro _ hpart
  apply (emitRow_sound w _).step; intro _ row
  apply (assertZeroWhenMaskZeroW_sound w k.fill left).step; intro _ l₁
  apply (assertZeroWhenMaskZeroW_sound w part left).step; intro _ l₂
  apply (assertZeroWhenMaskZeroW_sound w part passed).step; intro _ l₃
  apply (assertGatedLeW_sound w part k.worth k.most).step; intro _ hle
  apply (divideW_sound w take k.num k.den).step; intro paid ⟨hp, _⟩
  apply (selectMaskVec_sound w k.side p.assetB p.assetA).step; intro give ⟨g₁, g₀⟩
  apply (turboShake1BlockW_sound w note5Tag _ poolDomain).step; intro cmBack hback
  apply (assertEqVec_sound w p.back cmBack).step; intro _ eback
  rw [eqLin_sat_iff] at row
  simp only [eval_xor, WWord.eval_lin] at row
  have z : (0#64).toNat = 0 := rfl
  simp only [WVec.vals_append, WVec.vals_ofSingle, turboShake1Block32_eq_hash32Lo] at hback
  rw [hn] at hback
  have back : p.back.vals w = (k.intent w g).back (p.pair w) (left.val w) := by
    rw [eback, hback]
    have side := ok.side
    cases g with
    | false => rw [g₀ side]; simp only [Intent.back, Pair.pick, PubWires.pair, Asks.intent, note5Commit, note5Words, List.append_assoc, Bool.false_eq_true,
        ite_false]
    | true => rw [g₁ side]; simp only [Intent.back, Pair.pick, PubWires.pair, Asks.intent, note5Commit, note5Words, List.append_assoc, ite_true]
  refine (lotM_sound w p zero none4 s t hz hn ht ok (pays_of ok.num ok.den hp) (by omega) fun h => ?_).weaken fun t' h => ⟨_, ⟨h.1, ?_⟩, h.2⟩
  · refine hle (hpart.resolve_left fun p₀ => ?_)
    rcases h with ⟨f, l⟩ | h
    · exact absurd ((passed_mask row f (ok.live.resolve_left l)).symm.trans (l₃ p₀)) (by decide)
    · rw [l₂ p₀, z] at parts; exact h (BitVec.eq_of_toNat_eq (by omega))
  · unfold Asks.lot
    split
    · rename_i f
      rw [l₁ f] at back
      split <;> exact ⟨_, k.intent_shaped w g, back⟩
    · exact ⟨left.val w, parts, back⟩

theorem gave_cons (b : Bool) (f : Lot) (l : List Lot) : gave b (f :: l) = gave b [f] + gave b l := by
  cases f <;> simp [gave]
theorem got_cons (b : Bool) (f : Lot) (l : List Lot) : got b (f :: l) = got b [f] + got b l := by
  cases f <;> simp [got]

theorem slotsM_sound (w : Nat → Word) (p : PubWires) (zero : WWord) (none4 : WVec 4)
    (hz : zero.val w = 0#64) (hn : none4.vals w = List.replicate 4 0#64) : ∀ (l : List SlotWires) (t : Sums) {a b c d : Nat},
    t.Are w a b c d → SlabSound w (slotsM p zero none4 l t) (fun t' => ∃ fs : List Lot,
      (Each (LotOk (p.pair w) (p.rate w) (p.near.val w).toNat) (slotVals w l) fs ∧ ∀ f ∈ fs, f.Whole) ∧
      t'.Are w (a + gave false fs) (b + gave true fs) (c + got false fs) (d + got true fs))
  | [], t, a, b, c, d, ht => SlabSound.pure w t ⟨[], ⟨.nil, fun _ h => absurd h List.not_mem_nil⟩, by simpa [gave, got] using ht⟩
  | s :: l, t, a, b, c, d, ht => by
    unfold slotsM
    apply (slotM_sound w p zero none4 s t hz hn ht).step
    intro t' ⟨f, ⟨ok, wh⟩, ht'⟩
    refine (slotsM_sound w p zero none4 hz hn l t' ht').weaken ?_
    rintro t'' ⟨fs, ⟨all, whs⟩, h⟩
    refine ⟨f :: fs, ⟨.cons ok all, List.forall_mem_cons.2 ⟨wh, whs⟩⟩, ?_⟩
    obtain ⟨h₁, h₂, h₃, h₄⟩ := h
    constructor
    · rw [h₁, gave_cons false f fs, Nat.add_assoc]
    · rw [h₂, gave_cons true f fs, Nat.add_assoc]
    · rw [h₃, got_cons false f fs, Nat.add_assoc]
    · rw [h₄, got_cons true f fs, Nat.add_assoc]

theorem allM_sound (w : Nat → Word) (p : PubWires) (zero : WWord) (none4 : WVec 4)
    (hz : zero.val w = 0#64) (hn : none4.vals w = List.replicate 4 0#64) (l : List SlotWires) (t : Sums) {a b c d : Nat} (ht : t.Are w a b c d) :
    SlabSound w (allM p zero none4 l t) (fun t' => ∃ fs : List Lot,
      (Each (LotOk (p.pair w) (p.rate w) (p.near.val w).toNat) (slotVals w l) fs ∧ (∀ f ∈ fs.tail, f.Whole) ∧
        ∀ f ∈ fs.head?, BackOk (p.pair w) (p.back.vals w) f) ∧
      t'.Are w (a + gave false fs) (b + gave true fs) (c + got false fs) (d + got true fs)) := by
  cases l with
  | nil => exact SlabSound.pure w t ⟨[], ⟨.nil, fun _ h => absurd h List.not_mem_nil, fun _ h => by cases h⟩, by simpa [gave, got] using ht⟩
  | cons s l =>
    unfold allM
    apply (headM_sound w p zero none4 s t hz hn ht).step
    intro t' ⟨f, ⟨ok, bk⟩, ht'⟩
    refine (slotsM_sound w p zero none4 hz hn l t' ht').weaken ?_
    rintro t'' ⟨fs, ⟨all, whs⟩, h⟩
    refine ⟨f :: fs, ⟨.cons ok all, whs, fun g h => by cases h; exact bk⟩, ?_⟩
    obtain ⟨h₁, h₂, h₃, h₄⟩ := h
    constructor
    · rw [h₁, gave_cons false f fs, Nat.add_assoc]
    · rw [h₂, gave_cons true f fs, Nat.add_assoc]
    · rw [h₃, got_cons false f fs, Nat.add_assoc]
    · rw [h₄, got_cons true f fs, Nat.add_assoc]

theorem evenM_sound (w : Nat → Word) (gave into got out slack : WWord) :
    SlabSound w (evenM gave into got out slack)
      (fun _ => Border.even ⟨into.val w, out.val w, slack.val w⟩ (gave.val w).toNat (got.val w).toNat) := by
  unfold evenM
  apply (addNoOverflowW_sound w gave into).step; intro l hl
  apply (addNoOverflowW_sound w got out).step; intro r hr
  apply (allocPrivWord_sound w).step; intro rest _
  apply (assertAddNoOverflowW_sound w r rest l).step; intro _ h
  refine (assertLeW_sound w rest slack).weaken fun _ le => ⟨(rest.val w).toNat, le, ?_⟩
  show _ = _ + (out.val w).toNat + _
  rw [hl, hr, h]

theorem bodyM_sound (w : Nat → Word) (p : PubWires) (slots : List SlotWires) :
    SlabSound w (bodyM p slots) (fun _ => ∃ fs, ClearOk (p.pair w) (p.rate w) (p.near.val w).toNat
      ⟨p.intoA.val w, p.outA.val w, p.slackA.val w⟩ ⟨p.intoB.val w, p.outB.val w, p.slackB.val w⟩ (p.back.vals w) (slotVals w slots) fs) := by
  unfold bodyM
  apply (allocPrivWord_sound w).step; intro zero _
  apply (assertEqConstW_sound w zero 0#64).step; intro _ hz
  apply (allocPrivVec_sound w 4).step; intro none4 _
  apply (assertZeroVec_sound w none4).step; intro _ hn
  apply (assertNonZeroW_sound w p.rateA).step; intro _ ra
  apply (assertNonZeroW_sound w p.rateD).step; intro _ rb
  have h0 : (zero.val w).toNat = 0 := by rw [hz]; rfl
  apply (allM_sound w p zero none4 hz hn slots ⟨zero, zero, zero, zero⟩ (a := 0) (b := 0) (c := 0) (d := 0) ⟨h0, h0, h0, h0⟩).step
  intro t ⟨fs, ⟨all, wh, bk⟩, ht⟩
  simp only [Nat.zero_add] at ht
  apply (evenM_sound w t.gaveA p.intoA t.gotA p.outA p.slackA).step; intro _ ea
  refine (evenM_sound w t.gaveB p.intoB t.gotB p.outB p.slackB).weaken fun _ eb => ⟨fs, all, wh, bk, ?_, ?_, ra, rb⟩
  · rw [ht.gaveA, ht.gotA] at ea; exact ea
  · rw [ht.gaveB, ht.gotB] at eb; exact eb

theorem clearM_sound (w : Nat → Word) (n : Nat) :
    SlabSoundPub w (clearM n) (fun x => x.1.words w ++ slotWords w x.2) (fun x => ∃ fs, ClearOk (x.1.pair w) (x.1.rate w) (x.1.near.val w).toNat
      ⟨x.1.intoA.val w, x.1.outA.val w, x.1.slackA.val w⟩ ⟨x.1.intoB.val w, x.1.outB.val w, x.1.slackB.val w⟩ (x.1.back.vals w) (slotVals w x.2) fs) := by
  unfold clearM
  refine (allocPub_sound w).step_pub (pub₂ := fun _ x => slotWords w x.2) ?_ ?_ ?_
  · intro p s
    simp only [SlabM.run_bind, SlabM.run_pure, bodyM_pub]
    exact allocSlots_pub w n s
  · intro p s; simp only [SlabM.run_bind, SlabM.run_pure]
  · intro p _
    apply (show SlabSound w (allocSlots n) (fun _ => True) from ⟨fun _ _ => trivial⟩).step
    intro slots _
    apply (bodyM_sound w p slots).step
    intro _ h
    exact SlabSound.pure w _ h

/-- The public words, in order. -/
def publics (p : Pair) (r : Rate) (near : Word) (da db : Border) (back : List Word) (slots : List Slot) : List Word :=
  p.a ++ p.b ++ [r.a, r.b, r.c, r.d, da.into, da.out, da.slack, db.into, db.out, db.slack, near] ++ back ++ slots.flatMap fun s => s.1 ++ s.2

theorem slots_inj : ∀ {l m : List Slot}, l.length = m.length → (∀ s ∈ l, s.1.length = 4 ∧ s.2.length = 4) →
    (∀ s ∈ m, s.1.length = 4 ∧ s.2.length = 4) → (l.flatMap fun s => s.1 ++ s.2) = (m.flatMap fun s => s.1 ++ s.2) → l = m
  | [], [], _, _, _, _ => rfl
  | s :: l, t :: m, len, hl, hm, h => by
    have ⟨a₁, a₂⟩ := hl s List.mem_cons_self
    have ⟨b₁, b₂⟩ := hm t List.mem_cons_self
    simp only [List.flatMap_cons, List.append_assoc] at h
    obtain ⟨e₁, h⟩ := List.append_inj h (a₁.trans b₁.symm)
    obtain ⟨e₂, h⟩ := List.append_inj h (a₂.trans b₂.symm)
    rw [slots_inj (Nat.succ.inj len) (fun x hx => hl x (List.mem_cons_of_mem _ hx)) (fun x hx => hm x (List.mem_cons_of_mem _ hx)) h,
      Prod.ext e₁ e₂]

/-- **A satisfying trace is a clearing.** For the public words of a pair, a rate, two borders and `n` slots, the trace has
intents, and what each was paid, with `ClearOk`. No hash is assumed anything of. -/
theorem clearCircuit_sound {n : Nat} {p : Pair} {r : Rate} {near : Word} {da db : Border} {back : List Word} {slots : List Slot} (ha : p.a.length = 4)
    (hb : p.b.length = 4) (hk : back.length = 4) (hn : slots.length = n) (hs : ∀ s ∈ slots, s.1.length = 4 ∧ s.2.length = 4) {w : Nat → Word}
    (sat : (clearCircuit n).Sat (publics p r near da db back slots) w) : ∃ fs, ClearOk p r near.toNat da db back slots fs := by
  obtain ⟨hio, fs, ok⟩ := SlabM.run_sound (clearM_sound w n) sat
  generalize hx : ((clearM n).run SlabSt.empty).1 = x at hio ok
  have len : x.2.length = n := by
    rw [← hx]; simp only [clearM, SlabM.run_bind, SlabM.run_pure]; exact allocSlots_length n _
  simp only [publics, PubWires.words, List.append_assoc] at hio
  obtain ⟨e₁, hio⟩ := List.append_inj hio (by simp [ha])
  obtain ⟨e₂, hio⟩ := List.append_inj hio (by simp [hb])
  obtain ⟨e₃, hio⟩ := List.append_inj hio rfl
  simp only [List.cons.injEq, and_true] at e₃
  obtain ⟨q₁, q₂, q₀, q₀', q₃, q₄, q₅, q₆, q₇, q₈, q₉⟩ := e₃
  obtain ⟨e₅, hio⟩ := List.append_inj hio (by simp [hk])
  have e₄ : slots = slotVals w x.2 := by
    refine slots_inj (by simp [slotVals, hn, len]) hs ?_ (hio.trans ?_)
    · intro s m; obtain ⟨v, _, rfl⟩ := List.mem_map.1 m; exact ⟨v.1.vals_length w, v.2.vals_length w⟩
    · simp [slotWords, slotVals, List.flatMap_map]
  obtain ⟨a, b⟩ := p; obtain ⟨ra, rb, rc, rd⟩ := r; obtain ⟨ai, ao, as⟩ := da; obtain ⟨bi, bo, bs⟩ := db
  simp only at e₁ e₂ q₁ q₂ q₀ q₀' q₃ q₄ q₅ q₆ q₇ q₈
  subst e₁ e₂ q₁ q₂ q₀ q₀' q₃ q₄ q₅ q₆ q₇ q₈ q₉ e₅ e₄
  exact ⟨fs, ok⟩

/-! ## What an owner is assured of -/

/-- What is hashed to commit to an intent. -/
def Intent.queries (p : Pair) (i : Intent) : List SpongeQuery :=
  [(termsTagBytes, i.owner ++ [i.least] ++ i.saltOut ++ p.pick (!i.gives)),
   (note5Tag, note5Words (p.pick i.gives) i.amount i.owner (termsTag i.owner i.least i.saltOut (p.pick (!i.gives))) i.saltIn)]

theorem Pair.pick_length {p : Pair} (ha : p.a.length = 4) (hb : p.b.length = 4) (b : Bool) : (p.pick b).length = 4 := by
  cases b <;> assumption

/-- **One intent note, one intent**: another with the same commitment is the same, or two of the blocks they hash collide. -/
theorem note_inj {p : Pair} (ha : p.a.length = 4) (hb : p.b.length = 4) (ne : p.a ≠ p.b) {i j : Intent} (hi : i.Shaped) (hj : j.Shaped)
    (h : i.note p = j.note p) : i = j ∨ TraceCollision (i.queries p ++ j.queries p) := by
  obtain ⟨o₁, s₁, u₁⟩ := hi
  obtain ⟨o₂, s₂, u₂⟩ := hj
  have pl := Pair.pick_length ha hb
  by_cases same : ((p.pick i.gives, i.amount, i.owner, termsTag i.owner i.least i.saltOut (p.pick (!i.gives)), i.saltIn) :
      List Word × Word × List Word × List Word × List Word) =
      (p.pick j.gives, j.amount, j.owner, termsTag j.owner j.least j.saltOut (p.pick (!j.gives)), j.saltIn)
  · simp only [Prod.mk.injEq] at same
    obtain ⟨eg, ea, eo, et, es⟩ := same
    have gives : i.gives = j.gives := by
      revert eg; cases i.gives <;> cases j.gives <;> intro eg
      · rfl
      · exact absurd eg ne
      · exact absurd eg.symm ne
      · rfl
    by_cases terms : i.owner ++ [i.least] ++ i.saltOut ++ p.pick (!i.gives) = j.owner ++ [j.least] ++ j.saltOut ++ p.pick (!j.gives)
    · obtain ⟨t, _⟩ := List.append_inj terms (by simp [o₁, o₂, u₁, u₂])
      obtain ⟨t, eu⟩ := List.append_inj t (by simp [o₁, o₂])
      obtain ⟨_, el⟩ := List.append_inj t (o₁.trans o₂.symm)
      left
      obtain ⟨g, a, o, l, s, u⟩ := i; obtain ⟨g', a', o', l', s', u'⟩ := j
      simp only at gives ea eo es eu el
      simp only [List.cons.injEq, and_true] at el
      subst gives ea eo es eu el; rfl
    · have b₁ := termsTag_bytes i.owner i.saltOut (p.pick (!i.gives)) i.least o₁ u₁ (pl _)
      have b₂ := termsTag_bytes j.owner j.saltOut (p.pick (!j.gives)) j.least o₂ u₂ (pl _)
      refine .inr ((TraceCollision.pair (tag := termsTagBytes) (by omega) (by omega) terms et).mono fun q hq => ?_)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl <;> simp [Intent.queries]
  · refine .inr ((pool5_distinct_note_openings_collision _ _ _ _ _ _ _ _ _ _ (pl _) o₁ rfl s₁ (pl _) o₂ rfl s₂ h same).mono fun q hq => ?_)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl <;> simp [Intent.queries]

theorem Each.mem {A B : Type} {P : A → B → Prop} {a : A} : ∀ {l : List A} {m : List B}, Each P l m → a ∈ l → ∃ b ∈ m, P a b
  | _, _, .cons h t, hm => by
    rcases List.mem_cons.1 hm with rfl | hm
    · exact ⟨_, List.mem_cons_self, h⟩
    · obtain ⟨b, hb, h'⟩ := t.mem hm; exact ⟨b, List.mem_cons_of_mem _ hb, h'⟩

/-- **What an owner is assured of.** Beside its intent note in an accepted clearing is either the payout note of what was taken of it: of its
owner, in the asset it asked for, at the rate, which pays at least its limit for all it gives. Or there is no payout, and the rate would
not have paid it more than its limit and `near` units. Otherwise the commitment is zero, or blocks hashed for it and for an intent of the
trace collide. -/
theorem filled_or_out_of_reach {p : Pair} {r : Rate} {near : Nat} {da db : Border} {back : List Word} {slots : List Slot} {fs : List Lot}
    (ha : p.a.length = 4) (hb : p.b.length = 4) (ne : p.a ≠ p.b) (ok : ClearOk p r near da db back slots fs) {i : Intent} (hi : i.Shaped)
    {out : List Word} (mem : (i.note p, out) ∈ slots) :
    (∃ take paid : Word, Lot.filled i take paid ∈ fs ∧ out = i.payout p paid ∧ paid.toNat = r.pays i.gives take.toNat ∧ take.toNat ≤ i.amount.toNat ∧
      i.least.toNat ≤ r.pays i.gives i.amount.toNat ∧ (take = i.amount ∨ r.pays i.gives i.amount.toNat ≤ i.least.toNat + near)) ∨
      (out = none4 ∧ r.pays i.gives i.amount.toNat ≤ i.least.toNat + near) ∨
      i.note p = none4 ∨ ∃ j : Intent, TraceCollision (i.queries p ++ j.queries p) := by
  obtain ⟨f, hf, h⟩ := ok.each.mem mem
  cases f with
  | empty => exact .inr (.inr (.inl (Prod.mk.inj h).1))
  | passed j =>
    obtain ⟨hj, e, h⟩ := h
    obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
    rcases note_inj ha hb ne hi hj e₁ with rfl | c
    · exact .inr (.inl ⟨e₂, h⟩)
    · exact .inr (.inr (.inr ⟨j, c⟩))
  | filled j take paid =>
    obtain ⟨hj, e, h⟩ := h
    obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
    rcases note_inj ha hb ne hi hj e₁ with rfl | c
    · exact .inl ⟨take, paid, hf, e₂, h⟩
    · exact .inr (.inr (.inr ⟨j, c⟩))

/-- **No more is paid out of an asset than there was of it.** -/
theorem ClearOk.backed {p : Pair} {r : Rate} {near : Nat} {da db : Border} {back : List Word} {slots : List Slot} {fs : List Lot}
    (ok : ClearOk p r near da db back slots fs) :
    got false fs + da.out.toNat ≤ gave false fs + da.into.toNat ∧ got true fs + db.out.toNat ≤ gave true fs + db.into.toNat := by
  obtain ⟨_, _, h⟩ := ok.evenA
  obtain ⟨_, _, h'⟩ := ok.evenB
  omega

/-- Public words of the right lengths. -/
structure Shapes (n : Nat) (p : Pair) (back : List Word) (slots : List Slot) : Prop where
  a : p.a.length = 4
  b : p.b.length = 4
  back : back.length = 4
  each : ∀ s ∈ slots, s.1.length = 4 ∧ s.2.length = 4
  slots : slots.length = n

/-- An intent that is paid though its least is above what the rate gives. -/
#tooth tooth_limit_violated : ∀ {n : Nat} {p : Pair} {r : Rate} {near : Word} {da db : Border} {back : List Word} {slots : List Slot}
    (_ : Shapes n p back slots) (_ : p.a ≠ p.b) {i : Intent} (_ : i.Shaped) {out : List Word} (_ : (i.note p, out) ∈ slots) (_ : out ≠ none4)
    (_ : r.pays i.gives i.amount.toNat < i.least.toNat) {w : Nat → Word}, (clearCircuit n).Sat (publics p r near da db back slots) w →
    i.note p = none4 ∨ ∃ j : Intent, TraceCollision (i.queries p ++ j.queries p) := by
  intro n p r near da db back slots sh ne i hi out mem paid low w sat
  obtain ⟨fs, ok⟩ := clearCircuit_sound sh.a sh.b sh.back sh.slots sh.each sat
  rcases filled_or_out_of_reach sh.a sh.b ne ok hi mem with ⟨_, _, _, _, _, _, h, _⟩ | ⟨z, _⟩ | h
  · omega
  · exact absurd z paid
  · exact h

/-- **An intent that is passed over though the rate serves it**, by more than `near` units: what a clearer would have to show to keep a trader
out of a batch it named. -/
#tooth tooth_passed_over : ∀ {n : Nat} {p : Pair} {r : Rate} {near : Word} {da db : Border} {back : List Word} {slots : List Slot}
    (_ : Shapes n p back slots) (_ : p.a ≠ p.b) {i : Intent} (_ : i.Shaped) (_ : (i.note p, none4) ∈ slots)
    (_ : i.least.toNat + near.toNat < r.pays i.gives i.amount.toNat) {w : Nat → Word}, (clearCircuit n).Sat (publics p r near da db back slots) w →
    i.note p = none4 ∨ (∃ paid, i.payout p paid = none4) ∨ ∃ j : Intent, TraceCollision (i.queries p ++ j.queries p) := by
  intro n p r near da db back slots sh ne i hi mem more w sat
  obtain ⟨fs, ok⟩ := clearCircuit_sound sh.a sh.b sh.back sh.slots sh.each sat
  rcases filled_or_out_of_reach sh.a sh.b ne ok hi mem with ⟨_, paid, _, e, _⟩ | ⟨_, h⟩ | z | c
  · exact .inr (.inl ⟨paid, e.symm⟩)
  · omega
  · exact .inl z
  · exact .inr (.inr c)

theorem Each.mem_tail {A B : Type} {P : A → B → Prop} {a b : A} {l : List A} {m : List B} (h : Each P (a :: l) m) (hb : b ∈ l) :
    ∃ c ∈ m.tail, P b c := by
  cases h with
  | cons _ t => exact t.mem hb

/-- Past the first slot, a payout note of another amount than the rate gives for the whole intent, one unit less included. -/
#tooth tooth_underpaid_note : ∀ {n : Nat} {p : Pair} {r : Rate} {near : Word} {da db : Border} {back : List Word} {s : Slot} {slots : List Slot}
    (_ : Shapes n p back (s :: slots)) (_ : p.a ≠ p.b) {i : Intent} (_ : i.Shaped) {bad : Word} (_ : (i.note p, i.payout p bad) ∈ slots)
    (_ : bad.toNat ≠ r.pays i.gives i.amount.toNat) {w : Nat → Word}, (clearCircuit n).Sat (publics p r near da db back (s :: slots)) w →
    i.note p = none4 ∨ i.payout p bad = none4 ∨ (∃ j : Intent, TraceCollision (i.queries p ++ j.queries p)) ∨
      ∃ paid : Word, TraceCollision [(note5Tag, note5Words (p.pick (!i.gives)) bad i.owner (List.replicate 4 0#64) i.saltOut),
        (note5Tag, note5Words (p.pick (!i.gives)) paid i.owner (List.replicate 4 0#64) i.saltOut)] := by
  intro n p r near da db back s slots sh ne i hi bad mem low w sat
  obtain ⟨fs, ok⟩ := clearCircuit_sound sh.a sh.b sh.back sh.slots sh.each sat
  obtain ⟨f, hf, h⟩ := ok.each.mem_tail mem
  have wh := ok.whole f hf
  cases f with
  | empty => exact .inl (Prod.mk.inj h).1
  | passed j => exact .inr (.inl (Prod.mk.inj h.2.1).2)
  | filled j take paid =>
    obtain ⟨hj, e, h₁, _⟩ := h
    obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
    rcases note_inj sh.a sh.b ne hi hj e₁ with rfl | c
    · refine .inr (.inr (.inr ⟨paid, pool5_distinct_note_openings_collision _ _ _ _ _ _ _ _ _ _ (Pair.pick_length sh.a sh.b _) hi.1 rfl hi.2.2
        (Pair.pick_length sh.a sh.b _) hi.1 rfl hi.2.2 e₂ fun h => low ?_⟩))
      have wh : take = i.amount := wh
      rw [← wh, ← h₁, (Prod.mk.inj (Prod.mk.inj h).2).1]
    · exact .inr (.inr (.inl ⟨j, c⟩))

/-- Slots without notes gave nothing, or zero is the commitment of an intent. -/
theorem gave_none {p : Pair} {r : Rate} {near : Nat} (b : Bool) : ∀ {slots : List Slot} {fs : List Lot}, Each (LotOk p r near) slots fs →
    (∀ s ∈ slots, s.1 = none4) → gave b fs = 0 ∨ ∃ i : Intent, i.Shaped ∧ i.note p = none4
  | _, _, .nil, _ => .inl rfl
  | _ :: _, .empty :: fs, .cons _ t, hs =>
    (gave_none (fs := fs) b t fun x hx => hs x (List.mem_cons_of_mem _ hx) : gave b fs = 0 ∨ _)
  | _ :: _, .passed _ :: fs, .cons _ t, hs =>
    (gave_none (fs := fs) b t fun x hx => hs x (List.mem_cons_of_mem _ hx) : gave b fs = 0 ∨ _)
  | s :: _, .filled i _ _ :: _, .cons h _, hs =>
    .inr ⟨i, h.1, (Prod.mk.inj (h.2.1.symm.trans (Prod.ext rfl rfl : s = (s.1, s.2)))).1.trans (hs s List.mem_cons_self)⟩

/-- Notes of nothing: where no slot has an intent, more leaves than came in. -/
#tooth tooth_unbacked_payout : ∀ {n : Nat} {p : Pair} {r : Rate} {near : Word} {da db : Border} {back : List Word} {slots : List Slot}
    (_ : Shapes n p back slots) (_ : ∀ s ∈ slots, s.1 = none4) (_ : db.into.toNat < db.out.toNat) {w : Nat → Word},
    (clearCircuit n).Sat (publics p r near da db back slots) w → ∃ i : Intent, i.Shaped ∧ i.note p = none4 := by
  intro n p r near da db back slots sh hs more w sat
  obtain ⟨fs, ok⟩ := clearCircuit_sound sh.a sh.b sh.back sh.slots sh.each sat
  rcases gave_none true ok.each hs with z | h
  · have := ok.backed.2; omega
  · exact h

/-! ## The key

A prover pays for the next power of two of the words and rows, and some words of `clearCircuit` are linear in others: constants of
the sponge's blocks, digests that are copies, ends of the sums. `clearKey` is the circuit without them. -/

/-- The circuit that is proved, and for each of its words the word of `clearCircuit n` it is. -/
def clearKey (n : Nat) : Option (SlabCircuit × Array Nat) :=
  match Dsig.Compiler.SlabLinElim.elimCompact [] ⟨clearCircuit n, []⟩ with
  | some (c, kept) => if c.calls.isEmpty then some (c.base, kept) else none
  | none => none

theorem clearKey_spec {n : Nat} {key : SlabCircuit} {kept : Array Nat} (h : clearKey n = some (key, kept)) :
    Dsig.Compiler.SlabLinElim.elimCompact [] ⟨clearCircuit n, []⟩ = some (⟨key, []⟩, kept) := by
  unfold clearKey at h
  split at h
  · next c k e =>
    split at h
    · next hc =>
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨base, calls⟩ := c
      obtain rfl : calls = [] := by simpa using hc
      exact e
    · exact absurd h (by simp)
  · exact absurd h (by simp)

/-- **What satisfies the key gives a trace of `clearCircuit`** for the same public words, so every theorem about `clearCircuit`
is one about the key. The emitter discharges `h`: it writes what `clearKey` returns. -/
theorem clearKey_sound {n : Nat} {key : SlabCircuit} {kept : Array Nat} (h : clearKey n = some (key, kept))
    {pubIo : List Word} {w : Nat → Word} (sat : key.Sat pubIo w) : ∃ v, (clearCircuit n).Sat pubIo v :=
  ⟨_, (Dsig.Compiler.SlabLinElim.elimCompact_sound (clearKey_spec h) pubIo w ⟨sat, by simp⟩).1⟩

/-- A trace of `clearCircuit`, read at the kept words, satisfies the key: what the prover does. -/
theorem clearKey_complete {n : Nat} {key : SlabCircuit} {kept : Array Nat} (h : clearKey n = some (key, kept))
    {pubIo : List Word} {w : Nat → Word} (sat : (clearCircuit n).Sat pubIo w) : key.Sat pubIo fun k => w (kept.getD k 0) :=
  (Dsig.Compiler.SlabLinElim.elimCompact_complete (clearKey_spec h) pubIo w ⟨sat, by simp⟩).1

/-- **An accepted key's trace is a clearing**: `clearCircuit_sound` for the circuit that is proved. -/
theorem clearKey_clears {n : Nat} {key : SlabCircuit} {kept : Array Nat} (h : clearKey n = some (key, kept)) {p : Pair} {r : Rate} {near : Word}
    {da db : Border} {back : List Word} {slots : List Slot} (sh : Shapes n p back slots) {w : Nat → Word}
    (sat : key.Sat (publics p r near da db back slots) w) : ∃ fs, ClearOk p r near.toNat da db back slots fs :=
  let ⟨_, v⟩ := clearKey_sound h sat
  clearCircuit_sound sh.a sh.b sh.back sh.slots sh.each v

end PanZk.Pool.SwapClear

#assert_std_axioms PanZk.Pool.SwapClear.divModW_sound PanZk.Pool.SwapClear.divideW_sound PanZk.Pool.SwapClear.clearCircuit_sound PanZk.Pool.SwapClear.note_inj
  PanZk.Pool.SwapClear.clearKey_clears PanZk.Pool.SwapClear.clearKey_complete
  PanZk.Pool.SwapClear.filled_or_out_of_reach PanZk.Pool.SwapClear.ClearOk.backed PanZk.Pool.SwapClear.tooth_limit_violated
  PanZk.Pool.SwapClear.tooth_passed_over PanZk.Pool.SwapClear.tooth_underpaid_note PanZk.Pool.SwapClear.tooth_unbacked_payout
