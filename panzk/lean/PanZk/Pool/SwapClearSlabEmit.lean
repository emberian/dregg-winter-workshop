-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Pool.CoReceiptFillSlabEmit
import Dsig.Compiler.SlabLinElim
import Dsig.Tooth

/-!
# Clearing a batch of shielded swap intents at one rate

`clearCircuit n` takes up to `n` *intent notes* and makes a *payout note* for each. Both are `DRGPOOL5` notes
(`note5Commit`), so a `Pool5Spend` proof makes the first and spends the second.

**An intent note** holds what its owner gives, and its `appTag` is the digest of the terms (`termsTag`): who is paid, in
which asset, the least it takes and the salt of the payout. `Pool5Spend` takes notes with an `appTag` of zero alone, so
an intent note is good for nothing but this circuit; and whoever clears it can change none of its terms.

**What the circuit says** (`ClearOk`): every intent is paid `⌊amount * rate⌋` in the other asset, at one rate for all of one
direction and its inverse for the other, and that is at least what its owner takes; and in each asset, what the intents
gave and what came in is what they were paid, what went out, and a rest below a public bound. Public are the notes'
commitments, the rate, and the four sums that crossed the pool's border. Amounts, directions, owners and limits are not.

* `clearCircuit_sound`: a satisfying trace has intents with `ClearOk`.
* `clearKey`: the circuit that is proved, without the words that are linear in others; `clearKey_clears` is the same for it.
* `tooth_underpaid_note`, `tooth_limit_violated`, `tooth_unbacked_payout`: no trace pays less than the rate, less than the limit, or
  more than came in.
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

/-- `b` units of `B` are worth `a` units of `A`. -/
structure Rate where
  a : Word
  b : Word

/-- What `amount` of one asset comes to in the other: rounded down. -/
def Rate.pays (r : Rate) (gives : Bool) (amount : Nat) : Nat :=
  if gives then amount * r.a.toNat / r.b.toNat else amount * r.b.toNat / r.a.toNat

/-- The commitments of a slot: its intent note and its payout note. -/
abbrev Slot := List Word × List Word

/-- An intent and what it was paid. -/
abbrev Filled := Intent × Word

/-- What the circuit says of one slot. An empty slot has no notes. -/
def SlotOk (p : Pair) (r : Rate) (s : Slot) : Option Filled → Prop
  | none => s = (List.replicate 4 0#64, List.replicate 4 0#64)
  | some (i, paid) => i.Shaped ∧ s = (i.note p, i.payout p paid) ∧ paid.toNat = r.pays i.gives i.amount.toNat ∧ i.least.toNat ≤ paid.toNat

/-- The intents gave this much of an asset. -/
def gave (b : Bool) : List (Option Filled) → Nat
  | [] => 0
  | none :: l => gave b l
  | some (i, _) :: l => (if i.gives = b then i.amount.toNat else 0) + gave b l

/-- The intents were paid this much of an asset. -/
def got (b : Bool) : List (Option Filled) → Nat
  | [] => 0
  | none :: l => got b l
  | some (i, paid) :: l => (if i.gives = b then 0 else paid.toNat) + got b l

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

/-- **What an accepted clearing says.** -/
structure ClearOk (p : Pair) (r : Rate) (da db : Border) (slots : List Slot) (fs : List (Option Filled)) : Prop where
  each : Each (SlotOk p r) slots fs
  evenA : da.even (gave false fs) (got false fs)
  evenB : db.even (gave true fs) (got true fs)
  rate : r.a ≠ 0#64 ∧ r.b ≠ 0#64

/-! ## Division -/

/-- `q = ⌊x * n / d⌋`, with a remainder below `d`: two products of 128 bits that differ by the remainder. -/
def divideW (x n d : WWord) : SlabM WWord := do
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

theorem divideW_sound (w : Nat → Word) (x n d : WWord) :
    SlabSound w (divideW x n d) (fun q => (q.val w).toNat = (x.val w).toNat * (n.val w).toNat / (d.val w).toNat ∧
      0 < (d.val w).toNat) := by
  unfold divideW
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
  refine ⟨(Nat.div_eq_of_lt_le ?_ ?_).symm, by omega⟩
  · rw [m₁, m₂, hh, Nat.mul_add]; omega
  · rw [Nat.succ_mul, m₁, m₂, hh, Nat.mul_add]; omega

/-! ## The circuit -/

structure PubWires where
  assetA : WVec 4
  assetB : WVec 4
  rateA : WWord
  rateB : WWord
  intoA : WWord
  outA : WWord
  slackA : WWord
  intoB : WWord
  outB : WWord
  slackB : WWord

def PubWires.words (p : PubWires) (w : Nat → Word) : List Word :=
  p.assetA.vals w ++ p.assetB.vals w ++ [p.rateA.val w, p.rateB.val w, p.intoA.val w, p.outA.val w, p.slackA.val w, p.intoB.val w,
    p.outB.val w, p.slackB.val w]

def PubWires.pair (p : PubWires) (w : Nat → Word) : Pair := ⟨p.assetA.vals w, p.assetB.vals w⟩
def PubWires.rate (p : PubWires) (w : Nat → Word) : Rate := ⟨p.rateA.val w, p.rateB.val w⟩

def allocPub : SlabM PubWires := do
  let assetA ← allocPubVec 4
  let assetB ← allocPubVec 4
  let rateA ← allocPubWord
  let rateB ← allocPubWord
  let intoA ← allocPubWord
  let outA ← allocPubWord
  let slackA ← allocPubWord
  let intoB ← allocPubWord
  let outB ← allocPubWord
  let slackB ← allocPubWord
  return { assetA, assetB, rateA, rateB, intoA, outA, slackA, intoB, outB, slackB }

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

/-- One slot. `zero` is a zero word and `none4` four of them. -/
def slotM (p : PubWires) (zero : WWord) (none4 : WVec 4) (s : SlotWires) (t : Sums) : SlabM Sums := do
  let live ← allocPrivWord
  let side ← allocPrivWord
  let amount ← allocPrivWord
  let least ← allocPrivWord
  let owner ← allocPrivVec 4
  let saltIn ← allocPrivVec 3
  let saltOut ← allocPrivVec 3
  assertBoolW live
  assertBoolW side
  assertZeroWhenMaskZeroW live amount
  -- The price: what one unit given comes to.
  let num ← selectMaskW side p.rateA p.rateB
  let den ← selectMaskW side p.rateB p.rateA
  let paid ← divideW amount num den
  assertGatedLeW live least paid
  -- The two notes.
  let give ← selectMaskVec side p.assetB p.assetA
  let want ← selectMaskVec side p.assetA p.assetB
  let tag ← turboShake1BlockW termsTagBytes (owner ++w WVec.ofSingle least ++w saltOut ++w want) poolDomain
  let cmIn ← turboShake1BlockW note5Tag (give ++w WVec.ofSingle amount ++w owner ++w tag ++w saltIn) poolDomain
  let cmOut ← turboShake1BlockW note5Tag (want ++w WVec.ofSingle paid ++w owner ++w none4 ++w saltOut) poolDomain
  assertGatedEqVec live s.1 cmIn
  assertGatedEqVec live s.2 cmOut
  assertZeroWhenMaskZeroVec live s.1
  assertZeroWhenMaskZeroVec live s.2
  -- The sums.
  let ga ← selectMaskW side zero amount
  let gb ← selectMaskW side amount zero
  let ta ← selectMaskW side paid zero
  let tb ← selectMaskW side zero paid
  let gaveA ← addNoOverflowW t.gaveA ga
  let gaveB ← addNoOverflowW t.gaveB gb
  let gotA ← addNoOverflowW t.gotA ta
  let gotB ← addNoOverflowW t.gotB tb
  return { gaveA, gaveB, gotA, gotB }

def slotsM (p : PubWires) (zero : WWord) (none4 : WVec 4) : List SlotWires → Sums → SlabM Sums
  | [], t => pure t
  | s :: l, t => do
    let t' ← slotM p zero none4 s t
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
  assertNonZeroW p.rateB
  let t ← slotsM p zero none4 slots ⟨zero, zero, zero, zero⟩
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

theorem slotM_pub (p : PubWires) (zero : WWord) (none4 : WVec 4) (s : SlotWires) (t : Sums) (st : SlabSt) :
    ((slotM p zero none4 s t).run st).2.pubIoRev = st.pubIoRev := by
  simp [slotM]

theorem slotsM_pub (p : PubWires) (zero : WWord) (none4 : WVec 4) : ∀ (l : List SlotWires) (t : Sums) (st : SlabSt),
    ((slotsM p zero none4 l t).run st).2.pubIoRev = st.pubIoRev
  | [], _, _ => rfl
  | s :: l, t, st => by simp only [slotsM, SlabM.run_bind, slotsM_pub p zero none4 l, slotM_pub]

theorem bodyM_pub (p : PubWires) (slots : List SlotWires) (st : SlabSt) : ((bodyM p slots).run st).2.pubIoRev = st.pubIoRev := by
  simp [bodyM, evenM, slotsM_pub]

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

theorem slotM_sound (w : Nat → Word) (p : PubWires) (zero : WWord) (none4 : WVec 4) (s : SlotWires) (t : Sums)
    (hz : zero.val w = 0#64) (hn : none4.vals w = List.replicate 4 0#64) {a b c d : Nat} (ht : t.Are w a b c d) :
    SlabSound w (slotM p zero none4 s t) (fun t' => ∃ f : Option Filled,
      SlotOk (p.pair w) (p.rate w) (s.1.vals w, s.2.vals w) f ∧
      t'.Are w (a + gave false [f]) (b + gave true [f]) (c + got false [f]) (d + got true [f])) := by
  unfold slotM
  apply (allocPrivWord_sound w).step; intro live _
  apply (allocPrivWord_sound w).step; intro side _
  apply (allocPrivWord_sound w).step; intro amount _
  apply (allocPrivWord_sound w).step; intro least _
  apply (allocPrivVec_sound w 4).step; intro owner _
  apply (allocPrivVec_sound w 3).step; intro saltIn _
  apply (allocPrivVec_sound w 3).step; intro saltOut _
  apply (assertBoolW_sound w live).step; intro _ hl
  apply (assertBoolW_sound w side).step; intro _ hs
  apply (assertZeroWhenMaskZeroW_sound w live amount).step; intro _ ha
  apply (selectMaskW_sound w side p.rateA p.rateB).step; intro num ⟨_, n₁, n₀⟩
  apply (selectMaskW_sound w side p.rateB p.rateA).step; intro den ⟨_, d₁, d₀⟩
  apply (divideW_sound w amount num den).step; intro paid ⟨hp, pos⟩
  apply (assertGatedLeW_sound w live least paid).step; intro _ hle
  apply (selectMaskVec_sound w side p.assetB p.assetA).step; intro give ⟨g₁, g₀⟩
  apply (selectMaskVec_sound w side p.assetA p.assetB).step; intro want ⟨w₁, w₀⟩
  apply (turboShake1BlockW_sound w termsTagBytes _ poolDomain).step; intro tag htag
  apply (turboShake1BlockW_sound w note5Tag _ poolDomain).step; intro cmIn hin
  apply (turboShake1BlockW_sound w note5Tag _ poolDomain).step; intro cmOut hout
  apply (assertGatedEqVec_sound w live s.1 cmIn).step; intro _ ein
  apply (assertGatedEqVec_sound w live s.2 cmOut).step; intro _ eout
  apply (assertZeroWhenMaskZeroVec_sound w live s.1).step; intro _ zin
  apply (assertZeroWhenMaskZeroVec_sound w live s.2).step; intro _ zout
  apply (selectMaskW_sound w side zero amount).step; intro ga ⟨_, ga₁, ga₀⟩
  apply (selectMaskW_sound w side amount zero).step; intro gb ⟨_, gb₁, gb₀⟩
  apply (selectMaskW_sound w side paid zero).step; intro ta ⟨_, ta₁, ta₀⟩
  apply (selectMaskW_sound w side zero paid).step; intro tb ⟨_, tb₁, tb₀⟩
  apply (addNoOverflowW_sound w t.gaveA ga).step; intro x₁ s₁
  apply (addNoOverflowW_sound w t.gaveB gb).step; intro x₂ s₂
  apply (addNoOverflowW_sound w t.gotA ta).step; intro x₃ s₃
  apply (addNoOverflowW_sound w t.gotB tb).step; intro x₄ s₄
  apply SlabSound.pure
  obtain ⟨q₁, q₂, q₃, q₄⟩ := ht
  simp only [WVec.vals_append, WVec.vals_ofSingle, turboShake1Block32_eq_hash32Lo] at htag hin hout
  rw [hn] at hout
  have z : (0#64).toNat = 0 := rfl
  rcases hl with l₀ | l₁
  · -- An empty slot gives nothing and is paid nothing.
    have a0 := ha l₀
    have p0 : (paid.val w).toNat = 0 := by rw [hp, a0, z, Nat.zero_mul, Nat.zero_div]
    refine ⟨none, by simp only [SlotOk, zin l₀, zout l₀], ?_⟩
    rcases hs with h | h
    · rw [ga₀ h, a0, z] at s₁; rw [gb₀ h, hz, z] at s₂; rw [ta₀ h, hz, z] at s₃; rw [tb₀ h, p0] at s₄
      constructor <;> simp only [gave, got] <;> omega
    · rw [ga₁ h, hz, z] at s₁; rw [gb₁ h, a0, z] at s₂; rw [ta₁ h, p0] at s₃; rw [tb₁ h, hz, z] at s₄
      constructor <;> simp only [gave, got] <;> omega
  · rcases hs with h | h
    · refine ⟨some (⟨false, amount.val w, owner.vals w, least.val w, saltIn.vals w, saltOut.vals w⟩, paid.val w),
        ⟨⟨owner.vals_length w, saltIn.vals_length w, saltOut.vals_length w⟩, ?_, ?_, hle l₁⟩, ?_⟩
      · simp only [Intent.note, Intent.payout, Pair.pick, PubWires.pair, termsTag, note5Commit, note5Words, Bool.not_false, ite_true,
          Bool.false_eq_true, ite_false]
        rw [ein l₁, eout l₁, hin, hout, htag, g₀ h, w₀ h]; simp only [List.append_assoc]
      · simp only [Rate.pays, PubWires.rate, Bool.false_eq_true, ite_false]; rw [hp, n₀ h, d₀ h]
      · rw [ga₀ h] at s₁; rw [gb₀ h, hz, z] at s₂; rw [ta₀ h, hz, z] at s₃; rw [tb₀ h] at s₄
        constructor <;> simp only [gave, got, Bool.false_eq_true, ite_true, ite_false] <;> omega
    · refine ⟨some (⟨true, amount.val w, owner.vals w, least.val w, saltIn.vals w, saltOut.vals w⟩, paid.val w),
        ⟨⟨owner.vals_length w, saltIn.vals_length w, saltOut.vals_length w⟩, ?_, ?_, hle l₁⟩, ?_⟩
      · simp only [Intent.note, Intent.payout, Pair.pick, PubWires.pair, termsTag, note5Commit, note5Words, Bool.not_true, ite_true,
          Bool.false_eq_true, ite_false]
        rw [ein l₁, eout l₁, hin, hout, htag, g₁ h, w₁ h]; simp only [List.append_assoc]
      · simp only [Rate.pays, PubWires.rate, ite_true]; rw [hp, n₁ h, d₁ h]
      · rw [ga₁ h, hz, z] at s₁; rw [gb₁ h] at s₂; rw [ta₁ h] at s₃; rw [tb₁ h, hz, z] at s₄
        constructor <;> simp only [gave, got, Bool.true_eq_false, ite_true, ite_false] <;> omega

theorem gave_cons (b : Bool) (f : Option Filled) (l : List (Option Filled)) : gave b (f :: l) = gave b [f] + gave b l := by
  cases f <;> simp [gave]
theorem got_cons (b : Bool) (f : Option Filled) (l : List (Option Filled)) : got b (f :: l) = got b [f] + got b l := by
  cases f <;> simp [got]

theorem slotsM_sound (w : Nat → Word) (p : PubWires) (zero : WWord) (none4 : WVec 4)
    (hz : zero.val w = 0#64) (hn : none4.vals w = List.replicate 4 0#64) : ∀ (l : List SlotWires) (t : Sums) {a b c d : Nat},
    t.Are w a b c d → SlabSound w (slotsM p zero none4 l t) (fun t' => ∃ fs : List (Option Filled),
      Each (SlotOk (p.pair w) (p.rate w)) (slotVals w l) fs ∧
      t'.Are w (a + gave false fs) (b + gave true fs) (c + got false fs) (d + got true fs))
  | [], t, a, b, c, d, ht => SlabSound.pure w t ⟨[], .nil, by simpa [gave, got] using ht⟩
  | s :: l, t, a, b, c, d, ht => by
    unfold slotsM
    apply (slotM_sound w p zero none4 s t hz hn ht).step
    intro t' ⟨f, ok, ht'⟩
    refine (slotsM_sound w p zero none4 hz hn l t' ht').weaken ?_
    rintro t'' ⟨fs, all, h⟩
    refine ⟨f :: fs, .cons ok all, ?_⟩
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
    SlabSound w (bodyM p slots) (fun _ => ∃ fs, ClearOk (p.pair w) (p.rate w)
      ⟨p.intoA.val w, p.outA.val w, p.slackA.val w⟩ ⟨p.intoB.val w, p.outB.val w, p.slackB.val w⟩ (slotVals w slots) fs) := by
  unfold bodyM
  apply (allocPrivWord_sound w).step; intro zero _
  apply (assertEqConstW_sound w zero 0#64).step; intro _ hz
  apply (allocPrivVec_sound w 4).step; intro none4 _
  apply (assertZeroVec_sound w none4).step; intro _ hn
  apply (assertNonZeroW_sound w p.rateA).step; intro _ ra
  apply (assertNonZeroW_sound w p.rateB).step; intro _ rb
  have h0 : (zero.val w).toNat = 0 := by rw [hz]; rfl
  apply (slotsM_sound w p zero none4 hz hn slots ⟨zero, zero, zero, zero⟩ (a := 0) (b := 0) (c := 0) (d := 0) ⟨h0, h0, h0, h0⟩).step
  intro t ⟨fs, all, ht⟩
  simp only [Nat.zero_add] at ht
  apply (evenM_sound w t.gaveA p.intoA t.gotA p.outA p.slackA).step; intro _ ea
  refine (evenM_sound w t.gaveB p.intoB t.gotB p.outB p.slackB).weaken fun _ eb => ⟨fs, all, ?_, ?_, ra, rb⟩
  · rw [ht.gaveA, ht.gotA] at ea; exact ea
  · rw [ht.gaveB, ht.gotB] at eb; exact eb

theorem clearM_sound (w : Nat → Word) (n : Nat) :
    SlabSoundPub w (clearM n) (fun x => x.1.words w ++ slotWords w x.2) (fun x => ∃ fs, ClearOk (x.1.pair w) (x.1.rate w)
      ⟨x.1.intoA.val w, x.1.outA.val w, x.1.slackA.val w⟩ ⟨x.1.intoB.val w, x.1.outB.val w, x.1.slackB.val w⟩ (slotVals w x.2) fs) := by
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
def publics (p : Pair) (r : Rate) (da db : Border) (slots : List Slot) : List Word :=
  p.a ++ p.b ++ [r.a, r.b, da.into, da.out, da.slack, db.into, db.out, db.slack] ++ slots.flatMap fun s => s.1 ++ s.2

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
theorem clearCircuit_sound {n : Nat} {p : Pair} {r : Rate} {da db : Border} {slots : List Slot} (ha : p.a.length = 4)
    (hb : p.b.length = 4) (hn : slots.length = n) (hs : ∀ s ∈ slots, s.1.length = 4 ∧ s.2.length = 4) {w : Nat → Word}
    (sat : (clearCircuit n).Sat (publics p r da db slots) w) : ∃ fs, ClearOk p r da db slots fs := by
  obtain ⟨hio, fs, ok⟩ := SlabM.run_sound (clearM_sound w n) sat
  generalize hx : ((clearM n).run SlabSt.empty).1 = x at hio ok
  have len : x.2.length = n := by
    rw [← hx]; simp only [clearM, SlabM.run_bind, SlabM.run_pure]; exact allocSlots_length n _
  simp only [publics, PubWires.words, List.append_assoc] at hio
  obtain ⟨e₁, hio⟩ := List.append_inj hio (by simp [ha])
  obtain ⟨e₂, hio⟩ := List.append_inj hio (by simp [hb])
  obtain ⟨e₃, hio⟩ := List.append_inj hio rfl
  simp only [List.cons.injEq, and_true] at e₃
  obtain ⟨q₁, q₂, q₃, q₄, q₅, q₆, q₇, q₈⟩ := e₃
  have e₄ : slots = slotVals w x.2 := by
    refine slots_inj (by simp [slotVals, hn, len]) hs ?_ (hio.trans ?_)
    · intro s m; obtain ⟨v, _, rfl⟩ := List.mem_map.1 m; exact ⟨v.1.vals_length w, v.2.vals_length w⟩
    · simp [slotWords, slotVals, List.flatMap_map]
  obtain ⟨a, b⟩ := p; obtain ⟨ra, rb⟩ := r; obtain ⟨ai, ao, as⟩ := da; obtain ⟨bi, bo, bs⟩ := db
  simp only at e₁ e₂ q₁ q₂ q₃ q₄ q₅ q₆ q₇ q₈
  subst e₁ e₂ q₁ q₂ q₃ q₄ q₅ q₆ q₇ q₈ e₄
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

/-- **Every owner's limit is met.** An intent note in an accepted clearing is paid by the note beside it: of its owner, in the asset
it asked for, of the amount the rate gives and no less than its least. Otherwise the commitment is zero, or blocks hashed for it
and for an intent of the trace collide. -/
theorem limit_satisfied_for_every_intent {p : Pair} {r : Rate} {da db : Border} {slots : List Slot} {fs : List (Option Filled)}
    (ha : p.a.length = 4) (hb : p.b.length = 4) (ne : p.a ≠ p.b) (ok : ClearOk p r da db slots fs) {i : Intent} (hi : i.Shaped)
    {out : List Word} (mem : (i.note p, out) ∈ slots) :
    (∃ paid : Word, out = i.payout p paid ∧ paid.toNat = r.pays i.gives i.amount.toNat ∧ i.least.toNat ≤ paid.toNat) ∨
      i.note p = List.replicate 4 0#64 ∨ ∃ j ∈ fs.filterMap (·.map (·.1)), TraceCollision (i.queries p ++ j.queries p) := by
  obtain ⟨f, hf, h⟩ := ok.each.mem mem
  cases f with
  | none => exact .inr (.inl (Prod.mk.inj h).1)
  | some f =>
    obtain ⟨j, paid⟩ := f
    obtain ⟨hj, e, h₁, h₂⟩ := h
    obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
    rcases note_inj ha hb ne hi hj e₁ with rfl | c
    · exact .inl ⟨paid, e₂, h₁, h₂⟩
    · exact .inr (.inr ⟨j, List.mem_filterMap.2 ⟨_, hf, rfl⟩, c⟩)

/-- **No more is paid out of an asset than there was of it.** -/
theorem ClearOk.backed {p : Pair} {r : Rate} {da db : Border} {slots : List Slot} {fs : List (Option Filled)}
    (ok : ClearOk p r da db slots fs) :
    got false fs + da.out.toNat ≤ gave false fs + da.into.toNat ∧ got true fs + db.out.toNat ≤ gave true fs + db.into.toNat := by
  obtain ⟨_, _, h⟩ := ok.evenA
  obtain ⟨_, _, h'⟩ := ok.evenB
  omega

/-- An intent whose least is above what the rate gives. -/
#tooth tooth_limit_violated : ∀ {n : Nat} {p : Pair} {r : Rate} {da db : Border} {slots : List Slot} (_ : p.a.length = 4)
    (_ : p.b.length = 4) (_ : p.a ≠ p.b) (_ : slots.length = n) (_ : ∀ s ∈ slots, s.1.length = 4 ∧ s.2.length = 4) {i : Intent}
    (_ : i.Shaped) {out : List Word} (_ : (i.note p, out) ∈ slots) (_ : r.pays i.gives i.amount.toNat < i.least.toNat)
    {w : Nat → Word}, (clearCircuit n).Sat (publics p r da db slots) w →
    i.note p = List.replicate 4 0#64 ∨ ∃ j : Intent, TraceCollision (i.queries p ++ j.queries p) := by
  intro n p r da db slots ha hb ne hn hs i hi out mem low w sat
  obtain ⟨fs, ok⟩ := clearCircuit_sound ha hb hn hs sat
  rcases limit_satisfied_for_every_intent ha hb ne ok hi mem with ⟨paid, _, h₁, h₂⟩ | z | ⟨j, _, c⟩
  · omega
  · exact .inl z
  · exact .inr ⟨j, c⟩

/-- A payout note of another amount than the rate gives, one lamport less included. -/
#tooth tooth_underpaid_note : ∀ {n : Nat} {p : Pair} {r : Rate} {da db : Border} {slots : List Slot} (_ : p.a.length = 4)
    (_ : p.b.length = 4) (_ : p.a ≠ p.b) (_ : slots.length = n) (_ : ∀ s ∈ slots, s.1.length = 4 ∧ s.2.length = 4) {i : Intent}
    (_ : i.Shaped) {bad : Word} (_ : (i.note p, i.payout p bad) ∈ slots) (_ : bad.toNat ≠ r.pays i.gives i.amount.toNat)
    {w : Nat → Word}, (clearCircuit n).Sat (publics p r da db slots) w →
    i.note p = List.replicate 4 0#64 ∨ (∃ j : Intent, TraceCollision (i.queries p ++ j.queries p)) ∨
      ∃ paid : Word, TraceCollision [(note5Tag, note5Words (p.pick (!i.gives)) bad i.owner (List.replicate 4 0#64) i.saltOut),
        (note5Tag, note5Words (p.pick (!i.gives)) paid i.owner (List.replicate 4 0#64) i.saltOut)] := by
  intro n p r da db slots ha hb ne hn hs i hi bad mem low w sat
  obtain ⟨fs, ok⟩ := clearCircuit_sound ha hb hn hs sat
  rcases limit_satisfied_for_every_intent ha hb ne ok hi mem with ⟨paid, e, h₁, _⟩ | z | ⟨j, _, c⟩
  · refine .inr (.inr ⟨paid, pool5_distinct_note_openings_collision _ _ _ _ _ _ _ _ _ _ (Pair.pick_length ha hb _) hi.1 rfl hi.2.2
      (Pair.pick_length ha hb _) hi.1 rfl hi.2.2 e fun h => low ?_⟩)
    rw [← h₁, (Prod.mk.inj (Prod.mk.inj h).2).1]
  · exact .inl z
  · exact .inr (.inl ⟨j, c⟩)

/-- Slots without notes gave nothing, or zero is the commitment of an intent. -/
theorem gave_none {p : Pair} {r : Rate} (b : Bool) : ∀ {slots : List Slot} {fs : List (Option Filled)}, Each (SlotOk p r) slots fs →
    (∀ s ∈ slots, s.1 = List.replicate 4 0#64) → gave b fs = 0 ∨ ∃ i : Intent, i.Shaped ∧ i.note p = List.replicate 4 0#64
  | _, _, .nil, _ => .inl rfl
  | _ :: _, none :: fs, .cons _ t, hs =>
    (gave_none (fs := fs) b t fun x hx => hs x (List.mem_cons_of_mem _ hx) : gave b fs = 0 ∨ _)
  | s :: _, some (i, _) :: _, .cons h _, hs =>
    .inr ⟨i, h.1, (Prod.mk.inj (h.2.1.symm.trans (Prod.ext rfl rfl : s = (s.1, s.2)))).1.trans (hs s List.mem_cons_self)⟩

/-- Notes of nothing: where no slot has an intent, more leaves than came in. -/
#tooth tooth_unbacked_payout : ∀ {n : Nat} {p : Pair} {r : Rate} {da db : Border} {slots : List Slot} (_ : p.a.length = 4)
    (_ : p.b.length = 4) (_ : slots.length = n) (_ : ∀ s ∈ slots, s.1 = List.replicate 4 0#64 ∧ s.2.length = 4)
    (_ : db.into.toNat < db.out.toNat) {w : Nat → Word}, (clearCircuit n).Sat (publics p r da db slots) w →
    ∃ i : Intent, i.Shaped ∧ i.note p = List.replicate 4 0#64 := by
  intro n p r da db slots ha hb hn hs more w sat
  obtain ⟨fs, ok⟩ := clearCircuit_sound ha hb hn (fun s m => ⟨by rw [(hs s m).1]; rfl, (hs s m).2⟩) sat
  rcases gave_none true ok.each fun s m => (hs s m).1 with z | h
  · have := ok.backed.2; omega
  · exact h

/-! ## The key

`clearCircuit 8` has 8,231 words and 8,225 rows, a little over `2 ^ 13` of each, and a prover pays for the next power of two.
Over 250 of its words are linear in others: constants of the sponge's blocks, digests that are copies, ends of the sums.
`clearKey` is the circuit without them (7,962 words, 7,956 rows). -/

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
theorem clearKey_clears {n : Nat} {key : SlabCircuit} {kept : Array Nat} (h : clearKey n = some (key, kept)) {p : Pair} {r : Rate}
    {da db : Border} {slots : List Slot} (ha : p.a.length = 4) (hb : p.b.length = 4) (hn : slots.length = n)
    (hs : ∀ s ∈ slots, s.1.length = 4 ∧ s.2.length = 4) {w : Nat → Word} (sat : key.Sat (publics p r da db slots) w) :
    ∃ fs, ClearOk p r da db slots fs :=
  let ⟨_, v⟩ := clearKey_sound h sat
  clearCircuit_sound ha hb hn hs v

end PanZk.Pool.SwapClear

#assert_std_axioms PanZk.Pool.SwapClear.divideW_sound PanZk.Pool.SwapClear.clearCircuit_sound PanZk.Pool.SwapClear.note_inj
  PanZk.Pool.SwapClear.clearKey_clears PanZk.Pool.SwapClear.clearKey_complete
  PanZk.Pool.SwapClear.limit_satisfied_for_every_intent PanZk.Pool.SwapClear.ClearOk.backed PanZk.Pool.SwapClear.tooth_limit_violated
  PanZk.Pool.SwapClear.tooth_underpaid_note PanZk.Pool.SwapClear.tooth_unbacked_payout
