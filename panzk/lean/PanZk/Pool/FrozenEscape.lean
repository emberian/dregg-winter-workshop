-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Pool.FlowSelfSettle
import PanZk.Pool.NoteLedger
import PanZk.Pool.CoReceiptFillSlabEmit

/-!
# What leaves a frozen vault: one note, or one leg of a cleared order

A vault that is frozen pays an item once, under one id (`SolanaLift.Vault.Clean`, `escapeFrozen`). So a proof for it is of one thing that is worth something,
and says whose it is by the spend key.

* `noteCircuit d`: **one** unspent note under a root, its nullifier, its asset and all of its amount. `Pool5Spend` has two inputs, and an exit that names one
  of two nullifiers would let the other note leave again.
* `legCircuit`: an escrow that a batch cleared and nobody has settled. It is the body of `FlowSelfSettle` with the two notes in the witness, and beside it the
  opening of one of the two with the spend key of its owner. A settlement asks for an order's opening alone, for it pays the owner whoever shows it. An exit
  names an address on Solana, so a keeper that has the opening must not be enough (`keeper_has_no_key`).

`noteCircuit_sound`: a trace is an input of the notes' ledger (`NoteLedger.Input`) of a real note. `legCircuit_sound`, `leg_is_the_fill`: a trace has the key of whom the leg pays,
and the amount is what the rule makes of the order at the clearing.
-/

namespace PanZk.Pool.FrozenEscape

open Dsig.Compiler.SlabCircuit Dsig.Compiler.SlabGadgets Dsig.Compiler.SlabDsl
open PanZk.Pool.PoolSpend (poolDomain SpongeQuery TraceCollision TraceCollision.pair pathRoot)
open PanZk.Pool.Pool5Spend (pk5Tag own5Tag note5Tag nf5Tag pkPrf5 ownerRoot5 note5Commit note5Words note5Nullifier ValidInput5 QuadMemberAt four_pow_eq_two_pow pool5Depth pool5MaxDepth)
open PanZk.Pool.CoReceiptFill (turboShake1Block32_eq_hash32Lo quadMerkleStepW quadMerkleStepW_pubIoRev quadMerkleClimbW_sound selectMaskVec selectMaskVec_sound)
open PanZk.Pool.SwapClear (Word none4)
open PanZk.Pool.NoteLedger (Input)
open PanZk.Pool.FlowKeeperSettle
open PanZk.Pool.FlowSelfSettle (elimKey elimKey_spec)

set_option autoImplicit false

/-! ## One note -/

structure NoteWires where
  root : WVec 4
  scope : WVec 4
  nf : WVec 4
  asset : WVec 4
  amount : WWord
  binding : WVec 4

def NoteWires.words (p : NoteWires) (w : Nat → Word) : List Word :=
  p.root.vals w ++ p.scope.vals w ++ p.nf.vals w ++ p.asset.vals w ++ [p.amount.val w] ++ p.binding.vals w

/-- The public words of a note that leaves: 21. -/
def notePublics (root scope nf asset : List Word) (amount : Word) (binding : List Word) : List Word :=
  root ++ scope ++ nf ++ asset ++ [amount] ++ binding

def allocNote : SlabM NoteWires := do
  let root ← allocPubVec 4
  let scope ← allocPubVec 4
  let nf ← allocPubVec 4
  let asset ← allocPubVec 4
  let amount ← allocPubWord
  let binding ← allocPubVec 4
  return { root, scope, nf, asset, amount, binding }

/-- An owner's root from its key and its guardians' policy. -/
def ownerM (sk guard : WVec 4) : SlabM (WVec 4) := do
  let pk ← turboShake1BlockW pk5Tag sk poolDomain
  turboShake1BlockW own5Tag (pk ++w guard) poolDomain

/-- The commitment of a note without a tag. -/
def plainNoteM (asset : WVec 4) (amount : WWord) (owner tag : WVec 4) (salt : WVec 3) : SlabM (WVec 4) := do
  assertZeroVec tag
  turboShake1BlockW note5Tag (asset ++w WVec.ofSingle amount ++w owner ++w tag ++w salt) poolDomain

def noteBodyM (d : Nat) (p : NoteWires) : SlabM Unit := do
  let sk ← allocPrivVec 4
  let guard ← allocPrivVec 4
  let tag ← allocPrivVec 4
  let salt ← allocPrivVec 3
  let at_ ← allocPrivWord
  let owner ← ownerM sk guard
  let cm ← plainNoteM p.asset p.amount owner tag salt
  let nf ← turboShake1BlockW nf5Tag (sk ++w cm ++w WVec.ofSingle at_ ++w p.scope) poolDomain
  assertEqVec p.nf nf
  assertShiftRightZeroW at_ (2 * d)
  let root ← foldRangeM d cm (fun t cur => quadMerkleStepW at_ t cur)
  assertEqVec p.root root

def noteM (d : Nat) : SlabM NoteWires := do
  let p ← allocNote
  noteBodyM d p
  return p

def noteCircuit (d : Nat) : SlabCircuit := SlabM.build (noteM d)

@[simp] theorem ownerM_pub (sk guard : WVec 4) (s : SlabSt) : ((ownerM sk guard).run s).2.pubIoRev = s.pubIoRev := by simp [ownerM]
@[simp] theorem plainNoteM_pub (asset : WVec 4) (amount : WWord) (owner tag : WVec 4) (salt : WVec 3) (s : SlabSt) :
    ((plainNoteM asset amount owner tag salt).run s).2.pubIoRev = s.pubIoRev := by simp [plainNoteM]
theorem noteBodyM_pub (d : Nat) (p : NoteWires) (s : SlabSt) : ((noteBodyM d p).run s).2.pubIoRev = s.pubIoRev := by
  simp [noteBodyM, foldRangeM_pubIoRev]

theorem ownerM_sound (w : Nat → Word) (sk guard : WVec 4) :
    SlabSound w (ownerM sk guard) (fun o => o.vals w = ownerRoot5 (pkPrf5 (sk.vals w)) (guard.vals w)) := by
  unfold ownerM
  apply (turboShake1BlockW_sound w pk5Tag sk poolDomain).step; intro pk hpk
  refine (turboShake1BlockW_sound w own5Tag (pk ++w guard) poolDomain).weaken fun o ho => ?_
  have hpk : pk.vals w = pkPrf5 (sk.vals w) := by simpa [turboShake1Block32_eq_hash32Lo, pkPrf5] using hpk
  simpa [turboShake1Block32_eq_hash32Lo, ownerRoot5, hpk] using ho

theorem plainNoteM_sound (w : Nat → Word) (asset : WVec 4) (amount : WWord) (owner tag : WVec 4) (salt : WVec 3) :
    SlabSound w (plainNoteM asset amount owner tag salt)
      (fun cm => cm.vals w = note5Commit (asset.vals w) (amount.val w) (owner.vals w) (List.replicate 4 0#64) (salt.vals w)) := by
  unfold plainNoteM
  apply (assertZeroVec_sound w tag).step; intro _ ht
  refine (turboShake1BlockW_sound w note5Tag (asset ++w WVec.ofSingle amount ++w owner ++w tag ++w salt) poolDomain).weaken fun cm h => ?_
  rw [← ht]
  simpa [turboShake1Block32_eq_hash32Lo, note5Commit, note5Words, List.append_assoc] using h

/-- What a trace says of the public words: an input of the notes' ledger, of a real note, whose value is the amount. -/
def NoteOk (d : Nat) (root scope nf asset : List Word) (amount : Word) : Prop :=
  ∃ v : ValidInput5 d root scope nf asset amount, v.isDummy = false

theorem noteBodyM_sound (w : Nat → Word) (d : Nat) (hd : 2 * d < 64) (p : NoteWires) : SlabSound w (noteBodyM d p)
    (fun _ => NoteOk d (p.root.vals w) (p.scope.vals w) (p.nf.vals w) (p.asset.vals w) (p.amount.val w)) := by
  unfold noteBodyM
  apply (allocPrivVec_sound w 4).step; intro sk _
  apply (allocPrivVec_sound w 4).step; intro guard _
  apply (allocPrivVec_sound w 4).step; intro tag _
  apply (allocPrivVec_sound w 3).step; intro salt _
  apply (allocPrivWord_sound w).step; intro at_ _
  apply (ownerM_sound w sk guard).step; intro owner ho
  apply (plainNoteM_sound w p.asset p.amount owner tag salt).step; intro cm hc
  apply (turboShake1BlockW_sound w nf5Tag (sk ++w cm ++w WVec.ofSingle at_ ++w p.scope) poolDomain).step; intro nf hn
  apply (assertEqVec_sound w p.nf nf).step; intro _ en
  apply (assertShiftRightZeroW_sound w at_ (2 * d) hd).step; intro _ lt
  apply (quadMerkleClimbW_sound w d hd at_ cm).step; intro root ⟨ps, len, wf, hr, hi⟩
  refine (assertEqVec_sound w p.root root).weaken fun _ er => ?_
  rw [ho] at hc
  have hn : p.nf.vals w = note5Nullifier (sk.vals w)
      (note5Commit (p.asset.vals w) (p.amount.val w) (ownerRoot5 (pkPrf5 (sk.vals w)) (guard.vals w)) (List.replicate 4 0#64) (salt.vals w))
      (at_.val w) (p.scope.vals w) := by
    rw [en, hn, turboShake1Block32_eq_hash32Lo]; simp [note5Nullifier, hc, List.append_assoc]
  have lt4 : (at_.val w).toNat < 4 ^ d := by rw [four_pow_eq_two_pow]; exact lt
  refine ⟨⟨false, sk.vals w, guard.vals w, p.asset.vals w, p.amount.val w, List.replicate 4 0#64, salt.vals w, at_.val w, sk.vals_length w,
    guard.vals_length w, p.asset.vals_length w, rfl, salt.vals_length w, fun _ => lt4, (fun h => nomatch h), (fun h => nomatch h), hn, rfl,
    fun _ => rfl, fun _ => rfl, fun _ => ⟨ps, len, wf, ?_, ?_⟩⟩, rfl⟩
  · rw [← hc, ← hr, er]
  · rw [← hi, Nat.mod_eq_of_lt lt]

theorem allocNote_sound (w : Nat → Word) : SlabSoundPub w allocNote (fun p => p.words w) (fun _ => True) where
  pub_map s := by simp [allocNote, allocPubVec, allocPubWord, NoteWires.words, WWord.val, List.append_assoc]
  sound := ⟨fun _ _ => trivial⟩

theorem noteM_sound (w : Nat → Word) (d : Nat) (hd : 2 * d < 64) : SlabSoundPub w (noteM d) (fun p => p.words w)
    (fun p => NoteOk d (p.root.vals w) (p.scope.vals w) (p.nf.vals w) (p.asset.vals w) (p.amount.val w)) where
  pub_map s := by
    simp only [noteM, SlabM.run_bind, SlabM.run_pure, noteBodyM_pub]
    exact (allocNote_sound w).pub_map s
  sound := by
    unfold noteM
    apply (allocNote_sound w).sound.step; intro p _
    apply (noteBodyM_sound w d hd p).step; intro _ h
    exact SlabSound.pure w p h

/-- **A satisfying trace is one real note of the ledger**: under the root, of the asset, worth the amount, and with the nullifier that its owner's key gives it. -/
theorem noteCircuit_sound {d : Nat} (hd : 2 * d < 64) {root scope nf asset binding : List Word} {amount : Word} (hr : root.length = 4) (hs : scope.length = 4)
    (hn : nf.length = 4) (ha : asset.length = 4) {w : Nat → Word}
    (sat : (noteCircuit d).Sat (notePublics root scope nf asset amount binding) w) :
    ∃ x : Input d scope, x.anchor = root ∧ x.nf = nf ∧ x.asset = asset ∧ x.value = amount ∧ x.opened.isDummy = false := by
  obtain ⟨hio, ok⟩ := SlabM.run_sound (noteM_sound w d hd) sat
  generalize ((noteM d).run SlabSt.empty).1 = p at hio ok
  simp only [notePublics, NoteWires.words, List.append_assoc] at hio
  obtain ⟨e₁, hio⟩ := List.append_inj hio (by simp [hr])
  obtain ⟨e₂, hio⟩ := List.append_inj hio (by simp [hs])
  obtain ⟨e₃, hio⟩ := List.append_inj hio (by simp [hn])
  obtain ⟨e₄, hio⟩ := List.append_inj hio (by simp [ha])
  simp only [List.cons_append, List.nil_append, List.cons.injEq] at hio
  obtain ⟨e₅, _⟩ := hio
  subst e₁ e₂ e₃ e₄ e₅
  obtain ⟨v, real⟩ := ok
  exact ⟨⟨_, _, _, _, v⟩, rfl, rfl, rfl, rfl, real⟩

/-! ## One leg of a cleared order -/

structure LegWires where
  terms : PubWires
  escrow : WVec 4
  /-- All ones for the goods, zero for the money. -/
  goods : WWord
  amount : WWord
  binding : WVec 4
  toMoney : WVec 4
  toGoods : WVec 4

def LegWires.words (p : LegWires) (w : Nat → Word) : List Word :=
  FlowSelfSettle.PubWires.selfWords p.terms w ++ p.escrow.vals w ++ [p.goods.val w, p.amount.val w] ++ p.binding.vals w

/-- The public words of a leg that leaves: 27. -/
def legPublics (m : Market) (c : Clear) (escrow : List Word) (goods : Bool) (amount : Word) (binding : List Word) : List Word :=
  m.venue ++ m.money ++ m.goods ++ [c.tick, c.price, c.size, c.kBuy, c.kSell] ++ escrow ++ [maskOf goods, amount] ++ binding

def allocLeg : SlabM LegWires := do
  let venue ← allocPubVec 4
  let money ← allocPubVec 4
  let goodsId ← allocPubVec 4
  let tick ← allocPubWord
  let price ← allocPubWord
  let size ← allocPubWord
  let kBuy ← allocPubWord
  let kSell ← allocPubWord
  let escrow ← allocPubVec 4
  let goods ← allocPubWord
  let amount ← allocPubWord
  let binding ← allocPubVec 4
  let into ← allocPrivWord
  let out ← allocPrivWord
  let toMoney ← allocPrivVec 4
  let toGoods ← allocPrivVec 4
  return { terms := { venue, money, goods := goodsId, tick, price, size, kBuy, kSell, into, out }, escrow, goods, amount, binding, toMoney, toGoods }

/-- One of the two notes, opened with its owner's key. -/
def ownedM (p : LegWires) : SlabM Unit := do
  let sk ← allocPrivVec 4
  let guard ← allocPrivVec 4
  let tag ← allocPrivVec 4
  let salt ← allocPrivVec 3
  assertBoolW p.goods
  let asset ← selectMaskVec p.goods p.terms.goods p.terms.money
  let paid ← selectMaskVec p.goods p.toGoods p.toMoney
  let owner ← ownerM sk guard
  let cm ← plainNoteM asset p.amount owner tag salt
  assertEqVec paid cm

def legM : SlabM LegWires := do
  let p ← allocLeg
  bodyM p.terms [⟨p.escrow, p.toMoney, p.toGoods⟩]
  ownedM p
  return p

def legCircuit : SlabCircuit := SlabM.build legM

/-- Whoever has the key `sk` of the owner of the leg has a note of the leg's asset worth `amount`. -/
def Owned (m : Market) (goods : Bool) (amount : Word) (paid : List Word) : Prop :=
  ∃ sk guard salt : List Word, sk.length = 4 ∧ guard.length = 4 ∧ salt.length = 3 ∧
    paid = note5Commit (m.pick goods) amount (ownerRoot5 (pkPrf5 sk) guard) (List.replicate 4 0#64) salt

/-- What a trace says of the public words. -/
def LegOk (m : Market) (c : Clear) (escrow : List Word) (mask amount : Word) : Prop :=
  ∃ goods x y o, mask = maskOf goods ∧ SlotOk m c (escrow, x, y) o ∧ Owned m goods amount (if goods then y else x)

@[simp] theorem ownedM_pub (p : LegWires) (s : SlabSt) : ((ownedM p).run s).2.pubIoRev = s.pubIoRev := by simp [ownedM]

theorem ownedM_sound (w : Nat → Word) (p : LegWires) : SlabSound w (ownedM p)
    (fun _ => ∃ goods, p.goods.val w = maskOf goods ∧ Owned (p.terms.market w) goods (p.amount.val w) (if goods then p.toGoods.vals w else p.toMoney.vals w)) := by
  unfold ownedM
  apply (allocPrivVec_sound w 4).step; intro sk _
  apply (allocPrivVec_sound w 4).step; intro guard _
  apply (allocPrivVec_sound w 4).step; intro tag _
  apply (allocPrivVec_sound w 3).step; intro salt _
  apply (assertBoolW_sound w p.goods).step; intro _ hb
  apply (selectMaskVec_sound w p.goods p.terms.goods p.terms.money).step; intro asset ha
  apply (selectMaskVec_sound w p.goods p.toGoods p.toMoney).step; intro paid hp
  apply (ownerM_sound w sk guard).step; intro owner ho
  apply (plainNoteM_sound w asset p.amount owner tag salt).step; intro cm hc
  refine (assertEqVec_sound w paid cm).weaken fun _ e => ?_
  rw [ho] at hc
  rcases hb with z | o
  · refine ⟨false, z, sk.vals w, guard.vals w, salt.vals w, sk.vals_length w, guard.vals_length w, salt.vals_length w, ?_⟩
    show p.toMoney.vals w = _
    rw [← hp.2 z, e, hc, ha.2 z]; rfl
  · refine ⟨true, o, sk.vals w, guard.vals w, salt.vals w, sk.vals_length w, guard.vals_length w, salt.vals_length w, ?_⟩
    show p.toGoods.vals w = _
    rw [← hp.1 o, e, hc, ha.1 o]; rfl

theorem allocLeg_sound (w : Nat → Word) : SlabSoundPub w allocLeg (fun p => p.words w) (fun _ => True) where
  pub_map s := by simp [allocLeg, allocPubVec, allocPubWord, allocPrivWord, allocPrivVec, LegWires.words, FlowSelfSettle.PubWires.selfWords, WWord.val, List.append_assoc]
  sound := ⟨fun _ _ => trivial⟩

theorem legM_sound (w : Nat → Word) : SlabSoundPub w legM (fun p => p.words w)
    (fun p => LegOk (p.terms.market w) (p.terms.clear w) (p.escrow.vals w) (p.goods.val w) (p.amount.val w)) where
  pub_map s := by
    simp only [legM, SlabM.run_bind, SlabM.run_pure, ownedM_pub, bodyM_pub]
    exact (allocLeg_sound w).pub_map s
  sound := by
    unfold legM
    apply (allocLeg_sound w).sound.step; intro p _
    apply (bodyM_sound w p.terms [⟨p.escrow, p.toMoney, p.toGoods⟩]).step; intro _ ⟨os, ok⟩
    apply (ownedM_sound w p).step; intro _ ⟨g, hg, own⟩
    apply SlabSound.pure
    have e := ok.each
    simp only [List.map_cons, List.map_nil] at e
    cases e with
    | cons h _ => exact ⟨g, _, _, _, hg, h, own⟩

theorem legCircuit_sound {m : Market} {c : Clear} {escrow binding : List Word} {goods : Bool} {amount : Word} (hm : m.Shaped) (he : escrow.length = 4)
    {w : Nat → Word} (sat : legCircuit.Sat (legPublics m c escrow goods amount binding) w) :
    ∃ x y o, SlotOk m c (escrow, x, y) o ∧ Owned m goods amount (if goods then y else x) := by
  obtain ⟨hio, ok⟩ := SlabM.run_sound (legM_sound w) sat
  generalize (legM.run SlabSt.empty).1 = p at hio ok
  simp only [legPublics, LegWires.words, FlowSelfSettle.PubWires.selfWords, List.append_assoc] at hio
  obtain ⟨e₁, hio⟩ := List.append_inj hio (by simp [hm.venue])
  obtain ⟨e₂, hio⟩ := List.append_inj hio (by simp [hm.money])
  obtain ⟨e₃, hio⟩ := List.append_inj hio (by simp [hm.goods])
  obtain ⟨e₄, hio⟩ := List.append_inj hio rfl
  obtain ⟨e₅, hio⟩ := List.append_inj hio (by simp [he])
  simp only [List.cons_append, List.nil_append, List.cons.injEq, and_true] at e₄ hio
  obtain ⟨q₁, q₂, q₃, q₄, q₅⟩ := e₄
  obtain ⟨e₆, e₇, _⟩ := hio
  obtain ⟨mv, mm, mg⟩ := m; obtain ⟨ct, cp, cs, cb, ck⟩ := c
  simp only at e₁ e₂ e₃ q₁ q₂ q₃ q₄ q₅
  subst e₁ e₂ e₃ q₁ q₂ q₃ q₄ q₅ e₅ e₇
  obtain ⟨g, x, y, o, hg, ok, own⟩ := ok
  obtain rfl := maskOf_inj (e₆.trans hg)
  exact ⟨x, y, o, ok, own⟩

/-- What an order is paid of the goods, or of the money. -/
def fillOf (c : Clear) (o : Order) (goods : Bool) : Nat := if goods then (o.mint c).2 else (o.mint c).1
def payeeOf (o : Order) (goods : Bool) : List Word := if goods then o.goodsOwner else o.moneyOwner
def legNote (m : Market) (c : Clear) (o : Order) (goods : Bool) : Opened := if goods then o.paidGoods m c else o.paidMoney m c

/-- **A leg leaves with its fill, and with its owner's key.** For the escrow of `o`, a trace that is accepted has the spend key of whom `o` has that leg paid to, and the
amount is what the rule makes of `o` at the clearing. Otherwise the escrow is the commitment of nothing, or two blocks that were hashed for the two openings collide. -/
theorem leg_is_the_fill {m : Market} {c : Clear} {binding : List Word} {goods : Bool} {amount : Word} (hm : m.Shaped) {o : Order} (ho : o.Shaped)
    {w : Nat → Word} (sat : legCircuit.Sat (legPublics m c (o.note m) goods amount binding) w) :
    (amount.toNat = fillOf c o goods ∧ o.spent c ≤ o.amount.toNat ∧
      ∃ sk guard, sk.length = 4 ∧ guard.length = 4 ∧ payeeOf o goods = ownerRoot5 (pkPrf5 sk) guard) ∨
    o.note m = none4 ∨ (∃ j : Order, TraceCollision (o.queries m ++ j.queries m)) ∨ ∃ z : Opened, TraceCollision [z.query, (legNote m c o goods).query] := by
  obtain ⟨x, y, f, ok, own⟩ := legCircuit_sound hm rfl sat
  cases f with
  | none => exact .inr (.inl (Prod.mk.inj ok).1)
  | some j =>
    obtain ⟨hj, sp, a, b, ha, hb, e⟩ := ok
    obtain ⟨e₁, e⟩ := Prod.mk.inj e
    obtain ⟨e₂, e₃⟩ := Prod.mk.inj e
    rcases Order.note_inj hm ho hj e₁ with rfl | t
    rotate_left
    · exact .inr (.inr (.inl ⟨j, t⟩))
    obtain ⟨sk, guard, salt, l₁, l₂, l₃, own⟩ := own
    have ha' : a = BitVec.ofNat 64 (o.mint c).1 := by rw [← ha, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    have hb' : b = BitVec.ofNat 64 (o.mint c).2 := by rw [← hb, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    let z : Opened := ⟨m.pick goods, amount, ownerRoot5 (pkPrf5 sk) guard, List.replicate 4 0#64, salt⟩
    have hz : z.Shaped := ⟨by cases goods <;> simp [z, Market.pick, hm.money, hm.goods], rfl, rfl, l₃⟩
    have hl : (legNote m c o goods).Shaped := by
      cases goods
      · exact ⟨hm.money, ho.moneyOwner, rfl, ho.saltOut⟩
      · exact ⟨hm.goods, ho.goodsOwner, rfl, ho.saltOut⟩
    have same : z.commit = (legNote m c o goods).commit := by
      cases goods
      · exact own.symm.trans (e₂.trans (by rw [ha']; rfl))
      · exact own.symm.trans (e₃.trans (by rw [hb']; rfl))
    rcases Opened.commit_inj hz hl same with q | t
    · refine .inl ⟨?_, sp, sk, guard, l₁, l₂, ?_⟩
      · have := congrArg Opened.amount q
        cases goods
        · have r : amount = a := this.trans ha'.symm
          rw [r, ha]; rfl
        · have r : amount = b := this.trans hb'.symm
          rw [r, hb]; rfl
      · have := congrArg Opened.owner q
        cases goods <;> exact this.symm
    · exact .inr (.inr (.inr ⟨z, t⟩))

/-- **A keeper's opening is not enough.** Where nobody has a key of whom the leg pays, no trace is accepted for it, or a collision is shown. -/
theorem keeper_has_no_key {m : Market} {c : Clear} {binding : List Word} {goods : Bool} {amount : Word} (hm : m.Shaped) {o : Order} (ho : o.Shaped)
    (nokey : ∀ sk guard, payeeOf o goods ≠ ownerRoot5 (pkPrf5 sk) guard) (live : o.note m ≠ none4)
    {w : Nat → Word} (sat : legCircuit.Sat (legPublics m c (o.note m) goods amount binding) w) :
    (∃ j : Order, TraceCollision (o.queries m ++ j.queries m)) ∨ ∃ z : Opened, TraceCollision [z.query, (legNote m c o goods).query] := by
  rcases leg_is_the_fill hm ho sat with ⟨_, _, sk, guard, _, _, e⟩ | e | t
  · exact absurd e (nokey sk guard)
  · exact absurd e live
  · exact t

/-! ## The circuits that are proved -/

/-- The circuits without the words that are linear in others. A note has one for each depth that the notes' tree has: until it is full, and after it grew. -/
def noteKeyAt (d : Nat) : Option (SlabCircuit × Array Nat) := elimKey (noteCircuit d)
def noteKey : Option (SlabCircuit × Array Nat) := noteKeyAt pool5Depth
def wideNoteKey : Option (SlabCircuit × Array Nat) := noteKeyAt pool5MaxDepth
def legKey : Option (SlabCircuit × Array Nat) := elimKey legCircuit

theorem key_sound {c key : SlabCircuit} {kept : Array Nat} (h : elimKey c = some (key, kept)) {pubIo : List Word} {w : Nat → Word} (sat : key.Sat pubIo w) :
    ∃ v, c.Sat pubIo v :=
  ⟨_, (Dsig.Compiler.SlabLinElim.elimCompact_sound (elimKey_spec h) pubIo w ⟨sat, by simp⟩).1⟩

theorem noteKeyAt_sound {d : Nat} (hd : 2 * d < 64) {key : SlabCircuit} {kept : Array Nat} (h : noteKeyAt d = some (key, kept)) {root scope nf asset binding : List Word} {amount : Word}
    (hr : root.length = 4) (hs : scope.length = 4) (hn : nf.length = 4) (ha : asset.length = 4) {w : Nat → Word}
    (sat : key.Sat (notePublics root scope nf asset amount binding) w) :
    ∃ x : Input d scope, x.anchor = root ∧ x.nf = nf ∧ x.asset = asset ∧ x.value = amount ∧ x.opened.isDummy = false :=
  let ⟨_, v⟩ := key_sound h sat
  noteCircuit_sound hd hr hs hn ha v

theorem legKey_sound {key : SlabCircuit} {kept : Array Nat} (h : legKey = some (key, kept)) {m : Market} {c : Clear} {binding : List Word} {goods : Bool}
    {amount : Word} (hm : m.Shaped) {o : Order} (ho : o.Shaped) {w : Nat → Word} (sat : key.Sat (legPublics m c (o.note m) goods amount binding) w) :
    (amount.toNat = fillOf c o goods ∧ o.spent c ≤ o.amount.toNat ∧
      ∃ sk guard, sk.length = 4 ∧ guard.length = 4 ∧ payeeOf o goods = ownerRoot5 (pkPrf5 sk) guard) ∨
    o.note m = none4 ∨ (∃ j : Order, TraceCollision (o.queries m ++ j.queries m)) ∨ ∃ z : Opened, TraceCollision [z.query, (legNote m c o goods).query] :=
  let ⟨_, v⟩ := key_sound h sat
  leg_is_the_fill hm ho v

end PanZk.Pool.FrozenEscape

#assert_std_axioms
  PanZk.Pool.FrozenEscape.noteCircuit_sound
  PanZk.Pool.FrozenEscape.legCircuit_sound
  PanZk.Pool.FrozenEscape.leg_is_the_fill
  PanZk.Pool.FrozenEscape.keeper_has_no_key
  PanZk.Pool.FrozenEscape.noteKeyAt_sound
  PanZk.Pool.FrozenEscape.legKey_sound
