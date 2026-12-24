-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Pool.NoteLedger
import PanZk.Pool.SwapClearBest
import PanZk.Zkvm.ProofFission.Clmm
import PanZk.Zkvm.SemVmHiddenHvzk
import Dsig.Tactics.KernelDecide

/-!
# Shielded notes swapped against a public pool, many owners at once

An account of a SolanaSquared ledger holds `DRGPOOL5` notes: its balances are the kernel's, its commitment is of the notes. A
*swap* is one leg of it. Each owner proves with its own key that a note of the account becomes an intent note and change
(`pool5SpendCircuit`), for swaps up to a last slot. One more proof (`clearCircuit`) pays the intent notes by payout notes at one rate. What
the two directions do not settle between them is one order to a public pool, in the same transaction, so that the shielded owners and
anybody else trade with one pool. The leg also names the intents that the rate did not reach, by their commitments: nothing of theirs is spent.

* `swap_is_an_act`: the proofs of a swap are a leg of the notes' ledger (`NoteLedger.Act`) that adds up, or something they hashed
  is broken. The notes it makes are the ones whose commitments the leg names.
* `every_owner_is_paid`: whoever finds its intent note among the spent ones of a swap has the payout note beside it, for the amount that the
  rate gives for what was taken, at a rate that meets its limit; `whoever_is_passed_over`: whoever finds it among the others would have been
  paid no more than its limit and `near` units.
* `Shown.priced`: those who give what the pool was given are paid as the account was, to one part in `10,000`, and those who give the other asset
  at least that price less `spread` parts. So whoever clears has no price of its own to give. What the batch is worth is in `SwapClearBest`.
* `shielded_public_amm_zero_inflation`: in a transaction the kernel accepts, of each asset: what the spent notes had is what the new
  ones have, what the pool gained with its fees, what the transaction's other accounts gained, the proposer's fee and the rest.
  `shielded_public_venue_zero_inflation` says it of any `ProofFission.Venue`, `shielded_public_clmm_zero_inflation` of a concentrated-liquidity pool.
* `notes_always_covered`: over any legs, the account's balances cover its unspent notes.
* `layout_views_simulated`: masked messages with the layout of a swap's proofs are simulated from their shapes, whichever those are. The public words
  (`SwapPub.words`) are the net amounts, the rate, the bounds of the rests, roots, nullifiers and commitments. That a commitment or a nullifier
  says nothing of its note is not proved here: it is the hash's, whose block has a salt of 192 bits.

Whoever clears a batch learns the offers. It cannot take from them. What an owner does when its intent is not filled is in
`ShieldedIntentReclaim`.
-/

namespace PanZk.Zkvm.ShieldedPublicLiquidity

open PanZk.Bushel (DeltaVec AssetDelta)
open PanZk.Pool.NoteLedger
open PanZk.Pool.Pool5Spend (pool5SpendCircuit pool5SpendCircuit_sat_implies_valid ValidInput5 ValidOutput5 note5Tag pk5Tag own5Tag pkPrf5)
open PanZk.Pool.PoolSpend (emptyLeaf hash32Lo)
open PanZk.Pool.SwapClear (Intent Pair Rate Border Slot Lot LotOk BackOk ClearOk Each gave got publics clearCircuit clearCircuit_sound termsTag
  filled_or_out_of_reach none4)
open PanZk.Zkvm.SolanaSquared (Asset Key Leg Config Backend L2State Exec native net ofDeltas net_append balanced_net apply clear_some exec_clears flow amounts)

set_option autoImplicit false

/-! ## A swap as its receiver sees it -/

/-- An asset's id inside a note. -/
def noteAsset (a : Asset) : List Word := [a, 0#64, 0#64, 0#64]

/-- Lamports and the account's token. -/
def pairOf (tok : Asset) : Pair := ⟨noteAsset native, noteAsset tok⟩

theorem pairOf_ne {tok : Asset} (h : tok ≠ native) : (pairOf tok).a ≠ (pairOf tok).b := fun e => h (List.cons.inj e).1.symm

/-- The public words of a spend that are its own. -/
structure SpendPub where
  anchor : List Word
  nf₀ : List Word
  nf₁ : List Word
  intent : List Word
  keep₀ : List Word
  keep₁ : List Word
  /-- The last slot of a swap that may take it. -/
  untilSlot : Nat

structure SpendPub.Shaped (x : SpendPub) : Prop where
  anchor : x.anchor.length = 4
  nf₀ : x.nf₀.length = 4
  nf₁ : x.nf₁.length = 4
  intent : x.intent.length = 4
  keep₀ : x.keep₀.length = 4
  keep₁ : x.keep₁.length = 4

/-- Nothing leaves the notes by a spend of a swap, and what it is bound to is the account's. -/
def SpendPub.words (scope binding : List Word) (x : SpendPub) : List Word :=
  x.anchor ++ scope ++ x.nf₀ ++ x.nf₁ ++ x.intent ++ x.keep₀ ++ x.keep₁ ++ none4 ++ [0#64] ++ binding

/-- A swap: its spends and their payout notes, the intents it passed over, the note of what is left of its first intent, the lamports and tokens
the account moves, and the rate. Of the account's key are the bounds of the rests, how far the rate may be from the limit of what is not filled,
how far from the account's own trade, and the least it trades with the pool: the price of a few units is all rounding
(`Example.tooth_price_of_a_dust_order`). -/
structure SwapPub where
  spends : List SpendPub
  payouts : List (List Word)
  passed : List (List Word)
  back : List Word
  lam : Int
  tok : Int
  rate : Rate
  slack : Word × Word
  near : Word
  spread : Nat
  floor : Nat

def border (n : Int) (slack : Word) : Border := ⟨BitVec.ofNat 64 n.toNat, BitVec.ofNat 64 (-n).toNat, slack⟩

/-- `y` for `x` is no less than `gotten` for `gave`, but for `off` parts of `10,000`. -/
def AsGood (off gave gotten x y : Nat) : Prop := gotten * x * (ProofFission.parts - off) ≤ y * gave * ProofFission.parts

/-- Both directions are paid at the account's own trade: who gives what the pool was given, to one part, and the others to `spread` parts. -/
def SwapPub.Priced (s : SwapPub) : Prop :=
  s.lam < 0 ∧ 0 < s.tok ∧ AsGood 1 s.lam.natAbs s.tok.natAbs s.rate.a.toNat s.rate.b.toNat ∧
      AsGood s.spread s.tok.natAbs s.lam.natAbs s.rate.d.toNat s.rate.c.toNat ∨
    s.tok < 0 ∧ 0 < s.lam ∧ AsGood 1 s.tok.natAbs s.lam.natAbs s.rate.d.toNat s.rate.c.toNat ∧
      AsGood s.spread s.lam.natAbs s.tok.natAbs s.rate.a.toNat s.rate.b.toNat

def SwapPub.slots (s : SwapPub) (n : Nat) : List Slot :=
  (s.spends.zip s.payouts).map (fun x => (x.1.intent, x.2)) ++ (s.passed.map (·, none4) ++ List.replicate (n - s.spends.length - s.passed.length) (none4, none4))

/-- The clearing's public words. -/
def SwapPub.words (s : SwapPub) (token : Asset) (n : Nat) : List Word :=
  publics (pairOf token) s.rate s.near (border s.lam s.slack.1) (border s.tok s.slack.2) s.back (s.slots n)

/-- **What a receiver checked** at `slot`: a proof of each spend and one of the clearing, each of a satisfying trace. `d` is the tree's depth, `n`
the clearing's slots, and `bind` what a spend is bound to for its last slot. -/
structure Shown (d n : Nat) (token : Asset) (scope : List Word) (bind : Nat → List Word) (slot : Nat) (s : SwapPub) : Prop where
  sized : s.payouts.length = s.spends.length ∧ s.spends.length + s.passed.length ≤ n ∧ s.spends ≠ []
  shaped : (∀ x ∈ s.spends, x.Shaped) ∧ (∀ y ∈ s.payouts, y.length = 4) ∧ (∀ y ∈ s.passed, y.length = 4) ∧ s.back.length = 4
  /-- The tree takes no note of the empty leaf's commitment. -/
  notes : ∀ y ∈ s.payouts, y ≠ none4
  lengths : scope.length = 4 ∧ ∀ u, (bind u).length = 4
  inTime : ∀ x ∈ s.spends, slot ≤ x.untilSlot
  amounts : s.lam.natAbs < 2 ^ 63 ∧ s.tok.natAbs < 2 ^ 63
  floor : s.floor ≤ s.lam.natAbs ∧ s.floor ≤ s.tok.natAbs
  priced : s.Priced
  /-- What lies between the two rates is the account's. -/
  one : s.rate.b.toNat * s.rate.c.toNat ≤ s.rate.a.toNat * s.rate.d.toNat
  spend : ∀ x ∈ s.spends, ∃ w, (pool5SpendCircuit d).Sat (x.words scope (bind x.untilSlot)) w
  clear : ∃ w, (clearCircuit n).Sat (s.words token n) w

theorem SwapPub.slots_shapes {d n : Nat} {token : Asset} {scope : List Word} {bind : Nat → List Word} {slot : Nat} {s : SwapPub}
    (h : Shown d n token scope bind slot s) : PanZk.Pool.SwapClear.Shapes n (pairOf token) s.back (s.slots n) where
  a := rfl
  b := rfl
  back := h.shaped.2.2.2
  slots := by
    have := h.sized
    simp only [SwapPub.slots, List.length_append, List.length_map, List.length_zip, List.length_replicate]; omega
  each x hx := by
    rcases List.mem_append.1 hx with hx | hx
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
      exact ⟨(h.shaped.1 _ (List.of_mem_zip hy).1).intent, h.shaped.2.1 _ (List.of_mem_zip hy).2⟩
    · rcases List.mem_append.1 hx with hx | hx
      · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx; exact ⟨h.shaped.2.2.1 _ hy, rfl⟩
      · rw [List.eq_of_mem_replicate hx]; exact ⟨rfl, rfl⟩

/-- The clearing's trace, opened. -/
theorem Shown.opens {d n : Nat} {token : Asset} {scope : List Word} {bind : Nat → List Word} {slot : Nat} {s : SwapPub}
    (h : Shown d n token scope bind slot s) :
    ∃ fs, ClearOk (pairOf token) s.rate s.near.toNat (border s.lam s.slack.1) (border s.tok s.slack.2) s.back (s.slots n) fs := by
  obtain ⟨w, sat⟩ := h.clear
  have sh := SwapPub.slots_shapes h
  exact clearCircuit_sound sh.a sh.b sh.back sh.slots sh.each sat

/-! ## A spend, opened -/

variable {d : Nat} {scope : List Word}

structure SpendOpen (d : Nat) (scope : List Word) where
  in₀ : Input d scope
  in₁ : Input d scope
  intent : Note
  keep₀ : Note
  keep₁ : Note

structure SpendOpen.Of (x : SpendPub) (o : SpendOpen d scope) : Prop where
  anchors : o.in₀.anchor = x.anchor ∧ o.in₁.anchor = x.anchor
  nfs : o.in₀.nf = x.nf₀ ∧ o.in₁.nf = x.nf₁
  cms : o.intent.cm = x.intent ∧ o.keep₀.cm = x.keep₀ ∧ o.keep₁.cm = x.keep₁
  shaped : o.intent.Shaped ∧ o.keep₀.Shaped ∧ o.keep₁.Shaped
  assets : o.in₀.asset = o.intent.asset ∧ o.in₁.asset = o.intent.asset ∧ o.keep₀.asset = o.intent.asset ∧ o.keep₁.asset = o.intent.asset
  value : o.in₀.value.toNat + o.in₁.value.toNat = o.intent.amount.toNat + o.keep₀.amount.toNat + o.keep₁.amount.toNat

theorem spend_opens (hd : 2 * d < 64) {binding : List Word} {x : SpendPub} (hx : x.Shaped) (hs : scope.length = 4) (hb : binding.length = 4)
    {w : Nat → Word} (sat : (pool5SpendCircuit d).Sat (x.words scope binding) w) : ∃ o : SpendOpen d scope, SpendOpen.Of x o := by
  obtain ⟨as, e₀, e₁, o₀, o₁, o₂, ha, ⟨v₀, _⟩, ⟨v₁, _⟩, ⟨y₀⟩, ⟨y₁⟩, ⟨y₂⟩, bal, _, _⟩ :=
    pool5SpendCircuit_sat_implies_valid d hd x.anchor scope x.nf₀ x.nf₁ x.intent x.keep₀ x.keep₁ none4 binding 0#64 hx.anchor hs hx.nf₀
      hx.nf₁ hx.intent hx.keep₀ hx.keep₁ rfl hb w sat
  refine ⟨⟨⟨x.anchor, x.nf₀, as, e₀, v₀⟩, ⟨x.anchor, x.nf₁, as, e₁, v₁⟩, ⟨as, o₀, y₀.owner, y₀.appTag, y₀.salt⟩,
    ⟨as, o₁, y₁.owner, y₁.appTag, y₁.salt⟩, ⟨as, o₂, y₂.owner, y₂.appTag, y₂.salt⟩⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨y₀.hcm.symm, y₁.hcm.symm, y₂.hcm.symm⟩,
    ⟨⟨ha, y₀.howner, y₀.happ, y₀.hsalt⟩, ⟨ha, y₁.howner, y₁.happ, y₁.hsalt⟩, ⟨ha, y₂.howner, y₂.happ, y₂.hsalt⟩⟩, ⟨rfl, rfl, rfl, rfl⟩, ?_⟩
  simpa using bal

theorem spends_open (hd : 2 * d < 64) {bind : Nat → List Word} (hs : scope.length = 4) (hb : ∀ u, (bind u).length = 4) : ∀ {l : List SpendPub},
    (∀ x ∈ l, x.Shaped) → (∀ x ∈ l, ∃ w, (pool5SpendCircuit d).Sat (x.words scope (bind x.untilSlot)) w) → ∃ os : List (SpendOpen d scope), Each SpendOpen.Of l os
  | [], _, _ => ⟨[], .nil⟩
  | x :: l, hl, sat => by
    obtain ⟨w, h⟩ := sat x List.mem_cons_self
    obtain ⟨o, ho⟩ := spend_opens hd (hl x List.mem_cons_self) hs (hb _) h
    obtain ⟨os, h⟩ := spends_open hd hs hb (fun y m => hl y (List.mem_cons_of_mem _ m)) fun y m => sat y (List.mem_cons_of_mem _ m)
    exact ⟨o :: os, .cons ho h⟩

/-- What a spend's trace hashed. -/
structure SpendOpen.Hashed (Q : Asked) (o : SpendOpen d scope) : Prop where
  in₀ : o.in₀.Hashed Q
  in₁ : o.in₁.Hashed Q
  intent : Q note5Tag o.intent.block
  keep₀ : Q note5Tag o.keep₀.block
  keep₁ : Q note5Tag o.keep₁.block

/-! ## Intents as notes -/

def asNote (p : Pair) (i : Intent) : Note := ⟨p.pick i.gives, i.amount, i.owner, termsTag i.owner i.least i.saltOut (p.pick (!i.gives)), i.saltIn⟩
def payNote (p : Pair) (i : Intent) (paid : Word) : Note := ⟨p.pick (!i.gives), paid, i.owner, none4, i.saltOut⟩
def leftNote (p : Pair) (i : Intent) (take : Word) : Note := ⟨p.pick i.gives, i.amount - take, i.owner, none4, i.saltIn⟩

theorem asNote_cm (p : Pair) (i : Intent) : (asNote p i).cm = i.note p := rfl
theorem payNote_cm (p : Pair) (i : Intent) (paid : Word) : (payNote p i paid).cm = i.payout p paid := rfl
theorem leftNote_cm (p : Pair) (i : Intent) (take : Word) : (leftNote p i take).cm = i.back p (i.amount - take) := rfl

/-- What the clearing's trace hashed of its notes: a slot's intent, its payout, and of the first slot what is left. -/
structure ClearHashed (Q : Asked) (p : Pair) (fs : List Lot) : Prop where
  filled : ∀ i take paid, Lot.filled i take paid ∈ fs → Q note5Tag (asNote p i).block ∧ Q note5Tag (payNote p i paid).block
  passed : ∀ i, Lot.passed i ∈ fs → Q note5Tag (asNote p i).block
  left : ∀ i take paid, fs.head? = some (.filled i take paid) → Q note5Tag (leftNote p i take).block

theorem asNote_shaped {p : Pair} (ha : p.a.length = 4) (hb : p.b.length = 4) {i : Intent} (h : i.Shaped) : (asNote p i).Shaped :=
  ⟨PanZk.Pool.SwapClear.Pair.pick_length ha hb _, h.1, rfl, h.2.1⟩
theorem payNote_shaped {p : Pair} (ha : p.a.length = 4) (hb : p.b.length = 4) {i : Intent} (h : i.Shaped) (paid : Word) : (payNote p i paid).Shaped :=
  ⟨PanZk.Pool.SwapClear.Pair.pick_length ha hb _, h.1, rfl, h.2.2⟩
theorem leftNote_shaped {p : Pair} (ha : p.a.length = 4) (hb : p.b.length = 4) {i : Intent} (h : i.Shaped) (take : Word) : (leftNote p i take).Shaped :=
  ⟨PanZk.Pool.SwapClear.Pair.pick_length ha hb _, h.1, rfl, h.2.1⟩

/-- An intent that was filled, what was taken of it and what it was paid. -/
structure Deal where
  intent : Intent
  take : Word
  paid : Word

def Deal.lot (x : Deal) : Lot := .filled x.intent x.take x.paid

/-- Slots without a payout fill nothing: they give nothing and are paid nothing. -/
theorem unpaid_slots {Q : Asked} {p : Pair} {r : Rate} {near : Nat} : ∀ {ss : List Slot} {fs : List Lot}, Each (LotOk p r near) ss fs →
    (∀ s ∈ ss, s.2 = none4) → (∀ i take paid, Lot.filled i take paid ∈ fs → Q note5Tag (payNote p i paid).block) →
    (∀ b, gave b fs = 0 ∧ got b fs = 0) ∨ Collide Q
  | _, _, .nil, _, _ => .inl fun _ => ⟨rfl, rfl⟩
  | s :: _, f :: fs, .cons h t, hs, hq => by
    rcases unpaid_slots t (fun x m => hs x (List.mem_cons_of_mem _ m)) (fun i k n m => hq i k n (List.mem_cons_of_mem _ m)) with e | c
    rotate_left
    · exact .inr c
    cases f with
    | empty => exact .inl e
    | passed i => exact .inl e
    | filled i take paid =>
      refine .inr (.inr ⟨_, _, hq i take paid List.mem_cons_self, ?_⟩)
      have : s.2 = i.payout p paid := by have := h.2.1; rw [this]
      exact this.symm.trans (hs s List.mem_cons_self)

/-- The lots of a list of slots in two parts are in two parts. -/
theorem Each.split {A B : Type} {P : A → B → Prop} : ∀ {l l' : List A} {m : List B}, Each P (l ++ l') m → ∃ m₁ m₂, m = m₁ ++ m₂ ∧ Each P l m₁ ∧ Each P l' m₂
  | [], _, m, h => ⟨[], m, rfl, .nil, h⟩
  | _ :: _, _, _ :: _, .cons h t => by
    obtain ⟨m₁, m₂, rfl, h₁, h₂⟩ := Each.split t
    exact ⟨_ :: m₁, m₂, rfl, .cons h h₁, h₂⟩

/-- Every spend's intent was filled: by the intent the spend made. -/
theorem spends_match {Q : Asked} {p : Pair} {r : Rate} {near : Nat} (ha : p.a.length = 4) (hb : p.b.length = 4) : ∀ {xs : List SpendPub}
    {os : List (SpendOpen d scope)} {ys : List (List Word)} {fs : List Lot}, Each SpendOpen.Of xs os → ys.length = xs.length →
    Each (LotOk p r near) ((xs.zip ys).map (fun x => (x.1.intent, x.2))) fs → (∀ y ∈ ys, y ≠ none4) → (∀ o ∈ os, o.Hashed Q) →
    (∀ i take paid, Lot.filled i take paid ∈ fs → Q note5Tag (asNote p i).block) →
    (∃ ps : List Deal, fs = ps.map Deal.lot ∧ os.map (·.intent) = ps.map (asNote p ·.intent) ∧ ys = ps.map (fun x => (payNote p x.intent x.paid).cm) ∧
      ∀ x ∈ ps, x.intent.Shaped) ∨ Collide Q
  | [], _, [], fs, .nil, _, h, _, _, _ => by
    simp only [List.zip_nil_left, List.map_nil] at h
    cases h; exact .inl ⟨[], rfl, rfl, rfl, fun _ h => absurd h List.not_mem_nil⟩
  | x :: xs, o :: os, y :: ys, f :: fs, .cons ho hos, len, .cons h t, hy, ho', hq => by
    have rest := spends_match ha hb hos (Nat.succ.inj len) t (fun y m => hy y (List.mem_cons_of_mem _ m)) (fun o m => ho' o (List.mem_cons_of_mem _ m))
      (fun i k n m => hq i k n (List.mem_cons_of_mem _ m))
    rcases rest with ⟨ps, e₁, e₂, e₃, sh⟩ | c
    rotate_left
    · exact .inr c
    have ny := hy y List.mem_cons_self
    cases f with
    | empty => exact absurd (Prod.mk.inj h).2 ny
    | passed i => exact absurd (Prod.mk.inj h.2.1).2 ny
    | filled i take paid =>
      obtain ⟨hi, e, _⟩ := h
      obtain ⟨ei, ey⟩ := Prod.mk.inj e
      rcases Note.cm_inj ho.shaped.1 (asNote_shaped ha hb hi) (ho' o List.mem_cons_self).intent (hq i take paid List.mem_cons_self) (ho.cms.1.trans ei)
        with same | c
      rotate_left
      · exact .inr c
      refine .inl ⟨⟨i, take, paid⟩ :: ps, by rw [e₁]; rfl, ?_, ?_, fun z hz => ?_⟩
      · rw [List.map_cons, List.map_cons, same, e₂]
      · rw [List.map_cons, ← e₃]; exact congrArg (· :: ys) ey
      · rcases List.mem_cons.1 hz with rfl | hz
        · exact hi
        · exact sh z hz

/-! ## The sums -/

theorem pick_eq {p : Pair} (ne : p.a ≠ p.b) (b c : Bool) : p.pick b = p.pick c ↔ b = c := by
  cases b <;> cases c <;> simp [Pair.pick, ne, Ne.symm ne]

theorem gave_append (b : Bool) : ∀ l m : List Lot, gave b (l ++ m) = gave b l + gave b m
  | [], m => by simp [gave]
  | f :: l, m => by cases f <;> simp only [List.cons_append, gave, gave_append b l m] <;> omega
theorem got_append (b : Bool) : ∀ l m : List Lot, got b (l ++ m) = got b l + got b m
  | [], m => by simp [got]
  | f :: l, m => by cases f <;> simp only [List.cons_append, got, got_append b l m] <;> omega

theorem total_cons (a : List Word) (n : Note) (l : List Note) : total a (n :: l) = (if n.asset = a then n.amount.toNat else 0) + total a l := rfl
theorem gave_deal (b : Bool) (x : Deal) (l : List Lot) : gave b (x.lot :: l) = (if x.intent.gives = b then x.take.toNat else 0) + gave b l := rfl

theorem gave_total {p : Pair} (ne : p.a ≠ p.b) (b : Bool) : ∀ ps : List Deal, (∀ x ∈ ps, x.take = x.intent.amount) →
    gave b (ps.map Deal.lot) = total (p.pick b) (ps.map (asNote p ·.intent))
  | [], _ => rfl
  | x :: ps, h => by
    rw [List.map_cons, List.map_cons, gave_deal, total_cons, h x List.mem_cons_self, gave_total ne b ps fun x m => h x (List.mem_cons_of_mem _ m)]
    simp only [asNote, pick_eq ne]

/-- What the first intent gives is what was taken of it and what is left. -/
theorem gave_total_first {p : Pair} (ne : p.a ≠ p.b) (b : Bool) {i : Intent} {take paid : Word} (le : take.toNat ≤ i.amount.toNat) (ps : List Deal)
    (h : ∀ x ∈ ps, x.take = x.intent.amount) : gave b ((⟨i, take, paid⟩ :: ps).map Deal.lot) + total (p.pick b) [leftNote p i take] =
      total (p.pick b) ((⟨i, take, paid⟩ :: ps).map (asNote p ·.intent)) := by
  have s : (i.amount - take).toNat = i.amount.toNat - take.toNat := BitVec.toNat_sub_of_le (BitVec.le_def.2 le)
  rw [List.map_cons, List.map_cons, gave_deal, total_cons, total_cons, gave_total ne b ps h]
  simp only [asNote, leftNote, pick_eq ne, s, total]
  split <;> omega

theorem got_total {p : Pair} (ne : p.a ≠ p.b) (b : Bool) : ∀ ps : List Deal,
    got b (ps.map Deal.lot) = total (p.pick b) (ps.map fun x => payNote p x.intent x.paid)
  | [] => rfl
  | ⟨i, take, paid⟩ :: ps => by
    have ih := got_total ne b ps
    simp only [List.map_cons, Deal.lot, got, total, payNote, pick_eq ne] at ih ⊢
    rw [ih]
    congr 1
    cases i.gives <;> cases b <;> simp

theorem total_other {p : Pair} {a : List Word} (na : a ≠ p.a) (nb : a ≠ p.b) (l : List Note) (h : ∀ n ∈ l, ∃ b, n.asset = p.pick b) : total a l = 0 := by
  induction l with
  | nil => rfl
  | cons n l ih =>
    obtain ⟨b, e⟩ := h n List.mem_cons_self
    have : n.asset ≠ a := by rw [e]; cases b <;> intro q <;> first | exact na q.symm | exact nb q.symm
    simp only [total, this, ite_false, ih fun m hm => h m (List.mem_cons_of_mem _ hm)]

theorem total_intents (a : List Word) : ∀ {xs : List SpendPub} {os : List (SpendOpen d scope)}, Each SpendOpen.Of xs os →
    taken a (os.flatMap fun o => [o.in₀, o.in₁]) = total a (os.map (·.intent)) + total a (os.flatMap fun o => [o.keep₀, o.keep₁])
  | _, _, .nil => rfl
  | _, o :: os, .cons h t => by
    have ih := total_intents a t
    obtain ⟨a₀, a₁, k₀, k₁⟩ := h.assets
    have := h.value
    simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.map_cons, taken, total, a₀, a₁, k₀, k₁] at ih ⊢
    rw [ih]; split <;> omega

/-! ## A swap is a leg of the notes' ledger -/

/-- What the account moves, by asset. -/
def movedOf (p : Pair) (lam tok : Int) (a : List Word) : Int := if a = p.a then lam else if a = p.b then tok else 0

/-- What rounding leaves, by asset. -/
def restOf (p : Pair) (x y : Nat) (a : List Word) : Nat := if a = p.a then x else if a = p.b then y else 0

theorem restOf_a {p : Pair} {x y : Nat} : restOf p x y p.a = x := by simp [restOf]
theorem restOf_b {p : Pair} (ne : p.a ≠ p.b) {x y : Nat} : restOf p x y p.b = y := by simp [restOf, Ne.symm ne]
theorem restOf_other {p : Pair} {x y : Nat} {a : List Word} (na : a ≠ p.a) (nb : a ≠ p.b) : restOf p x y a = 0 := by simp [restOf, na, nb]

theorem border_even {n : Int} {slack : Word} (h : n.natAbs < 2 ^ 63) {x y : Nat} (e : (border n slack).even x y) :
    ∃ rest : Nat, rest ≤ slack.toNat ∧ (x : Int) + n = y + rest := by
  obtain ⟨rest, le, e⟩ := e
  refine ⟨rest, le, ?_⟩
  simp only [border, BitVec.toNat_ofNat] at e
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at e
  omega

/-- The notes a swap makes, as its leg names them: the payouts, what is left of the first intent, then each spend's change. -/
def SwapPub.made (s : SwapPub) : List (List Word) := s.payouts ++ s.back :: s.spends.flatMap fun x => [x.keep₀, x.keep₁]

theorem keeps_cm : ∀ {xs : List SpendPub} {os : List (SpendOpen d scope)}, Each SpendOpen.Of xs os →
    (os.flatMap fun o => [o.keep₀, o.keep₁]).map Note.cm = xs.flatMap fun x => [x.keep₀, x.keep₁]
  | _, _, .nil => rfl
  | x :: xs, o :: os, .cons h t => by
    simp only [List.flatMap_cons, List.map_append, keeps_cm t, List.map_cons, List.map_nil, h.cms.2.1, h.cms.2.2]

/-- The leg of the notes' ledger that a swap is. -/
structure IsSwap (p : Pair) (s : SwapPub) (os : List (SpendOpen d scope)) (t : Act d scope) : Prop where
  ins : t.ins = os.flatMap fun o => [o.in₀, o.in₁]
  made : t.outs.map Note.cm = s.made
  moved : t.moved = movedOf p s.lam s.tok
  even : t.Even
  /-- No asset but the two is touched, and what rounding leaves is within the bounds. -/
  rest : t.rest p.a ≤ s.slack.1.toNat ∧ t.rest p.b ≤ s.slack.2.toNat ∧ ∀ a, a ≠ p.a → a ≠ p.b → t.rest a = 0

/-- **The proofs of a swap are a leg that adds up.** The traces have openings of every spend and intents of every slot; and for whatever
blocks `Q` cover what they hashed, the leg they make conserves every asset, or `Q` has a collision. -/
theorem swap_is_an_act (hd : 2 * d < 64) {n : Nat} {token : Asset} (ne : token ≠ native) {bind : Nat → List Word} {slot : Nat} {s : SwapPub}
    (h : Shown d n token scope bind slot s) : ∃ (os : List (SpendOpen d scope)) (fs : List Lot),
      Each SpendOpen.Of s.spends os ∧
      ClearOk (pairOf token) s.rate s.near.toNat (border s.lam s.slack.1) (border s.tok s.slack.2) s.back (s.slots n) fs ∧
      ∀ Q : Asked, (∀ o ∈ os, o.Hashed Q) → ClearHashed Q (pairOf token) fs →
        (∃ t : Act d scope, IsSwap (pairOf token) s os t ∧ t.Hashed Q) ∨ Collide Q := by
  obtain ⟨os, ho⟩ := spends_open hd h.lengths.1 h.lengths.2 h.shaped.1 h.spend
  obtain ⟨fs, ok⟩ := h.opens
  have pa : (pairOf token).a.length = 4 := rfl
  have pb : (pairOf token).b.length = 4 := rfl
  have np := pairOf_ne ne
  refine ⟨os, fs, ho, ok, fun Q hq hc => ?_⟩
  obtain ⟨fs₁, fs₂, e, h₁, h₂⟩ := Each.split ok.each
  subst e
  rcases unpaid_slots (Q := Q) h₂ (fun x hx => by
      rcases List.mem_append.1 hx with hx | hx
      · obtain ⟨y, _, rfl⟩ := List.mem_map.1 hx; rfl
      · rw [List.eq_of_mem_replicate hx]) (fun i k m hm => (hc.filled i k m (List.mem_append_right _ hm)).2) with nothing | c
  rotate_left
  · exact .inr c
  rcases spends_match (Q := Q) pa pb ho h.sized.1 h₁ h.notes hq (fun i k m hm => (hc.filled i k m (List.mem_append_left _ hm)).1) with ⟨ps, rfl, e₂, e₃, sh⟩ | c
  rotate_left
  · exact .inr c
  -- There is a first spend, so a first intent, and what is left of it.
  cases ps with
  | nil =>
    have := h.sized
    rw [e₃] at this
    exact absurd (List.eq_nil_of_length_eq_zero this.1.symm) this.2.2
  | cons x ps =>
  obtain ⟨i, take, paid⟩ := x
  have whole : ∀ x ∈ ps, x.take = x.intent.amount := fun x m => ok.whole x.lot (List.mem_append_left _ (List.mem_map_of_mem m))
  obtain ⟨left, parts, eb⟩ : ∃ left : Word, take.toNat + left.toNat = i.amount.toNat ∧ s.back = i.back (pairOf token) left := ok.back _ rfl
  have le : take.toNat ≤ i.amount.toNat := by omega
  obtain rfl : left = i.amount - take := BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_sub_of_le (BitVec.le_def.2 le)]; omega)
  have eb : s.back = (leftNote (pairOf token) i take).cm := eb
  have ea' := ok.evenA
  have eb' := ok.evenB
  rw [gave_append, got_append, (nothing _).1, (nothing _).2, got_total np] at ea' eb'
  have ga := gave_total_first np false (paid := paid) le ps whole
  have gb := gave_total_first np true (paid := paid) le ps whole
  obtain ⟨ra, la, ea⟩ := border_even h.amounts.1 ea'
  obtain ⟨rb, lb, eb₁⟩ := border_even h.amounts.2 eb'
  clear ea' eb'
  let t : Act d scope :=
    { ins := os.flatMap fun o => [o.in₀, o.in₁]
      outs := (⟨i, take, paid⟩ :: ps : List Deal).map (fun x => payNote (pairOf token) x.intent x.paid) ++ leftNote (pairOf token) i take :: os.flatMap fun o => [o.keep₀, o.keep₁]
      moved := movedOf (pairOf token) s.lam s.tok
      rest := restOf (pairOf token) ra rb }
  refine .inl ⟨t, ⟨rfl, ?_, rfl, fun a => ?_, ?_, ?_, fun a na nb => ?_⟩, fun x hx => ?_, fun m hm => ?_⟩
  · show (_ ++ _ : List Note).map Note.cm = _
    rw [List.map_append, SwapPub.made, e₃, eb, ← keeps_cm ho, List.map_map]; rfl
  · show (taken a _ : Int) + movedOf _ _ _ a = total a (_ ++ _) + (restOf _ ra rb a : Int)
    have cons : ∀ (m : Note) (l : List Note), total a (m :: l) = total a [m] + total a l := fun m l => by simp only [total]; omega
    rw [total_intents a ho, total_append, cons, e₂]
    unfold movedOf restOf
    by_cases ha : a = (pairOf token).a
    · subst ha
      simp only [ite_true]
      have : (pairOf token).pick false = (pairOf token).a := rfl
      rw [this] at ea ga; omega
    · by_cases hb : a = (pairOf token).b
      · subst hb
        simp only [ha, ite_false, ite_true]
        have : (pairOf token).pick true = (pairOf token).b := rfl
        rw [this] at eb₁ gb; omega
      · simp only [ha, hb, ite_false]
        have z₁ := total_other ha hb ((⟨i, take, paid⟩ :: ps : List Deal).map (asNote (pairOf token) ·.intent)) fun m hm => by
          obtain ⟨x, _, rfl⟩ := List.mem_map.1 hm; exact ⟨_, rfl⟩
        have z₂ := total_other ha hb ((⟨i, take, paid⟩ :: ps : List Deal).map fun x => payNote (pairOf token) x.intent x.paid) fun m hm => by
          obtain ⟨x, _, rfl⟩ := List.mem_map.1 hm; exact ⟨_, rfl⟩
        have z₃ := total_other ha hb [leftNote (pairOf token) i take] fun m hm => by
          rw [List.mem_singleton.1 hm]; exact ⟨_, rfl⟩
        rw [z₁, z₂, z₃]; omega
  · exact Nat.le_trans (Nat.le_of_eq (restOf_a (p := pairOf token) (x := ra) (y := rb))) la
  · exact Nat.le_trans (Nat.le_of_eq (restOf_b np (x := ra) (y := rb))) lb
  · exact restOf_other na nb
  · obtain ⟨o, mo, hx⟩ := List.mem_flatMap.1 hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact (hq o mo).in₀
    · exact (hq o mo).in₁
  · rcases List.mem_append.1 hm with hm | hm
    · obtain ⟨x, mx, rfl⟩ := List.mem_map.1 hm
      exact ⟨payNote_shaped pa pb (sh x mx) _, (hc.filled x.intent x.take x.paid (List.mem_append_left _ (List.mem_map_of_mem (f := Deal.lot) mx))).2⟩
    · rcases List.mem_cons.1 hm with rfl | hm
      · exact ⟨leftNote_shaped pa pb (sh _ List.mem_cons_self) _, hc.left i take paid rfl⟩
      obtain ⟨o, mo, hm⟩ := List.mem_flatMap.1 hm
      have shaped : ∀ {xs : List SpendPub} {os : List (SpendOpen d scope)}, Each SpendOpen.Of xs os → ∀ o ∈ os, o.keep₀.Shaped ∧ o.keep₁.Shaped := by
        intro xs os h
        induction h with
        | nil => intro o h; cases h
        | cons h _ ih =>
          intro o m
          rcases List.mem_cons.1 m with rfl | m
          · exact h.shaped.2
          · exact ih o m
      have so := shaped ho o mo
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl
      · exact ⟨so.1, (hq o mo).keep₀⟩
      · exact ⟨so.2, (hq o mo).keep₁⟩

/-! ## What each owner has -/

/-- **An owner whose intent is spent is paid**: by the note beside it, of its owner and salt, at the rate, for what was taken of it. For all of it
the rate pays at least its limit; and all of it was taken, or the rate is within `near` units of the limit and the rest is its owner's in
the note `back`. Otherwise its commitment is the empty one, or blocks of its intent and of the trace's collide. -/
theorem every_owner_is_paid {d n : Nat} {token : Asset} (ne : token ≠ native) {bind : Nat → List Word} {slot : Nat} {s : SwapPub}
    (h : Shown d n token scope bind slot s) {i : Intent} (hi : i.Shaped) {x : SpendPub} {y : List Word} (mem : (x, y) ∈ s.spends.zip s.payouts)
    (mine : x.intent = i.note (pairOf token)) :
    (∃ take paid : Word, y = i.payout (pairOf token) paid ∧ paid.toNat = s.rate.pays i.gives take.toNat ∧
        i.least.toNat ≤ s.rate.pays i.gives i.amount.toNat ∧ (take = i.amount ∨ take.toNat ≤ i.amount.toNat ∧
          s.rate.pays i.gives i.amount.toNat ≤ i.least.toNat + s.near.toNat ∧ s.back = i.back (pairOf token) (i.amount - take))) ∨
      i.note (pairOf token) = none4 ∨
      ∃ j : Intent, PanZk.Pool.PoolSpend.TraceCollision (i.queries (pairOf token) ++ j.queries (pairOf token)) := by
  obtain ⟨fs, ok⟩ := h.opens
  have slot : (i.note (pairOf token), y) ∈ s.slots n := List.mem_append_left _ (List.mem_map.2 ⟨(x, y), mem, by rw [mine]⟩)
  rcases filled_or_out_of_reach rfl rfl (pairOf_ne ne) ok hi slot with ⟨take, paid, mf, e, hp, le, hl, w⟩ | ⟨z, _⟩ | c
  · refine .inl ⟨take, paid, e, hp, hl, ?_⟩
    by_cases all : take = i.amount
    · exact .inl all
    · -- Only the first is filled in part.
      cases fs with
      | nil => cases mf
      | cons f fs =>
        rcases List.mem_cons.1 mf with rfl | mf
        · obtain ⟨left, parts, eb⟩ := ok.back _ rfl
          obtain rfl : left = i.amount - take := BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_sub_of_le (BitVec.le_def.2 le)]; omega)
          exact .inr ⟨le, w.resolve_left all, eb⟩
        · exact absurd (ok.whole _ mf) all
  · exact absurd z (h.notes y (List.of_mem_zip mem).2)
  · exact .inr c

/-- **An owner whose intent is passed over would not have been paid more than its limit and `near` units.** What it asked is not told: the swap
names the intent's commitment alone. -/
theorem whoever_is_passed_over {d n : Nat} {token : Asset} (ne : token ≠ native) {bind : Nat → List Word} {slot : Nat} {s : SwapPub}
    (h : Shown d n token scope bind slot s) {i : Intent} (hi : i.Shaped) (mem : i.note (pairOf token) ∈ s.passed) :
    s.rate.pays i.gives i.amount.toNat ≤ i.least.toNat + s.near.toNat ∨ (∃ paid, i.payout (pairOf token) paid = none4) ∨ i.note (pairOf token) = none4 ∨
      ∃ j : Intent, PanZk.Pool.PoolSpend.TraceCollision (i.queries (pairOf token) ++ j.queries (pairOf token)) := by
  obtain ⟨fs, ok⟩ := h.opens
  have slot : (i.note (pairOf token), none4) ∈ s.slots n := List.mem_append_right _ (List.mem_append_left _ (List.mem_map.2 ⟨_, mem, rfl⟩))
  rcases filled_or_out_of_reach rfl rfl (pairOf_ne ne) ok hi slot with ⟨_, paid, _, e, _⟩ | ⟨_, le⟩ | c
  · exact .inr (.inl ⟨paid, e.symm⟩)
  · exact .inl le
  · exact .inr (.inr c)

/-! ## The kernel's transaction -/

/-- The movements of a leg of the notes' account. -/
def legOf (token : Asset) (lam tok : Int) : DeltaVec := [⟨native, BitVec.ofInt 64 lam⟩, ⟨token, BitVec.ofInt 64 tok⟩]

theorem net_legOf {token : Asset} {lam tok : Int} (hl : lam.natAbs < 2 ^ 63) (ht : tok.natAbs < 2 ^ 63) (a : Asset) :
    net (ofDeltas (legOf token lam tok)) a = (if native = a then lam else 0) + if token = a then tok else 0 := by
  have b : ∀ {x : Int}, x.natAbs < 2 ^ 63 → (BitVec.ofInt 64 x).toInt = x := fun h => by rw [BitVec.toInt_ofInt, Int.bmod_def]; omega
  simp only [legOf, ofDeltas, List.map_cons, List.map_nil, net, b hl, b ht]; omega

theorem movedOf_asset {token : Asset} (ne : token ≠ native) (lam tok : Int) (a : Asset) :
    movedOf (pairOf token) lam tok (noteAsset a) = (if native = a then lam else 0) + if token = a then tok else 0 := by
  have q : ∀ x y : Asset, noteAsset x = noteAsset y ↔ y = x := fun x y => ⟨fun h => (List.cons.inj h).1.symm, fun h => by rw [h]⟩
  simp only [movedOf, pairOf, q]
  by_cases h : native = a
  · subst h; simp [ne]
  · simp [h]

/-- **Nothing is made or lost between the notes, the pool, its fees and everybody else.** The kernel accepted a transaction with a leg of the
notes' account `S`, a leg of the public pool that takes it from `x` to `y`, and other legs. The swap's proofs make the account's leg `t`. Then
of every asset the spent notes had what the new ones have, the pool's reserves gained, its fees and what is withheld for the token gained, the
other accounts gained, the proposer was paid, and rounding left. -/
theorem shielded_public_amm_zero_inflation {P : Type} {cfg : Config} {be : Backend P} {st st' : L2State} {tx : SolanaSquared.Digest}
    {ev : SolanaSquared.Evidence P} {fee : Nat} {S A : Key} {c c' : SolanaSquared.Digest} {q q' : P} {j j' : Nat} {others : List (Leg P)} {token : Asset}
    (ne : token ≠ native) {x y : ProofFission.Pool} (hx : x.Ok) (hy : y.Ok) {s : SwapPub} (bound : s.lam.natAbs < 2 ^ 63 ∧ s.tok.natAbs < 2 ^ 63)
    (accepted : apply cfg be st (.exec ⟨tx, [], ev,
      ⟨S, c, legOf token s.lam s.tok, q, j⟩ :: ⟨A, c', ProofFission.movesTo token x y, q', j'⟩ :: others, [], fee⟩) = some st')
    {os : List (SpendOpen d scope)} {t : Act d scope} (swap : IsSwap (pairOf token) s os t) (a : Asset) :
    (taken (noteAsset a) t.ins : Int) = total (noteAsset a) t.outs +
      (if native = a then ((y.lamports : Int) - x.lamports) + ((y.fees : Int) - x.fees) + fee else 0) +
      (if token = a then ((y.tokens : Int) - x.tokens) + ((y.withheld : Int) - x.withheld) else 0) +
      net (others.flatMap fun g => ofDeltas g.deltas) a + t.rest (noteAsset a) := by
  obtain ⟨_, _, l, written, l', hw, _, bal, _, _⟩ := clear_some (exec_clears accepted).2
  simp only [SolanaSquared.writeAll, Option.some.injEq, Prod.mk.injEq] at hw
  obtain ⟨_, rfl⟩ := hw
  have b := balanced_net bal a
  have e := swap.even (noteAsset a)
  rw [swap.moved, movedOf_asset ne] at e
  have h₁ := ProofFission.toInt_diff hy.sol hx.sol
  have h₂ := ProofFission.toInt_diff hy.token hx.token
  simp only [flow, List.flatMap_cons, net_append, net_legOf bound.1 bound.2, ProofFission.movesTo, amounts, List.map_nil, net] at b
  rw [show ofDeltas [(⟨native, BitVec.ofInt 64 ((y.sol.held : Int) - x.sol.held)⟩ : AssetDelta),
      ⟨token, BitVec.ofInt 64 ((y.token.held : Int) - x.token.held)⟩] =
    [(native, (y.sol.held : Int) - x.sol.held), (token, (y.token.held : Int) - x.token.held)] from by
      simp only [ofDeltas, List.map_cons, List.map_nil, h₁, h₂]] at b
  simp only [net, ProofFission.Pool.sol, ProofFission.Pool.token, ProofFission.Half.held] at b
  by_cases hn : native = a
  · have ht : token ≠ a := fun h => ne (h.trans hn.symm)
    simp only [hn, ht, ite_true, ite_false] at b e ⊢; omega
  · by_cases ht : token = a
    · simp only [hn, ht, ite_true, ite_false] at b e ⊢; omega
    · simp only [hn, ht, ite_false] at b e ⊢; omega

/-- **The same of any venue**: an account that answers orders, such as a concentrated-liquidity pool. The one order `o` of the shielded account and
those of others in the same transaction took it from `x` to `y`. -/
theorem shielded_public_venue_zero_inflation {V O R : Type} (E : ProofFission.Venue V O R) {P : Type} {cfg : Config} {be : Backend P} {st st' : L2State}
    {tx : SolanaSquared.Digest} {ev : SolanaSquared.Evidence P} {fee : Nat} {S A : Key} {c c' : SolanaSquared.Digest} {q q' : P} {j j' : Nat} {others : List (Leg P)}
    {token : Asset} (ne : token ≠ native) {x : V} (hx : E.Ok x) (orders : List O) {s : SwapPub} (bound : s.lam.natAbs < 2 ^ 63 ∧ s.tok.natAbs < 2 ^ 63)
    (accepted : apply cfg be st (.exec ⟨tx, [], ev,
      ⟨S, c, legOf token s.lam s.tok, q, j⟩ :: ⟨A, c', ProofFission.movesTo token (E.held x) (E.held (E.runs x orders).1), q', j'⟩ :: others, [], fee⟩) = some st')
    {os : List (SpendOpen d scope)} {t : Act d scope} (swap : IsSwap (pairOf token) s os t) (a : Asset) :
    let y := E.held (E.runs x orders).1
    (taken (noteAsset a) t.ins : Int) = total (noteAsset a) t.outs +
      (if native = a then ((y.lamports : Int) - (E.held x).lamports) + ((y.fees : Int) - (E.held x).fees) + fee else 0) +
      (if token = a then ((y.tokens : Int) - (E.held x).tokens) + ((y.withheld : Int) - (E.held x).withheld) else 0) +
      net (others.flatMap fun g => ofDeltas g.deltas) a + t.rest (noteAsset a) :=
  shielded_public_amm_zero_inflation ne (E.held_ok hx) (E.held_ok (E.runs_ok orders hx)) bound accepted swap a

/-- **Of a concentrated-liquidity pool**, whichever ticks the net order passed. -/
theorem shielded_public_clmm_zero_inflation {terms : ProofFission.Terms} (ht : terms.Ok) {P : Type} {cfg : Config} {be : Backend P} {st st' : L2State}
    {tx : SolanaSquared.Digest} {ev : SolanaSquared.Evidence P} {fee : Nat} {S A : Key} {c c' : SolanaSquared.Digest} {q q' : P} {j j' : Nat} {others : List (Leg P)}
    {token : Asset} (ne : token ≠ native) {x : ProofFission.Clmm.ClmmPool} (hx : (ProofFission.Clmm.clmm terms ht).Ok x)
    (orders : List ProofFission.Clmm.ClmmOrder) {s : SwapPub} (bound : s.lam.natAbs < 2 ^ 63 ∧ s.tok.natAbs < 2 ^ 63)
    (accepted : apply cfg be st (.exec ⟨tx, [], ev,
      ⟨S, c, legOf token s.lam s.tok, q, j⟩ ::
        ⟨A, c', ProofFission.movesTo token x.reserves ((ProofFission.Clmm.clmm terms ht).runs x orders).1.reserves, q', j'⟩ :: others, [], fee⟩) = some st')
    {os : List (SpendOpen d scope)} {t : Act d scope} (swap : IsSwap (pairOf token) s os t) (a : Asset) :
    let y := ((ProofFission.Clmm.clmm terms ht).runs x orders).1.reserves
    (taken (noteAsset a) t.ins : Int) = total (noteAsset a) t.outs +
      (if native = a then ((y.lamports : Int) - x.reserves.lamports) + ((y.fees : Int) - x.reserves.fees) + fee else 0) +
      (if token = a then ((y.tokens : Int) - x.reserves.tokens) + ((y.withheld : Int) - x.reserves.withheld) else 0) +
      net (others.flatMap fun g => ofDeltas g.deltas) a + t.rest (noteAsset a) :=
  shielded_public_venue_zero_inflation (ProofFission.Clmm.clmm terms ht) ne hx orders bound accepted swap a

/-- **The notes are covered, whoever proves what**: `NoteLedger.live_covered`, from an account without notes. After any legs that were
shown, the account's balance of an asset is what its unspent notes are worth and what rounding left; so all of them can be spent. -/
theorem notes_always_covered {Q : Asked} {ts : List (Act d scope)} {L : Notes} {port : List Word → Int}
    (shown : ∀ t ∈ ts, t.Hashed Q ∧ t.Even) (run : Notes.acts ⟨[], [], [], [PanZk.Pool.Pool5Spend.pool5Root d (leavesOf [])]⟩ (fun _ => 0) ts = some (L, port)) :
    (∀ a, port a = L.live a + rests a ts) ∨ ∃ t ∈ ts, ∃ x ∈ t.ins, ∃ made, Break Q d made x := by
  have g : Good Q d scope ⟨[], [], [], [PanZk.Pool.Pool5Spend.pool5Root d (leavesOf [])]⟩ :=
    ⟨fun _ h => absurd h List.not_mem_nil, fun a h => ⟨0, by simpa using h⟩, fun _ h => absurd h List.not_mem_nil⟩
  refine (live_covered ts g shown run).imp (fun ⟨_, h⟩ a => ?_) id
  have := h a
  simp only [Notes.live, liveFrom] at this ⊢; omega

/-! ## What an observer sees -/

/-- What a swap shows beside its proofs' messages: it has no amount, direction, limit or owner of any intent, filled or not; which were filled it has. That is read off this
definition. No theorem here is about two swaps with the same `seen`. -/
def seen (s : SwapPub) (token : Asset) (n : Nat) (scope : List Word) (bind : Nat → List Word) : List (List Word) :=
  s.words token n :: s.spends.map fun x => x.words scope (bind x.untilSlot)

section Views
open Dsig.Piop Dsig.Piop.Twist Dsig.Crypto.HiddenRun PanZk.Zkvm.HiddenHvzk CommRingOps LawfulCommRing

variable {R : Type} [LawfulCommRing R]

/-- **Masked messages with the layout of a swap's proofs are simulated from their shapes**: `views_simulated_of_shapes`, for `n` lists of blocks of one shape and one of
another, whose masks lie one after another. A test of all the messages accepts as many banks of the masked ones as of the simulator's, which has the shapes and `n`.

`spendShape` and `clearShape` are any lists. That the messages of `swapCircuit`'s and the spends' proofs are such an `rs`, with shapes that the circuits alone fix, is not in
the statement and is no theorem yet; with it, two swaps with the same `seen` would have one distribution of views. -/
theorem layout_views_simulated (h2 : Char2 R) (S : List R) (hS : S.Nodup) (hall : ∀ x, x ∈ S) (spendShape clearShape : List Shape) (n N : Nat)
    (hN : next 0 ((List.replicate n spendShape).flatten ++ clearShape) ≤ N) (rs : List (Block × R × Clear R))
    (hb : rs.map (·.1) = blocks 0 ((List.replicate n spendShape).flatten ++ clearShape)) (D : List (View R) → Bool) :
    ((tuples S N).filter fun l => D (rs.map fun r => view r.1 r.2.1 r.2.2 (bankOf l))).length =
      ((tuples S N).filter fun l => D ((blocks 0 ((List.replicate n spendShape).flatten ++ clearShape)).map fun b => simView b (bankOf l))).length :=
  views_simulated_of_shapes h2 S hS hall 0 _ N hN rs hb D

end Views

/-! ## Examples -/

namespace Example

/-- A note nobody paid for: a leg that makes 100 lamports and moves none does not add up, and with it the notes are worth more than the
account has. -/
def forged : Act 12 none4 := ⟨[], [⟨noteAsset native, 100#64, none4, none4, [1#64, 0#64, 0#64]⟩], fun _ => 0, fun _ => 0⟩

#tooth tooth_unbacked_note_mint : ¬ forged.Even ∧
    ∀ L port, Notes.acts ⟨[], [], [], []⟩ (fun _ => 0) [forged] = some (L, port) → port (noteAsset native) < L.live (noteAsset native) := by
  refine ⟨fun h => absurd (h (noteAsset native)) (by decide), fun L port h => ?_⟩
  simp only [Notes.acts, Notes.act, forged, Notes.spendAll, Option.map_some, Option.bind_some, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  simp only [Notes.live, List.nil_append]; decide

/-- A pool of 40,000,000 lamports and 90,000,000 tokens, with a fee of 30 parts in 10,000. -/
def terms : ProofFission.Terms := ⟨⟨30, ProofFission.lim⟩, ⟨0, 0⟩⟩
def pool : ProofFission.Pool := ⟨40000000, 90000000, 0, 0⟩
def pays (sell : Bool) (amount : Nat) : Nat := (ProofFission.fill terms pool ⟨sell, amount, 1⟩).2

/-- The ratio of two amounts the account moves. -/
def rateOf (lam tok : Int) : Rate :=
  ⟨BitVec.ofNat 64 lam.natAbs, BitVec.ofNat 64 tok.natAbs, BitVec.ofNat 64 lam.natAbs, BitVec.ofNat 64 tok.natAbs⟩

/-- **What crosses inside does not go through the pool.** One owner gives 1,000,000 lamports and another 1,000,000 tokens. The net order is
548,127 lamports, for which the pool pays 1,213,012 tokens. At that price the first has 2,213,012 tokens and the second 451,872 lamports; from the
pool alone they would have had 2,188,696 and 438,241. One lamport is left. -/
theorem crossed_owners_do_better : pays false 548127 = 1213012 ∧
    (rateOf (-548127) 1213012).pays false 1000000 = 2213012 ∧ (rateOf (-548127) 1213012).pays true 1000000 = 451872 ∧
    pays false 1000000 = 2188696 ∧ pays true 1000000 = 438241 ∧
    (border (-548127) 4096#64).even 1000000 451872 ∧ (border 1213012 4096#64).even 1000000 2213012 := by
  refine ⟨by kernel_decide, by kernel_decide, by kernel_decide, by kernel_decide, by kernel_decide, ⟨1, by decide, by decide⟩, ⟨0, by decide, by decide⟩⟩

/-- **The price of a few units is all rounding.** The pool gives 2 tokens for 2 lamports, and the same two owners, paid one for one, add up as well:
only their limits, and the floor of what the account may trade with the pool, speak against it. -/
#tooth tooth_price_of_a_dust_order : pays false 2 = 2 ∧
    (rateOf (-2) 2).pays false 1000000 = 1000000 ∧ (rateOf (-2) 2).pays true 999998 = 999998 ∧
    (border (-2) 4096#64).even 1000000 999998 ∧ (border 2 4096#64).even 999998 1000000 := by
  refine ⟨by kernel_decide, by kernel_decide, by kernel_decide, ⟨0, by decide, by decide⟩, ⟨0, by decide, by decide⟩⟩

end Example

#assert_std_axioms spend_opens swap_is_an_act every_owner_is_paid whoever_is_passed_over shielded_public_amm_zero_inflation
  shielded_public_venue_zero_inflation shielded_public_clmm_zero_inflation notes_always_covered
  layout_views_simulated Example.tooth_unbacked_note_mint
  Example.crossed_owners_do_better Example.tooth_price_of_a_dust_order

end PanZk.Zkvm.ShieldedPublicLiquidity
