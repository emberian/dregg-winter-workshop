-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Pool.NoteLedger
import PanZk.Pool.SwapClearSlabEmit
import PanZk.Zkvm.ProofFission
import PanZk.Zkvm.SemVmHiddenHvzk
import Dsig.Tactics.KernelDecide

/-!
# Shielded notes swapped against a public pool, many owners at once

An account of a SolanaSquared ledger holds `DRGPOOL5` notes: its balances are the kernel's, its commitment is of the notes. A
*swap* is one leg of it. Each owner proves with its own key that a note of the account becomes an intent note and change
(`pool5SpendCircuit`). One more proof (`clearCircuit`) pays every intent note by a payout note at one rate. What the two directions
do not settle between them is one order to the public constant-product pool (`ProofFission.fill`), in the same transaction, so
that the shielded owners and anybody else trade with one pool.

* `swap_is_an_act`: the proofs of a swap are a leg of the notes' ledger (`NoteLedger.Act`) that adds up, or something they hashed
  is broken. The notes it makes are the ones whose commitments the leg names.
* `every_owner_is_paid`: whoever finds its intent note in a swap whose clearing holds has the payout note beside it, for the amount
  the rate gives and at least its limit. The rate is the ratio of the two amounts the account moved (`rateOf`), so whoever clears has no
  other price to give.
* `shielded_public_amm_zero_inflation`: in a transaction the kernel accepts, of each asset: what the spent notes had is what the new
  ones have, what the pool gained with its fees, what the transaction's other accounts gained, the proposer's fee and the rest.
* `notes_always_covered`: over any legs, the account's balances cover its unspent notes.
* `swap_views_simulated`: the messages of all of a swap's proofs are simulated from the circuits' shapes. The public words
  (`SwapPub.words`) are the net amounts, the bounds of the rests, roots, nullifiers and commitments. That a commitment or a nullifier
  says nothing of its note is not proved here: it is the hash's, whose block has a salt of 192 bits.

Whoever clears a batch learns the offers. It cannot take from them.
-/

namespace PanZk.Zkvm.ShieldedPublicLiquidity

open PanZk.Bushel (DeltaVec AssetDelta)
open PanZk.Pool.NoteLedger
open PanZk.Pool.Pool5Spend (pool5SpendCircuit pool5SpendCircuit_sat_implies_valid ValidInput5 ValidOutput5 note5Tag pk5Tag own5Tag pkPrf5)
open PanZk.Pool.PoolSpend (emptyLeaf hash32Lo)
open PanZk.Pool.SwapClear (Intent Pair Rate Border Slot Filled SlotOk ClearOk Each gave got publics clearCircuit clearCircuit_sound termsTag
  limit_satisfied_for_every_intent)
open PanZk.Zkvm.SolanaSquared (Asset Key Leg Config Backend L2State Exec native net ofDeltas net_append balanced_net apply clear_some exec_clears flow amounts)

set_option autoImplicit false

/-! ## A swap as its receiver sees it -/

def none4 : List Word := List.replicate 4 0#64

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

/-- A swap: its spends, their payout notes, the lamports and tokens the account moves, and of the account's key the bounds of the rests and
the least it trades with the pool: the price of a few units is all rounding (`Example.tooth_price_of_a_dust_order`). -/
structure SwapPub where
  spends : List SpendPub
  payouts : List (List Word)
  lam : Int
  tok : Int
  slack : Word × Word
  floor : Nat

def border (n : Int) (slack : Word) : Border := ⟨BitVec.ofNat 64 n.toNat, BitVec.ofNat 64 (-n).toNat, slack⟩

/-- The rate is the two amounts the account moves. -/
def rateOf (lam tok : Int) : Rate := ⟨BitVec.ofNat 64 lam.natAbs, BitVec.ofNat 64 tok.natAbs⟩

def SwapPub.slots (s : SwapPub) (n : Nat) : List Slot :=
  (s.spends.zip s.payouts).map (fun x => (x.1.intent, x.2)) ++ List.replicate (n - s.spends.length) (none4, none4)

/-- The clearing's public words. -/
def SwapPub.words (s : SwapPub) (token : Asset) (n : Nat) : List Word :=
  publics (pairOf token) (rateOf s.lam s.tok) (border s.lam s.slack.1) (border s.tok s.slack.2) (s.slots n)

/-- **What a receiver checked**: a proof of each spend and one of the clearing, each of a satisfying trace. `d` is the tree's depth, `n` the
clearing's slots. -/
structure Shown (d n : Nat) (token : Asset) (scope binding : List Word) (s : SwapPub) : Prop where
  sized : s.payouts.length = s.spends.length ∧ s.spends.length ≤ n
  shaped : (∀ x ∈ s.spends, x.Shaped) ∧ ∀ y ∈ s.payouts, y.length = 4
  lengths : scope.length = 4 ∧ binding.length = 4
  amounts : s.lam.natAbs < 2 ^ 63 ∧ s.tok.natAbs < 2 ^ 63
  floor : s.floor ≤ s.lam.natAbs ∧ s.floor ≤ s.tok.natAbs
  spend : ∀ x ∈ s.spends, ∃ w, (pool5SpendCircuit d).Sat (x.words scope binding) w
  clear : ∃ w, (clearCircuit n).Sat (s.words token n) w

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

theorem spends_open (hd : 2 * d < 64) {binding : List Word} (hs : scope.length = 4) (hb : binding.length = 4) : ∀ {l : List SpendPub},
    (∀ x ∈ l, x.Shaped) → (∀ x ∈ l, ∃ w, (pool5SpendCircuit d).Sat (x.words scope binding) w) → ∃ os : List (SpendOpen d scope), Each SpendOpen.Of l os
  | [], _, _ => ⟨[], .nil⟩
  | x :: l, hl, sat => by
    obtain ⟨w, h⟩ := sat x List.mem_cons_self
    obtain ⟨o, ho⟩ := spend_opens hd (hl x List.mem_cons_self) hs hb h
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
def payNote (p : Pair) (x : Filled) : Note := ⟨p.pick (!x.1.gives), x.2, x.1.owner, none4, x.1.saltOut⟩

theorem asNote_cm (p : Pair) (i : Intent) : (asNote p i).cm = i.note p := rfl
theorem payNote_cm (p : Pair) (x : Filled) : (payNote p x).cm = x.1.payout p x.2 := rfl

/-- What the clearing's trace hashed of its notes. -/
def ClearHashed (Q : Asked) (p : Pair) (fs : List (Option Filled)) : Prop :=
  ∀ x, some x ∈ fs → Q note5Tag (asNote p x.1).block ∧ Q note5Tag (payNote p x).block

theorem asNote_shaped {p : Pair} (ha : p.a.length = 4) (hb : p.b.length = 4) {i : Intent} (h : i.Shaped) : (asNote p i).Shaped :=
  ⟨PanZk.Pool.SwapClear.Pair.pick_length ha hb _, h.1, rfl, h.2.1⟩
theorem payNote_shaped {p : Pair} (ha : p.a.length = 4) (hb : p.b.length = 4) {x : Filled} (h : x.1.Shaped) : (payNote p x).Shaped :=
  ⟨PanZk.Pool.SwapClear.Pair.pick_length ha hb _, h.1, rfl, h.2.2⟩

/-- Every slot of a spend is filled, by the intent the spend made. -/
theorem slots_match {Q : Asked} {p : Pair} {r : Rate} (ha : p.a.length = 4) (hb : p.b.length = 4) : ∀ {xs : List SpendPub} {os : List (SpendOpen d scope)}
    {ys : List (List Word)} {fs : List (Option Filled)} {n : Nat}, Each SpendOpen.Of xs os → ys.length = xs.length →
    Each (SlotOk p r) ((xs.zip ys).map (fun x => (x.1.intent, x.2)) ++ List.replicate n (none4, none4)) fs → (∀ o ∈ os, o.Hashed Q) →
    ClearHashed Q p fs →
    (∃ ps : List Filled, fs = ps.map some ++ List.replicate n none ∧ os.map (·.intent) = ps.map (asNote p ·.1) ∧ ys = ps.map fun x => (payNote p x).cm) ∧
      (∀ x, some x ∈ fs → x.1.Shaped) ∨ Collide Q
  | [], _, [], fs, n, .nil, _, h, _, hq => by
    simp only [List.zip_nil_left, List.map_nil, List.nil_append] at h
    -- The slots past the spends are empty.
    have : ∀ (n : Nat) {fs : List (Option Filled)}, Each (SlotOk p r) (List.replicate n (none4, none4)) fs → ClearHashed Q p fs →
        fs = List.replicate n none ∨ Collide Q := by
      intro n
      induction n with
      | zero => intro fs h _; cases h; exact .inl rfl
      | succ n ih =>
        intro fs h hq
        rw [List.replicate_succ] at h
        cases h with
        | cons h t =>
          rename_i f m
          rcases ih t (fun x hx => hq x (List.mem_cons_of_mem _ hx)) with e | c
          rotate_left
          · exact .inr c
          cases f with
          | none => exact .inl (by rw [e, List.replicate_succ])
          | some x => exact .inr (.inr ⟨_, _, (hq x List.mem_cons_self).1, (Prod.mk.inj h.2.1).1.symm⟩)
    rcases this n h hq with rfl | c
    · refine .inl ⟨⟨[], rfl, rfl, rfl⟩, fun x hx => ?_⟩
      have := List.eq_of_mem_replicate hx; cases this
    · exact .inr c
  | x :: xs, o :: os, y :: ys, f :: fs, n, .cons ho hos, len, .cons h t, ho', hq => by
    have rest := slots_match ha hb (n := n) hos (Nat.succ.inj len) t (fun o m => ho' o (List.mem_cons_of_mem _ m))
      (fun x hx => hq x (List.mem_cons_of_mem _ hx))
    rcases rest with ⟨⟨ps, e₁, e₂, e₃⟩, sh⟩ | c
    rotate_left
    · exact .inr c
    have qo := (ho' o List.mem_cons_self).intent
    cases f with
    | none => exact .inr (.inr ⟨_, _, qo, ho.cms.1.trans (Prod.mk.inj h).1⟩)
    | some f =>
      obtain ⟨hi, e, _⟩ := h
      obtain ⟨ei, ey⟩ := Prod.mk.inj e
      rcases Note.cm_inj ho.shaped.1 (asNote_shaped ha hb hi) qo (hq f List.mem_cons_self).1 (ho.cms.1.trans ei) with same | c
      rotate_left
      · exact .inr c
      refine .inl ⟨⟨f :: ps, by rw [e₁]; rfl, ?_, ?_⟩, fun z hz => ?_⟩
      · rw [List.map_cons, List.map_cons, same, e₂]
      · rw [List.map_cons, ← e₃]; exact congrArg (· :: ys) ey
      · rcases List.mem_cons.1 hz with hz | hz
        · cases hz; exact hi
        · exact sh z hz

/-! ## The sums -/

theorem pick_eq {p : Pair} (ne : p.a ≠ p.b) (b c : Bool) : p.pick b = p.pick c ↔ b = c := by
  cases b <;> cases c <;> simp [Pair.pick, ne, Ne.symm ne]

theorem gave_total {p : Pair} (ne : p.a ≠ p.b) (b : Bool) (n : Nat) : ∀ ps : List Filled,
    gave b (ps.map some ++ List.replicate n none) = total (p.pick b) (ps.map (asNote p ·.1))
  | [] => by induction n with
    | zero => rfl
    | succ n ih => simpa [List.replicate_succ, gave, total] using ih
  | (i, paid) :: ps => by
    simp only [List.map_cons, List.cons_append, gave, total, asNote, pick_eq ne]
    rw [gave_total ne b n ps]; rfl

theorem got_total {p : Pair} (ne : p.a ≠ p.b) (b : Bool) (n : Nat) : ∀ ps : List Filled,
    got b (ps.map some ++ List.replicate n none) = total (p.pick b) (ps.map (payNote p))
  | [] => by induction n with
    | zero => rfl
    | succ n ih => simpa [List.replicate_succ, got, total] using ih
  | (i, paid) :: ps => by
    simp only [List.map_cons, List.cons_append, got, total, payNote, pick_eq ne]
    rw [got_total ne b n ps]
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

/-- The notes a swap makes, as its leg names them: the payouts, then each spend's change. -/
def SwapPub.made (s : SwapPub) : List (List Word) := s.payouts ++ s.spends.flatMap fun x => [x.keep₀, x.keep₁]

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
theorem swap_is_an_act (hd : 2 * d < 64) {n : Nat} {token : Asset} (ne : token ≠ native) {binding : List Word} {s : SwapPub}
    (h : Shown d n token scope binding s) : ∃ (os : List (SpendOpen d scope)) (fs : List (Option Filled)),
      Each SpendOpen.Of s.spends os ∧
      ClearOk (pairOf token) (rateOf s.lam s.tok) (border s.lam s.slack.1) (border s.tok s.slack.2) (s.slots n) fs ∧
      ∀ Q : Asked, (∀ o ∈ os, o.Hashed Q) → ClearHashed Q (pairOf token) fs →
        (∃ t : Act d scope, IsSwap (pairOf token) s os t ∧ t.Hashed Q) ∨ Collide Q := by
  obtain ⟨os, ho⟩ := spends_open hd h.lengths.1 h.lengths.2 h.shaped.1 h.spend
  obtain ⟨w, sat⟩ := h.clear
  have pa : (pairOf token).a.length = 4 := rfl
  have pb : (pairOf token).b.length = 4 := rfl
  have np := pairOf_ne ne
  obtain ⟨fs, ok⟩ := clearCircuit_sound pa pb (slots := s.slots n) (by
      simp only [SwapPub.slots, List.length_append, List.length_map, List.length_zip, List.length_replicate]
      have := h.sized; omega)
    (fun x hx => by
      rcases List.mem_append.1 hx with hx | hx
      · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
        exact ⟨(h.shaped.1 _ (List.of_mem_zip hy).1).intent, h.shaped.2 _ (List.of_mem_zip hy).2⟩
      · rw [List.eq_of_mem_replicate hx]; exact ⟨rfl, rfl⟩) sat
  refine ⟨os, fs, ho, ok, fun Q hq hc => ?_⟩
  rcases slots_match pa pb ho h.sized.1 ok.each hq hc with ⟨⟨ps, e₁, e₂, e₃⟩, sh⟩ | c
  rotate_left
  · exact .inr c
  have ea := ok.evenA
  have eb := ok.evenB
  rw [e₁, gave_total np, got_total np] at ea eb
  obtain ⟨ra, la, ea⟩ := border_even h.amounts.1 ea
  obtain ⟨rb, lb, eb⟩ := border_even h.amounts.2 eb
  let t : Act d scope :=
    { ins := os.flatMap fun o => [o.in₀, o.in₁]
      outs := ps.map (payNote (pairOf token)) ++ os.flatMap fun o => [o.keep₀, o.keep₁]
      moved := movedOf (pairOf token) s.lam s.tok
      rest := restOf (pairOf token) ra rb }
  refine .inl ⟨t, ⟨rfl, ?_, rfl, fun a => ?_, ?_, ?_, fun a na nb => ?_⟩, fun x hx => ?_, fun m hm => ?_⟩
  · show (_ ++ _ : List Note).map Note.cm = _
    rw [List.map_append, keeps_cm ho, List.map_map, SwapPub.made, e₃]; rfl
  · show (taken a _ : Int) + movedOf _ _ _ a = total a (_ ++ _) + (restOf _ ra rb a : Int)
    rw [total_intents a ho, total_append, e₂]
    unfold movedOf restOf
    by_cases ha : a = (pairOf token).a
    · subst ha
      simp only [ite_true]
      have : (pairOf token).pick false = (pairOf token).a := rfl
      rw [this] at ea; omega
    · by_cases hb : a = (pairOf token).b
      · subst hb
        simp only [ha, ite_false, ite_true]
        have : (pairOf token).pick true = (pairOf token).b := rfl
        rw [this] at eb; omega
      · simp only [ha, hb, ite_false]
        have z₁ := total_other ha hb (ps.map (asNote (pairOf token) ·.1)) fun m hm => by
          obtain ⟨x, _, rfl⟩ := List.mem_map.1 hm; exact ⟨_, rfl⟩
        have z₂ := total_other ha hb (ps.map (payNote (pairOf token))) fun m hm => by
          obtain ⟨x, _, rfl⟩ := List.mem_map.1 hm; exact ⟨_, rfl⟩
        rw [z₁, z₂]; omega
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
      have mf : some x ∈ fs := by rw [e₁]; exact List.mem_append_left _ (List.mem_map_of_mem mx)
      exact ⟨payNote_shaped pa pb (sh x mf), (hc x mf).2⟩
    · obtain ⟨o, mo, hm⟩ := List.mem_flatMap.1 hm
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

/-- **An owner whose intent note is in a swap is paid**: by the note beside it, of its owner and salt, of the amount the net order's own
price gives, no less than its limit. Otherwise its commitment is the empty one, or blocks of its intent and of the trace's collide. -/
theorem every_owner_is_paid {d n : Nat} {token : Asset} (ne : token ≠ native) {binding : List Word} {s : SwapPub}
    (h : Shown d n token scope binding s) {i : Intent} (hi : i.Shaped) {x : SpendPub} {y : List Word} (mem : (x, y) ∈ s.spends.zip s.payouts)
    (mine : x.intent = i.note (pairOf token)) :
    (∃ paid : Word, y = i.payout (pairOf token) paid ∧ paid.toNat = (rateOf s.lam s.tok).pays i.gives i.amount.toNat ∧ i.least.toNat ≤ paid.toNat) ∨
      i.note (pairOf token) = none4 ∨
      ∃ j : Intent, PanZk.Pool.PoolSpend.TraceCollision (i.queries (pairOf token) ++ j.queries (pairOf token)) := by
  obtain ⟨w, sat⟩ := h.clear
  obtain ⟨fs, ok⟩ := clearCircuit_sound (p := pairOf token) rfl rfl (slots := s.slots n) (by
      simp only [SwapPub.slots, List.length_append, List.length_map, List.length_zip, List.length_replicate]
      have := h.sized; omega)
    (fun x hx => by
      rcases List.mem_append.1 hx with hx | hx
      · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
        exact ⟨(h.shaped.1 _ (List.of_mem_zip hy).1).intent, h.shaped.2 _ (List.of_mem_zip hy).2⟩
      · rw [List.eq_of_mem_replicate hx]; exact ⟨rfl, rfl⟩) sat
  have slot : (i.note (pairOf token), y) ∈ s.slots n := List.mem_append_left _ (List.mem_map.2 ⟨(x, y), mem, by rw [mine]⟩)
  rcases limit_satisfied_for_every_intent rfl rfl (pairOf_ne ne) ok hi slot with p | z | ⟨j, _, c⟩
  · exact .inl p
  · exact .inr (.inl z)
  · exact .inr (.inr ⟨j, c⟩)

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
    {ev : SolanaSquared.Evidence P} {fee : Nat} {S A : Key} {c c' : SolanaSquared.Digest} {q q' : P} {others : List (Leg P)} {token : Asset}
    (ne : token ≠ native) {x y : ProofFission.Pool} (hx : x.Ok) (hy : y.Ok) {s : SwapPub} (bound : s.lam.natAbs < 2 ^ 63 ∧ s.tok.natAbs < 2 ^ 63)
    (accepted : apply cfg be st (.exec ⟨tx, [], ev,
      ⟨S, c, legOf token s.lam s.tok, q⟩ :: ⟨A, c', ProofFission.movesTo token x y, q'⟩ :: others, [], fee⟩) = some st')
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

/-- What a swap shows beside its proofs' messages. Two swaps with the same show are not told apart by it: it has no amount, direction,
limit or owner of any intent. -/
def seen (s : SwapPub) (token : Asset) (n : Nat) (scope binding : List Word) : List (List Word) :=
  s.words token n :: s.spends.map (·.words scope binding)

section Views
open Dsig.Piop Dsig.Piop.Twist Dsig.Crypto.HiddenRun PanZk.Zkvm.HiddenHvzk CommRingOps LawfulCommRing

variable {R : Type} [LawfulCommRing R]

/-- **The messages of a swap's proofs are simulated from their shapes.** `spendShape` and `clearShape` are the runs of one spend's proof and of
the clearing's; the masks of the `n` spends and the clearing lie one after another. Whatever the traces and the coins, a test of all the masked
messages accepts as many banks of the provers' as of the simulator's, which has the shapes and how many spends there are. -/
theorem swap_views_simulated (h2 : Char2 R) (S : List R) (hS : S.Nodup) (hall : ∀ x, x ∈ S) (spendShape clearShape : List Shape) (n N : Nat)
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

#assert_std_axioms spend_opens slots_match swap_is_an_act every_owner_is_paid shielded_public_amm_zero_inflation notes_always_covered
  swap_views_simulated Example.tooth_unbacked_note_mint
  Example.crossed_owners_do_better Example.tooth_price_of_a_dust_order

end PanZk.Zkvm.ShieldedPublicLiquidity
