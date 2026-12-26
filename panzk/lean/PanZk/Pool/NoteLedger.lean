-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Pool.Pool5SpendSlabEmit
import Dsig.Tooth

/-!
# A ledger of shielded notes is covered by what the account holds

`Pool5Spend` says of one trace that it opens notes of a tree and conserves their value. Here the traces come one after another
against a tree that grows, as the account of `solana_squared::shielded_amm` has them: a receiver keeps the tree, the roots a
note may be spent under and the nullifiers, and knows no note's opening.

`Notes` is that state with the openings beside it: every note made, and which are spent. `Act` is a leg: spends, notes made, and what
the account moves, adding up in every asset with a rest.

* `consume_ok`: a spend whose nullifier is new takes the value of a note that was there and was not spent, or a break: two blocks
  that were hashed collide, or one of them has the empty leaf's digest, or a path's calls do (`Break`).
* `live_covered`: over any legs, what the account holds of an asset grows over the value of the unspent notes by the rests. So the
  notes are always covered, whoever proved what.
* `tooth_double_spend`: without the receiver's list of nullifiers the same trace takes its note's value twice.
-/

namespace PanZk.Pool.NoteLedger

open PanZk.Pool.PoolSpend (hash32Lo Pool emptyLeaf)
open PanZk.Pool.Pool5Spend

set_option autoImplicit false

abbrev Word := BitVec 64

/-! ## Blocks -/

/-- A block hashed: its tag and its words. -/
abbrev Asked := List UInt8 → List Word → Prop

/-- Two blocks that were hashed have one digest, or one has the digest of the empty leaf. -/
def Collide (Q : Asked) : Prop :=
  (∃ tag a b, Q tag a ∧ Q tag b ∧ a ≠ b ∧ hash32Lo tag a = hash32Lo tag b) ∨ ∃ tag a, Q tag a ∧ hash32Lo tag a = emptyLeaf

theorem Collide.or {Q : Asked} {tag : List UInt8} {a b : List Word} (ha : Q tag a) (hb : Q tag b) (h : hash32Lo tag a = hash32Lo tag b) :
    a = b ∨ Collide Q := by
  by_cases e : a = b
  · exact .inl e
  · exact .inr (.inl ⟨tag, a, b, ha, hb, e, h⟩)

/-- A note. -/
structure Note where
  asset : List Word
  amount : Word
  owner : List Word
  tag : List Word
  salt : List Word
  deriving DecidableEq

def Note.block (n : Note) : List Word := note5Words n.asset n.amount n.owner n.tag n.salt
def Note.cm (n : Note) : List Word := note5Commit n.asset n.amount n.owner n.tag n.salt

structure Note.Shaped (n : Note) : Prop where
  asset : n.asset.length = 4
  owner : n.owner.length = 4
  tag : n.tag.length = 4
  salt : n.salt.length = 3

theorem Note.block_inj {m n : Note} (hm : m.Shaped) (hn : n.Shaped) (h : m.block = n.block) : m = n := by
  obtain ⟨a, v, o, t, s⟩ := m; obtain ⟨a', v', o', t', s'⟩ := n
  obtain ⟨ha, ho, ht, _⟩ := hm; obtain ⟨ha', ho', ht', _⟩ := hn
  simp only at ha ho ht ha' ho' ht'
  simp only [Note.block, note5Words] at h
  obtain ⟨h, es⟩ := List.append_inj h (by simp [ha, ho, ht, ha', ho', ht'])
  obtain ⟨h, et⟩ := List.append_inj h (by simp [ha, ho, ha', ho'])
  obtain ⟨h, eo⟩ := List.append_inj h (by simp [ha, ha'])
  obtain ⟨ea, ev⟩ := List.append_inj h (ha.trans ha'.symm)
  simp only [List.cons.injEq, and_true] at ev
  subst ea ev eo et es; rfl

/-- One commitment, one note. -/
theorem Note.cm_inj {Q : Asked} {m n : Note} (hm : m.Shaped) (hn : n.Shaped) (qm : Q note5Tag m.block) (qn : Q note5Tag n.block)
    (h : m.cm = n.cm) : m = n ∨ Collide Q :=
  (Collide.or qm qn h).imp (Note.block_inj hm hn) id

/-! ## Spends -/

/-- An input of a spend, opened. -/
structure Input (d : Nat) (scope : List Word) where
  anchor : List Word
  nf : List Word
  asset : List Word
  value : Word
  opened : ValidInput5 d anchor scope nf asset value

variable {d : Nat} {scope : List Word}

def Input.note (x : Input d scope) : Note :=
  ⟨x.opened.asset, x.opened.amt, ownerRoot5 (pkPrf5 x.opened.skSpend) x.opened.guardRoot, x.opened.appTag, x.opened.salt⟩

theorem Input.shaped (x : Input d scope) : x.note.Shaped := ⟨x.opened.hasset, rfl, x.opened.happ, x.opened.hsalt⟩

/-- What the trace hashed for an input, its path aside. -/
structure Input.Hashed (Q : Asked) (x : Input d scope) : Prop where
  pk : Q pk5Tag x.opened.skSpend
  own : Q own5Tag (pkPrf5 x.opened.skSpend ++ x.opened.guardRoot)
  note : Q note5Tag x.note.block

/-! ## The ledger -/

/-- An account of notes: those made, in the tree's order; the places of the spent ones; and what its receiver keeps. -/
structure Notes where
  made : List Note
  used : List Nat
  spent : List (List Word)
  anchors : List (List Word)

/-- The tree over the first notes. -/
def leavesOf (l : List Note) : Pool := fun i => (l[i]?).map Note.cm

/-- Whoever spent the note at `i` had a key of its owner, and the note's nullifier under it is kept. -/
def SpentAt (Q : Asked) (scope : List Word) (n : Note) (spent : List (List Word)) (i : Nat) : Prop :=
  ∃ sk guard, sk.length = 4 ∧ guard.length = 4 ∧ Q pk5Tag sk ∧ Q own5Tag (pkPrf5 sk ++ guard) ∧ n.owner = ownerRoot5 (pkPrf5 sk) guard ∧
    note5Nullifier sk n.cm (BitVec.ofNat 64 i) scope ∈ spent

structure Good (Q : Asked) (d : Nat) (scope : List Word) (L : Notes) : Prop where
  shaped : ∀ n ∈ L.made, n.Shaped ∧ Q note5Tag n.block
  /-- Each root kept is of the tree at some time. -/
  roots : ∀ a ∈ L.anchors, ∃ k, a = pool5Root d (leavesOf (L.made.take k))
  used : ∀ i ∈ L.used, ∃ n, L.made[i]? = some n ∧ SpentAt Q scope n L.spent i

/-- What the unspent notes from place `i` on have of an asset. -/
def liveFrom (used : List Nat) (a : List Word) : Nat → List Note → Nat
  | _, [] => 0
  | i, n :: l => (if n.asset = a ∧ i ∉ used then n.amount.toNat else 0) + liveFrom used a (i + 1) l

def Notes.live (L : Notes) (a : List Word) : Nat := liveFrom L.used a 0 L.made

/-- What some notes have of an asset. -/
def total (a : List Word) : List Note → Nat
  | [] => 0
  | n :: l => (if n.asset = a then n.amount.toNat else 0) + total a l

theorem total_append (a : List Word) : ∀ l m : List Note, total a (l ++ m) = total a l + total a m
  | [], m => by simp [total]
  | n :: l, m => by simp only [List.cons_append, total, total_append a l m]; omega

theorem liveFrom_append (used : List Nat) (a : List Word) : ∀ (l m : List Note) (i : Nat), (∀ j ∈ used, j < i + l.length) →
    liveFrom used a i (l ++ m) = liveFrom used a i l + total a m
  | [], m, i, h => by
    induction m generalizing i with
    | nil => rfl
    | cons n m ih =>
      have fresh : i ∉ used := fun hi => by have := h i hi; simp at this
      have := ih (i + 1) (fun j hj => by have := h j hj; simp at this ⊢; omega)
      simp only [List.nil_append, liveFrom, total, fresh, not_false_eq_true, and_true, Nat.zero_add] at this ⊢
      rw [this]
  | n :: l, m, i, h => by
    simp only [List.cons_append, liveFrom]
    rw [liveFrom_append used a l m (i + 1) fun j hj => by have := h j hj; simp only [List.length_cons] at this; omega]
    omega

theorem liveFrom_skip (used : List Nat) (a : List Word) (j : Nat) : ∀ (l : List Note) (i : Nat), j < i →
    liveFrom (j :: used) a i l = liveFrom used a i l
  | [], _, _ => rfl
  | n :: l, i, h => by
    simp only [liveFrom, List.mem_cons, not_or]
    rw [liveFrom_skip used a j l (i + 1) (by omega)]
    simp only [show i ≠ j by omega, not_false_eq_true, true_and]

/-- Spending an unspent note takes its value away. -/
theorem liveFrom_spend (used : List Nat) (a : List Word) {j : Nat} (hj : j ∉ used) : ∀ (l : List Note) (i : Nat) {n : Note},
    i ≤ j → l[j - i]? = some n → liveFrom (j :: used) a i l + (if n.asset = a then n.amount.toNat else 0) = liveFrom used a i l
  | [], _, _, _, h => by simp at h
  | m :: l, i, n, le, h => by
    simp only [liveFrom, List.mem_cons, not_or]
    by_cases e : i = j
    · subst e
      simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at h
      subst h
      rw [liveFrom_skip used a i l (i + 1) (by omega)]
      simp only [not_true_eq_false, and_false, ite_false, hj, not_false_eq_true, and_true]
      omega
    · have lt : i < j := by omega
      rw [show j - i = (j - (i + 1)) + 1 by omega, List.getElem?_cons_succ] at h
      have := liveFrom_spend used a hj l (i + 1) (by omega) h
      simp only [e, not_false_eq_true, true_and]
      omega

/-! ## One spend -/

/-- Something hashed is broken. The last case is of the path a trace shows from its own commitment. -/
def Break (Q : Asked) (d : Nat) (made : List Note) (x : Input d scope) : Prop :=
  Collide Q ∨ ∃ k, x.anchor = pool5Root d (leavesOf (made.take k)) ∧ PathsCollide d (leavesOf (made.take k)) x.note.cm x.opened.leafIdx.toNat

/-- The ledger after an input is spent: its note is one the ledger has, at the index the trace names. -/
def Notes.spend (L : Notes) (x : Input d scope) : Notes :=
  { L with used := if x.opened.isDummy then L.used else x.opened.leafIdx.toNat :: L.used, spent := x.nf :: L.spent }

theorem Good.used_lt {Q : Asked} {L : Notes} (g : Good Q d scope L) : ∀ j ∈ L.used, j < 0 + L.made.length := fun j hj => by
  obtain ⟨n, h, _⟩ := g.used j hj
  have := (List.getElem?_eq_some_iff.1 h).1; omega

theorem leaves_length (l : List Note) : ∀ j leaf, leavesOf l j = some leaf → leaf.length = 4 := by
  intro j leaf h
  simp only [leavesOf, Option.map_eq_some_iff] at h
  obtain ⟨n, _, rfl⟩ := h; rfl

theorem pk_length (sk : List Word) : (pkPrf5 sk).length = 4 := rfl

theorem member_of {a r cm : List Word} {i : Nat} (e : a = r) (m : QuadMemberAt d a cm i) : QuadMemberAt d r cm i := e ▸ m

/-- A shaped note whose commitment a path shows at `i` under a kept root is the note made at `i`; or two hashed blocks collide, or that
path's calls and the tree's do. -/
theorem Good.opened_at {Q : Asked} {L : Notes} (g : Good Q d scope L) {a : List Word} {n : Note} {i : Nat} (known : a ∈ L.anchors)
    (sn : n.Shaped) (qn : Q note5Tag n.block) (path : QuadMemberAt d a n.cm i) :
    L.made[i]? = some n ∨ Collide Q ∨ ∃ k, a = pool5Root d (leavesOf (L.made.take k)) ∧ PathsCollide d (leavesOf (L.made.take k)) n.cm i := by
  obtain ⟨k, root⟩ := g.roots _ known
  have slot : SlotResolved d (leavesOf (L.made.take k)) n.cm i := slotResolved_of_member d _ (leaves_length _) rfl (member_of root path)
  rcases slot with c | e | at_
  · exact .inr (.inr ⟨k, root, c⟩)
  · exact .inr (.inl (.inr ⟨_, _, qn, e⟩))
  · -- The slot has the commitment, so its note is this one.
    simp only [leavesOf, Option.map_eq_some_iff] at at_
    obtain ⟨m, hm, cm⟩ := at_
    have hm : L.made[i]? = some m := by
      rw [List.getElem?_take] at hm; split at hm
      · exact hm
      · cases hm
    obtain ⟨sm, qm⟩ := g.shaped m (List.mem_of_getElem? hm)
    rcases Note.cm_inj sm sn qm qn cm with rfl | c
    · exact .inl hm
    · exact .inr (.inl c)

/-- A spend of a real note with a new nullifier names a note that was made and is not spent; or something is broken. -/
theorem input_unspent {Q : Asked} {L : Notes} (g : Good Q d scope L) (x : Input d scope) (hx : x.Hashed Q) (known : x.anchor ∈ L.anchors)
    (fresh : x.nf ∉ L.spent) (real : x.opened.isDummy = false) :
    (L.made[x.opened.leafIdx.toNat]? = some x.note ∧ x.opened.leafIdx.toNat ∉ L.used) ∨ Break Q d L.made x := by
  rcases g.opened_at known x.shaped hx.note (x.opened.hrealMember real) with hn | c | c
  · refine (Classical.em (x.opened.leafIdx.toNat ∈ L.used)).elim (fun old => ?_) fun h => .inl ⟨hn, h⟩
    -- Spent before: by a key of the same owner, so by the same key, under the same nullifier.
    obtain ⟨m, hm, sk, gd, l₁, _, q₁, q₂, own, nf⟩ := g.used _ old
    obtain rfl := Option.some.inj (hn.symm.trans hm)
    have own : ownerRoot5 (pkPrf5 x.opened.skSpend) x.opened.guardRoot = ownerRoot5 (pkPrf5 sk) gd := own
    rcases Collide.or hx.own q₂ own with e | c
    rotate_left
    · exact .inr (.inl c)
    obtain ⟨e, _⟩ := List.append_inj e ((pk_length _).trans (pk_length _).symm)
    rcases Collide.or hx.pk q₁ e with e | c
    rotate_left
    · exact .inr (.inl c)
    subst e
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq] at nf
    have same : x.nf = note5Nullifier x.opened.skSpend x.note.cm x.opened.leafIdx scope := x.opened.hnf
    exact absurd (same ▸ nf) fresh
  · exact .inr (.inl c)
  · exact .inr (.inr c)

/-- **A spend with a new nullifier takes a note that was there and unspent**, of the trace's asset and value; or something is broken. -/
theorem consume_ok {Q : Asked} {L : Notes} (g : Good Q d scope L) (x : Input d scope) (hx : x.Hashed Q) (known : x.anchor ∈ L.anchors)
    (fresh : x.nf ∉ L.spent) :
    (Good Q d scope (L.spend x) ∧ ∀ a, (L.spend x).live a + (if x.asset = a then x.value.toNat else 0) = L.live a) ∨ Break Q d L.made x := by
  have keep : ∀ {n i}, SpentAt Q scope n L.spent i → SpentAt Q scope n (x.nf :: L.spent) i := fun ⟨sk, gd, h₁, h₂, h₃, h₄, h₅, h₆⟩ =>
    ⟨sk, gd, h₁, h₂, h₃, h₄, h₅, List.mem_cons_of_mem _ h₆⟩
  cases real : x.opened.isDummy with
  | true =>
    -- An input of nothing.
    have v : x.value = 0#64 := by have := x.opened.heff; rwa [real] at this
    refine .inl ⟨⟨g.shaped, g.roots, fun i hi => ?_⟩, fun a => ?_⟩
    · simp only [Notes.spend, real, ite_true] at hi
      obtain ⟨n, h, s⟩ := g.used i hi; exact ⟨n, h, keep s⟩
    · simp only [Notes.live, Notes.spend, real, ite_true, v]; simp
  | false =>
    have v : x.value = x.opened.amt := by have := x.opened.heff; rwa [real] at this
    have asset : x.note.asset = x.asset := x.opened.hrealAsset real
    rcases input_unspent g x hx known fresh real with ⟨hn, old⟩ | b
    rotate_left
    · exact .inr b
    refine .inl ⟨⟨g.shaped, g.roots, fun i hi => ?_⟩, fun a => ?_⟩
    · simp only [Notes.spend, real, Bool.false_eq_true, ite_false, List.mem_cons] at hi
      rcases hi with rfl | hi
      · refine ⟨_, hn, x.opened.skSpend, x.opened.guardRoot, x.opened.hsk, x.opened.hguard, hx.pk, hx.own, rfl, ?_⟩
        rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
        exact List.mem_cons.2 (.inl x.opened.hnf.symm)
      · obtain ⟨n, h, s⟩ := g.used i hi; exact ⟨n, h, keep s⟩
    · have := liveFrom_spend L.used a old L.made 0 (Nat.zero_le _) (n := x.note) (by simpa using hn)
      simp only [Notes.live, Notes.spend, real, Bool.false_eq_true, ite_false, v, ← asset]
      exact this

/-- What inputs have of an asset. -/
def taken (a : List Word) : List (Input d scope) → Nat
  | [] => 0
  | x :: l => (if x.asset = a then x.value.toNat else 0) + taken a l

/-- A receiver spends inputs one after another: each under a root it keeps, with a nullifier it does not have yet. -/
def Notes.spendAll : Notes → List (Input d scope) → Option Notes
  | L, [] => some L
  | L, x :: l => if x.anchor ∈ L.anchors ∧ x.nf ∉ L.spent then (L.spend x).spendAll l else none

theorem spendAll_ok {Q : Asked} : ∀ (l : List (Input d scope)) {L L' : Notes}, Good Q d scope L → (∀ x ∈ l, x.Hashed Q) →
    L.spendAll l = some L' → (Good Q d scope L' ∧ L'.made = L.made ∧ ∀ a, L'.live a + taken a l = L.live a) ∨ ∃ x ∈ l, Break Q d L.made x
  | [], L, L', g, _, h => by
    obtain rfl := Option.some.inj h
    exact .inl ⟨g, rfl, fun _ => rfl⟩
  | x :: l, L, L', g, hq, h => by
    simp only [Notes.spendAll] at h
    split at h
    · rename_i c
      rcases consume_ok g x (hq x List.mem_cons_self) c.1 c.2 with ⟨g₁, v⟩ | b
      · rcases spendAll_ok l g₁ (fun y hy => hq y (List.mem_cons_of_mem _ hy)) h with ⟨g₂, m, v'⟩ | ⟨y, hy, b⟩
        · refine .inl ⟨g₂, m, fun a => ?_⟩
          have := v a; have := v' a; simp only [taken]; omega
        · exact .inr ⟨y, List.mem_cons_of_mem _ hy, b⟩
      · exact .inr ⟨x, List.mem_cons_self, b⟩
    · cases h

/-! ## Legs -/

/-- A leg of the account: the inputs spent, the notes made, and what the account moves of each asset. -/
structure Act (d : Nat) (scope : List Word) where
  ins : List (Input d scope)
  outs : List Note
  moved : List Word → Int
  rest : List Word → Nat

/-- It adds up. -/
def Act.Even (t : Act d scope) : Prop := ∀ a, (taken a t.ins : Int) + t.moved a = total a t.outs + t.rest a

structure Act.Hashed (Q : Asked) (t : Act d scope) : Prop where
  ins : ∀ x ∈ t.ins, x.Hashed Q
  outs : ∀ n ∈ t.outs, n.Shaped ∧ Q note5Tag n.block

/-- The ledger after a leg: the notes are added and the new root is kept. The receiver may forget old ones. -/
def Notes.act (L : Notes) (t : Act d scope) : Option Notes :=
  (L.spendAll t.ins).map fun M =>
    { M with made := M.made ++ t.outs, anchors := pool5Root d (leavesOf (M.made ++ t.outs)) :: M.anchors }

/-- Notes are added, and the new root is kept. -/
theorem Good.grow {Q : Asked} {L : Notes} (g : Good Q d scope L) {l : List Note} (h : ∀ n ∈ l, n.Shaped ∧ Q note5Tag n.block) :
    Good Q d scope { L with made := L.made ++ l, anchors := pool5Root d (leavesOf (L.made ++ l)) :: L.anchors } := by
  refine ⟨fun n hn => ?_, fun a ha => ?_, fun i hi => ?_⟩
  · rcases List.mem_append.1 hn with hn | hn
    · exact g.shaped n hn
    · exact h n hn
  · rcases List.mem_cons.1 ha with rfl | ha
    · exact ⟨(L.made ++ l).length, by rw [List.take_length]⟩
    · obtain ⟨k, rfl⟩ := g.roots a ha
      refine ⟨min k L.made.length, ?_⟩
      rw [List.take_append_of_le_length (Nat.min_le_right _ _), ← List.take_take, List.take_length]
  · obtain ⟨n, hn, s⟩ := g.used i hi
    exact ⟨n, by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 hn).1]; exact hn, s⟩

theorem act_ok {Q : Asked} {L L' : Notes} {t : Act d scope} (g : Good Q d scope L) (hq : t.Hashed Q) (h : L.act t = some L') :
    (Good Q d scope L' ∧ ∀ a, L'.live a + taken a t.ins = L.live a + total a t.outs) ∨ ∃ x ∈ t.ins, Break Q d L.made x := by
  simp only [Notes.act, Option.map_eq_some_iff] at h
  obtain ⟨M, hM, rfl⟩ := h
  refine (spendAll_ok t.ins g hq.ins hM).imp (fun ⟨gM, _, v⟩ => ⟨gM.grow hq.outs, fun a => ?_⟩) id
  have := v a
  have := liveFrom_append M.used a M.made t.outs 0 gM.used_lt
  simp only [Notes.live] at *; omega

/-- Legs, one after another: the ledger, and what the account holds of each asset. -/
def Notes.acts : Notes → (List Word → Int) → List (Act d scope) → Option (Notes × (List Word → Int))
  | L, port, [] => some (L, port)
  | L, port, t :: ts => (L.act t).bind fun M => M.acts (fun a => port a + t.moved a) ts

/-- The rests of some legs. -/
def rests (a : List Word) : List (Act d scope) → Nat
  | [] => 0
  | t :: ts => t.rest a + rests a ts

/-- **The notes stay covered.** Over any legs whose proofs hold, the account has of every asset what its unspent notes are worth, what it
had over that before, and the rests: no leg makes value, and none takes a note twice. Otherwise something a leg hashed is broken. -/
theorem live_covered {Q : Asked} : ∀ (ts : List (Act d scope)) {L L' : Notes} {port port' : List Word → Int}, Good Q d scope L →
    (∀ t ∈ ts, t.Hashed Q ∧ t.Even) → L.acts port ts = some (L', port') →
    (Good Q d scope L' ∧ ∀ a, port' a - L'.live a = port a - L.live a + rests a ts) ∨
      ∃ t ∈ ts, ∃ x ∈ t.ins, ∃ made, Break Q d made x
  | [], L, L', port, port', g, _, h => by
    simp only [Notes.acts, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact .inl ⟨g, fun a => by simp [rests]⟩
  | t :: ts, L, L', port, port', g, hq, h => by
    simp only [Notes.acts, Option.bind_eq_some_iff] at h
    obtain ⟨M, hM, h⟩ := h
    obtain ⟨q, even⟩ := hq t List.mem_cons_self
    rcases act_ok g q hM with ⟨gM, v⟩ | ⟨x, hx, b⟩
    · rcases live_covered ts gM (fun u hu => hq u (List.mem_cons_of_mem _ hu)) h with ⟨g', v'⟩ | ⟨u, hu, r⟩
      · refine .inl ⟨g', fun a => ?_⟩
        have := v a; have := v' a; have := even a; simp only [rests]; omega
      · exact .inr ⟨u, List.mem_cons_of_mem _ hu, r⟩
    · exact .inr ⟨t, List.mem_cons_self, x, hx, _, b⟩

/-- **The list of nullifiers is what stops a second spend.** One leg twice: the second time it is refused; where its nullifier is
forgotten in between it is accepted. -/
#tooth tooth_double_spend : ∀ {L M : Notes} {t : Act d scope} {x : Input d scope} {l : List (Input d scope)}, t.ins = x :: l →
    L.act t = some M → M.act t = none ∧ (x.anchor ∈ L.anchors → l = [] → ({ M with spent := L.spent }.act t).isSome = true) := by
  intro L M t x l e h
  have kept : ∀ (l : List (Input d scope)) {A B : Notes}, A.spendAll l = some B →
      (∀ n ∈ A.spent, n ∈ B.spent) ∧ (∀ a ∈ A.anchors, a ∈ B.anchors) := by
    intro l
    induction l with
    | nil => intro A B h; obtain rfl := Option.some.inj h; exact ⟨fun _ h => h, fun _ h => h⟩
    | cons y l ih =>
      intro A B h
      simp only [Notes.spendAll] at h
      split at h
      · obtain ⟨h₁, h₂⟩ := ih h
        exact ⟨fun n hn => h₁ n (List.mem_cons_of_mem _ hn), h₂⟩
      · cases h
  simp only [Notes.act, e, Notes.spendAll, Option.map_eq_some_iff] at h
  obtain ⟨A, hA, rfl⟩ := h
  split at hA
  · rename_i c
    obtain ⟨h₁, h₂⟩ := kept l hA
    have mem : x.nf ∈ A.spent := h₁ _ List.mem_cons_self
    refine ⟨?_, fun ha hl => ?_⟩
    · simp only [Notes.act, e, Notes.spendAll, mem, not_true_eq_false, and_false, ite_false, Option.map_none]
    · subst hl
      simp only [Notes.act, e, Notes.spendAll, List.mem_cons, h₂ _ ha, or_true, c.2, not_false_eq_true, and_self, ite_true, Option.map_some,
        Option.isSome_some]
  · cases hA

#assert_std_axioms Note.cm_inj Good.opened_at input_unspent Good.grow consume_ok spendAll_ok act_ok live_covered tooth_double_spend

#assert_std_axioms Collide.or Note.block_inj Input.shaped total_append liveFrom_append liveFrom_skip
  liveFrom_spend Good.used_lt leaves_length pk_length member_of

end PanZk.Pool.NoteLedger
