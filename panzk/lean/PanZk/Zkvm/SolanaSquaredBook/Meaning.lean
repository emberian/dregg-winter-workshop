-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredBook.Accounts

/-!
# What a claim of the step book says, and the ledger under its tree

`Meaning be inst l`: the statement whose blocks are `l` holds, for the kernel's verifiers. `Held`
is what the checker of a claim establishes: the claim is the digest of blocks whose statement holds. The `*_held` lemmas
read a claim the book made back: the statement checked is the one the book made, or `Broken`.
-/

namespace PanZk.Zkvm.SolanaSquared.Book

set_option autoImplicit false

variable {H : Comp} {Q : Asked} {P : Type}

/-! ## Evidence -/

/-- One thing a transaction did, as its evidence states it. -/
inductive EvItem where
  | write (k : Dg) (old : Option Account) (new : Account)
  | call (key com : Dg) (d0 a d1 : Word)
  | exit (x : Crossing)
  /-- Tokens of the layer above left, of the asset `a`. -/
  | sent (x : Crossing) (a : Word)
  /-- The message was ordered above, by the entry of the queue taken in last. Its transaction's first item, if any. -/
  | posted

/-- The leaf of an account that may not be there. -/
def leafOf (H : Comp) (k : Dg) : Option Account → Dg
  | none => Dg.zero
  | some a => chain H (enc (wide k) a)

def EvItem.blocks (H : Comp) (tx : Dg) : EvItem → List Dg
  | .write k old new => [⟨6#64, 0#64, 0#64, 0#64⟩, chain H [leafOf H k old, leafOf H k (some new)]]
  | .call key com d0 a d1 => [⟨7#64, 0#64, 0#64, 0#64⟩, chain H (callOf tx key com d0 a d1)]
  | .exit x => [⟨8#64, x.n, x.kind, 0#64⟩, x.to, x.data]
  | .sent x a => [⟨20#64, x.n, x.kind, a⟩, x.to, x.data]
  | .posted => [SolanaSquared.Book.posted]

/-- The accounts of an item are ones the book keeps, and the blocks of its digests were asked. -/
def EvItem.In (H : Comp) (Q : Asked) (tx : Dg) : EvItem → Prop
  | .write k old new => ChainIn H Q Dg.zero [leafOf H k old, leafOf H k (some new)] ∧ GoodAcc new ∧ ChainIn H Q Dg.zero (enc (wide k) new) ∧
      ∀ a, old = some a → GoodAcc a ∧ ChainIn H Q Dg.zero (enc (wide k) a)
  | .call key com d0 a d1 => ChainIn H Q Dg.zero (callOf tx key com d0 a d1)
  | .exit _ | .sent _ _ | .posted => True

def EvItem.write? : EvItem → Option (Dg × Option Account × Account)
  | .write k o n => some (k, o, n)
  | _ => none

def EvItem.call? : EvItem → Option (Key × Digest × PanZk.Bushel.DeltaVec)
  | .call k c d0 a d1 => some (wide k, wide c, deltasOf d0 a d1)
  | _ => none

def EvItem.exit? : EvItem → Option (Asset × Nat)
  | .exit x => some (native, x.n.toNat)
  | .sent x a => some (a, x.n.toNat)
  | _ => none

/-- The statement of the evidence for a transaction that did `l`. -/
def stOf (tx : Dg) (slot fee : Word) (l : List EvItem) : SvmStatement where
  tx := wide tx
  slot := slot.toNat
  before := (l.filterMap EvItem.write?).map fun w => (wide w.1, w.2.1)
  after := (l.filterMap EvItem.write?).map fun w => (wide w.1, w.2.2)
  calls := l.filterMap EvItem.call?
  exits := l.filterMap EvItem.exit?
  fee := fee.toNat

def evBlocks (H : Comp) (tx : Dg) (slot fee : Word) (l : List EvItem) : List Dg :=
  tx :: (l.flatMap (EvItem.blocks H tx) ++ [evEnd fee slot])

theorem leaf_inj (nb : ¬ Broken H Q) {k k' : Dg} {a b : Account} (ha : GoodAcc a) (hb : GoodAcc b)
    (qa : ChainIn H Q Dg.zero (enc (wide k) a)) (qb : ChainIn H Q Dg.zero (enc (wide k') b))
    (h : chain H (enc (wide k) a) = chain H (enc (wide k') b)) : k = k' ∧ a = b := by
  have e := chain_eq nb qa qb h
  have hd : ∀ (k : Dg) (a : Account), (enc (wide k) a).head? = some k := by
    intro k a
    cases a with
    | svm l t x => cases t with
      | none => simp [enc, nar_wide]
      | some t => obtain ⟨_, _⟩ := t; simp [enc, nar_wide]
    | mint => simp [enc, nar_wide]
    | vk => simp [enc, nar_wide]
  have hk : k = k' := by have := congrArg List.head? e; rw [hd, hd] at this; exact Option.some.inj this
  subst hk
  exact ⟨rfl, enc_inj ha hb e⟩

theorem enc_ne (k : Key) (a : Account) : enc k a ≠ [] := by
  cases a with
  | svm l t x => cases t with
    | none => simp [enc]
    | some t => obtain ⟨_, _⟩ := t; simp [enc]
  | mint => simp [enc]
  | vk => simp [enc]

theorem item_inj (nb : ¬ Broken H Q) {tx : Dg} {x y : EvItem} (hx : x.In H Q tx) (hy : y.In H Q tx)
    (h : x.blocks H tx = y.blocks H tx) : x = y := by
  cases x <;> cases y <;> simp only [EvItem.blocks, List.cons.injEq, and_true, true_and, Dg.mk.injEq] at h
  case write.write k o n k' o' n' =>
    obtain ⟨q, gn, qn, go⟩ := hx
    obtain ⟨q', gn', qn', go'⟩ := hy
    have e := chain_eq nb q q' h
    simp only [List.cons.injEq, and_true] at e
    obtain ⟨rfl, rfl⟩ := leaf_inj nb gn gn' qn qn' e.2
    cases o with
    | none =>
      cases o' with
      | none => rfl
      | some b => exact absurd e.1.symm (chain_ne_zero nb (go' b rfl).2 (enc_ne _ _))
    | some a =>
      cases o' with
      | none => exact absurd e.1 (chain_ne_zero nb (go a rfl).2 (enc_ne _ _))
      | some b => obtain ⟨_, rfl⟩ := leaf_inj nb (go a rfl).1 (go' b rfl).1 (go a rfl).2 (go' b rfl).2 e.1; rfl
  case call.call =>
    have e := chain_eq nb hx hy h
    simp only [callOf, List.cons.injEq, Dg.mk.injEq, and_true, true_and] at e
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := e; rfl
  case exit.exit x y => obtain ⟨⟨h₁, h₂⟩, h₃, h₄⟩ := h; cases x; cases y; simp_all
  case sent.sent x a y b => obtain ⟨⟨h₁, h₂, h₅⟩, h₃, h₄⟩ := h; cases x; cases y; simp_all
  all_goals (first | rfl | exact absurd h (by simp [SolanaSquared.Book.posted]) | exact absurd h.1 (by decide) | exact absurd h.1.1 (by decide))

theorem items_inj (nb : ¬ Broken H Q) {tx : Dg} : ∀ {l m : List EvItem}, (∀ x ∈ l, x.In H Q tx) → (∀ x ∈ m, x.In H Q tx) →
    l.flatMap (EvItem.blocks H tx) = m.flatMap (EvItem.blocks H tx) → l = m := by
  -- The first block says how many there are.
  have ne : ∀ x : EvItem, x.blocks H tx ≠ [] := fun x => by cases x <;> simp [EvItem.blocks]
  have same : ∀ (x y : EvItem) (r t : List Dg), x.blocks H tx ++ r = y.blocks H tx ++ t → (x.blocks H tx).length = (y.blocks H tx).length := by
    intro x y r t h
    cases x <;> cases y <;> first
      | rfl
      | (simp only [EvItem.blocks, SolanaSquared.Book.posted, List.cons_append, List.cons.injEq, Dg.mk.injEq] at h
         exact absurd h.1.1 (by decide))
  intro l
  induction l with
  | nil =>
    intro m _ _ h
    cases m with
    | nil => rfl
    | cons y m => exact absurd (List.append_eq_nil_iff.1 h.symm).1 (ne y)
  | cons x l ih =>
    intro m hl hm h
    cases m with
    | nil => exact absurd (List.append_eq_nil_iff.1 h).1 (ne x)
    | cons y m =>
      simp only [List.flatMap_cons] at h
      obtain ⟨h₁, h₂⟩ := List.append_inj h (same x y _ _ h)
      rw [item_inj nb (hl _ List.mem_cons_self) (hm _ List.mem_cons_self) h₁,
        ih (fun z hz => hl z (List.mem_cons_of_mem _ hz)) (fun z hz => hm z (List.mem_cons_of_mem _ hz)) h₂]

/-! ## Claims -/

/-- What the proof of a leg states, in the kernel's terms. -/
def legSt (tx key com : Dg) (d0 a d1 : Word) (before : Dg) (nonce slot : Word) : LegStatement :=
  ⟨wide tx, wide key, nonce.toNat, slot.toNat, wide before, wide com, deltasOf d0 a d1⟩

/-- Evidence that the message was ordered, and not signed, is what a transaction that an entry of the queue opened has, and no other. -/
def OrderedAs (l : List EvItem) (e : Evidence P) : Prop := (∃ p, e = .ordered p) ↔ EvItem.posted ∈ l

/-- The deposit that an entry of a kind with something beside lamports is. -/
def entryOf (k s : Dg) (n kind : Word) : Deposit :=
  if kind = kCall then ⟨native, n.toNat, wide k, some (wide s), none, none⟩ else ⟨native, n.toNat, wide k, none, some (wide s), none⟩

/-- The statement with the blocks `l` holds. -/
inductive Meaning (H : Comp) (Q : Asked) (be : Backend P) (inst : Dg) : List Dg → Prop where
  | leg (tx key com : Dg) (d0 a d1 : Word) (before vk : Dg) (nonce slot : Word) (p : P)
      (h : be.leg (wide vk) (legSt tx key com d0 a d1 before nonce slot) p = true) :
      Meaning H Q be inst (legOf tx key com d0 a d1 before vk inst nonce slot)
  | consent (vk key vk' : Dg) (n : Word) (p : P) (hu : ChainIn H Q Dg.zero (handoverOf key vk' n))
      (h : be.handover (wide vk) (wide (chain H (handoverOf key vk' n))) (wide key) n.toNat (wide vk') p = true) :
      Meaning H Q be inst (consentOf vk (chain H (handoverOf key vk' n)))
  | floor (f vk : Dg) (p : P) (h : be.floor (wide f) (wide vk) p = true) : Meaning H Q be inst (floorOf f vk)
  | evidence (tx : Dg) (slot fee : Word) (l : List EvItem) (e : Evidence P) (once : ((l.filterMap EvItem.write?).map (·.1)).Nodup)
      (hl : ∀ x ∈ l, x.In H Q tx) (ord : OrderedAs l e) (h : evidenceOk be (stOf tx slot fee l) e = true) :
      Meaning H Q be inst (evBlocks H tx slot fee l)
  | stuck (root k s : Dg) (n kind : Word) (p : P) (h : be.stuck (wide root) (entryOf k s n kind) p = true) :
      Meaning H Q be inst (stuckOf root k s n kind)

/-- The claim `x` was checked. -/
def Held (H : Comp) (Q : Asked) (be : Backend P) (inst : Dg) (x : Dg) : Prop :=
  ∃ l, Meaning H Q be inst l ∧ ChainIn H Q Dg.zero l ∧ chain H l = x

variable {be : Backend P} {inst : Dg}

theorem held_list (nb : ¬ Broken H Q) {l : List Dg} (hl : ChainIn H Q Dg.zero l) (h : Held H Q be inst (chain H l)) :
    Meaning H Q be inst l := by
  obtain ⟨m, hm, hq, e⟩ := h
  rw [chain_eq nb hl hq e.symm]; exact hm

theorem last_ev (tx : Dg) (slot fee : Word) (l : List EvItem) : (evBlocks H tx slot fee l).getLast? = some (evEnd fee slot) := by
  rw [evBlocks, ← List.cons_append, List.getLast?_append]; rfl

theorem leg_held {tx key com : Dg} {d0 a d1 : Word} {before vk : Dg} {nonce slot : Word}
    (h : Meaning H Q be inst (legOf tx key com d0 a d1 before vk inst nonce slot)) :
    ∃ p, be.leg (wide vk) (legSt tx key com d0 a d1 before nonce slot) p = true := by
  generalize e : legOf tx key com d0 a d1 before vk inst nonce slot = l at h
  cases h with
  | leg tx' key' com' d0' a' d1' before' vk' nonce' slot' p h =>
    simp only [legOf, callOf, List.cons_append, List.nil_append, List.cons.injEq, Dg.mk.injEq, and_true, true_and] at e
    obtain ⟨rfl, rfl, rfl, ⟨rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl⟩ := e
    exact ⟨p, h⟩
  | consent => simp [legOf, callOf, consentOf] at e
  | floor => simp [legOf, callOf, floorOf] at e
  | stuck => simp [legOf, callOf, stuckOf] at e
  | evidence tx' slot' fee l' =>
    have := congrArg List.getLast? e
    rw [last_ev] at this
    simp [legOf, callOf, evEnd] at this

theorem consent_held (nb : ¬ Broken H Q) {vk key vk' : Dg} {n : Word} (hu : ChainIn H Q Dg.zero (handoverOf key vk' n))
    (h : Meaning H Q be inst (consentOf vk (chain H (handoverOf key vk' n)))) :
    ∃ p, be.handover (wide vk) (wide (chain H (handoverOf key vk' n))) (wide key) n.toNat (wide vk') p = true := by
  generalize e : consentOf vk (chain H (handoverOf key vk' n)) = l at h
  cases h with
  | consent vk₁ key₁ vk₂ n₁ p hu₁ h =>
    simp only [consentOf, List.cons.injEq, and_true] at e
    obtain ⟨rfl, e⟩ := e
    have e := chain_eq nb hu hu₁ e
    simp only [handoverOf, List.cons.injEq, Dg.mk.injEq, and_true, true_and] at e
    obtain ⟨rfl, rfl, rfl⟩ := e
    exact ⟨p, h⟩
  | leg => simp [legOf, callOf, consentOf] at e
  | floor f vk₁ => simp [consentOf, floorOf] at e
  | stuck => simp [consentOf, stuckOf] at e
  | evidence tx' slot' fee l' =>
    have := congrArg List.getLast? e
    rw [last_ev] at this
    simp [consentOf, evEnd] at this

theorem floor_held {f vk : Dg} (h : Meaning H Q be inst (floorOf f vk)) : ∃ p, be.floor (wide f) (wide vk) p = true := by
  generalize e : floorOf f vk = l at h
  cases h with
  | floor f' vk' p h =>
    simp only [floorOf, List.cons.injEq, and_true] at e
    obtain ⟨rfl, rfl⟩ := e; exact ⟨p, h⟩
  | leg => simp [legOf, callOf, floorOf] at e
  | consent => simp [consentOf, floorOf] at e
  | stuck => simp [stuckOf, floorOf] at e
  | evidence tx' slot' fee l' =>
    have := congrArg List.getLast? e
    rw [last_ev] at this
    simp [floorOf, evEnd] at this

theorem evidence_held (nb : ¬ Broken H Q) {tx : Dg} {slot fee : Word} {l : List EvItem} (hl : ∀ x ∈ l, x.In H Q tx)
    (h : Meaning H Q be inst (evBlocks H tx slot fee l)) :
    ((l.filterMap EvItem.write?).map (·.1)).Nodup ∧ ∃ e, OrderedAs l e ∧ evidenceOk be (stOf tx slot fee l) e = true := by
  have last := last_ev (H := H) tx slot fee l
  generalize e : evBlocks H tx slot fee l = m at h
  cases h with
  | evidence tx' slot' fee' l' ev once hl' ord h =>
    have e' := e
    simp only [evBlocks, List.cons.injEq] at e'
    obtain ⟨rfl, e'⟩ := e'
    obtain ⟨e₁, e₂⟩ := List.append_inj' e' rfl
    simp only [evEnd, List.cons.injEq, Dg.mk.injEq, and_true, true_and] at e₂
    obtain ⟨rfl, rfl⟩ := e₂
    obtain rfl := items_inj nb hl hl' e₁
    exact ⟨once, ev, ord, h⟩
  | leg => rw [e] at last; simp [legOf, callOf, evEnd] at last
  | consent => rw [e] at last; simp [consentOf, evEnd] at last
  | floor => rw [e] at last; simp [floorOf, evEnd] at last
  | stuck => rw [e] at last; simp [stuckOf, evEnd] at last

theorem stuck_held {root k s : Dg} {n kind : Word} (h : Meaning H Q be inst (stuckOf root k s n kind)) :
    ∃ p, be.stuck (wide root) (entryOf k s n kind) p = true := by
  generalize e : stuckOf root k s n kind = l at h
  cases h with
  | stuck root' k' s' n' kind' p h =>
    simp only [stuckOf, List.cons.injEq, Dg.mk.injEq, and_true, true_and] at e
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := e; exact ⟨p, h⟩
  | leg => simp [legOf, callOf, stuckOf] at e
  | consent => simp [consentOf, stuckOf] at e
  | floor => simp [floorOf, stuckOf] at e
  | evidence tx' slot' fee l' =>
    have := congrArg List.getLast? e
    rw [last_ev] at this
    simp [stuckOf, evEnd] at this

/-! ## The ledger under its tree -/

theorem absent_of_leaf (nb : ¬ Broken H Q) {k : Dg} {l : Ledger} (hc : ∀ e ∈ l, ChainIn H Q Dg.zero (enc e.1 e.2))
    (h : accLeaf H l (slotOf k) = Dg.zero) : ∀ e ∈ l, slot e.1 ≠ slotOf k := by
  unfold accLeaf at h
  split at h
  · rename_i e he
    exact absurd h (chain_ne_zero nb (hc e (List.mem_of_find?_eq_some he)) (enc_ne _ _))
  · rename_i he
    intro e m q
    have := List.find?_eq_none.1 he e m
    simp [q] at this

theorem get_none {k : Dg} : ∀ {l : Ledger}, (∀ e ∈ l, slot e.1 ≠ slotOf k) → get (wide k) l = none
  | [], _ => rfl
  | (j, a) :: l, h => by
    have ne : j ≠ wide k := fun e => h (j, a) List.mem_cons_self (by rw [e]; exact slot_wide k)
    simp only [get, ite_eq_right ne]; exact get_none fun e m => h e (List.mem_cons_of_mem _ m)

theorem put_new {k : Dg} {v : Account} : ∀ {l : Ledger}, (∀ e ∈ l, slot e.1 ≠ slotOf k) → put (wide k) v l = l ++ [(wide k, v)]
  | [], _ => rfl
  | (j, a) :: l, h => by
    have ne : j ≠ wide k := fun e => h (j, a) List.mem_cons_self (by rw [e]; exact slot_wide k)
    simp only [put, ite_eq_right ne, List.cons_append]; rw [put_new fun e m => h e (List.mem_cons_of_mem _ m)]

theorem accLeaf_new {k : Dg} {v : Account} : ∀ {l : Ledger}, (∀ e ∈ l, slot e.1 ≠ slotOf k) →
    accLeaf H (l ++ [(wide k, v)]) = set (accLeaf H l) (slotOf k) (chain H (enc (wide k) v))
  | [], _ => by
    funext i
    simp only [accLeaf, set, List.nil_append, List.find?_cons, slot_wide, List.find?_nil]
    by_cases q : i = slotOf k
    · simp [q]
    · simp [q, show (slotOf k == i) = false by simp [Ne.symm q]]
  | (j, a) :: l, h => by
    funext i
    have ih := congrFun (accLeaf_new (v := v) fun e m => h e (List.mem_cons_of_mem _ m)) i
    simp only [accLeaf, set, List.cons_append, List.find?_cons] at ih ⊢
    by_cases q : slot j = i
    · have ne : ¬ i = slotOf k := fun e => h (j, a) List.mem_cons_self (q.trans e)
      simp [q, ne]
    · simp only [show (slot j == i) = false by simp [q]]; exact ih

/-- **One put, under the tree.** The leaf at `k` was what the ledger has there, and with the account `v` written the tree
is that of `put`. -/
theorem ledger_put (nb : ¬ Broken H Q) {l : Ledger} (g : GoodLedger l) (hi : LedgerIn H Q l) {k old r r' : Dg} {v : Account}
    (hr : r = mapRoot H (accLeaf H l)) (hv : GoodAcc v) (hq : ChainIn H Q Dg.zero (enc (wide k) v))
    (hold : old = Dg.zero ∨ ∃ R, R.head? = some k ∧ 2 ≤ R.length ∧ ChainIn H Q Dg.zero R ∧ old = chain H R)
    (h : Put H Q (slotOf k) old (chain H (enc (wide k) v)) r r') :
    old = leafOf H k (get (wide k) l) ∧ (∀ R, ChainIn H Q Dg.zero R → R ≠ [] → old = chain H R → ∃ a, get (wide k) l = some a ∧ enc (wide k) a = R) ∧
      GoodLedger (put (wide k) v l) ∧ LedgerIn H Q (put (wide k) v l) ∧ r' = mapRoot H (accLeaf H (put (wide k) v l)) := by
  have vw : Val H Q (slotOf k) (chain H (enc (wide k) v)) := by rw [← slot_wide k]; exact enc_val hq
  have vo : old = Dg.zero ∨ Val H Q (slotOf k) old := hold.imp id fun ⟨R, hh, l, hR, e⟩ => by rw [e]; exact val_of hh l hR
  obtain ⟨ev, er, hin⟩ := put_opens nb vo vw h hi.tree hr
  have keys : ∀ e ∈ put (wide k) v l, Narrow e.1 := fun e m => by
    rcases mem_put m with rfl | m
    · exact narrow_wide k
    · exact g.keys e m
  have accs : ∀ e ∈ put (wide k) v l, GoodAcc e.2 := fun e m => by
    rcases mem_put m with rfl | m
    · exact hv
    · exact g.accounts e m
  have recs : ∀ e ∈ put (wide k) v l, ChainIn H Q Dg.zero (enc e.1 e.2) := fun e m => by
    rcases mem_put m with rfl | m
    · exact hq
    · exact hi.records e m
  rcases hold with rfl | ⟨R, hh, _, hR, rfl⟩
  · have away := absent_of_leaf nb hi.records ev.symm
    have eq : accLeaf H (put (wide k) v l) = set (accLeaf H l) (slotOf k) (chain H (enc (wide k) v)) := by
      rw [put_new away]; exact accLeaf_new away
    refine ⟨by rw [get_none away]; rfl, fun R hR ne e => absurd e.symm (chain_ne_zero nb hR ne), ⟨keys, accs, ?_⟩, ⟨by rw [eq]; exact hin, recs⟩, by rw [eq]; exact er⟩
    rw [put_new away]
    refine List.pairwise_append.2 ⟨g.slots, by simp, fun a ha b hb => ?_⟩
    rw [List.mem_singleton.1 hb]; show _ ≠ slot (wide k); rw [slot_wide]; exact away a ha
  · obtain ⟨a, ga, ea⟩ := get_of_leaf nb hR hh g.keys hi.records ev.symm
    have some_ : (get (wide k) l).isSome = true := by rw [ga]; rfl
    have eq : accLeaf H (put (wide k) v l) = set (accLeaf H l) (slotOf k) (chain H (enc (wide k) v)) := by
      rw [accLeaf_put some_ g.slots, slot_wide]
    refine ⟨by rw [ga, leafOf, ea], fun R' hR' _ e => ⟨a, ga, ea.trans (chain_eq nb hR hR' e)⟩, ⟨keys, accs, put_slots some_ g.slots⟩,
      ⟨by rw [eq]; exact hin, recs⟩, by rw [eq]; exact er⟩

theorem mem_of_get_at {k : Key} {a : Account} : ∀ {l : Ledger}, get k l = some a → (k, a) ∈ l
  | (j, b) :: l, g => by
    unfold get at g
    split at g
    · rename_i q; subst q; cases g; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (mem_of_get_at g)

theorem good_get {l : Ledger} (g : GoodLedger l) {k : Key} {a : Account} (h : get k l = some a) : GoodAcc a := by
  obtain ⟨j, m⟩ := mem_of_get h; exact g.accounts _ m

/-- The element `x` was not in the set, and is put there. -/
theorem set_put (nb : ¬ Broken H Q) {l : List Digest} {x : Digest} {r r' : Dg} (g : GoodSet l) (ht : SetIn H Q l) (hx : Elem x) (hq : ChainIn H Q Dg.zero (regL x))
    (hr : r = mapRoot H (setLeaf H l)) (h : Put H Q (regNum x) Dg.zero (chain H (regL x)) r r') :
    x ∉ l ∧ GoodSet (x :: l) ∧ SetIn H Q (x :: l) ∧ r' = mapRoot H (setLeaf H (x :: l)) := by
  obtain ⟨ev, er, hin⟩ := put_opens nb (.inl rfl) (entry_val hq) h ht.tree hr
  rw [← setLeaf_cons] at er hin
  have fresh := fresh_of_setLeaf nb ht.records ev.symm
  refine ⟨fun m => fresh _ m rfl, ⟨fun y m => ?_, List.pairwise_cons.2 ⟨fun y m e => fresh y m e.symm, g.slots⟩⟩, ⟨hin, fun y m => ?_⟩, er⟩
  · rcases List.mem_cons.1 m with rfl | m
    · exact hx
    · exact g.all y m
  · rcases List.mem_cons.1 m with rfl | m
    · exact hq
    · exact ht.records y m

/-- `x` is in the set. -/
theorem set_mem (nb : ¬ Broken H Q) {l : List Digest} {x : Digest} {r r' : Dg} (g : GoodSet l) (ht : SetIn H Q l) (hx : Elem x) (hq : ChainIn H Q Dg.zero (regL x))
    (hr : r = mapRoot H (setLeaf H l)) (h : Put H Q (regNum x) (chain H (regL x)) (chain H (regL x)) r r') : x ∈ l :=
  mem_of_setLeaf nb g.all ht.records hx hq (put_was nb ht.tree hr (.inr (entry_val hq)) (entry_val hq) h).symm

theorem Enters.key_put (nb : ¬ Broken H Q) {l : List Digest} {x r r' : Dg} (h : Enters H Q x Dg.zero r r') (g : GoodSet l) (ht : SetIn H Q l) (hx : x ≠ Dg.zero)
    (hr : r = mapRoot H (setLeaf H l)) : wide x ∉ l ∧ GoodSet (wide x :: l) ∧ SetIn H Q (wide x :: l) ∧ r' = mapRoot H (setLeaf H (wide x :: l)) :=
  set_put nb g ht (.key x hx) (by rw [regL_wide]; exact h.hashed) hr (by rw [regNum_wide, regL_wide]; exact h.put)

theorem Enters.mint_put (nb : ¬ Broken H Q) {l : List Digest} {m r r' : Dg} (h : Enters H Q (idKey m.a) m r r') (g : GoodSet l) (ht : SetIn H Q l) (hm : m ≠ Dg.zero)
    (hr : r = mapRoot H (setLeaf H l)) : mintReg m ∉ l ∧ GoodSet (mintReg m :: l) ∧ SetIn H Q (mintReg m :: l) ∧ r' = mapRoot H (setLeaf H (mintReg m :: l)) :=
  set_put nb g ht (.mint m hm) (by rw [regL_mint]; exact h.hashed) hr (by rw [regNum_mint, regL_mint]; exact h.put)

theorem Enters.bridge_put (nb : ¬ Broken H Q) {l : List Digest} {e r r' : Dg} (h : Enters H Q (l1Key (bridgedOf e.a)) e r r') (g : GoodSet l) (ht : SetIn H Q l) (hm : e ≠ Dg.zero)
    (hr : r = mapRoot H (setLeaf H l)) : bridgeReg e ∉ l ∧ GoodSet (bridgeReg e :: l) ∧ SetIn H Q (bridgeReg e :: l) ∧ r' = mapRoot H (setLeaf H (bridgeReg e :: l)) :=
  set_put nb g ht (.bridge e hm) (by rw [regL_bridge]; exact h.hashed) hr (by rw [regNum_bridge, regL_bridge]; exact h.put)

theorem IsIn.bridge_mem (nb : ¬ Broken H Q) {l : List Digest} {e r : Dg} (h : IsIn H Q (l1Key (bridgedOf e.a)) e r) (g : GoodSet l) (ht : SetIn H Q l) (hm : e ≠ Dg.zero)
    (hr : r = mapRoot H (setLeaf H l)) : bridgeReg e ∈ l :=
  h.put.elim fun _ p => set_mem nb g ht (.bridge e hm) (by rw [regL_bridge]; exact h.hashed) hr (by rw [regNum_bridge, regL_bridge]; exact p)

theorem IsIn.key_mem (nb : ¬ Broken H Q) {l : List Digest} {x r : Dg} (h : IsIn H Q x Dg.zero r) (g : GoodSet l) (ht : SetIn H Q l) (hx : x ≠ Dg.zero)
    (hr : r = mapRoot H (setLeaf H l)) : wide x ∈ l :=
  h.put.elim fun _ p => set_mem nb g ht (.key x hx) (by rw [regL_wide]; exact h.hashed) hr (by rw [regNum_wide, regL_wide]; exact p)

theorem IsIn.mint_mem (nb : ¬ Broken H Q) {l : List Digest} {m r : Dg} (h : IsIn H Q (idKey m.a) m r) (g : GoodSet l) (ht : SetIn H Q l) (hm : m ≠ Dg.zero)
    (hr : r = mapRoot H (setLeaf H l)) : mintReg m ∈ l :=
  h.put.elim fun _ p => set_mem nb g ht (.mint m hm) (by rw [regL_mint]; exact h.hashed) hr (by rw [regNum_mint, regL_mint]; exact p)

#assert_std_axioms items_inj leg_held consent_held floor_held evidence_held ledger_put set_put set_mem

end PanZk.Zkvm.SolanaSquared.Book
