-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredClosingTree
import PanZk.Zkvm.SolanaSquaredBook.ClosedSound
import PanZk.Zkvm.SolanaSquaredBook.Queries
import PanZk.Zkvm.ProofFission.ClmmRangeLeg
import PanZk.Zkvm.ProofFission.OrderbookSound
import PanZk.Zkvm.RootClearingBook

/-!
# The account of a market in a closed batch

* `provenKey_is_not_one`: a key that names programs is no key of one-time signatures, whoever made it and whatever it put in the list.
* `ledgerKey_is_not_one`, `ledgerKey_inj`, `ledgerKey_is_no_program`: the same of the key of a ledger inside another, which is of one list of keys, and is no program's.
* `a_ledgers_leg_is_its_own`: so the verifiers that a proof stands for take a leg of a ledger's account from that ledger alone: its account moves by what the ledger did, and nobody else moves it.
* `provenKey_inj`: such a key is of one list of names, one block of terms and one asset.
* `pool_leg`: a constant-product pool's account under the key of its book's proofs moves as its orders make it: a leg that is shown under that key takes the
  pool under the commitment before to the pool that the filled orders leave, and moves the difference of what the two hold.
* `orders_are_filled`: the orders that a closed batch shows beside that leg are the ones the pool took, and each was paid what the pool's formula pays it.
-/

namespace PanZk.Zkvm.SolanaSquared.Closing

open PanZk.Zkvm.SolanaSquared.Book
open PanZk.Zkvm.SolanaSquared.Fold (dgS nameWords preAt settledAt instAt outsAt)
open PanZk.Zkvm.ProofFission.Book (Accepted Took poolOf termsOf poolTag orderOf)

set_option autoImplicit false

variable {H : Comp} {Q : Asked}

/-- A key whose digest starts at the block `head` and ends in as many blocks `provenTail` as a tree of one-time keys has levels is no key of one-time signatures, whatever is between. A one-time signature
under it shows a block that was asked whose digest is one of three blocks that nothing is the digest of but by chance: the block its chain starts at, the block of its tail, or the number of a generation. -/
theorem tailed_is_not_one (nb : ¬ Book.Broken H Q) {head : Dg} (hh : head.a ≠ 0#64) {mid : List Dg} (hq : ChainIn H Q head (mid ++ List.replicate keyDepth provenTail))
    {j : Nat} {m : Dg} {s : Sig} {path : List Dg} (h : SigOk H Q (chainFrom H head (mid ++ List.replicate keyDepth provenTail)) j m s path) :
    ∃ a b, Q a b ∧ (H a b = provenTail ∨ H a b = head ∨ H a b = genOf j) := by
  obtain ⟨len, plen, _, _, _, hin, up⟩ := h
  have hE : (ends H s.shown (salted H m s.salt)).length = sigChains := by rw [ends_length, len]
  generalize ends H s.shown (salted H m s.salt) = E at hin up hE
  obtain ⟨hk, ht⟩ := ChainIn.append.1 hq
  rw [chainFrom_append, ← plen] at up
  rw [← plen] at ht
  rcases path_in_tail nb path ht up with e | e | ⟨a, b, q, e⟩
  · rcases comb_inj nb E.length (Nat.le_refl _) hin hk e with ⟨z, _⟩ | ⟨a, b, q, e | e⟩
    · have z' : (0#64 : Word) = head.a := congrArg Dg.a z
      exact absurd z'.symm hh
    · exact ⟨a, b, q, .inr (.inr e)⟩
    · exact ⟨a, b, q, .inr (.inl e)⟩
  · rcases List.eq_nil_or_concat E with rfl | ⟨E', x, rfl⟩
    · exact absurd hE (by decide)
    · rw [List.concat_eq_append] at hin e
      simp only [chainFrom_append] at e
      exact ⟨_, _, (ChainIn.append.1 hin).2.1, .inl e⟩
  · exact ⟨a, b, q, .inl e⟩

/-- **A key that names programs is no key of one.** -/
theorem provenKey_is_not_one (nb : ¬ Book.Broken H Q) {names terms : Dg} {asset : Word} (hq : ChainIn H Q (provenHead asset) (provenBlocks names terms))
    {j : Nat} {m : Dg} {s : Sig} {path : List Dg} (h : SigOk H Q (provenKey H names terms asset) j m s path) :
    ∃ a b, Q a b ∧ (H a b = provenTail ∨ H a b = provenHead asset ∨ H a b = genOf j) :=
  tailed_is_not_one nb (by decide : (18#64 : Word) ≠ 0#64) hq h

/-- **Nobody signs for a ledger**: the key of a ledger's account is no key of one-time signatures, whoever made it. -/
theorem ledgerKey_is_not_one (nb : ¬ Book.Broken H Q) {program keys : Dg} (hq : ChainIn H Q ledgerHead (ledgerBlocks program keys))
    {j : Nat} {m : Dg} {s : Sig} {path : List Dg} (h : SigOk H Q (ledgerKey H program keys) j m s path) :
    ∃ a b, Q a b ∧ (H a b = provenTail ∨ H a b = ledgerHead ∨ H a b = genOf j) :=
  tailed_is_not_one nb (by decide) hq h

/-- The digest of a chain of one block or more is that of a block which was asked. -/
theorem tailed_last {x : Dg} {l : List Dg} (ne : l ≠ []) (h : ChainIn H Q x l) : ∃ a b, Q a b ∧ chainFrom H x l = H a b := by
  rcases List.eq_nil_or_concat l with rfl | ⟨l', y, rfl⟩
  · exact absurd rfl ne
  · rw [List.concat_eq_append] at h ⊢
    exact ⟨_, y, (ChainIn.append.1 h).2.1, by rw [chainFrom_append]; rfl⟩

/-- Two chains of one length with one digest have one start and the same blocks. -/
theorem chainFrom_inj (nb : ¬ Book.Broken H Q) : ∀ {l m : List Dg} {x y : Dg}, l.length = m.length → ChainIn H Q x l → ChainIn H Q y m →
    chainFrom H x l = chainFrom H y m → x = y ∧ l = m
  | [], [], _, _, _, _, _, e => ⟨e, rfl⟩
  | a :: l, b :: m, x, y, len, hl, hm, e => by
    obtain ⟨h, rfl⟩ := chainFrom_inj nb (by simpa using len) hl.2 hm.2 e
    obtain ⟨rfl, rfl⟩ := block_inj nb hl.1 hm.1 h
    exact ⟨rfl, rfl⟩

/-- A key that names programs is of one list, one block of terms and one asset. -/
theorem provenKey_inj (nb : ¬ Book.Broken H Q) {l l' : List Dg} {terms terms' : Dg} {a a' : Word} (hl : ChainIn H Q Dg.zero l) (hl' : ChainIn H Q Dg.zero l')
    (h : ChainIn H Q (provenHead a) (provenBlocks (chain H l) terms)) (h' : ChainIn H Q (provenHead a') (provenBlocks (chain H l') terms'))
    (e : provenKey H (chain H l) terms a = provenKey H (chain H l') terms' a') : l = l' ∧ terms = terms' ∧ a = a' := by
  unfold provenKey at e
  obtain ⟨e₁, e₂⟩ := chainFrom_inj nb (by simp [provenBlocks]) h h' e
  simp only [provenBlocks, List.cons_append, List.nil_append, List.cons.injEq, and_true] at e₂
  simp only [provenHead, Dg.mk.injEq, and_true, true_and] at e₁
  exact ⟨chain_eq nb hl hl' e₂.1, e₂.2, e₁⟩

/-- **A ledger's key is of one program and one list of keys**, and so its account's legs are shown by proofs of one kind of tree alone. -/
theorem ledgerKey_inj (nb : ¬ Book.Broken H Q) {p p' : Dg} {ks ks' : List Dg}
    (asked : ChainIn H Q Dg.zero ks) (asked' : ChainIn H Q Dg.zero ks')
    (h : ChainIn H Q ledgerHead (ledgerBlocks p (chain H ks))) (h' : ChainIn H Q ledgerHead (ledgerBlocks p' (chain H ks')))
    (e : ledgerKey H p (chain H ks) = ledgerKey H p' (chain H ks')) : p = p' ∧ ks = ks' := by
  obtain ⟨_, e⟩ := chainFrom_inj nb (by simp [ledgerBlocks]) h h' e
  simp only [ledgerBlocks, List.cons_append, List.nil_append, List.cons.injEq, and_true] at e
  exact ⟨e.1, chain_eq nb asked asked' e.2⟩

#tooth tooth_ledger_rejects_other_keys : ∀ {p p' : Dg} {ks ks' : List Dg}, ¬ Book.Broken H Q → ks ≠ ks' →
    ChainIn H Q Dg.zero ks → ChainIn H Q Dg.zero ks' →
    ChainIn H Q ledgerHead (ledgerBlocks p (chain H ks)) → ChainIn H Q ledgerHead (ledgerBlocks p' (chain H ks')) →
    ledgerVk H p [chain H ks] ≠ ledgerVk H p' [chain H ks'] := by
  intro p p' ks ks' nb ne a b h h' e
  exact ne (ledgerKey_inj nb a b h h' e).2

/-- Both key lists and both padded ledger keys can actually be queried together.
The test compressor counts the blocks and records the key-list word at the
second ledger block. Each queried digest decodes to its input pair. -/
#tooth tooth_ledger_distinct_openings : ∃ (h : Comp) (q : Asked), ¬ Book.Broken h q ∧
    ChainIn h q Dg.zero [] ∧ ChainIn h q Dg.zero [provenTail] ∧
    ChainIn h q ledgerHead (ledgerBlocks provenTail (chain h [])) ∧
    ChainIn h q ledgerHead (ledgerBlocks provenTail (chain h [provenTail])) ∧
    ledgerVk h provenTail [chain h []] ≠ ledgerVk h provenTail [chain h [provenTail]] := by
  let h : Comp := fun x y => ⟨x.a + 1, if x.a = 21 then y.a else x.b, 0, 0⟩
  let src : Dg → Dg × Dg := fun z =>
    if z.a = 22 then (⟨21, 0, 0, 0⟩, ⟨z.b, 0, 0, 0⟩) else (⟨z.a - 1, z.b, 0, 0⟩, provenTail)
  let q : Asked := fun x y => h x y ≠ Dg.zero ∧ (x, y) = src (h x y)
  refine ⟨h, q, ?_, trivial, ?_, ?_, ?_, ?_⟩
  · rintro (⟨a, b, c, d, ab, cd, ne, same⟩ | ⟨a, b, ab, z⟩)
    · exact ne (ab.2.trans ((congrArg src same).trans cd.2.symm))
    · exact ab.1 z
  all_goals
    dsimp only [q, src, h]
    repeat' first | exact True.intro | apply And.intro | rfl | decide

/-- It is not the key of an account that a program's proofs move, whatever that key's maker put in it. -/
theorem ledgerKey_is_no_program (nb : ¬ Book.Broken H Q) {p k names terms : Dg} {a : Word} (h : ChainIn H Q ledgerHead (ledgerBlocks p k))
    (h' : ChainIn H Q (provenHead a) (provenBlocks names terms)) : ledgerKey H p k ≠ provenKey H names terms a := fun e =>
  absurd (congrArg Dg.a (chainFrom_inj nb (by simp [ledgerBlocks, provenBlocks]) h h' e).1) (by decide : (20#64 : Word) ≠ 18#64)

/-- Nor of one that proofs move which say where they are. -/
theorem ledgerKey_is_not_bound (nb : ¬ Book.Broken H Q) {p k names terms : Dg} {a : Word} (h : ChainIn H Q ledgerHead (ledgerBlocks p k))
    (h' : ChainIn H Q (boundHead a) (provenBlocks names terms)) : ledgerKey H p k ≠ boundKey H names terms a := fun e =>
  absurd (congrArg Dg.a (chainFrom_inj nb (by simp [ledgerBlocks, provenBlocks]) h h' e).1) (by decide : (20#64 : Word) ≠ 23#64)

/-- Nor of one that proofs move paired with a kept companion leg. -/
theorem ledgerKey_is_not_paired (nb : ¬ Book.Broken H Q) {p k names terms : Dg} {a : Word} (h : ChainIn H Q ledgerHead (ledgerBlocks p k))
    (h' : ChainIn H Q (pairedHead a) (provenBlocks names terms)) : ledgerKey H p k ≠ pairedKey H names terms a := fun e =>
  absurd (congrArg Dg.a (chainFrom_inj nb (by simp [ledgerBlocks, provenBlocks]) h h' e).1) (by decide : (20#64 : Word) ≠ 24#64)

/-- **A leg of a ledger's account is its own.** Whoever holds one proof that leaves nothing knows that each leg of the account of a ledger inside, which has the key `ledgerKey`, is of what that ledger did: from the root that it
was at to the one it is at, with what it took in less what it paid. No one-time key signs such a leg and no program's proof shows it, but by a digest that is one of three blocks. -/
theorem a_ledgers_leg_is_its_own (nb : ¬ Book.Broken H Q) {E : Type} {ev : Dg → Backend E} {Says : Dg → (Nat → Word) → Prop} {inst p k : Dg} (hk : ChainIn H Q ledgerHead (ledgerBlocks p k)) {st : LegStatement} {pr : E}
    (h : (insideBackend H Q ev Says inst).leg (wide (ledgerKey H p k)) st pr = true) :
    (∃ a b, Q a b ∧ (H a b = provenTail ∨ H a b = ledgerHead ∨ (∃ j, H a b = genOf j) ∨ H a b = rightsKeyOf ∨ ∃ home kind, H a b = rightVk rightsPerm home kind)) ∨
      ∃ g program b, wide (ledgerKey H p k) = wide (ledgerVk H program g.code) ∧ st = g.states H b ∧ LegFits H id inst g b ∧ g.gain.toInt = total' b.ds - total' b.es ∧ b.inst = chain H (childOf inst g.key) ∧
        Runs H Q ev Says b.inst b.pre b.post (b.n :: (Dg.zero.words ++ ((chain H (inBlocks b.ds)).words ++ (chain H (outBlocks b.es)).words))) := by
  have one : ∀ {j : Nat} {m : Dg} {s : Sig} {path : List Dg}, SigOk H Q (ledgerKey H p k) j m s path → ∃ a b, Q a b ∧ (H a b = provenTail ∨ H a b = ledgerHead ∨ (∃ j, H a b = genOf j) ∨ H a b = rightsKeyOf ∨ ∃ home kind, H a b = rightVk rightsPerm home kind) := fun o => by
    obtain ⟨a, b, q, e | e | e⟩ := ledgerKey_is_not_one nb hk o
    · exact ⟨a, b, q, .inl e⟩
    · exact ⟨a, b, q, .inr (.inl e)⟩
    · exact ⟨a, b, q, .inr (.inr (.inl ⟨_, e⟩))⟩
  rcases inside_covered h with h | h
  · left
    classical
    obtain ⟨tx, key, com, d0, a, d1, before, v, nonce, slot, ev, _, ⟨ps, path, _, _, o⟩ | ⟨S, l, terms, name, e, hc, _⟩ | ⟨o, _, _, _, _, _, _, _, _, _, good, ⟨e, _⟩, _⟩ | ⟨S, l, terms, name, e, hc, _⟩ | ⟨o, _, _, _, _, _, _, _, _, _, _, _, good, ⟨e, _⟩, _⟩ | leg | ⟨S, l, terms, name, _, _, _, _, _, _, e, hc, _⟩⟩ := of_decide_eq_true h
    · exact one (wide_inj ev ▸ o)
    · exact absurd ((wide_inj ev).trans e) (ledgerKey_is_no_program nb hk hc)
    · obtain ⟨s, path, o'⟩ := good.signed
      exact one ((wide_inj ev).trans e ▸ o')
    · exact absurd ((wide_inj ev).trans e) (ledgerKey_is_not_bound nb hk hc)
    · obtain ⟨s, path, paid⟩ := good.signed
      exact one ((wide_inj ev).trans e ▸ paid)
    · obtain ⟨os, rs, all, ⟨o, ho, sg, e, _⟩ | ⟨r, _, e, _⟩ | ⟨e, _⟩⟩ := leg
      · obtain ⟨i, good⟩ := all.owners.of_mem ho
        obtain ⟨_, _, s, path, o'⟩ := good.signed sg
        exact one ((wide_inj ev).trans e ▸ o')
      · obtain ⟨a, b, q, d⟩ := tailed_last (by simp [ledgerBlocks]) hk
        exact ⟨a, b, q, .inr (.inr (.inr (.inr ⟨r.home, r.kind, d.symm.trans ((wide_inj ev).trans e)⟩)))⟩
      · obtain ⟨a, b, q, d⟩ := tailed_last (by simp [ledgerBlocks]) hk
        exact ⟨a, b, q, .inr (.inr (.inr (.inl (d.symm.trans ((wide_inj ev).trans e)))))⟩
    · exact absurd ((wide_inj ev).trans e) (ledgerKey_is_not_paired nb hk hc)
  · exact .inr h

/-- What a proof of the constant-product pool's book states, by the words of its out record: the book took the orders its outputs name (`cpmmFissionBook_sound`). -/
def PoolSays (H : Comp) (Q : Asked) (S : Nat → Word) : Prop :=
  Accepted H Q (dgS S (nameWords + preAt)) (dgS S (nameWords + instAt)) (dgS S (nameWords + settledAt))
    ((List.range 7).map fun i => S (nameWords + (outsAt + i)))

/-- **What the constant-product pool's book accepts is a statement that says so.** -/
theorem poolSays_of_accepted {inst pre post : Dg} {outs : List Word} (h : Accepted H Q pre inst post outs) : PoolSays H Q (statementAt inst pre post outs) := by
  have len : outs.length = 7 := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := h
    rfl
  unfold PoolSays
  rw [statementAt_outs _ _ _ len]
  exact h

/-- **A pool's account moves as its orders make it.** Its key names the shapes `l`, each of proofs of the pool's book, the pool's terms and its asset. A leg that a statement `S` makes
under that key goes from a pool's commitment to that of the pool some orders `ks` leave, one lane an order, and moves the difference of what the two hold, of lamports and of
that asset; and `S` has the orders' number and the digest of them with what each was paid. -/
theorem pool_leg (nb : ¬ Book.Broken H Q) {Says : Dg → (Nat → Word) → Prop} {l : List Dg} {terms : Dg} {asset : Word} (hl : ChainIn H Q Dg.zero l)
    (hk : ChainIn H Q (provenHead asset) (provenBlocks (chain H l) terms)) (pools : ∀ name ∈ l, ∀ S, Says name S → PoolSays H Q S)
    {S : Nat → Word} {before com : Dg} {d0 a d1 : Word} (h : ProvenBy H Q Says S (provenKey H (chain H l) terms asset) before com d0 a d1) :
    a = asset ∧ (termsOf terms).Ok ∧ ∃ (p q : Dg) (ks : List Dg), ks ≠ [] ∧ before = H p poolTag ∧ com = H q poolTag ∧ (poolOf p).Ok ∧
      ProofFission.fills (termsOf terms) (poolOf p) (ks.map orderOf) = (poolOf q, ks.map fun k => (orderOf k, k.d.toNat)) ∧
      d0 = q.a + q.c - (p.a + p.c) ∧ d1 = q.b + q.d - (p.b + p.d) ∧
      S (nameWords + outsAt) = w64 ks.length ∧ dgS S (nameWords + (outsAt + 3)) = chain H ks ∧ ChainIn H Q Dg.zero ks := by
  obtain ⟨l', terms', name, ek, hk', hl', m, says, g⟩ := h
  obtain ⟨rfl, rfl, rfl⟩ := provenKey_inj nb hl hl' hk hk' ek
  obtain ⟨p, ks, q, _, e, okp, okt, ne, took, hin, _, e', outs⟩ := pools name m S says
  rw [g.before] at e
  rw [g.terms] at okt took
  rw [g.after] at e'
  simp only [List.range, List.range.loop, List.map_cons, List.map_nil, Dg.words, List.cons.injEq, and_true] at outs
  obtain ⟨c, o₀, o₁, s0, s1, s2, s3⟩ := outs
  exact ⟨rfl, okt, p, q, ks, ne, e.symm, e'.symm, okp, took.fills, g.lamports.symm.trans o₀, g.amount.symm.trans o₁, c, Dg.ext s0 s1 s2 s3, hin⟩

/-! ## From the signed order book to the owner's balances -/

variable {P : Type} {cfg : Config} {be : Backend P} {inst tx : Dg} {slot : Word}

/-- The ledger executes the leg opened by the claim. The account, its old key, commitment,
nonce and slot are the ones used by the kernel. The deltas are the signed words in that claim. -/
def AppliedLeg (H : Comp) (Q : Asked) (cfg : Config) (be : Backend P) (inst tx : Dg) (slot : Word) (l : Ledger) (y : Dg) (m : Ledger) : Prop :=
  ∃ (k c b vk : Dg) (d0 a d1 n : Word) (v : VkAccount) (p : P) (skip : Nat),
    ChainIn H Q Dg.zero (legOf tx k c d0 a d1 b vk inst n slot) ∧ chain H (legOf tx k c d0 a d1 b vk inst n slot) = y ∧
    get (wide k) l = some (.vk v) ∧ v.vk = wide vk ∧ v.commitment = wide b ∧ v.nonce + skip = n.toNat ∧
    legCfg cfg be (wide tx) slot.toNat l ⟨wide k, wide c, deltasOf d0 a d1, p, skip⟩ = some m

/-- One transaction, in claim order, from ledger `l` to ledger `m`. -/
def AppliedLegs (H : Comp) (Q : Asked) (cfg : Config) (be : Backend P) (inst tx : Dg) (slot : Word) : Ledger → List Dg → Ledger → Prop
  | l, [], m => l = m
  | l, y :: ys, m => ∃ t, AppliedLeg H Q cfg be inst tx slot l y t ∧ AppliedLegs H Q cfg be inst tx slot t ys m

/-- Match the transaction's legs against queried claim preimages in order. This reads
the account at each step and computes its proposed update. It does not call the backend. -/
def LegOpenings (H : Comp) (Q : Asked) (inst tx : Dg) (slot : Word) : Ledger → List (Leg P) → List Dg → Prop
  | _, [], [] => True
  | l, g :: gs, y :: ys =>
    ∃ (k c b vk : Dg) (d0 a d1 n : Word) (v : VkAccount) (p : P) (skip : Nat),
      g = ⟨wide k, wide c, deltasOf d0 a d1, p, skip⟩ ∧
      ChainIn H Q Dg.zero (legOf tx k c d0 a d1 b vk inst n slot) ∧ chain H (legOf tx k c d0 a d1 b vk inst n slot) = y ∧
      get (wide k) l = some (.vk v) ∧ v.vk = wide vk ∧ v.commitment = wide b ∧ v.nonce + skip = n.toNat ∧
      LegOpenings H Q inst tx slot (put g.key (.vk (v.after g)) l) gs ys
  | _, _, _ => False

/-- Decode the receiver's claim records to the legs of one transaction. The skip is
computed from the account as it stands after the preceding legs. A stale nonce,
wrong opening, other transaction or non-leg record rejects the entire list. -/
def readLegs (tx : Dg) (slot : Word) : Ledger → List (Discharge P) → Option (List (Leg P))
  | _, [] => some []
  | l, .leg t k c d0 a d1 b vk n atSlot p :: ds =>
    match get (wide k) l with
    | some (.vk v) =>
      if t = tx ∧ atSlot = slot ∧ v.vk = wide vk ∧ v.commitment = wide b ∧ v.nonce ≤ n.toNat then
        let g : Leg P := ⟨wide k, wide c, deltasOf d0 a d1, p, n.toNat - v.nonce⟩
        (readLegs tx slot (put g.key (.vk (v.after g)) l) ds).map (g :: ·)
      else none
    | _ => none
  | _, _ => none

/-- The decoded legs open precisely the chain of claims that the receiver hashes. -/
theorem openings_of_discharges {ds : List (Discharge P)} {l : Ledger} {gs : List (Leg P)}
    (asked : ∀ d ∈ ds, ChainIn H Q Dg.zero (d.blocks H inst)) (read : readLegs tx slot l ds = some gs) :
    LegOpenings H Q inst tx slot l gs (ds.map (Discharge.claim H inst)) := by
  induction ds generalizing l gs with
  | nil => cases read; trivial
  | cons d ds ih =>
    have head := asked d List.mem_cons_self
    cases d with
    | leg t k c d0 a d1 b vk n atSlot p =>
      simp only [readLegs] at read
      split at read
      · rename_i v old
        split at read
        · rename_i ok
          obtain ⟨rfl, rfl, key, com, le⟩ := ok
          obtain ⟨tail, rest, rfl⟩ := Option.map_eq_some_iff.1 read
          exact ⟨k, c, b, vk, d0, a, d1, n, v, p, _, rfl, head, rfl, old, key, com,
            Nat.add_sub_of_le le, ih (fun z m => asked z (List.mem_cons_of_mem _ m)) rest⟩
        · cases read
      · cases read
    | _ => cases read

/-- In particular the actual receiver calls supply the queried records in order. -/
theorem openings_of_found {M : Type} {N : Native M} {cs : List (Call M)} {ds : List (Discharge (Seen M))}
    {l : Ledger} {gs : List (Leg (Seen M))} (hashed : Hashing H Q N inst cs)
    (foundAll : found H N inst cs = some ds) (read : readLegs tx slot l ds = some gs) :
    LegOpenings H Q inst tx slot l gs (ds.map (Discharge.claim H inst)) :=
  openings_of_discharges (fun d m => ((hashed ds foundAll).1 d m).claim) read

/-- Two updates of one account. The first skips two nonces. The next opens the
new commitment and consumes the next nonce. Replaying the pair fails. -/
#tooth tooth_open_two_legs : ∀ (k b c u vk : Dg) (a : Word) (p r : P),
    let l : Ledger := [(wide k, .vk ⟨wide vk, none, wide b, [], 3⟩)]
    let ds : List (Discharge P) := [.leg tx k c 5 a 2 b vk 5 slot p, .leg tx k u 7 a 3 c vk 6 slot r]
    let gs : List (Leg P) := [⟨wide k, wide c, deltasOf 5 a 2, p, 2⟩, ⟨wide k, wide u, deltasOf 7 a 3, r, 0⟩]
    let qs := ds.flatMap fun d => chainInputs H Dg.zero (d.blocks H inst)
    readLegs tx slot l ds = some gs ∧
    LegOpenings H (fun x y => (x, y) ∈ qs) inst tx slot l gs (ds.map (Discharge.claim H inst)) ∧
    readLegs tx slot l (ds ++ ds) = none := by
  intro k b c u vk a p r l ds gs qs
  have read : readLegs tx slot l ds = some gs := by
    simp [l, ds, gs, readLegs, get, put, VkAccount.after]
  refine ⟨read, openings_of_discharges (fun d m => Covers.chain ?_) read, ?_⟩
  · exact fun x y h => List.mem_flatMap.2 ⟨d, m, h⟩
  · simp [l, ds, readLegs, get, put, VkAccount.after]

/-- Successful execution realizes every proposed update of the queried trace. -/
theorem applied_of_legAllCfg : ∀ {gs : List (Leg P)} {ys : List Dg} {l m : Ledger},
    legAllCfg cfg be (wide tx) slot.toNat l gs = some m → LegOpenings H Q inst tx slot l gs ys →
    AppliedLegs H Q cfg be inst tx slot l ys m
  | [], [], _, _, ran, _ => Option.some.inj ran
  | [], _ :: _, _, _, _, h => False.elim h
  | _ :: _, [], _, _, _, h => False.elim h
  | g :: gs, y :: ys, l, m, ran, h => by
    obtain ⟨k, c, b, vk, d0, a, d1, n, v, p, skip, rfl, asked, eq, old, key, com, turn, rest⟩ := h
    simp only [legAllCfg] at ran
    split at ran
    · cases ran
    rename_i t step
    obtain ⟨u, at_, _, _, rfl⟩ := legCfg_some step
    have eu := Account.vk.inj (Option.some.inj (at_.symm.trans old))
    subst u
    exact ⟨_, ⟨k, c, b, vk, d0, a, d1, n, v, p, skip, asked, eq, old, key, com, turn, step⟩, applied_of_legAllCfg ran rest⟩

/-- The legs here are the legs of the accepted execution, after its writes and through
the actual resulting ledger. -/
theorem applied_of_exec {s t : L2State} {e : Exec P} {start : Ledger} {written : Balances} {ys : List Dg}
    (ran : apply cfg be s (.exec e) = some t) (et : e.tx = wide tx) (es : s.slot = slot.toNat)
    (writes : writeAll cfg s.accounts e.writes = some (start, written))
    (opens : LegOpenings H Q inst tx slot start e.legs ys) : AppliedLegs H Q cfg be inst tx slot start ys t.accounts := by
  obtain ⟨_, _, l, vals, finish, hw, legs, _, _, ef⟩ :=
    clear_some (exec_clears (show exec cfg be s e = some t from ran)).2
  have eq := Prod.mk.inj (Option.some.inj (hw.symm.trans writes))
  rw [eq.1, et, es] at legs
  rw [ef]
  exact applied_of_legAllCfg legs opens

/-- Recover the account and deltas from the queried digest of an executed leg. -/
theorem AppliedLeg.opened (nb : ¬ Book.Broken H Q) {k c b vk : Dg} {d0 a d1 n when_ : Word} {l m : Ledger}
    (hashed : ChainIn H Q Dg.zero (legOf tx k c d0 a d1 b vk inst n when_))
    (step : AppliedLeg H Q cfg be inst tx slot l (chain H (legOf tx k c d0 a d1 b vk inst n when_)) m) :
    when_ = slot ∧ ∃ (v : VkAccount) (p : P) (skip : Nat), get (wide k) l = some (.vk v) ∧ v.vk = wide vk ∧
      v.commitment = wide b ∧ v.nonce + skip = n.toNat ∧
      legCfg cfg be (wide tx) slot.toNat l ⟨wide k, wide c, deltasOf d0 a d1, p, skip⟩ = some m := by
  obtain ⟨k', c', b', vk', d0', a', d1', n', v, p, skip, asked, same, old, key, com, nonce, ran⟩ := step
  have e := chain_eq nb asked hashed same
  simp only [legOf, callOf, List.cons_append, List.nil_append, List.cons.injEq, Dg.mk.injEq, and_true, true_and] at e
  obtain ⟨rfl, rfl, ⟨rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl⟩ := e
  exact ⟨rfl, v, p, skip, old, key, com, nonce, ran⟩

/-- Split at an exact position, even if two numeric order slips are identical. -/
theorem AppliedLegs.split {y : Dg} {right : List Dg} : ∀ (left : List Dg) {start finish : Ledger},
    AppliedLegs H Q cfg be inst tx slot start (left ++ y :: right) finish →
    ∃ l m, AppliedLegs H Q cfg be inst tx slot start left l ∧ AppliedLeg H Q cfg be inst tx slot l y m ∧
      AppliedLegs H Q cfg be inst tx slot m right finish
  | [], start, _, h => by
    obtain ⟨m, step, rest⟩ := h
    exact ⟨start, m, rfl, step, rest⟩
  | z :: zs, _, _, h => by
    obtain ⟨t, step, rest⟩ := h
    obtain ⟨l, m, front, middle, back⟩ := AppliedLegs.split zs rest
    exact ⟨l, m, ⟨t, step, front⟩, middle, back⟩

/-- Gross receipts before the fee. An unfilled order delivers neither asset. -/
def grossNative (o : Filled) : Int :=
  if o.paid = 0#64 then 0 else if o.sell.getLsbD 0 then o.paid.toNat else -(o.amount.toNat : Int)

def grossTokens (o : Filled) : Int :=
  if o.paid = 0#64 then 0 else if o.sell.getLsbD 0 then -(o.amount.toNat : Int) else o.paid.toNat

theorem signedAmounts {market : Dg} {a : Word} {o : Filled} (good : o.Good H Q inst market a) :
    o.lamports.toInt = grossNative o - o.fee.toNat ∧ o.tokens.toInt = grossTokens o := by
  have sub (x : Word) (hx : Small x) : (x - o.fee).toInt = x.toInt - o.fee.toNat := by
    have e : x - o.fee = x + (0#64 - o.fee) := by simp [BitVec.sub_eq_add_neg]
    rw [e, small_add hx (neg_word good.fee).1, (neg_word good.fee).2, Int.sub_eq_add_neg]
  by_cases z : o.paid = 0#64
  · simp only [Filled.lamports, Filled.tokens, grossNative, grossTokens, z, ite_true]
    exact ⟨sub _ (by unfold Small; decide), rfl⟩
  · by_cases e : o.sell.getLsbD 0 = true
    · simp only [Filled.lamports, Filled.tokens, grossNative, grossTokens, ite_eq_right z, ite_eq_left e]
      exact ⟨by rw [sub _ (small_of_lt good.paid), toInt_of_lt good.paid], (neg_word good.amount).2⟩
    · simp only [Filled.lamports, Filled.tokens, grossNative, grossTokens, ite_eq_right z, ite_eq_right e]
      exact ⟨by rw [sub _ (neg_word good.amount).1, (neg_word good.amount).2], toInt_of_lt good.paid⟩

/-- The particular account credited or debited by a signed order, including its fee.
The two equations are about the actual balances on the two sides of this kernel step. -/
def PaidOwner (o : Filled) (asset : Word) (l m : Ledger) : Prop :=
  ∃ v w : VkAccount, get (wide o.key) l = some (.vk v) ∧ get (wide o.key) m = some (.vk w) ∧
    v.vk = wide o.vk ∧ w.vk = v.vk ∧ v.commitment = wide o.com ∧ w.commitment = v.commitment ∧ w.nonce = o.nonce.toNat + 1 ∧
    net w.port native = net v.port native + (grossNative o - o.fee.toNat) ∧ net w.port asset = net v.port asset + grossTokens o

theorem AppliedLeg.paid (nb : ¬ Book.Broken H Q) {market : Dg} {a : Word} (token : a ≠ 0#64)
    {o : Filled} (good : o.Good H Q inst market a) (hashed : ChainIn H Q Dg.zero (o.leg tx inst a)) {l m : Ledger}
    (step : AppliedLeg H Q cfg be inst tx slot l (chain H (o.leg tx inst a)) m) : o.slot = slot ∧ PaidOwner o a l m := by
  obtain ⟨time, v, p, skip, old, key, com, nonce, ran⟩ := step.opened nb hashed
  obtain ⟨u, at_, _, _, rfl⟩ := legCfg_some ran
  have eu := Account.vk.inj (Option.some.inj (at_.symm.trans old))
  subst u
  obtain ⟨lam, tok⟩ := signedAmounts good
  refine ⟨time, v, v.after (⟨wide o.key, wide o.com, deltasOf o.lamports a o.tokens, p, skip⟩ : Leg P),
    old, by simp [get_put], key, rfl, com, com.symm, congrArg (· + 1) nonce, ?_, ?_⟩
  all_goals simp only [VkAccount.after, net_adjust, deltasOf, ofDeltas, native, ite_eq_right token, ite_eq_right (Ne.symm token),
    List.map_cons, List.map_nil, net, ite_true, Int.add_zero, Int.zero_add, lam, tok]

/-- Changing just the owner preserves a numeric slip but changes the queried leg. -/
#tooth tooth_cannot_redirect_fill : ∀ {o : Filled} {k : Dg} {asset : Word}, ¬ Book.Broken H Q → k ≠ o.key →
    ChainIn H Q Dg.zero (o.leg tx inst asset) → ChainIn H Q Dg.zero (({o with key := k} : Filled).leg tx inst asset) →
    ({o with key := k} : Filled).slip = o.slip ∧ chain H (({o with key := k} : Filled).leg tx inst asset) ≠ chain H (o.leg tx inst asset) := by
  intro o k asset nb ne asked asked'
  refine ⟨rfl, fun e => ne ?_⟩
  have eq := chain_eq nb asked' asked e
  simp only [Filled.leg, legOf, callOf, List.cons_append, List.nil_append, List.cons.injEq] at eq
  exact eq.2.1

/-- A limited order contributes two blocks. The CPMM counts one block per
order, so its count and digest can agree with the signed orders only if none
of them carries a limit. The lane bounds its count before incrementing. -/
private theorem cpmm_slips (os : List Filled) (small : os.length ≤ lim)
    (same : w64 (os.flatMap Filled.slips).length = w64 os.length) :
    os.flatMap Filled.slips = os.map Filled.slip ∧ ∀ o ∈ os, o.limited = false := by
  have bounds : ∀ l : List Filled, l.length ≤ (l.flatMap Filled.slips).length ∧
      (l.flatMap Filled.slips).length ≤ 2 * l.length := by
    intro l
    induction l with
    | nil => simp
    | cons x xs ih =>
      rw [List.flatMap_cons, List.length_append, List.length_cons]
      cases e : x.limited <;> simp only [Filled.slips, Filled.extra, e, Bool.false_eq_true, ite_false, ite_true, List.length_cons, List.length_nil] <;> omega
  have b := bounds os
  unfold lim at small
  have eq := w64_inj (by omega) (by omega) same
  clear small same b
  induction os with
  | nil => simp
  | cons x xs ih =>
    rw [List.flatMap_cons, List.length_append, List.length_cons] at eq
    have l := (bounds xs).1
    have off : x.limited = false := by
      cases e : x.limited
      · rfl
      · have two : x.slips.length = 2 := by simp [Filled.slips, Filled.extra, e]
        omega
    have one : x.slips = [x.slip] := by simp [Filled.slips, Filled.extra, off]
    rw [one, List.length_singleton] at eq
    obtain ⟨e, h⟩ := ih (by omega)
    rw [List.flatMap_cons, one, e]
    exact ⟨rfl, List.forall_mem_cons.2 ⟨off, h⟩⟩

/-- The orders book binds owners to the stretch of executed claims following `prior`.
Its numeric slips are joined to the pool by the digest in the pool's statement. Each signed
order has its own kernel step in this same transaction, with its actual change of balances. -/
theorem orders_are_filled (nb : ¬ Book.Broken H Q) {Says : Dg → (Nat → Word) → Prop} {l : List Dg} {terms : Dg} {asset : Word} (hl : ChainIn H Q Dg.zero l)
    (hk : ChainIn H Q (provenHead asset) (provenBlocks (chain H l) terms)) (pools : ∀ name ∈ l, ∀ S, Says name S → PoolSays H Q S)
    {S : Nat → Word} {before com market : Dg} {d0 d1 : Word} (token : asset ≠ 0#64)
    (h : ProvenBy H Q Says S (provenKey H (chain H l) terms asset) before com d0 asset d1)
    {prior ys : List Dg} (hashed : ChainIn H Q Dg.zero (prior ++ ys))
    (signed : OrdersSaid H Q inst (chain H prior) (chain H (prior ++ ys))
      (S (nameWords + outsAt) :: (tx.words ++ (market.words ++ (asset :: (dgS S (nameWords + (outsAt + 3))).words)))))
    {s t : L2State} {e : Exec P} {start : Ledger} {written : Balances} {nonce : Word}
    (accepted : apply cfg be s (.exec e) = some t) (txEq : e.tx = wide tx) (timeEq : s.slot = slot.toNat)
    (writes : writeAll cfg s.accounts e.writes = some (start, written))
    (poolHash : ChainIn H Q Dg.zero (legOf tx market com d0 asset d1 before (provenKey H (chain H l) terms asset) inst nonce slot))
    {ds : List (Discharge P)} (queried : ∀ d ∈ ds, ChainIn H Q Dg.zero (d.blocks H inst))
    (decoded : readLegs tx slot start ds = some e.legs)
    (claims : ds.map (Discharge.claim H inst) =
      ys ++ [chain H (legOf tx market com d0 asset d1 before (provenKey H (chain H l) terms asset) inst nonce slot)]) :
    ∃ mid : Ledger, AppliedLegs H Q cfg be inst tx slot start ys mid ∧
    (∃ u w : VkAccount, get (wide market) mid = some (.vk u) ∧ u.vk = wide (provenKey H (chain H l) terms asset) ∧ u.commitment = wide before ∧
      get (wide market) t.accounts = some (.vk w) ∧ w.vk = u.vk ∧ w.commitment = wide com) ∧
    ∃ (all : List Filled) (p q : ProofFission.Pool), all ≠ [] ∧ p.Ok ∧
      ProofFission.fills (termsOf terms) p (all.map fun o => ⟨o.sell.getLsbD 0, o.amount.toNat, o.least.toNat⟩) =
        (q, all.map fun o => (⟨o.sell.getLsbD 0, o.amount.toNat, o.least.toNat⟩, o.paid.toNat)) ∧
      ys = all.map (fun o => chain H (o.leg tx inst asset)) ∧
      ∀ (left : List Filled) (o : Filled) (right : List Filled), all = left ++ o :: right → o.Good H Q inst market asset ∧ o.slot = slot ∧
        ∃ u v, AppliedLegs H Q cfg be inst tx slot start (left.map fun x => chain H (x.leg tx inst asset)) u ∧
          AppliedLeg H Q cfg be inst tx slot u (chain H (o.leg tx inst asset)) v ∧
          AppliedLegs H Q cfg be inst tx slot v (right.map fun x => chain H (x.leg tx inst asset)) mid ∧ PaidOwner o asset u v := by
  have opens := openings_of_discharges queried decoded
  rw [claims] at opens
  have execution := applied_of_exec accepted txEq timeEq writes opens
  obtain ⟨mid, finish, ran, last, tail⟩ := AppliedLegs.split ys execution
  have finished : finish = t.accounts := tail
  subst finish
  obtain ⟨_, v, pr, skip, pool, vk, prev, _, moved⟩ := last.opened nb poolHash
  refine ⟨mid, ran, ?_, ?_⟩
  · obtain ⟨u, at_, _, _, final⟩ := legCfg_some moved
    have eu := Account.vk.inj (Option.some.inj (at_.symm.trans pool))
    subst u
    exact ⟨v, v.after (⟨wide market, wide com, deltasOf d0 asset d1, pr, skip⟩ : Leg P), pool, vk, prev, by rw [final]; simp [get_put], rfl, rfl⟩
  obtain ⟨tx', market', a, all, ne, small, good, legs, c1, e1, c2, outs⟩ := signed
  obtain ⟨count, outs⟩ := List.cons.inj outs
  obtain ⟨t, outs⟩ := List.append_inj outs rfl
  obtain ⟨m, outs⟩ := List.append_inj outs rfl
  obtain ⟨ea, d⟩ := List.cons.inj outs
  have et := dg_of_words t
  have em := dg_of_words m
  subst tx' market' a
  have digest := dg_of_words d
  have eq : ys = all.map (fun o => chain H (o.leg tx inst asset)) := by
    apply List.append_cancel_left (as := prior)
    apply chain_eq nb hashed (ChainIn.append.2 ⟨(ChainIn.append.1 hashed).1, c1⟩)
    simpa only [chain, chainFrom_append] using e1
  obtain ⟨_, _, p, q, ks, _, _, _, okp, f, _, _, cnt, dg, hin⟩ := pool_leg nb hl hk pools h
  have ek : ks = all.flatMap Filled.slips := chain_eq nb hin c2 (dg.symm.trans digest)
  rw [ek] at cnt
  obtain ⟨plain, off⟩ := cpmm_slips all small (cnt.symm.trans count)
  rw [ek, plain] at f
  refine ⟨all, poolOf p, poolOf q, ne, okp, ?_, eq, fun left o right position => ?_⟩
  · have same : all.map Filled.slip = all.map (fun o => (⟨o.sell, o.amount, o.least, o.paid⟩ : Dg)) :=
      List.map_congr_left fun o m => by simp [Filled.slip, Filled.how, off o m]
    rw [same] at f
    simp only [List.map_map] at f
    exact f
  · have mem : o ∈ all := by rw [position]; exact List.mem_append_right _ List.mem_cons_self
    rw [eq, position, List.map_append, List.map_cons] at ran
    obtain ⟨u, v, front, step, back⟩ := AppliedLegs.split _ ran
    obtain ⟨time, paid⟩ := step.paid nb token (good o mem) (legs o mem)
    exact ⟨good o mem, time, u, v, front, step, back, paid⟩

#assert_std_axioms tailed_is_not_one provenKey_is_not_one ledgerKey_is_not_one chainFrom_inj provenKey_inj ledgerKey_inj ledgerKey_is_no_program ledgerKey_is_not_paired a_ledgers_leg_is_its_own pool_leg
  openings_of_discharges openings_of_found applied_of_legAllCfg applied_of_exec AppliedLeg.opened AppliedLegs.split signedAmounts AppliedLeg.paid orders_are_filled

/-! ## Signed takers of the concentrated pool and the limit order book -/

open PanZk.Zkvm.ProofFission (Slip flat movesTo)
open PanZk.Zkvm.ProofFission.Book (legMoves)
open PanZk.Zkvm.ProofFission

/-- Both books export the same seven words. The meaning of the pre- and post-roots
comes from the *selected book*, not from the shape of these words. -/
def VenueSays (A : Dg → Dg → Dg → List Word → Prop) (S : Nat → Word) : Prop :=
  A (dgS S (nameWords + preAt)) (dgS S (nameWords + instAt)) (dgS S (nameWords + settledAt))
    ((List.range 7).map fun i => S (nameWords + (outsAt + i)))

theorem clmmSays_of_accepted {t pre post : Dg} {outs : List Word} (h : Clmm.Accepted H Q pre t post outs) :
    VenueSays (Clmm.Accepted H Q) (statementAt t pre post outs) := by
  have len : outs.length = 7 := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := h
    rfl
  unfold VenueSays
  rw [statementAt_outs _ _ _ len]
  exact h

theorem lobSays_of_accepted {t pre post : Dg} {outs : List Word} (h : Lob.Accepted H Q pre t post outs) :
    VenueSays (Lob.Accepted H Q) (statementAt t pre post outs) := by
  have len : outs.length = 7 := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := h
    rfl
  unfold VenueSays
  rw [statementAt_outs _ _ _ len]
  exact h

/-- The direction bit and the price flag are signed together. The second
block carries a Q64.64 square-root price, or the low word for a book price. -/
def takerSlip (o : Filled) : Slip :=
  ⟨o.slip, if o.limited then ⟨o.lo, o.hi, 0#64, 0#64⟩ else Dg.zero⟩

theorem signed_taker {market : Dg} {a : Word} {o : Filled} (good : o.Good H Q inst market a) :
    (takerSlip o).blocks = o.slips ∧ (takerSlip o).Canon ∧
    Clmm.orderOf (takerSlip o) = ⟨o.sell.getLsbD 0, o.amount.toNat, o.least.toNat,
      if o.limited then some (Clmm.two o.lo o.hi) else none⟩ ∧
    Lob.opOf (takerSlip o) = .take (o.sell.getLsbD 0) o.amount.toNat o.least.toNat (if o.limited then some o.lo.toNat else none) ∧
    Lob.answerOf (takerSlip o) = .paid o.paid.toNat := by
  have h := good.way
  have dir : o.sell = 0#64 ∨ o.sell = 1#64 := by
    have e : o.sell.toNat = 0 ∨ o.sell.toNat = 1 := by omega
    exact e.imp (fun h => BitVec.eq_of_toNat_eq h) (fun h => BitVec.eq_of_toNat_eq h)
  have bits : (takerSlip o).two = o.limited ∧ Lob.isQuote (takerSlip o).x.a = false ∧
      (takerSlip o).x.a.getLsbD 0 = o.sell.getLsbD 0 := by
    rcases dir with d | d <;> cases e : o.limited <;>
      simp only [takerSlip, Filled.slip, Filled.how, Slip.two, d, e] <;> decide
  simp only [Slip.blocks, Slip.Canon, Clmm.orderOf, Lob.opOf, Lob.answerOf, bits.1, bits.2.1, bits.2.2, Bool.false_eq_true, ite_false]
  cases e : o.limited <;> simp [takerSlip, Filled.slips, Filled.extra, Filled.slip, Filled.how, e]

/-- Common hypotheses of lane 16. The descriptor list, asset, rates, both
commitments and both signed gains are those of the account's actual key and leg.
The orders proof names the same transaction, market and fill digest. -/
structure TradedVenue (H : Comp) (Q : Asked) (Says : Dg → (Nat → Word) → Prop) (A : Dg → Dg → Dg → List Word → Prop)
    (l : List Dg) (S : Nat → Word) (inst tx market prior mid terms pre post : Dg) (asset d0 d1 : Word) : Prop where
  names : ChainIn H Q Dg.zero l
  key : ChainIn H Q (provenHead asset) (provenBlocks (chain H l) terms)
  books : ∀ name ∈ l, ∀ st, Says name st → VenueSays A st
  shown : ProvenBy H Q Says S (provenKey H (chain H l) terms asset) pre post d0 asset d1
  signed : OrdersSaid H Q inst prior mid
    (S (nameWords + outsAt) :: (tx.words ++ (market.words ++ (asset :: (dgS S (nameWords + (outsAt + 3))).words))))

variable {Says : Dg → (Nat → Word) → Prop} {l : List Dg} {S : Nat → Word}
  {market prior mid terms post : Dg} {asset d0 d1 : Word}

def SignedTakers (H : Comp) (Q : Asked) (inst tx market prior mid : Dg) (asset : Word) (os : List Filled) : Prop :=
  os ≠ [] ∧ (∀ o ∈ os, o.Good H Q inst market asset) ∧
    mid = chainFrom H prior (os.map fun o => chain H (o.leg tx inst asset))

private theorem flat_signed {os : List Filled} (good : ∀ o ∈ os, o.Good H Q inst market asset) :
    flat (os.map takerSlip) = os.flatMap Filled.slips := by
  induction os with
  | nil => rfl
  | cons o os ih =>
    rw [List.map_cons, flat_cons, (signed_taker (good o List.mem_cons_self)).1, ih (fun x h => good x (List.mem_cons_of_mem _ h))]
    rfl

theorem TradedVenue.takers (nb : ¬ Book.Broken H Q) {A : Dg → Dg → Dg → List Word → Prop} {pre : Dg}
    (v : TradedVenue H Q Says A l S inst tx market prior mid terms pre post asset d0 d1) :
    ∃ os, SignedTakers H Q inst tx market prior mid asset os ∧ (∀ k ∈ os.map takerSlip, k.Canon) ∧
      ChainIn H Q Dg.zero (flat (os.map takerSlip)) ∧
      A pre terms post (w64 os.length :: d0 :: d1 :: (chain H (flat (os.map takerSlip))).words) := by
  obtain ⟨l', t', name, ek, hk, hl, hm, says, g⟩ := v.shown
  obtain ⟨rfl, rfl, _⟩ := provenKey_inj nb v.names hl v.key hk ek
  have acc := v.books name hm S says
  obtain ⟨tx', market', a, os, ne, _, good, _, _, e, blocks, outs⟩ := v.signed
  obtain ⟨count, outs⟩ := List.cons.inj outs
  obtain ⟨t, outs⟩ := List.append_inj outs rfl
  obtain ⟨m, outs⟩ := List.append_inj outs rfl
  obtain ⟨ea, d⟩ := List.cons.inj outs
  have et := dg_of_words t
  have em := dg_of_words m
  subst tx' market' a
  have flatEq := flat_signed good
  refine ⟨os, ⟨ne, good, e⟩, ?_, by rw [flatEq]; exact blocks, ?_⟩
  · intro k mem
    obtain ⟨o, m, rfl⟩ := List.mem_map.mp mem
    exact (signed_taker (good o m)).2.1
  · rw [flatEq, ← d, ← count, ← g.lamports, ← g.amount, ← g.before, ← g.after, ← g.terms]
    exact acc

theorem clmm_traded (nb : ¬ Book.Broken H Q) {p : Clmm.ClmmPool} (ok : p.Ok) (fit : Clmm.Fits p) (asked : Clmm.PoolIn H Q p)
    (v : TradedVenue H Q Says (Clmm.Accepted H Q) l S inst tx market prior mid terms (Clmm.poolRoot H p) post asset d0 d1) :
    ∃ (os : List Filled) (q : Clmm.ClmmPool) (ht : (termsOf terms).Ok),
      SignedTakers H Q inst tx market prior mid asset os ∧ q.Ok ∧ q.ticks = p.ticks ∧ wide post = Clmm.commitOf H q ∧
      (Clmm.clmm (termsOf terms) ht).runs p ((os.map takerSlip).map Clmm.orderOf) =
        (q, (os.map takerSlip).map fun k => (Clmm.orderOf k, Clmm.paidOf k)) ∧
      legMoves asset d0 d1 = movesTo asset p.reserves q.reserves := by
  obtain ⟨os, signed, canon, hashed, acc⟩ := v.takers nb
  obtain ⟨q, ht, okq, ticks, com, _, ran, gain⟩ := Clmm.clmm_batch_fills nb ok fit asked canon hashed acc
  exact ⟨os, q, ht, signed, okq, ticks, com, ran, gain asset⟩

theorem orderbook_traded (nb : ¬ Book.Broken H Q) {b : Lob.Orderbook} (ok : b.Ok) (named : Lob.Named b)
    (asked : ChainIn H Q Dg.zero (Lob.ownBlocks b))
    (v : TradedVenue H Q Says (Lob.Accepted H Q) l S inst tx market prior mid terms (chain H (Lob.ownBlocks b)) post asset d0 d1) :
    ∃ (os : List Filled) (q : Lob.Orderbook) (ht : (termsOf terms).Ok),
      SignedTakers H Q inst tx market prior mid asset os ∧ q.Ok ∧ wide post = Lob.commitOf H q ∧
      (Lob.lob (termsOf terms) ht).runs b ((os.map takerSlip).map Lob.opOf) =
        (q, (os.map takerSlip).map fun k => (Lob.opOf k, Lob.answerOf k)) ∧
      legMoves asset d0 d1 = movesTo asset b.reserves q.reserves := by
  obtain ⟨os, signed, canon, hashed, acc⟩ := v.takers nb
  obtain ⟨q, ht, okq, com, _, ran, gain⟩ := Lob.lob_batch_fills nb ok named asked canon hashed acc
  exact ⟨os, q, ht, signed, okq, com, ran, gain asset⟩

#assert_std_axioms clmmSays_of_accepted lobSays_of_accepted signed_taker TradedVenue.takers clmm_traded orderbook_traded

/-! ## Co-signed payment groups anchored on a 48×3 public RootBook clearing -/

open PanZk.Zkvm.BlindCombinatorialClearing (RootSystemFlowBook checkRootClearing rootBook)
open PanZk.Zkvm.BlindCombinatorialClearing.AccountBook (RootClearingAccepted)

theorem rootClearingSays_of_accepted {t pre post : Dg} {outs : List Word}
    (h : RootClearingAccepted H Q pre t post outs) :
    VenueSays (RootClearingAccepted H Q) (statementAt t pre post outs) := by
  have len : outs.length = 7 := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, rfl⟩ := h
    rfl
  unfold VenueSays
  rw [statementAt_outs _ _ _ len]
  exact h

/-- Common hypotheses of lane 16 for a co-signed payment group anchored on a
48×3 public clearing receipt. Every funding account signs the exact ordered
claim block and the cleared post-state commitment. `books` requires every
descriptor listed in `l` (in practice the singleton `[rootClearingDesc]`, with
no unrelated program alongside it) to satisfy `RootClearingAccepted`. -/
structure ClearedRootVenue (H : Comp) (Q : Asked) (Says : Dg → (Nat → Word) → Prop)
    (l : List Dg) (S : Nat → Word) (inst tx market prior mid terms pre post : Dg) (d0 d1 : Word) : Prop where
  names : ChainIn H Q Dg.zero l
  key : ChainIn H Q (provenHead 0#64) (provenBlocks (chain H l) terms)
  books : ∀ name ∈ l, ∀ st, Says name st → VenueSays (RootClearingAccepted H Q) st
  shown : ProvenBy H Q Says S (provenKey H (chain H l) terms 0#64) pre post d0 0#64 d1
  signed : PaymentsSaid H Q inst prior mid
    (S (nameWords + outsAt) :: (tx.words ++ (market.words ++ (0#64 :: (dgS S (nameWords + (outsAt + 3))).words))))

def SignedPayments (H : Comp) (Q : Asked) (inst tx market receipt prior mid : Dg) (os : List Payment) : Prop :=
  os ≠ [] ∧
  (∀ o ∈ os, o.Good H Q inst market tx receipt (chain H (os.map fun p => chain H (p.leg inst)))) ∧
  mid = chainFrom H prior (os.map fun o => chain H (o.leg inst))

theorem ClearedRootVenue.payments (nb : ¬ Book.Broken H Q) {pre : Dg}
    (v : ClearedRootVenue H Q Says l S inst tx market prior mid terms pre post d0 d1) :
    ∃ os, SignedPayments H Q inst tx market (dgS S (nameWords + (outsAt + 3))) prior mid os ∧
      ChainIn H Q Dg.zero (os.map fun o => chain H (o.leg inst)) ∧
      RootClearingAccepted H Q pre terms post
        (w64 os.length :: d0 :: d1 :: (dgS S (nameWords + (outsAt + 3))).words) := by
  obtain ⟨l', t', name, ek, hk, hl, hm, says, g⟩ := v.shown
  obtain ⟨rfl, rfl, _⟩ := provenKey_inj nb v.names hl v.key hk ek
  have acc := v.books name hm S says
  obtain ⟨tx', market', receipt, os, ne, good, _, _, e, hchain, outs⟩ := v.signed
  obtain ⟨count, outs⟩ := List.cons.inj outs
  obtain ⟨t, outs⟩ := List.append_inj outs rfl
  obtain ⟨m, outs⟩ := List.append_inj outs rfl
  obtain ⟨_, d⟩ := List.cons.inj outs
  have et := dg_of_words t
  have em := dg_of_words m
  have ed := dg_of_words d
  subst tx' market'
  refine ⟨os, ⟨ne, ed ▸ good, e⟩, hchain, ?_⟩
  rw [← count, ← g.lamports, ← g.amount, ← g.before, ← g.after, ← g.terms]
  exact acc

/-- **Lane-16 RootBook closure: co-signed payment group plus verified 48×3
clearing receipt, with zero funds moved on the anchor leg.**

This establishes:
1. The anchor leg moves `(0, 0)` and its clearing witness `w` satisfies
   `checkRootClearing` on the committed pending order book (`pre → post`).
2. Every funding account in `os` signed the exact ordered claim list and the
   same cleared receipt `post` (`SignedPayments`), with the 64-bit count word
   `w64 os.length` matching the clearing's word 27 in `[2, 8]`.

The 48×3 clearing book does not itself recompute each payment leg's per-owner
`(lamports, tokens)` from `price * fill`; that correspondence rests on the
funding accounts' co-signatures over the quoted claim list and receipt (and on
the node's `funded::plan` check). -/
theorem rootClearing_traded (nb : ¬ Book.Broken H Q)
    (b : RootSystemFlowBook) (qty : Fin b.channels → Fin b.tiers → Nat) (opened : Nat → Word)
    (hopen : ChainIn H Q ⟨506#64, 0#64, 0#64, 0#64⟩
      (BlindCombinatorialClearing.AccountBook.blocksOf
        (BlindCombinatorialClearing.AccountBook.shape.pending.map opened ++ [0#64, 0#64])))
    (size : b.goods = 3) (slots : b.channels * b.tiers = 48)
    (caps : ∀ i < 48, (rootBook b qty (opened 3).toNat).capacity i =
      (BlindCombinatorialClearing.AccountBook.shape.book opened).capacity i)
    (limits : ∀ i < 48, (rootBook b qty (opened 3).toNat).limit i =
      (BlindCombinatorialClearing.AccountBook.shape.book opened).limit i)
    (ports : ∀ i < 48, ∀ j < 3, (rootBook b qty (opened 3).toNat).flow i j =
      (BlindCombinatorialClearing.AccountBook.shape.book opened).flow i j)
    (v : ClearedRootVenue H Q Says l S inst tx market prior mid terms
      (BlindCombinatorialClearing.AccountBook.stateDigest H
        (BlindCombinatorialClearing.AccountBook.shape.pending.map opened)) post d0 d1) :
    d0 = 0#64 ∧ d1 = 0#64 ∧
    ∃ (os : List Payment) (w : Nat → Word),
      SignedPayments H Q inst tx market post prior mid os ∧
      2 ≤ (w64 os.length).toNat ∧ (w64 os.length).toNat ≤ 8 ∧
      checkRootClearing b qty (opened 3).toNat
        (BlindCombinatorialClearing.AccountBook.shape.allocation w).lots
        (BlindCombinatorialClearing.AccountBook.shape.prices w) = true ∧
      post = BlindCombinatorialClearing.AccountBook.stateDigest H
        (BlindCombinatorialClearing.AccountBook.shape.cleared.map w) ∧
      BlindCombinatorialClearing.AccountBook.shape.fixedWords.map w =
        BlindCombinatorialClearing.AccountBook.shape.fixedWords.map opened := by
  obtain ⟨os, signed, _, hrc⟩ := v.payments nb
  obtain ⟨w, hclr, epost, hfixed, houts, hlo, hhi⟩ := hrc.clears b qty opened rfl nb hopen size slots caps limits ports
  simp only [List.cons_append, List.nil_append, List.cons.injEq] at houts
  obtain ⟨hcnt, hd0, hd1, hrec⟩ := houts
  have erec : dgS S (nameWords + (outsAt + 3)) = post := dg_of_words hrec
  exact ⟨hd0, hd1, os, w, erec ▸ signed, hcnt ▸ hlo, hcnt ▸ hhi, hclr, epost, hfixed⟩

#assert_std_axioms rootClearingSays_of_accepted ClearedRootVenue.payments rootClearing_traded

end PanZk.Zkvm.SolanaSquared.Closing
