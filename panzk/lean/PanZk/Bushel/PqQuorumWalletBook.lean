-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredBook.WindOut

import PanZk.Zkvm.SolanaSquaredBook.Queries
import PanZk.Bushel.GuardedWallet

/-!
# A wallet of ML-DSA devices under a book's key

An account of SolanaSquared whose key is a book's moves by proofs of that book, in the live ledger and in a vault whose committee is gone (`Moves.leave`). Here the book is one that
checks signatures of devices. The key is the same for every wallet that chose this book, and **the wallet is in the account's commitment**: its guardians, posters, recovery and
delay (`Policy`), and the devices in force with the freeze and the requests (`State`). An address is a digest of the key, the floor and the first commitment (`homeOf`), so it is of
one book and one first wallet (`an_address_is_of_one_wallet`). L1 is told nothing new, holds no key for all wallets, and a holder who trusts another book takes that one.

The machine is `GuardedWallet`'s (`makes`): a quorum of the devices spends, rotates, cancels and unfreezes; a poster asks for other devices; guardians' releases finish a request after its
delay. A wallet without guardians and posters is one that nobody but its devices can change (`alone_stays`).

`Says` is what a proof of the book says of a digest `d`: that it is of a leg, that the wallet of the leg's commitment before, whichever that is, makes a step to the one after,
and that the signatures are of `d` itself. `BookSound` is what is taken for granted of whoever has a finished check of such a proof on L1: the book is sound, so are the proof system and
L1's check. `BookMade` is that a proof can be had of a step that a wallet makes (`Shows`).

* `mldsa_wallet_escapes_frozen_vault_zero_l1_change`: with a quorum's signatures of the exit, L1 as it is pays the account out of a frozen vault.
* `recovered_wallet_escapes_frozen_vault`: the devices are lost, a request stands and its delay is over. The guardians' releases bring the new devices in, by a leg that moves nothing, and
  a quorum of those has the account paid.
* `a_leg_is_a_step`, `mldsa_wallet_no_quorum_pays_nothing`: what L1 is shown of such an account is a step of its own wallet. With the signatures of fewer devices than the
  wallet asks for nothing leaves, in the ledger or out of the frozen vault, and other devices come in by the guardians alone.
* `pq`: the signatures are ML-DSA-65's (`mldsa65`, FIPS 204), a device's name the first 32 bytes of `H(pk, 64)`, which every check of a signature computes. `sight` is an L1 for which both premises hold.
-/

namespace PanZk.Bushel.PqQuorumWallet

open PanZk.Bushel.PqSmartWallet hiding Policy
open PanZk.Bushel.GuardedWallet
open PanZk.Zkvm.SolanaSquared (Key VkAccount L2State Digest)
open PanZk.Zkvm.SolanaSquared.Book hiding Broken Vault
open PanZk.Zkvm.SolanaSquared.Book (Vault)

set_option autoImplicit false

local notation "Clashes" => PanZk.Zkvm.SolanaSquared.Book.Broken

/-! ## A wallet as blocks of the ledger's hash -/

/-- A number below `2^256` as a block. -/
def dgN (n : Nat) : Dg := ⟨w64 n, w64 (n / 2 ^ 64), w64 (n / 2 ^ 64 / 2 ^ 64), w64 (n / 2 ^ 64 / 2 ^ 64 / 2 ^ 64)⟩

/-- 32 bytes as a block, the first byte lowest. -/
def dgB (b : Bytes) : Dg := dgN (num b)

theorem dgN_inj {m n : Nat} (hm : m < 256 ^ 32) (hn : n < 256 ^ 32) (h : dgN m = dgN n) : m = n := by
  simp only [dgN, Dg.mk.injEq, w64, ← BitVec.toNat_inj, BitVec.toNat_ofNat] at h
  omega

theorem num_inj : ∀ {a b : Bytes}, a.length = b.length → num a = num b → a = b
  | [], [], _, _ => rfl
  | [], _ :: _, l, _ => by simp at l
  | _ :: _, [], l, _ => by simp at l
  | x :: a, y :: b, l, h => by
    simp only [num] at h
    have hx : x.toNat < 256 := x.toNat_lt
    have hy : y.toNat < 256 := y.toNat_lt
    rw [num_inj (by simpa using l) (show num a = num b by omega), UInt8.toNat_inj.1 (show x.toNat = y.toNat by omega)]

theorem dgB_inj {a b : Bytes} (ha : a.length = 32) (hb : b.length = 32) (h : dgB a = dgB b) : a = b :=
  num_inj (ha.trans hb.symm) (dgN_inj (by rw [← ha]; exact num_lt a) (by rw [← hb]; exact num_lt b) h)

def keysetBlocks (ks : Keyset) : List Dg := ⟨w64 ks.k, w64 ks.freezeK, w64 ks.devices.length, 0#64⟩ :: ks.devices.flatMap fun d => [dgB d]

def slotBlocks (H : Comp) (x : Slot) : List Dg :=
  match x.request with
  | none => [⟨0#64, w64 x.count, 0#64, 0#64⟩]
  | some r => [⟨1#64, w64 x.count, w64 r.lane, w64 r.postedAt⟩, chain H (keysetBlocks r.newKeyset)]

/-- A state: the digest of its devices, that of its slots, and the rest. So whoever shows a payment shows who the devices are, and of the slots their digest. -/
def stateBlocks (H : Comp) (s : State) : List Dg :=
  [chain H (keysetBlocks s.keyset), chain H (s.slots.flatMap (slotBlocks H)), ⟨w64 s.keysetEpoch, w64 s.freezeEpoch, if s.frozen then 1#64 else 0#64, w64 s.slots.length⟩]

def guardianBlocks (g : GuardianRec) : List Dg := [⟨w64 g.member, w64 g.chainId, w64 g.epoch, w64 g.count⟩, dgN g.root]

mutual
def formulaBlocks : Formula → List Dg
  | .guardian i => [⟨0#64, w64 i, 0#64, 0#64⟩]
  | .after t => [⟨1#64, w64 t, 0#64, 0#64⟩]
  | .thr k cs => ⟨2#64, w64 k, w64 cs.length, 0#64⟩ :: formulasBlocks cs

def formulasBlocks : List Formula → List Dg
  | [] => []
  | c :: cs => formulaBlocks c ++ formulasBlocks cs
end

/-- A policy: the digests of its guardians, of its posters and of its formula, and the rest. -/
def policyBlocks (H : Comp) (P : Policy) : List Dg :=
  [chain H (P.guardians.flatMap guardianBlocks), chain H (P.posters.flatMap fun d => [dgB d]), chain H (formulaBlocks P.recovery),
    ⟨w64 P.guardians.length, w64 P.posters.length, w64 P.delay, 0#64⟩]

def walletTag : Dg := ⟨22#64, 0#64, 0#64, 0#64⟩

/-- What the commitment of a wallet's account is of. -/
def walletBlocks (H : Comp) (P : Policy) (s : State) : List Dg := chain H (policyBlocks H P) :: (stateBlocks H s ++ [walletTag])

/-- **The commitment of a wallet's account.** -/
def commit (H : Comp) (P : Policy) (s : State) : Dg := chain H (walletBlocks H P s)

/-- The blocks of a keyset were hashed. -/
def KeysetIn (H : Comp) (Q : Asked) (ks : Keyset) : Prop := ChainIn H Q Dg.zero (keysetBlocks ks)

/-- The blocks of a slot's request were hashed. -/
def SlotIn (H : Comp) (Q : Asked) (x : Slot) : Prop := ∀ r ∈ x.request, KeysetIn H Q r.newKeyset

/-- The commitment's blocks were hashed. -/
structure CommitIn (H : Comp) (Q : Asked) (P : Policy) (s : State) : Prop where
  guardians : ChainIn H Q Dg.zero (P.guardians.flatMap guardianBlocks)
  posters : ChainIn H Q Dg.zero (P.posters.flatMap fun d => [dgB d])
  recovery : ChainIn H Q Dg.zero (formulaBlocks P.recovery)
  policy : ChainIn H Q Dg.zero (policyBlocks H P)
  keyset : KeysetIn H Q s.keyset
  requests : ∀ x ∈ s.slots, SlotIn H Q x
  slots : ChainIn H Q Dg.zero (s.slots.flatMap (slotBlocks H))
  all : ChainIn H Q Dg.zero (walletBlocks H P s)

/-! ### The blocks read back -/

theorem w_inj {m n : Nat} (hm : m < 256 ^ 8) (hn : n < 256 ^ 8) (h : w64 m = w64 n) : m = n := w64_inj hm hn h

theorem reads_name : Reads (fun d : Bytes => d.length = 32) fun d => [dgB d] := fun a b x y ha hb h => by
  simp only [List.cons_append, List.nil_append, List.cons.injEq] at h
  exact ⟨dgB_inj ha hb h.1, h.2⟩

theorem reads_keysetBlocks : Reads (KeysetFits · 32) keysetBlocks := fun a b x y ha hb h => by
  obtain ⟨da, ka, fa⟩ := a
  obtain ⟨db, kb, fb⟩ := b
  simp only [keysetBlocks, List.cons_append, List.cons.injEq, Dg.mk.injEq, and_true] at h
  obtain ⟨⟨e1, e2, e3⟩, h⟩ := h
  obtain ⟨e, h⟩ := reads_items reads_name _ _ _ _ (w_inj ha.2.2.1 hb.2.2.1 e3) ha.2.2.2 hb.2.2.2 h
  have e1 := w_inj ha.1 hb.1 e1
  have e2 := w_inj ha.2.1 hb.2.1 e2
  simp only at e1 e2 e
  exact ⟨by rw [e1, e2, e], h⟩

theorem reads_slotBlocks {H : Comp} {Q : Asked} (nb : ¬ Clashes H Q) : Reads (fun x => SlotFits x 32 ∧ SlotIn H Q x) (slotBlocks H) := fun a b x y ha hb h => by
  obtain ⟨c, r⟩ := a
  obtain ⟨d, q⟩ := b
  cases r with
  | none =>
    cases q with
    | none =>
      simp only [slotBlocks, List.cons_append, List.nil_append, List.cons.injEq, Dg.mk.injEq, and_true, true_and] at h
      have e := w_inj ha.1.1 hb.1.1 h.1
      simp only at e
      exact ⟨by rw [e], h.2⟩
    | some q => simp only [slotBlocks, List.cons_append, List.cons.injEq, Dg.mk.injEq] at h; exact absurd h.1.1 (by decide)
  | some r =>
    cases q with
    | none => simp only [slotBlocks, List.cons_append, List.cons.injEq, Dg.mk.injEq] at h; exact absurd h.1.1 (by decide)
    | some q =>
      obtain ⟨a1, a2, a3⟩ := ha.1.2 r rfl
      obtain ⟨b1, b2, b3⟩ := hb.1.2 q rfl
      simp only [slotBlocks, List.cons_append, List.nil_append, List.cons.injEq, Dg.mk.injEq, true_and] at h
      obtain ⟨⟨e0, e1, e2⟩, k, h₁⟩ := h
      have e3 := (reads_keysetBlocks _ _ [] [] a3 b3 (by rw [chain_eq nb (ha.2 r rfl) (hb.2 q rfl) k])).1
      have e0 := w_inj ha.1.1 hb.1.1 e0
      have e1 := w_inj a1 b1 e1
      have e2 := w_inj a2 b2 e2
      cases r; cases q
      simp only at e0 e1 e2 e3
      exact ⟨by rw [e0, e1, e2, e3], h₁⟩

theorem reads_guardianBlocks : Reads GuardianFits guardianBlocks := fun a b x y ha hb h => by
  cases a; cases b
  simp only [guardianBlocks, List.cons_append, List.nil_append, List.cons.injEq, Dg.mk.injEq] at h
  obtain ⟨⟨e1, e2, e3, e4⟩, e5, h⟩ := h
  have four : (256 : Nat) ^ 4 < 256 ^ 8 := by decide
  have e1 := w_inj (Nat.lt_trans ha.1 four) (Nat.lt_trans hb.1 four) e1
  have e2 := w_inj ha.2.1 hb.2.1 e2
  have e3 := w_inj ha.2.2.1 hb.2.2.1 e3
  have e4 := w_inj (Nat.lt_trans ha.2.2.2.1 four) (Nat.lt_trans hb.2.2.2.1 four) e4
  have e5 := dgN_inj ha.2.2.2.2 hb.2.2.2.2 e5
  simp only at e1 e2 e3 e4 e5
  exact ⟨by rw [e1, e2, e3, e4, e5], h⟩

mutual
theorem reads_formulaBlocks : ∀ (f g : Formula) (x y : List Dg), FormulaFits f → FormulaFits g →
    formulaBlocks f ++ x = formulaBlocks g ++ y → f = g ∧ x = y
  | .guardian i, .guardian j, x, y, hf, hg, h | .after i, .after j, x, y, hf, hg, h => by
    simp only [formulaBlocks, List.cons_append, List.nil_append, List.cons.injEq, Dg.mk.injEq, and_true, true_and] at h
    exact ⟨by rw [w_inj hf hg h.1], h.2⟩
  | .thr k cs, .thr l ds, x, y, hf, hg, h => by
    simp only [formulaBlocks, List.cons_append, List.cons.injEq, Dg.mk.injEq, and_true, true_and] at h
    obtain ⟨⟨e, en⟩, h⟩ := h
    obtain ⟨ec, h⟩ := reads_formulasBlocks cs ds x y (w_inj hf.2.1 hg.2.1 en) hf.2.2 hg.2.2 h
    exact ⟨by rw [w_inj hf.1 hg.1 e, ec], h⟩
  | .guardian _, .after _, _, _, _, _, h | .after _, .guardian _, _, _, _, _, h
  | .guardian _, .thr _ _, _, _, _, _, h | .thr _ _, .guardian _, _, _, _, _, h
  | .after _, .thr _ _, _, _, _, _, h | .thr _ _, .after _, _, _, _, _, h => by
    simp only [formulaBlocks, List.cons_append, List.cons.injEq, Dg.mk.injEq] at h
    exact absurd h.1.1 (by decide)

theorem reads_formulasBlocks : ∀ (l m : List Formula) (x y : List Dg), l.length = m.length → FormulasFit l → FormulasFit m →
    formulasBlocks l ++ x = formulasBlocks m ++ y → l = m ∧ x = y
  | [], [], _, _, _, _, _, h => ⟨rfl, h⟩
  | [], _ :: _, _, _, hl, _, _, _ => by simp at hl
  | _ :: _, [], _, _, hl, _, _, _ => by simp at hl
  | a :: l, b :: m, x, y, hl, ha, hb, h => by
    simp only [formulasBlocks, List.append_assoc] at h
    obtain ⟨e, h1⟩ := reads_formulaBlocks a b _ _ ha.1 hb.1 h
    obtain ⟨e', h2⟩ := reads_formulasBlocks l m x y (by simpa using hl) ha.2 hb.2 h1
    exact ⟨by rw [e, e'], h2⟩
end

/-- The account with the commitment `c` is the wallet with the policy `P` in the state `s`. -/
structure Stands (H : Comp) (Q : Asked) (P : Policy) (s : State) (c : Dg) : Prop where
  policy : P.Fits 32
  state : s.Fits 32
  slots : s.slots.length = P.posters.length
  asked : CommitIn H Q P s
  is : c = commit H P s

variable {H : Comp} {Q : Asked}

/-- **A commitment is of one wallet**: one policy, and one state. -/
theorem Stands.one (nb : ¬ Clashes H Q) {P P' : Policy} {s s' : State} {c : Dg} (h : Stands H Q P s c) (h' : Stands H Q P' s' c) : P = P' ∧ s = s' := by
  have e := chain_eq nb h.asked.all h'.asked.all (h.is.symm.trans h'.is)
  simp only [walletBlocks, stateBlocks, List.cons_append, List.nil_append, List.cons.injEq, Dg.mk.injEq, and_true] at e
  obtain ⟨p, k, sl, e1, e2, e3, e4⟩ := e
  have p := chain_eq nb h.asked.policy h'.asked.policy p
  simp only [policyBlocks, List.cons.injEq, Dg.mk.injEq, and_true] at p
  obtain ⟨pg, pp, pf, p1, p2, p3⟩ := p
  constructor
  · obtain ⟨g, po, f, d⟩ := P
    obtain ⟨g', po', f', d'⟩ := P'
    have a := h.policy
    have b := h'.policy
    have eg := (reads_items reads_guardianBlocks _ _ [] [] (w_inj a.1.1 b.1.1 p1) a.1.2 b.1.2 (by rw [chain_eq nb h.asked.guardians h'.asked.guardians pg])).1
    have ep := (reads_items reads_name _ _ [] [] (w_inj a.2.1.1 b.2.1.1 p2) a.2.1.2 b.2.1.2 (by rw [chain_eq nb h.asked.posters h'.asked.posters pp])).1
    have ef := (reads_formulaBlocks _ _ [] [] a.2.2.1 b.2.2.1 (by rw [chain_eq nb h.asked.recovery h'.asked.recovery pf])).1
    have ed := w_inj a.2.2.2 b.2.2.2 p3
    simp only at eg ep ef ed
    rw [eg, ep, ef, ed]
  · obtain ⟨ks, ke, fe, f, l⟩ := s
    obtain ⟨ks', ke', fe', f', l'⟩ := s'
    have a := h.state
    have b := h'.state
    have ek := (reads_keysetBlocks _ _ [] [] a.1 b.1 (by rw [chain_eq nb h.asked.keyset h'.asked.keyset k])).1
    have es := (reads_items (reads_slotBlocks nb) _ _ [] [] (w_inj a.2.2.2.1 b.2.2.2.1 e4) (fun x m => ⟨a.2.2.2.2 x m, h.asked.requests x m⟩)
      (fun x m => ⟨b.2.2.2.2 x m, h'.asked.requests x m⟩) (by rw [chain_eq nb h.asked.slots h'.asked.slots sl])).1
    have e1 := w_inj a.2.1 b.2.1 e1
    have e2 := w_inj a.2.2.1 b.2.2.1 e2
    have e3 : f = f' := by cases f <;> cases f' <;> simp at e3 ⊢
    simp only at ek es e1 e2
    rw [ek, es, e1, e2, e3]

/-- **An address is of one book and one first wallet.** -/
theorem an_address_is_of_one_wallet (nb : ¬ Clashes H Q) {fd fd' : Bool} {X X' fl fl' c c' : Dg} {n n' : Word} (hq : ChainIn H Q Dg.zero (homeOf fd X fl c n))
    (hq' : ChainIn H Q Dg.zero (homeOf fd' X' fl' c' n')) (e : chain H (homeOf fd X fl c n) = chain H (homeOf fd' X' fl' c' n'))
    {P P' : Policy} {s s' : State} (h : Stands H Q P s c) (h' : Stands H Q P' s' c') : X = X' ∧ P = P' ∧ s = s' := by
  have e := chain_eq nb hq hq' e
  simp only [homeOf, List.cons.injEq] at e
  obtain ⟨x, -, rfl, -⟩ := e
  exact ⟨x, h.one nb h'⟩

/-! ## What a proof of the book says -/

/-- The bytes that a device signs of the digest `d`: the ledger's 50, `d` and 18 zeros (`wide`). -/
def signedBytes (d : Dg) : Bytes := le 8 d.a.toNat ++ (le 8 d.b.toNat ++ (le 8 d.c.toNat ++ (le 8 d.d.toNat ++ List.replicate 18 0)))

theorem signedBytes_inj {x y : Dg} (h : signedBytes x = signedBytes y) : x = y := by
  simp only [signedBytes] at h
  have b : ∀ w : Word, w.toNat < 256 ^ 8 := fun w => w.isLt
  obtain ⟨e1, h⟩ := reads_le 8 _ _ _ _ (b _) (b _) h
  obtain ⟨e2, h⟩ := reads_le 8 _ _ _ _ (b _) (b _) h
  obtain ⟨e3, h⟩ := reads_le 8 _ _ _ _ (b _) (b _) h
  obtain ⟨e4, -⟩ := reads_le 8 _ _ _ _ (b _) (b _) h
  exact Dg.ext (BitVec.toNat_inj.1 e1) (BitVec.toNat_inj.1 e2) (BitVec.toNat_inj.1 e3) (BitVec.toNat_inj.1 e4)

/-- The wallet with the commitment `before` makes a step at `slot` to the one with the commitment `after`. `msg` is what is signed of it, and `funds` whether it moves anything. -/
def Steps (H : Comp) (Q : Asked) (C : Checks) (slot : Nat) (msg : Bytes) (funds : Bool) (before after : Dg) : Prop :=
  ∃ (P : Policy) (s t : State) (m : Move) (ap : Approval), Stands H Q P s before ∧ makes C P slot msg funds s m ap = some t ∧ Stands H Q P t after

/-- `d` is the digest of a leg by which `R` holds, of its slot, what is signed of it, whether it moves anything, and the commitments before and after. -/
def OfLeg (H : Comp) (Q : Asked) (R : Nat → Bytes → Bool → Dg → Dg → Prop) (d : Dg) : Prop :=
  ∃ (tx key com : Dg) (d0 a d1 : Word) (before vk inst : Dg) (nonce slot : Word), ChainIn H Q Dg.zero (legOf tx key com d0 a d1 before vk inst nonce slot) ∧
    d = chain H (legOf tx key com d0 a d1 before vk inst nonce slot) ∧ R slot.toNat (signedBytes d) (moving (deltasOf d0 a d1)) before com

/-- **What can be proved with the wallets' book of the digest `d`**: it is a leg's, by which the wallet of the commitment before makes a step to the one of the commitment after. -/
def Shows (H : Comp) (Q : Asked) (C : Checks) : Dg → Prop := OfLeg H Q (Steps H Q C)

/-- **What a proof of the book says of `d`**: it is a leg's, and whatever wallet the commitment before is of makes a step in it to the commitment after. A proof opens of a wallet what the step asks for, and a
commitment that is no wallet's is nobody's account. -/
def Says (H : Comp) (Q : Asked) (C : Checks) : Dg → Prop :=
  OfLeg H Q fun slot msg funds before after => ∀ (P : Policy) (s : State), Stands H Q P s before → ∃ (t : State) (m : Move) (ap : Approval), makes C P slot msg funds s m ap = some t ∧ Stands H Q P t after

variable {M : Type}

/-- Whoever has a finished check under `X` has what the book says. -/
def BookSound (H : Comp) (Q : Asked) (C : Checks) (N : Native M) (X : Dg) : Prop := ∀ d, N.proves X d = true → Says H Q C d

/-- What can be shown can be proved, and the proof checked. -/
def BookMade (H : Comp) (Q : Asked) (C : Checks) (N : Native M) (X : Dg) : Prop := ∀ d, Shows H Q C d → N.proves X d = true

/-- What can be shown is what the book says. -/
theorem shows_says (nb : ¬ Clashes H Q) {C : Checks} {d : Dg} (h : Shows H Q C d) : Says H Q C d := by
  obtain ⟨tx, key, com, d0, a, d1, before, vk, inst, nonce, slot, q, e, P, s, t, m, ap, st, mk, st'⟩ := h
  refine ⟨tx, key, com, d0, a, d1, before, vk, inst, nonce, slot, q, e, fun P' s' other => ?_⟩
  obtain ⟨rfl, rfl⟩ := st.one nb other
  exact ⟨t, m, ap, mk, st'⟩

open Classical in
/-- L1 with finished checks, under `X`, of what can be shown and of nothing else. -/
noncomputable def sight (H : Comp) (Q : Asked) (C : Checks) (N : Native M) (X : Dg) : Native M :=
  { N with proves := fun x d => if x = X then decide (Shows H Q C d) else N.proves x d }

/-- There is such an L1, whatever it saw under other keys: both premises are met together. -/
theorem sight_is (nb : ¬ Clashes H Q) (C : Checks) (N : Native M) (X : Dg) : BookSound H Q C (sight H Q C N X) X ∧ BookMade H Q C (sight H Q C N X) X ∧
    ∀ x d, x ≠ X → (sight H Q C N X).proves x d = N.proves x d :=
  ⟨fun d h => shows_says nb (by simpa [sight] using h), fun d h => by simpa [sight] using h, fun x d ne => by simp [sight, ne]⟩

variable {C : Checks} {N : Native M} {X vault : Dg}

/-- A leg that lists zero lamports and nothing else moves nothing. So a step of a recovery can be shown by a leg in the ledger's own form. -/
theorem zero_moves_nothing : moving (deltasOf 0#64 0#64 0#64) = false := by decide

theorem lamports_move {d0 : Word} (h : d0 ≠ 0#64) : moving (deltasOf d0 0#64 0#64) = true := by simp [moving, deltasOf, h]

/-- The step that a quorum makes when it pays: the wallet stays as it is. -/
theorem quorum_steps {P : Policy} {s : State} {c : Dg} (st : Stands H Q P s c) (live : s.frozen = false) {slot : Nat} {msg : Bytes} {funds : Bool} {ap : Approval}
    (signed : quorum C.sv s.keyset msg s.keyset.k ap = true) : Steps H Q C slot msg funds c c :=
  ⟨P, s, s, .spend, ap, st, makes_some.2 ⟨.inl rfl, signed, by simp [next, live]⟩, st⟩

/-- The state after a request is finished. -/
def finished (s : State) (r : Request) : State := { s with keyset := r.newKeyset, keysetEpoch := s.keysetEpoch + 1, slots := clearSlots s.slots }

/-- The step that finishes a request, which nobody signs. -/
theorem guardians_step {P : Policy} {s : State} {c c' : Dg} (st : Stands H Q P s c) {i : Nat} {r : Request} (stands : standing s.slots i = some r) {slot : Nat}
    (late : r.postedAt + P.delay ≤ slot) {rels : List (Nat × Release)} (ok : Formula.eval (releasedAt C P r.lane rels) (slot - r.postedAt) P.recovery = true)
    (st' : Stands H Q P (finished s r) c') {msg : Bytes} : Steps H Q C slot msg false c c' :=
  ⟨P, s, _, .finish i rels, [], st, makes_some.2 ⟨.inr rfl, rfl, by simp only [next, stands, late, ok, and_self, ite_true, finished]⟩, st'⟩

/-! ## Out of a frozen vault -/

/-- What the wallet at `c` signs to have `n` lamports paid to `to` by its `i`th leg out of the frozen vault: the leg that leaves it at `c'`. -/
def outLeg (H : Comp) (vault : Dg) (k : Key) (X to c c' : Dg) (d0 : Word) (w : VkAccount) (i : Nat) (slot : Word) : Dg :=
  exitLeg H vault (nar k) X to c c' d0 (w64 w.nonce + w64 i) slot

/-- Its blocks were hashed. -/
def OutIn (H : Comp) (Q : Asked) (vault : Dg) (k : Key) (X to c c' : Dg) (d0 : Word) (w : VkAccount) (i : Nat) (slot : Word) : Prop :=
  ChainIn H Q Dg.zero (legOf (exitTx H vault (nar k) to) (nar k) c' d0 0#64 0#64 c X vault (w64 w.nonce + w64 i) slot)

/-- Collect the actual compression inputs for the two chains in an exit.
Keep the other L1 queries (wallet, vault, etc.) in the same transcript. -/
def recordExit (H : Comp) (vault : Dg) (k : Key) (X to c c' : Dg) (d0 : Word)
    (w : VkAccount) (i : Nat) (slot : Word) (rest : Queries) : Asked :=
  let tx := chainInputs H Dg.zero [vault, nar k, to, ⟨12#64, 0#64, 0#64, 0#64⟩]
  let leg := chainInputs H Dg.zero
    (legOf (exitTx H vault (nar k) to) (nar k) c' d0 0#64 0#64 c X vault (w64 w.nonce + w64 i) slot)
  fun a b => (a,b) ∈ tx ++ leg ++ rest

theorem outIn_recorded (H : Comp) (vault : Dg) (k : Key) (X to c c' : Dg) (d0 : Word)
    (w : VkAccount) (i : Nat) (slot : Word) (rest : Queries) :
    ChainIn H (recordExit H vault k X to c c' d0 w i slot rest) Dg.zero
      [vault, nar k, to, ⟨12#64, 0#64, 0#64, 0#64⟩] ∧
    OutIn H (recordExit H vault k X to c c' d0 w i slot rest) vault k X to c c' d0 w i slot :=
  ⟨Covers.chain fun _ _ mem => List.mem_append_left _ (List.mem_append_left _ mem),
   Covers.chain fun _ _ mem => List.mem_append_left _ (List.mem_append_right _ mem)⟩

theorem out_shows {k : Key} {w : VkAccount} {to c c' : Dg} {d0 slot : Word} {i : Nat} (asked : OutIn H Q vault k X to c c' d0 w i slot)
    (steps : Steps H Q C slot.toNat (signedBytes (outLeg H vault k X to c c' d0 w i slot)) (moving (deltasOf d0 0#64 0#64)) c c') :
    Shows H Q C (outLeg H vault k X to c c' d0 w i slot) :=
  ⟨_, _, _, _, _, _, _, _, _, _, _, asked, rfl, steps⟩

/-- **A wallet of devices leaves a frozen vault, and L1 is as it was.** The account's key is the book's, and the commitment it stands at is the wallet's. A quorum of the devices in force
signed the leg that pays `n` lamports to `to`. Then L1 has a finished check of the leg under the account's own key, and pays; the wallet stands where it stood, with its devices, for the next leg. -/
theorem mldsa_wallet_escapes_frozen_vault_zero_l1_change (nb : ¬ Clashes H Q) (made : BookMade H Q C N X) {v : Vault} (h : Reached H Q N vault v) (f : v.frozen = true) {s : L2State}
    (u : Under H Q v s) {k : Key} {w : VkAccount} (here : (k, .vk w) ∈ s.accounts) (under : nar w.vk = X) (unshown : ∀ e ∈ v.shown, e.1 ≠ slot k)
    {P : Policy} {ws : State} (stands : Stands H Q P ws (stand v.went (slot k) (nar w.commitment))) (live : ws.frozen = false)
    {now t n : Nat} {to : Dg} {d0 slot' : Word} (when : v.settledAt ≤ t ∧ t ≤ now ∧ now ≤ t + proofAge) (at_ : slot'.toNat = s.slot + (t - v.settledAt)) (moves : d0.toInt = -(n : Int))
    (asked : OutIn H Q vault k X to (commit H P ws) (commit H P ws) d0 w (legs v.went (slot k)) slot')
    {ap : Approval} (signed : quorum C.sv ws.keyset (signedBytes (outLeg H vault k X to (commit H P ws) (commit H P ws) d0 w (legs v.went (slot k)) slot')) ws.keyset.k ap = true)
    (fits : out v.escaped (slot k) + n ≤ lam (.vk w)) :
    N.proves X (outLeg H vault k X to (commit H P ws) (commit H P ws) d0 w (legs v.went (slot k)) slot') = true ∧
      ∃ v', Moves H Q N vault now v [(to, n)] v' ∧ v'.frozen = true ∧ Under H Q v' s ∧ out v'.escaped (slot k) = out v.escaped (slot k) + n ∧
        stand v'.went (slot k) (nar w.commitment) = commit H P ws ∧ legs v'.went (slot k) = legs v.went (slot k) + 1 := by
  have p := made _ (out_shows asked (quorum_steps (stands.is ▸ stands) live signed))
  refine ⟨p, ?_⟩
  obtain ⟨v', m, f', u', o, st, l, -⟩ := vk_account_leaves nb h f u here unshown when at_ moves (by rw [under, stands.is]; exact p) fits
  exact ⟨v', m, f', u', o, st, l⟩

/-- **A wallet whose devices are lost leaves too.** A request for other devices stands, and its delay is over. With the guardians' releases of its event anybody has a leg shown that moves nothing and
brings those devices in; with the signatures of a quorum of them the next leg pays. -/
theorem recovered_wallet_escapes_frozen_vault (nb : ¬ Clashes H Q) (made : BookMade H Q C N X) {v : Vault} (h : Reached H Q N vault v) (f : v.frozen = true) {s : L2State}
    (u : Under H Q v s) {k : Key} {w : VkAccount} (here : (k, .vk w) ∈ s.accounts) (under : nar w.vk = X) (unshown : ∀ e ∈ v.shown, e.1 ≠ slot k)
    {P : Policy} {ws : State} (stands : Stands H Q P ws (stand v.went (slot k) (nar w.commitment))) (live : ws.frozen = false)
    {i : Nat} {r : Request} (asks : standing ws.slots i = some r) (after : Stands H Q P (finished ws r) (commit H P (finished ws r)))
    {now t : Nat} {slot' : Word} (when : v.settledAt ≤ t ∧ t ≤ now ∧ now ≤ t + proofAge) (at_ : slot'.toNat = s.slot + (t - v.settledAt))
    (late : r.postedAt + P.delay ≤ slot'.toNat) {rels : List (Nat × Release)} (released : Formula.eval (releasedAt C P r.lane rels) (slot'.toNat - r.postedAt) P.recovery = true)
    {to to' : Dg} (asked : OutIn H Q vault k X to (commit H P ws) (commit H P (finished ws r)) 0#64 w (legs v.went (slot k)) slot')
    {now' t' n : Nat} {d0 slot'' : Word} (when' : v.settledAt ≤ t' ∧ t' ≤ now' ∧ now' ≤ t' + proofAge) (at' : slot''.toNat = s.slot + (t' - v.settledAt)) (moves : d0.toInt = -(n : Int))
    (asked' : OutIn H Q vault k X to' (commit H P (finished ws r)) (commit H P (finished ws r)) d0 w (legs v.went (slot k) + 1) slot'')
    {ap : Approval} (signed : quorum C.sv r.newKeyset (signedBytes (outLeg H vault k X to' (commit H P (finished ws r)) (commit H P (finished ws r)) d0 w (legs v.went (slot k) + 1) slot''))
      r.newKeyset.k ap = true) (fits : out v.escaped (slot k) + n ≤ lam (.vk w)) :
    N.proves X (outLeg H vault k X to (commit H P ws) (commit H P (finished ws r)) 0#64 w (legs v.went (slot k)) slot') = true ∧
    N.proves X (outLeg H vault k X to' (commit H P (finished ws r)) (commit H P (finished ws r)) d0 w (legs v.went (slot k) + 1) slot'') = true ∧
      ∃ v₁ v₂, Moves H Q N vault now v [(to, 0)] v₁ ∧ Moves H Q N vault now' v₁ [(to', n)] v₂ ∧ out v₂.escaped (slot k) = out v.escaped (slot k) + n ∧
        stand v₂.went (slot k) (nar w.commitment) = commit H P (finished ws r) := by
  have p := made _ (out_shows (d0 := 0#64) asked (by rw [zero_moves_nothing]; exact guardians_step (stands.is ▸ stands) asks late released after))
  obtain ⟨v₁, m, f₁, u₁, o₁, st₁, l₁, sa, sh⟩ := vk_account_leaves (n := 0) (d0 := 0#64) nb h f u here unshown when at_ (by simp) (by rw [under, stands.is]; exact p) (by omega)
  obtain ⟨q, v₂, m', -, -, o₂, st₂, -⟩ := mldsa_wallet_escapes_frozen_vault_zero_l1_change (ws := finished ws r) nb made (.then_ now h m) f₁ u₁ here under (by rw [sh]; exact unshown) (st₁ ▸ after) live
    (by rw [sa]; exact when') (by rw [sa]; exact at') moves (by rw [l₁]; exact asked') (by rw [l₁]; exact signed) (by omega)
  rw [l₁] at q
  exact ⟨p, q, v₁, v₂, m, m', by omega, st₂⟩

/-! ## Nobody else -/

/-- A receiver who hashed this leg and opened its old commitment can read
the step of that wallet from what the book says about the leg digest. -/
theorem says_step (nb : ¬ Clashes H Q) {tx key com : Dg} {d0 a d1 : Word} {before inst : Dg} {nonce slot : Word}
    (hl : ChainIn H Q Dg.zero (legOf tx key com d0 a d1 before X inst nonce slot)) {P : Policy} {s : State} (stands : Stands H Q P s before)
    (h : Says H Q C (chain H (legOf tx key com d0 a d1 before X inst nonce slot))) :
    ∃ t m ap, makes C P slot.toNat (signedBytes (chain H (legOf tx key com d0 a d1 before X inst nonce slot))) (moving (deltasOf d0 a d1)) s m ap = some t ∧ Stands H Q P t com := by
  obtain ⟨tx', key', com', d0', a', d1', before', vk', inst', nonce', slot', ql, e, says⟩ := h
  have l := chain_eq nb hl ql e
  simp only [legOf, callOf, List.cons_append, List.nil_append, List.cons.injEq, Dg.mk.injEq, and_true, true_and] at l
  obtain ⟨rfl, rfl, rfl, ⟨rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl⟩ := l
  exact says P s stands

/-- **What L1 is shown of a wallet's account is a step of that wallet.** The leg is one L1 hashed, live or out of the frozen vault, and the account stands at the wallet `P`, `s`. -/
theorem a_leg_is_a_step (nb : ¬ Clashes H Q) (book : BookSound H Q C N X) {tx key com : Dg} {d0 a d1 : Word} {before inst : Dg} {nonce slot : Word}
    (hl : ChainIn H Q Dg.zero (legOf tx key com d0 a d1 before X inst nonce slot)) {P : Policy} {s : State} (stands : Stands H Q P s before)
    (h : N.proves X (chain H (legOf tx key com d0 a d1 before X inst nonce slot)) = true) :
    ∃ t m ap, makes C P slot.toNat (signedBytes (chain H (legOf tx key com d0 a d1 before X inst nonce slot))) (moving (deltasOf d0 a d1)) s m ap = some t ∧ Stands H Q P t com :=
  says_step nb hl stands (book _ h)

/-- Of a message with the signatures of no device but those at the places `held`, and those fewer than `need`, no approval is a quorum. -/
theorem no_quorum {ks : Keyset} {msg : Bytes} {need : Nat} {held : List Nat} (few : held.length < need)
    (others : ∀ i dev sig, i ∉ held → ks.devices[i]? = some dev → C.sv dev msg sig = false) (ap : Approval) : quorum C.sv ks msg need ap = false :=
  Bool.eq_false_iff.2 fun q => by
    refine absurd (quorum_needs_distinct_devices held q fun p hp => ?_) (by omega)
    obtain ⟨dev, there, ok⟩ := (quorum_sound q).2.2 p hp
    exact Classical.byContradiction fun out => by rw [others p.1 dev p.2 out there] at ok; cases ok

/-- **With too few devices nothing is paid, and nobody else comes in.** The account stands at the wallet `P`, `s`; the devices at the places `held` are somebody's, and no other's signature of this
leg is anywhere. If they are fewer than the wallet asks for, L1 was shown no leg that moves anything, of the live ledger or out of the frozen vault; and a leg that it was shown leaves the devices as they are, unless it
finishes a standing request after its delay, by releases that satisfy the wallet's own formula. -/
theorem mldsa_wallet_no_quorum_pays_nothing (nb : ¬ Clashes H Q) (book : BookSound H Q C N X) {tx key com : Dg} {d0 a d1 : Word} {before inst : Dg} {nonce slot : Word}
    (hl : ChainIn H Q Dg.zero (legOf tx key com d0 a d1 before X inst nonce slot)) {P : Policy} {s : State} (stands : Stands H Q P s before) (held : List Nat) (few : held.length < s.keyset.k)
    (others : ∀ i dev sig, i ∉ held → s.keyset.devices[i]? = some dev → C.sv dev (signedBytes (chain H (legOf tx key com d0 a d1 before X inst nonce slot))) sig = false) :
    (moving (deltasOf d0 a d1) = true → N.proves X (chain H (legOf tx key com d0 a d1 before X inst nonce slot)) = false) ∧
      (N.proves X (chain H (legOf tx key com d0 a d1 before X inst nonce slot)) = true → ∃ t, Stands H Q P t com ∧ (t.keyset = s.keyset ∨
        ∃ i rels r, standing s.slots i = some r ∧ r.postedAt + P.delay ≤ slot.toNat ∧ Formula.eval (releasedAt C P r.lane rels) (slot.toNat - r.postedAt) P.recovery = true ∧ t.keyset = r.newKeyset)) := by
  have none_ := no_quorum (C := C) few others
  refine ⟨fun moves => Bool.eq_false_iff.2 fun h => ?_, fun h => ?_⟩
  · obtain ⟨t, m, ap, mk, -⟩ := a_leg_is_a_step nb book hl stands h
    have q := (spend_needs_quorum mk moves).2.2.1
    rw [none_ ap] at q; cases q
  · obtain ⟨t, m, ap, mk, st⟩ := a_leg_is_a_step nb book hl stands h
    refine ⟨t, st, ?_⟩
    by_cases same : t.keyset = s.keyset
    · exact .inl same
    · rcases keyset_needs_quorum_or_guardians mk same with ⟨ks, -, q⟩ | ⟨i, rels, r, -, a, b, c, d, -⟩
      · rw [none_ ap] at q; cases q
      · exact .inr ⟨i, rels, r, a, b, c, d⟩

/-- The frozen vault's case: an exit that pays is not shown. -/
theorem no_quorum_no_exit (nb : ¬ Clashes H Q) (book : BookSound H Q C N X) {k : Key} {w : VkAccount} {to com before : Dg} {d0 slot : Word} {i : Nat}
    (asked : OutIn H Q vault k X to before com d0 w i slot) {P : Policy} {s : State} (stands : Stands H Q P s before) (pays : d0 ≠ 0#64) (held : List Nat) (few : held.length < s.keyset.k)
    (others : ∀ j dev sig, j ∉ held → s.keyset.devices[j]? = some dev → C.sv dev (signedBytes (outLeg H vault k X to before com d0 w i slot)) sig = false) :
    N.proves X (outLeg H vault k X to before com d0 w i slot) = false :=
  (mldsa_wallet_no_quorum_pays_nothing nb book asked stands held few others).1 (lamports_move pays)

/-- Apply the refusal theorem to the transcript of this particular exit.
The soundness and no-clash assumptions cover the full, extended transcript. -/
theorem recorded_exit_refused {H : Comp} {vault : Dg} {k : Key} {w : VkAccount}
    {X to com before : Dg} {d0 slot : Word} {i : Nat} (rest : Queries)
    (nb : ¬ Clashes H (recordExit H vault k X to before com d0 w i slot rest))
    (book : BookSound H (recordExit H vault k X to before com d0 w i slot rest) C N X)
    {P : Policy} {s : State}
    (stands : Stands H (recordExit H vault k X to before com d0 w i slot rest) P s before)
    (pays : d0 ≠ 0#64) (held : List Nat) (few : held.length < s.keyset.k)
    (others : ∀ j dev sig, j ∉ held → s.keyset.devices[j]? = some dev →
      C.sv dev (signedBytes (outLeg H vault k X to before com d0 w i slot)) sig = false) :
    N.proves X (outLeg H vault k X to before com d0 w i slot) = false :=
  no_quorum_no_exit nb book (outIn_recorded H vault k X to before com d0 w i slot rest).2
    stands pays held few others

/-- **A frozen wallet pays nobody**, whoever signs. -/
theorem frozen_pays_nothing (nb : ¬ Clashes H Q) (book : BookSound H Q C N X) {tx key com : Dg} {d0 a d1 : Word} {before inst : Dg} {nonce slot : Word}
    (hl : ChainIn H Q Dg.zero (legOf tx key com d0 a d1 before X inst nonce slot)) {P : Policy} {s : State} (stands : Stands H Q P s before) (frozen : s.frozen = true)
    (moves : moving (deltasOf d0 a d1) = true) : N.proves X (chain H (legOf tx key com d0 a d1 before X inst nonce slot)) = false :=
  Bool.eq_false_iff.2 fun h => by
    obtain ⟨t, m, ap, mk, -⟩ := a_leg_is_a_step nb book hl stands h
    have := (spend_needs_quorum mk moves).2.1
    rw [frozen] at this; cases this

/-! ### A wallet of devices alone -/

/-- No guardians and no posters, and a recovery that nothing satisfies. -/
def alone : Policy := ⟨[], [], .thr 1 [], 0⟩

/-- **Nobody but its devices changes such a wallet**: there is no slot for a request, so whoever is in force stays until a quorum says otherwise. -/
theorem alone_stays {slot : Nat} {msg : Bytes} {funds : Bool} {s t : State} {m : Move} {ap : Approval} (h : makes C alone slot msg funds s m ap = some t) (slots : s.slots = [])
    (other : t.keyset ≠ s.keyset) : ∃ ks, m = .rotate ks ∧ quorum C.sv s.keyset msg s.keyset.k ap = true := by
  rcases keyset_needs_quorum_or_guardians h other with r | ⟨i, rels, r, -, st, -⟩
  · exact r
  · simp [standing, slots] at st

/-! ## The devices' signatures are ML-DSA-65's -/

/-- What a device goes by: the first 32 bytes of the 64 that FIPS 204 hashes its key to (`tr`). -/
def deviceName (pk : Bytes) : Bytes := (Dsig.Emit.MlDsa.shake256 pk 64).take 32

/-- `a` is a key with that name, and its ML-DSA-65 signature of `msg` in the wallets' context. -/
def opened (dev msg a : Bytes) : Bool := deviceName (a.take 1952) == dev && mldsa65 (a.take 1952) msg (a.drop 1952)

/-- The wallets' checks. -/
def pq : Checks := ⟨opened, keccakNum⟩

theorem opened_iff {dev msg a : Bytes} : opened dev msg a = true ↔ ∃ pk sig, a = pk ++ sig ∧ pk.length = 1952 ∧ deviceName pk = dev ∧ mldsa65 pk msg sig = true := by
  simp only [opened, Bool.and_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨n, ok⟩
    exact ⟨_, _, (List.take_append_drop 1952 a).symm, (mldsa65_lengths ok).2, n, ok⟩
  · rintro ⟨pk, sig, rfl, l, n, ok⟩
    rw [← l, List.take_left, List.drop_left]
    exact ⟨n, ok⟩

/-- **The premise of `mldsa_wallet_no_quorum_pays_nothing`, in the words of FIPS 204**: whatever key goes by the name of a device that is not held, no signature by it of this message is there. That nobody makes
one is the unforgeability of ML-DSA-65, and that no other key has the name is that of the hash. -/
theorem unsigned_iff {dev msg : Bytes} : (∀ a, pq.sv dev msg a = false) ↔ ∀ pk sig, deviceName pk = dev → mldsa65 pk msg sig = false := by
  constructor
  · intro h pk sig n
    refine Bool.eq_false_iff.2 fun ok => ?_
    have := opened_iff.2 ⟨pk, sig, rfl, (mldsa65_lengths ok).2, n, ok⟩
    rw [show opened dev msg (pk ++ sig) = false from h _] at this; cases this
  · intro h a
    refine Bool.eq_false_iff.2 fun ok => ?_
    obtain ⟨pk, sig, -, -, n, ok⟩ := opened_iff.1 ok
    rw [h pk sig n] at ok; cases ok

/-! ## The words of Rust

`tests/solana_squared_wallet_book.rs` (`commitments_are_leans`) has the same: a wallet's commitment, the one after a poster asked, and a device's name. -/

section Words

/-- The ledger's compression (`dsig_solana_wire::ledger_run::compress`). -/
private def rustComp : Comp := fun x y =>
  dgB (Dsig.Emit.turboShake256List ((x.words ++ y.words).flatMap fun w => le 8 w.toNat) 0x1f 32)

private def rustPolicy : Policy := ⟨[⟨3, 0xa8, 1, 12, num ((List.range 32).map UInt8.ofNat)⟩], [List.replicate 32 7, List.replicate 32 8], .thr 1 [.guardian 0, .after 9], 4⟩

private def rustState : State := ⟨⟨[List.replicate 32 1, List.replicate 32 2], 2, 1⟩, 0, 0, false, List.replicate 2 ⟨0, none⟩⟩

private def rustNext : Option State := next ⟨fun _ _ _ => false, keccakNum⟩ rustPolicy 5 rustState (.post 1 ⟨[List.replicate 32 4], 1, 1⟩)

#guard commit rustComp rustPolicy rustState == ⟨0xa8c4524dca569dd7#64, 0xb07f474d90be8663#64, 0x4bc09b7af2a15596#64, 0x473a5a0dcfc6bda0#64⟩
#guard rustNext.map (commit rustComp rustPolicy) == some ⟨0x58b02d76e2503628#64, 0x1e5915f3e2bf7ff0#64, 0xe452ae034e4f783d#64, 0x9334931376c55cd7#64⟩
#guard dgB (deviceName (List.replicate 1952 5)) == ⟨0x93e8ae02f02c4c2c#64, 0x367a3661e68c1348#64, 0xcfc67f6a52d332b6#64, 0x886f220164f438c7#64⟩

end Words

/-! ## Teeth -/

section Teeth

/-- A signature is the device's name and the message, so that only the machine's own checks decide. -/
def toyChecks : Checks := ⟨fun dev msg sig => sig == dev ++ msg, toyH⟩

def d32 (n : Nat) : Bytes := UInt8.ofNat n :: List.replicate 31 0

/-- Two of three devices spend. -/
def three : State := ⟨⟨[d32 1, d32 2, d32 3], 2, 1⟩, 0, 0, false, []⟩

def by_ (l : List (Nat × Nat)) (msg : Bytes) : Approval := l.map fun x => (x.1, d32 x.2 ++ msg)

/-- Two devices pay; one does not, nor one that signs twice, nor a stranger beside it, nor two for another message. -/
#tooth tooth_two_of_three : (makes toyChecks alone 9 [7] true three .spend (by_ [(0, 1), (2, 3)] [7])).isSome = true ∧
    [by_ [(0, 1)] [7], by_ [(0, 1), (0, 1)] [7], by_ [(0, 1), (1, 9)] [7], by_ [(0, 1), (2, 3)] [8]].all (fun ap => (makes toyChecks alone 9 [7] true three .spend ap).isNone) = true := by
  kernel_decide

/-- Three guardians, two of whom are enough, and two posters. -/
def guarded : Policy := ⟨[toyG 0, toyG 1, toyG 2], [d32 10, d32 11], .thr 2 [.guardian 0, .guardian 1, .guardian 2], 100⟩

/-- Its devices are lost, and poster 1 asked at slot 5 for device 4. -/
def lost : State := ⟨⟨[d32 1, d32 2], 2, 1⟩, 0, 0, false, [⟨0, none⟩, ⟨1, some ⟨1, ⟨[d32 4], 1, 1⟩, 5⟩⟩]⟩

/-- **Lost, recovered, paid.** Two guardians' releases bring device 4 in by a step that moves nothing, and device 4 alone pays after it. The same releases pay nobody themselves, device 4 pays nobody before
them, and the lost devices nobody after. -/
#tooth tooth_recovered_pays : ((makes toyChecks guarded 105 [] false lost (.finish 1 [toyRel 0 1, toyRel 2 1]) []).bind fun s =>
      makes toyChecks guarded 106 [7] true s .spend (by_ [(0, 4)] [7])).isSome = true ∧
    (makes toyChecks guarded 105 [] true lost (.finish 1 [toyRel 0 1, toyRel 2 1]) []).isNone = true ∧ (makes toyChecks guarded 106 [7] true lost .spend (by_ [(0, 4)] [7])).isNone = true ∧
    ((makes toyChecks guarded 105 [] false lost (.finish 1 [toyRel 0 1, toyRel 2 1]) []).bind fun s =>
      makes toyChecks guarded 106 [7] true s .spend (by_ [(0, 1), (1, 2)] [7])).isNone = true := by
  kernel_decide

/-- These wallets have commitments. -/
theorem toys_fit : alone.Fits 32 ∧ three.Fits 32 ∧ guarded.Fits 32 ∧ lost.Fits 32 ∧ (finished lost ⟨1, ⟨[d32 4], 1, 1⟩, 5⟩).Fits 32 := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, by kernel_decide, ⟨?_, ?_, ?_, ?_⟩, by kernel_decide, by kernel_decide⟩ <;>
    first
      | (simp only [alone, guarded, FormulaFits, FormulasFit, List.length_cons, List.length_nil]; decide)
      | (unfold GuardianFits; kernel_decide)

end Teeth

#assert_std_axioms Stands.one an_address_is_of_one_wallet signedBytes_inj sight_is quorum_steps guardians_step mldsa_wallet_escapes_frozen_vault_zero_l1_change recovered_wallet_escapes_frozen_vault
  says_step a_leg_is_a_step no_quorum mldsa_wallet_no_quorum_pays_nothing no_quorum_no_exit frozen_pays_nothing alone_stays opened_iff unsigned_iff tooth_two_of_three tooth_recovered_pays toys_fit

end PanZk.Bushel.PqQuorumWallet
