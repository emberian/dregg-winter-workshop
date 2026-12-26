-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredBook.ChildSettles
import PanZk.Zkvm.SolanaSquaredBook.ClosedProgramKey
import PanZk.Zkvm.SolanaSquaredBook.CrossRootPanelTakes

/-!
# What a proof of a closed batch says of an account that a panel lets go

A closed proof stands for verifiers that take a leg when the program that the account's key is takes it (`closedBackend`, `Ran`). For the key of a panel's account (`panelKey`):

* `panel_leg_of_closed_batch`: whatever leg of the account is in a closed batch, whoever proved it, is one of the four of `Takes`. So the account pays by a certificate of its own panel (`PanelCert`)
  that the proof has read, and nobody who checks the proof is left with a claim about it.
* `inbook_panel_cert_implies_panel_agrees`: the certificates that two proofs have read, of one panel and one step, in whatever views and in whatever ledgers, are of one outcome, and of a commit only if
  everybody's was there. It is `ArbiterPanel.panel_agrees` of the state that the arbiters reached, with the seals for what is heard of them.
* `rogue_prover_cannot_forge_atomic_commit_without_l_arbiters`: when fewer than `l` arbiters are off the rules or have accepted a commit in any one view, the fee-free two-leg refund
  under the payer's signing discipline credits the payer's account with both agreed amounts or uses a seal an arbiter on the rules did not make.
  The underlying program checks the signature. The payer's policy fixes the amounts and names the receiving account.
* `tooth_l_minus_one_arbiters_rejected`: with fewer than `l` places sealed there is no certificate.
* `tooth_duplicate_seat_index_rejected`: the program rejects a count of two in one seat and a copied digest in two active seats.
* `repeated_key_seals_preimage`, `tooth_two_outcomes_in_a_view`: a seal is for one place and one outcome. Whoever has one and shows another by the same one-time key names an input of the hash for
  a value that the first one showed.
* `a_certificate_is_taken`: the program takes every commit that has a certificate and the payee's signature, so none of the above is of a program that takes nothing.

All hold unless two of the blocks that were hashed have one digest (`Broken`). `Chance` is of a block whose digest is one of a few that nothing is the digest of but by chance, as in `program_is_not_one`.

Not covered: that a seal which an arbiter on the rules did not make cannot be had. It is a signature by a one-time key, and where the arbiter sealed something else in that view `one_seal_a_view` says what it
names. When an arbiter seals is its own affair: it has to seal an entry of its book, written by the law of `ArbiterPanel`, and no other.
-/

namespace PanZk.Zkvm.SolanaSquared.Book.CrossRoot

open PanZk.ZkLean.AgileVerifier (accepts tapeOf bitsVal zerosC)
open PanZk.Zkvm.ArbiterPanel (count Outcome Panel State Few Enough Heard Kept)

set_option autoImplicit false

variable {H : Comp} {Q : Asked} {P : Permutation}

/-! ## The leg of a closed batch -/

/-- A block that was asked has a digest that is one of those at which the keys of this book start or by which they end. -/
def Chance (H : Comp) (Q : Asked) : Prop :=
  ∃ a b, Q a b ∧ (H a b = progTail ∨ (∃ asset i, H a b = progHead asset i) ∨ (∃ t, H a b = quorumHead t) ∨ ∃ j, H a b = genOf j)

/-- The blocks of the key were asked. -/
def KeyIn (H : Comp) (Q : Asked) (asset : Word) (t : Terms) : Prop := ChainIn H Q (progHead asset 2) (t.words ++ List.replicate keyDepth progTail)

theorem ran_takes (nb : ¬ Broken H Q) {asset : Word} {t : Terms} (hk : KeyIn H Q asset t) {before com y : Dg} {d0 a d1 : Word} (ran : Ran H Q before com d0 a d1 (panelKey H asset t) y) :
    Chance H Q ∨ ((d1 = 0#64 ∨ a = asset) ∧ Takes H Q t before com y (flowIn d0) (flowIn d1) (flowOut d0) (flowOut d1)) := by
  obtain ⟨i, p, asset', vkw, msg, hp, _, key, hin, ofAsset, acc⟩ := ran
  rcases comb_inj nb _ (Nat.le_refl _) hk hin key with ⟨e, e'⟩ | ⟨x, y, q, e | e⟩
  · obtain rfl : t.words = vkw := List.append_cancel_right e'
    obtain rfl : asset = asset' := congrArg Dg.b e
    have n := congrArg Dg.c e
    match i, hp with
    | 0, _ => exact absurd (show (2#64 : Word) = 0#64 from n) (by decide)
    | 1, _ => exact absurd (show (2#64 : Word) = 1#64 from n) (by decide)
    | 2, hp =>
      obtain rfl : p = ⟨panelCode, keyWords⟩ := (Option.some.inj hp).symm
      exact .inr ⟨ofAsset, panel_takes acc⟩
    | _ + 3, hp => exact absurd hp (by simp [programs])
  · exact .inl ⟨x, y, q, .inr (.inl ⟨_, _, e⟩)⟩
  · exact .inl ⟨x, y, q, .inr (.inl ⟨_, _, e⟩)⟩

/-- **A leg of a panel's account in a closed batch is one that the panel, the payee and the payer let be.** No one-time key signs for the account and no other program takes a leg of it. -/
theorem panel_leg_of_closed_batch (nb : ¬ Broken H Q) {asset : Word} {t : Terms} (hk : KeyIn H Q asset t) {inst : Dg} {st : LegStatement} {shown : Seal}
    (h : (closedBackend H Q P inst).leg (wide (panelKey H asset t)) st shown = true) :
    Chance H Q ∨ ∃ (tx key com : Dg) (d0 a d1 : Word) (before : Dg) (nonce slot : Word), st = legSt tx key com d0 a d1 before nonce slot ∧ (d1 = 0#64 ∨ a = asset) ∧
      Takes H Q t before com (chain H (legOf tx key com d0 a d1 before (panelKey H asset t) inst nonce slot)) (flowIn d0) (flowIn d1) (flowOut d0) (flowOut d1) := by
  classical
  obtain ⟨tx, key, com, d0, a, d1, before, v, nonce, slot, ev, est, ⟨_, _, says⟩ | ran⟩ := of_decide_eq_true h
  · obtain rfl := wide_inj ev
    left
    cases says with
    | one s path ok =>
      obtain ⟨x, y, q, e | e | e⟩ := program_is_not_one nb hk ok
      · exact ⟨x, y, q, .inl e⟩
      · exact ⟨x, y, q, .inr (.inl ⟨_, _, e⟩)⟩
      · exact ⟨x, y, q, .inr (.inr (.inr ⟨_, e⟩))⟩
    | several n ks _ key hashed _ =>
      rcases comb_inj nb _ (Nat.le_refl _) hk hashed key with ⟨e, _⟩ | ⟨x, y, q, e | e⟩
      · exact absurd (congrArg Dg.a e) (by decide : (16#64 : Word) ≠ 13#64)
      · exact ⟨x, y, q, .inr (.inl ⟨_, _, e⟩)⟩
      · exact ⟨x, y, q, .inr (.inr (.inl ⟨_, e⟩))⟩
  · obtain rfl := wide_inj ev
    exact (ran_takes nb hk ran).imp id fun ⟨x, y⟩ => ⟨tx, key, com, d0, a, d1, before, nonce, slot, est, x, y⟩

/-- The account update of a panel leg (the `put` of `Step.leg`) preserves every other
address, even one whose place starts with the same digits. The account path uses the whole
address. The one-time key paths read by `panelCode` are independent of it. -/
theorem panel_put_keeps_other (nb : ¬ Broken H Q) {f : Nat → Dg} (hf : WholeIn H Q f)
    {asset : Word} {t : Terms} {k j m fl cm pt m' cm' pt' root : Dg} (ne : j ≠ k)
    (old : ChainIn H Q Dg.zero [k, panelKey H asset t, m, fl, cm, pt])
    (new : ChainIn H Q Dg.zero [k, panelKey H asset t, m', fl, cm', pt'])
    (put : Put H Q (slotOf k) (chain H [k, panelKey H asset t, m, fl, cm, pt])
      (chain H [k, panelKey H asset t, m', fl, cm', pt']) (mapRoot H f) root)
    (present : f (slotOf j) ≠ Dg.zero) : FoundIn H Q (slotOf j) (f (slotOf j)) root := by
  obtain ⟨_, e, after⟩ := put_opens nb (.inr (val_of (k := k) rfl (by simp) old))
    (val_of (k := k) rfl (by simp) new) put hf rfl
  have apart : slotOf j ≠ slotOf k := fun h => ne (slotOf_inj h)
  rw [e]
  have other := whole_found nb after (i := slotOf j) (by simpa only [set, ite_eq_right apart] using present)
  simpa only [set, ite_eq_right apart] using other

/-! ## The panel that a root is of -/

theorem rootAt_inj (nb : ¬ Broken H Q) {m l m' l' : Word} {keys keys' : Nat → Dg} : ∀ {k : Nat}, RootIn H Q m l keys k → RootIn H Q m' l' keys' k →
    rootAt H m l keys k = rootAt H m' l' keys' k → m = m' ∧ l = l' ∧ ∀ i, i < k → keys i = keys' i
  | 0, a, b, e => by
    obtain ⟨x, y⟩ := block_inj nb a b e
    exact ⟨congrArg Dg.a x, congrArg Dg.a y, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  | k + 1, a, b, e => by
    obtain ⟨x, y⟩ := block_inj nb a.2 b.2 e
    obtain ⟨u, v, w⟩ := rootAt_inj nb a.1 b.1 x
    refine ⟨u, v, fun i hi => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
    · exact w i hi
    · exact y

/-- **`root` is of the panel `A`**, whose arbiters have the keys `keys` for this step. What the payer looks up before it locks. -/
structure Registered (H : Comp) (Q : Asked) (A : Panel) (keys : Nat → Dg) (root : Dg) : Prop where
  few : A.m ≤ seats
  is : root = rootAt H (BitVec.ofNat 64 A.m) (BitVec.ofNat 64 A.l) keys seats
  asked : RootIn H Q (BitVec.ofNat 64 A.m) (BitVec.ofNat 64 A.l) keys seats

variable {A : Panel} {keys : Nat → Dg} {root step : Dg}

/-- **A certificate is of `l` places of the registered panel.** -/
theorem PanelCert.places (nb : ¬ Broken H Q) (reg : Registered H Q A keys root) {v : Word} {o : Outcome} (c : PanelCert H Q root step v o) :
    Enough A.l A.m fun i => Sealed H Q (keys i) step v o i := by
  obtain ⟨m, l, ks, s, e, asked, _, _, _, enough, each⟩ := c
  obtain ⟨rfl, rfl, same⟩ := rootAt_inj nb reg.asked asked (reg.is.symm.trans e)
  have := reg.few
  have := A.le
  have s8 : seats = 8 := rfl
  have hm : (BitVec.ofNat 64 A.m).toNat = A.m := by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have hl : (BitVec.ofNat 64 A.l).toNat = A.l := by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  rw [hm, hl] at enough
  rw [hm] at each
  exact ⟨s, enough, fun i hi hs => by show Sealed H Q (keys i) step v o i; rw [same i (by omega)]; exact each i hi hs⟩

/-- **With fewer than `l` places sealed there is no certificate**, whatever else is shown. -/
theorem tooth_l_minus_one_arbiters_rejected (nb : ¬ Broken H Q) (reg : Registered H Q A keys root) {v : Word} {o : Outcome}
    (short : ∀ s : Nat → Bool, (∀ i, i < A.m → s i = true → Sealed H Q (keys i) step v o i) → count A.m s ≤ A.l - 1) : ¬ PanelCert H Q root step v o := fun c => by
  obtain ⟨s, enough, each⟩ := c.places nb reg
  have := short s each
  have := A.majority
  omega

/-! ## A seal is for one place and one outcome -/

/-- Somebody named an input of the hash for a value that the signature `s` showed, one that `s` did not show. -/
def Preimage (H : Comp) (Q : Asked) (s : Sig) : Prop := ∃ (j k : Nat) (x y : Dg), s.shown[j]? = some x ∧ Q (walk H k y) Dg.zero ∧ H (walk H k y) Dg.zero = x

theorem sealD_inj (nb : ¬ Broken H Q) {v v' : Word} {o o' : Outcome} {i i' : Nat} (hi : i < 2 ^ 64) (hi' : i' < 2 ^ 64) (a : SealIn H Q step v o i) (b : SealIn H Q step v' o' i')
    (e : sealD H step v o i = sealD H step v' o' i') : v = v' ∧ o = o' ∧ i = i' := by
  obtain ⟨e₁, e₂⟩ := block_inj nb a.2.2.2 b.2.2.2 e
  obtain ⟨_, e₁⟩ := block_inj nb a.2.2.1 b.2.2.1 e₁
  obtain ⟨e₀, e₁⟩ := block_inj nb a.2.1 b.2.1 e₁
  obtain ⟨e₁, _⟩ := block_inj nb a.1 b.1 e₁
  have n := congrArg BitVec.toNat (congrArg Dg.a e₂)
  simp only [wd, BitVec.toNat_ofNat] at n
  rw [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hi'] at n
  refine ⟨congrArg Dg.a e₀, ?_, n⟩
  have c := congrArg Dg.a e₁
  cases o <;> cases o' <;> first | rfl | exact absurd c (by decide)

/-- **An arbiter seals once a view.** Given its seal `s` for one place and one outcome, another by the same key in that view names an input of the hash for a value that `s` showed. -/
theorem one_seal_a_view (nb : ¬ Broken H Q) {key : Dg} {v : Word} {o o' : Outcome} {i i' : Nat} (hi : i < 2 ^ 64) (hi' : i' < 2 ^ 64) (a : SealIn H Q step v o i) {s : Sig} {path : List Dg}
    (ok : SigOk H Q key v.toNat (sealD H step v o i) s path) (b : Sealed H Q key step v o' i') (ne : o ≠ o' ∨ i ≠ i') : Preimage H Q s := by
  obtain ⟨asked, s', path', ok'⟩ := b
  obtain ⟨j, k, x, y, sh, _, _, q, e⟩ := sig_once nb ok ok' fun e => by
    obtain ⟨_, e₁, e₂⟩ := sealD_inj nb hi hi' a asked e
    exact ne.elim (· e₁) (· e₂)
  exact ⟨j, k, x, y, sh, q, e⟩

/-- **A seal does not count at another place**, not even for a key that is at two places of the panel's list: whoever has the seal `s` for place `i` and shows one for place `i'` names what `s` kept. -/
theorem repeated_key_seals_preimage (nb : ¬ Broken H Q) (reg : Registered H Q A keys root) {v : Word} {o : Outcome} {i i' : Nat} (hi : i < A.m) (hi' : i' < A.m) (ne : i ≠ i') (same : keys i = keys i')
    (a : SealIn H Q step v o i) {s : Sig} {path : List Dg} (ok : SigOk H Q (keys i) v.toNat (sealD H step v o i) s path) (b : Sealed H Q (keys i') step v o i') : Preimage H Q s := by
  have := reg.few
  have s8 : seats = 8 := rfl
  exact one_seal_a_view nb (by omega) (by omega) a ok (same ▸ b) (.inr ne)

/-- The program counts one flag per seat. A flag of two fails that seat's
check. Copying the same sealed digest into a second active seat also fails,
even if both seats use the same verification key. -/
#tooth tooth_duplicate_seat_index_rejected : ¬ Broken H Q →
    ∀ {t : Terms} {before com y : Dg} {i0 i1 o0 o1 : Word} {msg : List Dg},
    let tp := legTapes t before com y i0 i1 o0 o1 msg
    (∃ i, i < seats ∧ (tp 5 (i + 13) = 2 ∨
      (tp 5 (i + 13) = 1 ∧ ∃ j, j < seats ∧ i ≠ j ∧ tp 5 (j + 13) = 1 ∧
        tp 5 (i + 21) = tp 5 (j + 21)))) →
    (panelCode.go (bookInterp H Q) tp zerosC).1 = false := by
  intro nb t before com y i0 i1 o0 o1 msg tp dup
  apply Bool.eq_false_iff.2
  intro acc
  have each := ((panel_go _ _).1 acc).1
  obtain ⟨i, hi, twice | ⟨fi, j, hj, diff, fj, copied⟩⟩ := dup
  · rcases each i hi with z | ⟨one, _⟩ <;> omega
  · have digest : ∀ k, k < seats → tp 5 (k + 13) = 1 →
        ∃ a b, Q a b ∧ k = b.nat ∧ tp 5 (k + 21) = (H a b).nat := by
      intro k hk flag
      obtain ⟨_, _, hash, _⟩ := (each k hk).resolve_left (by omega)
      have hash : bookH H Q (voteN (bookInterp H Q) tp) k = tp 5 (k + 21) := hash
      have bound : tp 5 (k + 21) < 2 ^ 256 := by
        unfold tp
        rw [msg_word]
        exact Dg.nat_lt_two_pow _
      obtain ⟨a, b, _, pos, asked, e⟩ := bookH_asked (by rw [hash]; exact bound)
      exact ⟨a, b, asked, pos, hash.symm.trans e⟩
    obtain ⟨a, b, q, ei, h₁⟩ := digest i hi fi
    obtain ⟨a', b', q', ej, h₂⟩ := digest j hj fj
    have same := (block_inj nb q q' (nat_inj (h₁.symm.trans (copied.trans h₂)))).2
    exact diff (ei.trans ((congrArg Dg.nat same).trans ej.symm))

/-- **A seal of a commit is none of a fail in the same view**, nor the other way about. -/
theorem tooth_two_outcomes_in_a_view (nb : ¬ Broken H Q) {key : Dg} {v : Word} {o o' : Outcome} {i : Nat} (hi : i < 2 ^ 64) (a : SealIn H Q step v o i) {s : Sig} {path : List Dg}
    (ok : SigOk H Q key v.toNat (sealD H step v o i) s path) (ne : o ≠ o') (b : Sealed H Q key step v o' i) : Preimage H Q s :=
  one_seal_a_view nb hi hi a ok b (.inl ne)

/-! ## What the arbiters on the rules decided -/

/-- There is a seal that an arbiter on the rules did not make. -/
def Forged (H : Comp) (Q : Asked) (m : Nat) (keys : Nat → Dg) (step : Dg) (off : Nat → Bool) (made : Nat → Word → Outcome → Prop) : Prop :=
  ∃ i v o, i < m ∧ off i = false ∧ Sealed H Q (keys i) step v o i ∧ ¬ made i v o

/-- An arbiter's book has it that the arbiter accepts `o` in view `v`. -/
def Accepts (s : State) (i : Nat) (v : Word) (o : Outcome) : Prop := ∃ t, s.book i (.accept v.toNat) = some ⟨.vote o, t⟩

/-- **Any two certificates of a panel for a step are of one outcome**, whoever proved the batches that they are in, in whatever views and ledgers: when the arbiters came to the state `s` by the law of their
books, no more than `m - s` of them are off it, and those on it seal what their books have and nothing else. And a commit was shown that everybody's was there. -/
theorem inbook_panel_cert_implies_panel_agrees (nb : ¬ Broken H Q) (reg : Registered H Q A keys root) {all : Prop} {off conv : Nat → Bool} {now : Nat → Nat} {s : State}
    (run : ArbiterPanel.Run A all off conv (fun _ => true) (State.begin now) s) (cv : ∀ i, conv i = true → off i = true) (few : count A.m off ≤ A.m - A.s) {v v' : Word} {o o' : Outcome}
    (c : PanelCert H Q root step v o) (c' : PanelCert H Q root step v' o') : Forged H Q A.m keys step off (Accepts s) ∨ (o = o' ∧ (o = .commit → all)) := by
  by_cases f : Forged H Q A.m keys step off (Accepts s)
  · exact .inl f
  right
  have g := (ArbiterPanel.Good.begin (P := A) (all := all) (off := off) (conv := conv) now).run run
  -- What those off the rules sealed they said.
  let s' : State := { s with lies := fun i p e => s.lies i p e ∨ (off i = true ∧ ∃ v o, p = .accept v.toNat ∧ e = .vote o ∧ Sealed H Q (keys i) step v o i) }
  have g' : ArbiterPanel.Good A all off conv s' := ⟨fun i hi => (g.kept i hi).mono fun j p e h => h.imp id (Or.imp id .inl), fun i p e h => h.elim (g.lies i p e) (·.1), g.bound⟩
  have F := g'.few cv few
  have hears : ∀ {v o}, PanelCert H Q root step v o → Enough A.l A.m fun i => s'.heard conv i (.accept v.toNat) (.vote o) := fun {v o} c =>
    (c.places nb reg).mono fun i hi sealed => by
      cases h : off i with
      | true => exact .inr (.inr (.inr ⟨h, v, o, rfl, rfl, sealed⟩))
      | false => exact .inr (.inl (Classical.byContradiction fun n => f ⟨i, v, o, hi, h, sealed, n⟩))
  refine ⟨ArbiterPanel.panel_agrees F (hears c) (hears c'), fun e => ?_⟩
  subst e
  exact ArbiterPanel.commit_is_shown F (hears c)

/-- When fewer than the threshold could have sealed commit, an open-to-done
leg either includes a forged vote or bears a fail certificate and the payer's
signature. The signature alone leaves the choice of disposition to its owner. -/
theorem fail_authorization (nb : ¬ Broken H Q) {t : Terms} (reg : Registered H Q A keys t.root) {off : Nat → Bool} {made : Nat → Word → Outcome → Prop}
    (few : ∀ (v : Word) (s : Nat → Bool), (∀ i, i < A.m → s i = true → off i = true ∨ made i v .commit) → count A.m s < A.l) {y : Dg} {i0 i1 o0 o1 : Word}
    (took : Takes H Q t (wd 1#64) (wd 2#64) y i0 i1 o0 o1) :
    Forged H Q A.m keys t.step off made ∨ ∃ v, PanelCert H Q t.root t.step v .fail ∧ SignedBy H Q t.payer y := by
  cases took with
  | fund stays => exact absurd (congrArg Dg.a stays) (by decide)
  | rest b => exact absurd (congrArg Dg.a b) (by decide)
  | fails v _ _ _ _ cert by_ => exact .inr ⟨v, cert, by_⟩
  | commits v _ _ _ _ cert =>
    by_cases f : Forged H Q A.m keys t.step off made
    · exact .inl f
    obtain ⟨s, enough, each⟩ := cert.places nb reg
    refine absurd enough (Nat.not_le.2 (few v s fun i hi hs => ?_))
    cases h : off i with
    | true => exact .inl rfl
    | false => exact .inr (Classical.byContradiction fun n => f ⟨i, v, .commit, hi, h, each i hi hs, n⟩)

/-- A refund instruction prepared by the payer. The panel program lets the
payer choose the amount and destination on failure. This transaction names
only the escrow and the payer's receiving account and has no upward exits. -/
structure Refund where
  inst : Dg
  escrow : Dg
  payerAccount : Dg
  salt : Dg
  nonce : Word
  slot : Word

def Refund.txWords (H : Comp) (r : Refund) : List Dg :=
  [H r.salt (owed H []), r.escrow, r.payerAccount]

/-- The exact open-to-done leg the payer intends to sign, for both agreed amounts. -/
def Refund.blocks (H : Comp) (asset : Word) (t : Terms) (r : Refund) : List Dg :=
  legOf (chain H (r.txWords H)) r.escrow (wd 2#64) (0#64 - t.lamports) asset (0#64 - t.amount)
    (wd 1#64) (panelKey H asset t) r.inst r.nonce r.slot

/-- The payer's local signing check. -/
def Refund.approves (H : Comp) (asset : Word) (t : Terms) (r : Refund) (y : Dg) : Bool :=
  decide (y = chain H (r.blocks H asset t))

/-- The signing discipline is scoped to this escrow's open-to-done legs. It
assumes the payer uses the local check and no signature was forged on its key.
The panel itself checks the signature, without imposing a policy on its owner. -/
def Refund.Honored (H : Comp) (Q : Asked) (asset : Word) (t : Terms) (r : Refund) : Prop :=
  ∀ (tx : Dg) (d0 a d1 nonce slot : Word),
    let bs := legOf tx r.escrow (wd 2#64) d0 a d1 (wd 1#64) (panelKey H asset t) r.inst nonce slot
    ChainIn H Q Dg.zero bs → SignedBy H Q t.payer (chain H bs) → r.approves H asset t (chain H bs) = true

/-- A wallet can establish the policy by dedicating one signing nonce to
open-to-done dispositions of this escrow and signing the canonical refund.
An accepted signature at any other nonce would violate the nonce reservation.
At the reserved nonce, a different disposition would expose a value protected
by the original signature (`sig_once`). -/
theorem Refund.honored_of_reservation (nb : ¬ Broken H Q) {asset : Word} {t : Terms} {r : Refund}
    {n : Word} {s : Sig} {path : List Dg}
    (signed : SigOk H Q t.payer n.toNat (chain H (r.blocks H asset t)) s path)
    (protected_ : ¬ Preimage H Q s)
    (reserved : ∀ (tx : Dg) (d0 a d1 nonce slot i : Word) (sg : Sig) (p : List Dg),
      let bs := legOf tx r.escrow (wd 2#64) d0 a d1 (wd 1#64) (panelKey H asset t) r.inst nonce slot
      ChainIn H Q Dg.zero bs → SigOk H Q t.payer i.toNat (chain H bs) sg p → i = n) :
    r.Honored H Q asset t := by
  intro tx d0 a d1 nonce slot bs asked by_
  obtain ⟨i, sg, p, ok⟩ := by_
  obtain rfl := reserved tx d0 a d1 nonce slot i sg p asked ok
  unfold Refund.approves
  apply decide_eq_true
  apply Classical.byContradiction
  intro ne
  obtain ⟨j, k, x, y, shown, _, _, q, eq⟩ := sig_once nb signed ok (Ne.symm ne)
  exact protected_ ⟨j, k, x, y, shown, q, eq⟩

theorem Refund.decode (nb : ¬ Broken H Q) {asset : Word} {t : Terms} {r : Refund}
    (asked : ChainIn H Q Dg.zero (r.blocks H asset t))
    {tx : Dg} {d0 a d1 nonce slot : Word}
    (seen : ChainIn H Q Dg.zero (legOf tx r.escrow (wd 2#64) d0 a d1 (wd 1#64) (panelKey H asset t) r.inst nonce slot))
    (approved : r.approves H asset t (chain H (legOf tx r.escrow (wd 2#64) d0 a d1 (wd 1#64) (panelKey H asset t) r.inst nonce slot)) = true) :
    tx = chain H (r.txWords H) ∧ d0 = 0#64 - t.lamports ∧ a = asset ∧ d1 = 0#64 - t.amount ∧
      nonce = r.nonce ∧ slot = r.slot := by
  have eq := chain_eq nb seen asked (of_decide_eq_true approved)
  simp only [Refund.blocks, legOf, callOf, List.cons_append, List.nil_append, List.cons.injEq,
    Dg.mk.injEq, and_true, true_and] at eq
  exact ⟨eq.1, eq.2.1.1, eq.2.1.2.1, eq.2.1.2.2, eq.2.2⟩

/-- The canonical digest passes, while changing either amount or redirecting
the transaction digest fails the payer's signing check. -/
#tooth tooth_refund_substitution : ∀ (asset : Word) (t : Terms) (r : Refund),
    r.approves H asset t (chain H (r.blocks H asset t)) = true ∧
    (¬ Broken H Q → ChainIn H Q Dg.zero (r.blocks H asset t) →
    ∀ (tx : Dg) (d0 d1 : Word),
      let bs := legOf tx r.escrow (wd 2#64) d0 asset d1 (wd 1#64) (panelKey H asset t) r.inst r.nonce r.slot
      ChainIn H Q Dg.zero bs →
      (tx ≠ chain H (r.txWords H) ∨ d0 ≠ 0#64 - t.lamports ∨ d1 ≠ 0#64 - t.amount) →
      r.approves H asset t (chain H bs) = false) := by
  intro asset t r
  refine ⟨decide_eq_true rfl, ?_⟩
  intro nb asked tx d0 d1 bs seen wrong
  apply Bool.eq_false_iff.2
  intro ok
  obtain ⟨et, e0, _, e1, _⟩ := Refund.decode nb asked seen ok
  exact wrong.elim (· et) fun bad => bad.elim (· e0) (· e1)

/-- **Fewer than the threshold cannot pay the payee.** For the ordinary two-leg
refund signed under the payer's policy, the account really credited in the
executed ledger is the payer's own. It receives the agreed amounts, exactly.
This uses the fee-free transaction of the panel protocol and the usual hash
record for the key, the signed leg and the intended refund. The separate
authorization theorem holds for any open-to-done leg, even if the payer chooses
a different disposition. -/
theorem rogue_prover_cannot_forge_atomic_commit_without_l_arbiters (nb : ¬ Broken H Q)
    {t : Terms} (reg : Registered H Q A keys t.root) {off : Nat → Bool} {made : Nat → Word → Outcome → Prop}
    (few : ∀ (v : Word) (s : Nat → Bool), (∀ i, i < A.m → s i = true → off i = true ∨ made i v .commit) → count A.m s < A.l)
    {cfg : Config} (bc : BookCfg H Q cfg) {asset : Word} {r : Refund}
    (honest : r.Honored H Q asset t) (asked : ChainIn H Q Dg.zero (r.blocks H asset t))
    (names : ChainIn H Q Dg.zero (r.txWords H)) (distinct : r.payerAccount ≠ r.escrow)
    (small : t.lamports.toNat < lim ∧ t.amount.toNat < lim) (port : asset = native → t.amount = 0#64)
    {s s' : L2State} {e : Exec Seal} (run : exec cfg (closedBackend H Q P r.inst) s e = some s')
    (writes : e.writes = []) (exits : e.exits = []) (fee : e.fee = 0)
    {a b : Leg Seal} (legs : e.legs = [a, b] ∨ e.legs = [b, a])
    {escrow payer : VkAccount} (src : get a.key s.accounts = some (.vk escrow))
    (vk : escrow.vk = wide (panelKey H asset t))
    (dst : get (wide r.payerAccount) s.accounts = some (.vk payer)) (owner : payer.vk = wide t.payer)
    (hk : KeyIn H Q asset t) (noChance : ¬ Chance H Q)
    (diff : a.key ≠ b.key) (address : a.key = wide r.escrow)
    (fromOpen : escrow.commitment = wide (wd 1#64)) (toDone : a.commitment = wide (wd 2#64))
    (recorded : ∀ (tx : Dg) (d0 token d1 nonce slot : Word),
      escrow.states e.tx s.slot a = legSt tx r.escrow (wd 2#64) d0 token d1 (wd 1#64) nonce slot →
      (d1 = 0#64 ∨ token = asset) →
      let bs := legOf tx r.escrow (wd 2#64) d0 token d1 (wd 1#64) (panelKey H asset t) r.inst nonce slot
      SignedBy H Q t.payer (chain H bs) → ChainIn H Q Dg.zero bs) :
    Forged H Q A.m keys t.step off made ∨
    (∃ v, PanelCert H Q t.root t.step v .fail ∧ SignedBy H Q t.payer (chain H (r.blocks H asset t))) ∧
    a.deltas = deltasOf (0#64 - t.lamports) asset (0#64 - t.amount) ∧
    e.tx = wide (chain H (r.txWords H)) ∧ b.key = wide r.payerAccount ∧
    (closedBackend H Q P r.inst).leg (wide (panelKey H asset t)) (escrow.states e.tx s.slot a) a.proof = true ∧
    ∃ after, get (wide r.payerAccount) s'.accounts = some (.vk after) ∧ after.vk = wide t.payer ∧
      ∀ x, net after.port x = net payer.port x + (if native = x then (t.lamports.toNat : Int) else 0) +
        (if asset = x then (t.amount.toNat : Int) else 0) := by
  have accepted := two_leg_checked run writes legs diff src
  rw [vk] at accepted
  obtain ⟨tx, k, com, d0, token, d1, pre, nonce, slot, statement, tokenOk, took⟩ :=
    (panel_leg_of_closed_batch nb hk accepted).resolve_left noChance
  have st := statement
  simp only [VkAccount.states, legSt, LegStatement.mk.injEq] at st
  obtain ⟨tx', key, _, _, before, after, delta⟩ := st
  obtain rfl : k = r.escrow := wide_inj (key.symm.trans address)
  obtain rfl : com = wd 2#64 := wide_inj (after.symm.trans toDone)
  obtain rfl : pre = wd 1#64 := wide_inj (before.symm.trans fromOpen)
  rcases fail_authorization nb reg few took with forged | ⟨v, cert, sig⟩
  · exact .inl forged
  have seen := recorded tx d0 token d1 nonce slot statement tokenOk sig
  have ok := honest tx d0 token d1 nonce slot seen sig
  obtain ⟨et, e0, ea, e1, _, _⟩ := Refund.decode nb asked seen ok
  rw [e0, ea, e1] at delta
  have txEq := tx'.trans (congrArg wide et)
  have nm : cfg.names e.tx = some ([r.escrow, r.payerAccount].map wide) := by
    rw [txEq]; exact bc.names _ _ names
  have other : wide r.payerAccount ≠ a.key := by rw [key]; exact fun eq => distinct (wide_inj eq)
  have dest := other_leg_named run writes legs nm (by simp) other
  obtain ⟨before, after, hv, hw, bal⟩ := two_leg_credit run writes legs diff
  rw [dest] at hv hw
  obtain rfl := Account.vk.inj (Option.some.inj (hv.symm.trans dst))
  unfold Refund.approves at ok
  rw [of_decide_eq_true ok] at sig
  refine .inr ⟨⟨v, cert, sig⟩, delta, txEq, dest, accepted, after, hw, ?_, fun x => ?_⟩
  · obtain ⟨_, _, _, _, _, ew, ran, _, _, rfl⟩ := clear_some (exec_clears run).2
    rw [writes] at ew
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj ew)
    obtain ⟨w, getw, update⟩ := legAllCfg_vk _ ran hv
    obtain rfl := Account.vk.inj (Option.some.inj (getw.symm.trans hw))
    exact update.vk_eq.trans owner
  · have amount := bal x
    rw [delta, exits, fee] at amount
    by_cases z : asset = native
    · rw [port z, z] at amount ⊢
      have noToken : native = 0#64 := rfl
      simp only [deltasOf, ite_eq_left noToken, ofDeltas, List.map_cons, List.map_nil, amounts, net,
        (neg_word small.1).2, BitVec.toNat_zero] at amount ⊢
      by_cases hx : native = x <;> simp only [hx, ite_true, ite_false] at amount ⊢ <;> omega
    · have n : asset ≠ 0#64 := z
      simp only [deltasOf, ite_eq_right n, ofDeltas, List.map_cons, List.map_nil, amounts, net,
        (neg_word small.1).2, (neg_word small.2).2] at amount
      by_cases hx : native = x <;> by_cases hy : asset = x <;>
        simp only [hx, hy, ite_true, ite_false] at amount ⊢ <;> omega

/-! ## The program takes what has a certificate -/

/-- The certificate message for either outcome. -/
def message (H : Comp) (step : Dg) (m l v n : Word) (o : Outcome) (keys : Nat → Dg) (s : Nat → Bool) : List Dg :=
  (List.range 29).map fun j =>
    if j < 5 then [wd m, wd l, wd v, wd (BitVec.ofNat 64 (code o)), wd n].getD j Dg.zero
    else if j < 13 then keys (j - 5)
    else if j < 21 then wd (if s (j - 13) = true then 1#64 else 0#64)
    else sealD H step v o (j - 21)

theorem message_at {m l v n : Word} {o : Outcome} {s : Nat → Bool} {j : Nat} (h : j < 29) : (message H step m l v n o keys s).getD j Dg.zero =
    if j < 5 then [wd m, wd l, wd v, wd (BitVec.ofNat 64 (code o)), wd n].getD j Dg.zero else if j < 13 then keys (j - 5)
    else if j < 21 then wd (if s (j - 13) = true then 1#64 else 0#64) else sealD H step v o (j - 21) := by
  unfold message
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range h]
  rfl

theorem alu_one {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (h : a < b) : PanZk.ZkLean.AgileVerifier.alu64 4 a b = 1 := by
  rw [alu_lt, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]; exact ite_eq_left h

theorem alu_none {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (h : b ≤ a) : PanZk.ZkLean.AgileVerifier.alu64 4 a b = 0 := by
  rw [alu_lt, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]; exact ite_eq_right (Nat.not_lt.2 h)

/-- The seals of a certificate, and the numbers of its panel, are what the program asks of any tapes that have them. -/
theorem taken_of {tp : Nat → Nat → Nat} {m l v : Word} {o : Outcome} {s : Nat → Bool} (hr : tp 0 0 = (rootAt H m l keys seats).nat) (hs : tp 0 1 = step.nat) (w0 : tp 5 0 = (wd m).nat)
    (w1 : tp 5 1 = (wd l).nat) (w2 : tp 5 2 = (wd v).nat) (ho : tp 5 3 = code o) (wk : ∀ i, i < seats → tp 5 (i + 5) = (keys i).nat)
    (wf : ∀ i, i < seats → tp 5 (i + 13) = if s i = true then 1 else 0) (wd_ : ∀ i, i < seats → tp 5 (i + 21) = (sealD H step v o i).nat) (asked : RootIn H Q m l keys seats)
    (small : m.toNat ≤ seats) (le : l.toNat ≤ m.toNat) (major : m.toNat < 2 * l.toNat) (inside : ∀ i, s i = true → i < m.toNat) (enough : l.toNat ≤ count m.toNat s)
    (each : ∀ i, i < m.toNat → s i = true → Sealed H Q (keys i) step v o i) :
    (∀ j, j < seats → SeatOk (bookInterp H Q) tp (voteN (bookInterp H Q) tp) j) ∧ QuorumN (bookInterp H Q) tp := by
  have s8 : seats = 8 := rfl
  have cnt : ∀ k, k ≤ seats → countN tp k = count k s := fun k => by
    induction k with
    | zero => exact fun _ => rfl
    | succ k ih => intro hk; rw [count_succ, ← ih (by omega), ← wf k (by omega)]; rfl
  have most : ∀ k, count k s ≤ k := fun k => by
    induction k with
    | zero => exact Nat.le_refl _
    | succ k ih => rw [count_succ]; split <;> omega
  have total : countN tp seats = count m.toNat s := (cnt seats (Nat.le_refl _)).trans (count_trim small fun i _ h => inside i h)
  have c64 := most m.toNat
  have short : ∀ x : Word, PanZk.ZkLean.AgileVerifier.alu64 0 (wd x).nat 0 = (wd x).nat := fun x => by rw [alu_short, wd_nat, Nat.mod_eq_of_lt x.isLt]
  refine ⟨fun j hj => ?_, ?_⟩
  · cases h : s j with
    | false => exact .inl (by rw [wf j hj, h]; rfl)
    | true =>
      obtain ⟨⟨q₁, q₂, q₃, q₄⟩, sig⟩ := each j (inside j h) h
      have lt := inside j h
      refine .inr ⟨by rw [wf j hj, h]; rfl, ?_, ?_, ?_⟩
      · rw [w0, wd_nat]; exact alu_one (by omega) m.isLt lt
      · rw [wd_ j hj]
        show bookH H Q (bookH H Q (tp 0 1) (bookH H Q (tp 5 2) (bookH H Q (tp 5 3) tag))) j = _
        have co : code o = (wd (BitVec.ofNat 64 (code o))).nat := by cases o <;> rfl
        have ct : tag = (wd 21#64).nat := rfl
        have cj : j = (wd (BitVec.ofNat 64 j)).nat := by rw [wd_nat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        rw [hs, w2, ho, co, ct, bookH_of q₁, bookH_of q₂, bookH_of q₃]
        conv => lhs; rw [cj]
        exact bookH_of q₄
      · rw [wk j hj, wd_ j hj, w2, wd_nat]; exact of_sg sig
  · refine ⟨by rw [w0]; exact short m, by rw [w1]; exact short l, by rw [w2]; exact short v, by rw [hr]; exact root_to w0 w1 wk asked, ?_, ?_, ?_, ?_⟩
    · rw [w0, wd_nat]; exact alu_one m.isLt (by omega) (by omega)
    · rw [w0, w1, wd_nat, wd_nat]; exact alu_none m.isLt l.isLt le
    · rw [w0, w1, wd_nat, wd_nat]; exact alu_one m.isLt (by omega) (by omega)
    · rw [total, w1, wd_nat]; exact alu_none (by omega) l.isLt enough

/-- The same program accepts the canonical refund on a fail certificate and
the agreed payment on a commit certificate. Each needs the corresponding signer. -/
theorem certified_release {t : Terms} {v : Word} {y : Dg} {o : Outcome}
    (c : PanelCert H Q t.root t.step v o)
    (by_ : SignedBy H Q (if o = .commit then t.payee else t.payer) y) :
    ∃ msg : List Dg, accepts (bookInterp H Q) panelCode (tapeOf (t.words.map Dg.nat)) 0 (tapeOf [(wd 1#64).nat, (wd 2#64).nat, y.nat]) (tapeOf [(0#64 : Word).toNat, (0#64 : Word).toNat])
      (tapeOf [t.lamports.toNat, t.amount.toNat]) y.nat [msg.map Dg.nat] = true := by
  obtain ⟨m, l, ks, s, e, asked, small, le, major, enough, each⟩ := c
  obtain ⟨n, sg, path, ok⟩ := by_
  have s8 : seats = 8 := rfl
  let s' : Nat → Bool := fun i => s i && decide (i < m.toNat)
  have same : count m.toNat s ≤ count m.toNat s' := count_mono fun i hi h => by simp only [s', h, hi, decide_true, Bool.and_self]
  have ins : ∀ i, s' i = true → s i = true ∧ i < m.toNat := fun i h => by simpa only [s', Bool.and_eq_true, decide_eq_true_eq] using h
  refine ⟨message H t.step m l v n o ks s', ?_⟩
  show (panelCode.go (bookInterp H Q) (legTapes t (wd 1#64) (wd 2#64) y 0#64 0#64 t.lamports t.amount (message H t.step m l v n o ks s')) _).1 = true
  have w := msg_word t (wd 1#64) (wd 2#64) y 0#64 0#64 t.lamports t.amount (message H t.step m l v n o ks s')
  have at_ : ∀ {j}, j < 29 → _ := fun {j} h => (w j).trans (congrArg Dg.nat (message_at (H := H) (step := t.step) (m := m) (l := l) (v := v) (n := n) (o := o) (keys := ks) (s := s') h))
  have w0 := at_ (j := 0) (by decide)
  have w1 := at_ (j := 1) (by decide)
  have w2 := at_ (j := 2) (by decide)
  have w3 : legTapes t (wd 1#64) (wd 2#64) y 0#64 0#64 t.lamports t.amount (message H t.step m l v n o ks s') 5 3 = code o :=
    (at_ (j := 3) (by decide)).trans (by cases o <;> rfl)
  have w4 := at_ (j := 4) (by decide)
  have T := taken_of (H := H) (Q := Q) (keys := ks) (step := t.step) (o := o) (s := s')
    (tp := legTapes t (wd 1#64) (wd 2#64) y 0#64 0#64 t.lamports t.amount (message H t.step m l v n o ks s')) (m := m) (l := l) (v := v) (congrArg Dg.nat e) rfl w0 w1 w2 w3
    (fun i hi => (at_ (by omega)).trans (by rw [ite_eq_right (by omega), ite_eq_left (by omega), Nat.add_sub_cancel]))
    (fun i hi => (at_ (by omega)).trans (by rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega), Nat.add_sub_cancel]; cases s' i <;> rfl))
    (fun i hi => (at_ (by omega)).trans (by rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), Nat.add_sub_cancel])) asked small le major (fun i h => (ins i h).2) (Nat.le_trans enough same)
    fun i hi h => each i hi (ins i h).1
  have w4 : legTapes t (wd 1#64) (wd 2#64) y 0#64 0#64 t.lamports t.amount (message H t.step m l v n o ks s') 5 4 = n.toNat := w4.trans (wd_nat _)
  refine (panel_go _ _).2 ⟨T.1, .inr (.inr ⟨rfl, rfl, ⟨rfl, rfl⟩, T.2, ?_⟩)⟩
  cases o with
  | commit =>
    refine .inl ⟨w3, (wd_nat _).symm, (wd_nat _).symm, ?_⟩
    show (bookInterp H Q).sg t.payee.nat y.nat _ 0 = 1
    rw [w4]
    exact of_sg ⟨sg, path, ok⟩
  | fail =>
    refine .inr ⟨w3, ?_⟩
    show (bookInterp H Q).sg t.payer.nat y.nat _ 0 = 1
    rw [w4]
    exact of_sg ⟨sg, path, ok⟩

/-- **A commit that has its certificate and the payee's signature is taken**, whatever the ledger and the leg: there is a message on which the program accepts it. -/
theorem a_certificate_is_taken {t : Terms} {v : Word} {y : Dg} (c : PanelCert H Q t.root t.step v .commit) (by_ : SignedBy H Q t.payee y) :
    ∃ msg : List Dg, accepts (bookInterp H Q) panelCode (tapeOf (t.words.map Dg.nat)) 0 (tapeOf [(wd 1#64).nat, (wd 2#64).nat, y.nat]) (tapeOf [(0#64 : Word).toNat, (0#64 : Word).toNat])
      (tapeOf [t.lamports.toNat, t.amount.toNat]) y.nat [msg.map Dg.nat] = true := by
  exact certified_release c by_

#assert_std_axioms panel_put_keeps_other panel_go panel_takes ran_takes panel_leg_of_closed_batch rootAt_inj PanelCert.places tooth_l_minus_one_arbiters_rejected one_seal_a_view repeated_key_seals_preimage tooth_duplicate_seat_index_rejected
  tooth_two_outcomes_in_a_view inbook_panel_cert_implies_panel_agrees fail_authorization Refund.honored_of_reservation Refund.decode tooth_refund_substitution
  rogue_prover_cannot_forge_atomic_commit_without_l_arbiters certified_release a_certificate_is_taken

end PanZk.Zkvm.SolanaSquared.Book.CrossRoot
