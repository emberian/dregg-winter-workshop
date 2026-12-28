-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredGiftLegSound
import PanZk.Zkvm.SolanaSquaredBook.Pays

/-! # Who can receive a gift after approval

A board may change any number of times between approval and settlement.
Once a leaf is approved, only graduation to that same payee can touch its
place. A payment transaction fixes both keys in order and has no exits.
The gift leg states its own debit in the first 17 words. Establishing
the other leg's credit requires the companion claim.
At expiry the board and payment rules permit a claimant with the opening
to proceed without a release seed. This establishes eligibility, independent
of inclusion, availability of the record, and the pool's own admission rules.
-/

namespace PanZk.Zkvm.SolanaSquared

open Book GiftBoard Fold
open PanZk.Zkvm.SemVmState (spineWord)
open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine PanZk.Zkvm.SemBookWP
set_option autoImplicit false
variable {H : Comp} {Q : Asked}

namespace GiftBoard

private theorem follows_approval (nb : ¬ Book.Broken H Q) {t : Terms} {p : Payee}
    (q : Asks H Q t (approvedBlocks H t p)) {f : Nat → Dg} {held next : Word}
    {a : Act} (one : Taken H Q f held next a)
    (found : f (slotOf H a.terms.id) = (Stage.approved p).leaf H t) :
    a = .graduate t p := by
  have eq := one.found.symm.trans found
  have len := congrArg List.length (chain_eq nb one.before q.leaf eq)
  cases a with
  | graduate u v =>
    have he := stage_inj nb (t := u) (s := .approved v) (u := t) (r := .approved p)
      ⟨one.terms, one.before⟩ q eq
    rw [he.1, Stage.approved.inj he.2]
  | _ => simp [Act.before, openBlocks, approvedBlocks] at len

/-- An approval survives unrelated acts. The only possible act at the
same position, even after expiry, is graduation for that same payee. -/
theorem Acts.after_approval (nb : ¬ Book.Broken H Q) {t : Terms} {p : Payee}
    {f g : Nat → Dg} {held last : Word} {l : List Act} (h : Acts H Q f held l g last)
    (e : f (slotOf H t.id) = (Stage.approved p).leaf H t)
    (q : Asks H Q t (approvedBlocks H t p)) :
    (g (slotOf H t.id) = (Stage.approved p).leaf H t ∧ ∀ a ∈ l, slotOf H a.terms.id ≠ slotOf H t.id) ∨
    (g (slotOf H t.id) = closedLeaf H t ∧
      l.filter (fun a => decide (slotOf H a.terms.id = slotOf H t.id)) = [.graduate t p]) := by
  induction h with
  | nil => exact .inl ⟨e, fun _ m => absurd m List.not_mem_nil⟩
  | @cons f g held held' last a l one rest ih =>
    by_cases same : slotOf H a.terms.id = slotOf H t.id
    · have ha := follows_approval nb q one ((congrArg f same).trans e)
      subst a
      have closed := rest.closed nb (i := slotOf H t.id) (t := t) (ite_eq_left rfl) one.after
      refine .inr ⟨closed.1, ?_⟩
      rw [List.filter_cons_of_pos (by simp [Act.terms])]
      have empty : l.filter (fun a => decide (slotOf H a.terms.id = slotOf H t.id)) = [] :=
        List.filter_eq_nil_iff.mpr fun a m => by simp [closed.2 a m]
      rw [empty]
    · rcases ih ((ite_eq_right (Ne.symm same)).trans e) with ⟨still, others⟩ | ⟨closed, only⟩
      · exact .inl ⟨still, fun b m => (List.mem_cons.1 m).elim (fun h => h ▸ same) (others b)⟩
      · exact .inr ⟨closed, by rw [List.filter_cons_of_neg (by simp [same]), only]⟩

end GiftBoard

namespace GiftLeg

/-- Link the program's digest to the salt, exit and account decomposition used by the step book. -/
theorem TwoLegsIn.opens (nb : ¬ Book.Broken H Q) {salt one two s : Dg}
    (q : TwoLegsIn H Q salt one two) {xs : List Crossing} {ks : List Dg}
    (eq : twoLegs H salt one two = chain H (H s (owed H xs) :: ks))
    (qs : Q s (owed H xs)) (qo : OwedIn H Q xs)
    (qk : ChainIn H Q Dg.zero (H s (owed H xs) :: ks)) :
    s = salt ∧ xs = [] ∧ ks = [one, two] := by
  have asks : ChainIn H Q Dg.zero [H salt Dg.zero, one, two] :=
    ⟨q.2.1, q.2.2.1, q.2.2.2, trivial⟩
  obtain ⟨first, keys⟩ := List.cons.inj (chain_eq nb qk asks eq.symm)
  obtain ⟨salt_eq, exits⟩ := block_inj nb qs q.1 first
  exact ⟨salt_eq, owed_inj nb qo (m := []) trivial exits, keys⟩

/-- A gift payment and a step-book opening of its transaction have to
agree on the salt, all the account keys, and the empty list of exits. -/
theorem Pays.transaction (nb : ¬ Book.Broken H Q) {P : Permutation} {at_ : Place} {t : Terms}
    {note s : Dg} (paid : Pays H Q P at_ t note) {xs : List Crossing} {ks : List Dg}
    (eq : at_.tx = chain H (H s (owed H xs) :: ks))
    (qs : Q s (owed H xs)) (qo : OwedIn H Q xs)
    (qk : ChainIn H Q Dg.zero (H s (owed H xs) :: ks)) :
    s = shieldSalt P note at_.nonce ∧ xs = [] ∧ ks = [at_.key, t.notes] :=
  paid.2.2.opens nb (paid.2.1.symm.trans eq) qs qo qk

/-- At the term an approved claimant's note can close an unchanged leaf.
The callers provide the hash queries for closing the leaf and naming the
two accounts. No sender, seed or release seat appears in these premises. -/
theorem timeout {P : Permutation} {at_ : Place} {auth config : Dg}
    {t : Terms} {p : Payee} {f : Nat → Dg} {held : Word}
    (found : f (slotOf H t.id) = (Stage.approved p).leaf H t)
    (asked : Asks H Q t (approvedBlocks H t p)) (closing : ChainIn H Q Dg.zero (closedBlocks H t))
    (funds : t.value.toNat ≤ held.toNat) (late : t.expires.toNat ≤ at_.slot.toNat)
    (note : IsOf P p.note t.value) (tx : at_.tx = twoLegs H (shieldSalt P p.note at_.nonce) at_.key t.notes)
    (q : TwoLegsIn H Q (shieldSalt P p.note at_.nonce) at_.key t.notes) :
    Taken H Q f held (held - t.value) (.graduate t p) ∧
      ∀ C mem, Shows H Q P C mem at_ auth config (.graduate t p) :=
  ⟨⟨found, asked.leaf, closing, asked.terms, funds, rfl⟩, fun _ _ => ⟨.inr late, note, tx, q⟩⟩

/-- The digest the step book sees in words 3 through 6 of this leg. -/
def returnedTx (mem : Heap) (ret : Word) : Dg :=
  dgAt ((List.range 17).map (spineWord mem (mem ret).2)) 3

/-- Both debit entries check a note of the exact amount. The debit is
in output word one. Every step opening of the returned transaction names
the same salt and ordered account keys, with no exits. -/
theorem payment_run {sp : SpongeRel} {P : Permutation} (hs : IsComp H Q sp)
    (hp : Book.IsPerm P sp) (len : ∀ l, l.length = 25 → (P l).length = 25)
    {k : Kind} (pay : k = .graduate ∨ k = .refund) {mem : Heap} {r : SRec}
    (run : BookSem (book k) mem sp r) (entry : r.region = BitVec.ofNat 64 (entryId k))
    (ok : r.status = 0#64) :
    let place := placeAt mem
    let t := termsAt mem
    let note := targetAt mem k
    Pays H Q P place t note ∧ IsOf P note t.value ∧
      TwoLegsIn H Q (shieldSalt P note place.nonce) place.key t.notes ∧
      note = noteAt P mem ∧ place.tx = returnedTx mem r.ret ∧ Book.Pays H Q (returnedTx mem r.ret) [] ∧
      spineWord mem (mem r.ret).2 1 = 0#64 - t.value ∧
      (∃ root held, Run H Q P (BookSem (book k) mem sp) mem k (dgAt r.carry 0) (dgAt r.carry 4)
          r.ret (accountAt mem (dgAt r.carry 4)) place (actAt mem k) (DirectoryFrame.headerBlock mem 0#64 3)
          root held ∧ held = (accountAt mem (dgAt r.carry 4)).held - t.value) ∧
      ∀ s xs ks, ¬ Book.Broken H Q → returnedTx mem r.ret = chain H (H s (owed H xs) :: ks) →
        Q s (owed H xs) → OwedIn H Q xs → ChainIn H Q Dg.zero (H s (owed H xs) :: ks) →
        s = shieldSalt P note place.nonce ∧ xs = [] ∧ ks = [place.key, t.notes] := by
  obtain ⟨original, root, held, h⟩ := book_run hs hp len k mem r run entry ok
  let place := placeAt mem
  let t := termsAt mem
  let note := targetAt mem k
  have tx : place.tx = returnedTx mem r.ret := by
    unfold returnedTx
    rw [h.outs]
    rfl
  have gain : spineWord mem (mem r.ret).2 1 = (actAt mem k).gain :=
    congrArg (fun ws : List Word => ws.getD 1 0#64) h.outs
  have fromAct : Pays H Q P place t note ∧ held = (accountAt mem (dgAt r.carry 4)).held - t.value ∧
      spineWord mem (mem r.ret).2 1 = 0#64 - t.value := by
    rcases pay with rfl | rfl <;> exact ⟨h.shows.2, h.moves.2, gain⟩
  obtain ⟨paid, balance, debit⟩ := fromAct
  have q := paid.2.2
  refine ⟨paid, paid.1, q, original, tx, ?_, debit, ⟨root, held, h, balance⟩, ?_⟩
  · exact ⟨shieldSalt P note place.nonce, [place.key, t.notes], tx.symm.trans paid.2.1,
      ⟨q.2.1, q.2.2.1, q.2.2.2, trivial⟩, q.1, trivial⟩
  · intro s xs ks nb eq qs qo qk
    exact paid.transaction nb (tx.trans eq) qs qo qk

/-- A later transaction can use the note already checked by the approval.
The board opening and the actual transaction queries are supplied for
the later slot. No new assumption on the recipient's note is needed. -/
theorem timeout_after_approval {sp : SpongeRel} {P : Permutation} (hs : IsComp H Q sp)
    (hp : Book.IsPerm P sp) (len : ∀ l, l.length = 25 → (P l).length = 25)
    {mem : Heap} {r : SRec} (run : BookSem (book .approve) mem sp r)
    (entry : r.region = 9#64) (ok : r.status = 0#64) {at_ : Place} {f : Nat → Dg} {held : Word}
    (found : f (slotOf H (termsAt mem).id) = (Stage.approved (payeeAt mem)).leaf H (termsAt mem))
    (closing : ChainIn H Q Dg.zero (closedBlocks H (termsAt mem)))
    (funds : (termsAt mem).value.toNat ≤ held.toNat) (late : (termsAt mem).expires.toNat ≤ at_.slot.toNat)
    (tx : at_.tx = chain H [H (shieldSalt P (payeeAt mem).note at_.nonce) Dg.zero, at_.key, (termsAt mem).notes])
    (qs : Q (shieldSalt P (payeeAt mem).note at_.nonce) Dg.zero)
    (qk : ChainIn H Q Dg.zero [H (shieldSalt P (payeeAt mem).note at_.nonce) Dg.zero, at_.key, (termsAt mem).notes]) :
    Taken H Q f held (held - (termsAt mem).value) (.graduate (termsAt mem) (payeeAt mem)) ∧
      ∀ C wm, Shows H Q P C wm at_ (DirectoryFrame.headerBlock mem 0#64 3) (dgAt r.carry 4)
        (.graduate (termsAt mem) (payeeAt mem)) := by
  obtain ⟨_, _, _, h⟩ := book_run hs hp len .approve mem r run entry ok
  exact timeout found ⟨h.blocks, h.left⟩ closing funds late h.shows.2.1 tx
    ⟨qs, qk.1, qk.2.1, qk.2.2.1⟩

/-- Even a single exit contradicts the actual returned payment. -/
#tooth gift_exit_refused : ∀ {H Q sp P k mem r x xs},
    IsComp H Q sp → Book.IsPerm P sp → (∀ l, l.length = 25 → (P l).length = 25) →
    (k = Kind.graduate ∨ k = Kind.refund) → BookSem (book k) mem sp r →
    r.region = BitVec.ofNat 64 (entryId k) → ¬ Book.Broken H Q →
    Book.Pays H Q (returnedTx mem r.ret) (x :: xs) → r.status ≠ 0#64 := by
  intro H Q sp P k mem r x xs hs hp len pay run entry nb extra ok
  obtain ⟨_, _, _, _, _, empty, _⟩ := payment_run hs hp len pay run entry ok
  exact List.cons_ne_nil _ _ (Book.names_one nb extra empty)

#assert_std_axioms gift_exit_refused timeout_after_approval Acts.after_approval TwoLegsIn.opens Pays.transaction timeout payment_run

end GiftLeg
end PanZk.Zkvm.SolanaSquared
