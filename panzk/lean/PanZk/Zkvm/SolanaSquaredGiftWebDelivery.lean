-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredDirectoryWebGifts
import PanZk.Zkvm.SolanaSquaredGiftDeliveryNote
import PanZk.Zkvm.SolanaSquaredBook.Places
import PanZk.Zkvm.DirectoryWebAttestedChild.JsonConsumer

/-! For consecutive directory states, connect an approval's actual web call
to the three-key payment which spends at that slot. The two authentication
paths suffice. No opening of the rest of the board is needed. The closing
then leaves exactly the matching credit claim for the notes verifier. -/
namespace PanZk.Zkvm.SolanaSquared.GiftDelivery

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine PanZk.Zkvm.SemBookWP
open Book GiftBoard
open Closing (closingBook)
open PanZk.Zkvm.SemVmLinks (Trace)
open PanZk.Zkvm.SemVmState (StateAbi)
open PanZk.Zkvm.TransparentMachine (Child)
open DirectoryFrame (rowComp rowQueries headerBlock compression_of_rows)
open GiftLeg (accountAt placeAt termsAt payeeAt claimAt authorityAt approvalPolicy noteAt shieldSalt)
open DirectoryReceiver (Descriptor Collision Accepted)
open DirectoryEditChild (keccakP12Perm dgBytes)
open DirectoryWebAttested (endpoint challengeDigest hexBytes)
open DirectoryWebChild (originAt handleAt)
open PanZk.WitnessedCall (readResponse readJson)
open PanZk.WitnessedCall.Text (streamBytes)
open DirectoryWebChild (directoryWebChildBook WebEntryFacts ProfileResponse pinnedPolicy kperm_len)
open PanZk.Zkvm.TransparentDuplex (realSponge)
set_option autoImplicit false

variable {H : Comp} {Q : Asked} {P : Permutation} {am pm wm : Heap} {k : Payment}

/-- Opening the approval's returned commitment forces the next root
and configuration. The two actual paths at this index therefore open
the same leaf. A refund opens a different stage even after expiry. -/
theorem PaymentRun.after_approval {C : SRec → Prop} {pre cfg ret root held pin before config out post balance}
    (nb : ¬ Book.Broken H Q)
    (a : GiftLeg.Run H Q P C am .approve pre cfg ret (accountAt am cfg) (placeAt am)
      (.approve (termsAt am) (payeeAt am)) (headerBlock am 0#64 3) root held)
    (p : PaymentRun H Q P pm pin k before config out post balance)
    (next : before = recAt am (am ret).1)
    (slot : slotOf H (termsAt pm).id = slotOf H (termsAt am).id) :
    config = cfg ∧ k = .graduate ∧ termsAt pm = termsAt am ∧ payeeAt pm = payeeAt am := by
  have frame := DirectoryFrame.unique nb p.asked.frame a.asked'.frame
    (p.before.symm.trans (next.trans a.after))
  have blocksEq := chain_eq nb p.asked.parts a.asked'.parts
    (block_inj nb p.asked.leaf a.asked'.leaf (congrArg DirectoryFrame.Frame.directory frame)).2
  have board : (accountAt pm config).root = root :=
    congrArg (fun l : List Dg => l.getD 6 Dg.zero) blocksEq
  refine ⟨congrArg DirectoryFrame.Frame.config frame, ?_⟩
  obtain ⟨s, ls, _, left⟩ := a.path
  obtain ⟨t, lt, found, _⟩ := p.path
  rw [slot, board] at found
  have eq := path_unique nb (lt.trans ls.symm) found left
  cases k with
  | graduate =>
    have agree := stage_inj nb (t := termsAt pm) (s := .approved (payeeAt pm))
      (u := termsAt am) (r := .approved (payeeAt am)) ⟨p.blocks, p.found⟩ ⟨a.blocks, a.left⟩ eq
    exact ⟨rfl, agree.1, Stage.approved.inj agree.2⟩
  | refund =>
    have agree := stage_inj nb (t := termsAt pm) (s := .open_)
      (u := termsAt am) (r := .approved (payeeAt am)) ⟨p.blocks, p.found⟩ ⟨a.blocks, a.left⟩ eq
    cases agree.2

/-- The web profile, original approved leaf and note in the payment
are tied together by checked executions. The transaction must name the
pinned helper between the directory and the notes account. -/
theorem approved_payment {sp : SpongeRel} {dom : UInt8}
    (real : ∀ io, sp io → realSponge 12 dom io)
    (nb : ¬ Book.Broken (rowComp dom) (rowQueries sp))
    {ar wr pr : SRec} {pin identity salt : Dg} {d : Descriptor}
    (approve : BookSem (GiftLeg.book .approve) am sp ar)
    (entry : ar.region = 9#64) (ok : ar.status = 0#64)
    (enabled : (authorityAt am).web ≠ Dg.zero) (webPin : (authorityAt am).web = d.name)
    (valid : d.forBook directoryWebChildBook = true)
    (meant : (termsAt am).policy = rowComp dom identity salt) (asked : rowQueries sp identity salt)
    (web : BookSem directoryWebChildBook wm sp wr) (reg : wr.region = 0#64) (success : wr.status = 0#64)
    (cfg : dgAt wr.carry 4 = dgAt ar.carry 4)
    (result : recAt wm (wm wr.ret).1 =
      (claimAt am).fact (rowComp dom) keccakP12Perm (termsAt am) (payeeAt am))
    (pay : BookSem (paymentBook pin k) pm sp pr) (paid : pr.status = 0#64)
    (next : dgAt pr.carry 0 = recAt am (am ar.ret).1)
    (key : (placeAt pm).key = (placeAt am).key)
    (slot : slotOf (rowComp dom) (termsAt pm).id = slotOf (rowComp dom) (termsAt am).id) :
    let H := rowComp dom
    let Q := rowQueries sp
    let b := approvalPolicy H am
    let t := termsAt am
    let p := payeeAt am
    k = .graduate ∧ termsAt pm = t ∧ payeeAt pm = p ∧ dgAt pr.carry 4 = dgAt ar.carry 4 ∧
      p.note = noteAt keccakP12Perm am ∧ p.note = noteAt keccakP12Perm pm ∧ k.memo pm = p.memo ∧
      (placeAt pm).tx = tx H (shieldSalt keccakP12Perm p.note (placeAt pm).nonce)
        (placeAt am).key (home H pin (placeAt am).key t.notes) t.notes ∧
      (Collision d am (am 5#64).1 ∨ Accepted d directoryWebChildBook (dgAt ar.carry 4) Dg.zero
        ((claimAt am).fact H keccakP12Perm t p)) ∧
      (∃ v, WebEntryFacts sp H Q wm (dgAt wr.carry 0) (dgAt ar.carry 4) wr.ret v ∧
        v.ident = identity ∧ v.nameKey = (claimAt am).name ∧
        v.stmt = (claimAt am).statement H keccakP12Perm t p ∧
        ProfileResponse sp wm v (pinnedPolicy (b 7) (b 8) (b 9) (b 10) (b 11))) ∧
      ∃ root held, PaymentRun H Q keccakP12Perm pm pin k (dgAt pr.carry 0) (dgAt pr.carry 4)
        pr.ret root held ∧ held = (accountAt pm (dgAt pr.carry 4)).held - t.value := by
  obtain ⟨original, _, _, ⟨_, _, a⟩, accepted⟩ := GiftLeg.approval_run real approve entry ok
  obtain ⟨_, proof, profile⟩ := accepted enabled
  obtain ⟨who, _, verified⟩ := proof d identity salt nb meant asked webPin valid
  obtain ⟨v, facts, _, name, stmt, ident, signed⟩ := profile wm wr nb web reg success cfg result
  obtain ⟨root, held, p⟩ := payment_run (compression_of_rows real) (GiftLeg.permutation_of_rows real)
    (fun l _ => kperm_len l) pay paid
  obtain ⟨same, rfl, terms, payee⟩ := p.after_approval nb a next slot
  refine ⟨rfl, terms, payee, same, original, ?_, ?_, ?_, verified,
    ⟨v, facts, ident.trans who, name, stmt, signed⟩, ⟨root, held, p, ?_⟩⟩
  · rw [← payee]
    exact p.opening
  · rw [← payee]
    rfl
  · rw [p.transaction, ← payee, ← terms, ← key]
    rfl
  · rw [← terms]
    exact p.debit

abbrev profileAbi : StateAbi := ⟨4, 0⟩

/-- Include just the rows needed to open the board twice and check
the profile. The closing accounts separately for its recomputations. -/
def approvalRows (a w d : Trace) : SpongeRel :=
  fun io => a.spongeRel io ∨ w.spongeRel io ∨ d.spongeRel io

/-- Start at all five enabled state entries. Compare the settled roots
of the approval and profile with the payment and the approved statement.
The strict lookup reads the challenge for that statement from the
signed response. Both closing calls use the application's descriptors.
The note and memo come from the discovery record. An independent opening
of the one remaining public claim pays exactly this approval's amount
to its notes account. A checked v5 opening appends that exact approved
note to the frontier and shifts the anchor. Settlement remains separate. -/
theorem approved_credit {a w d h c : Trace} {u : Route} {n : Record} {cp : Companion}
    {i j : Word} {dd hd : List Word} {dc hc : Child} {desc : Descriptor} {identity salt : Dg}
    (at_ : StateTrace (GiftLeg.book .approve) a debitAbi 9)
    (wt : StateTrace directoryWebChildBook w profileAbi 0)
    (dt : StateTrace (paymentBook u.pin k) d debitAbi 0)
    (ht : StateTrace helperBook h helperAbi 0)
    (ct : StateTrace closingBook c closingAbi Closing.entryId)
    (checked : checkPinned u k d h c i j n cp dd hd dc hc = true)
    (nb : ¬ Book.Broken (rowComp 0x1f) (rowQueries (approvalRows a w d)))
    (clean : ¬ Book.Broken (rowComp 0x1f) (asked u d h c cp))
    (enabled : (authorityAt (arena a)).web ≠ Dg.zero)
    (webPin : (authorityAt (arena a)).web = desc.name)
    (valid : desc.forBook directoryWebChildBook = true)
    (meant : (termsAt (arena a)).policy = rowComp 0x1f identity salt)
    (query : rowQueries (approvalRows a w d) identity salt)
    (cfg : dgAt (entry w profileAbi).carry 4 = dgAt (entry a debitAbi).carry 4)
    (result : dgAt (entrySettledRoots.map w.entry) 0 =
      (claimAt (arena a)).fact (rowComp 0x1f) keccakP12Perm (termsAt (arena a)) (payeeAt (arena a)))
    (next : dgAt (entry d debitAbi).carry 0 = dgAt (entrySettledRoots.map a.entry) 0)
    (directory : (placeAt (arena a)).key = u.directory) (network : (placeAt (arena a)).inst = u.inst)
    (slot : slotOf (rowComp 0x1f) (termsAt (arena d)).id =
      slotOf (rowComp 0x1f) (termsAt (arena a)).id) :
    let H := rowComp 0x1f
    let sp := approvalRows a w d
    let am := arena a
    let pm := arena d
    let wm := arena w
    let policy := approvalPolicy H am
    let t := termsAt am
    let p := payeeAt am
    let config := dgAt (entry a debitAbi).carry 4
    let wr := entry w profileAbi
    k = .graduate ∧ n.cm = p.note ∧ n.memo = p.memo ∧ n.cm = noteAt keccakP12Perm am ∧
      n.cm = helperNote (keccakPerm 12) (arena h) ∧ (arena h 5#64).2 = t.value ∧
      (Collision desc am (am 5#64).1 ∨ Accepted desc directoryWebChildBook config Dg.zero
        ((claimAt am).fact H keccakP12Perm t p)) ∧
      (∃ v, WebEntryFacts sp H (rowQueries sp) wm (dgAt wr.carry 0) config wr.ret v ∧
        v.ident = identity ∧ v.nameKey = (claimAt am).name ∧
        v.stmt = (claimAt am).statement H keccakP12Perm t p ∧
        ProfileResponse sp wm v (pinnedPolicy (policy 7) (policy 8) (policy 9) (policy 10) (policy 11)) ∧
        ((readResponse (streamBytes wm (v.x 69 + v.loc 1) 0 (v.loc 2).toNat)).bind fun resp =>
          (readJson resp.body).bind fun doc =>
            doc.at? [.key (endpoint (originAt wm v) (handleAt wm v)).field]) =
          some (.str (hexBytes (dgBytes
            (challengeDigest ((claimAt am).statement H keccakP12Perm t p)))))) ∧
      provenAt c i dc ∧ provenAt c j hc ∧
      publicOut c closingAbi =
        (⟨chain H [chain H (credit u pm cp)], Dg.zero, Dg.zero, 1#64⟩ : Ac).words ∧
      (∀ (key : NotesKey) (m : Heap), checkAppend (keccakPerm 12) key m n cp = true →
        Appended H (keccakPerm 12) u pm m key n cp ∧
        pushed (keccakPerm 12) m p.note =
          ((m 18).1 + 1, (Pool5Leg.frontierSpec (keccakPerm 12) m 166 ((m 18).1 + 1)).1) ∧
        credit u pm cp = legOf (placeAt pm).tx t.notes (afterNote (keccakPerm 12) m) t.value 0 0
          (beforeNote (keccakPerm 12) m) (key.digest (keccakPerm 12))
          (placeAt am).inst cp.nonce (placeAt pm).slot) ∧
      ∀ (tid peer com before key inst : Dg) (value asset other nonce time : Word),
        let leg := legOf tid peer com value asset other before key inst nonce time
        ChainIn H (asked u d h c cp) Dg.zero leg →
        ChainIn H (asked u d h c cp) Dg.zero [chain H leg] →
        chain H [chain H leg] = dgAt (publicOut c closingAbi) 1 →
        tid = tx H (shieldSalt keccakP12Perm p.note (placeAt pm).nonce)
          (placeAt am).key (home H u.pin (placeAt am).key t.notes) t.notes ∧
        peer = t.notes ∧ com = cp.post ∧ value = t.value ∧ 0 < value.toNat ∧
        asset = 0#64 ∧ other = 0#64 ∧ before = cp.pre ∧ key = cp.key ∧
        inst = (placeAt am).inst ∧ nonce = cp.nonce ∧ time = (placeAt pm).slot := by
  have real : ∀ io, approvalRows a w d io → realSponge 12 0x1f io := by
    rintro io (r | r | r)
    · exact at_.sponge io r
    · exact wt.sponge io r
    · exact dt.sponge io r
  obtain ⟨approve, reg, ok, settled, _⟩ :=
    at_.opened (sp := approvalRows a w d) (fun _ r => .inl r)
  obtain ⟨web, start, success, out, _⟩ :=
    wt.opened (sp := approvalRows a w d) (fun _ r => .inr (.inl r))
  obtain ⟨pay, _, paid, _, _⟩ :=
    dt.opened (sp := approvalRows a w d) (fun _ r => .inr (.inr r))
  obtain ⟨_, _, _, _, shown⟩ := ct.opened (sp := c.spongeRel) (fun _ r => r)
  obtain ⟨joined, first, second⟩ := checkPinned_sound dt ht ct checked
  obtain ⟨kind, terms, payee, _, original, _, memo, transaction, verified, signed, _⟩ :=
    approved_payment real nb approve reg ok enabled webPin valid meant query web start success
      cfg (out.symm.trans result) pay paid (next.trans settled)
      (joined.same.directory.trans directory.symm) slot
  obtain ⟨v, facts, ident, name, stmt, response⟩ := signed
  have lookup := (facts.strict_lookup (compression_of_rows real)
    (GiftLeg.permutation_of_rows real)).resolve_left nb
  rw [stmt] at lookup
  have note := joined.same.note
  rw [kind] at note
  have same := note.trans (congrArg Payee.note payee)
  have rest := joined.closing.outs
  rw [joined.empty.1, joined.empty.2, joined.single] at rest
  refine ⟨kind, same, joined.same.memo.trans memo, same.trans original, joined.same.companion,
    joined.same.amount.trans (congrArg Terms.value terms), verified,
    ⟨v, facts, ident, name, stmt, response, lookup⟩, first, second,
    shown.trans rest, ?_, fun tid peer com before key inst value asset other nonce time q l e => ?_⟩
  · intro key m validNote
    have app := joined.append validNote
    refine ⟨app, ?_, ?_⟩
    · rw [← same, app.opening]
      exact app.addition
    · rw [app.leg, ← joined.same.notes, terms, network]
  rw [shown] at e
  obtain ⟨txid, dest, after, amount, pos, zero, empty, pre, vk, net, count, atSlot, _⟩ :=
    joined.credit clean q l e
  exact ⟨txid.trans transaction, dest.trans (joined.same.notes.symm.trans (congrArg Terms.notes terms)),
    after, amount.trans (congrArg Terms.value terms), pos, zero, empty, pre, vk,
    net.trans network.symm, count, atSlot⟩

#assert_std_axioms PaymentRun.after_approval approved_payment approved_credit

end PanZk.Zkvm.SolanaSquared.GiftDelivery
