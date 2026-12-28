-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.DirectoryEditChild
import PanZk.Zkvm.DirectoryWebAttestedChild.Program
import PanZk.Zkvm.SolanaSquaredDirectoryBookSound
import PanZk.Zkvm.SolanaSquaredDirectoryReceiver

/-! # The two checked statements in a web edit

An account run checks the edit proof on the transaction and the full edit
fact. Every matching execution of the edit child fixes the last block of
that fact. In mode 3 it is nonzero, so the account also checked the web
receiver on exactly the name, registration statement and identity.

Proof acceptance and opening a VM execution are separate conclusions.
No extraction hypothesis is built into the verifier or the account. -/
namespace PanZk.Zkvm.SolanaSquared.DirectoryWebEdit

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine PanZk.Zkvm.SemVmState
open PanZk.Zkvm.SemBookWP PanZk.Zkvm.SolanaSquared.Book PanZk.Zkvm.SolanaSquared.Fold
open PanZk.Zkvm.SolanaSquared.DirectoryFrame
open PanZk.Zkvm.SolanaSquared.DirectoryEditChild
open PanZk.Zkvm.SolanaSquared.DirectoryReceiver (Descriptor Collision Accepted accepted)
open PanZk.Zkvm.SolanaSquared.DirectoryWebChild (directoryWebChildBook)
open PanZk.Zkvm.ObliviousDirectoryAccount.Edit (circuit)
open PanZk.Zkvm.TransparentDuplex (realSponge)

set_option autoImplicit false

structure Request where
  authority : Dg
  editPin : Dg
  gatePin : Dg
  studioPin : Dg
  base : Word
  bound : Dg
  post : Dg
  a : Dg
  b : Dg
  meta0 : Dg
  meta1 : Dg
  w : Nat → Word
  due : Dg

def Request.blocks (t : Request) : List Dg :=
  editBlocks circuit t.a t.b t.meta0 t.meta1 t.w ++ [t.due]

def Request.settled (t : Request) (H : Comp) : Dg := H t.post (chain H t.blocks)

/-- Start just past the policy circuit's packed observation words. -/
def trailer (mem : Heap) : Nat → Dg :=
  headerBlock mem (w64 (26 + (PanZk.Zkvm.ObliviousDirectoryAccount.Edit.policyCircuit.numWords + 1) / 2))

structure Checked (H : Comp) (Q : Asked) (mem : Heap) (sp : SpongeRel) (cfg : Dg) (t : Request) : Prop where
  cfgVal : cfg = chain H [t.authority, t.editPin, t.gatePin, t.studioPin]
  cfgAsk : ChainIn H Q Dg.zero [t.authority, t.editPin, t.gatePin, t.studioPin]
  factAsk : ChainIn H Q Dg.zero t.blocks
  setAsk : Q t.post (chain H t.blocks)
  pin : t.editPin ≠ Dg.zero
  baseAt : t.base = (mem 5#64).1
  dueAt : t.due = trailer mem 0
  pos : 0 < t.base.toNat
  edit : Answers (BookSem webEditBook mem sp) mem t.base t.editPin cfg t.bound (t.settled H)
  web : t.due ≠ Dg.zero → WebAnswer H Q (BookSem webEditBook mem sp) mem t.authority cfg t.due (trailer mem)

variable {H : Comp} {Q : Asked} {mem : Heap} {sp : SpongeRel} {cfg : Dg} {t : Request}

theorem checked (hs : IsComp H Q sp) {r : SRec} (run : BookSem webEditBook mem sp r)
    (entry : r.region = 9#64) (ok : r.status = 0#64) :
    ∃ t, Checked H Q mem sp (dgAt r.carry 4) t ∧ t.post = recAt mem (mem r.ret).1 ∧
      ∃ inst tx key nonce, t.bound = chainFrom H (dgAt r.carry 0)
        [inst, tx, key, ⟨nonce, t.w 2, Kind.edit.code, 0#64⟩] := by
  obtain ⟨tx, key, inst, authority, editPin, gatePin, studioPin, nonce, slot, preF, postF,
    w, a, b, m0, m1, fact, base, extra, ec, qc, _, _, _, _, _, _, _, out, _, _, _, _, _, slotEq,
    _, _, _, _, tr, ef, qf, qs, _, pin, baseAt, pos, ans⟩ := webEdit_run hs mem r run entry ok
  change extra = [trailer mem 0] ∧ (trailer mem 0 ≠ Dg.zero →
    WebAnswer H Q (BookSem webEditBook mem sp) mem authority (dgAt r.carry 4)
      (trailer mem 0) (trailer mem)) at tr
  obtain ⟨rfl, debt⟩ := tr
  subst fact
  subst slot
  let bound := chainFrom H (dgAt r.carry 0) [inst, tx, key, ⟨nonce, w 2, Kind.edit.code, 0#64⟩]
  exact ⟨⟨authority, editPin, gatePin, studioPin, base, bound, postF.commit H, a, b, m0, m1, w, trailer mem 0⟩,
    ⟨ec, qc, qf, qs, pin, baseAt, rfl, pos, ans, debt⟩, out.symm, inst, tx, key, nonce, rfl⟩

theorem Checked.edit_proof {dom : UInt8} (h : Checked H Q mem sp cfg t)
    (real : ∀ io, sp io → realSponge 12 dom io) {d : Descriptor} (pin : t.editPin = d.name) (ok : d.forBook webEditChildBook = true) :
    Collision d mem (mem 5#64).1 ∨ Accepted d webEditChildBook cfg t.bound (t.settled H) := by
  have ans := h.edit
  rw [pin, h.baseAt] at ans
  exact accepted webEdit_is_machine (ans.on_machine real) ok

theorem Checked.web_proof {dom : UInt8} (h : Checked H Q mem sp cfg t)
    (real : ∀ io, sp io → realSponge 12 dom io) (nb : ¬ Book.Broken H Q) (due : t.due ≠ Dg.zero) {b : Nat → Dg}
    (opening : WebOpening H Q t.authority b) {d : Descriptor}
    (pin : b 12 = d.name) (ok : d.forBook directoryWebChildBook = true) :
    0 < (mem 5#64).2.toNat ∧
      (Collision d mem (mem 5#64).2 ∨ Accepted d directoryWebChildBook cfg Dg.zero t.due) := by
  obtain ⟨opn, pos, ans⟩ := h.web due
  have eq := WebOpening.pinned nb opn opening
  simp only [List.cons.injEq, and_true] at eq
  rw [eq.2.2.2.2.2, pin] at ans
  exact ⟨pos, accepted webEdit_is_machine (ans.on_machine real) ok⟩

/-- A nonzero debt in the original input activates the second call. The
descriptor and policy against which the call is checked can be specified
independently of the run. Both addresses are reads from the original heap. -/
theorem checked_receiver {dom : UInt8} (real : ∀ io, sp io → realSponge 12 dom io)
    {r : SRec} (run : BookSem webEditBook mem sp r)
    (entry : r.region = 9#64) (ok : r.status = 0#64) (active : trailer mem 0 ≠ Dg.zero) :
    let H := rowComp dom
    let Q := rowQueries sp
    ∃ t, Checked H Q mem sp (dgAt r.carry 4) t ∧
      t.post = recAt mem (mem r.ret).1 ∧
      WebOpening H Q t.authority (trailer mem) ∧
      WebAnswer H Q (BookSem webEditBook mem sp) mem t.authority
        (dgAt r.carry 4) (trailer mem 0) (trailer mem) ∧
      ∀ (d : Descriptor) (b : Nat → Dg), ¬ Book.Broken H Q →
        WebOpening H Q t.authority b → b 12 = d.name → d.forBook directoryWebChildBook = true →
        Collision d mem (mem 5#64).2 ∨
          Accepted d directoryWebChildBook (dgAt r.carry 4) Dg.zero (trailer mem 0) := by
  obtain ⟨t, h, out, _⟩ := checked (compression_of_rows real) run entry ok
  have ne : t.due ≠ Dg.zero := fun z => active (h.dueAt.symm.trans z)
  have answer := h.web ne
  rw [h.dueAt] at answer
  refine ⟨t, h, out, answer.1, answer, ?_⟩
  intro d b nb opening pin valid
  rw [← h.dueAt]
  exact (h.web_proof real nb ne opening pin valid).2

/-- An opening of the exact edit statement checked by the account. -/
structure OpenEdit (H : Comp) (Q : Asked) (cfg : Dg) (t : Request) (arena : Heap)
    (ret : Word) (x : EditChildWitness) : Prop where
  proof : EditProofFor true H Q keccakP12Perm arena t.bound cfg ret x
  post : x.post = t.post
  op : x.w 0 = t.w 0
  debt : x.webDue = t.due
  authority : chain H [chain H [commitD50 H x.toprfKey, commitD50 H x.home,
    x.leaseCfg.treasury, ⟨x.leaseCfg.leasePrice, x.leaseCfg.maxTerm, x.leaseCfg.graceSlots, 0#64⟩,
    x.roster.commit H, x.webC], x.credShape] = t.authority

theorem Checked.open_edit (h : Checked H Q mem sp cfg t) (nb : ¬ Book.Broken H Q)
    (hs : IsComp H Q sp) (hp : Book.IsPerm keccakP12Perm sp)
    {arena : Heap} {r : SRec} (run : BookSem webEditChildBook arena sp r)
    (entry : r.region = 0#64) (ok : r.status = 0#64)
    (bound : dgAt r.carry 0 = t.bound) (config : dgAt r.carry 4 = cfg)
    (out : recAt arena (arena r.ret).1 = t.settled H) :
    ∃ x, OpenEdit H Q cfg t arena r.ret x := by
  obtain ⟨x, p⟩ := editChild_run true hs hp arena r run entry ok
  rw [bound, config] at p
  have auth := (List.cons.inj (chain_eq nb p.cfgChain h.cfgAsk (p.cfgVal.symm.trans h.cfgVal))).1
  obtain ⟨blocks, ask, result⟩ := p.factBlocks
  have same := block_inj nb ask h.setAsk (result.symm.trans out)
  have facts := chain_eq nb blocks h.factAsk same.2
  exact ⟨x, p, same.1, congrArg (fun l : List Dg => (l.getD 5 Dg.zero).a) facts,
    congrArg (fun l : List Dg => l.getD 10 Dg.zero) facts, auth⟩

variable {arena : Heap} {ret : Word} {x : EditChildWitness}

def IsWeb (t : Request) (x : EditChildWitness) : Prop :=
  (t.w 0 = 0#64 ∨ t.w 0 = 1#64 ∨ t.w 0 = 2#64) ∧ x.act.mode = 3#64

def registration (x : EditChildWitness) : D50 :=
  hashRegister keccakP12Perm x.home x.toprfKey x.act.nameKey 3#64 x.act.ownerPin
    x.act.ctDig x.act.blobDig x.act.leaseExp x.act.feeNf

theorem OpenEdit.claim (e : OpenEdit H Q cfg t arena ret x) (web : IsWeb t x) :
    t.due ≠ Dg.zero ∧ x.stmt = registration x ∧
    t.due = chain H (webBlocks H x.act.nameKey x.stmt x.webIdentity) ∧
    ChainIn H Q Dg.zero (webBlocks H x.act.nameKey x.stmt x.webIdentity) ∧
    Asked50 Q x.act.nameKey ∧ Asked50 Q x.stmt := by
  obtain ⟨op, mode⟩ := web
  rw [← e.op] at op
  have active : webRegistration true (x.w 0) x.act.mode = true := by
    rw [mode]
    rcases op with h | h | h <;> rw [h] <;> decide
  have stmt := e.proof.treesOk.stmtAndEdit.2.2.1 op
  rw [mode, e.proof.sf0Top] at stmt
  have claim := e.proof.webDebt.webClaim active
  rw [e.debt] at claim
  exact ⟨claim.1, stmt, claim.2⟩

/-- The same policy block appears inside the edit child's directory authority
and inside the account opening used to select the web verifier. -/
theorem OpenEdit.policy (e : OpenEdit H Q cfg t arena ret x) (nb : ¬ Book.Broken H Q)
    {b : Nat → Dg} (opening : WebOpening H Q t.authority b) :
    x.webC = chain H [b 7, b 8, b 9, b 10, b 11, b 12] := by
  obtain ⟨auth, authAsk, dirAsk, _, _⟩ := opening
  have dir := (List.cons.inj (chain_eq nb e.proof.authChain authAsk (e.authority.trans auth))).1
  have fields := chain_eq nb e.proof.dirAuthChain dirAsk dir
  exact congrArg (fun l : List Dg => l.getD 5 Dg.zero) fields

/-- For every other edit, including owner-signed updates of a web record,
the proof contains the original authorization on the original opcode. -/
theorem OpenEdit.ordinary (e : OpenEdit H Q cfg t arena ret x)
    (off : webRegistration true (t.w 0) x.act.mode = false) :
    t.due = Dg.zero ∧ EditAuthOk keccakP12Perm arena x.mlDsaBase x.roster (t.w 0)
      x.act.mode x.toprfKey x.stmt x.act.nameKey x.spubPath x.act.oldOwnerPin := by
  have auth := e.proof.authOk
  rw [e.op] at auth
  simp only [authOp, off, Bool.false_eq_true, ↓reduceIte] at auth
  rw [← e.op] at off
  exact ⟨e.debt.symm.trans (e.proof.webDebt.ordinary off), auth⟩

/-- In the reverse direction, the only way for the matching edit child
to return a nonzero debt is a registration operation in mode three. -/
theorem OpenEdit.isWeb_of_due (e : OpenEdit H Q cfg t arena ret x)
    (due : t.due ≠ Dg.zero) : IsWeb t x := by
  have active : webRegistration true (t.w 0) x.act.mode = true := by
    cases h : webRegistration true (t.w 0) x.act.mode with
    | true => rfl
    | false => exact absurd (e.ordinary h).1 due
  simp only [webRegistration, Bool.and_eq_true, decide_eq_true_eq, true_and] at active
  refine ⟨?_, active.2⟩
  have lt := active.1
  have cases3 : (t.w 0).toNat = 0 ∨ (t.w 0).toNat = 1 ∨ (t.w 0).toNat = 2 := by omega
  exact cases3.imp (fun h => BitVec.eq_of_toNat_eq h)
    (fun h => h.imp (fun h => BitVec.eq_of_toNat_eq h) (fun h => BitVec.eq_of_toNat_eq h))

theorem Checked.registration (h : Checked H Q mem sp cfg t) (e : OpenEdit H Q cfg t arena ret x)
    (web : IsWeb t x) :
    WebAnswer H Q (BookSem webEditBook mem sp) mem t.authority cfg
      (chain H (webBlocks H x.act.nameKey (registration x) x.webIdentity)) (trailer mem) := by
  obtain ⟨ne, stmt, due, _⟩ := e.claim web
  rw [← stmt, ← due]
  exact h.web ne

-- Registration, forced enqueue and drain require web authorization.
-- Update (opcode 3) never loses its ordinary owner signature.
#guard (List.range 5).map (fun i => webRegistration true (w64 i) 3#64) ==
  [true, true, true, false, false]
#guard (List.range 5).all (fun op => (List.range 3).all fun mode =>
  authOp true (w64 op) (w64 mode) == w64 op)
#guard (List.range 5).all (fun op => authOp false (w64 op) 3#64 == w64 op)

#tooth missing_web_receiver_refused : ∀ {H Q mem sp cfg t arena ret x},
    Checked H Q mem sp cfg t → OpenEdit H Q cfg t arena ret x →
    (∀ (b : Nat → Dg) (base : Word), WebOpening H Q t.authority b → 0 < base.toNat →
      ¬ Answers (BookSem webEditBook mem sp) mem base (b 12) cfg Dg.zero t.due) →
    ¬ IsWeb t x := by
  intro H Q mem sp cfg t arena ret x h e missing web
  obtain ⟨policy, pos, answer⟩ := h.web (e.claim web).1
  exact missing (trailer mem) (mem 5#64).2 policy pos answer

#tooth zero_debt_refused : ∀ {H Q cfg t arena ret x}, OpenEdit H Q cfg t arena ret x →
    IsWeb t x → t.due ≠ Dg.zero := by
  intro H Q cfg t arena ret x e web
  exact (e.claim web).1

/-- An answer at some other address cannot satisfy a debt here. -/
#tooth wrong_web_address_refused : ∀ {H Q sp mem r}, IsComp H Q sp →
    BookSem webEditBook mem sp r → r.region = 9#64 → trailer mem 0 ≠ Dg.zero →
    (¬ Answers (BookSem webEditBook mem sp) mem (mem 5#64).2 (trailer mem 12)
      (dgAt r.carry 4) Dg.zero (trailer mem 0)) → r.status ≠ 0#64 := by
  intro H Q sp mem r hs run entry active absent ok
  obtain ⟨t, h, _⟩ := checked hs run entry ok
  have answer := h.web (fun z => active (h.dueAt.symm.trans z))
  rw [h.dueAt] at answer
  exact absent answer.2.2

#assert_std_axioms wrong_web_address_refused checked checked_receiver OpenEdit.isWeb_of_due Checked.edit_proof Checked.web_proof Checked.open_edit OpenEdit.claim
  OpenEdit.policy OpenEdit.ordinary Checked.registration missing_web_receiver_refused zero_debt_refused

end PanZk.Zkvm.SolanaSquared.DirectoryWebEdit
