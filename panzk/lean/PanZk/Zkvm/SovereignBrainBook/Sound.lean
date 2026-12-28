-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SovereignBrainBook.Entry
import PanZk.Zkvm.SovereignBrainBook.Moves
import PanZk.Zkvm.SovereignBrainBook.Trace

/-!
# From the brain book to a settled agent leg

The run, its state ABI, and the two views of a leg read by the closing
program all use the same words. The final theorem takes extraction of
a trace for each registered program as its interface to proof verification.
-/
namespace PanZk.Zkvm.SolanaSquared.Sovereign.BrainBook

open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SemVmState
open PanZk.Zkvm.SolanaSquared.Book
open PanZk.Zkvm.SolanaSquared.Fold (nameWords dgS called_proof)
open PanZk.Zkvm.SolanaSquared.Closing (Checked outOf)
open PanZk.Zkvm.TransparentRun (Streams heapStream)
open PanZk.Zkvm.TransparentDuplex (realSponge)
open PanZk.Zkvm.TransparentMachine (Child describes nameOf readBy IsProof statedWords)
open PanZk.Zkvm.TransparentHidingOpeningSpec (CircuitWf)
open PanZk.Zkvm.TransparentHidingSound (HidingChildOf OpeningShapeOk HidingVerified HidingSays hiding_isProof_verified)
open PanZk.Zkvm.SolanaSquared.Sovereign.Book
open PanZk.Zkvm.SolanaSquared.Sovereign.BrainAbi (brainHost)
open Dsig.Spine (BinPcsShape)

set_option autoImplicit false
set_option maxRecDepth 4096

/-- Every successful run at the installed entry refines the move semantics. -/
theorem brainBook_sound {H : Comp} {Q : Asked} {dom : UInt8} {sp : SpongeRel}
    (nb : ¬ Book.Broken H Q) (hs : IsComp H Q sp)
    (hash : ∀ io, sp io → realSponge 12 dom io)
    {D : List Word} {c : TransparentHiding.Circuit} {p_pcs : BinPcsShape} {child : Child}
    (hD : describes D child = true) (hc : HidingChildOf c child) (hwf : CircuitWf c) (hsh : OpeningShapeOk c.sh p_pcs)
    (hPublic : c.publicWords = 44) (hContext : c.contextBytes = 32)
    {mem : Heap} {r : SRec}
    (hder : BookSem brainBook mem sp r)
    (hreg : r.region = BitVec.ofNat 64 rEntry) (hst : r.status = 0#64) :
    (∃ base : Word, Checked (BookSem brainBook mem sp) mem base (descDg D) ∧ readBy mem base.toNat ≠ D ∧ nameOf 12 (readBy mem base.toNat) = nameOf 12 D) ∨
      ((List.range 17).map (spineWord mem (mem r.ret).2) = legWords mem ∧
       BrainAccepted H Q D c p_pcs (dgAt r.carry 4) (dgAt r.carry 0) (recAt mem (mem r.ret).1)
         (cellD mem cAt).d ⟨cellD mem cTx, (cellD mem cAt).a, (cellD mem cAt).b, cellD mem cMe, cellD mem cInst⟩) := by
  exact brain_entry_sound (r := r) nb hash hD hc hwf hsh hPublic hContext
    (brainBook_run hs mem r hder hreg hst)

/-! ## The accepted state and its public projection -/

open PanZk.Zkvm.SemVmLinks (Trace heapOf)

/-- The registered hiding program and the widths of its two kinds of public data. -/
structure RegisteredBrain (D : List Word) (c : TransparentHiding.Circuit) (p : BinPcsShape) : Prop where
  layout : ∃ child : Child, describes D child = true ∧ HidingChildOf c child
  wf : CircuitWf c
  opening : OpeningShapeOk c.sh p
  words : c.publicWords = 44
  context : c.contextBytes = 32

/-- A descriptor collision must occur on a checked call of this trace. -/
def BrainCollision (T : Trace) (D : List Word) : Prop :=
  ∃ base : Word, Checked (BookSem brainBook (heapOf T.arena) T.spongeRel)
      (heapOf T.arena) base (descDg D) ∧
    readBy (heapOf T.arena) base.toNat ≠ D ∧
    nameOf 12 (readBy (heapOf T.arena) base.toNat) = nameOf 12 D

/-- The 192-bit lanes, link checks and entry reads give a move for every
opening of the public pre-state. The same witness gives the post commitment,
the signed gain, and all seventeen output words. -/
theorem brain_state_sound {H : Comp} {Q : Asked} {T : Trace}
    {D : List Word} {c : TransparentHiding.Circuit} {p : BinPcsShape}
    (nb : ¬ Book.Broken H Q) (hs : IsComp H Q T.spongeRel)
    (brain : RegisteredBrain D c p) (trace : BrainTrace T 0x1f) :
    BrainCollision T D ∨
    ∃ own gain place, (stateEntryOuts brainAbi T.obl).map T.entry = brainOuts own gain place ∧
      BrainAccepted H Q D c p (dgAt ((stateEntryArgs brainAbi T.obl).map T.entry) 0)
        (dgAt (entryPreRoots.map T.entry) 0) (dgAt (entrySettledRoots.map T.entry) 0) gain place := by
  obtain ⟨child, desc, hidden⟩ := brain.layout
  obtain ⟨run, post, outputs⟩ := trace.run
  rcases brainBook_sound nb hs trace.hash desc hidden brain.wf brain.opening brain.words brain.context
      run trace.reg trace.ok with collision | ⟨words, accepted⟩
  · exact .inl collision
  let mem := heapOf T.arena
  right
  refine ⟨(cellD mem cAt).c, (cellD mem cAt).d,
    ⟨cellD mem cTx, (cellD mem cAt).a, (cellD mem cAt).b, cellD mem cMe, cellD mem cInst⟩,
    outputs.trans words, ?_⟩
  rw [post]
  exact accepted

/-- The projection of the entry into the record read by the closing program. -/
def brainStatement (T : Trace) : Nat → Word :=
  Closing.statementAt (dgAt ((stateEntryArgs brainAbi T.obl).map T.entry) 0)
    (dgAt (entryPreRoots.map T.entry) 0) (dgAt (entrySettledRoots.map T.entry) 0)
    ((stateEntryOuts brainAbi T.obl).map T.entry)

/-- Resolve the closing's views of a statement without assuming a step,
a matching post-state, or a separately supplied list of outputs. -/
theorem brain_statement_sound {H : Comp} {Q : Asked} {T : Trace}
    {D : List Word} {c : TransparentHiding.Circuit} {p : BinPcsShape}
    (nb : ¬ Book.Broken H Q) (hs : IsComp H Q T.spongeRel)
    (brain : RegisteredBrain D c p) (trace : BrainTrace T 0x1f)
    {before com terms tx key inst : Dg} {gain other nonce slot : Word}
    (g : Closing.Gains (brainStatement T) before com terms gain other)
    (w : Closing.Where (brainStatement T) tx key inst nonce slot) :
    BrainCollision T D ∨
    (other = 0#64 ∧ BrainAccepted H Q D c p terms before com gain ⟨tx, nonce, slot, key, inst⟩) := by
  rcases brain_state_sound nb hs brain trace with hit | ⟨own, money, place, outs, step⟩
  · exact .inl hit
  unfold brainStatement at g w
  rw [outs] at g w
  have pre : dgAt (entryPreRoots.map T.entry) 0 = before := g.before
  have post : dgAt (entrySettledRoots.map T.entry) 0 = com := g.after
  have args : dgAt ((stateEntryArgs brainAbi T.obl).map T.entry) 0 = terms := g.terms
  have pay : money = gain := g.lamports
  have hzero : 0#64 = other := g.amount
  have at_ : place = ⟨tx, nonce, slot, key, inst⟩ := by
    have a : place.tx = tx := w.tx
    have b : place.nonce = nonce := w.nonce
    have d : place.slot = slot := w.slot
    have e : place.me = key := w.key
    have f : place.inst = inst := w.inst
    rw [← a, ← b, ← d, ← e, ← f]
  rw [pre, post, args, pay, at_] at step
  exact .inr ⟨hzero.symm, step⟩

/-! ## 3. ClosingBook lane-18 bound-leg composition -/

/-- **A leg of a `Mind.vk` agent account on `ClosingBook` lane 18 (`boundKey` head `23`) is a
valid `Sovereign.step` move under `hidingBrainHost`** (matching `SovereignBook.Sound.agent_leg`). -/
theorem brain_agent_leg {H : Comp} {Q : Asked} (nb : ¬ Book.Broken H Q)
    {D : List Word} {c : TransparentHiding.Circuit} {p_pcs : BinPcsShape}
    {Says : Dg → (Nat → Word) → Prop} {inst tx key com before : Dg}
    {T : Terms} {s : Agent Reflex} {l : List Dg} {d0 a d1 nonce slot : Word}
    (brain : RegisteredBrain D c p_pcs)
    (extract : ∀ name ∈ l, ∀ S, Says name S →
      ∃ tr : Trace, BrainTrace tr 0x1f ∧ IsComp H Q tr.spongeRel ∧ S = brainStatement tr)
    (hl : ChainIn H Q Dg.zero l)
    (hk : ChainIn H Q (Closing.boundHead 0#64) (Closing.provenBlocks (chain H l) (T.dg H)))
    (kt : KnownTermsBrain H Q T) (ks : KnowsBrain H Q T s) (hs : s.dg H = before)
    (hPin : ∀ d, s.mind = .vk d → nar d = descDg D)
    (h : (Closing.provenBackend H Q Says inst).leg
      (wide (Closing.boundKey H (chain H l) (T.dg H) 0#64))
      (legSt tx key com d0 a d1 before nonce slot) () = true) :
    (∃ x y, Q x y ∧ (H x y = Closing.provenTail ∨ H x y = Closing.boundHead 0#64 ∨
      (∃ j, H x y = genOf j) ∨ H x y = rightsKeyOf ∨
      ∃ home kind, H x y = rightVk Closing.rightsPerm home kind)) ∨
    (∃ name ∈ l, ∃ tr : Trace, Says name (brainStatement tr) ∧ BrainTrace tr 0x1f ∧ BrainCollision tr D) ∨
    (deltasOf d0 a d1 = deltasOf d0 0#64 0#64 ∧
      ∃ m t, BrainShows H Q T D c p_pcs ⟨tx, nonce, slot, key, inst⟩ d0 s m t ∧ t.dg H = com) := by
  rcases Closing.bound_leg nb hl hk h with hit | ⟨name, m, S, d1', says, g, paid, w⟩
  · exact .inl hit
  · obtain ⟨tr, ht, comp, rfl⟩ := extract name m S says
    rcases brain_statement_sound nb comp brain ht g w with clash | ⟨zero, accepted⟩
    · exact .inr (.inl ⟨name, m, tr, says, ht, clash⟩)
    · rw [zero] at paid
      exact .inr (.inr ⟨paid, accepted T s kt rfl ks hs hPin⟩)

#assert_std_axioms brain_child_hiding_sound brainBook_sound brain_state_sound brain_statement_sound brain_agent_leg

end PanZk.Zkvm.SolanaSquared.Sovereign.BrainBook
