-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.AgentFulfilBook
import PanZk.Zkvm.MlDsaBook.Sponge
import PanZk.Zkvm.SovereignBook.Lists
import PanZk.Zkvm.SolanaSquaredClosingBound

/-! # The agent-specific regions and the two-descriptor bound key

Region 29 shares the ordinary agent's deletion proof. The interpretation of
the second descriptor is a hypothesis of the bound-leg theorem.
The bound leg may select either descriptor. Only the second case supplies
a run of this book.
-/

namespace PanZk.Zkvm.SolanaSquared.Sovereign.FulfilBook

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SemDsl PanZk.Zkvm.SemVmState
open PanZk.Zkvm.SolanaSquared.Book
open PanZk.Zkvm.MlDsaBook (IsPerm)

set_option autoImplicit false
variable {H : Comp} {Q : Asked} {sponge : SpongeRel}

def entrySrc := SemM.regionC ridEntry "agent_fulfil_entry" 1 8 entryProg
def withoutSrc := SemM.regionC ridWithout "agent_fulfil_without" 1 13 withoutProg

def contracts (H : Comp) (Q : Asked) (E : RegionContract) (R : Nat → RegionContract) :
    BookContracts book := fun i =>
  if i = 0 then E
  else if i = 29 then Sovereign.Book.withoutC H Q
  else R i

theorem without_region (hs : IsComp H Q sponge) (E : RegionContract) (R : Nat → RegionContract) :
    RegionSatisfiesContract book sponge (contracts H Q E R) withoutSrc :=
  Sovereign.Book.without_region_at ridWithout "agent_fulfil_without" (by decide) hs
    (contracts H Q E R) rfl

/-- The state entry's exact public words, in ClosingBook order. -/
def statement (mem : Heap) (r : SRec) : Nat → Word :=
  Closing.statementAt (dgAt r.carry 4) (dgAt r.carry 0) (recAt mem (mem r.ret).1)
    ((List.range 17).map (spineWord mem (mem r.ret).2))

/-- These are the words carried and returned by the very same run. -/
theorem statement_fields {mem : Heap} {r : SRec} {before post terms tx key inst : Dg}
    {gain amount nonce slot : Word}
    (g : Closing.Gains (statement mem r) before post terms gain amount)
    (w : Closing.Where (statement mem r) tx key inst nonce slot) :
    let out := spineWord mem (mem r.ret).2
    dgAt r.carry 0 = before ∧ recAt mem (mem r.ret).1 = post ∧ dgAt r.carry 4 = terms ∧
      out 1 = gain ∧ out 2 = amount ∧ (⟨out 3, out 4, out 5, out 6⟩ : Dg) = tx ∧
      out 7 = nonce ∧ out 8 = slot ∧ (⟨out 9, out 10, out 11, out 12⟩ : Dg) = key ∧
      (⟨out 13, out 14, out 15, out 16⟩ : Dg) = inst :=
  ⟨g.before, g.after, g.terms, g.lamports, g.amount, w.tx, w.nonce, w.slot, w.key, w.inst⟩

/-- Proof-system interpretation of the fulfilment descriptor. -/
def SaysFulfil (H : Comp) (Q : Asked) (S : Nat → Word) : Prop :=
  ∃ mem sponge r, IsPerm sponge ∧ IsComp H Q sponge ∧ BookSem book mem sponge r ∧
    r.region = 0#64 ∧ r.status = 0#64 ∧ S = statement mem r

/-- A bound two-shape leg. The caller supplies the proof interpretation of the
second descriptor. The ordinary agent branch and the exceptional key case
from Closing.bound_leg are preserved. -/
theorem fulfil_leg (nb : ¬ SolanaSquared.Book.Broken H Q)
    {Says : Dg → (Nat → Word) → Prop} {ordinary fulfil terms inst tx key com before : Dg}
    {d0 a d1 nonce slot : Word}
    (showRun : ∀ S, Says fulfil S → SaysFulfil H Q S)
    (hl : ChainIn H Q Dg.zero [ordinary, fulfil])
    (hk : ChainIn H Q (Closing.boundHead 0#64)
      (Closing.provenBlocks (chain H [ordinary, fulfil]) terms))
    (leg : (Closing.provenBackend H Q Says inst).leg
      (wide (Closing.boundKey H (chain H [ordinary, fulfil]) terms 0#64))
      (legSt tx key com d0 a d1 before nonce slot) () = true) :
    (∃ x y, Q x y ∧ (H x y = Closing.provenTail ∨ H x y = Closing.boundHead 0#64 ∨
      (∃ j, H x y = genOf j) ∨ H x y = rightsKeyOf ∨
      ∃ home kind, H x y = rightVk Closing.rightsPerm home kind)) ∨
    ∃ S amount, (Says ordinary S ∨ SaysFulfil H Q S) ∧ Closing.Gains S before com terms d0 amount ∧
      deltasOf d0 a d1 = deltasOf d0 0#64 amount ∧ Closing.Where S tx key inst nonce slot := by
  rcases Closing.bound_leg nb hl hk leg with hit | ⟨name, hm, S, amount, says, g, d, w⟩
  · exact .inl hit
  refine .inr ⟨S, amount, ?_, g, d, w⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl
  · exact .inl says
  · exact .inr (showRun S says)

/-- Recover the actual run and its input and output fields when the fulfilment
descriptor supplied a closing statement. This does not assume that every
bound leg selected that descriptor. -/
theorem fulfil_fields {S : Nat → Word} {before post terms tx key inst : Dg}
    {gain amount nonce slot : Word}
    (run : SaysFulfil H Q S)
    (g : Closing.Gains S before post terms gain amount)
    (w : Closing.Where S tx key inst nonce slot) :
    ∃ mem sponge r, IsPerm sponge ∧ IsComp H Q sponge ∧ BookSem book mem sponge r ∧
      r.region = 0#64 ∧ r.status = 0#64 ∧ S = statement mem r ∧
      let out := spineWord mem (mem r.ret).2
      dgAt r.carry 0 = before ∧ recAt mem (mem r.ret).1 = post ∧ dgAt r.carry 4 = terms ∧
        out 1 = gain ∧ out 2 = amount ∧ (⟨out 3, out 4, out 5, out 6⟩ : Dg) = tx ∧
        out 7 = nonce ∧ out 8 = slot ∧ (⟨out 9, out 10, out 11, out 12⟩ : Dg) = key ∧
        (⟨out 13, out 14, out 15, out 16⟩ : Dg) = inst := by
  obtain ⟨mem, sponge, r, hp, hs, hd, he, hok, rfl⟩ := run
  exact ⟨mem, sponge, r, hp, hs, hd, he, hok, rfl, statement_fields g w⟩

#assert_std_axioms without_region statement_fields fulfil_leg fulfil_fields

end PanZk.Zkvm.SolanaSquared.Sovereign.FulfilBook
