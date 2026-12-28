-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SovereignBrainBook.Sound
import PanZk.Zkvm.SemVmHiddenSponge

/-! # The installed rebalancer

Open the initial state of a newly created agent, inspect its cut and crank
regions independently, and read the resulting state from a linked trace.
The compression function is the one used by the ledger. Its collision
premise covers the trace and the blocks used to open the old state.
-/

namespace PanZk.Zkvm.SolanaSquared.Sovereign.BrainBook

open PanZk.Zkvm
open SemVmRegionsEmit SemVmRegionsEmit.SemReg SemVmRefine SemVmState SemVmLinks SemBookWP SemVmField192
open SolanaSquared.Book
open SolanaSquared.Sovereign.Book
open PanZk.Zkvm.SolanaSquared.Closing (Checked)
open PanZk.Zkvm.HiddenSponge (turbo)
open Dsig.Spine (BinPcsShape)

set_option autoImplicit false
set_option maxRecDepth 4096

variable {H : Comp} {Q : Asked} {T : Terms} {s : Agent Reflex}

/-- Agent.new starts a verification-key mind with empty memory. Only the
three mind blocks and the eleven account blocks need opening. -/
theorem KnowsBrain.genesis (d : Dg)
    (mind : ChainIn H Q Dg.zero [tagD 2 0 0, d, Dg.zero])
    (state : ChainIn H Q Dg.zero (agentTag :: ({ mind := .vk (wide d) } : Agent Reflex).blocks H)) :
    KnowsBrain H Q T { mind := .vk (wide d) } where
  asked := {
    mind := by simpa only [MindIn, nar_wide, hi_wide] using mind
    memory := trivial
    inbox := ⟨fun _ h => (nomatch h), trivial⟩
    cut := fun _ h => (nomatch h)
    dues := ⟨fun _ h => (nomatch h), trivial⟩
    next := trivial
    assets := ⟨trivial, trivial, fun h => absurd ⟨rfl, rfl⟩ h⟩
    whole := state }
  fits := {
    toFits := ⟨show 0 < lim by decide, show 0 < word64 by decide, show 0 < lim by decide,
      show fees [] < lim by decide, fun _ h => (nomatch h),
      fun _ h => (nomatch h), Nat.zero_le _, fun _ h => (nomatch h), fun _ h => (nomatch h),
      fun _ h => (nomatch h), fun _ h => (nomatch h)⟩
    vaults := fun _ h => (nomatch h)
    adues := fun _ h => (nomatch h)
    cutAssets := fun _ h => (nomatch h) }
  good := ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, fun _ h => (nomatch h),
    fun _ h => (nomatch h), List.nodup_nil⟩
  goodAssets := ⟨Nat.zero_le _, fun _ h => (nomatch h)⟩

variable {sp : SpongeRel} {mem : Heap} {r : SRec}

/-- A successful cut preserves room for all outstanding native and asset
payments, including those reserved by the cut. -/
theorem cut_room (hs : IsComp H Q sp) (b : BrainBefore H Q mem T s)
    (run : BookSem brainBook mem sp r) (region : r.region = BitVec.ofNat 64 rCut)
    (ok : r.status = 0#64) (V : Digest → Prompt Reflex → Digest → Shown → Bool) :
    ∃ m t, BrainMoved H Q mem T V s m t ∧ Good T t ∧ GoodAssets T t := by
  obtain ⟨m, t, move, _⟩ := brainCut_moves (V := V) b (brainCut_run hs mem r run region ok)
  exact ⟨m, t, move, step_good b.good move.step, move.goodA⟩

/-- Even before opening the verifier, an accepted crank with these terms
names a cut, a checked descriptor and a draw at the next slot. -/
theorem crank_prompt (hs : IsComp H Q sp) (b : BrainBefore H Q mem T s)
    (run : BookSem brainBook mem sp r) (region : r.region = BitVec.ofNat 64 rCrank)
    (ok : r.status = 0#64) (terms : dgAt r.carry 0 = T.dg H) :
    ∃ cut draw d base, s.cut = some cut ∧ s.mind = .vk (wide d) ∧ d ≠ Dg.zero ∧
      Checked (BookSem brainBook mem sp) mem base d ∧ T.Draws H Q (cut.slot + 1) (wide draw) := by
  obtain ⟨cut, draw, d, base, _, _, opened, vk, nz, _, checked, draws, _⟩ :=
    brainCrank_moves b (terms ▸ brainCrank_run hs mem r run region ok)
  exact ⟨cut, draw, d, base, opened, vk, nz, checked, draws⟩

variable {tr : Trace}

theorem BrainTrace.compression (h : BrainTrace tr 0x1f)
    (covers : ∀ a b r : Dg, tr.spongeRel (a.words ++ b.words ++ r.words) → Q a b) :
    IsComp turbo Q tr.spongeRel := by
  intro a b r hr
  have real := spongeReal_of_length (h.hash _ hr) (by simp [Dg.words])
  exact ⟨dg_of_words ((spongeReal_append rfl real).trans (HiddenSponge.turbo_words a b).symm),
    covers a b r hr⟩

/-- The entry, enabled lanes, links and coprocessor instances of the installed
book give the public post-state and the leg of this execution. -/
theorem installed_state {D : List Word} {c : TransparentHiding.Circuit} {p : BinPcsShape}
    (abi : tr.stateAbi = some brainAbi)
    (entrySat : (stateEntryCircuit brainAbi tr.obl).Sat tr.entry)
    (en : tr.entry entryWEn = BitVec.allOnes 64)
    (copy : tr.RootCopy (stateEntryRecord brainAbi tr.obl))
    (sat : ∀ l ∈ tableLanes tr.tabs, l.1 ∈ brainBook.srcs ∧
      (compile l.1).circuit.Sat l.2 ∧ FieldSat192 (compile l.1) l.2)
    (links : tr.LinksOk brainBook)
    (reg : tr.entry entryWRegion = BitVec.ofNat 64 rEntry)
    (ok : tr.entry entryWStatus = 0#64)
    (table : ∀ j, j < 2 ^ tr.spongeLg →
      ∃ v, (keccakSponge64Circuit 12 0x1f).Sat v ∧ spongeRec tr j = spongeRecOf 12 v)
    (companions : ∀ t ∈ tr.tabs, ∀ p ∈ (compile t.1).alignedPorts, ¬ isPerm p → ∀ i, i < t.2.length →
      ∃ v, (keccakSponge64Circuit 12 0x1f).Sat v ∧ compRec tr t.1 p i = spongeRecOf 12 v)
    (perms : ∀ t ∈ tr.tabs, ∀ p ∈ (compile t.1).alignedPorts, isPerm p → ∀ w ∈ t.2,
      PermReal 12 (p.vals.map w))
    (nb : ¬ Book.Broken turbo Q)
    (covers : ∀ a b r : Dg, tr.spongeRel (a.words ++ b.words ++ r.words) → Q a b)
    (brain : RegisteredBrain D c p) :
    BrainCollision tr D ∨
    ∃ own gain place, (stateEntryOuts brainAbi tr.obl).map tr.entry = brainOuts own gain place ∧
      BrainAccepted turbo Q D c p (dgAt ((stateEntryArgs brainAbi tr.obl).map tr.entry) 0)
        (dgAt (entryPreRoots.map tr.entry) 0) (dgAt (entrySettledRoots.map tr.entry) 0) gain place := by
  have trace : BrainTrace tr 0x1f := ⟨abi, entrySat, en, copy, sat, links,
    spongeRel_real tr 12 0x1f table companions perms, reg, ok⟩
  exact brain_state_sound nb (trace.compression covers) brain trace

#assert_std_axioms KnowsBrain.genesis cut_room crank_prompt BrainTrace.compression installed_state

end PanZk.Zkvm.SolanaSquared.Sovereign.BrainBook
