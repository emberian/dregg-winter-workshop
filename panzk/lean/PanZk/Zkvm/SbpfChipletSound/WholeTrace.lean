-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SbpfChipletSound.WholeBook

/-!
# `PanZk.Zkvm.SbpfChipletSound.WholeTrace`: an accepted trace of the sBPF book proves its statement

`callBook_trace_sound` composes `callBook_run_sound` with the link checks of `SemVmLinkChecks`: a trace
whose lanes satisfy their circuits and whose entry words are the statement's either proves the statement,
or some check of the trace passes on few coins, or the blocks its sponge tables hold and the verifier's
exhibit a collision or a zero digest. The sponge relation here is the trace's own finite set of instances
(`Trace.spongeRel`), so the last case names blocks of the trace.
-/

namespace PanZk.Zkvm.SbpfChipletSound

open PanZk.Zkvm.WordCompile
open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemVmRegionsEmit.SemReg
open PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemVmLinks
open PanZk.Zkvm.SbpfCallRegions
open PanZk.Zkvm.SbpfWordSem (Dig)
open Dsig.Piop Dsig.Piop.Twist

set_option autoImplicit false

/-- The one-block sponge as a function of two digests. -/
def spongeH (rounds : Nat) (dom : UInt8) (a b : Dig) : Dig :=
  let o := spongeOutOf rounds dom (words a ++ words b)
  (o.getD 0 0#64, o.getD 1 0#64, o.getD 2 0#64, o.getD 3 0#64)

/-- A sponge relation within the Keccak-p sponge and permutation is `spongeH`. -/
theorem isHash_real {sponge : List (BitVec 64) → Prop} {rounds : Nat} {dom : UInt8}
    (h : ∀ io, sponge io → SpongeReal rounds dom io ∨ PermReal rounds io) : IsHash (spongeH rounds dom) sponge := by
  refine ⟨fun a b r hs => ?_⟩
  have hr := spongeReal_append (inp := words a ++ words b) rfl (spongeReal_of_length (h _ hs) (by simp [words]))
  unfold spongeH
  dsimp only
  rw [← hr]
  rfl

section
variable {R : Type} [LawfulIntegralDomain R] [DecidableEq R]

/-- **What an accepted trace runs.** For any book whose link widths agree: the entry region has an execution over the trace's
heap and sponge that returned the record of the settled root, or some check of the trace passes on few coins.

`hSat`, `hEntry` are what the word and field coprocessors prove of the committed lanes and entry;
`hTab`, `hComp`, `hPerm` what the sponge coprocessors prove; `hCopy` and the equations on `T.entry` what
the wiring proves from the statement: the entry region's number, no trap, and a fuel limit below `2 ^ 31`. -/
theorem trace_runs (b : SemBook) (hWF : LinksWF b) (hcosts : ∀ src ∈ b.srcs, 1 ≤ src.cost ∧ src.cost < 2 ^ 64) (S : List R) (hS : S.Nodup)
    (T : Trace)
    (hSat : ∀ l ∈ tableLanes T.tabs, l.1 ∈ b.srcs ∧ (compile l.1).circuit.Sat l.2 ∧ (compile l.1).FieldSat l.2)
    (rounds : Nat) (dom : UInt8)
    (hTab : ∀ j, j < 2 ^ T.spongeLg →
      ∃ v, (keccakSponge64Circuit rounds dom).Sat v ∧ spongeRec T j = spongeRecOf rounds v)
    (hComp : ∀ t ∈ T.tabs, ∀ p ∈ (compile t.1).alignedPorts, ¬ isPerm p → ∀ i, i < t.2.length →
      ∃ v, (keccakSponge64Circuit rounds dom).Sat v ∧ compRec T t.1 p i = spongeRecOf rounds v)
    (hPerm : ∀ t ∈ T.tabs, ∀ p ∈ (compile t.1).alignedPorts, isPerm p → ∀ w ∈ t.2, PermReal rounds (p.vals.map w))
    (hPlain : T.stateAbi = none) (hMode : T.rootMode = .arenaHashPtr) (hEntry : (entryCircuit T.rootMode T.obl).Sat T.entry) (hCopy : T.RootCopy entryRecord)
    (hEn : T.entry entryWEn = BitVec.allOnes 64) (hRegion : T.entry entryWRegion = 0#64)
    (hStatus : T.entry entryWStatus = 0#64) (hFuel : (T.entry entryWFuelIn).toNat < 2 ^ 31) :
    (BookSem b (heapOf T.arena) T.spongeRel
        ⟨0#64, T.entry entryWArg0, T.entry entryWArg1, T.entry entryWFuelIn, T.entry entryWRet0, T.entry entryWFuelOut, 0#64, []⟩ ∧
      rec4 (heapOf T.arena) (T.entry entryWRet0) = (T.entry (entryWSettledRoot 0), T.entry (entryWSettledRoot 1),
        T.entry (entryWSettledRoot 2), T.entry (entryWSettledRoot 3)) ∧
      IsHash (spongeH rounds dom) T.spongeRel) ∨ ∃ c ∈ T.checks (R := R) b, c.Small S := by
  rcases links_ok_or_small S hS b hWF T (fun l hl => (hSat l hl).1) with hOk | hsmall
  case inr => exact .inr hsmall
  have hrec := links_entry_sound b hcosts T hSat hOk hEn hCopy
  have e : recOfVals (entryRecord.map T.entry) =
      ⟨0#64, T.entry entryWArg0, T.entry entryWArg1, T.entry entryWFuelIn, T.entry entryWRet0, T.entry entryWFuelOut, 0#64, []⟩ := by
    simp only [entryRecord, List.map_cons, List.map_nil, recOfVals, List.getD_cons_zero, List.getD_cons_succ, hRegion, hStatus]
    rfl
  rw [e] at hrec
  obtain ⟨_, _, hset, _⟩ := entryCircuit_sound _ _ _ hEntry
  obtain ⟨_, hports⟩ := entry_ports_sound _ _ _ hEntry
  have hs : ∀ j < 4, T.entry (entryWSettledRoot j) = T.entry (entryWPostRoot j) := fun j hj => by
    rw [hset j hj, ite_eq_left hStatus]
  have hread : ∀ (i : Nat) (p : Port), (entryArenaPorts T.rootMode T.obl)[i]? = some p →
      ((T.entry (entryWPostRoot (2 * i)), T.entry (entryWPostRoot (2 * i + 1))) : BitVec 64 × BitVec 64) =
        heapOf T.arena (T.entry entryWRet0 ^^^ BitVec.ofNat 64 i) := by
    intro i p hp
    obtain ⟨_, _, ⟨a, ha, hw⟩, hv, hen⟩ := hports i p hp
    obtain ⟨a', ha', hr⟩ := arena_gives_entry T hOk.arena p
      (by rw [Trace.entryPorts, hPlain]; exact List.mem_of_getElem? hp) (hen.2 hStatus)
    rw [ha] at ha'
    cases ha'
    rw [hv, hw] at hr
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hr
    exact Prod.ext hr.1 hr.2
  have h0 := hread 0 _ (by rw [hMode]; rfl)
  have h1 := hread 1 _ (by rw [hMode]; rfl)
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.xor_zero] at h0
  have hroot : rec4 (heapOf T.arena) (T.entry entryWRet0) = (T.entry (entryWSettledRoot 0), T.entry (entryWSettledRoot 1),
      T.entry (entryWSettledRoot 2), T.entry (entryWSettledRoot 3)) := by
    rw [hs 0 (by decide), hs 1 (by decide), hs 2 (by decide), hs 3 (by decide)]
    unfold rec4
    rw [← h0, show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, ← h1]
  exact .inl ⟨hrec, hroot, isHash_real (spongeRel_real T rounds dom hTab hComp hPerm)⟩

/-- **An accepted trace of the sBPF book proves its statement.**

`hSat`, `hEntry` are what the word and field coprocessors prove of the committed lanes and entry;
`hTab`, `hComp`, `hPerm` what the sponge coprocessors prove; `hCopy` and the equations on `T.entry` what
the wiring proves from the statement: the entry region's number, no trap, a fuel limit below `2 ^ 31`, and
the settled root the verifier computed from `st`. -/
theorem callBook_trace_sound (S : List R) (hS : S.Nodup) (T : Trace)
    (hSat : ∀ l ∈ tableLanes T.tabs, l.1 ∈ callBook.srcs ∧ (compile l.1).circuit.Sat l.2 ∧ (compile l.1).FieldSat l.2)
    (rounds : Nat) (dom : UInt8)
    (hTab : ∀ j, j < 2 ^ T.spongeLg →
      ∃ v, (keccakSponge64Circuit rounds dom).Sat v ∧ spongeRec T j = spongeRecOf rounds v)
    (hComp : ∀ t ∈ T.tabs, ∀ p ∈ (compile t.1).alignedPorts, ¬ isPerm p → ∀ i, i < t.2.length →
      ∃ v, (keccakSponge64Circuit rounds dom).Sat v ∧ compRec T t.1 p i = spongeRecOf rounds v)
    (hPerm : ∀ t ∈ T.tabs, ∀ p ∈ (compile t.1).alignedPorts, isPerm p → ∀ w ∈ t.2, PermReal rounds (p.vals.map w))
    (hPlain : T.stateAbi = none) (hMode : T.rootMode = .arenaHashPtr) (hEntry : (entryCircuit T.rootMode T.obl).Sat T.entry) (hCopy : T.RootCopy entryRecord)
    (hEn : T.entry entryWEn = BitVec.allOnes 64) (hRegion : T.entry entryWRegion = 0#64)
    (hStatus : T.entry entryWStatus = 0#64) (hFuel : (T.entry entryWFuelIn).toNat < 2 ^ 31) (st : Stmt) (sized : st.Sized)
    (hRoot : (T.entry (entryWSettledRoot 0), T.entry (entryWSettledRoot 1), T.entry (entryWSettledRoot 2),
      T.entry (entryWSettledRoot 3)) = st.root (spongeH rounds dom)) :
    st.Proves ∨ Broken (spongeH rounds dom) T.spongeRel (st.blocks (spongeH rounds dom)) ∨
      ∃ c ∈ T.checks (R := R) callBook, c.Small S := by
  rcases trace_runs callBook callBook_linksWF callBook_costs S hS T hSat rounds dom hTab hComp hPerm hPlain hMode hEntry hCopy hEn
    hRegion hStatus hFuel with ⟨hrec, hroot, hH⟩ | hsmall
  · exact (callBook_run_sound hH st sized hFuel hrec (hroot.trans hRoot)).imp id .inl
  · exact .inr (.inr hsmall)

end

end PanZk.Zkvm.SbpfChipletSound

#assert_std_axioms
  PanZk.Zkvm.SbpfChipletSound.trace_runs
  PanZk.Zkvm.SbpfChipletSound.callBook_trace_sound
