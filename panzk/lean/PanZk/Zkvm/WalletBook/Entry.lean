-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.WalletBook.Program
import PanZk.Zkvm.MlDsaBook.Sponge
import PanZk.Zkvm.SemVmHiddenSponge
import PanZk.Zkvm.SemBookLookFree

/-!
# The public statement of the wallet book

The state entry in `wallet-book-emit` carries exactly the four words of the leg
digest. The wallet uses the same Keccak-p ports in two ways. Twelve-word records
compress ledger blocks, while fifty-word records permute the ML-DSA sponge.
-/

namespace PanZk.Zkvm.WalletBook

open SemVmRegionsEmit SemVmRegionsEmit.SemReg SemVmRefine SemVmState SemVmLinks SemBookWP
open SolanaSquared.Book (Dg Asked IsComp dg_of_words)

set_option autoImplicit false

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
theorem walletBook_anchors_ok : checkBookAnchors walletBook 0 = true := by
  apply SemBookLookFree.checkBookAnchors_of_noLook <;> decide +kernel

/-- The wiring and circuit facts for a successful wallet leg. -/
structure Wired (T : Trace) (d : Dg) : Prop where
  abi : T.stateAbi = some walletAbi
  copy : T.RootCopy (stateEntryRecord walletAbi T.obl)
  enabled : T.entry entryWEn = BitVec.allOnes 64
  region : T.entry entryWRegion = 0#64
  ok : T.entry entryWStatus = 0#64
  digest : entryPreRoots.map T.entry = d.words
  entry : (stateEntryCircuit walletAbi T.obl).Sat T.entry
  lanes : ∀ l ∈ tableLanes T.tabs,
    l.1 ∈ walletBook.srcs ∧ (compile l.1).circuit.Sat l.2 ∧ (compile l.1).FieldSat l.2
  links : T.LinksOk walletBook
  table : ∀ j, j < 2 ^ T.spongeLg →
    ∃ v, (keccakSponge64Circuit 12 0x1f).Sat v ∧ spongeRec T j = spongeRecOf 12 v
  companions : ∀ t ∈ T.tabs, ∀ p ∈ (compile t.1).alignedPorts, ¬ isPerm p → ∀ i, i < t.2.length →
    ∃ v, (keccakSponge64Circuit 12 0x1f).Sat v ∧ compRec T t.1 p i = spongeRecOf 12 v
  perms : ∀ t ∈ T.tabs, ∀ p ∈ (compile t.1).alignedPorts, isPerm p → ∀ w ∈ t.2,
    PermReal 12 (p.vals.map w)

/-- The caller can include in `Q` the other blocks it used to open the wallet's
old commitment. `Wired.for_wallet` supplies that finite set of queries. -/
structure Accepted (Q : Asked) (T : Trace) (d : Dg) : Prop extends Wired T d where
  covers : ∀ a b r : Dg, T.spongeRel (a.words ++ b.words ++ r.words) → Q a b

variable {Q : Asked} {T : Trace} {d : Dg}

/-- The width of each hash query selects the compression or the permutation.
Both contracts hold for the trace's own relation, including alignment ports. -/
theorem Accepted.sponge (h : Accepted Q T d) :
    IsComp HiddenSponge.turbo Q T.spongeRel ∧ MlDsaBook.IsPerm T.spongeRel := by
  have real := spongeRel_real T 12 0x1f h.table h.companions h.perms
  constructor
  · intro a b r hr
    have hs := spongeReal_of_length (real _ hr) (by simp [SolanaSquared.Book.Dg.words])
    exact ⟨dg_of_words ((spongeReal_append rfl hs).trans (HiddenSponge.turbo_words a b).symm),
      h.covers a b r hr⟩
  · intro ins outs hi ho hp i hlt
    have perm := permReal_of_length (real _ hp) (by rw [List.length_append, hi, ho]; decide)
    have left : (ins ++ outs).getD (25 + i) 0#64 = outs.getD i 0#64 := by
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_append_right (by omega), show 25 + i - ins.length = i by omega]
    rw [← left, perm.2 i hlt]
    refine Dsig.Compiler.SlabKeccak.keccakRounds_congr ?_ 12 i hlt
    intro j hj
    rw [if_pos hj, MlDsaBook.getD_append_l (by omega)]

/-- A successful state entry, plain or oblivious, gives the region-zero run on
the public digest and reads its settled root from that same run's return cell. -/
theorem Accepted.execution (h : Accepted Q T d) :
    IsComp HiddenSponge.turbo Q T.spongeRel ∧ MlDsaBook.IsPerm T.spongeRel ∧
    ∃ rec : SRec, BookSem walletBook (heapOf T.arena) T.spongeRel rec ∧
      rec.region = 0#64 ∧ rec.status = 0#64 ∧ rec.carry = d.words ∧
      entrySettledRoots.map T.entry = hashRec (heapOf T.arena) (heapOf T.arena rec.ret).1 := by
  have costs : checkBookCosts walletBook = true := by
    have ok := walletBook_anchors_ok
    simp only [checkBookAnchors, Bool.and_eq_true] at ok
    exact ok.1.1.1.1.1
  obtain ⟨l, hl, eq⟩ := copy_gives_root _ _ h.copy
  have en := congrArg List.head? eq
  simp [stateEntryRecord, entryRecord, CompiledSemRegion.record, h.enabled] at en
  have sem := links_book_sound walletBook (checkBookCosts_sound costs) T h.lanes h.links l hl en.symm
  rw [← eq, stateEntry_record] at sem
  have reads := arena_gives_entry T h.links.arena
  rw [Trace.entryPorts, h.abi] at reads
  have root := (stateEntry_reads walletAbi T.obl T.entry h.entry (heapOf T.arena) reads).2.1 h.ok
  refine ⟨h.sponge.1, h.sponge.2, _, sem, h.region, h.ok, ?_, root.1⟩
  change entryPreRoots.map T.entry ++ [] = d.words
  rw [List.append_nil, h.digest]

#assert_std_axioms walletBook_anchors_ok Accepted.sponge Accepted.execution

end PanZk.Zkvm.WalletBook
