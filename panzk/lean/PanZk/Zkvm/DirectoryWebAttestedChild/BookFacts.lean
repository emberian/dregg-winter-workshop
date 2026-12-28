-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.DirectoryWebAttestedChild.Program
import PanZk.Zkvm.AgentFulfilBookFacts
import PanZk.Zkvm.PublicHttpsQuorumReloc
import PanZk.Zkvm.PublicHttpsRecordReloc

/-! # Region ownership of the web name receiver

The web child shares the relocated quorum, response and parsing programs with the agent
book. It puts its entry at zero, its two byte programs at 29 and 30, and its JSON
digest at its own address. The relocation checks hold for the concrete sources.
-/

namespace PanZk.Zkvm.SolanaSquared.DirectoryWebChild

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemBookWP PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SolanaSquared.PublicHttps
open PanZk.Zkvm.SolanaSquared.Sovereign.FulfilBook
  (publicHttpsSrcs quorum_ids record_ids program_id)

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1500000

theorem directoryWebChild_ids : directoryWebChildBook.srcs.map SemSrc.regionId = List.range 31 := by
  simp only [directoryWebChildBook, webEntrySrc, webBytesSrc, webHexSrc, publicHttpsSrcs, List.map_append, quorum_ids, record_ids,
    List.map_cons, List.map_nil, program_id]
  rfl

theorem directoryWebChild_unique : checkUniqueRegionIds directoryWebChildBook = true := by
  rw [checkUniqueRegionIds, directoryWebChild_ids, Bool.and_eq_true]
  refine ⟨List.all_eq_true.mpr ?_, by decide⟩
  intro src hs
  have h := List.mem_map_of_mem (f := SemSrc.regionId) hs
  rw [directoryWebChild_ids, List.mem_range] at h
  exact decide_eq_true (by omega)

private theorem in_range {l : List SemSrc} {off len : Nat}
    (ids : l.map SemSrc.regionId = (List.range len).map (off + ·))
    (inside : ∀ t ∈ l, t ∈ directoryWebChildBook.srcs)
    (s : SemSrc) (hs : s ∈ directoryWebChildBook.srcs)
    (lo : off ≤ s.regionId % 2 ^ 64) (hi : s.regionId % 2 ^ 64 < off + len) :
    s ∈ l := by
  have fit := uniqueRegionIds_lt directoryWebChild_unique s hs
  rw [Nat.mod_eq_of_lt fit] at lo hi
  have h : s.regionId ∈ l.map SemSrc.regionId := by
    rw [ids]
    exact List.mem_map.mpr ⟨s.regionId - off, List.mem_range.mpr (by omega), by omega⟩
  obtain ⟨t, ht, hid⟩ := List.mem_map.mp h
  have eq := uniqueRegionIds_eq_of_bv directoryWebChild_unique t (inside t ht) s hs
    (congrArg (BitVec.ofNat 64) hid)
  exact eq ▸ ht

private theorem own_program {α : SemTy} {rid : Nat} {name : String} {cost nc : Nat} {m : SemM (W α)}
    (inside : SemM.regionC rid name cost nc m ∈ directoryWebChildBook.srcs)
    (s : SemSrc) (hs : s ∈ directoryWebChildBook.srcs) (hid : s.regionId % 2 ^ 64 = rid) :
    s = SemM.regionC rid name cost nc m := by
  rw [Nat.mod_eq_of_lt (uniqueRegionIds_lt directoryWebChild_unique s hs)] at hid
  exact uniqueRegionIds_eq_of_bv directoryWebChild_unique s hs _ inside
    (congrArg (BitVec.ofNat 64) (hid.trans (program_id _ _ _ _ _).symm))

private theorem subprogram {t : SemSrc} (ht : t ∈ publicHttpsSrcs cWebWords) : t ∈ directoryWebChildBook.srcs :=
  List.mem_append_right _ (List.mem_append_left _ ht)

/-- Every public HTTPS call targets exactly its intended program. -/
theorem directoryWebChild_has :
    HasPublicHttps directoryWebChildBook cWebWords where
  onlyQuorum := in_range quorum_ids (fun _ h =>
    subprogram (List.mem_append_left _ (List.mem_append_left _ h)))
  onlyRecord := in_range record_ids (fun _ h =>
    subprogram (List.mem_append_left _ (List.mem_append_right _ h)))
  onlyTree := own_program (subprogram (List.mem_append_right _ (List.mem_cons_self ..)))
  onlyRecLeaf := own_program (subprogram (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))))
  onlyDataLeaf := own_program (subprogram (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))))
  onlyHttpHead := own_program (subprogram (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))))))
  onlyJsonExtract := own_program (subprogram (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))))))
  quorumMoves := quorum_moves
  recordMoves := record_moves

#assert_std_axioms directoryWebChild_ids directoryWebChild_unique directoryWebChild_has

end PanZk.Zkvm.SolanaSquared.DirectoryWebChild
