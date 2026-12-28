-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.AgentFulfilBook
import PanZk.Zkvm.PublicHttpsCore
import PanZk.Zkvm.SemBookFactsCache

/-! # The agent fulfilment book owns exactly the region numbers 0 through 29

Only the two checks performed by the emitter are premises of the
`HasPublicHttps` instance. Region numbers and membership are proved here.
-/

namespace PanZk.Zkvm.SolanaSquared.Sovereign.FulfilBook

open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SemDsl
open PanZk.Zkvm.FpPcsLink (relocate region)
open PanZk.Zkvm.SolanaSquared.PublicHttps

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1500000

private theorem moved_id (off : Nat) (s : SemSrc) :
    (region off s).regionId = off + s.regionId := by
  unfold region SP.regionC
  dsimp only
  split <;> rfl

theorem program_id {α : SemTy} (rid : Nat) (name : String) (cost nc : Nat) (m : SemM (W α)) :
    (SemM.regionC rid name cost nc m).regionId = rid := by
  rw [(semRegionC_no_slots rid name cost nc m).1]

private theorem source_id (rid : Nat) (name : String) (cost nc : Nat) (p : SP Nat) :
    (SP.regionC rid name cost nc p).regionId = rid := by
  unfold SP.regionC
  dsimp only
  split <;> rfl

private theorem moved_ids (off : Nat) (b : SemBook) :
    (relocate off b).map SemSrc.regionId = (b.srcs.map SemSrc.regionId).map (off + ·) := by
  unfold relocate
  rw [List.map_map, List.map_map]
  exact List.map_congr_left fun x _ => moved_id off x

open PanZk.Zkvm.MlDsaBook in
theorem quorum_ids : (relocate ridQuorum PanZk.WitnessedCall.Quorum.book).map SemSrc.regionId =
    (List.range 18).map (1 + ·) := by
  rw [moved_ids]
  have ids : PanZk.WitnessedCall.Quorum.book.srcs.map SemSrc.regionId = List.range 18 := by
    simp only [PanZk.WitnessedCall.Quorum.book, List.map_cons, List.map_nil,
      spongeSrc, zetaSrc, nttSrc, chalSrc, unpackSrc, fieldSrc, blockSrc, rejectSrc,
      ballSrc, hintSrc, program_id]
    rfl
  rw [ids]; rfl

open PanZk.WitnessedCall.RecordBook in
theorem record_ids : (relocate ridRecord recordBook).map SemSrc.regionId =
    (List.range 5).map (19 + ·) := by
  rw [moved_ids]
  have ids : recordBook.srcs.map SemSrc.regionId = List.range 5 := by
    simp only [recordBook, List.map_cons, List.map_nil, rootSrc, kdfSrc, recStartSrc,
      chunkSrc, recEndSrc, SP.region, source_id]
    rfl
  rw [ids]; rfl

theorem all_ids : book.srcs.map SemSrc.regionId = List.range 30 := by
  simp only [book, publicHttpsSrcs, List.map_append, quorum_ids, record_ids,
    List.map_cons, List.map_nil, program_id]
  rfl

theorem agentFulfil_unique : checkUniqueRegionIds book = true := by
  rw [checkUniqueRegionIds, all_ids, Bool.and_eq_true]
  refine ⟨List.all_eq_true.mpr ?_, by decide⟩
  intro src hs
  have h := List.mem_map_of_mem (f := SemSrc.regionId) hs
  rw [all_ids, List.mem_range] at h
  exact decide_eq_true (by omega)

private theorem in_range {l : List SemSrc} {off len : Nat}
    (ids : l.map SemSrc.regionId = (List.range len).map (off + ·))
    (inside : ∀ t ∈ l, t ∈ book.srcs)
    (s : SemSrc) (hs : s ∈ book.srcs)
    (lo : off ≤ s.regionId % 2 ^ 64) (hi : s.regionId % 2 ^ 64 < off + len) :
    s ∈ l := by
  have fit := uniqueRegionIds_lt agentFulfil_unique s hs
  rw [Nat.mod_eq_of_lt fit] at lo hi
  have h : s.regionId ∈ l.map SemSrc.regionId := by
    rw [ids]
    exact List.mem_map.mpr ⟨s.regionId - off, List.mem_range.mpr (by omega), by omega⟩
  obtain ⟨t, ht, hid⟩ := List.mem_map.mp h
  have eq := uniqueRegionIds_eq_of_bv agentFulfil_unique t (inside t ht) s hs
    (congrArg (BitVec.ofNat 64) hid)
  exact eq ▸ ht

private theorem own_program {α : SemTy} {rid : Nat} {name : String} {cost nc : Nat} {m : SemM (W α)}
    (inside : SemM.regionC rid name cost nc m ∈ book.srcs)
    (s : SemSrc) (hs : s ∈ book.srcs) (hid : s.regionId % 2 ^ 64 = rid) :
    s = SemM.regionC rid name cost nc m := by
  rw [Nat.mod_eq_of_lt (uniqueRegionIds_lt agentFulfil_unique s hs)] at hid
  exact uniqueRegionIds_eq_of_bv agentFulfil_unique s hs _ inside
    (congrArg (BitVec.ofNat 64) (hid.trans (program_id _ _ _ _ _).symm))

private theorem subprogram {t : SemSrc} (ht : t ∈ publicHttpsSrcs cWordsDg) : t ∈ book.srcs :=
  List.mem_append_left _ (List.mem_append_right _ ht)

/-- The quorum has its own range, independent of the record verifier. -/
theorem quorum_locations : ∀ s ∈ book.srcs, 1 ≤ s.regionId % 2 ^ 64 → s.regionId % 2 ^ 64 < 19 →
    s ∈ relocate ridQuorum PanZk.WitnessedCall.Quorum.book :=
  in_range quorum_ids (fun _ h =>
    subprogram (List.mem_append_left _ (List.mem_append_left _ h)))

/-- Only relocation, checked by the emitter, is needed in addition to the ID proof. -/
theorem agentFulfil_hasPublicHttps
    (hq : PanZk.Zkvm.FpPcsLink.relocatable ridQuorum PanZk.WitnessedCall.Quorum.book = true)
    (hr : PanZk.Zkvm.FpPcsLink.relocatable ridRecord PanZk.WitnessedCall.RecordBook.recordBook = true) :
    HasPublicHttps book cWordsDg where
  onlyQuorum := quorum_locations
  onlyRecord := in_range record_ids (fun _ h =>
    subprogram (List.mem_append_left _ (List.mem_append_right _ h)))
  onlyTree := own_program (subprogram (List.mem_append_right _ (List.mem_cons_self ..)))
  onlyRecLeaf := own_program (subprogram (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))))
  onlyDataLeaf := own_program (subprogram (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))))
  onlyHttpHead := own_program (subprogram (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))))))
  onlyJsonExtract := own_program (subprogram (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))))))
  quorumMoves := hq
  recordMoves := hr

#assert_std_axioms all_ids agentFulfil_unique quorum_locations agentFulfil_hasPublicHttps
end PanZk.Zkvm.SolanaSquared.Sovereign.FulfilBook
