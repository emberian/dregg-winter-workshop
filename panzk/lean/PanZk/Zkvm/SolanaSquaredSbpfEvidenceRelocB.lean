-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredSbpfEvidenceReloc1
import PanZk.Zkvm.SolanaSquaredSbpfEvidenceReloc2
import PanZk.Zkvm.SolanaSquaredSbpfEvidenceReloc3
import PanZk.Zkvm.SolanaSquaredSbpfEvidenceReloc4
import PanZk.Zkvm.SolanaSquaredSbpfEvidenceReloc5
import PanZk.Zkvm.SbpfSparseSound.WholeBook

namespace PanZk.Zkvm.SolanaSquared.SbpfEvidence

open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SbpfChiplets (rOpTab rDecode opTable ctlOf opTabProg)
open PanZk.Zkvm.SbpfSparse (rOpen sparseEntrySrc sparseCallBook)
open PanZk.Zkvm.SbpfChipletSound (B64 wp_treadW4 opTable_norm opTable_row opTable_length)
open PanZk.Zkvm.FpPcsLink (shifted)

set_option autoImplicit false
set_option Elab.async false

private theorem reloc_opTab_ok :
    oneRegionCheck false (SemM.regionC rOpTab "sbpf_op_table" 1 1 opTabProg) = true := by
  rw [opTabProg_eq]
  exact opTab_oneRegionCheck opTable

theorem repeatedSparse_tail_ok : ∀ s ∈ sparseCallBook.srcs.drop 1, oneRegionCheck false s = true := by
  have h : sparseCallBook.srcs.drop 1 =
      [SbpfChiplets.src SbpfChiplets.rAlu "sbpf_alu" SbpfChiplets.aluProg,
       SbpfChiplets.src SbpfChiplets.rShift "sbpf_shift" SbpfChiplets.shiftProg,
       SbpfSparse.sparseCallSrc,
       SbpfChiplets.src SbpfChiplets.rMul "sbpf_mul" SbpfChiplets.mulProg,
       SbpfChiplets.src SbpfChiplets.rMem "sbpf_mem" SbpfChiplets.memProg,
       SbpfSparse.touchedSrc,
       SbpfSparse.tapeHashSrc,
       SbpfChiplets.src SbpfChiplets.rBranch "sbpf_branch" SbpfChiplets.branchProg,
       SbpfSparse.sparseDecodeSrc,
       SemM.regionC SbpfChiplets.rOpTab "sbpf_op_table" 1 1 SbpfChiplets.opTabProg,
       SbpfChiplets.src SbpfChiplets.rDiv "sbpf_div" SbpfChiplets.divProg,
       SbpfChiplets.src SbpfChiplets.rEndian "sbpf_endian" SbpfChiplets.endianProg,
       SbpfChiplets.src SbpfChiplets.rMemSplit "sbpf_mem_split" SbpfChiplets.memSplitProg,
       SbpfChiplets.src SbpfChiplets.rRodata "sbpf_rodata" SbpfChiplets.rodataProg,
       SbpfSyscalls.sysSrc,
       SbpfSyscalls.sysCopySrc,
       SbpfSyscalls.sysCmpSrc,
       SbpfSyscalls.sysRetSrc,
       SemM.regionC SbpfSyscalls.rRec "sbpf_rec" 1 SbpfSyscalls.sysCarry SbpfCallRegions.recProg,
       SemM.regionC SbpfCallRegions.rRecChunk "sbpf_rec_chunk" 1 SbpfSyscalls.sysCarry SbpfCallRegions.recChunkProg,
       SemM.regionC SbpfCallRegions.rRecBytes "sbpf_rec_bytes" 1 SbpfSyscalls.sysCarry SbpfCallRegions.recBytesProg,
       SemM.regionC SbpfCallRegions.rRecEnd "sbpf_rec_end" 1 SbpfSyscalls.sysCarry SbpfCallRegions.recEndProg,
       SbpfSparse.openSrc] := rfl
  rw [h]
  refine List.forall_mem_cons.2 ⟨reloc_alu_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨reloc_shift_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨reloc_sparseCall_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨reloc_mul_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨reloc_mem_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨reloc_touched_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨reloc_tapeHash_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨reloc_branch_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨reloc_decode_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨reloc_opTab_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨reloc_div_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨reloc_endian_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨reloc_memSplit_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨reloc_rodata_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨reloc_sys_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨reloc_sysCopy_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨reloc_sysCmp_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨reloc_sysRet_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨reloc_rec_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨reloc_recChunk_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨reloc_recBytes_ok, ?_⟩
  refine List.forall_mem_cons.2 ⟨reloc_recEnd_ok, ?_⟩
  exact List.forall_mem_cons.2 ⟨reloc_open_ok, fun _ h => absurd h List.not_mem_nil⟩

theorem repeatedSparse_mem_ok (s : SemSrc) (hs : s ∈ repeatedSparse.srcs) :
    (decide (s.regionId < 24) &&
     (!(BitVec.ofNat 64 s.regionId == 0#64) || s.ncarry == 0) &&
     (s.ops.all callsHaveCarry) &&
     FpPcsLink.checksD [4, 8, 10, 16] 0 24 s (FpPcsLink.regionRaw 0 s)) = true := by
  simp only [repeatedSparse, List.mem_cons] at hs
  rcases hs with rfl | htl
  · have h := repeatedSparse_head_ok
    unfold oneRegionCheck at h
    simp only [↓reduceIte, Bool.true_or, Bool.and_true, Bool.and_eq_true] at h ⊢
    exact ⟨⟨⟨h.1.1.1, h.1.1.2⟩, h.1.2⟩, h.2⟩
  · have h := repeatedSparse_tail_ok s htl
    unfold oneRegionCheck at h
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_or, Bool.and_eq_true] at h ⊢
    exact ⟨⟨⟨h.1.1.1.1, h.1.1.1.2⟩, h.1.2⟩, h.2⟩

theorem repeatedSparse_regionIds_lt : ∀ s ∈ repeatedSparse.srcs, s.regionId < 24 := by
  intro s hs
  have h := repeatedSparse_mem_ok s hs
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.1.1

theorem relocate_mem_regionId_lt : ∀ s ∈ FpPcsLink.relocate 0 repeatedSparse, s.regionId < 24 := by
  intro s hs
  unfold FpPcsLink.relocate at hs
  obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hs
  unfold FpPcsLink.region
  rw [sp_regionC_regionId, Nat.zero_add]
  exact repeatedSparse_regionIds_lt t ht

theorem repeatedEntry_cost (x : SemSrc) : (repeatedEntry x).cost = x.cost := rfl

theorem relocate_mem_cost : ∀ s ∈ FpPcsLink.relocate 0 repeatedSparse, 1 ≤ s.cost ∧ s.cost < 2 ^ 64 := by
  intro s hs
  unfold FpPcsLink.relocate at hs
  obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hs
  unfold FpPcsLink.region
  rw [sp_regionC_cost]
  simp only [repeatedSparse, List.mem_cons] at ht
  rcases ht with rfl | htail
  · rw [repeatedEntry_cost]
    exact SbpfSparseSound.sparseCallBook_costs sparseEntrySrc (by
      show sparseEntrySrc ∈ sparseCallBook.srcs
      simp only [sparseCallBook, List.cons_append]
      exact List.mem_cons_self)
  · exact SbpfSparseSound.sparseCallBook_costs t (List.mem_of_mem_drop htail)

theorem sbpfEvidenceBook_costs : ∀ src ∈ sbpfEvidenceBook.srcs, 1 ≤ src.cost ∧ src.cost < 2 ^ 64 := by
  intro src hs
  simp only [sbpfEvidenceBook, List.mem_append] at hs
  rcases hs with h | h
  · exact relocate_mem_cost src h
  · have hm := (outerSrcs_meta src h).2.2.1
    rw [hm]; decide

theorem repeatedSparse_relocatableZero :
    FpPcsLink.relocatableZero [4, 8, 10, 16] repeatedSparse = true := by
  rw [FpPcsLink.relocatableZero_eq_raw]
  unfold FpPcsLink.relocatableZeroRaw
  rw [repeatedSparse_len, List.all_eq_true]
  intro s hs
  have h := repeatedSparse_mem_ok s hs
  simp only [Bool.and_eq_true] at h
  exact h.2

/-- No operation in `repeatedSparse` ever calls a region with zero carried words. -/
theorem repeatedSparse_noCallZero :
    repeatedSparse.srcs.all (fun s => s.ops.all callsHaveCarry) = true := by
  rw [List.all_eq_true]
  intro s hs
  have h := repeatedSparse_mem_ok s hs
  simp only [Bool.and_eq_true] at h
  exact h.1.2

theorem repeatedSparse_zero_ncarry :
    ∀ u ∈ repeatedSparse.srcs, BitVec.ofNat 64 u.regionId = 0#64 → u.ncarry = 0 := by
  intro u hu heq
  have h := repeatedSparse_mem_ok u hu
  simp [heq] at h
  exact h.1.1.2

end PanZk.Zkvm.SolanaSquared.SbpfEvidence
