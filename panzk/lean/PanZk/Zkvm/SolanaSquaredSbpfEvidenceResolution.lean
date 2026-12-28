-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredSbpfEvidenceEntry
import PanZk.Zkvm.SolanaSquaredSbpfEvidenceProgram

/-! From the checked directory to the chain's named images. No ordering or
permutation of the advice is assumed. A strict gap excludes every named key.
For a positive lookup the caller also checks the returned pointer is nonzero. -/

namespace PanZk.Zkvm.SolanaSquared.SbpfEvidence

open PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SolanaSquared.Book

set_option autoImplicit false

variable {mem : Heap} {sponge : SpongeRel} {inst : Dg}

/-- All image numbers occur. Strictly increasing addresses rule out
repeating an image even when heap addresses are allowed to alias. -/
theorem DirectoryOk.covers {ret : Word} (ok : DirectoryOk mem 1#64 0#64 Dg.zero.words ret)
    {j : Word} (hj : j.toNat < (mem 12#64).1.toNat) :
    ∃ r : Word, 1 ≤ r.toNat ∧ r.toNat ≤ (mem 12#64).1.toNat ∧
      dirKey mem r = headDgAt mem (imageAtSpec (mem 12#64).2 j) := by
  let n := (mem 12#64).1.toNat
  let row := fun i => BitVec.ofNat 64 (i + 1)
  let f := fun i => (dirIndex mem (row i)).toNat
  have nat (i : Nat) (h : i < n) : (row i).toNat = i + 1 := by
    have lt : n < 2^64 := (mem 12#64).1.isLt
    rw [show row i = BitVec.ofNat 64 (i+1) from rfl, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have valid (i : Nat) (h : i < n) : DirectoryRow mem (row i) :=
    (ok.2 _ (by rw [nat i h]; exact Nat.succ_pos _) (by rw [nat i h]; exact h)).1
  have nd : ((List.range n).map f).Nodup := by
    rw [List.Nodup, List.pairwise_iff_getElem]
    intro i k hi hk lt
    simp only [List.length_map, List.length_range] at hi hk
    simp only [List.getElem_map, List.getElem_range, f]
    intro eq
    have a := valid i hi
    have b := valid k hk
    have ne := (ok.2 (row i) (by rw [nat i hi]; exact Nat.succ_pos _)
      (by rw [nat i hi]; exact hi)).2.2 (row k)
      (by rw [nat i hi, nat k hk]; exact Nat.succ_lt_succ lt) (by rw [nat k hk]; exact hk)
    apply ne.ne
    rw [a.key, b.key, a.ptr, b.ptr, BitVec.eq_of_toNat_eq eq]
  have sub : (List.range n).map f ⊆ List.range n := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
    exact List.mem_range.mpr (valid i (List.mem_range.mp hi)).bound
  obtain ⟨i, hi, eq⟩ := List.mem_map.mp (full_coverage nd sub (by simp) (List.mem_range.mpr hj))
  have h := List.mem_range.mp hi
  have idx : dirIndex mem (row i) = j := BitVec.eq_of_toNat_eq eq
  refine ⟨row i, by rw [nat i h]; exact Nat.succ_pos _, by rw [nat i h]; exact h, ?_⟩
  rw [(valid i h).key, (valid i h).ptr, idx]

theorem InGap.excludes {r j : Word} {key : Dg} (gap : InGap mem r key)
    (m : Manifest mem sponge inst) (hr : r.toNat ≤ (mem 12#64).1.toNat)
    (hj : j.toNat < (mem 12#64).1.toNat) : headDgAt mem (imageAtSpec (mem 12#64).2 j) ≠ key := by
  obtain ⟨i, lo, hi, eq⟩ := m.directory.covers hj
  rw [← eq]
  rcases Nat.lt_trichotomy i.toNat r.toNat with before | same | after
  · exact (((m.directory.2 i lo hi).2.2 r before hr).trans gap.1).ne
  · rw [BitVec.eq_of_toNat_eq same]
    exact gap.1.ne
  · have succ : (r + 1#64).toNat = r.toNat + 1 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]
      have := i.isLt
      omega
    rcases Nat.eq_or_lt_of_le (show (r + 1#64).toNat ≤ i.toNat by omega) with same | lt
    · rw [← BitVec.eq_of_toNat_eq same]
      exact Ne.symm gap.2.ne
    · have next := m.directory.2 (r + 1#64) (show 1 ≤ (r + 1#64).toNat by omega) (by omega)
      exact Ne.symm (gap.2.trans (next.2.2 i lt hi)).ne

structure NamedImage (mem : Heap) (sponge : SpongeRel) (key : Dg) (ptr : Word) : Prop where
  address : key = headDgAt mem ptr
  named : ∃ j : Word, j.toNat < (mem 12#64).1.toNat ∧ ptr = imageAtSpec (mem 12#64).2 j ∧
    NamedAt mem sponge (mem 13#64).2 j

theorem Manifest.image {r ptr : Word} {key : Dg} (m : Manifest mem sponge inst)
    (ok : ProgramOk mem r 0#64 key.words ptr) (nz : ptr ≠ 0#64) :
    NamedImage mem sponge key ptr := by
  have h : (dirKey mem r = key ∧ ptr = dirPtr mem r) ∨ (InGap mem r key ∧ ptr = 0#64) := ok.2
  obtain ⟨hit, result⟩ := h.resolve_right fun miss => nz miss.2
  have pos : 1 ≤ r.toNat := by
    apply Classical.byContradiction
    intro h
    have e : r = 0#64 := BitVec.eq_of_toNat_eq (show r.toNat = 0 by omega)
    have z : dirPtr mem 0#64 = 0#64 :=
      congrArg (fun xs => xs.getD 4 0#64) m.firstRow
    rw [e, z] at result
    exact nz result
  have row := (m.directory.2 r pos ok.1).1
  exact ⟨by rw [← hit, result, row.key], _, row.bound, result.trans row.ptr, m.names _ row.bound⟩

#assert_std_axioms DirectoryOk.covers InGap.excludes Manifest.image

end PanZk.Zkvm.SolanaSquared.SbpfEvidence
