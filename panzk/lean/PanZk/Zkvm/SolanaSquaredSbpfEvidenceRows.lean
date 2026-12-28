-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredSbpfEvidenceRoots
import PanZk.Zkvm.SbpfSparseSound.WholeBook

/-!
# The order of the touched addresses

The sparse dictionary region checks strict order on the aligned keys it reads.
Those keys are in the same heap cells as the addresses used by region 26 of the
outer book. No comparison of hashes or supposition about the after column is needed.
-/

namespace PanZk.Zkvm.SolanaSquared.SbpfEvidence

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SolanaSquared.Book (Word Comp Asked IsComp)
open PanZk.Zkvm.SbpfChipletSound
open PanZk.Zkvm.SbpfSparse (sparseCallBook)
open PanZk.Zkvm.SbpfSparseSound
open PanZk.Zkvm.FpPcsLink (shifted)

set_option autoImplicit false

private theorem address_at (mem : Heap) (p : Word) (m : Nat) (i k : Nat) (hk : k < m) :
    ((dictRowsFrom mem p i m)[k]'(by rw [dictRowsFrom_length]; exact hk)).addr =
      SbpfWordSem.alignW (mem (p + BitVec.ofNat 64 (2 * (i + k)))).1 := by
  induction m generalizing i k with
  | zero => omega
  | succ m ih =>
    cases k with
    | zero =>
      have two : BitVec.ofNat 64 i <<< 1 = BitVec.ofNat 64 (2 * i) := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
        omega
      simp only [dictRowsFrom, List.getElem_cons_zero, dictRowAt, two, Nat.add_zero]
      rfl
    | succ k =>
      simp only [dictRowsFrom, List.getElem_cons_succ]
      rw [ih (i + 1) k (by omega), show i + 1 + k = i + (k + 1) by omega]

private theorem order_of_rows {mem : Heap} {base p last : Word} {cfg : SbpfWordSem.Cfg}
    {rows : List Touched} {m : Nat} (len : rows.length = m)
    (order : rows.Pairwise (fun s t => s.addr.toNat < t.addr.toNat))
    (ok : ∀ k t, rows[k]? = some t → RowOk (shifted mem base) cfg p last k t) :
    (dictRowsFrom mem (base + p) 0 m).Pairwise (fun s t => s.addr.toNat < t.addr.toNat) := by
  have same (k : Nat) (hk : k < rows.length) :
      ((dictRowsFrom mem (base + p) 0 m)[k]'(by rw [dictRowsFrom_length, ← len]; exact hk)).addr =
        rows[k].addr := by
    obtain ⟨key, e, _, cell, _⟩ := ok k _ (List.getElem?_eq_getElem hk)
    rw [address_at _ _ _ _ _ (by omega), Nat.zero_add, BitVec.add_assoc, ← e]
    change SbpfWordSem.alignW ((shifted mem base) _).1 = _
    rw [cell]
  apply List.pairwise_iff_getElem.2
  intro i j hi hj lt
  rw [dictRowsFrom_length] at hi hj
  have hi' : i < rows.length := by omega
  have hj' : j < rows.length := by omega
  rw [same i hi', same j hj']
  exact List.pairwise_iff_getElem.1 order i j hi' hj' lt

/-- Even an empty dictionary is covered. The two words from header cell 9
are the row count and the offset of the first record relative to the sparse base. -/
theorem SparseLifted.sorted {mem : Heap} {sponge : SpongeRel} {base ret dict n : Word}
    {H : Comp} {Q : Asked} (run : SparseLifted mem sponge base ret) (hs : IsComp H Q sponge)
    (hd : dict = base + (mem (base + 9#64)).2) (hn : n = (mem (base + 9#64)).1) :
    (dictRowsFrom mem dict 0 n.toNat).Pairwise (fun s t => s.addr.toNat < t.addr.toNat) := by
  let m := shifted mem base
  rw [hd, hn]
  change (dictRowsFrom mem (base + (m 9#64).2) 0 (m 9#64).1.toNat).Pairwise _
  by_cases zero : (m 9#64).1 = 0#64
  · rw [zero]; exact List.Pairwise.nil
  have pos : 0 < (m 9#64).1.toNat := Nat.pos_of_ne_zero fun e => zero (BitVec.eq_of_toNat_eq e)
  have reg : ∀ {s : SemSrc} (i : Nat), sparseCallBook.srcs[i]? = some s → IsRegion sparseCallBook s :=
    fun _ h => sparse_region (List.mem_of_getElem? h)
  obtain ⟨fi, fo, fuel, ran⟩ := run
  obtain ⟨K, bound⟩ : ∃ K : Nat, K + 1 = 2 ^ 31 := ⟨2 ^ 31 - 1, by decide⟩
  have r : RunsTo sparseCallBook m sponge (K + 1) 0#64 23#64 9#64 [] ret :=
    ⟨sparseCallBook_plain, fi, fo, by omega, ran⟩
  have hash := isHash_of_isComp hs
  obtain ⟨header, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, touched, _⟩ :=
    sparse_entry_of_run hash (reg 0 rfl) r
  -- Only the memory sizes and gap flag of the configuration enter RowOk.
  let cfg : SbpfWordSem.Cfg :=
    ⟨.v0, 0#64, 0#64, (m 19#64).1.getLsbD 0, 0#64, 0#64,
      (m 19#64).2, (m 20#64).1, (m 20#64).2, 0#64⟩
  have lens := header.lens
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at lens
  have gap := fun h => stack_mask (header.gapped h) lens.1
  have fit : Fits cfg := ⟨lens.1, fun h => (gap h).1, lens.2.1, lens.2.2⟩
  obtain ⟨rows, len, _, _, order, ok⟩ :=
    touched_rows (prev := 0#64) hash fit (fun h => (gap h).2) rfl rfl rfl (reg 6 rfl) pos (touched zero)
  exact order_of_rows len order ok

#assert_std_axioms SparseLifted.sorted

end PanZk.Zkvm.SolanaSquared.SbpfEvidence
