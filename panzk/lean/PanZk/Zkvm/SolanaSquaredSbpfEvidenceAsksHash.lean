-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredSbpfEvidenceAsksTape
import PanZk.Zkvm.SolanaSquaredSbpfEvidenceLift

/-! The call from `runOne` to region 7. In the sparse book that slot holds
`tapeHashSrc`. Its carry ends in the relocation base, its input starts at
the relative tape pointer, and it hashes two cells per block. -/

namespace PanZk.Zkvm.SolanaSquared.SbpfEvidence

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SolanaSquared.Book
open PanZk.Zkvm.FpPcsLink (shifted)
open PanZk.Zkvm.SbpfWordSem (domCalls CallRecord tapeCells)
open PanZk.Zkvm.SbpfChipletSound (heapCells heapCells_length rec4 RunsTo Stmt)
open PanZk.Zkvm.SbpfSparse (sparseCallBook tapeHashAt)
open PanZk.Zkvm.SbpfSparseSound

set_option autoImplicit false

variable {H : Comp} {Q : Asked} {mem : Heap} {sponge : SpongeRel}

/-- The length bound used by the tape hash comes from the machine's own
header check at cell 22 (words 44 and 45). -/
theorem sparse_tape_bound (hs : IsComp H Q sponge) {a b fi ret fo : Word}
    (run : BookSem sparseCallBook mem sponge ⟨0#64, a, b, fi, ret, fo, 0#64, []⟩) :
    (mem 22#64).2.toNat < 2 ^ 31 := by
  have hr : RunsTo sparseCallBook mem sponge (fi.toNat + 1) 0#64 a b [] ret :=
    ⟨sparseCallBook_plain, fi, fo, Nat.lt_succ_self _, run⟩
  have h := (sparse_entry_of_run (isHash_of_isComp hs)
    (sparse_region (List.mem_of_getElem? (i := 0) rfl)) hr).1
  exact h.small _ (by simp)

/-- Region 7 at the arguments used by `runOne`, retaining the actual queries. -/
def CodeHashOk (H : Comp) (Q : Asked) (mem : Heap) : RegionPost := fun i n cs ret =>
  ∀ off base, i = 0#64 → cs = [off, domCalls, 0#64, 0#64, 0#64, base] →
    base.getLsbD 0 = false → 0 < n.toNat → n.toNat < 2 ^ 63 →
    let seed := (domCalls, 0#64, 0#64, 0#64)
    let cells := heapCells mem (base + off) n.toNat
    recAt mem (base + ret) = digToDg (cellChain (compToH H) seed cells) ∧
      ∀ x ∈ cellBlocks (compToH H) seed cells, Q (digToDg x.1) (digToDg x.2)

theorem codeHash_provides (hs : IsComp H Q sponge) :
    Provides (BookSem sbpfEvidenceBook mem sponge) 7 6 (CodeHashOk H Q mem) := by
  rintro ⟨rid, i, n, fi, ret, fo, status, cs⟩ run ok idEq _ off base hi carry even pos bound
  dsimp only at ok idEq hi carry ⊢
  subst rid i cs status
  have moved := FpPcsLink.relocate_zero_sound [4, 8, 10, 16] repeatedSparse sbpfEvidenceBook
    repeatedSparse_relocatableZero sbpfEvidenceBook_honly sbpfEvidenceBook_hdyn
    repeatedSparse_len_lt mem sponge _ run (.inl (by rw [repeatedSparse_len]; exact (by decide : 7 < 24))) even
  have sub : BookSem repeatedSparse (shifted mem base) sponge
      ⟨7#64, 0#64, n, fi, ret, fo, 0#64, [off, domCalls, 0#64, 0#64, 0#64]⟩ := by
    simpa [FpPcsLink.unmoved] using moved
  have hr : RunsTo sparseCallBook (shifted mem base) sponge (fi.toNat + 1) 7#64 0#64 n
      [off, domCalls, 0#64, 0#64, 0#64] ret :=
    ⟨sparseCallBook_plain, fi, fo, Nat.lt_succ_self _, repeatedSparse_sub_to_sparse sub (show 7#64 ≠ 0#64 by decide)⟩
  have src : sparseCallBook.srcs[7]? = some (tapeHashAt 7) := rfl
  obtain ⟨hd, hq⟩ := tapeHash_chain (isHash_of_isComp hs) (sparse_region (List.mem_of_getElem? src))
    (base := off) (d := (domCalls, 0#64, 0#64, 0#64)) pos bound hr
  have heap : heapCells (shifted mem base) off n.toNat = heapCells mem (base + off) n.toNat := by
    simp only [heapCells, shifted, BitVec.add_assoc]
  rw [heap] at hd hq
  have record : rec4 (shifted mem base) ret = dgToDig (recAt mem (base + ret)) := by
    unfold rec4 shifted recAt dgToDig
    rw [FpPcsLink.even_xor base ret even]
  rw [record] at hd
  refine ⟨congrArg digToDg hd, fun x hx => ?_⟩
  exact (hs (digToDg x.1) (digToDg x.2) (digToDg (compToH H x.1 x.2)) (hq x hx)).2

/-- The actual cells of the call tape, the two rent ABIs, and the digest
handed to `executionRoot`. The statement may be assembled later. -/
structure RunTape (H : Comp) (mem : Heap) (base off n : Word) (calls : Dg)
    (t : List CallRecord) : Prop where
  cells : heapCells mem (base + off) n.toNat = tapeCells t
  records : ∀ r ∈ t, RentRecord r
  digest : ∀ st : Stmt, st.tape = t → calls = digToDg (tapeDigest st (compToH H))

variable {base off n : Word} {calls : Dg} {t : List CallRecord}

theorem RunTape.length (h : RunTape H mem base off n calls t) :
    (tapeCells t).length = n.toNat := by
  rw [← h.cells, heapCells_length]

theorem RunTape.sized (h : RunTape H mem base off n calls t) :
    (tapeCells t).length < 2 ^ 64 ∧ ∀ r ∈ t, r.Small :=
  ⟨by rw [h.length]; exact n.isLt, fun r hr => (h.records r hr).small⟩

/-- In the machine's own address space the record cursor starts at `off`. -/
theorem RunTape.shiftedCells (h : RunTape H mem base off n calls t) :
    heapCells (shifted mem base) off n.toNat = tapeCells t := by
  rw [← h.cells]
  simp only [heapCells, shifted, BitVec.add_assoc]

theorem RunTape.terminator (h : RunTape H mem base off n calls t) :
    mem (base + off + (n - 1#64)) = (0#64, 0#64) := by
  have all := SbpfChipletSound.cellsAt_heapCells h.cells
  have count := h.length
  unfold tapeCells at all count
  have last := all.append.2.cons.1
  rw [List.length_append, List.length_singleton] at count
  have eq := congrArg (BitVec.ofNat 64) count
  rw [BitVec.ofNat_add, BitVec.ofNat_toNat, BitVec.setWidth_eq] at eq
  rw [← eq, BitVec.add_sub_cancel]
  exact last

/-- Join the two actual calls in `runOne`. Their arguments must agree on
the absolute address and count. The count includes the end marker. -/
theorem AsksOk.bind {a ret : Word}
    (walk : AsksOk mem (2 ^ 31) (base + off) (base + off + (n - 1#64)) [] a)
    (hash : CodeHashOk H Q mem 0#64 n [off, domCalls, 0#64, 0#64, 0#64, base] ret)
    (even : base.getLsbD 0 = false) (pos : 0 < n.toNat) :
    ∃ t, RunTape H mem base off n (H (recAt mem (base + ret)) ⟨n, domCalls, 0#64, 0#64⟩) t := by
  obtain ⟨t, cells, bound, records⟩ := walk.tape (Nat.le_refl _) pos
  have len : (tapeCells t).length = n.toNat := by rw [← cells, heapCells_length]
  obtain ⟨chain, _⟩ := hash off base rfl rfl even pos (by omega)
  rw [cells] at chain
  refine ⟨t, cells, records, fun st ht => ?_⟩
  unfold tapeDigest tapeChain
  rw [chain, ht, len, BitVec.ofNat_toNat]
  rfl

#assert_std_axioms sparse_tape_bound codeHash_provides RunTape.length RunTape.sized
  RunTape.shiftedCells RunTape.terminator AsksOk.bind

end PanZk.Zkvm.SolanaSquared.SbpfEvidence
