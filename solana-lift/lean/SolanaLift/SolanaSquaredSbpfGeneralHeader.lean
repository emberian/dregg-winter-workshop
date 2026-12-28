-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.SolanaSquaredSbpfGeneralReceipt
import PanZk.Zkvm.SolanaSquaredSbpfEvidenceMachine
import PanZk.Zkvm.SolanaSquaredSbpfEvidenceAsksHash
import PanZk.Zkvm.SolanaSquaredSbpfEvidenceRows

/-! Region 25's header projects to the named image. The input length, touched
rows and call tape used below are read in the same memory as the sparse run. -/

namespace SolanaLift.SolanaSquared.SbpfGeneral

open Svm PanZk.Zkvm PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SolanaSquared.Book (Comp Asked IsComp Word Dg recAt)
open PanZk.Zkvm.SolanaSquared.SbpfEvidence

set_option autoImplicit false

variable {H : Comp} {Q : Asked} {mem : Heap} {sponge : SpongeRel} {base len dict : Word}
  {img hdr : List Word} {program : Dg}

theorem header_program (h : HeaderOk H mem base len img hdr dict program) :
    program = programOf H img := by
  have shape (i : Nat) (hi : i < 4) :
      img.getD (4 + i) 0#64 =
      [hdr.getD 1 0#64, hdr.getD 3 0#64, hdr.getD 2 0#64, hdr.getD 6 0#64].getD i 0#64 := by
    rw [← h.shape]
    simp [List.getD_eq_getElem?_getD, List.getElem?_take, hi, List.getElem?_drop]
  have v : img.getD 4 0#64 = hdr.getD 1 0#64 := shape 0 (by decide)
  have slots : img.getD 5 0#64 = hdr.getD 3 0#64 := shape 1 (by decide)
  have entry : img.getD 6 0#64 = hdr.getD 2 0#64 := shape 2 (by decide)
  have ro : img.getD 7 0#64 = hdr.getD 6 0#64 := shape 3 (by decide)
  have fst : headDgOf ((img.drop 8).take 8) = headDgOf (img.drop 8) := by
    simp [headDgOf, List.getD_eq_getElem?_getD]
  have snd : headDgOf (((img.drop 8).take 8).drop 4) = headDgOf (img.drop 12) := by
    simp [headDgOf, List.getD_eq_getElem?_getD, List.getElem?_drop]
  rw [h.digest, ← h.roots]
  unfold headerProgram programOf
  rw [v, slots, entry, ro, h.text, fst, snd]

theorem header_rows {ret : Word} (h : HeaderOk H mem base len img hdr dict program)
    (hs : IsComp H Q sponge) (run : SparseLifted mem sponge base ret) :
    let rows := dictRowsFrom mem dict 0 (hdr.getD 18 0#64).toNat
    rows.Pairwise (fun a b => a.addr.toNat < b.addr.toNat) ∧ RowRange len rows := by
  have off : dict = base + (mem (base + 9#64)).2 := by
    rw [h.dictAt, h.header]
    exact congrArg (base + ·) (heapWords_getD mem base 31 9 (by decide)).2
  have n : hdr.getD 18 0#64 = (mem (base + 9#64)).1 := by
    rw [h.header]
    exact (heapWords_getD mem base 31 9 (by decide)).1
  have size : len = (mem (base + 20#64)).2 := by
    have at4 := congrArg (fun xs : List Word => xs.getD 4 0#64) h.config
    have v : hdr.getD 41 0#64 = len := by
      simpa [List.getD_eq_getElem?_getD, List.getElem?_drop] using at4
    rw [← v, h.header]
    exact (heapWords_getD mem base 31 20 (by decide)).2
  rw [size]
  exact run.rows hs off n

def callAt (mem : Heap) (dict : Word) (hdr : List Word) (len cu : Word)
    (t : List SbpfWordSem.CallRecord) : Call :=
  ⟨len, dictRowsFrom mem dict 0 (hdr.getD 18 0#64).toNat, t, cu⟩

/-- Both digests come from the region summaries. There is no requirement
that the sparse machine fetch any particular opcode or account. -/
def receiptOfHeader {ret cu : Word} {rows calls : Dg} {t : List SbpfWordSem.CallRecord}
    {env : ExecEnv} (d : DeployedSparse env)
    (h : HeaderOk H mem base len img hdr dict program) (length : img.length = 18)
    (run : SparseLifted mem sponge base ret)
    (tape : RunTape H mem base (hdr.getD 44 0#64) (hdr.getD 45 0#64) calls t)
    (words : dgToDig rows = SbpfSparseSound.rowChain (compToH H) 0 SbpfChipletSound.zeroD
      (dictRowsFrom mem dict 0 (hdr.getD 18 0#64).toNat))
    (root : recAt mem (base + ret) = executionRootSpec H program rows calls
      (hdr.getD 39 0#64) len cu (hdr.getD 18 0#64)) :
    Receipt H mem sponge (callAt mem dict hdr len cu t) where
  base := base
  ret := ret
  img := img
  len := length
  even := h.even
  ran := run
  rows := by unfold callAt; dsimp only; rw [dictRowsFrom_length]; exact BitVec.isLt _
  cells := tape.sized.1
  small := tape.sized.2
  root := by
    have callsD : calls = digToDg (SbpfHost.tapeD (compToH H) t) :=
      tape.digest (d.statement (callAt mem dict hdr len cu t)) rfl
    dsimp only [callAt]
    rw [root, header_program h, h.imageStk, ← words, digToDg_dgToDig, callsD,
      dictRowsFrom_length, BitVec.ofNat_toNat, BitVec.setWidth_eq]

#assert_std_axioms header_program header_rows receiptOfHeader

end SolanaLift.SolanaSquared.SbpfGeneral
