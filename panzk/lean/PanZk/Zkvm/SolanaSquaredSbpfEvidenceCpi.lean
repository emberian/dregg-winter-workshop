-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SbpfSystemTransferSound
import PanZk.Zkvm.SolanaSquaredSbpfEvidenceRows

/-!
# The checked transfer inside a lifted sparse execution

The count and tape pointer are the two words of header cell 22. The
dictionary at header cell 9 proves that every access except the amount
itself precedes the System account. Together with `Gap.runtime_input`
this permits the native owner bytes in the runtime serialization.
-/
namespace PanZk.Zkvm.SolanaSquared.SbpfEvidence.SystemCpi

open PanZk.Zkvm.SemBookWP PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SbpfChipletSound (Stmt Touched heapCells rec4)
open PanZk.Zkvm.SbpfSparseSound (sparseRoot sparseBlocks sparseCallBook_run_sound)
open PanZk.Zkvm.SolanaSquared.Book (Word Comp Asked IsComp)
open PanZk.Zkvm.FpPcsLink (shifted)

set_option autoImplicit false

variable {mem : Heap} {sponge : SpongeRel} {base ret : Word} {H : Comp} {Q : Asked}

theorem region_wp {C : SRec → Prop} : RegionBWP mem sponge C 13 check (Post mem) :=
  fun len a b c => check_wp len a b c

private theorem final_pair (m : Heap) (dict : Word) (i k : Nat) :
    dictRowsFrom m dict i (k+2) = dictRowsFrom m dict i k ++
      [dictRowAt m dict (i+k), dictRowAt m dict (i+k+1)] := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih =>
    rw [dictRowsFrom, ih, dictRowsFrom, List.cons_append,
      show i+1+k = i+(k+1) by omega]

def addr (m : Heap) (dict i : Word) : Word := (m (dict + (i <<< 1))).1 &&& ~~~7#64

/-- Exactly the two comparisons on the last two dictionary rows. -/
structure LastTwo (m : Heap) (dict n : Word) : Prop where
  enough : 2 ≤ n.toNat
  penultimate : (addr m dict (n - 2#64)).toNat < 0x400000000 + 8 + 2 * 10336
  amount : addr m dict (n - 1#64) = BitVec.ofNat 64 (0x400000000 + 16 + 3 * 10336)

theorem gap_of_rows {st : Stmt} {dict n : Word} (run : SparseLifted mem sponge base ret)
    (hs : IsComp H Q sponge) (hd : dict = base + (mem (base + 9#64)).2)
    (hn : n = (mem (base + 9#64)).1) (rows : st.dict = dictRowsFrom mem dict 0 n.toNat)
    (tests : LastTwo mem dict n) : Gap st := by
  have two := tests.enough
  refine ⟨rows.symm ▸ run.sorted hs hd hn, ?_⟩
  let k := n.toNat - 2
  have he : n.toNat = k+2 := by omega
  rw [rows, he, final_pair]
  refine ⟨_, _, _, rfl, ?_, ?_⟩
  · have e : BitVec.ofNat 64 (0+k) = n - 2#64 := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_sub_of_le (show 2#64 ≤ n from BitVec.le_def.mpr two), BitVec.toNat_ofNat]
      change _ = n.toNat - 2
      have := n.isLt
      omega
    have h := tests.penultimate
    rw [← e] at h
    exact h
  · have e : BitVec.ofNat 64 (0+k+1) = n - 1#64 := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_sub_of_le (show 1#64 ≤ n from BitVec.le_def.mpr (show 1 ≤ n.toNat by omega)), BitVec.toNat_ofNat]
      change _ = n.toNat - 1
      have := n.isLt
      omega
    have h := tests.amount
    rw [← e] at h
    exact congrArg BitVec.toNat h

/-- Complete the verifier's statement with the rows and the record for
which it computed the root, including the real position in the caller. -/
def statement (m : Heap) (b : Word) (cs : List Word) (st : Stmt) : Stmt :=
  let header := m (b + 9#64)
  let tape := b + (m (b + 22#64)).1
  { st with dict := dictRowsFrom m (b + header.2) 0 header.1.toNat,
            tape := [record cs (m tape).2], exitCode := 0#64 }

/-- From the lifted derivation at the same base as the transfer check.
No execution or memory-invariance premise is needed. The hash alternative
is the one exposed by the sparse machine itself. -/
theorem checked_sparse {cs : List Word} {out : Word} (s : Stmt)
    (run : SparseLifted mem sponge base ret) (hs : IsComp H Q sponge)
    (checked : Post mem (base + (mem (base + 22#64)).1) (mem (base + 22#64)).2 cs out)
    (last : LastTwo mem (base + (mem (base + 9#64)).2) (mem (base + 9#64)).1)
    (size : (statement mem base cs s).Sized)
    (root : rec4 (shifted mem base) ret = sparseRoot (statement mem base cs s) (compToH H) (0#64,0#64,0#64,0#64)) :
    let st := statement mem base cs s
    let tape := mem (base + 22#64)
    (st.Proves ∧ Gap st ∧ heapCells mem (base + tape.1) tape.2.toNat = SbpfWordSem.tapeCells st.tape ∧
      (get cs 10).toNat + out.toNat = (get cs 8).toNat ∧
      (get cs 11).toNat = (get cs 9).toNat + out.toNat) ∨
      SbpfChipletSound.Clash (compToH H) sponge (sparseBlocks st (compToH H) (0#64,0#64,0#64,0#64)) := by
  have gap : Gap (statement mem base cs s) := gap_of_rows run hs rfl rfl rfl last
  obtain ⟨_, _, fuel, h⟩ := run
  exact (sparseCallBook_run_sound (isHash_of_isComp hs) _ size fuel h root).imp_left
    fun proves => ⟨proves, gap, checked.tape, checked.debit, checked.credit⟩

#assert_std_axioms region_wp gap_of_rows checked_sparse

end PanZk.Zkvm.SolanaSquared.SbpfEvidence.SystemCpi
