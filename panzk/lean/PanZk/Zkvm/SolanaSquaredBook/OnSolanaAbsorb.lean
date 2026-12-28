-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredBook.OnSolanaKept
import PanZk.Zkvm.DirectoryWebAttestedChild.Keccak

/-!
# The records digest from the book's sponge

Use the same 17-word absorption loop as the signature book. It can be
placed at any unused region number. Keccak uses domain byte 1 and the
last permutation writes the four result words at stride eleven cells.
The entry must establish the exact padded array and number of blocks.
-/

namespace PanZk.Zkvm.SolanaSquared.Book.Keep

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.MlDsaBook (spongeSrcAt spongeC SpongeRuns wd arrBytes wordByte)
open PanZk.WitnessedCall.Quorum (padWith spongeRuns_absorb_pad)

set_option autoImplicit false

/-- Region 23 in the proposed span layout, with no change to the active book. -/
def absorbSrc := spongeSrcAt 23 "ssq_span_absorb"

theorem absorb_region {book : SemBook} {sp : SpongeRel} (hp : MlDsaBook.IsPerm sp)
    (K : BookContracts book) (at23 : K 23 = spongeC) :
    RegionSatisfiesContract book sp K absorbSrc :=
  MlDsaBook.sponge_regionAt hp K (id := 23) (by decide) _ at23

/-- Empty initial state, whole first word, absorb throughout, output pointer. -/
def carry (out : Word) : List Word := List.replicate 25 0#64 ++ [0#64, 0xFFFFFFFFFFFFFFFF#64, out]

private theorem runs {mem : Heap} {p n out ret : Word} (run : spongeC mem p n (carry out) ret)
    (nz : n ≠ 0#64) : SpongeRuns mem n.toNat (fun _ => 0#64) p false true out := by
  have half : ((carry out).getD 25 0#64).getLsbD 0 = false := by
    rw [carry, MlDsaBook.getD_append_r (by simp), List.length_replicate]
    change (0#64).getLsbD 0 = false
    decide
  have has : ((carry out).getD 26 0#64).getLsbD 0 = true := by
    rw [carry, MlDsaBook.getD_append_r (by simp), List.length_replicate]
    change (0xFFFFFFFFFFFFFFFF#64).getLsbD 0 = true
    decide
  have dest : (carry out).getD 27 0#64 = out := by
    rw [carry, MlDsaBook.getD_append_r (by simp), List.length_replicate]
    rfl
  have sc := run nz
  rw [half, has, dest] at sc
  obtain ⟨state, initial, step⟩ := sc
  refine ⟨state, fun i hi => ?_, step⟩
  rw [initial i hi]
  change (carry out).getD i 0#64 = 0#64
  rw [carry, MlDsaBook.getD_append_l (by simpa using hi), List.getD_eq_getElem?_getD,
    List.getElem?_replicate_of_lt (by omega), Option.getD_some]

/-- No bound on the number of sponge blocks other than fitting the word.
The 128-byte header with an empty write list still takes one permutation. -/
theorem absorbed {mem : Heap} {p n out ret : Word} (run : spongeC mem p n (carry out) ret)
    (d r c m : Dg) (es : List Entry) (six : ∀ e ∈ es, e.record.length = 6)
    (count : (128 + 193 * es.length) / 136 + 1 = n.toNat)
    (padded : ∀ i, i < 136 * n.toNat →
      (padWith 1 136 (keptBytes d r c m es)).getD i 0 = wordByte (wd mem p (i / 8)) (i % 8)) :
    kept d r c m es = dgOfBytes (arrBytes mem (out + w64 (11 * (n.toNat - 1))) 32) := by
  have nz : n ≠ 0#64 := by intro eq; rw [eq] at count; simp at count
  unfold kept keptDigest keccakDg
  rw [← DirectoryWebChild.keccak256_eq_keccak256Sponge]
  exact congrArg dgOfBytes (spongeRuns_absorb_pad (by omega) 1 (runs run nz) _
    (by rw [keptBytes_length _ _ _ _ _ six]; exact count) padded 32 (by decide))

#assert_std_axioms absorb_region absorbed

end PanZk.Zkvm.SolanaSquared.Book.Keep
