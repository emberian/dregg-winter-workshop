-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredSbpfEvidenceLookup
import PanZk.Zkvm.SolanaSquaredSbpfEvidenceExecution

/-! Recover the checked program image and execution from the region records.
A later deployment cannot shadow even one image from the manifest. -/

namespace PanZk.Zkvm.SolanaSquared.SbpfEvidence

open PanZk.Zkvm.SemBookWP PanZk.Zkvm.SolanaSquared.Book

set_option autoImplicit false

variable {H : Comp} {Q : Asked} {mem : Heap} {sponge : SpongeRel}
  {inst root key : Dg} {row later ptr : Word}

/-- A nonzero later index in a successful lookup puts the key strictly
between two adjacent directory keys. The directory covers every image,
so this also excludes a hit anywhere in the original image array. -/
theorem Called.deployed_gap (m : Manifest mem sponge inst)
    (call : Called mem sponge 34 row later key.words ptr) (fresh : later ≠ 0#64) :
    InGap mem row key ∧
      ∀ j : Word, j.toNat < (mem 12#64).1.toNat →
        headDgAt mem (imageAtSpec (mem 12#64).2 j) ≠ key := by
  have ok := call.use (Provides.restrict program_provides
    (fun _ (h : BoundedCall mem sponge _) => h.1)) rfl
  have hit := ok.2
  rw [if_neg fresh] at hit
  have gap : InGap mem row key := hit.1
  exact ⟨gap, fun _ hj => gap.excludes m ok.1 hj⟩

/-- For a hit at genesis the hash queries are those of the very image
returned by region 34, even when the rows use a different order. -/
theorem Called.named_log (m : Manifest mem sponge inst)
    (call : Called mem sponge 34 row 0#64 key.words ptr) (present : ptr ≠ 0#64) :
    NamedImage mem sponge key ptr ∧ ProgramLogged sponge (heapWords mem ptr 9) := by
  have ok := call.use (Provides.restrict program_provides
    (fun _ (h : BoundedCall mem sponge _) => h.1)) rfl
  have hit := m.image ok present
  obtain ⟨j, _, atImage, named⟩ := hit.named
  refine ⟨hit, ?_⟩
  rw [atImage]
  exact named.1

/-- A region-25 receipt with an arbitrary exit code supplies both the
bounded subcall and a run on the shifted heap, at the same return
pointer. The exit code remains part of the digest at that pointer. -/
theorem MachineRunAt.sparse_receipt {base segs len cu changes exit : Word} {image : List Word}
    (m : MachineRunAt H Q mem sponge base segs len cu image changes exit)
    (tabs : OpTabBothOk mem (mem 14#64).1 (mem 14#64).2) :
    SparseRan mem sponge base m.ret ∧ SparseLifted mem sponge base m.ret ∧
      recAt mem (base + m.ret) = executionRootWithExitSpec H m.program m.rows m.calls
        (m.hdr.getD 39 0#64) len cu (m.hdr.getD 18 0#64) exit :=
  ⟨m.ran, m.checked.lift tabs m.ran, m.root⟩

#assert_std_axioms Called.deployed_gap Called.named_log MachineRunAt.sparse_receipt

end PanZk.Zkvm.SolanaSquared.SbpfEvidence
