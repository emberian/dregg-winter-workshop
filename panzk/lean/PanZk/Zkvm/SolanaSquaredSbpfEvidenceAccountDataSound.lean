-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredSbpfEvidenceAccountBlocks
import PanZk.Zkvm.SolanaSquaredSbpfEvidenceAccountFirst
import PanZk.Zkvm.SolanaSquaredSbpfEvidenceInduction
/-! Successful calls to the emitted data regions, including every
continuation, return the recorded digest and the raw changed-cell count. -/

namespace PanZk.Zkvm.SolanaSquared.SbpfEvidence

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SolanaSquared.Book

set_option autoImplicit false

variable {mem : Heap} {sponge : SpongeRel}

theorem dataBlock_provides (hp : MlDsaBook.IsPerm sponge) :
    Provides (BookSem sbpfEvidenceBook mem sponge) 28 30 (DataBlockOk mem) :=
  provides_of_bwp (name := "data_block") (prog := dataBlock)
    (by change dataBlockSrc ∈ outerSrcs; simp [outerSrcs]) fun _ ih => dataBlock_bwp hp ih

theorem dataHead_provides (hp : MlDsaBook.IsPerm sponge) :
    Provides (BookSem sbpfEvidenceBook mem sponge) 27 1 (DataHeadOk mem) :=
  provides_of_bwp (name := "data_head") (prog := dataHead)
    (by change dataHeadSrc ∈ outerSrcs; simp [outerSrcs]) fun sub _ =>
      dataHead_bwp hp ((dataBlock_provides hp).restrict sub)

#assert_std_axioms dataBlock_provides dataHead_provides

end PanZk.Zkvm.SolanaSquared.SbpfEvidence
