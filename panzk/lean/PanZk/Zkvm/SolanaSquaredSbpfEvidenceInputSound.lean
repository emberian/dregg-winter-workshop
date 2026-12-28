-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredSbpfEvidenceInduction
import PanZk.Zkvm.SolanaSquaredSbpfEvidenceInputDistinct
import PanZk.Zkvm.SolanaSquaredSbpfEvidenceInputTouches

/-! From the actual successful region calls in the emitted book. Each
recursive edge is supplied by the induction on the finite derivation. -/

namespace PanZk.Zkvm.SolanaSquared.SbpfEvidence

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SolanaSquared.Book

set_option autoImplicit false

variable {mem : Heap} {sponge : SpongeRel} {H : Comp} {Q : Asked}

theorem provides_position :
    Provides (BookSem sbpfEvidenceBook mem sponge) 32 2 (PositionOk mem) :=
  provides_of_bwp (name := "position") (prog := position)
    (by change positionSrc ∈ outerSrcs; simp [outerSrcs]) fun _ ih => position_bwp ih

theorem provides_distinct :
    Provides (BookSem sbpfEvidenceBook mem sponge) 33 6 (DistinctOk mem) :=
  provides_of_bwp (name := "distinct") (prog := distinct)
    (by change distinctSrc ∈ outerSrcs; simp [outerSrcs]) fun _ ih => distinct_bwp ih

theorem provides_touches (hs : IsComp H Q sponge) :
    Provides (BookSem sbpfEvidenceBook mem sponge) 26 7 (TouchesOk H Q mem) :=
  provides_of_bwp (name := "touches") (prog := touches)
    (by change touchesSrc ∈ outerSrcs; simp [outerSrcs]) fun _ ih => touches_bwp hs ih

#assert_std_axioms provides_position provides_distinct provides_touches

end PanZk.Zkvm.SolanaSquared.SbpfEvidence
