-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredSbpfEvidenceAsksHash
import PanZk.Zkvm.SolanaSquaredSbpfEvidenceAsksRegion
import PanZk.Zkvm.SolanaSquaredSbpfEvidenceFuel

/-! Extract the tape from a successful region 38 walk and the region 7
call made by the same run of the evidence book. -/

namespace PanZk.Zkvm.SolanaSquared.SbpfEvidence

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SolanaSquared.Book
open PanZk.Zkvm.SbpfWordSem (domCalls)

set_option autoImplicit false

variable {mem : Heap} {sponge : SpongeRel}

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem asks_provides :
    Provides (fun r => BookSem sbpfEvidenceBook mem sponge r ∧ r.fuelIn.toNat < 2 ^ 31)
      38 0 (AsksOk mem (2 ^ 31)) := by
  have walk := provides_fuel_of_bwp (mem := mem) (sponge := sponge) (P := AsksOk mem)
    (rid := 38) (name := "asks") (nc := 0) (prog := asks)
    (by change asksSrc ∈ outerSrcs; simp [outerSrcs])
    (by decide +kernel) AsksOk.mono (fun _ ih => asks_bwp ih)
  exact fun r h ok idEq len => AsksOk.mono h.2 (walk r h.1 ok idEq len)

/-- The two logged calls of `runOne` suffice. Both refer to a single
heap, with the relocation base carried only by the machine call. -/
theorem runOne_tape {H : Comp} {Q : Asked} (hs : IsComp H Q sponge)
    {base off n fi a fo gi ret go : Word} (even : base.getLsbD 0 = false)
    (pos : 0 < n.toNat) (limit : fi.toNat < 2 ^ 31)
    (walk : BookSem sbpfEvidenceBook mem sponge
      ⟨38#64, base + off, base + off + (n - 1#64), fi, a, fo, 0#64, []⟩)
    (hash : BookSem sbpfEvidenceBook mem sponge
      ⟨7#64, 0#64, n, gi, ret, go, 0#64, [off, domCalls, 0#64, 0#64, 0#64, base]⟩) :
    ∃ t, RunTape H mem base off n (H (recAt mem (base + ret)) ⟨n, domCalls, 0#64, 0#64⟩) t :=
  AsksOk.bind (asks_provides _ ⟨walk, limit⟩ rfl rfl rfl)
    (codeHash_provides hs _ hash rfl rfl rfl) even pos

#assert_std_axioms asks_provides runOne_tape

end PanZk.Zkvm.SolanaSquared.SbpfEvidence
