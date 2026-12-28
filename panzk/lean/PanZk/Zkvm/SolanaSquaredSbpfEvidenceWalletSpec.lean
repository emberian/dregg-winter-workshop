-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredSbpfEvidenceCommon
import PanZk.Zkvm.Ed25519Square
import PanZk.Zkvm.SbpfHostSound

/-! Contracts of the two wallet regions in the emitted evidence book. -/

namespace PanZk.Zkvm.SolanaSquared.SbpfEvidence

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SolanaSquared.Book
open PanZk.Zkvm.ProofFission.Book
open PanZk.Zkvm.MlDsaBook (vs)

set_option autoImplicit false

/-- Region 40 reads two four-word numbers, quotient then remainder.
The caller supplies the incoming carry of `addL`, which must be a bit.
The remainder need not be canonical. -/
def ReducesOk (mem : Heap) : RegionPost := fun ptr e cs ret =>
  e.toNat ≤ 1 → ret = 0#64 ∧
    let q := valN (heapWords mem ptr 2)
    let r := valN (heapWords mem (ptr + 2#64) 2)
    valN (cs.take 4) * valN (cs.drop 4) + e.toNat = q * Ed25519Square.p + r ∧
    r < 2 ^ 255

/-- The point test holds on the carried bytes, with the actual two-cell
root read by region 39. -/
def CurveOk (mem : Heap) : RegionPost := fun ptr _ cs ret =>
  ret = 0#64 ∧ Ed25519Square.isPoint (cs.flatMap SbpfHost.unspell) = true ∧
    Ed25519Square.shows (cs.flatMap SbpfHost.unspell) true
      (valN (heapWords mem ptr 2)) = true

theorem curveOk_of_root {mem : Heap} {ptr unused ret : Word} {cs : List Word}
    (hret : ret = 0#64)
    (root : let w := valN (heapWords mem ptr 2)
            w * w % Ed25519Square.p = Ed25519Square.side (Ed25519Square.low (cs.flatMap SbpfHost.unspell))) :
    CurveOk mem ptr unused cs ret := by
  have h : Ed25519Square.shows (cs.flatMap SbpfHost.unspell) true
      (valN (heapWords mem ptr 2)) = true := by
    simpa only [Ed25519Square.shows, ite_true, beq_iff_eq] using root
  exact ⟨hret, Ed25519Square.shows_sound h, h⟩

#assert_std_axioms ReducesOk CurveOk curveOk_of_root

end PanZk.Zkvm.SolanaSquared.SbpfEvidence
