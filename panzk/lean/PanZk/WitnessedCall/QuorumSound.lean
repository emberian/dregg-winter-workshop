-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.WitnessedCall.QuorumSigSound
import PanZk.WitnessedCall.QuorumRegions
import PanZk.WitnessedCall.QuorumFacts

/-!
# Soundness of `PanZk.WitnessedCall.Quorum.book` (ML-DSA-87 `(t, N)` pqtlsn quorum)

Establishes `quorumBook_sound`: every non-trapping `BookSem Quorum.book` execution at entry
region `0` under `IsPerm sponge` and `IsComp H Q sponge` certifies a strict-majority `(t, N)`
ML-DSA-87 quorum of distinct pinned seats signing the 408-byte formatted `SharedRelayed`
statement, with the returned root equal to the H chain digest over `(N, t, 0, 0)`
and the 13 message blocks. The signature statement is on decoded inputs and the
verifier bounds sampling to two blocks. The theorem is conditional on the supplied
sponge relations and a successful execution.

-/

namespace PanZk.WitnessedCall.Quorum

open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemVmRegionsEmit.SemReg
open PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SemVmState
open PanZk.Zkvm.MlDsaBook
open PanZk.Zkvm.ProofFission.Book (valN Below)
open PanZk.Zkvm.SolanaSquared.Book (Word Dg DW Comp Asked IsComp w64 recAt readD hashD readD_bwp allocD_bwp hashD_bwp)
open PanZk.Bushel.PqSmartWallet (Bytes)
open PanZk.Bushel.PqQuorumWallet (dgB dgB_inj)

set_option autoImplicit false
set_option maxRecDepth 4096

theorem quorumBook_regions {H : Comp} {Q : Asked} {sponge : SpongeRel}
    (hp : IsPerm sponge) (hs : IsComp H Q sponge) :
    ∀ src ∈ Quorum.book.srcs, RegionSatisfiesContract Quorum.book sponge (quorumContracts H Q) src := by
  exact quorumBook_regions_of_signature (book := Quorum.book) hp hs
    (sig87_region (book := Quorum.book) (quorumContracts H Q) rfl rfl rfl rfl rfl rfl rfl rfl)

/-- **Whole-book soundness of `PanZk.WitnessedCall.Quorum.book`:** every non-trapping `BookSem`
execution at entry region `0` over a sponge satisfying `IsPerm` and `IsComp H Q` certifies a
strict-majority `(t, N)` ML-DSA-87 quorum (`1 ≤ t ≤ N ≤ 4`, `2t > N`) of distinct pinned seats
whose SHA3-256 pins hash under `"pqtlsn/seat-keys"` to the signed statement's `seat_keys`,
each verifying a decoded ML-DSA-87 signature on the exact 408-byte formatted `SharedRelayed` message,
with the returned root equal to the H chain digest over `(N, t, 0, 0)` and the message. -/
theorem quorumBook_sound {H : Comp} {Q : Asked} {sponge : SpongeRel}
    (hp : IsPerm sponge) (hs : IsComp H Q sponge)
    {mem : Heap} {rec : SRec}
    (hsem : BookSem Quorum.book mem sponge rec)
    (hentry : rec.region = 0#64) (hok : rec.status = 0#64) :
    quorumContracts H Q 0 mem rec.arg0 rec.arg1 rec.carry rec.ret :=
  prove_sembook_sound Quorum.book 0 quorumBook_anchors_ok sponge (quorumContracts H Q)
    (quorumBook_regions hp hs) mem rec hsem hentry hok

#assert_std_axioms quorumFacts_eq quorumEntry_region quorumBook_anchors_ok quorumBook_regions quorumBook_sound

end PanZk.WitnessedCall.Quorum
