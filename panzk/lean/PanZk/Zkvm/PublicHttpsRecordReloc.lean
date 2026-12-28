-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.PublicHttpsReloc
namespace PanZk.Zkvm.SolanaSquared.PublicHttps

open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemDsl
open PanZk.Zkvm.FpPcsLink
open PanZk.Zkvm.SolanaSquared.Sovereign.FulfilBook

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

open PanZk.WitnessedCall.RecordBook

private theorem record_0 :
    checks ridRecord 5 (rootSrc) (region ridRecord (rootSrc)) = true := by
  dsimp only [rootSrc, SP.region]
  exact check_raw ridRecord 5 _ _ _ _ _ (by kernel_decide)

private theorem record_1 :
    checks ridRecord 5 (kdfSrc) (region ridRecord (kdfSrc)) = true := by
  dsimp only [kdfSrc]
  exact check_raw ridRecord 5 _ _ _ _ _ (by kernel_decide)

private theorem record_2 :
    checks ridRecord 5 (recStartSrc) (region ridRecord (recStartSrc)) = true := by
  dsimp only [recStartSrc]
  exact check_raw ridRecord 5 _ _ _ _ _ (by kernel_decide)

private theorem record_3 :
    checks ridRecord 5 (chunkSrc) (region ridRecord (chunkSrc)) = true := by
  dsimp only [chunkSrc]
  exact check_raw ridRecord 5 _ _ _ _ _ (by kernel_decide)

private theorem record_4 :
    checks ridRecord 5 (recEndSrc) (region ridRecord (recEndSrc)) = true := by
  dsimp only [recEndSrc]
  exact check_raw ridRecord 5 _ _ _ _ _ (by kernel_decide)

theorem record_moves : relocatable ridRecord recordBook = true := by
  change ([rootSrc, kdfSrc, recStartSrc, chunkSrc, recEndSrc] : List SemSrc).all (fun s => checks ridRecord 5 s (region ridRecord s)) = true
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨record_0, record_1, record_2, record_3, record_4, True.intro⟩

#assert_std_axioms record_moves

end PanZk.Zkvm.SolanaSquared.PublicHttps
