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

open PanZk.WitnessedCall.Quorum
open PanZk.Zkvm.MlDsaBook

private theorem quorum_0 :
    checks ridQuorum 18 (SemM.regionC 0 "pqtlsn_quorum" 1 0 entry) (region ridQuorum (SemM.regionC 0 "pqtlsn_quorum" 1 0 entry)) = true := by
  dsimp only [SemM.regionC]
  exact check_raw ridQuorum 18 _ _ _ _ _ (by kernel_decide)

private theorem quorum_1 :
    checks ridQuorum 18 (spongeSrc) (region ridQuorum (spongeSrc)) = true := by
  dsimp only [spongeSrc, spongeSrcAt, SemM.regionC]
  exact check_raw ridQuorum 18 _ _ _ _ _ (by kernel_decide)

private theorem quorum_2 :
    checks ridQuorum 18 (zetaSrc) (region ridQuorum (zetaSrc)) = true := by
  dsimp only [zetaSrc, SemM.regionC]
  exact check_raw ridQuorum 18 _ _ _ _ _ (by kernel_decide)

private theorem quorum_3 :
    checks ridQuorum 18 (nttSrc) (region ridQuorum (nttSrc)) = true := by
  dsimp only [nttSrc, SemM.regionC]
  exact check_raw ridQuorum 18 _ _ _ _ _ (by kernel_decide)

private theorem quorum_4 :
    checks ridQuorum 18 (SemM.regionC 4 "ntts87" 1 1 (nttsProg 17#64)) (region ridQuorum (SemM.regionC 4 "ntts87" 1 1 (nttsProg 17#64))) = true := by
  dsimp only [SemM.regionC]
  exact check_raw ridQuorum 18 _ _ _ _ _ (by kernel_decide)

private theorem quorum_5 :
    checks ridQuorum 18 (SemM.regionC 5 "range87" 1 0 (rangeProg 7856250#64 1048335#64)) (region ridQuorum (SemM.regionC 5 "range87" 1 0 (rangeProg 7856250#64 1048335#64))) = true := by
  dsimp only [SemM.regionC]
  exact check_raw ridQuorum 18 _ _ _ _ _ (by kernel_decide)

private theorem quorum_6 :
    checks ridQuorum 18 (chalSrc) (region ridQuorum (chalSrc)) = true := by
  dsimp only [chalSrc, SemM.regionC]
  exact check_raw ridQuorum 18 _ _ _ _ _ (by kernel_decide)

private theorem quorum_7 :
    checks ridQuorum 18 (unpackSrc) (region ridQuorum (unpackSrc)) = true := by
  dsimp only [unpackSrc, SemM.regionC]
  exact check_raw ridQuorum 18 _ _ _ _ _ (by kernel_decide)

private theorem quorum_8 :
    checks ridQuorum 18 (fieldSrc) (region ridQuorum (fieldSrc)) = true := by
  dsimp only [fieldSrc, SemM.regionC]
  exact check_raw ridQuorum 18 _ _ _ _ _ (by kernel_decide)

private theorem quorum_9 :
    checks ridQuorum 18 (SemM.regionC 9 "expand87" 1 7 (expandProg 7#64)) (region ridQuorum (SemM.regionC 9 "expand87" 1 7 (expandProg 7#64))) = true := by
  dsimp only [SemM.regionC]
  exact check_raw ridQuorum 18 _ _ _ _ _ (by kernel_decide)

private theorem quorum_10 :
    checks ridQuorum 18 (blockSrc) (region ridQuorum (blockSrc)) = true := by
  dsimp only [blockSrc, SemM.regionC]
  exact check_raw ridQuorum 18 _ _ _ _ _ (by kernel_decide)

private theorem quorum_11 :
    checks ridQuorum 18 (rejectSrc) (region ridQuorum (rejectSrc)) = true := by
  dsimp only [rejectSrc, SemM.regionC]
  exact check_raw ridQuorum 18 _ _ _ _ _ (by kernel_decide)

private theorem quorum_12 :
    checks ridQuorum 18 (ballSrc) (region ridQuorum (ballSrc)) = true := by
  dsimp only [ballSrc, SemM.regionC]
  exact check_raw ridQuorum 18 _ _ _ _ _ (by kernel_decide)

private theorem quorum_13 :
    checks ridQuorum 18 (hintSrc) (region ridQuorum (hintSrc)) = true := by
  dsimp only [hintSrc, SemM.regionC]
  exact check_raw ridQuorum 18 _ _ _ _ _ (by kernel_decide)

private theorem quorum_14 :
    checks ridQuorum 18 (SemM.regionC 14 "row87" 1 7 (rowProg 9216#64 896#64)) (region ridQuorum (SemM.regionC 14 "row87" 1 7 (rowProg 9216#64 896#64))) = true := by
  dsimp only [SemM.regionC]
  exact check_raw ridQuorum 18 _ _ _ _ _ (by kernel_decide)

private theorem quorum_15 :
    checks ridQuorum 18 (SemM.regionC 15 "mult87" 1 5 (multProg 7#64 9216#64)) (region ridQuorum (SemM.regionC 15 "mult87" 1 5 (multProg 7#64 9216#64))) = true := by
  dsimp only [SemM.regionC]
  exact check_raw ridQuorum 18 _ _ _ _ _ (by kernel_decide)

private theorem quorum_16 :
    checks ridQuorum 18 (SemM.regionC 16 "sig87" 1 4 signature) (region ridQuorum (SemM.regionC 16 "sig87" 1 4 signature)) = true := by
  dsimp only [SemM.regionC]
  exact check_raw ridQuorum 18 _ _ _ _ _ (by kernel_decide)

private theorem quorum_17 :
    checks ridQuorum 18 (SemM.regionC 17 "copies" 1 0 copies) (region ridQuorum (SemM.regionC 17 "copies" 1 0 copies)) = true := by
  dsimp only [SemM.regionC]
  exact check_raw ridQuorum 18 _ _ _ _ _ (by kernel_decide)

theorem quorum_moves : relocatable ridQuorum PanZk.WitnessedCall.Quorum.book = true := by
  change ([SemM.regionC 0 "pqtlsn_quorum" 1 0 entry, spongeSrc, zetaSrc, nttSrc, SemM.regionC 4 "ntts87" 1 1 (nttsProg 17#64), SemM.regionC 5 "range87" 1 0 (rangeProg 7856250#64 1048335#64), chalSrc, unpackSrc, fieldSrc, SemM.regionC 9 "expand87" 1 7 (expandProg 7#64), blockSrc, rejectSrc, ballSrc, hintSrc, SemM.regionC 14 "row87" 1 7 (rowProg 9216#64 896#64), SemM.regionC 15 "mult87" 1 5 (multProg 7#64 9216#64), SemM.regionC 16 "sig87" 1 4 signature, SemM.regionC 17 "copies" 1 0 copies] : List SemSrc).all (fun s => checks ridQuorum 18 s (region ridQuorum s)) = true
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨quorum_0, quorum_1, quorum_2, quorum_3, quorum_4, quorum_5, quorum_6, quorum_7, quorum_8, quorum_9, quorum_10, quorum_11, quorum_12, quorum_13, quorum_14, quorum_15, quorum_16, quorum_17, True.intro⟩

#assert_std_axioms quorum_moves

end PanZk.Zkvm.SolanaSquared.PublicHttps
