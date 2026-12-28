-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredSbpfEvidenceAccountRead
import PanZk.Zkvm.SolanaSquaredSbpfEvidenceAccountAccess
import PanZk.Zkvm.SolanaSquaredSbpfEvidenceAccountFinish
import PanZk.Zkvm.SolanaSquaredSbpfEvidenceAccountEffects
import PanZk.Zkvm.SolanaSquaredSbpfEvidenceAccountDataSound

/-! A successful walk of region 31, parameterized by the contracts of
the program directory and wallet check. Each is required at the actual
arguments, with the full keys the book read. -/

namespace PanZk.Zkvm.SolanaSquared.SbpfEvidence

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SolanaSquared.Book

set_option autoImplicit false
set_option maxHeartbeats 1600000

variable {mem : Heap} {sponge : SpongeRel} {CallOk : SRec → Prop}

variable {H : Comp} {Q : Asked} {Program Curve : RegionPost}


theorem account_bwp (hs : IsComp H Q sponge) (hp : Provides CallOk 27 1 (DataHeadOk mem))
    (program : Provides CallOk 34 4 Program) (wallet : Provides CallOk 39 4 Curve)
    (ih : Provides CallOk 31 12 (AccountOk H Q mem Program Curve)) :
    RegionBWP mem sponge CallOk 12 account (AccountOk H Q mem Program Curve) := by
  intro V es i p cs _ ei ep hv
  rw [account_stages]
  refine (openAccount_bwp program ei ep hv).step ?_
  intro w m _ _ ⟨start,bw,v,rd,hw⟩
  refine (checkAccess_bwp wallet bw hw).step ?_
  intro a j _ le ⟨_,ba,ha,access⟩
  refine (checkImages_bwp hs hp (bw.mono le) hw ba ha rd access).step ?_
  intro x l _ le' ⟨_,bx,data,count⟩
  exact finishAccount_bwp hs ih (by omega) hv (bw.mono (by omega)) hw bx rd access data count

theorem account_provides (hs : IsComp H Q sponge) (hp : MlDsaBook.IsPerm sponge)
    (program : Provides (BookSem sbpfEvidenceBook mem sponge) 34 4 Program)
    (wallet : Provides (BookSem sbpfEvidenceBook mem sponge) 39 4 Curve) :
    Provides (BookSem sbpfEvidenceBook mem sponge) 31 12 (AccountOk H Q mem Program Curve) :=
  provides_of_bwp (name := "account") (prog := account)
    (by change accountSrc ∈ outerSrcs; simp [outerSrcs]) fun sub ih =>
      account_bwp hs ((dataHead_provides hp).restrict sub) (program.restrict sub) (wallet.restrict sub) ih

#assert_std_axioms dataBlock_provides dataHead_provides account_stages account_bwp account_provides

end PanZk.Zkvm.SolanaSquared.SbpfEvidence
