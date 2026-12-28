-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.WitnessedCall.QuorumEntrySound

/-! # From a signature contract to the quorum

The entry checks the statement and distinct seat pins and counts verified
signers. The book-level result here takes the signature region as a premise.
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

private theorem regions {book : SemBook} {H : Comp} {Q : Asked} {sponge : SpongeRel}
    (hp : IsPerm sponge) (hs : IsComp H Q sponge)
    (K : BookContracts book)
    (h0 : K 0 = quorumContracts H Q 0)
    (h1 : K 1 = spongeC)
    (h2 : K 2 = zetaC)
    (h3 : K 3 = nttC)
    (h4 : K 4 = nttsC_of 17 7856250 1048335)
    (h5 : K 5 = rangeC_of 7856250 1048335)
    (h6 : K 6 = chalC)
    (h7 : K 7 = unpackC)
    (h8 : K 8 = fieldC)
    (h9 : K 9 = expandC_of 8 7)
    (h10 : K 10 = blockC)
    (h11 : K 11 = rejectC)
    (h12 : K 12 = ballC_of 60)
    (h13 : K 13 = hintC)
    (h14 : K 14 = rowC_of 8 7 9216#64 896)
    (h15 : K 15 = multC_of 7 9216#64)
    (h16 : K 16 = sig87C)
    (h17 : K 17 = copiesC)
    (sig : RegionSatisfiesContract book sponge K
      (SemM.regionC 16 "sig87" 1 4 signature)) :
    ∀ src ∈ Quorum.book.srcs, RegionSatisfiesContract book sponge K src := by
  have cons {x : SemSrc} {xs : List SemSrc}
      (head : RegionSatisfiesContract book sponge K x)
      (tail : ∀ src ∈ xs, RegionSatisfiesContract book sponge K src) :
      ∀ src ∈ x :: xs, RegionSatisfiesContract book sponge K src := by
    intro src hsrc
    rcases List.mem_cons.mp hsrc with rfl | h
    · exact head
    · exact tail src h
  unfold Quorum.book
  refine cons (quorumEntry_region hs K h0 h1 h2 h16) ?_
  refine cons (sponge_region hp K h1) ?_
  refine cons (zeta_region K h2) ?_
  refine cons (ntt_region K h3) ?_
  refine cons (ntts_region_of K "ntts87" 17#64 7856250 1048335 h3 h4 h5) ?_
  refine cons (range_region_of K "range87" 7856250#64 1048335#64 (by decide) h5) ?_
  refine cons (chal_region K h6) ?_
  refine cons (unpack_region K h7 h8) ?_
  refine cons (field_region K h8) ?_
  refine cons (expand_region_of K "expand87" 8 7 (by decide) (by decide) (by decide) h1 h9 h10) ?_
  refine cons (block_region K h10 h11) ?_
  refine cons (reject_region K h11) ?_
  refine cons (ball_region_of 60 (by decide) K h12) ?_
  refine cons (hint_region K h13) ?_
  refine cons (row_region_of K "row87" 8 7 9216#64 896 h7 h13 h14 h15) ?_
  refine cons (mult_region_of K "mult87" 7 9216#64 (by decide) h15) ?_
  refine cons (sig) ?_
  refine cons (copies_region K h17) ?_
  intro _ h
  exact False.elim (List.not_mem_nil h)

theorem quorumBook_regions_of_signature {book : SemBook} {H : Comp} {Q : Asked} {sponge : SpongeRel}
    (hp : IsPerm sponge) (hs : IsComp H Q sponge)
    (sig : RegionSatisfiesContract book sponge (quorumContracts H Q)
      (SemM.regionC 16 "sig87" 1 4 signature)) :
    ∀ src ∈ Quorum.book.srcs, RegionSatisfiesContract book sponge (quorumContracts H Q) src := by
  exact regions hp hs (quorumContracts H Q) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl sig

#assert_std_axioms quorumBook_regions_of_signature
end PanZk.WitnessedCall.Quorum
