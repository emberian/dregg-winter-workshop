-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.WitnessedCall.QuorumHash87
import PanZk.WitnessedCall.QuorumDecoded87

/-! # The signature region checks the decoded ML-DSA-87 predicate -/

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
open Dsig.Emit.MlDsa (q gamma1 gamma2 dBits Poly tab tab_getD ntt nttUpTo_congr ntt_eq_imp
  useHint sumRange zModQ rejNttPoly shake256 shakePad shakeAbsorb shakeSqueeze shake
  readBits keccakF zeroState xorBytes stateByte chunks)

set_option autoImplicit false
set_option maxRecDepth 4096

/-- Reuse the same successful execution, including its environment, for both
postconditions. Keeping the program abstract avoids evaluating its operations
when checking agreement of the two runs. -/
private theorem keepResult {α : Type} {mem : Heap} {sp : SpongeRel} {ok : SRec → Prop}
    {V : Nat → Word} {g : W .mask} {gv : Bool} {n : Nat} {es : ESt} {m : SemM α}
    {P : Prop} {post : α → Nat → ESt → Prop}
    (h : SemBWP mem sp ok V g gv n es m (fun _ _ _ => P))
    (next : P → SemBWP mem sp ok V g gv n es m post) :
    SemBWP mem sp ok V g gv n es m post :=
  ⟨fun len guard active agree status env =>
    (next (h.hold len guard active agree status env)).hold len guard active agree status env⟩

theorem sig87_region {book : SemBook} {sponge : SpongeRel} (K : BookContracts book)
    (h₁ : K 1 = spongeC) (h₄ : K 4 = nttsC_of 17 7856250 1048335) (h₆ : K 6 = chalC)
    (h₉ : K 9 = expandC_of 8 7) (h₁₂ : K 12 = ballC_of 60)
    (h₁₄ : K 14 = rowC_of 8 7 9216#64 896) (h₁₆ : K 16 = sig87C) (h₁₇ : K 17 = copiesC) :
    RegionSatisfiesContract book sponge K (SemM.regionC 16 "sig87" 1 4 signature) := by
  apply regionSatisfiesContract_of_bwp
  intro mem a0 a1 cs hcs V es₁ e0 e1 hvc
  rw [h₁₆]
  have hashes := signature_hashes (book := book) (sponge := sponge)
    K h₁ h₁₇ mem a0 a1 cs V es₁ e0 e1 hvc
  change SemBWP mem sponge (ContractCallOk (book := book) K mem) V ⟨6⟩ true 7 es₁ signature
    (fun _ _ _ => sig87C mem a0 a1 cs 0#64)
  refine keepResult hashes ?_
  rintro ⟨pin, ct⟩
  have decoded := signature_decoded (book := book) (sponge := sponge)
    K h₁ h₄ h₆ h₉ h₁₂ h₁₄ mem a0 a1 V es₁ e0 e1 ct
  exact decoded.weaken fun _ _ _ _ verified roots => ⟨pin, verified roots⟩

#assert_std_axioms sig87_region
end PanZk.WitnessedCall.Quorum
