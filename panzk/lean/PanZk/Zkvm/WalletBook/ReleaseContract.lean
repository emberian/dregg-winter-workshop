-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.WalletBook.Program
import PanZk.Zkvm.MlDsaBook.Rules
import PanZk.Bushel.PqQuorumWalletBook

/-! # The guardian release contract and the word join used by both schedule hashes -/

namespace PanZk.Zkvm.WalletBook

open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SemVmState
open PanZk.Zkvm.MlDsaBook
open PanZk.Zkvm.SolanaSquared.Book (Dg Word w64)
open PanZk.Bushel.PqSmartWallet (GuardianRec Release)
open PanZk.Bushel.GuardedWallet (GuardianFits releaseOk)
open PanZk.Bushel.PqQuorumWallet (dgN pq)

set_option autoImplicit false

/-- A release under the carried guardian's schedule for this lane. -/
def releaseC : RegionContract := fun _ _ lane cs _ =>
  ∀ g : GuardianRec, GuardianFits g →
    cs = (⟨w64 g.member, w64 g.chainId, w64 g.epoch, w64 g.count⟩ : Dg).words ++ (dgN g.root).words →
    ∃ r : Release, releaseOk pq.H g lane.toNat r = true

theorem bwp_acrossW {mem : Heap} {sponge : SpongeRel} {CallOk : SRec → Prop} {V : Nat → Word}
    {g : W .mask} {gVal : Bool} {n : Nat} {es : ESt}
    (k : Nat) {y x : W .u64} (hy : y.id < n) (hx : x.id < n) (hk : k ≤ 64 := by decide) :
    SemBWP mem sponge CallOk V g gVal n es (acrossW k y x) (fun o n' _ =>
      n < n' ∧ o.id < n' ∧ V o.id = (V y.id >>> (64 - k)) ^^^ (V x.id <<< k)) := by
  unfold acrossW
  mstep a ha
  mstep b hb
  refine (SemBWP.of_semWP (wp_xorW (by widx) (by widx))).weaken ?_
  intro o n' _ _ ⟨_, bo, _, ho⟩
  refine ⟨by omega, bo, ?_⟩
  have hs : UInt8.size = 256 := rfl
  rw [ho, ha, hb, UInt8.toNat_ofNat_of_lt' (by omega), UInt8.toNat_ofNat_of_lt' (by omega)]

#assert_std_axioms bwp_acrossW

end PanZk.Zkvm.WalletBook
