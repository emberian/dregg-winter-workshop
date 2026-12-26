-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.WalletBook.Program
import PanZk.Zkvm.MlDsaBook.Ntt
import PanZk.Bushel.PqQuorumWalletBook

/-!
# The interface between the wallet's entry and its three step regions

The entry authenticates both outer commitments and the root table. A step need only
open the pieces it uses. It works for *every* wallet standing at the first commitment.
-/

namespace PanZk.Zkvm.WalletBook

open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SemVmState
open PanZk.Zkvm.MlDsaBook
open PanZk.Zkvm.SolanaSquared.Book
open PanZk.Bushel.PqSmartWallet (Approval)
open PanZk.Bushel.GuardedWallet (Policy State Move makes)
open PanZk.Bushel.PqQuorumWallet

set_option autoImplicit false

def restOf (s : State) : Dg :=
  ⟨w64 s.keysetEpoch, w64 s.freezeEpoch, if s.frozen then 1#64 else 0#64, w64 s.slots.length⟩

def stepWords (d : Dg) (funds : Bool) (slot : Word)
    (policy keys slots rest keys' slots' rest' : Dg) : List Word :=
  d.words ++ ([maskOf funds, slot] ++ (policy.words ++ (keys.words ++ (slots.words ++
    (rest.words ++ (keys'.words ++ (slots'.words ++ rest'.words)))))))

def stepC (H : Comp) (Q : Asked) : RegionContract := fun mem _ _ cs _ =>
  RootsOk mem cRoots →
  ∀ (d : Dg) (funds : Bool) (slot : Word) (P : Policy) (s : State) (keys' slots' rest' : Dg),
    Stands H Q P s (commit H P s) →
    cs = stepWords d funds slot (chain H (policyBlocks H P)) (chain H (keysetBlocks s.keyset))
      (chain H (s.slots.flatMap (slotBlocks H))) (restOf s) keys' slots' rest' →
    ChainIn H Q Dg.zero [chain H (policyBlocks H P), keys', slots', rest', walletTag] →
    ∃ (t : State) (m : Move) (ap : Approval),
      makes pq P slot.toNat (signedBytes d) funds s m ap = some t ∧
      Stands H Q P t (chain H [chain H (policyBlocks H P), keys', slots', rest', walletTag])

theorem digestAt_bwp {mem : Heap} {sponge : SpongeRel} {CallOk : SRec → Prop}
    {V : Nat → Word} {g : W .mask} {gVal : Bool} {n : Nat} {es : ESt}
    {p : W .u64} {k : Nat} (hp : p.id < n) :
    SemBWP mem sponge CallOk V g gVal n es (digestAt p k) (fun o n' _ => n ≤ n' ∧ o.Lt n' ∧
      (gVal = true → o.v V = recAt mem (V p.id + w64 k))) := by
  unfold digestAt
  refine (SemBWP.of_semWP (wp_addKW hp)).step ?_
  intro a n₁ _ l₁ ⟨_, ha, _, he⟩
  refine (readD_bwp ha).weaken ?_
  intro o n₂ _ l₂ ⟨_, ho, hv⟩
  exact ⟨Nat.le_trans l₁ l₂, ho, fun t => by rw [hv t, he]; rfl⟩

#assert_std_axioms digestAt_bwp

end PanZk.Zkvm.WalletBook
