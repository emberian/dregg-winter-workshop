-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.MlDsaBook.Sound
import PanZk.Zkvm.WalletBook.Inputs
import PanZk.Zkvm.WalletBook.Leg
import PanZk.Zkvm.WalletBook.QuorumRegion
import PanZk.Zkvm.WalletBook.SlotsRegion
import PanZk.Zkvm.WalletBook.Guard
import PanZk.Zkvm.WalletBook.Release
import PanZk.Zkvm.WalletBook.Climb
import PanZk.Zkvm.WalletBook.Form
import PanZk.Zkvm.WalletBook.Devices
import PanZk.Zkvm.WalletBook.Poster
import PanZk.Zkvm.WalletBook.Guardians

/-!
# Soundness of the ML-DSA wallet book

* `walletBook_sound` composes the signature verifier and all wallet regions.
  A successful run opens a leg and authorizes a transition of **every** wallet
  standing at its old commitment (`Says`). An unchanged field can stay hidden.
* `walletBook_accepted` starts from the state-entry circuit and linked lanes,
  with the two hash contracts derived from their actual Keccak ports.
* `walletBook_for_wallet` starts with an externally given wallet and leg.
  Its exception is a collision or zero digest on a finite list of queries.
-/

namespace PanZk.Zkvm.WalletBook

open SemVmRegionsEmit SemVmRegionsEmit.SemReg SemVmRefine SemBookWP SemVmState
open SolanaSquared.Book (Word Dg Comp Asked IsComp Broken Native)
open MlDsaBook
open PanZk.Bushel.PqQuorumWallet (Says pq BookSound)

set_option autoImplicit false
set_option maxRecDepth 4096

/-- The dynamic dispatch in region zero checks the lower bound 24. The three
step regions all have one contract. No other region above that bound occurs
in the book, and the same contract is required for the whole upper range. -/
def walletContracts (H : Comp) (Q : Asked) : BookContracts walletBook := fun i =>
  if i = 0 then legC H Q
  else if i ≤ 16 then mldsaRegionContract i
  else if 24 ≤ i then stepC H Q
  else match i with
    | 17 => quorumC H Q
    | 18 => slotsC H Q
    | 19 => guardC H Q
    | 20 => releaseC
    | 21 => climbC
    | 22 => formC H Q
    | _ => kidsC H Q

variable {H : Comp} {Q : Asked} {sponge : SpongeRel}

theorem walletRegions_satisfy (hs : IsComp H Q sponge) (hp : IsPerm sponge) (nb : ¬ Broken H Q) :
    ∀ src ∈ walletBook.srcs, RegionSatisfiesContract walletBook sponge (walletContracts H Q) src := by
  let K := walletContracts H Q
  have sigs : ∀ i, 1 ≤ i → i ≤ 16 → K i = mldsaRegionContract i := by
    intro i lo hi
    simp only [K, walletContracts, if_neg (show i ≠ 0 by omega), if_pos hi]
  have steps : ∀ i, 24 ≤ i → K i = stepC H Q := by
    intro i lo
    simp only [K, walletContracts, if_neg (show i ≠ 0 by omega),
      if_neg (show ¬ i ≤ 16 by omega), if_pos lo]
  simp only [walletBook, List.forall_mem_cons, List.forall_mem_append]
  refine ⟨leg_region hs nb K rfl rfl steps, mldsaRegions_satisfy hp K sigs, ?_⟩
  exact ⟨quorum_region hs K rfl rfl,
    slots_region hs K rfl,
    guard_region hs K rfl rfl,
    release_region K rfl rfl rfl,
    climb_region K rfl rfl,
    form_region hs K rfl rfl,
    kids_region (H := H) (Q := Q) K rfl rfl,
    byDevices_region hs nb K rfl rfl rfl,
    byPoster_region hs nb K rfl rfl rfl,
    byGuardians_region hs nb K rfl rfl rfl rfl,
    fun _ h => absurd h List.not_mem_nil⟩

/-- The entry only accepts a leg digest. Every transition it authorizes for
the old wallet yields the advertised new commitment. The returned cell contains
a pointer to that same digest and the empty output list. -/
theorem walletBook_sound (hs : IsComp H Q sponge) (hp : IsPerm sponge) (nb : ¬ Broken H Q)
    {mem : Heap} {rec : SRec} (run : BookSem walletBook mem sponge rec)
    (entry : rec.region = 0#64) (ok : rec.status = 0#64)
    {d : Dg} (carry : rec.carry = d.words) :
    Says H Q pq d ∧ hashRec mem (mem rec.ret).1 = d.words ∧ (mem rec.ret).2 = 0#64 := by
  have valid := prove_sembook_sound walletBook 0 walletBook_anchors_ok sponge (walletContracts H Q)
    (walletRegions_satisfy hs hp nb) mem rec run entry ok
  change legC H Q mem rec.arg0 rec.arg1 rec.carry rec.ret at valid
  exact valid d carry

/-- The public statement at the trace boundary, including the settled root. -/
theorem walletBook_accepted {T : SemVmLinks.Trace} {d : Dg} (h : Accepted Q T d)
    (nb : ¬ Broken HiddenSponge.turbo Q) :
    Says HiddenSponge.turbo Q pq d ∧ entrySettledRoots.map T.entry = d.words := by
  obtain ⟨hs, hp, rec, run, entry, ok, carry, settled⟩ := h.execution
  obtain ⟨says, same, _⟩ := walletBook_sound hs hp nb run entry ok carry
  exact ⟨says, settled.trans same⟩

/-- The native-verifier premise needed by the frozen-vault interface is now
receipt of a linked wallet trace for each leg accepted under this key. -/
theorem walletBook_bookSound {M : Type} {N : Native M} {X : Dg}
    (nb : ¬ Broken HiddenSponge.turbo Q)
    (traces : ∀ d, N.proves X d = true → ∃ T, Accepted Q T d) :
    BookSound HiddenSponge.turbo Q pq N X := by
  intro d checked
  obtain ⟨T, h⟩ := traces d checked
  exact (walletBook_accepted h nb).1

/-- A receiver can take the old wallet and a concrete leg as inputs. No
abstract coverage premise is needed for this form of the result. -/
theorem walletBook_for_wallet : Authorizes :=
  accepted_authorizes (fun h nb => (walletBook_accepted h nb).1)

#assert_std_axioms walletRegions_satisfy walletBook_sound walletBook_accepted
  walletBook_bookSound walletBook_for_wallet

end PanZk.Zkvm.WalletBook
