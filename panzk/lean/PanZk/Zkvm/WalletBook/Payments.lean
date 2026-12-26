-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.WalletBook.Sound

/-!
# A payment in the wallet book

A receiver knows the old wallet and the leg. A moving leg leaves that wallet
unchanged and has signatures at a quorum of distinct positions of the current
keyset. The only hash assumption is about the queries for this trace and leg.
-/

namespace PanZk.Zkvm.WalletBook

open SemVmLinks SolanaSquared.Book
open HiddenSponge (turbo)
open PanZk.Bushel.GuardedWallet (Policy State moving spend_needs_quorum)
open PanZk.Bushel.PqSmartWallet (Approval mldsa65 quorum_sound)
open PanZk.Bushel.PqQuorumWallet

set_option autoImplicit false

variable {T : Trace} {P : Policy} {s : State} {tx key com vk inst : Dg}
  {d0 a d1 nonce slot : Word}

local notation "blocks" => legOf tx key com d0 a d1 (commit turbo P s) vk inst nonce slot

/-- From the payment trace to ML-DSA-65 byte signatures. A position counts
once even if several signatures were supplied for it. -/
theorem Wired.payment
    (wire : Wired T (chain turbo blocks))
    (hp : P.Fits 32) (hs : s.Fits 32) (slots : s.slots.length = P.posters.length)
    (moves : moving (deltasOf d0 a d1) = true)
    (nb : ¬ Broken turbo (walletAsked T P s blocks)) :
    s.frozen = false ∧ com = commit turbo P s ∧
      ∃ ap : Approval, s.keyset.k ≤ ap.length ∧ (ap.map Prod.fst).Nodup ∧
        ∀ p ∈ ap, ∃ pk sig, p.2 = pk ++ sig ∧ pk.length = 1952 ∧
          s.keyset.devices[p.1]? = some (deviceName pk) ∧
          mldsa65 pk (signedBytes (chain turbo blocks)) sig = true := by
  obtain ⟨t, m, ap, mk, post⟩ := (walletBook_for_wallet T P s tx key com d0 a d1
    vk inst nonce slot hp hs slots wire).resolve_right nb
  obtain ⟨_, live, signed, rfl⟩ := spend_needs_quorum mk moves
  obtain ⟨count, distinct, each⟩ := quorum_sound signed
  refine ⟨live, post.is, ap, count, distinct, fun p h => ?_⟩
  obtain ⟨dev, there, ok⟩ := each p h
  obtain ⟨pk, sig, bytes, len, name, valid⟩ := opened_iff.mp ok
  exact ⟨pk, sig, bytes, len, by rw [name, there], valid⟩

/-- Every set of fewer than the required number of positions misses at least
one signer. This also applies to a payout leg from a frozen vault. -/
theorem Wired.signer_outside
    (wire : Wired T (chain turbo blocks))
    (hp : P.Fits 32) (hs : s.Fits 32) (slots : s.slots.length = P.posters.length)
    (moves : moving (deltasOf d0 a d1) = true)
    (nb : ¬ Broken turbo (walletAsked T P s blocks))
    (held : List Nat) (few : held.length < s.keyset.k) :
    ∃ i pk sig, i ∉ held ∧ s.keyset.devices[i]? = some (deviceName pk) ∧
      mldsa65 pk (signedBytes (chain turbo blocks)) sig = true := by
  obtain ⟨_, _, ap, count, distinct, each⟩ := wire.payment hp hs slots moves nb
  apply Classical.byContradiction
  intro none
  have sub : ap.map Prod.fst ⊆ held := by
    intro i hi
    obtain ⟨p, h, rfl⟩ := List.mem_map.mp hi
    obtain ⟨pk, sig, _, _, member, valid⟩ := each p h
    exact Classical.byContradiction fun out => none ⟨_, pk, sig, out, member, valid⟩
  have size := List.Nodup.length_le_of_subset distinct sub
  rw [List.length_map] at size
  omega

#assert_std_axioms Wired.payment Wired.signer_outside

end PanZk.Zkvm.WalletBook
