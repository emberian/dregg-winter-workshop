-- SPDX-License-Identifier: AGPL-3.0-or-later
import DsigReal.Bls12381Group
import Dsig.Tactics.StdAxioms
import Dsig.Tooth
import SolanaLift.Consensus.SpanFinality
import Dreggference.Finality.EthBls

/-!
# BLS-backed finality with the subgroup test proved

The two receiver libraries stay Mathlib-free. Here the group law supplies the
endomorphism implication. The Solana results keep all checkpoint, execution,
consensus, proof and collision conditions of the original implications. The
Ethereum receiver also gives a step for the *actual* committee and signature
whose sidecar proofs were checked.
-/

namespace DsigReal.BlsFinality

open DsigReal.Bls12381Group (endoG1)
open Dsig.Sidecar.Bls

set_option autoImplicit false

-- Keep the complete dependent statements (including implicit parameters) in sync
-- with the receiver libraries. Only the first argument is discharged here.
open SolanaLift.Consensus

/-- One received bank step agrees with the one-block Svm run up to the stated exceptions. -/
theorem slot_is_execution : type_of% (@Finality.slot_is_execution endoG1) :=
  @Finality.slot_is_execution endoG1

/-- The ordered bank steps of a seamed span agree with the Svm run up to the stated exceptions. -/
theorem span_is_execution : type_of% (@SpanFinality.span_is_execution endoG1) :=
  @SpanFinality.span_is_execution endoG1

/-- The span result from the receiver's seam check, retaining its explicit escape event. -/
theorem span_accepted_is_execution : type_of% (@SpanFinality.span_accepted_is_execution endoG1) :=
  @SpanFinality.span_accepted_is_execution endoG1

#assert_std_axioms slot_is_execution span_is_execution span_accepted_is_execution

private theorem no_empty_aggregate (msg sig : List UInt8) :
    Dsig.Bls12381.blsVerify msg [] sig = false := by
  unfold Dsig.Bls12381.blsVerify
  cases Dsig.Bls12381.decodeG2 sig <;> rfl

/-- Removing every signer precludes the received proof even for a nonempty epoch table. -/
#tooth no_empty_votor_certificate :
    ∀ (vs : List Solana.Votor.Voter) (bits : List Bool) (msg : List UInt8) (sig : Nat),
    Solana.Votor.select vs bits = [] →
    ¬ Received msg (Solana.Consensus.keyTable vs bits) (PanZk.Passkey.beBytes 96 sig) := by
  intro vs bits msg sig hnone h
  have keys : ∀ e ∈ Solana.Consensus.keyTable vs bits, e.1.length = 48 := by
    intro e he
    have hk : e.1 ∈ (Solana.Consensus.keyTable vs bits).map (·.1) := List.mem_map_of_mem he
    rw [Solana.Consensus.keyTable_keys] at hk
    obtain ⟨v, _, hv⟩ := List.mem_map.1 hk
    rw [← hv]
    exact PanZk.Passkey.Sha256Words.beBytes_length 48 _
  have verified := received_blsVerify endoG1 keys (PanZk.Passkey.Sha256Words.beBytes_length 96 sig) h
  rw [Solana.Consensus.included_keyTable, hnone, List.map_nil, no_empty_aggregate] at verified
  contradiction

section Ethereum

open Dreggference.Finality
open Ssz EthereumChain EthSlab EthStep

/-- The aggregate claim on the step's public words from accepted sidecar circuits. -/
theorem claim_of_accepts : type_of% (@EthBls.claim_of_accepts endoG1) :=
  @EthBls.claim_of_accepts endoG1

/-- The aggregate claim from the receiver's epoch and certificate checks. -/
theorem claim_of_receive : type_of% (@EthBls.claim_of_receive endoG1) :=
  @EthBls.claim_of_receive endoG1

/-- A satisfying step with accepted sidecar circuits executes the light-client transition. -/
theorem stepCircuit_bls : type_of% (@EthBls.stepCircuit_bls endoG1) :=
  @EthBls.stepCircuit_bls endoG1

/-- The step for the update carrying these exact signature bytes, with the
committee root, bitmap and signing root all read from the satisfying trace. -/
theorem stepCircuit_of_receive (n : Network) (dom : Word) (e0 : Nat)
    (hdom : ∀ e, e0 ≤ e → n.domainAt e = dom) (he0 : 32 * e0 + 1 < 2 ^ 64)
    (pubIo : List (BitVec 64)) (w : Nat → BitVec 64) (h : (stepCircuit dom e0).Sat pubIo w)
    {c : Committee} {sig : List UInt8} {T : Nat → Nat → Dsig.Bls12381.Fp}
    (hr : c.root sha = wordOf w signerG) (hsig : sig.length = 96)
    (he : EpochReceived (EthBls.keysOf c) T)
    (hc : CertReceived T (EthBls.bitList (bitsOf w)) (wordOf w msgG).toList sig) :
    Step bls n (stateOf w sIn) (updateOf w sig) c (stateOf w sOut) :=
  stepCircuit_bls n dom e0 hdom he0 pubIo w h hr (EthBls.accepts_of_receive hsig he hc)

/-- The blocked program registered by the recursive cycle checks the same update.
Every public group is read through the circuit's placement map. -/
theorem stepBlocked_of_receive (n : Network) (dom : Word) (e0 : Nat)
    (hdom : ∀ e, e0 ≤ e → n.domainAt e = dom) (he0 : 32 * e0 + 1 < 2 ^ 64)
    {cb : Dsig.Compiler.SlabCall.Circuit} (hb : stepBlocked dom e0 = some cb)
    (pubIo : List (BitVec 64)) (w : Nat → BitVec 64) (h : cb.Sat pubIo w)
    {c : Committee} {sig : List UInt8} {T : Nat → Nat → Dsig.Bls12381.Fp}
    (hr : c.root sha = wordOf (fun i => w (place i)) signerG) (hsig : sig.length = 96)
    (he : EpochReceived (EthBls.keysOf c) T)
    (hc : CertReceived T (EthBls.bitList (bitsOf fun i => w (place i)))
      (wordOf (fun i => w (place i)) msgG).toList sig) :
    Step bls n (stateOf (fun i => w (place i)) sIn) (updateOf (fun i => w (place i)) sig) c
      (stateOf (fun i => w (place i)) sOut) :=
  stepBlocked_sound bls n dom e0 hdom he0 hb pubIo w h hr
    (accepts_sound endoG1 (EthBls.accepts_of_receive hsig he hc))

/-- Clearing all participation bits refutes the aggregate claim even before quorum is tested. -/
#tooth no_empty_ethereum_claim : ∀ r m : Word, ¬ Claim bls r (fun _ => false) m := by
  rintro r m ⟨c, sig, _, ok⟩
  have empty : participants c (fun _ => false) = [] := by
    simp [participants, Quorum.participants, Quorum.positions]
  unfold bls at ok
  rw [empty, no_empty_aggregate] at ok
  contradiction

#assert_std_axioms claim_of_accepts claim_of_receive stepCircuit_bls stepCircuit_of_receive stepBlocked_of_receive
#assert_std_axioms no_empty_votor_certificate no_empty_ethereum_claim

end Ethereum
end DsigReal.BlsFinality
