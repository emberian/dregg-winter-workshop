-- SPDX-License-Identifier: Apache-2.0 OR MIT
import Dreggference.Finality.EthStep
import Dsig.Sidecar.Bls.Verify

/-!
# The Ethereum update's aggregate claim, discharged by the sidecar BLS circuits

`EthStep.step_sound` leaves one hypothesis: the update's aggregate claim (`EthStep.Claim`) over
the three groups the Step publishes, the signing committee's root `r`, the participation bits and
the signing root `m`. The sidecar lane's two circuits (the key proof and the pairing proof,
`Dsig.Sidecar.Bls.Accepts`) establish it:

* the key proof's copies are the committee's 512 keys, copy `i`'s inclusion bit is bit `i` of
  the published bits, so the keys it aggregates are `participants c bits`;
* the pairing proof hashes the 32 bytes of `m`;
* the receiver recomputes `c.root sha` from the 512 public keys and the committee's aggregate key
  and compares it with `r`.

`claim_of_accepts` turns that into `Claim bls r bits m`, and `stepCircuit_bls` makes a satisfying
Step trace with such proofs on its published words an `EthereumChain.Step bls`: the update's BLS
check is a proof. `EndoG1` (the key circuit's subgroup test gives `[r] P = O`) is discharged by
`DsigReal.Bls12381Group.endoG1` (Mathlib's group law of `E1`), which this project does not import.
-/

namespace Dreggference.Finality.EthBls

open Ssz EthereumChain EthSlab EthStep

set_option autoImplicit false

/-- **The sidecar circuits discharge the claim.** -/
theorem claim_of_accepts (hE : Dsig.Bls12381.EndoG1) {r m : Word} {bits : Quorum.Bitmap}
    {c : Committee} {σ : Bytes} (hroot : c.root sha = r)
    (h : Dsig.Sidecar.Bls.Accepts m.toList (participants c bits) σ) :
    Claim bls r bits m :=
  ⟨c, σ, hroot, Dsig.Sidecar.Bls.accepts_sound hE h⟩

/-- **An update with its BLS proofs is a light-client `Step` under `bls`.** A trace satisfying
the update circuit, a committee whose SSZ root is the published signer root, and the sidecar's
key and pairing proofs on that committee's keys at the published participation bits, the
published signing root and a signature `σ`, make the trace a `Step bls`. -/
theorem stepCircuit_bls (hE : Dsig.Bls12381.EndoG1) (n : Network) (dom : Word) (e0 : Nat)
    (hdom : ∀ e, e0 ≤ e → n.domainAt e = dom) (he0 : 32 * e0 + 1 < 2 ^ 64)
    (pubIo : List (BitVec 64)) (w : Nat → BitVec 64) (h : (stepCircuit dom e0).Sat pubIo w)
    {c : Committee} {σ : Bytes} (hc : c.root sha = wordOf w signerG)
    (ha : Dsig.Sidecar.Bls.Accepts (wordOf w msgG).toList (participants c (bitsOf w)) σ) :
    Step bls n (stateOf w sIn) (updateOf w σ) (stateOf w sOut) :=
  stepCircuit_sound bls n dom e0 hdom he0 pubIo w h hc (Dsig.Sidecar.Bls.accepts_sound hE ha)

end Dreggference.Finality.EthBls
