-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Finality.EthStep
import Dsig.Sidecar.Bls.Receive

/-!
# The Ethereum update's aggregate claim, discharged by the sidecar BLS circuits

`EthStep.step_sound` requires an aggregate signature on a particular committee's
participating keys. The Step publishes the signing committee's root `r`, the
participation bits and the signing root `m`. The sidecar lane's circuits
(`Dsig.Sidecar.Bls.Accepts`) supply the signature check:

* the epoch proof's copies are the committee's 512 keys, decoded once per sync-committee period
  into a committed table of points;
* the certificate proof's copy `i` reads row `i` of that table with bit `i` of the published bits
  as its inclusion bit, so the keys it aggregates are `participants c bits`;
* the pairing proof hashes the 32 bytes of `m`;
* the receiver recomputes `c.root sha` from the 512 public keys and the committee's aggregate key
  once per period and compares it with `r`.

`claim_of_accepts` turns that into `Claim bls r bits m`, and `stepCircuit_bls` makes a satisfying
Step trace with such proofs on its published words an `EthereumChain.Step bls`: the update's BLS
check is a proof. `EndoG1` (the key circuit's subgroup test gives `[r] P = O`) is discharged by
`DsigReal.Bls12381Group.endoG1` (Mathlib's group law of `E1`), which this project does not import.

`accepts_of_receive` preserves the actual committee and signature for `stepCircuit_bls`.
`claim_of_receive` projects to the existential claim used by the cycle. Once per period, the 512
keys and the aggregate key are public and hash to `r`, and the epoch proof holds on those keys
(`Dsig.Sidecar.Bls.EpochReceived`, Rust `bls12381::BlsEpoch::verify`, which returns the table's
commitment); per update, the certificate's proofs hold against that commitment with the
participation bits as inclusion bits (`Dsig.Sidecar.Bls.CertReceived`, Rust
`bls12381::BlsCertificate::verify_eth_claim`).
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
    Step bls n (stateOf w sIn) (updateOf w σ) c (stateOf w sOut) :=
  stepCircuit_sound bls n dom e0 hdom he0 pubIo w h hc (Dsig.Sidecar.Bls.accepts_sound hE ha)

open Dsig.Sidecar Dsig.Sidecar.Bls Dsig.Bls12381

/-- The committee's keys as a table, each with its participation bit. -/
def table (c : Committee) (bits : Quorum.Bitmap) : List (List UInt8 × Bool) :=
  (List.finRange 512).map fun i => ((c.keys i).toList, bits i)

/-- The committee's 512 keys, in committee order: the epoch's key table. -/
def keysOf (c : Committee) : List (List UInt8) := (List.finRange 512).map fun i => (c.keys i).toList

/-- The participation bits, in committee order: the certificate's inclusion bits. -/
def bitList (bits : Quorum.Bitmap) : List Bool := (List.finRange 512).map bits

theorem table_length (c : Committee) (bits : Quorum.Bitmap) : (table c bits).length = 512 := by
  simp [table]

/-- The table's included keys are the committee's participants. -/
theorem included_table (c : Committee) (bits : Quorum.Bitmap) :
    included (table c bits) = participants c bits := by
  simp [included, table, participants, Quorum.participants, Quorum.positions, List.filter_map,
    Function.comp_def]

/-- Keep the received signature and the committee that supplied the epoch keys.
The certificate must open the same committed table at the published participation bits. -/
theorem accepts_of_receive {m : Word} {bits : Quorum.Bitmap} {c : Committee}
    {sig : List UInt8} {T : Nat → Nat → Fp}
    (hsig : sig.length = 96) (he : EpochReceived (keysOf c) T)
    (hc : CertReceived T (bitList bits) m.toList sig) :
    Accepts m.toList (participants c bits) sig := by
  rw [← included_table]
  refine received_accepts (table := table c bits)
    (fun e he => by
      obtain ⟨i, -, rfl⟩ := List.mem_map.1 he
      simp)
    hsig ⟨T, ?_, ?_⟩
  · have : (table c bits).map (·.1) = keysOf c := by simp [table, keysOf]
    rw [this]; exact he
  · have : (table c bits).map (·.2) = bitList bits := by simp [table, bitList]
    rw [this]; exact hc

/-- **The aggregate claim from a period's epoch and an update's certificate.** If the committee
`c` hashes to `r`, the epoch proof was received on `c`'s keys with table commitment `T`, and the
update's certificate was received on `T` with the participation bits `bits`, the signature `sig`
and `H = hashToG2 m dstPop`, then `Claim bls r bits m`, the aggregate claim used by
`EthCycle.registered_step`.

Who discharges each hypothesis: `hr` the receiver, by computing `c.root sha` from the period's 512
keys and aggregate key once and comparing it with each update's Step words 34..41; `he` the epoch
proof, once per period (`bls12381::BlsEpoch::verify` on the 512 keys, which returns `T`'s
commitment); `hc` the certificate's proofs against that commitment, with the Step's words 42..49
as the bits and the receiver's own hash to the curve of words 50..57
(`bls12381::BlsCertificate::verify_eth_claim`), each up to its proof system's soundness error and
the table pin's; `hsig` the receipt's bytes; `hE` `DsigReal.Bls12381Group.endoG1`. -/
theorem claim_of_receive (hE : EndoG1) {r m : Word} {bits : Quorum.Bitmap} {c : Committee}
    {sig : List UInt8} {T : Nat → Nat → Fp}
    (hr : c.root sha = r) (hsig : sig.length = 96)
    (he : EpochReceived (keysOf c) T) (hc : CertReceived T (bitList bits) m.toList sig) :
    Claim bls r bits m :=
  claim_of_accepts hE hr (accepts_of_receive hsig he hc)

#assert_std_axioms claim_of_accepts stepCircuit_bls accepts_of_receive claim_of_receive

end Dreggference.Finality.EthBls
