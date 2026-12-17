-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Finality.EthStep
import Dsig.Sidecar.Bls.Receive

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

`claim_of_receive` states the same claim from what the receiver checks: the 512 keys and the
aggregate key are public and hash to `r`, and the two proofs hold against the table of those keys
with the participation bits as inclusion bits, their public slots pinned as the verifier pins them
(`Dsig.Sidecar.Bls.receive_blsVerify`; Rust `bls12381::BlsAggregate::verify_eth_claim`).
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

open Dsig.Sidecar Dsig.Sidecar.Bls Dsig.Bls12381

/-- The committee's keys as a table, each with its participation bit. -/
def table (c : Committee) (bits : Quorum.Bitmap) : List (List UInt8 × Bool) :=
  (List.finRange 512).map fun i => ((c.keys i).toList, bits i)

theorem table_length (c : Committee) (bits : Quorum.Bitmap) : (table c bits).length = 512 := by
  simp [table]

/-- The table's included keys are the committee's participants. -/
theorem included_table (c : Committee) (bits : Quorum.Bitmap) :
    included (table c bits) = participants c bits := by
  simp [included, table, participants, Quorum.participants, Quorum.positions, List.filter_map,
    Function.comp_def]

/-- **The aggregate claim from a committee with public keys and the two BLS proofs.** If the
committee `c` hashes to `r` and a receiver of the two sidecar proofs holds them against the table
of `c`'s keys with the participation bits `bits` (`receive_blsVerify`'s hypotheses with
`H = hashToG2 m dstPop`), then `Claim bls r bits m`, the hypothesis of `step_sound` and
`stepBlocked_sound`.

Who discharges each hypothesis: `hr` the receiver, by computing `c.root sha` from the receipt's
512 keys and aggregate key and comparing it with the Step proof's public words 34..41; `hH` the
receiver, by its own hash to the curve of the public words 50..57; `hsig` the receipt's bytes;
the rest the key proof and the pairing proof (`receive_blsVerify`), up to their proof systems'
soundness error; `hE` `DsigReal.Bls12381Group.endoG1`. -/
theorem claim_of_receive (hE : EndoG1) {r m : Word} {bits : Quorum.Bitmap} {c : Committee}
    {sig : List UInt8} {kin pin : Nat → Fp} {hx hy : Fp2} {ax ay : Fp}
    (hr : c.root sha = r) (hsig : sig.length = 96)
    (hH : hashToG2 m.toList dstPop = .aff hx hy)
    (hk : (stack 512 Key.circuit Key.circuit.lgStride).Holds kin)
    (hones : ∀ i, i < 512 → kin (stackIdx (Key.circuit.lgStride 0) i 0) = 1)
    (hstart : Key.chainIns.map (Key.blk kin 0) = [1, 0, 0])
    (hlink : ∀ i, 1 ≤ i → i < 512 →
      Key.chainIns.map (Key.blk kin i) = Key.chainOuts.map (Key.blk kin (i - 1)))
    (hend : Key.chainOuts.map (Key.blk kin 511) = [0, ax, ay])
    (hkpin : ∀ i (hi : i < 512), PubPinned (Key.blk kin i) Key.pubSlots
      (keyPub (c.keys ⟨i, hi⟩).toList (bits ⟨i, hi⟩)))
    (hp : PairingCircuit.circuit.Holds pin)
    (hppin : PubPinned pin PairingCircuit.pubSlots (pairPub sig hx hy ax ay)) :
    Claim bls r bits m := by
  have hl := table_length c bits
  refine ⟨c, sig, hr, ?_⟩
  show blsVerify m.toList (participants c bits) sig = true
  rw [← included_table]
  refine receive_blsVerify hE (table := table c bits)
    (fun e he => by
      obtain ⟨i, -, rfl⟩ := List.mem_map.1 he
      simp)
    hsig (by rw [hl]; decide) hH (by rw [hl]; exact hk) (by rw [hl]; exact hones) hstart
    (by rw [hl]; exact hlink) (by rw [hl]; exact hend) (fun i hi => ?_) hp hppin
  rw [hl] at hi
  simpa [table] using hkpin i hi

end Dreggference.Finality.EthBls
