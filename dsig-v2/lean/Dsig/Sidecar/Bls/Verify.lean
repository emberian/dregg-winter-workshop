import Dsig.Sidecar.Bls.Key
import Dsig.Sidecar.Bls.PairingCircuit

/-!
# `Dsig.Sidecar.Bls.Verify` — BLS12-381 aggregate verification from the two sidecar circuits

`Accepts msg keys sig` is what a verifier holding two sidecar proofs knows, besides the proof
systems' soundness:

* the key proof: `n ≥ 1` stacked copies of `Key.circuit` hold, every block's one is pinned
  (`hones`), the running sum starts at the identity and each copy's chain-in is the previous
  copy's chain-out (the chain pin, `Dsig.Sidecar.Succinct` chained copies), and the last copy's
  chain-out is the affine point `apk` (the chain pin's end values);
* the pairing proof: `PairingCircuit.circuit` holds, its `apk` slots are that same `apk`, its
  `H` slots are `hashToG2 msg dstPop` (the verifier computes it from the message), and its
  public signature bits spell `sig`;
* `keys` are the key copies' public 48-byte keys whose inclusion bit is set, in order.

`accepts_sound`: given `Dsig.Bls12381.EndoG1` (the key circuit's `G1` test implies `[r] P = O`;
proved from Mathlib's group law of `E1` in `DsigReal.Bls12381Group.endoG1`, and
`DsigReal.Bls.accepts_sound` states this theorem without the hypothesis),
`Accepts msg keys sig → blsVerify msg keys sig = true`, through
`Dsig.Bls12381.blsVerify_of_witness`: `Key.keyBatch_sound` gives the keys' decodings, their
subgroup membership and `aggregate pks = apk`; `PairingCircuit.sig_sound` with
`Dsig.Bls12381.decodeG2_eq` gives `decodeG2 sig = some S` and `InG2 S`; `core_sound` gives the
residue witness of the Miller-loop product. A consumer's signature fact (Solana's
`SignatureFacts.aggregate`, the Ethereum light client's `Claim`) can be `Accepts`.
-/

namespace Dsig.Sidecar.Bls

open Dsig.Bls12381 Dsig.Sidecar

set_option autoImplicit false

/-- The two sidecar circuits hold, linked, on the given message, keys and signature. -/
def Accepts (msg : List UInt8) (keys : List (List UInt8)) (sig : List UInt8) : Prop :=
  ∃ (n : Nat) (kin pin : Nat → Fp), 0 < n ∧
    (stack n Key.circuit Key.circuit.lgStride).Holds kin ∧
    (∀ i, i < n → kin (stackIdx (Key.circuit.lgStride 0) i 0) = 1) ∧
    Key.chainIns.map (Key.blk kin 0) = [1, 0, 0] ∧
    (∀ c, 1 ≤ c → c < n →
      Key.chainIns.map (Key.blk kin c) = Key.chainOuts.map (Key.blk kin (c - 1))) ∧
    Key.chainOuts.map (Key.blk kin (n - 1)) = [0, pin PairingCircuit.apkX, pin PairingCircuit.apkY] ∧
    PairingCircuit.circuit.Holds pin ∧
    PairingCircuit.hOf pin = hashToG2 msg dstPop ∧
    PairingCircuit.sigBytes pin = sig ∧
    keys = ((List.range n).filter fun c => decide (Key.blk kin c Key.incl = 1)).map
      fun c => Key.keyBytes (Key.blk kin c)

/-- **Soundness of BLS aggregate verification by the two sidecar circuits.** Given `EndoG1`
(discharged by `DsigReal.Bls12381Group.endoG1`), for every message, key list and signature: if
the key proof and the pairing proof hold, linked as `Accepts` says, then
`blsVerify msg keys sig = true`. -/
theorem accepts_sound (hE : EndoG1) {msg : List UInt8} {keys : List (List UInt8)}
    {sig : List UInt8} (h : Accepts msg keys sig) : blsVerify msg keys sig = true := by
  obtain ⟨n, kin, pin, hn, hk, hones, hstart, hlink, hend, hp, hH, hsig, hkeys⟩ := h
  obtain ⟨-, pks, hdec, hg1, hagg⟩ := Key.keyBatch_sound hE n hn hk hones hstart hlink
  have happ : aggregate pks = PairingCircuit.apkOf pin := by
    rw [hagg]
    simp only [Key.chainOuts, List.map_cons, List.map_nil, List.cons.injEq] at hend
    obtain ⟨e0, e1, e2, -⟩ := hend
    simp only [Key.chainOut, e0, e1, e2, Key.rep_zero, PairingCircuit.apkOf]
  obtain ⟨s1, s2, s3, s4, s5, s6, s7, s8⟩ := PairingCircuit.sig_sound hp
  have hS : decodeG2 sig = some (PairingCircuit.sOf pin) := by
    rw [← hsig]; exact decodeG2_eq s1 s2 s3 s4 s5 s6 s7
  rw [hkeys]
  refine blsVerify_of_witness (c := X12.ev pin PairingCircuit.cX) (c' := X12.ev pin PairingCircuit.cX')
    (W := X6.ev pin PairingCircuit.wX) hdec hS ?_ hg1 s8 ?_ ?_
  · intro he
    rw [he] at hdec
    have hp0 : pks = [] := by simpa [List.mapM_nil] using hdec.symm
    subst hp0
    rw [PairingCircuit.apkOf] at happ
    exact absurd happ (by simp [aggregate])
  · rw [happ]; simp [PairingCircuit.apkOf]
  · rw [happ, ← hH]; exact PairingCircuit.core_sound hp

end Dsig.Sidecar.Bls
