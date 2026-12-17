import DsigReal.Bls12381Group
import Dsig.Sidecar.Bls.Verify

/-!
# `DsigReal.BlsVerify` — BLS12-381 aggregate verification by the sidecar circuits, unconditionally

`Dsig.Sidecar.Bls.accepts_sound` takes `Dsig.Bls12381.EndoG1` as a hypothesis, because the key
circuit checks `G1` membership by the endomorphism test and `Dsig` has no group law for `E1`.
`DsigReal.Bls12381Group.endoG1` proves it from Mathlib's, so here the soundness of the two
circuits holds outright.
-/

namespace DsigReal.Bls

open Dsig.Bls12381 Dsig.Sidecar.Bls

/-- **Soundness of BLS aggregate verification by the two sidecar circuits.** For every message,
key list and signature: if the key proof and the pairing proof hold, linked as `Accepts` says,
then `blsVerify msg keys sig = true`. -/
theorem accepts_sound {msg : List UInt8} {keys : List (List UInt8)} {sig : List UInt8}
    (h : Accepts msg keys sig) : blsVerify msg keys sig = true :=
  Dsig.Sidecar.Bls.accepts_sound DsigReal.Bls12381Group.endoG1 h

end DsigReal.Bls
