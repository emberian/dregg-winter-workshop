import DsigReal.P256Group
import DsigReal.Secp256k1Group
import Dsig.Sidecar.P256
import Dsig.Sidecar.Secp256k1

/-!
# `DsigReal.EcdsaSidecar` — ECDSA verification and key recovery by the sidecar circuits, unconditionally

`Dsig.Sidecar.P256.p256Sidecar_verify` and `Dsig.Sidecar.Secp256k1.secp256k1Sidecar_ecrecover`
take the group-law step (`Dsig.Curves.P256.GroupLaw`, `Dsig.Curves.Secp256k1.GroupLaw`) as a
hypothesis, because `Dsig` has no group law for the curves. `DsigReal.P256Group.groupLaw` and
`DsigReal.Secp256k1Group.groupLaw` prove both from Mathlib's, so here the circuits' soundness
holds outright.
-/

namespace DsigReal.EcdsaSidecar

open Dsig.Sidecar
open Dsig.Sidecar.Weierstrass (qxSlots qySlots eSlots)

/-- **The P-256 sidecar circuit gives FIPS 186-5 verification.** On every input on which
`Dsig.Sidecar.P256.circuit` holds, the committed key, digest and signature verify. -/
theorem p256_verify {input : ℕ → Dsig.Curves.P256.K} (h : P256.circuit.Holds input) :
    Dsig.Emit.P256.ecdsaP256Verify (bitsVal input qxSlots, bitsVal input qySlots)
      (bitsVal input eSlots) (bitsVal input P256.rSlots) (bitsVal input P256.sSlots) = true :=
  P256.p256Sidecar_verify DsigReal.P256Group.groupLaw h

/-- **The secp256k1 sidecar circuit gives `ecrecover` and verification.** On every input on which
`Dsig.Sidecar.Secp256k1.circuit` holds, `ecrecover` of the committed digest, signature and parity
returns the committed key, and the key, digest and signature verify. -/
theorem secp256k1_ecrecover {input : ℕ → Dsig.Curves.Secp256k1.K}
    (h : Secp256k1.circuit.Holds input) :
    Dsig.Curves.Secp256k1.ecrecover (bitsVal input eSlots) (bitsVal input Secp256k1.rSlots)
        (bitsVal input Secp256k1.sSlots) (input Secp256k1.vSlot).val =
        some (bitsVal input qxSlots, bitsVal input qySlots) ∧
      Dsig.Curves.Secp256k1.ecdsaVerify (bitsVal input qxSlots, bitsVal input qySlots)
        (bitsVal input eSlots) (bitsVal input Secp256k1.rSlots) (bitsVal input Secp256k1.sSlots) =
        true :=
  Secp256k1.secp256k1Sidecar_ecrecover DsigReal.Secp256k1Group.groupLaw h

end DsigReal.EcdsaSidecar
