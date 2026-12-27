-- SPDX-License-Identifier: AGPL-3.0-or-later
import Jaune.EC
import Dsig.Curves.Secp256k1

/-!
# The equation between Jaune's and Dsig's secp256k1 key recovery

`RecoverAgrees` is the one equation between the two recovery programs that `TxSig` builds on.
`Dreggference.Evm.RecoverCore` proves it (`recoverAgrees`).
-/

namespace Dreggference.Evm.TxSig
open Jaune
set_option autoImplicit false

/-- The address of a public key as Jaune's `secp256k1.recover` computes it: the low 20 bytes of
Keccak-256 of the 32-byte big-endian coordinates. -/
def keyAddress (Q : Nat × Nat) : Option Address :=
  Bytes.toAddress? (List.drop 12 (Bytes.keccak (Q.1.toU256.toBytes ++ Q.2.toU256.toBytes)).toBytes)

/-- **The equation between the two curve definitions.** For every digest `h`, parity `v` and
`r`, `s` in `[1, n)`: when `Dsig.Curves.Secp256k1.ecrecover` (the affine Shamir ladder of the
sidecar's statement) gives the key `Q`, Jaune's `secp256k1.recover` (a Jacobian joint
multiplication) gives `Q`'s address.

`recoverAgrees` in `Dreggference.Evm.RecoverCore` proves it, both programs read in the affine
group of `y² = x³ + 7` over `Fin p` (`Dsig.Curves.Chord.secp`). -/
def RecoverAgrees : Prop :=
  ∀ (h r s : U256) (v : Bool) (Q : Nat × Nat),
    0 < r.toNat → r.toNat < secp256k1.curveOrder → 0 < s.toNat → s.toNat < secp256k1.curveOrder →
    Dsig.Curves.Secp256k1.ecrecover h.toNat r.toNat s.toNat v.toNat = some Q →
    secp256k1.recover h v r s = keyAddress Q

end Dreggference.Evm.TxSig
