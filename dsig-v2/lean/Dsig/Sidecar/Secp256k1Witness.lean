import Dsig.Sidecar.Secp256k1
import Dsig.Sidecar.WeierstrassWitness

/-!
# `Dsig.Sidecar.Secp256k1Witness` — the input vector of `Secp256k1.circuit` for a signature

`witness Q e r s v` is `Weierstrass.witness` at secp256k1's instance with `y_R` the root of parity
`v` (`liftX`). The `#guard`s show the circuit holds on the vector of EIP-155's example
transaction (the hypothesis of `secp256k1Sidecar_sound` is satisfiable on a real signature) and
fails on the vector of the same signature with a changed digest bit, and pin the bytes
`lake exe sidecar-emit` writes (`circuits/secp256k1_eip155.wit`).
-/

namespace Dsig.Sidecar.Secp256k1.Witness

open Dsig.Curves.Secp256k1

set_option autoImplicit false

/-- **The input vector** for key `Q`, digest `e`, signature `(r, s)` and parity `v`, or `none`
if `r` is not the abscissa of a point of parity `v`. -/
def witness (Q : Nat × Nat) (e r s v : Nat) : Option (Array K) :=
  (liftX r v).map fun R => Weierstrass.witness inst Q e r s R.2

/-- EIP-155's example: `Q = d G`, the signing hash, `r`, `s` and `v = 37 - 35 - 2 = 0`. -/
def eip155 : Option (Array K) := witness eip155Q eip155E eip155R eip155S eip155V

#guard (eip155.map (checksVanish circuit)) == some true
#guard ((witness eip155Q (eip155E ^^^ 1) eip155R eip155S eip155V).map (checksVanish circuit)) == some false
#guard (eip155.map fun a => (encodeWitness a).size) == some (inSize * 32)
#guard (eip155.map fun a => fnv1a64 (encodeWitness a)) == some 6415794587347849347

end Dsig.Sidecar.Secp256k1.Witness
