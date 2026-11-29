import Dsig.Emit.P256.Ecdsa

/-! # P-256 descriptors emitted to `crates/dsig-realcrypto/descriptors/`

* `p256_modmul`: `Dsig.Emit.P256.p256ModmulDescriptor`, one modular multiplication per row
  (`p256Modmul_sound`).
* `p256_ecdsa`: `Dsig.Emit.P256.p256EcdsaDescriptor`, ECDSA verification over P-256 with public
  digest and key and private signature.
-/

namespace Dsig.Emit.P256

open Dsig.Ir

def p256EmittedDescriptors : List (String × CanonicalDescriptor) := [
  ("p256_modmul", p256ModmulDescriptor),
  ("p256_ecdsa", p256EcdsaDescriptor)
]

end Dsig.Emit.P256
