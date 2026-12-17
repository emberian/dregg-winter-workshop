import Dsig.Emit.P256.Ecdsa

/-! # P-256 descriptors emitted to `crates/dsig-realcrypto/descriptors/`

* `p256_modmul`: `Dsig.Emit.P256.p256ModmulDescriptor`, one modular multiplication per row
  (`p256Modmul_sound`).
* `p256_ecdsa`: `Dsig.Emit.P256.p256EcdsaDescriptor`, ECDSA verification over P-256 with public
  digest and key and private signature.
* `p256_ecdsa_a`: `Dsig.Emit.P256.p256EcdsaDescriptorA`, the same statement over byte limbs with
  range pulls and a Solinas fold (`p256EcdsaA_sound`).
* `p256_ecdsa_a_shared`: `Dsig.Emit.P256.p256EcdsaDescriptorAShared`, variant A with one shared
  range pull.
-/

namespace Dsig.Emit.P256

open Dsig.Ir

def p256EmittedDescriptors : List (String × CanonicalDescriptor) := [
  ("p256_modmul", p256ModmulDescriptor),
  ("p256_ecdsa", p256EcdsaDescriptor),
  ("p256_ecdsa_a", p256EcdsaDescriptorA),
  ("p256_ecdsa_a_shared", p256EcdsaDescriptorAShared)
]

end Dsig.Emit.P256
