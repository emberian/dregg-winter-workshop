import Dsig.Emit.P256.ModMul

/-! # P-256 descriptors emitted to `crates/dsig-realcrypto/descriptors/`

* `p256_modmul`: `Dsig.Emit.P256.p256ModmulDescriptor`, one modular multiplication per row
  (`p256Modmul_sound`).
-/

namespace Dsig.Emit.P256

open Dsig.Ir

def p256EmittedDescriptors : List (String × CanonicalDescriptor) := [
  ("p256_modmul", p256ModmulDescriptor)
]

end Dsig.Emit.P256
