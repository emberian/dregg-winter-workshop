import Dsig.Ir.UnifiedSatAndDcbor

/-! # Real-world primitive descriptors

Descriptor generators for the circuits of `crates/dsig-realcrypto`, emitted to
`crates/dsig-realcrypto/descriptors/`. -/
namespace Dsig.Emit.RealCrypto

open Dsig.Ir

set_option autoImplicit false

def realCryptoEmittedDescriptors : List (String × CanonicalDescriptor) := []

end Dsig.Emit.RealCrypto
