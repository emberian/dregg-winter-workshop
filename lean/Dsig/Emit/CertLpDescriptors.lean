import Dsig.Ir.UnifiedSatAndDcbor
import Dsig.CertCheckers.LratAndFarkas
import Dsig.Kripke.AtlAndTropical

/-! # Linear-programming certificate descriptors

Descriptor generators for `Dsig.CertCheckers.checkFarkasUnsat` and
`Dsig.Kripke.checkTropicalDualCert`, emitted to `crates/dsig-certs/descriptors/`. -/
namespace Dsig.Emit.Certs

open Dsig.Ir

set_option autoImplicit false

def lpEmittedDescriptors : List (String × CanonicalDescriptor) := []

end Dsig.Emit.Certs
