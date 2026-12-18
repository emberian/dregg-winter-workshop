import Trjitt.SvmSyscalls
import Svm.Spec.Crypto.Sha256
import Svm.Spec.Crypto.Ed25519

/-!
# The runtime's hash and curve decision, as trjitt's

trjitt's syscall configuration and the symbolic executor's context carry the SHA-256 and the
Ed25519 curve decision the derivation syscalls compute (`Trjitt.SvmSyscalls.Crypto`). Lifted paths
run with the runtime's (`Svm.derivePda` computes with these), so that trjitt's derivation handler is
the runtime's body (`Refine.create_keyRel`, `Refine.find_keyRel`) and a path's call records
(`Decompile.Sym.Call.Holds`) state what the runtime computes.
-/

namespace SolanaLift

/-- The hash and curve decision of the runtime (`Svm.derivePda`). -/
def svmCrypto : Trjitt.SvmSyscalls.Crypto :=
  { sha256 := Svm.Crypto.Sha256.hash, onCurve := Svm.Crypto.Ed25519.isOnCurve }

end SolanaLift
