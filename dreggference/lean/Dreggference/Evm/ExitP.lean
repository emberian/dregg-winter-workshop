-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.P3LocalLink
import Dreggference.Evm.P3ExitAir
import Dreggference.Evm.P3ExitPCS
import Dreggference.Evm.P3ExitRing
import Dreggference.Evm.P3ExitConstraints
import Dreggference.Evm.P3ExitRegular
import Dreggference.Evm.P3NativeOrdinary
import Dreggference.Evm.P3NativeFold
import Dreggference.Evm.P3Merkle
import Dreggference.Evm.P3ExitTape

/-! Link an atomic S03 deployment with the single-note private exit, for any chain.
The ordinary tape, its plan and the extra kernel are `P3OrdinaryTape.tape exitp`,
`P3OrdinaryTape.plan exitp` and `P3ExitTape.kernel`, compiled from the ExitP graph. `linkAt chain deployer first` gives the
twelve S03 programs with the ExitP router in the router slot (nonce `first + 10`),
then the ten ExitP modules, deployed after the bootstrap (nonce `first + 11`) at
nonces `first + 12` to `first + 21`.
-/
namespace Dreggference.Evm.ExitP
set_option autoImplicit false
open EvmDsl
/-- The router's ExitP AIR is the module at `first + 21`, its ExitP PCS the one at `first + 17`. -/
def linkAt (chain deployer first : Nat) :
    Except String (List (String × EvmProg)) := do
  P3LocalLink.checkChain chain
  let addr := fun i => P3LocalLink.create deployer (first + i)
  let s03 ← P3LocalLink.linkAt deployer first
    (fun l => NativePayment.atomicWithExit chain l (addr 21) (addr 17))
  return s03 ++ [
    ("exit_ring", P3ExitRing.prog),
    ("exit_transcript", P3ExitTranscript.profile (addr 12) true),
    ("exit_merkle", P3Merkle.exit1),
    ("exit_fold", P3NativeFold.exit1),
    ("exit_constraints", P3ExitConstraints.prog),
    ("exit_pcs", P3ExitPCS.profile (addr 12) (addr 13) (addr 14) (addr 15) (addr 16) false true),
    ("exit_regular", P3ExitRegular.privateProfile P3ExitTape.kernel),
    ("exit_book", P3LocalLink.bookOf (P3OrdinaryTape.tape P3ExitTape.exitp)),
    ("exit_ordinary", P3NativeOrdinary.progLayout (addr 19) (P3OrdinaryTape.plan P3ExitTape.exitp) 984 1144),
    ("exit_air", P3ExitAir.profile (addr 18) (addr 20) true)]

end Dreggference.Evm.ExitP
