-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.PikkuFoldTtRun

/-! Identify the final six-pass loop directly in the emitted receipt program. -/

namespace Dreggference.Evm.PikkuFoldSeam.Reference.Stream
open Dreggference.Evm.PikkuFoldSeam.Reference.C80
open Jaune Dreggference.Evm EvmDsl Straight
open Dreggference.Evm.Tactics (EvmHoare hoare_seq hoare_weaken hoare_skip)
open Dreggference.Evm.ViewCall (rd upd rd_upd_same HaltOk)
set_option autoImplicit false
set_option maxRecDepth 5500
set_option maxHeartbeats 550000

def gammaArg (p : Nat) := eMload (eAdd (pushNat (32*p)) (eShl (getVar 22) (pushNat 6)))
def gammaProduct := mulArgs (gammaArg 486) (gammaArg 487) (getVar 474) (getVar 475)
def dualProduct := mulArgs (getVar 46) (getVar 47) (getVar 476) (getVar 477)
def productOps := [setVar 476 (getVar 46),setVar 477 (getVar 47),gammaProduct,dualProduct]
def evalOps := piOps ++ (dualOps ++ productOps)

def termBody := seqList (evalOps ++ (addCodePair 19 19 ++ [bump22]))
def termLoop := whileDo (eLt (getVar 22) (pushNat 6)) termBody
def termOps := [setVar 19 (pushNat 0),setVar 20 (pushNat 0),setVar 22 (pushNat 0),termLoop]

theorem end_code : traceEnd = seqList termOps := by rfl


end Dreggference.Evm.PikkuFoldSeam.Reference.Stream

#assert_std_axioms
  Dreggference.Evm.PikkuFoldSeam.Reference.Stream.end_code
