-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.PikkuFoldTablePlan

/-! Sixteen output rows per loop step, steps 24 through 31. -/

namespace Dreggference.Evm.PikkuFoldSeam.Reference.Stream
open Dreggference.Evm.PikkuFoldSeam.Reference.C80
open Jaune Dreggference.Evm EvmDsl Straight
open Dreggference.Evm.Tactics (EvmHoare hoare_seq hoare_weaken hoare_skip)
open Dreggference.Evm.ViewCall (rd upd rd_upd_same HaltOk)
set_option autoImplicit false
set_option maxRecDepth 5500
set_option maxHeartbeats 550000

theorem rotate24 : rotateCheck 24 = true := by decide +kernel

theorem rotate25 : rotateCheck 25 = true := by decide +kernel

theorem rotate26 : rotateCheck 26 = true := by decide +kernel

theorem rotate27 : rotateCheck 27 = true := by decide +kernel

theorem rotate28 : rotateCheck 28 = true := by decide +kernel

theorem rotate29 : rotateCheck 29 = true := by decide +kernel

theorem rotate30 : rotateCheck 30 = true := by decide +kernel

theorem rotate31 : rotateCheck 31 = true := by decide +kernel

end Dreggference.Evm.PikkuFoldSeam.Reference.Stream

#assert_std_axioms
  Dreggference.Evm.PikkuFoldSeam.Reference.Stream.rotate24
  Dreggference.Evm.PikkuFoldSeam.Reference.Stream.rotate25
  Dreggference.Evm.PikkuFoldSeam.Reference.Stream.rotate26
  Dreggference.Evm.PikkuFoldSeam.Reference.Stream.rotate27
  Dreggference.Evm.PikkuFoldSeam.Reference.Stream.rotate28
  Dreggference.Evm.PikkuFoldSeam.Reference.Stream.rotate29
  Dreggference.Evm.PikkuFoldSeam.Reference.Stream.rotate30
  Dreggference.Evm.PikkuFoldSeam.Reference.Stream.rotate31
