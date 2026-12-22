-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.PikkuFoldTablePlan

/-! Sixteen output rows per loop step, steps 8 through 15. -/

namespace Dreggference.Evm.PikkuFoldSeam.Reference.Stream
open Dreggference.Evm.PikkuFoldSeam.Reference.C80
open Jaune Dreggference.Evm EvmDsl Straight
open Dreggference.Evm.Tactics (EvmHoare hoare_seq hoare_weaken hoare_skip)
open Dreggference.Evm.ViewCall (rd upd rd_upd_same HaltOk)
set_option autoImplicit false
set_option maxRecDepth 5500
set_option maxHeartbeats 550000

theorem rotate8 : rotateCheck 8 = true := by decide +kernel

theorem rotate9 : rotateCheck 9 = true := by decide +kernel

theorem rotate10 : rotateCheck 10 = true := by decide +kernel

theorem rotate11 : rotateCheck 11 = true := by decide +kernel

theorem rotate12 : rotateCheck 12 = true := by decide +kernel

theorem rotate13 : rotateCheck 13 = true := by decide +kernel

theorem rotate14 : rotateCheck 14 = true := by decide +kernel

theorem rotate15 : rotateCheck 15 = true := by decide +kernel

end Dreggference.Evm.PikkuFoldSeam.Reference.Stream

#assert_std_axioms
  Dreggference.Evm.PikkuFoldSeam.Reference.Stream.rotate8
  Dreggference.Evm.PikkuFoldSeam.Reference.Stream.rotate9
  Dreggference.Evm.PikkuFoldSeam.Reference.Stream.rotate10
  Dreggference.Evm.PikkuFoldSeam.Reference.Stream.rotate11
  Dreggference.Evm.PikkuFoldSeam.Reference.Stream.rotate12
  Dreggference.Evm.PikkuFoldSeam.Reference.Stream.rotate13
  Dreggference.Evm.PikkuFoldSeam.Reference.Stream.rotate14
  Dreggference.Evm.PikkuFoldSeam.Reference.Stream.rotate15
