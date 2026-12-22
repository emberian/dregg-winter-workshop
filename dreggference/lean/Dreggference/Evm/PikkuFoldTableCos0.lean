-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.PikkuFoldTablePlan

/-! Sixteen output rows per loop step, steps 0 through 7. -/

namespace Dreggference.Evm.PikkuFoldSeam.Reference.Stream
open Dreggference.Evm.PikkuFoldSeam.Reference.C80
open Jaune Dreggference.Evm EvmDsl Straight
open Dreggference.Evm.Tactics (EvmHoare hoare_seq hoare_weaken hoare_skip)
open Dreggference.Evm.ViewCall (rd upd rd_upd_same HaltOk)
set_option autoImplicit false
set_option maxRecDepth 5500
set_option maxHeartbeats 550000

theorem quarter1 : quarterCheck 1 = true := by decide +kernel

theorem quarter2 : quarterCheck 2 = true := by decide +kernel

theorem quarter3 : quarterCheck 3 = true := by decide +kernel

theorem quarter4 : quarterCheck 4 = true := by decide +kernel

theorem quarter5 : quarterCheck 5 = true := by decide +kernel

theorem quarter6 : quarterCheck 6 = true := by decide +kernel

theorem quarter7 : quarterCheck 7 = true := by decide +kernel

theorem rotate1 : rotateCheck 1 = true := by decide +kernel

theorem rotate2 : rotateCheck 2 = true := by decide +kernel

theorem rotate3 : rotateCheck 3 = true := by decide +kernel

theorem rotate4 : rotateCheck 4 = true := by decide +kernel

theorem rotate5 : rotateCheck 5 = true := by decide +kernel

theorem rotate6 : rotateCheck 6 = true := by decide +kernel

theorem rotate7 : rotateCheck 7 = true := by decide +kernel

end Dreggference.Evm.PikkuFoldSeam.Reference.Stream

#assert_std_axioms
  Dreggference.Evm.PikkuFoldSeam.Reference.Stream.quarter1
  Dreggference.Evm.PikkuFoldSeam.Reference.Stream.quarter2
  Dreggference.Evm.PikkuFoldSeam.Reference.Stream.quarter3
  Dreggference.Evm.PikkuFoldSeam.Reference.Stream.quarter4
  Dreggference.Evm.PikkuFoldSeam.Reference.Stream.quarter5
  Dreggference.Evm.PikkuFoldSeam.Reference.Stream.quarter6
  Dreggference.Evm.PikkuFoldSeam.Reference.Stream.quarter7
  Dreggference.Evm.PikkuFoldSeam.Reference.Stream.rotate1
  Dreggference.Evm.PikkuFoldSeam.Reference.Stream.rotate2
  Dreggference.Evm.PikkuFoldSeam.Reference.Stream.rotate3
  Dreggference.Evm.PikkuFoldSeam.Reference.Stream.rotate4
  Dreggference.Evm.PikkuFoldSeam.Reference.Stream.rotate5
  Dreggference.Evm.PikkuFoldSeam.Reference.Stream.rotate6
  Dreggference.Evm.PikkuFoldSeam.Reference.Stream.rotate7
