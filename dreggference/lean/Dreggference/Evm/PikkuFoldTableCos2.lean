-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.PikkuFoldTablePlan

/-! Sixteen output rows per loop step, steps 16 through 23. -/

namespace Dreggference.Evm.PikkuFoldSeam.Reference.Stream
open Dreggference.Evm.PikkuFoldSeam.Reference.C80
open Jaune Dreggference.Evm EvmDsl Straight
open Dreggference.Evm.Tactics (EvmHoare hoare_seq hoare_weaken hoare_skip)
open Dreggference.Evm.ViewCall (rd upd rd_upd_same HaltOk)
set_option autoImplicit false
set_option maxRecDepth 5500
set_option maxHeartbeats 550000

theorem rotate16 : rotateCheck 16 = true := by decide +kernel

theorem rotate17 : rotateCheck 17 = true := by decide +kernel

theorem rotate18 : rotateCheck 18 = true := by decide +kernel

theorem rotate19 : rotateCheck 19 = true := by decide +kernel

theorem rotate20 : rotateCheck 20 = true := by decide +kernel

theorem rotate21 : rotateCheck 21 = true := by decide +kernel

theorem rotate22 : rotateCheck 22 = true := by decide +kernel

theorem rotate23 : rotateCheck 23 = true := by decide +kernel

end Dreggference.Evm.PikkuFoldSeam.Reference.Stream

#assert_std_axioms
  Dreggference.Evm.PikkuFoldSeam.Reference.Stream.rotate16
  Dreggference.Evm.PikkuFoldSeam.Reference.Stream.rotate17
  Dreggference.Evm.PikkuFoldSeam.Reference.Stream.rotate18
  Dreggference.Evm.PikkuFoldSeam.Reference.Stream.rotate19
  Dreggference.Evm.PikkuFoldSeam.Reference.Stream.rotate20
  Dreggference.Evm.PikkuFoldSeam.Reference.Stream.rotate21
  Dreggference.Evm.PikkuFoldSeam.Reference.Stream.rotate22
  Dreggference.Evm.PikkuFoldSeam.Reference.Stream.rotate23
