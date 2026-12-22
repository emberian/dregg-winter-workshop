-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.PikkuFoldTablePlan

/-! The longest multiplier chains, including the odd inverse 15. -/

namespace Dreggference.Evm.PikkuFoldSeam.Reference.Stream
open Dreggference.Evm.PikkuFoldSeam.Reference.C80
open Jaune Dreggference.Evm EvmDsl Straight
open Dreggference.Evm.Tactics (EvmHoare hoare_seq hoare_weaken hoare_skip)
open Dreggference.Evm.ViewCall (rd upd rd_upd_same HaltOk)
set_option autoImplicit false
set_option maxRecDepth 5500
set_option maxHeartbeats 550000

theorem scale7 : scaleCheck 7 = true := by decide +kernel

theorem scale15 : scaleCheck 15 = true := by decide +kernel

theorem scale1 : scaleCheck 1 = true := by decide +kernel

theorem scale2 : scaleCheck 2 = true := by decide +kernel

theorem scale3 : scaleCheck 3 = true := by decide +kernel

theorem scale4 : scaleCheck 4 = true := by decide +kernel

theorem scale5 : scaleCheck 5 = true := by decide +kernel

theorem scale6 : scaleCheck 6 = true := by decide +kernel

theorem scale8 : scaleCheck 8 = true := by decide +kernel

theorem scale9 : scaleCheck 9 = true := by decide +kernel

theorem scale10 : scaleCheck 10 = true := by decide +kernel

theorem scale11 : scaleCheck 11 = true := by decide +kernel

theorem scale12 : scaleCheck 12 = true := by decide +kernel

theorem scale13 : scaleCheck 13 = true := by decide +kernel

theorem scale14 : scaleCheck 14 = true := by decide +kernel

end Dreggference.Evm.PikkuFoldSeam.Reference.Stream

#assert_std_axioms
  Dreggference.Evm.PikkuFoldSeam.Reference.Stream.scale7
  Dreggference.Evm.PikkuFoldSeam.Reference.Stream.scale15
  Dreggference.Evm.PikkuFoldSeam.Reference.Stream.scale1
  Dreggference.Evm.PikkuFoldSeam.Reference.Stream.scale2
  Dreggference.Evm.PikkuFoldSeam.Reference.Stream.scale3
  Dreggference.Evm.PikkuFoldSeam.Reference.Stream.scale4
  Dreggference.Evm.PikkuFoldSeam.Reference.Stream.scale5
  Dreggference.Evm.PikkuFoldSeam.Reference.Stream.scale6
  Dreggference.Evm.PikkuFoldSeam.Reference.Stream.scale8
  Dreggference.Evm.PikkuFoldSeam.Reference.Stream.scale9
  Dreggference.Evm.PikkuFoldSeam.Reference.Stream.scale10
  Dreggference.Evm.PikkuFoldSeam.Reference.Stream.scale11
  Dreggference.Evm.PikkuFoldSeam.Reference.Stream.scale12
  Dreggference.Evm.PikkuFoldSeam.Reference.Stream.scale13
  Dreggference.Evm.PikkuFoldSeam.Reference.Stream.scale14
