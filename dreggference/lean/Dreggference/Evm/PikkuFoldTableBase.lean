-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.PikkuFoldTablePlan

/-! Certificates for the setup and the first chunk of each loop. -/

namespace Dreggference.Evm.PikkuFoldSeam.Reference.Stream
open Dreggference.Evm.PikkuFoldSeam.Reference.C80
open Jaune Dreggference.Evm EvmDsl Straight
open Dreggference.Evm.Tactics (EvmHoare hoare_seq hoare_weaken hoare_skip)
open Dreggference.Evm.ViewCall (rd upd rd_upd_same HaltOk)
set_option autoImplicit false
set_option maxRecDepth 5500
set_option maxHeartbeats 550000

theorem powCheck : checks powZone firstPowers [] powOut = true := by decide +kernel

theorem twCheck : checks twZone twiddles [] (twOut 0 false ++ twOut 32 true) = true := by decide +kernel

theorem startCheck : checks justRegs scaleStart [] (scales 0) = true := by decide +kernel

theorem scale0 : scaleCheck 0 = true := by decide +kernel

theorem quarter0 : quarterCheck 0 = true := by decide +kernel

theorem rotate0 : rotateCheck 0 = true := by decide +kernel

end Dreggference.Evm.PikkuFoldSeam.Reference.Stream

#assert_std_axioms
  Dreggference.Evm.PikkuFoldSeam.Reference.Stream.powCheck
  Dreggference.Evm.PikkuFoldSeam.Reference.Stream.twCheck
  Dreggference.Evm.PikkuFoldSeam.Reference.Stream.startCheck
  Dreggference.Evm.PikkuFoldSeam.Reference.Stream.scale0
  Dreggference.Evm.PikkuFoldSeam.Reference.Stream.quarter0
  Dreggference.Evm.PikkuFoldSeam.Reference.Stream.rotate0
