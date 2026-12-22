-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.PikkuFoldTableBase
import Dreggference.Evm.PikkuFoldTableScaleHigh
import Dreggference.Evm.PikkuFoldTableCos0
import Dreggference.Evm.PikkuFoldTableCos1
import Dreggference.Evm.PikkuFoldTableCos2
import Dreggference.Evm.PikkuFoldTableCos3

/-! Bounded dispatch reuses independent kernel checks. No computation is performed across chunks. -/

namespace Dreggference.Evm.PikkuFoldSeam.Reference.Stream
open Dreggference.Evm.PikkuFoldSeam.Reference.C80
open Jaune Dreggference.Evm EvmDsl Straight
open Dreggference.Evm.Tactics (EvmHoare hoare_seq hoare_weaken hoare_skip)
open Dreggference.Evm.ViewCall (rd upd rd_upd_same HaltOk)
set_option autoImplicit false
set_option maxRecDepth 5500
set_option maxHeartbeats 550000

theorem rotate_cert (i : Nat) (hi : i < 32) : rotateCheck i = true := by
  rcases i with _ | i
  · exact rotate0
  rcases i with _ | i
  · exact rotate1
  rcases i with _ | i
  · exact rotate2
  rcases i with _ | i
  · exact rotate3
  rcases i with _ | i
  · exact rotate4
  rcases i with _ | i
  · exact rotate5
  rcases i with _ | i
  · exact rotate6
  rcases i with _ | i
  · exact rotate7
  rcases i with _ | i
  · exact rotate8
  rcases i with _ | i
  · exact rotate9
  rcases i with _ | i
  · exact rotate10
  rcases i with _ | i
  · exact rotate11
  rcases i with _ | i
  · exact rotate12
  rcases i with _ | i
  · exact rotate13
  rcases i with _ | i
  · exact rotate14
  rcases i with _ | i
  · exact rotate15
  rcases i with _ | i
  · exact rotate16
  rcases i with _ | i
  · exact rotate17
  rcases i with _ | i
  · exact rotate18
  rcases i with _ | i
  · exact rotate19
  rcases i with _ | i
  · exact rotate20
  rcases i with _ | i
  · exact rotate21
  rcases i with _ | i
  · exact rotate22
  rcases i with _ | i
  · exact rotate23
  rcases i with _ | i
  · exact rotate24
  rcases i with _ | i
  · exact rotate25
  rcases i with _ | i
  · exact rotate26
  rcases i with _ | i
  · exact rotate27
  rcases i with _ | i
  · exact rotate28
  rcases i with _ | i
  · exact rotate29
  rcases i with _ | i
  · exact rotate30
  rcases i with _ | i
  · exact rotate31
  omega

theorem scale_cert (i : Nat) (hi : i < 16) : scaleCheck i = true := by
  rcases i with _ | i
  · exact scale0
  rcases i with _ | i
  · exact scale1
  rcases i with _ | i
  · exact scale2
  rcases i with _ | i
  · exact scale3
  rcases i with _ | i
  · exact scale4
  rcases i with _ | i
  · exact scale5
  rcases i with _ | i
  · exact scale6
  rcases i with _ | i
  · exact scale7
  rcases i with _ | i
  · exact scale8
  rcases i with _ | i
  · exact scale9
  rcases i with _ | i
  · exact scale10
  rcases i with _ | i
  · exact scale11
  rcases i with _ | i
  · exact scale12
  rcases i with _ | i
  · exact scale13
  rcases i with _ | i
  · exact scale14
  rcases i with _ | i
  · exact scale15
  omega

theorem quarter_cert (i : Nat) (hi : i < 8) : quarterCheck i = true := by
  rcases i with _ | i
  · exact quarter0
  rcases i with _ | i
  · exact quarter1
  rcases i with _ | i
  · exact quarter2
  rcases i with _ | i
  · exact quarter3
  rcases i with _ | i
  · exact quarter4
  rcases i with _ | i
  · exact quarter5
  rcases i with _ | i
  · exact quarter6
  rcases i with _ | i
  · exact quarter7
  omega

end Dreggference.Evm.PikkuFoldSeam.Reference.Stream

#assert_std_axioms
  Dreggference.Evm.PikkuFoldSeam.Reference.Stream.rotate_cert
  Dreggference.Evm.PikkuFoldSeam.Reference.Stream.scale_cert
  Dreggference.Evm.PikkuFoldSeam.Reference.Stream.quarter_cert
