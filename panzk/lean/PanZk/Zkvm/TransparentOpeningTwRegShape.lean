-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.TransparentOpeningPlan

/-!
# The table of an opening's code halves at every step, at a shape

`TransparentOpeningPoints.TwReg` (each step's first basis element is neither `0` nor `1`, so `x ↦ x^2 + x` halves the step's domain) is
what `TransparentOpeningFoldTrue`, `TransparentOpeningFinalTrue` and `TransparentOpeningQueryTrue` ask of the code's table. It is a
property of the table alone, decided here by the kernel at the shape of 28 variables (`wordVars = 22`), folds `5 4 4 3`, six last
variables and rate `1/4`: 23 steps, each an inverse in `GF(2^64)`.
-/

namespace PanZk.Zkvm.TransparentOpeningTwRegShape

open PanZk.Zkvm.TransparentOpeningPoints PanZk.Zkvm.TransparentOpeningPlan

theorem twReg_large : TwReg (Shape.tws ⟨[5, 4, 4, 3], 6, 2, 38, 20, 6, 2⟩) (16 + 6) := by decide +kernel

end PanZk.Zkvm.TransparentOpeningTwRegShape
