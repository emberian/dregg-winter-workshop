-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.ZkHol.HolBaseEnv

/-! Declarations 25 to 31 of `PanZk.ZkHol.HolBaseEnv.baseDecls`, run through the certificate checker by the kernel. The
work is in five modules because each check takes seconds; `PanZk.ZkHol.HolBaseSound` puts them together. -/

namespace PanZk.ZkHol.HolBaseEnv

set_option maxRecDepth 100000

theorem accepted25 : accepts (envBefore 25) (baseDecls.getD 25 default) = true := by decide +kernel
theorem accepted26 : accepts (envBefore 26) (baseDecls.getD 26 default) = true := by decide +kernel
theorem accepted27 : accepts (envBefore 27) (baseDecls.getD 27 default) = true := by decide +kernel
theorem accepted28 : accepts (envBefore 28) (baseDecls.getD 28 default) = true := by decide +kernel
theorem accepted29 : accepts (envBefore 29) (baseDecls.getD 29 default) = true := by decide +kernel
theorem accepted30 : accepts (envBefore 30) (baseDecls.getD 30 default) = true := by decide +kernel
theorem accepted31 : accepts (envBefore 31) (baseDecls.getD 31 default) = true := by decide +kernel

end PanZk.ZkHol.HolBaseEnv
