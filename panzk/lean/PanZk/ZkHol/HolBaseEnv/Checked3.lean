-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.ZkHol.HolBaseEnv

/-! Declarations 15, 17, 18 of `PanZk.ZkHol.HolBaseEnv.baseDecls`, run through the certificate checker by the kernel. The
work is in five modules because each check takes seconds; `PanZk.ZkHol.HolBaseSound` puts them together. -/

namespace PanZk.ZkHol.HolBaseEnv

set_option maxRecDepth 100000

theorem accepted15 : accepts (envBefore 15) (baseDecls.getD 15 default) = true := by decide +kernel
theorem accepted17 : accepts (envBefore 17) (baseDecls.getD 17 default) = true := by decide +kernel
theorem accepted18 : accepts (envBefore 18) (baseDecls.getD 18 default) = true := by decide +kernel

end PanZk.ZkHol.HolBaseEnv
