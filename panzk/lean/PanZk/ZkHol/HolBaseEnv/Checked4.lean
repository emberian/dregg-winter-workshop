-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.ZkHol.HolBaseEnv

/-! Declarations 19, 20, 21, 22, 23, 24 of `PanZk.ZkHol.HolBaseEnv.baseDecls`, run through the certificate checker by the kernel. The
work is in four modules because each check takes seconds; `PanZk.ZkHol.HolBaseSound` puts them together. -/

namespace PanZk.ZkHol.HolBaseEnv

set_option maxRecDepth 100000

theorem accepted19 : accepts (envBefore 19) (baseDecls.getD 19 default) = true := by decide +kernel
theorem accepted20 : accepts (envBefore 20) (baseDecls.getD 20 default) = true := by decide +kernel
theorem accepted21 : accepts (envBefore 21) (baseDecls.getD 21 default) = true := by decide +kernel
theorem accepted22 : accepts (envBefore 22) (baseDecls.getD 22 default) = true := by decide +kernel
theorem accepted23 : accepts (envBefore 23) (baseDecls.getD 23 default) = true := by decide +kernel
theorem accepted24 : accepts (envBefore 24) (baseDecls.getD 24 default) = true := by decide +kernel

end PanZk.ZkHol.HolBaseEnv
