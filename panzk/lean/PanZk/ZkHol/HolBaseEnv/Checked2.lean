-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.ZkHol.HolBaseEnv

/-! Declarations 11, 13 of `PanZk.ZkHol.HolBaseEnv.baseDecls`, run through the certificate checker by the kernel. The
work is in five modules because each check takes seconds; `PanZk.ZkHol.HolBaseSound` puts them together. -/

namespace PanZk.ZkHol.HolBaseEnv

set_option maxRecDepth 100000

theorem accepted11 : accepts (envBefore 11) (baseDecls.getD 11 default) = true := by decide +kernel
theorem accepted13 : accepts (envBefore 13) (baseDecls.getD 13 default) = true := by decide +kernel

end PanZk.ZkHol.HolBaseEnv
