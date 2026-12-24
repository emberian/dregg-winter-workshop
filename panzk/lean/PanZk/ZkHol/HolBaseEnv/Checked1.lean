-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.ZkHol.HolBaseEnv

/-! Declarations 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 16 of `PanZk.ZkHol.HolBaseEnv.baseDecls`, run through the certificate checker by the kernel. The
work is in five modules because each check takes seconds; `PanZk.ZkHol.HolBaseSound` puts them together. -/

namespace PanZk.ZkHol.HolBaseEnv

set_option maxRecDepth 100000

theorem accepted0 : accepts (envBefore 0) (baseDecls.getD 0 default) = true := by decide +kernel
theorem accepted1 : accepts (envBefore 1) (baseDecls.getD 1 default) = true := by decide +kernel
theorem accepted2 : accepts (envBefore 2) (baseDecls.getD 2 default) = true := by decide +kernel
theorem accepted3 : accepts (envBefore 3) (baseDecls.getD 3 default) = true := by decide +kernel
theorem accepted4 : accepts (envBefore 4) (baseDecls.getD 4 default) = true := by decide +kernel
theorem accepted5 : accepts (envBefore 5) (baseDecls.getD 5 default) = true := by decide +kernel
theorem accepted6 : accepts (envBefore 6) (baseDecls.getD 6 default) = true := by decide +kernel
theorem accepted7 : accepts (envBefore 7) (baseDecls.getD 7 default) = true := by decide +kernel
theorem accepted8 : accepts (envBefore 8) (baseDecls.getD 8 default) = true := by decide +kernel
theorem accepted9 : accepts (envBefore 9) (baseDecls.getD 9 default) = true := by decide +kernel
theorem accepted10 : accepts (envBefore 10) (baseDecls.getD 10 default) = true := by decide +kernel
theorem accepted12 : accepts (envBefore 12) (baseDecls.getD 12 default) = true := by decide +kernel
theorem accepted14 : accepts (envBefore 14) (baseDecls.getD 14 default) = true := by decide +kernel
theorem accepted16 : accepts (envBefore 16) (baseDecls.getD 16 default) = true := by decide +kernel

end PanZk.ZkHol.HolBaseEnv
