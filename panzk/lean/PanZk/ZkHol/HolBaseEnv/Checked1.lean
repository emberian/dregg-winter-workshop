-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.ZkHol.HolBaseEnv

/-! Some of the declarations of `PanZk.ZkHol.HolBaseEnv.baseDecls`, run through the certificate checker by the kernel, with
certificates found while this file is elaborated. The work is in ten modules because it takes minutes; `PanZk.ZkHol.HolBaseSound` puts them together. -/

namespace PanZk.ZkHol.HolBaseEnv

set_option maxRecDepth 100000

theorem accepted62 : accepts 62 (cert_of% 62) = true := by decide +kernel
theorem accepted72 : accepts 72 (cert_of% 72) = true := by decide +kernel
theorem accepted82 : accepts 82 (cert_of% 82) = true := by decide +kernel
theorem accepted100 : accepts 100 (cert_of% 100) = true := by decide +kernel
theorem accepted107 : accepts 107 (cert_of% 107) = true := by decide +kernel
theorem accepted111 : accepts 111 (cert_of% 111) = true := by decide +kernel
theorem accepted114 : accepts 114 (cert_of% 114) = true := by decide +kernel
theorem accepted124 : accepts 124 (cert_of% 124) = true := by decide +kernel

end PanZk.ZkHol.HolBaseEnv
