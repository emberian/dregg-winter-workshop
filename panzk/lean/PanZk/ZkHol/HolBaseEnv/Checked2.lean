-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.ZkHol.HolBaseEnv

/-! Some of the declarations of `PanZk.ZkHol.HolBaseEnv.baseDecls`, run through the certificate checker by the kernel, with
certificates found while this file is elaborated. The work is in ten modules because it takes minutes; `PanZk.ZkHol.HolBaseSound` puts them together. -/

namespace PanZk.ZkHol.HolBaseEnv

set_option maxRecDepth 100000

theorem accepted8 : accepts 8 (cert_of% 8) = true := by decide +kernel
theorem accepted17 : accepts 17 (cert_of% 17) = true := by decide +kernel
theorem accepted26 : accepts 26 (cert_of% 26) = true := by decide +kernel
theorem accepted35 : accepts 35 (cert_of% 35) = true := by decide +kernel
theorem accepted44 : accepts 44 (cert_of% 44) = true := by decide +kernel
theorem accepted53 : accepts 53 (cert_of% 53) = true := by decide +kernel
theorem accepted63 : accepts 63 (cert_of% 63) = true := by decide +kernel
theorem accepted73 : accepts 73 (cert_of% 73) = true := by decide +kernel
theorem accepted85 : accepts 85 (cert_of% 85) = true := by decide +kernel
theorem accepted92 : accepts 92 (cert_of% 92) = true := by decide +kernel
theorem accepted94 : accepts 94 (cert_of% 94) = true := by decide +kernel
theorem accepted101 : accepts 101 (cert_of% 101) = true := by decide +kernel
theorem accepted112 : accepts 112 (cert_of% 112) = true := by decide +kernel
theorem accepted125 : accepts 125 (cert_of% 125) = true := by decide +kernel

end PanZk.ZkHol.HolBaseEnv
