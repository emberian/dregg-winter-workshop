-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.ZkHol.HolBaseEnv

/-! Some of the declarations of `PanZk.ZkHol.HolBaseEnv.baseDecls`, run through the certificate checker by the kernel, with
certificates found while this file is elaborated. The work is in ten modules because it takes minutes; `PanZk.ZkHol.HolBaseSound` puts them together. -/

namespace PanZk.ZkHol.HolBaseEnv

set_option maxRecDepth 100000

theorem accepted4 : accepts 4 (cert_of% 4) = true := by decide +kernel
theorem accepted13 : accepts 13 (cert_of% 13) = true := by decide +kernel
theorem accepted22 : accepts 22 (cert_of% 22) = true := by decide +kernel
theorem accepted31 : accepts 31 (cert_of% 31) = true := by decide +kernel
theorem accepted40 : accepts 40 (cert_of% 40) = true := by decide +kernel
theorem accepted49 : accepts 49 (cert_of% 49) = true := by decide +kernel
theorem accepted58 : accepts 58 (cert_of% 58) = true := by decide +kernel
theorem accepted68 : accepts 68 (cert_of% 68) = true := by decide +kernel
theorem accepted78 : accepts 78 (cert_of% 78) = true := by decide +kernel
theorem accepted91 : accepts 91 (cert_of% 91) = true := by decide +kernel
theorem accepted106 : accepts 106 (cert_of% 106) = true := by decide +kernel
theorem accepted117 : accepts 117 (cert_of% 117) = true := by decide +kernel
theorem accepted120 : accepts 120 (cert_of% 120) = true := by decide +kernel

end PanZk.ZkHol.HolBaseEnv
