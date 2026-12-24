-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.ZkHol.HolBaseEnv

/-! Some of the declarations of `PanZk.ZkHol.HolBaseEnv.baseDecls`, run through the certificate checker by the kernel, with
certificates found while this file is elaborated. The work is in ten modules because it takes minutes; `PanZk.ZkHol.HolBaseSound` puts them together. -/

namespace PanZk.ZkHol.HolBaseEnv

set_option maxRecDepth 100000

theorem accepted6 : accepts 6 (cert_of% 6) = true := by decide +kernel
theorem accepted15 : accepts 15 (cert_of% 15) = true := by decide +kernel
theorem accepted24 : accepts 24 (cert_of% 24) = true := by decide +kernel
theorem accepted33 : accepts 33 (cert_of% 33) = true := by decide +kernel
theorem accepted42 : accepts 42 (cert_of% 42) = true := by decide +kernel
theorem accepted51 : accepts 51 (cert_of% 51) = true := by decide +kernel
theorem accepted60 : accepts 60 (cert_of% 60) = true := by decide +kernel
theorem accepted70 : accepts 70 (cert_of% 70) = true := by decide +kernel
theorem accepted80 : accepts 80 (cert_of% 80) = true := by decide +kernel
theorem accepted96 : accepts 96 (cert_of% 96) = true := by decide +kernel
theorem accepted109 : accepts 109 (cert_of% 109) = true := by decide +kernel
theorem accepted115 : accepts 115 (cert_of% 115) = true := by decide +kernel
theorem accepted122 : accepts 122 (cert_of% 122) = true := by decide +kernel

end PanZk.ZkHol.HolBaseEnv
