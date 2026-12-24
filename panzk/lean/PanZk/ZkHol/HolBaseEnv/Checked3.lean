-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.ZkHol.HolBaseEnv

/-! Some of the declarations of `PanZk.ZkHol.HolBaseEnv.baseDecls`, run through the certificate checker by the kernel, with
certificates found while this file is elaborated. The work is in ten modules because it takes minutes; `PanZk.ZkHol.HolBaseSound` puts them together. -/

namespace PanZk.ZkHol.HolBaseEnv

set_option maxRecDepth 100000

theorem accepted0 : accepts 0 (cert_of% 0) = true := by decide +kernel
theorem accepted9 : accepts 9 (cert_of% 9) = true := by decide +kernel
theorem accepted18 : accepts 18 (cert_of% 18) = true := by decide +kernel
theorem accepted27 : accepts 27 (cert_of% 27) = true := by decide +kernel
theorem accepted36 : accepts 36 (cert_of% 36) = true := by decide +kernel
theorem accepted45 : accepts 45 (cert_of% 45) = true := by decide +kernel
theorem accepted54 : accepts 54 (cert_of% 54) = true := by decide +kernel
theorem accepted64 : accepts 64 (cert_of% 64) = true := by decide +kernel
theorem accepted74 : accepts 74 (cert_of% 74) = true := by decide +kernel
theorem accepted86 : accepts 86 (cert_of% 86) = true := by decide +kernel
theorem accepted93 : accepts 93 (cert_of% 93) = true := by decide +kernel
theorem accepted102 : accepts 102 (cert_of% 102) = true := by decide +kernel
theorem accepted113 : accepts 113 (cert_of% 113) = true := by decide +kernel
theorem accepted126 : accepts 126 (cert_of% 126) = true := by decide +kernel

end PanZk.ZkHol.HolBaseEnv
