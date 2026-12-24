-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.ZkHol.HolBaseEnv

/-! Some of the declarations of `PanZk.ZkHol.HolBaseEnv.baseDecls`, run through the certificate checker by the kernel, with
certificates found while this file is elaborated. The work is in ten modules because it takes minutes; `PanZk.ZkHol.HolBaseSound` puts them together. -/

namespace PanZk.ZkHol.HolBaseEnv

set_option maxRecDepth 100000

theorem accepted1 : accepts 1 (cert_of% 1) = true := by decide +kernel
theorem accepted10 : accepts 10 (cert_of% 10) = true := by decide +kernel
theorem accepted19 : accepts 19 (cert_of% 19) = true := by decide +kernel
theorem accepted28 : accepts 28 (cert_of% 28) = true := by decide +kernel
theorem accepted37 : accepts 37 (cert_of% 37) = true := by decide +kernel
theorem accepted46 : accepts 46 (cert_of% 46) = true := by decide +kernel
theorem accepted55 : accepts 55 (cert_of% 55) = true := by decide +kernel
theorem accepted65 : accepts 65 (cert_of% 65) = true := by decide +kernel
theorem accepted75 : accepts 75 (cert_of% 75) = true := by decide +kernel
theorem accepted87 : accepts 87 (cert_of% 87) = true := by decide +kernel
theorem accepted88 : accepts 88 (cert_of% 88) = true := by decide +kernel
theorem accepted103 : accepts 103 (cert_of% 103) = true := by decide +kernel
theorem accepted116 : accepts 116 (cert_of% 116) = true := by decide +kernel

end PanZk.ZkHol.HolBaseEnv
