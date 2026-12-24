-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.ZkHol.HolBaseEnv

/-! Some of the declarations of `PanZk.ZkHol.HolBaseEnv.baseDecls`, run through the certificate checker by the kernel, with
certificates found while this file is elaborated. The work is in ten modules because it takes minutes; `PanZk.ZkHol.HolBaseSound` puts them together. -/

namespace PanZk.ZkHol.HolBaseEnv

set_option maxRecDepth 100000

theorem accepted3 : accepts 3 (cert_of% 3) = true := by decide +kernel
theorem accepted12 : accepts 12 (cert_of% 12) = true := by decide +kernel
theorem accepted21 : accepts 21 (cert_of% 21) = true := by decide +kernel
theorem accepted30 : accepts 30 (cert_of% 30) = true := by decide +kernel
theorem accepted39 : accepts 39 (cert_of% 39) = true := by decide +kernel
theorem accepted48 : accepts 48 (cert_of% 48) = true := by decide +kernel
theorem accepted57 : accepts 57 (cert_of% 57) = true := by decide +kernel
theorem accepted67 : accepts 67 (cert_of% 67) = true := by decide +kernel
theorem accepted77 : accepts 77 (cert_of% 77) = true := by decide +kernel
theorem accepted84 : accepts 84 (cert_of% 84) = true := by decide +kernel
theorem accepted90 : accepts 90 (cert_of% 90) = true := by decide +kernel
theorem accepted105 : accepts 105 (cert_of% 105) = true := by decide +kernel
theorem accepted119 : accepts 119 (cert_of% 119) = true := by decide +kernel

end PanZk.ZkHol.HolBaseEnv
