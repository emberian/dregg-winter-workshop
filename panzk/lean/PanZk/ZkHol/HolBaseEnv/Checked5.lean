-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.ZkHol.HolBaseEnv

/-! Some of the declarations of `PanZk.ZkHol.HolBaseEnv.baseDecls`, run through the certificate checker by the kernel, with
certificates found while this file is elaborated. The work is in ten modules because it takes minutes; `PanZk.ZkHol.HolBaseSound` puts them together. -/

namespace PanZk.ZkHol.HolBaseEnv

set_option maxRecDepth 100000

theorem accepted2 : accepts 2 (cert_of% 2) = true := by decide +kernel
theorem accepted11 : accepts 11 (cert_of% 11) = true := by decide +kernel
theorem accepted20 : accepts 20 (cert_of% 20) = true := by decide +kernel
theorem accepted29 : accepts 29 (cert_of% 29) = true := by decide +kernel
theorem accepted38 : accepts 38 (cert_of% 38) = true := by decide +kernel
theorem accepted47 : accepts 47 (cert_of% 47) = true := by decide +kernel
theorem accepted56 : accepts 56 (cert_of% 56) = true := by decide +kernel
theorem accepted66 : accepts 66 (cert_of% 66) = true := by decide +kernel
theorem accepted76 : accepts 76 (cert_of% 76) = true := by decide +kernel
theorem accepted89 : accepts 89 (cert_of% 89) = true := by decide +kernel
theorem accepted98 : accepts 98 (cert_of% 98) = true := by decide +kernel
theorem accepted104 : accepts 104 (cert_of% 104) = true := by decide +kernel
theorem accepted118 : accepts 118 (cert_of% 118) = true := by decide +kernel

end PanZk.ZkHol.HolBaseEnv
