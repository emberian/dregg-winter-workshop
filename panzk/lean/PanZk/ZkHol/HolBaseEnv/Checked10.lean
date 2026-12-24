-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.ZkHol.HolBaseEnv

/-! Some of the declarations of `PanZk.ZkHol.HolBaseEnv.baseDecls`, run through the certificate checker by the kernel, with
certificates found while this file is elaborated. The work is in ten modules because it takes minutes; `PanZk.ZkHol.HolBaseSound` puts them together. -/

namespace PanZk.ZkHol.HolBaseEnv

set_option maxRecDepth 100000

theorem accepted7 : accepts 7 (cert_of% 7) = true := by decide +kernel
theorem accepted16 : accepts 16 (cert_of% 16) = true := by decide +kernel
theorem accepted25 : accepts 25 (cert_of% 25) = true := by decide +kernel
theorem accepted34 : accepts 34 (cert_of% 34) = true := by decide +kernel
theorem accepted43 : accepts 43 (cert_of% 43) = true := by decide +kernel
theorem accepted52 : accepts 52 (cert_of% 52) = true := by decide +kernel
theorem accepted61 : accepts 61 (cert_of% 61) = true := by decide +kernel
theorem accepted71 : accepts 71 (cert_of% 71) = true := by decide +kernel
theorem accepted81 : accepts 81 (cert_of% 81) = true := by decide +kernel
theorem accepted97 : accepts 97 (cert_of% 97) = true := by decide +kernel
theorem accepted99 : accepts 99 (cert_of% 99) = true := by decide +kernel
theorem accepted110 : accepts 110 (cert_of% 110) = true := by decide +kernel
theorem accepted123 : accepts 123 (cert_of% 123) = true := by decide +kernel

end PanZk.ZkHol.HolBaseEnv
