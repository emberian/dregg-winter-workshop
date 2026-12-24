-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.ZkHol.HolBaseEnv

/-! Some of the declarations of `PanZk.ZkHol.HolBaseEnv.baseDecls`, run through the certificate checker by the kernel, with
certificates found while this file is elaborated. The work is in ten modules because it takes minutes; `PanZk.ZkHol.HolBaseSound` puts them together. -/

namespace PanZk.ZkHol.HolBaseEnv

set_option maxRecDepth 100000

theorem accepted5 : accepts 5 (cert_of% 5) = true := by decide +kernel
theorem accepted14 : accepts 14 (cert_of% 14) = true := by decide +kernel
theorem accepted23 : accepts 23 (cert_of% 23) = true := by decide +kernel
theorem accepted32 : accepts 32 (cert_of% 32) = true := by decide +kernel
theorem accepted41 : accepts 41 (cert_of% 41) = true := by decide +kernel
theorem accepted50 : accepts 50 (cert_of% 50) = true := by decide +kernel
theorem accepted59 : accepts 59 (cert_of% 59) = true := by decide +kernel
theorem accepted69 : accepts 69 (cert_of% 69) = true := by decide +kernel
theorem accepted79 : accepts 79 (cert_of% 79) = true := by decide +kernel
theorem accepted83 : accepts 83 (cert_of% 83) = true := by decide +kernel
theorem accepted95 : accepts 95 (cert_of% 95) = true := by decide +kernel
theorem accepted108 : accepts 108 (cert_of% 108) = true := by decide +kernel
theorem accepted121 : accepts 121 (cert_of% 121) = true := by decide +kernel

end PanZk.ZkHol.HolBaseEnv
