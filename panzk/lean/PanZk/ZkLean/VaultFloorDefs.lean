-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.ZkLean.VaultFloorRecs

/-!
# PanZk.ZkLean.VaultFloorDefs — each definition under `VaultAdmits` denotes the Lean definition it was exported from

`den` goes through the exported body and Lean's together: the same applications, abstractions, recursors and connectives.
-/

namespace PanZk.ZkLean.VaultFloorModel

open PanZk.ZkLean PanZk.ZkLean.KernelPrelude PanZk.ZkLean.VaultFloorEnv PanZk.ZkLean.KernelData PanZk.ZkLean.KernelPreludeModel
open PanZk.ZkLean.KernelModel hiding val entries constVal
open PanZk.ZkLean.VkRefinement (Wire Gate Gates CircuitDesc mul wireVal gateSat gatesSat rowsSat CircuitSat)
open PanZk.ZkLean.VaultFloor (FloorSpec Claim capOf Allows VaultSafe VaultLive VaultAdmits)
open Rep
open PanZk.ZkLean.KernelDen

set_option autoImplicit false

universe w
variable {N : Nat} {M : SetModel.{w} N} {ℓ : Nat → Nat} {ρ : Nat → Pt M} {σ : List (Pt M)}

theorem d_mul : V (val M) ℓ ρ mulBody σ mul := by
  delta mulBody mul; den
theorem d_wireVal : V (val M) ℓ ρ wireValBody σ wireVal := by
  delta wireValBody wireVal; den
theorem d_gateSat (hN : 0 < N) : V (val M) ℓ ρ gateSatBody σ gateSat := by
  delta gateSatBody gateSat; den
theorem d_gatesSat (hN : 0 < N) : V (val M) ℓ ρ gatesSatBody σ gatesSat := by
  delta gatesSatBody gatesSat; den
theorem d_rowsSat (hN : 0 < N) : V (val M) ℓ ρ rowsSatBody σ rowsSat := by
  delta rowsSatBody rowsSat; den
theorem d_circuitSat (hN : 0 < N) : V (val M) ℓ ρ circuitSatBody σ CircuitSat := by
  delta circuitSatBody CircuitSat; den
theorem d_capOf : V (val M) ℓ ρ capOfBody σ capOf := by
  delta capOfBody capOf; den
theorem d_allows : V (val M) ℓ ρ allowsBody σ Allows := by
  delta allowsBody Allows; den
theorem d_vaultSafe : V (val M) ℓ ρ vaultSafeBody σ VaultSafe := by
  delta vaultSafeBody VaultSafe; den
theorem d_vaultLive : V (val M) ℓ ρ vaultLiveBody σ VaultLive := by
  delta vaultLiveBody VaultLive; den
theorem d_vaultAdmits (hN : 0 < N) : V (val M) ℓ ρ vaultAdmitsBody σ VaultAdmits := by
  delta vaultAdmitsBody VaultAdmits; den

end PanZk.ZkLean.VaultFloorModel
