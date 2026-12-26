-- SPDX-License-Identifier: AGPL-3.0-or-later
/-!
# What an agent may spend

`SpendOk` is the rule of every agent without a key: `SovereignAgent.lean` checks each act by it, and `spend64` is the same decision on machine words (`spend64_iff`). `panzk-zkvm/build.rs` compiles this file by itself
and links `spend64`, `spentAfter64` and `freeAfter64` into the Rust, which has no copy of the rule. So this file imports nothing.
-/

namespace PanZk.Zkvm.SolanaSquared.Sovereign

set_option autoImplicit false

/-- What a treasury lets be spent of it: within the epoch's cap, there, and above the reserve. -/
def SpendOk (spent n cap budget reserve : Nat) : Prop := spent + n ≤ cap ∧ n ≤ budget ∧ reserve ≤ budget - n

instance (spent n cap budget reserve : Nat) : Decidable (SpendOk spent n cap budget reserve) := by unfold SpendOk; infer_instance

/-- The linked decision: 0 accepts, 1 is the epoch cap, 2 the vault
balance, 3 the floor reserve. No difference is taken before its bound. -/
@[export dww_agent_spend]
def spend64 (epochSpent proposed maxEpochSpend vaultFree floorReserve : UInt64) : UInt8 :=
  if proposed ≤ maxEpochSpend then
    if epochSpent ≤ maxEpochSpend - proposed then
      if proposed ≤ vaultFree then
        if floorReserve ≤ vaultFree - proposed then 0 else 3
      else 2
    else 1
  else 1

/-- The epoch total after an accepted spend. -/
@[export dww_agent_spent_after]
def spentAfter64 (epochSpent proposed : UInt64) : UInt64 := epochSpent + proposed

/-- The vault's free balance after an accepted spend. -/
@[export dww_agent_free_after]
def freeAfter64 (vaultFree proposed : UInt64) : UInt64 := vaultFree - proposed

/-- `spend64` over natural numbers, with the order in which it refuses. -/
theorem spend64_spec (e p m f r : UInt64) :
    spend64 e p m f r =
      if m.toNat < e.toNat + p.toNat then 1
      else if f.toNat < p.toNat then 2
      else if f.toNat - p.toNat < r.toNat then 3 else 0 := by
  unfold spend64
  by_cases hp : p ≤ m
  · have hp' := UInt64.le_iff_toNat_le.mp hp
    have msub := UInt64.toNat_sub_of_le m p hp
    by_cases he : e ≤ m - p
    · have he' := UInt64.le_iff_toNat_le.mp he
      rw [msub] at he'
      have cap : ¬ m.toNat < e.toNat + p.toNat := by omega
      by_cases hf : p ≤ f
      · have hf' := UInt64.le_iff_toNat_le.mp hf
        have fsub := UInt64.toNat_sub_of_le f p hf
        have bal : ¬ f.toNat < p.toNat := by omega
        by_cases hr : r ≤ f - p
        · have hr' := UInt64.le_iff_toNat_le.mp hr
          rw [fsub] at hr'
          have floor : ¬ f.toNat - p.toNat < r.toNat := by omega
          simp [hp, he, hf, hr, cap, bal, floor]
        · have hr' := mt UInt64.le_iff_toNat_le.mpr hr
          rw [fsub] at hr'
          have floor : f.toNat - p.toNat < r.toNat := by omega
          simp [hp, he, hf, hr, cap, bal, floor]
      · have hf' := mt UInt64.le_iff_toNat_le.mpr hf
        have bal : f.toNat < p.toNat := by omega
        simp [hp, he, hf, cap, bal]
    · have he' := mt UInt64.le_iff_toNat_le.mpr he
      rw [msub] at he'
      have cap : m.toNat < e.toNat + p.toNat := by omega
      simp [hp, he, cap]
  · have hp' := mt UInt64.le_iff_toNat_le.mpr hp
    have cap : m.toNat < e.toNat + p.toNat := by omega
    simp [hp, cap]

theorem spend64_iff (e p m f r : UInt64) :
    spend64 e p m f r = 0 ↔ SpendOk e.toNat p.toNat m.toNat f.toNat r.toNat := by
  rw [spend64_spec]
  unfold SpendOk
  repeat' split
  all_goals simp
  all_goals omega

/-- An accepted spend moves exactly `proposed` from the vault to the epoch
total, and neither word wraps. -/
theorem spend64_after {e p m f r : UInt64} (ok : spend64 e p m f r = 0) :
    (spentAfter64 e p).toNat = e.toNat + p.toNat ∧
    (freeAfter64 f p).toNat = f.toNat - p.toNat := by
  have h := (spend64_iff e p m f r).mp ok
  unfold SpendOk at h
  have mlt := m.toNat_lt
  have pf : p ≤ f := UInt64.le_iff_toNat_le.mpr h.2.1
  refine ⟨?_, UInt64.toNat_sub_of_le f p pf⟩
  unfold spentAfter64
  rw [UInt64.toNat_add]
  exact Nat.mod_eq_of_lt (by omega)

/-- One spend's effect on the pair (epoch total, vault free balance):
an accepted spend applies, a refused one changes nothing. -/
def spendStep (m r : UInt64) (s : UInt64 × UInt64) (p : UInt64) : UInt64 × UInt64 :=
  if spend64 s.1 p m s.2 r = 0 then (spentAfter64 s.1 p, freeAfter64 s.2 p) else s

theorem spendStep_keeps (m r : UInt64) (s : UInt64 × UInt64) (p : UInt64)
    (cap : s.1.toNat ≤ m.toNat) (floor : r.toNat ≤ s.2.toNat) :
    (spendStep m r s p).1.toNat ≤ m.toNat ∧ r.toNat ≤ (spendStep m r s p).2.toNat ∧
    (spendStep m r s p).1.toNat + (spendStep m r s p).2.toNat = s.1.toNat + s.2.toNat ∧
    s.1.toNat ≤ (spendStep m r s p).1.toNat := by
  unfold spendStep
  split
  · rename_i ok
    have after := spend64_after ok
    have h := (spend64_iff _ _ _ _ _).mp ok
    unfold SpendOk at h
    simp only [after.1, after.2]
    omega
  · omega

/-- Within one epoch, whatever spends are proposed and in whatever
order, the linked decision keeps the epoch total within its cap and the
vault at or above its floor, and the vault loses exactly what the epoch
total gains. -/
theorem epoch_run (m r : UInt64) (ps : List UInt64) (s : UInt64 × UInt64)
    (cap : s.1.toNat ≤ m.toNat) (floor : r.toNat ≤ s.2.toNat) :
    (ps.foldl (spendStep m r) s).1.toNat ≤ m.toNat ∧
    r.toNat ≤ (ps.foldl (spendStep m r) s).2.toNat ∧
    (ps.foldl (spendStep m r) s).1.toNat + (ps.foldl (spendStep m r) s).2.toNat
      = s.1.toNat + s.2.toNat ∧
    s.1.toNat ≤ (ps.foldl (spendStep m r) s).1.toNat := by
  induction ps generalizing s with
  | nil => simp [cap, floor]
  | cons p ps ih =>
    have one := spendStep_keeps m r s p cap floor
    have rest := ih (spendStep m r s p) one.1 one.2.1
    simp only [List.foldl_cons]
    omega

/-! ## Multi-Asset `DeltaVec` Spend Meters -/

/-- Per-asset epoch cap and reserve floor `(maxEpochSpend, floorReserve)`. -/
abbrev AssetBounds := Nat → UInt64 × UInt64

/-- Per-asset running `(epochSpent, vaultFree)` state. -/
abbrev AssetMeters := Nat → UInt64 × UInt64

/-- Update asset `a`'s meter to `v`, leaving every other asset untouched. -/
def setAssetMeter (ms : AssetMeters) (a : Nat) (v : UInt64 × UInt64) : AssetMeters :=
  fun b => if b = a then v else ms b

/-- Attempt one `(asset, proposed)` outflow leg against `bounds` and `ms` using `spend64`. -/
def spendAssetLeg64 (bounds : AssetBounds) (ms : AssetMeters) (leg : Nat × UInt64) : Option AssetMeters :=
  let (a, p) := leg
  let (cap, floor) := bounds a
  let (spent, free) := ms a
  if spend64 spent p cap free floor = 0 then
    some (setAssetMeter ms a (spentAfter64 spent p, freeAfter64 free p))
  else none

/-- Transactional all-or-nothing multi-asset `DeltaVec` outflow check: sequentially applies
`spendAssetLeg64` across every `(asset, amount)` leg so duplicate asset entries in one `DeltaVec`
accumulate against the same epoch cap and reserve floor. -/
def spendVecTry64 (bounds : AssetBounds) : AssetMeters → List (Nat × UInt64) → Option AssetMeters
  | ms, [] => some ms
  | ms, leg :: rest =>
    match spendAssetLeg64 bounds ms leg with
    | none => none
    | some ms' => spendVecTry64 bounds ms' rest

/-- One multi-asset `DeltaVec` spend step: commits all legs when every leg satisfies `spend64`,
otherwise leaves every asset meter unchanged. -/
def spendVecStep64 (bounds : AssetBounds) (ms : AssetMeters) (deltas : List (Nat × UInt64)) : AssetMeters :=
  match spendVecTry64 bounds ms deltas with
  | some ms' => ms'
  | none => ms

/-- Invariant across all assets `a`: epoch spend within cap, vault free balance at or above reserve. -/
def MetersWithin (bounds : AssetBounds) (ms : AssetMeters) : Prop :=
  ∀ a, (ms a).1.toNat ≤ (bounds a).1.toNat ∧ (bounds a).2.toNat ≤ (ms a).2.toNat

/-- **An epoch opens within its bounds**: nothing is spent of any asset yet, and the vault has at least the reserve of each. -/
theorem metersWithin_open {bounds : AssetBounds} {free : Nat → UInt64} (reserve : ∀ a, (bounds a).2 ≤ free a) :
    MetersWithin bounds fun a => (0, free a) :=
  fun a => ⟨Nat.zero_le _, UInt64.le_iff_toNat_le.mp (reserve a)⟩

theorem spendAssetLeg64_keeps (bounds : AssetBounds) (ms ms' : AssetMeters) (leg : Nat × UInt64)
    (inv : MetersWithin bounds ms) (hok : spendAssetLeg64 bounds ms leg = some ms') :
    MetersWithin bounds ms' ∧
      ∀ a, (ms' a).1.toNat + (ms' a).2.toNat = (ms a).1.toNat + (ms a).2.toNat ∧
           (ms a).1.toNat ≤ (ms' a).1.toNat := by
  unfold spendAssetLeg64 at hok
  cases leg with
  | mk a₀ p =>
    dsimp only at hok
    split at hok
    · rename_i ok
      injection hok with hms
      subst hms
      have after := spend64_after ok
      have hsp := (spend64_iff _ _ _ _ _).mp ok
      unfold SpendOk at hsp
      have hp : p.toNat ≤ (ms a₀).2.toNat := hsp.2.1
      refine ⟨fun a => ?_, fun a => ?_⟩
      · by_cases ha : a = a₀
        · subst ha
          simp [setAssetMeter, after.1, after.2]
          omega
        · simp [setAssetMeter, ha]
          exact inv a
      · by_cases ha : a = a₀
        · subst ha
          simp [setAssetMeter, after.1, after.2]
          omega
        · simp [setAssetMeter, ha]
    · contradiction

theorem spendVecTry64_keeps (bounds : AssetBounds) :
    ∀ (deltas : List (Nat × UInt64)) (ms ms' : AssetMeters),
      MetersWithin bounds ms →
      spendVecTry64 bounds ms deltas = some ms' →
      MetersWithin bounds ms' ∧
        ∀ a, (ms' a).1.toNat + (ms' a).2.toNat = (ms a).1.toNat + (ms a).2.toNat ∧
             (ms a).1.toNat ≤ (ms' a).1.toNat
  | [], ms, ms', inv, h => by
    simp only [spendVecTry64] at h
    injection h with hms
    subst hms
    exact ⟨inv, fun _ => ⟨rfl, Nat.le_refl _⟩⟩
  | leg :: rest, ms, ms', inv, h => by
    simp only [spendVecTry64] at h
    split at h
    · contradiction
    · rename_i mid hleg
      obtain ⟨invMid, hMid⟩ := spendAssetLeg64_keeps bounds ms mid leg inv hleg
      obtain ⟨invOut, hOut⟩ := spendVecTry64_keeps bounds rest mid ms' invMid h
      refine ⟨invOut, fun a => ?_⟩
      have m1 := hMid a
      have m2 := hOut a
      omega

theorem spendVecStep64_keeps (bounds : AssetBounds) (ms : AssetMeters) (deltas : List (Nat × UInt64))
    (inv : MetersWithin bounds ms) :
    MetersWithin bounds (spendVecStep64 bounds ms deltas) ∧
      ∀ a, (spendVecStep64 bounds ms deltas a).1.toNat + (spendVecStep64 bounds ms deltas a).2.toNat
            = (ms a).1.toNat + (ms a).2.toNat ∧
           (ms a).1.toNat ≤ (spendVecStep64 bounds ms deltas a).1.toNat := by
  unfold spendVecStep64
  cases htry : spendVecTry64 bounds ms deltas with
  | none => exact ⟨inv, fun _ => ⟨rfl, Nat.le_refl _⟩⟩
  | some ms' => exact spendVecTry64_keeps bounds deltas ms ms' inv htry

/-- Multi-asset `DeltaVec` epoch conservation and floor theorem: across any sequence of multi-asset
`DeltaVec` spend proposals in an epoch, every asset stays within its epoch cap, at or above its
reserve floor, and conserves `epochSpent + vaultFree`. -/
theorem epoch_vec_run (bounds : AssetBounds) (proposals : List (List (Nat × UInt64))) (ms : AssetMeters)
    (inv : MetersWithin bounds ms) :
    MetersWithin bounds (proposals.foldl (spendVecStep64 bounds) ms) ∧
      ∀ a, (proposals.foldl (spendVecStep64 bounds) ms a).1.toNat +
             (proposals.foldl (spendVecStep64 bounds) ms a).2.toNat
            = (ms a).1.toNat + (ms a).2.toNat ∧
           (ms a).1.toNat ≤ (proposals.foldl (spendVecStep64 bounds) ms a).1.toNat := by
  induction proposals generalizing ms with
  | nil => exact ⟨inv, fun _ => ⟨rfl, Nat.le_refl _⟩⟩
  | cons deltas rest ih =>
    obtain ⟨inv1, h1⟩ := spendVecStep64_keeps bounds ms deltas inv
    obtain ⟨inv2, h2⟩ := ih (spendVecStep64 bounds ms deltas) inv1
    simp only [List.foldl_cons]
    refine ⟨inv2, fun a => ?_⟩
    have a1 := h1 a
    have a2 := h2 a
    omega

end PanZk.Zkvm.SolanaSquared.Sovereign
