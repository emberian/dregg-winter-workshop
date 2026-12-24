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

end PanZk.Zkvm.SolanaSquared.Sovereign
