-- SPDX-License-Identifier: Apache-2.0 OR MIT
/-!
# Scalar decisions of a CommonsMind keeper step

`panzk-zkvm/build.rs` compiles this file by itself and links the exports
into `commons_mind.rs`, which has no copy of any rule below:

* `spend64`, `spentAfter64`, `freeAfter64`: what a self-scheduled wakeup
  may take from the keyless vault (epoch cap, vault balance, floor reserve);
* `mail64`, `mailAfter64`: what an external-mail turn takes from the mail
  escrow, and that it takes nothing from the vault;
* `openEnvelope64`, `openWorker64`, `openReceipt64`: which conditions an
  open-weights step, its worker and each signed replay receipt must meet,
  and which one is reported first when several fail.

Each theorem relates an exported machine-word function to a statement over
natural numbers, for every input. `epoch_run` is about the exports
themselves, folded over any sequence of proposed spends.

The comparisons of digests and the signature and replay checks are made by
the Rust and arrive here as one byte each (1 when the two values agree).
What is decided here is which of them are required and in what order.

This file imports nothing, so that the build needs only the toolchain.
-/
namespace PanZk.Bushel.CommonsMindDecide
set_option autoImplicit false

/-! ## Treasury -/

/-- A self-scheduled wakeup may spend `proposed`: the epoch total stays
within its cap, the vault holds the amount, and the floor reserve stays. -/
def SpendOk (epochSpent proposed maxEpochSpend vaultFree floorReserve : Nat) : Prop :=
  epochSpent + proposed ≤ maxEpochSpend ∧ proposed ≤ vaultFree ∧
    floorReserve ≤ vaultFree - proposed

instance (e p m f r : Nat) : Decidable (SpendOk e p m f r) := by
  unfold SpendOk; infer_instance

/-- The linked decision: 0 accepts, 1 is the epoch cap, 2 the vault
balance, 3 the floor reserve. No difference is taken before its bound. -/
@[export dww_cm_spend]
def spend64 (epochSpent proposed maxEpochSpend vaultFree floorReserve : UInt64) : UInt8 :=
  if proposed ≤ maxEpochSpend then
    if epochSpent ≤ maxEpochSpend - proposed then
      if proposed ≤ vaultFree then
        if floorReserve ≤ vaultFree - proposed then 0 else 3
      else 2
    else 1
  else 1

/-- The epoch total after an accepted spend. -/
@[export dww_cm_spent_after]
def spentAfter64 (epochSpent proposed : UInt64) : UInt64 := epochSpent + proposed

/-- The vault's free balance after an accepted spend. -/
@[export dww_cm_free_after]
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

/-- One keeper step's effect on the pair (epoch total, vault free balance):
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

/-- Within one epoch, whatever spends keepers propose and in whatever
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

/-! ## Mail gas -/

/-- An external-mail turn draws nothing from the vault and its gas is in
the mail escrow. -/
def MailOk (escrow minMailGas proposed : Nat) : Prop := proposed = 0 ∧ minMailGas ≤ escrow

instance (e g p : Nat) : Decidable (MailOk e g p) := by
  unfold MailOk; infer_instance

/-- The linked decision: 0 accepts, 1 is a draw on the vault, 2 an escrow
below the gas of one turn. -/
@[export dww_cm_mail]
def mail64 (escrow minMailGas proposed : UInt64) : UInt8 :=
  if proposed = 0 then
    if minMailGas ≤ escrow then 0 else 2
  else 1

/-- The mail escrow after an accepted external-mail turn. -/
@[export dww_cm_mail_after]
def mailAfter64 (escrow minMailGas : UInt64) : UInt64 := escrow - minMailGas

theorem mail64_spec (e g p : UInt64) :
    mail64 e g p =
      if p.toNat ≠ 0 then 1 else if e.toNat < g.toNat then 2 else 0 := by
  unfold mail64
  by_cases hp : p = 0
  · subst hp
    by_cases hg : g ≤ e
    · have hg' := UInt64.le_iff_toNat_le.mp hg
      have : ¬ e.toNat < g.toNat := by omega
      simp [hg, this]
    · have hg' := mt UInt64.le_iff_toNat_le.mpr hg
      have : e.toNat < g.toNat := by omega
      simp [hg, this]
  · have : p.toNat ≠ 0 := fun z => hp (UInt64.toNat_inj.mp (by simpa using z))
    simp [hp, this]

theorem mail64_iff (e g p : UInt64) :
    mail64 e g p = 0 ↔ MailOk e.toNat g.toNat p.toNat := by
  rw [mail64_spec]
  unfold MailOk
  repeat' split
  all_goals simp
  all_goals omega

theorem mail64_after {e g p : UInt64} (ok : mail64 e g p = 0) :
    (mailAfter64 e g).toNat = e.toNat - g.toNat ∧ p = 0 := by
  have h := (mail64_iff e g p).mp ok
  unfold MailOk at h
  exact ⟨UInt64.toNat_sub_of_le e g (UInt64.le_iff_toNat_le.mpr h.2),
    UInt64.toNat_inj.mp (by simpa using h.1)⟩

/-! ## Open-weights cognition -/

/-- One rung of a refusal ladder: a nonzero code when its condition fails,
otherwise whatever the remaining rungs say. -/
theorem rung (c : Prop) [Decidable c] (k rest : UInt8) (hk : k ≠ 0) :
    (if c then k else rest) = 0 ↔ ¬ c ∧ rest = 0 := by
  by_cases h : c <;> simp [h, hk]

/-- What an open-weights step must show before any receipt is read. The
`Bool` fields are equalities of digests the host computes. -/
structure OpenEnvelope where
  /-- The step repeats the host's sealed inbox root. -/
  inbox : Bool
  /-- It repeats the slot the host sealed the inbox at. -/
  sealedAt : Bool
  /-- It repeats the beacon the host read. -/
  beacon : Bool
  sealSlot : Nat
  beaconSlot : Nat
  /-- The state root fixed before the beacon is the step's pre-root. -/
  state : Bool
  /-- The seed is the one derived from that root, the inbox and the beacon. -/
  seed : Bool
  /-- The opened constitution, cortex and mail tokens match their digests. -/
  constitution : Bool
  cortex : Bool
  mail : Bool
  /-- Tokens generated, and the most the constitution allows. -/
  thought : Nat
  maxThought : Nat
  /-- The post-state's cortex is the pre-state's with the tokens appended. -/
  next : Bool

def OpenEnvelope.Ok (v : OpenEnvelope) : Prop :=
  v.inbox ∧ v.sealedAt ∧ v.beacon ∧ v.sealSlot < v.beaconSlot ∧ v.state ∧ v.seed ∧
    v.constitution ∧ v.cortex ∧ v.mail ∧ 0 < v.thought ∧ v.thought ≤ v.maxThought ∧ v.next

/-- The linked decision: 0 accepts, otherwise the first condition of
`OpenEnvelope.Ok` that fails, counted from 1 (the two bounds on `thought`
share 10). -/
@[export dww_cm_open_envelope]
def openEnvelope64 (sealSlot beaconSlot thought maxThought : UInt64)
    (inbox sealedAt beacon state seed constitution cortex mail next : UInt8) : UInt8 :=
  if inbox ≠ 1 then 1
  else if sealedAt ≠ 1 then 2
  else if beacon ≠ 1 then 3
  else if beaconSlot ≤ sealSlot then 4
  else if state ≠ 1 then 5
  else if seed ≠ 1 then 6
  else if constitution ≠ 1 then 7
  else if cortex ≠ 1 then 8
  else if mail ≠ 1 then 9
  else if thought = 0 then 10
  else if maxThought < thought then 10
  else if next ≠ 1 then 11
  else 0

theorem openEnvelope64_iff (sealSlot beaconSlot thought maxThought : UInt64)
    (inbox sealedAt beacon state seed constitution cortex mail next : UInt8) :
    openEnvelope64 sealSlot beaconSlot thought maxThought
        inbox sealedAt beacon state seed constitution cortex mail next = 0 ↔
      OpenEnvelope.Ok {
        inbox := inbox == 1, sealedAt := sealedAt == 1, beacon := beacon == 1
        sealSlot := sealSlot.toNat, beaconSlot := beaconSlot.toNat
        state := state == 1, seed := seed == 1, constitution := constitution == 1
        cortex := cortex == 1, mail := mail == 1
        thought := thought.toNat, maxThought := maxThought.toNat, next := next == 1 } := by
  unfold openEnvelope64 OpenEnvelope.Ok
  have zero : thought = 0 ↔ thought.toNat = 0 :=
    ⟨fun h => by simp [h], fun h => UInt64.toNat_inj.mp (by simpa using h)⟩
  simp (config := { decide := true }) only [rung, beq_iff_eq, Decidable.not_not, ne_eq,
    UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt, zero, Nat.not_le, Nat.not_lt, and_true]
  constructor
  · rintro ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12⟩
    exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, by omega, a11, a12⟩
  · rintro ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12⟩
    exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, by omega, a11, a12⟩

/-- The worker named by the evidence is registered with the host and its
bond is at least the constitution's minimum. 0 accepts, 1 is an unknown
worker, 2 a bond below the minimum. -/
@[export dww_cm_open_worker]
def openWorker64 (bond minBond : UInt64) (registered : UInt8) : UInt8 :=
  if registered ≠ 1 then 1 else if bond < minBond then 2 else 0

theorem openWorker64_iff (bond minBond : UInt64) (registered : UInt8) :
    openWorker64 bond minBond registered = 0 ↔
      registered = 1 ∧ minBond.toNat ≤ bond.toNat := by
  unfold openWorker64
  simp (config := { decide := true }) only [rung, Decidable.not_not, ne_eq,
    UInt64.lt_iff_toNat_lt, Nat.not_lt, and_true]

/-- What one signed replay receipt must show. The `Bool` fields are the
signature check and equalities of receipt fields with values the host
derives from the step. -/
structure OpenReceipt where
  /-- The receipt verifies under the bonded worker's key. -/
  signature : Bool
  /-- Its plan and model are the constitution's pinned ones. -/
  plan : Bool
  model : Bool
  /-- Its prompt digest is that of the opened prompt tokens. -/
  prompt : Bool
  /-- Its lease names this agent, episode, canonical prompt and seed. -/
  lease : Bool
  /-- Its position in the run, and the step it signs. -/
  index : Nat
  step : Nat
  /-- Its chain digest is the run's after the earlier tokens. -/
  chain : Bool
  temperature : Nat
  pinnedTemperature : Nat
  /-- Both draw nonces are the ones derived from the seed and the step. -/
  draw : Bool
  /-- It signs the token the evidence lists at this position. -/
  token : Bool

def OpenReceipt.Ok (r : OpenReceipt) : Prop :=
  r.signature ∧ r.plan ∧ r.model ∧ r.prompt ∧ r.lease ∧ r.step = r.index ∧ r.chain ∧
    r.temperature = r.pinnedTemperature ∧ r.draw ∧ r.token

/-- The linked decision: 0 accepts, otherwise the first condition of
`OpenReceipt.Ok` that fails, counted from 1. -/
@[export dww_cm_open_receipt]
def openReceipt64 (index step temperature pinnedTemperature : UInt64)
    (signature plan model prompt lease chain draw token : UInt8) : UInt8 :=
  if signature ≠ 1 then 1
  else if plan ≠ 1 then 2
  else if model ≠ 1 then 3
  else if prompt ≠ 1 then 4
  else if lease ≠ 1 then 5
  else if step ≠ index then 6
  else if chain ≠ 1 then 7
  else if temperature ≠ pinnedTemperature then 8
  else if draw ≠ 1 then 9
  else if token ≠ 1 then 10
  else 0

theorem openReceipt64_iff (index step temperature pinnedTemperature : UInt64)
    (signature plan model prompt lease chain draw token : UInt8) :
    openReceipt64 index step temperature pinnedTemperature
        signature plan model prompt lease chain draw token = 0 ↔
      OpenReceipt.Ok {
        signature := signature == 1, plan := plan == 1, model := model == 1
        prompt := prompt == 1, lease := lease == 1
        index := index.toNat, step := step.toNat, chain := chain == 1
        temperature := temperature.toNat, pinnedTemperature := pinnedTemperature.toNat
        draw := draw == 1, token := token == 1 } := by
  unfold openReceipt64 OpenReceipt.Ok
  have eqNat : ∀ a b : UInt64, a = b ↔ a.toNat = b.toNat :=
    fun a b => ⟨fun h => by rw [h], fun h => UInt64.toNat_inj.mp h⟩
  simp (config := { decide := true }) only [rung, beq_iff_eq, Decidable.not_not, ne_eq,
    eqNat, and_true]

end PanZk.Bushel.CommonsMindDecide
