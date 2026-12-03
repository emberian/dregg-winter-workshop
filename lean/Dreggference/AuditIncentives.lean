-- SPDX-License-Identifier: Apache-2.0 OR MIT
import Dreggference.Tactics
import Dreggference.VaultInvariants

/-!
# Post-commit probabilistic audit: rate, detection, and incentive compatibility

A worker commits a batch of steps with a `BatchAttest` (two 32-byte roots, no opened rows).
After the commit, a beacon seed fixes which steps are opened: step `i` of batch `b` is audited
iff `H(seed, channel, b, i) mod 10000 < auditBps`. This file models that rule with exact
natural-number arithmetic (probabilities are scaled by powers of `10000`).

* `audit_rate_exact`: over the `10000` equally likely residues, exactly `auditBps` select a step.
* `detection_ge_single`: with `k >= 1` falsified steps, the probability that at least one is
  audited is at least `auditBps / 10000`.
* `strict_audit_deterrence`: if `auditBps * slash > 10000 * stepFee * k`, a worker that falsifies
  `k` steps has strictly negative expected value, so honest execution strictly dominates.
* `deployed_audit_deterrence`: the same with `slash` taken from the deployed `$DREGG` bond rule
  (`slashBps = 5000` of the bond at risk).

The sampling is per step and independent across steps, which is what a hash of
`(seed, step index)` gives.
-/

namespace Dreggference.AuditIncentives

open Dreggference.VaultInvariants

set_option autoImplicit false

/-- Basis-point denominator. -/
def D : Nat := 10000

theorem D_pos : 0 < D := by unfold D; decide

/-! ## 1. The audit rule selects exactly `auditBps` residues out of `D` -/

/-- A step is audited iff its hash residue is below the rate. -/
def audited (auditBps residue : Nat) : Bool := decide (residue < auditBps)

theorem audit_rate_exact {auditBps : Nat} (h : auditBps ≤ D) :
    ((List.range D).filter (audited auditBps)).length = auditBps := by
  have key : ∀ n m : Nat, m ≤ n →
      ((List.range n).filter (fun r => decide (r < m))).length = m := by
    intro n
    induction n with
    | zero => intro m hm; simp at hm; subst hm; simp
    | succ n ih =>
      intro m hm
      rw [List.range_succ, List.filter_append]
      by_cases hmn : m ≤ n
      · have := ih m hmn
        have hn : ¬ n < m := Nat.not_lt.mpr hmn
        simp [hn, this]
      · have hm' : m = n + 1 := by omega
        subst hm'
        have hall : (List.range n).filter (fun r => decide (r < n + 1)) = List.range n := by
          apply List.filter_eq_self.mpr
          intro r hr
          simp at hr ⊢; omega
        simp [hall]
  exact key D auditBps h

/-- Expected number of audited steps in a batch of `b` steps, truncated. -/
def expectedAudited (b auditBps : Nat) : Nat := b * auditBps / D

/-- At the default `100 bps`, audit traffic is one step in a hundred. -/
theorem audit_traffic_one_percent (b : Nat) : expectedAudited (100 * b) 100 = b := by
  unfold expectedAudited D
  omega

/-- Audit traffic never exceeds the full-check traffic, and is exactly `rate * b`. -/
theorem audit_traffic_le {auditBps : Nat} (b : Nat) (h : auditBps ≤ D) :
    expectedAudited b auditBps ≤ b := by
  unfold expectedAudited
  exact Nat.div_le_of_le_mul (by
    have : b * auditBps ≤ b * D := Nat.mul_le_mul_left _ h
    rw [Nat.mul_comm D b]; exact this)

/-! ## 2. Detection probability -/

/-- Scaled probability that none of `k` falsified steps is audited: `(D - bps)^k / D^k`. -/
def escapeNum (auditBps k : Nat) : Nat := (D - auditBps) ^ k

/-- Scaled probability that at least one of `k` falsified steps is audited: `1 - escape`. -/
def detectNum (auditBps k : Nat) : Nat := D ^ k - escapeNum auditBps k

theorem escape_le {auditBps : Nat} (k : Nat) : escapeNum auditBps k ≤ D ^ k :=
  Nat.pow_le_pow_left (Nat.sub_le _ _) k

/-- Over `D^k` equally likely outcomes, at least `auditBps * D^(k-1)` audit a falsified step:
the detection probability is at least `auditBps / D` for every `k >= 1`. -/
theorem detection_ge_single {auditBps : Nat} (h : auditBps ≤ D) {k : Nat} (hk : 1 ≤ k) :
    auditBps * D ^ (k - 1) ≤ detectNum auditBps k := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  simp only [detectNum, escapeNum, Nat.add_sub_cancel]
  have hq : (D - auditBps) ^ j ≤ D ^ j := Nat.pow_le_pow_left (Nat.sub_le _ _) j
  have h1 : (D - auditBps) ^ (j + 1) ≤ (D - auditBps) * D ^ j := by
    rw [Nat.pow_succ, Nat.mul_comm]
    exact Nat.mul_le_mul_left _ hq
  have h2 : D ^ (j + 1) = D * D ^ j := by rw [Nat.pow_succ, Nat.mul_comm]
  have h3 : auditBps * D ^ j + (D - auditBps) * D ^ j = D * D ^ j := by
    rw [← Nat.add_mul]; congr 1; omega
  omega

/-- At least one falsified step is detected with positive probability whenever the rate is. -/
theorem detection_pos {auditBps : Nat} (h : auditBps ≤ D) (hp : 0 < auditBps) {k : Nat}
    (hk : 1 ≤ k) : 0 < detectNum auditBps k := by
  have := detection_ge_single h hk
  have hD : 0 < D ^ (k - 1) := Nat.pow_pos D_pos
  exact Nat.lt_of_lt_of_le (Nat.mul_pos hp hD) this

/-- A full-rate audit (`10000 bps`) detects every falsified step. -/
theorem full_rate_detects {k : Nat} (hk : 1 ≤ k) : detectNum D k = D ^ k := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  simp [detectNum, escapeNum, Nat.sub_self, Nat.pow_succ]

/-! ## 3. Strict incentive compatibility -/

/-- Expected value to the worker of falsifying `k` steps, scaled by `D^k`: the compute saved
(`k * stepFee`) is certain, the slash `slash` is paid with probability `detectNum / D^k`. -/
def cheatEV (stepFee slash auditBps k : Nat) : Int :=
  (k * stepFee * D ^ k : Nat) - (detectNum auditBps k * slash : Nat)

/-- Honest execution saves nothing and is never slashed. -/
def honestEV : Int := 0

/-- With `auditBps * slash > 10000 * stepFee * k`, falsifying `k >= 1` steps has strictly
negative expected value, so honest execution strictly dominates. -/
theorem strict_audit_deterrence {stepFee slash auditBps k : Nat} (h : auditBps ≤ D)
    (hk : 1 ≤ k) (hdet : D * stepFee * k < auditBps * slash) :
    cheatEV stepFee slash auditBps k < honestEV := by
  unfold cheatEV honestEV
  have hd := detection_ge_single h hk
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at hd
  have hpow : D ^ (j + 1) = D * D ^ j := by rw [Nat.pow_succ, Nat.mul_comm]
  have hA : (j + 1) * stepFee * D ^ (j + 1) = (D * stepFee * (j + 1)) * D ^ j := by
    rw [hpow]; ac_rfl
  have hB : auditBps * D ^ j * slash ≤ detectNum auditBps (j + 1) * slash :=
    Nat.mul_le_mul_right _ hd
  have hC : (D * stepFee * (j + 1)) * D ^ j < (auditBps * slash) * D ^ j :=
    Nat.mul_lt_mul_of_pos_right hdet (Nat.pow_pos D_pos)
  have hE : auditBps * slash * D ^ j = auditBps * D ^ j * slash := by ac_rfl
  have hlt : (j + 1) * stepFee * D ^ (j + 1) < detectNum auditBps (j + 1) * slash := by
    rw [hA]; rw [hE] at hC; exact Nat.lt_of_lt_of_le hC hB
  exact Int.sub_neg_of_lt (by exact_mod_cast hlt)

/-- The single-step case, in the form `audit_bps * slash > 10000 * step_fee`. -/
theorem strict_audit_deterrence_one_step {stepFee slash auditBps : Nat} (h : auditBps ≤ D)
    (hdet : D * stepFee < auditBps * slash) :
    cheatEV stepFee slash auditBps 1 < honestEV :=
  strict_audit_deterrence h (Nat.le_refl 1) (by simpa using hdet)

/-- Deterring every cheat size up to a batch of `B` steps reduces to the `k = B` condition. -/
theorem deterrence_for_all_sizes {stepFee slash auditBps B : Nat} (h : auditBps ≤ D)
    (hdet : D * stepFee * B < auditBps * slash) {k : Nat} (hk : 1 ≤ k) (hkB : k ≤ B) :
    cheatEV stepFee slash auditBps k < honestEV := by
  apply strict_audit_deterrence h hk
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ hkB) hdet

/-! ## 4. Deployed `$DREGG` parameters -/

/-- The slash drawn from a bond (`bonded + unbonding`) under the deployed `slashBps = 5000`. -/
def deployedSlash (bondAtRisk : Nat) : Nat :=
  (computeSlashSplit deployedBpsDenom bondAtRisk deployedSlashBps).slashTotal

theorem deployedSlash_eq (bondAtRisk : Nat) : deployedSlash bondAtRisk = bondAtRisk / 2 := by
  unfold deployedSlash computeSlashSplit deployedBpsDenom deployedSlashBps
  simp only
  omega

/-- A worker whose bond at risk is `bond` and who audits at `auditBps` is strictly deterred from
falsifying up to `B` steps worth `stepFee` each, whenever
`auditBps * (bond / 2) > 10000 * stepFee * B`. -/
theorem deployed_audit_deterrence {bond stepFee auditBps B k : Nat} (h : auditBps ≤ D)
    (hdet : D * stepFee * B < auditBps * (bond / 2)) (hk : 1 ≤ k) (hkB : k ≤ B) :
    cheatEV stepFee (deployedSlash bond) auditBps k < honestEV := by
  rw [deployedSlash_eq]
  exact deterrence_for_all_sizes h hdet hk hkB

/-- A concrete instance at the default rate: `100 bps`, a `10^11` base-unit bond (the deployed
bond cap), and a batch of `256` steps pay a worker no more than `1.9 * 10^6` base units per step
before cheating becomes strictly unprofitable. -/
theorem deployed_default_instance :
    cheatEV 1900000 (deployedSlash deployedMaxBondCap) 100 256 < honestEV := by
  have h : D * 1900000 * 256 < 100 * (deployedMaxBondCap / 2) := by
    unfold D deployedMaxBondCap; decide
  rw [deployedSlash_eq]
  exact strict_audit_deterrence (by unfold D; decide) (by decide) (by
    simpa [deployedMaxBondCap] using h)

end Dreggference.AuditIncentives
