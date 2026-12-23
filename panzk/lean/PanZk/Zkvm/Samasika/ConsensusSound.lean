-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.Samasika.ForkChoice

/-!
# What the Samasika rules give a chain

* Seed freeze: past the cutoff of an epoch, blocks no longer move the seed of the next one.
-/

namespace PanZk.Zkvm.Samasika

open PanZk.Zkvm.SolanaSquared.Book (Dg)

set_option autoImplicit false

/-! ## The epoch seed -/

/-- A block of epoch `e` at or past the cutoff. -/
def PastCutoff (p : Params) (e : Nat) (b : Block) : Prop := p.epochOf b.slot = e ∧ p.inSeedRange b.slot = false

/-- Blocks past the cutoff leave the epoch and everything the next epoch starts from as they were. -/
theorem replay_past_cutoff {p : Params} {mix : Dg → Dg → Dg} {bs : List Block} {s : SamasikaSummary}
    (h : ∀ b, b ∈ bs → PastCutoff p s.epoch b) :
    let r := replay p mix s bs
    r.epoch = s.epoch ∧ r.nextSeedEta = s.nextSeedEta ∧ r.nextStakingRoot = s.nextStakingRoot ∧
      r.nextLock = s.nextLock ∧ r.stakingLock = s.stakingLock := by
  induction bs generalizing s with
  | nil => exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  | cons b bs ih =>
    obtain ⟨he, hr⟩ := h b (by simp)
    have e1 : (step p mix s b).epoch = s.epoch := he
    have := ih (s := step p mix s b) fun c hc => e1 ▸ h c (by simp [hc])
    simpa [replay, step, stepDensity, he, hr] using this

/-- **Seed freeze.** From one state, let two chains continue with any blocks past the cutoff of its epoch, and then each
with a first block of a later epoch. Both draw that epoch with the same seed and the same stake. -/
theorem next_epoch_seed_fixed {p : Params} {mix : Dg → Dg → Dg} {s : SamasikaSummary} {bs cs : List Block}
    {b c : Block} (hbs : ∀ x, x ∈ bs → PastCutoff p s.epoch x) (hcs : ∀ x, x ∈ cs → PastCutoff p s.epoch x)
    (hb : p.epochOf b.slot ≠ s.epoch) (hc : p.epochOf c.slot ≠ s.epoch) :
    (replay p mix s (bs ++ [b])).seedEta = (replay p mix s (cs ++ [c])).seedEta ∧
      (replay p mix s (bs ++ [b])).stakingRoot = (replay p mix s (cs ++ [c])).stakingRoot := by
  obtain ⟨e1, s1, r1, _, _⟩ := replay_past_cutoff (mix := mix) hbs
  obtain ⟨e2, s2, r2, _, _⟩ := replay_past_cutoff (mix := mix) hcs
  simp only [replay_append]
  generalize replay p mix s bs = u at *
  generalize replay p mix s cs = v at *
  simp [replay, step, e1, e2, hb, hc, s1, s2, r1, r2]

/-- **No cutoff.** If every slot moved the next seed, the producer of an epoch's last slot would have two seeds to choose
from, by publishing its block or keeping it. With the cutoff both choices give the same seed. -/
#tooth tooth_last_slot_moves_the_seed :
    let open_ : Params := { toyParams with seedCutoff := 60, seedCutoff_le := by decide }
    let d (n : Nat) : Dg := ⟨BitVec.ofNat 64 n, 0#64, 0#64, 0#64⟩
    let last : Block := ⟨59, d 7, d 0, d 0⟩
    let next : Block := ⟨60, d 8, d 0, d 0⟩
    let seed (p : Params) (bs : List Block) := (replay p (fun _ v => v) (genesis p (d 1) (d 0) (d 0)) bs).seedEta
    seed open_ [last, next] ≠ seed open_ [next] ∧ seed toyParams [last, next] = seed toyParams [next] := by
  decide +kernel

#assert_std_axioms next_epoch_seed_fixed tooth_last_slot_moves_the_seed

end PanZk.Zkvm.Samasika
