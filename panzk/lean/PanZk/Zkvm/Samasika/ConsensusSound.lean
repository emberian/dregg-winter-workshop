-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.Samasika.ForkChoice
import PanZk.Zkvm.Samasika.VrfThreshold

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

/-! ## Slots won -/

/-- A block producer: its stake, whether it follows the rules, and its VRF output at each slot. -/
structure Producer where
  stake : Nat
  honest : Bool
  vrf : Nat → Dg

/-- Some producer of the given kind wins slot `t`, by the integer threshold of `VrfThreshold`. -/
def won (ps : List Producer) (total : Nat) (honest : Bool) (t : Nat) : Bool :=
  ps.any fun q => q.honest == honest && wins (q.vrf t) q.stake total

/-- How many slots of `[a, b)` satisfy `w`. -/
def slotsIn (w : Nat → Bool) (a b : Nat) : Nat := (List.range b).countP fun t => decide (a ≤ t) && w t

theorem slotsIn_succ (w : Nat → Bool) (a b : Nat) :
    slotsIn w a (b + 1) = slotsIn w a b + if a ≤ b ∧ w b = true then 1 else 0 := by
  simp [slotsIn, List.range_succ, List.countP_append, List.countP_cons]

theorem slotsIn_empty (w : Nat → Bool) {a b : Nat} (h : b ≤ a) : slotsIn w a b = 0 := by
  simp only [slotsIn, List.countP_eq_zero, List.mem_range, Bool.and_eq_true, decide_eq_true_eq]
  omega

/-- The blocks of a chain in `[a, b)`, by their slots. -/
def blocksIn (l : List Nat) (a b : Nat) : Nat := l.countP fun t => decide (a ≤ t) && decide (t < b)

theorem blocksIn_succ (l : List Nat) {a b : Nat} (h : a ≤ b) :
    blocksIn l a (b + 1) = blocksIn l a b + blocksIn l b (b + 1) := by
  induction l with
  | nil => rfl
  | cons t l ih =>
    simp only [blocksIn, List.countP_cons, Bool.and_eq_true, decide_eq_true_eq] at ih ⊢
    rw [ih]
    by_cases h1 : t = b
    · subst h1; simp [h]; omega
    · by_cases h2 : a ≤ t ∧ t < b
      · rw [ite_eq_left (by omega), ite_eq_left h2, ite_eq_right (by omega)]; omega
      · rw [ite_eq_right (by omega), ite_eq_right h2, ite_eq_right (by omega)]; omega

theorem blocksIn_empty (l : List Nat) {a b : Nat} (h : b ≤ a) : blocksIn l a b = 0 := by
  simp only [blocksIn, List.countP_eq_zero, Bool.and_eq_true, decide_eq_true_eq]
  omega

/-- A chain whose blocks in `[a, b)` are all in slots of `w` has at most as many there as `w`. -/
theorem blocksIn_le_slotsIn {w : Nat → Bool} {l : List Nat} {a b : Nat} (hl : l.Pairwise (· < ·))
    (h : ∀ t, t ∈ l → a ≤ t → t < b → w t = true) : blocksIn l a b ≤ slotsIn w a b := by
  induction b with
  | zero => rw [blocksIn_empty l (Nat.zero_le _)]; exact Nat.zero_le _
  | succ b ih =>
    by_cases hab : a ≤ b
    · have h1 := ih fun t ht h1 h2 => h t ht h1 (by omega)
      have h2 : blocksIn l b (b + 1) ≤ 1 := countP_interval_le hl b 1
      rw [blocksIn_succ l hab, slotsIn_succ]
      by_cases hw : w b = true
      · rw [ite_eq_left ⟨hab, hw⟩]; omega
      · have : blocksIn l b (b + 1) = 0 := by
          simp only [blocksIn, List.countP_eq_zero, Bool.and_eq_true, decide_eq_true_eq]
          intro t ht hx
          have e : t = b := by omega
          exact hw (e ▸ h t ht (by omega) (by omega))
        omega
    · rw [blocksIn_empty l (by omega)]; exact Nat.zero_le _

/-- A chain with a block in every slot of `w` in `[a, b)` has at least as many there as `w`. -/
theorem slotsIn_le_blocksIn {w : Nat → Bool} {l : List Nat} {a b : Nat}
    (h : ∀ t, a ≤ t → t < b → w t = true → t ∈ l) : slotsIn w a b ≤ blocksIn l a b := by
  induction b with
  | zero => rw [slotsIn_empty w (Nat.zero_le _)]; exact Nat.zero_le _
  | succ b ih =>
    by_cases hab : a ≤ b
    · have h1 := ih fun t h1 h2 hw => h t h1 (by omega) hw
      rw [blocksIn_succ l hab, slotsIn_succ]
      by_cases hw : w b = true
      · have : 0 < blocksIn l b (b + 1) := by
          simp only [blocksIn, List.countP_pos_iff, Bool.and_eq_true, decide_eq_true_eq]
          exact ⟨b, h b hab (by omega) hw, by omega⟩
        rw [ite_eq_left ⟨hab, hw⟩]; omega
      · rw [ite_eq_right (fun h => hw h.2)]; omega
    · rw [slotsIn_empty w (by omega)]; exact Nat.zero_le _

/-! ## Chain growth -/

/-- Messages between honest producers arrive within `delay` slots. `len t` is the length of the longest honest chain
published by slot `t`, and `w` the slots honest producers win: the winner of slot `t` has seen everything honest up to
`t - delay` and publishes a block on a chain at least that long. -/
structure Delivery (delay : Nat) (w : Nat → Bool) (len : Nat → Nat) : Prop where
  delay_pos : 0 < delay
  keeps : ∀ t, len t ≤ len (t + 1)
  extends_seen : ∀ t, delay ≤ t → w t = true → len (t - delay) + 1 ≤ len t

/-- Slot `t` is won, and none of the `delay - 1` slots before it: its winner has seen every earlier honest block. -/
def isolated (delay : Nat) (w : Nat → Bool) (t : Nat) : Bool :=
  w t && (List.range delay).all fun i => decide (i = 0) || !w (t - i)

theorem slotsIn_quiet {w : Nat → Bool} {a b c : Nat} (hbc : b ≤ c) (h : ∀ t, b ≤ t → t < c → w t = false) :
    slotsIn w a c = slotsIn w a b := by
  induction c with
  | zero => rw [show b = 0 by omega]
  | succ c ih =>
    by_cases e : b = c + 1
    · rw [e]
    · rw [slotsIn_succ, ih (by omega) fun t h1 h2 => h t h1 (by omega), ite_eq_right (by simp [h c (by omega)])]
      rfl

theorem Delivery.mono {delay : Nat} {w : Nat → Bool} {len : Nat → Nat} (d : Delivery delay w len) {a b : Nat}
    (h : a ≤ b) : len a ≤ len b := by
  induction b with
  | zero => rw [show a = 0 by omega]; exact Nat.le_refl _
  | succ b ih =>
    by_cases e : a = b + 1
    · rw [e]; exact Nat.le_refl _
    · exact Nat.le_trans (ih (by omega)) (d.keeps b)

/-- **Chain growth.** From slot `t₀` to slot `T` the honest chain grows by a block for every isolated honest slot from
`t₀ + delay` on. -/
theorem chain_growth {delay : Nat} {w : Nat → Bool} {len : Nat → Nat} (d : Delivery delay w len) {t₀ T : Nat}
    (h : t₀ ≤ T) : len t₀ + slotsIn (isolated delay w) (t₀ + delay) (T + 1) ≤ len T := by
  have hd := d.delay_pos
  induction T using Nat.strongRecOn with
  | ind T ih =>
    by_cases early : T < t₀ + delay
    · rw [slotsIn_empty _ (by omega)]; exact d.mono h
    · obtain ⟨S, rfl⟩ : ∃ S, T = S + 1 := ⟨T - 1, by omega⟩
      rw [slotsIn_succ]
      by_cases iso : isolated delay w (S + 1) = true
      · rw [ite_eq_left ⟨by omega, iso⟩]
        simp only [isolated, Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true, decide_eq_true_eq,
          Bool.not_eq_true'] at iso
        have quiet : slotsIn (isolated delay w) (t₀ + delay) (S + 1) =
            slotsIn (isolated delay w) (t₀ + delay) (S + 1 - delay + 1) := by
          refine slotsIn_quiet (by omega) fun t h1 h2 => ?_
          have := (iso.2 (S + 1 - t) (by omega)).resolve_left (by omega)
          rw [show S + 1 - (S + 1 - t) = t by omega] at this
          simp [isolated, this]
        have h1 := ih (S + 1 - delay) (by omega) (by omega)
        have h2 := d.extends_seen (S + 1) (by omega) iso.1
        omega
      · rw [ite_eq_right fun x => iso x.2]
        exact Nat.le_trans (ih S (by omega) (by omega)) (d.keeps S)

end PanZk.Zkvm.Samasika
