-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.Samasika.ForkChoice
import PanZk.Zkvm.Samasika.VrfThreshold

/-!
# What the Samasika rules give a chain

* Seed freeze (`next_epoch_seed_fixed`): past the cutoff of an epoch, blocks no longer move the seed or the stake of the
  next one.
* Chain growth (`chain_growth`): with messages delivered within `delay` slots, the honest chain grows by a block for
  every isolated honest slot.
* Short range (`short_range_persistence`): a reader keeps its chain, and with it every block up to the fork, against a
  chain whose later blocks are all in slots won by producers off the rules. A fork after the cutoff is short-range for a
  reader in the next epoch (`fork_after_cutoff_is_short_range`).
* Long range (`honest_chain_beats_long_range_fork`): a chain whose minimum window density is above the slots won off the
  rules in the ten sub-windows after the fork beats that fork, however long and dense the fork is later.

## What is assumed

The theorems are about the slots really won, by the integer threshold of `VrfThreshold`, and take two named
hypotheses, `ShortRangeMargin` and `LongRangeMargin`: comparisons between counts of won slots. How likely a margin is,
given the honest fraction of the stake, is in `MarginOdds` (the fraction of uniform VRF draws on which one fails) and
`MarginNumbers` (the slots to finality, the floor at `ssqParams`). Of the stake itself Lean has
`split_list_never_gains`: dividing a stake into more keys does not raise its chance at a slot.

`Delivery` is the network's delay bound together with the longest-chain rule for honest producers. `example_delivery`,
`example_short_margin` and `example_long_margin` establish all three for one run of two producers.

A lock checkpoint is a block hash that a chain carries, not a vote: no quorum signs it. It decides which rule applies.

Not covered: honest producers building on both sides of a fork. The other chain has none of their blocks after it.
-/

namespace PanZk.Zkvm.Samasika

open PanZk.Zkvm.SolanaSquared.Book (Dg)

set_option autoImplicit false

/-! ## The epoch seed -/

/-- A block of epoch `e` at or past the cutoff. -/
def PastCutoff (p : Params) (e : Nat) (b : Block) : Prop := p.epochOf b.slot = e ∧ p.inSeedRange b.slot = false

/-- The slots of epoch `e` from its cutoff on. -/
theorem pastCutoff_of_slot {p : Params} {e : Nat} {b : Block} (h : e * p.slotsPerEpoch + p.seedCutoff ≤ b.slot)
    (h' : b.slot < (e + 1) * p.slotsPerEpoch) : PastCutoff p e b := by
  rw [Nat.add_mul, Nat.one_mul] at h'
  obtain ⟨r, hr⟩ : ∃ r, b.slot = r + p.slotsPerEpoch * e := ⟨b.slot - p.slotsPerEpoch * e, by
    rw [Nat.mul_comm p.slotsPerEpoch e]; omega⟩
  have hc : p.slotsPerEpoch * e = e * p.slotsPerEpoch := Nat.mul_comm _ _
  have hlt : r < p.slotsPerEpoch := by omega
  constructor
  · rw [Params.epochOf, hr, Nat.add_mul_div_left _ _ p.slotsPerEpoch_pos, Nat.div_eq_of_lt hlt, Nat.zero_add]
  · rw [Params.inSeedRange, hr, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
    exact decide_eq_false (by omega)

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

/-! ## Short range -/

/-- The margin a short-range comparison needs, on the slots really won after the fork at `t₀`: producers off the rules
win fewer slots up to `now` than honest producers win isolated slots the reader has already heard of. -/
structure ShortRangeMargin (ps : List Producer) (total delay t₀ now : Nat) : Prop where
  heard : t₀ + delay ≤ now
  more : slotsIn (won ps total false) (t₀ + 1) (now + 1) <
    slotsIn (isolated delay (won ps total true)) (t₀ + delay) (now - delay + 1)

theorem ascending_length {t c : Nat} {bs : List Block} (h : Ascending t bs) (hc : ∀ b, b ∈ bs → b.slot ≤ c) :
    bs.length = blocksIn (bs.map Block.slot) (t + 1) (c + 1) := by
  have hp := (List.pairwise_cons.mp (ascending_pairwise h)).1
  rw [blocksIn, ← List.length_map (f := Block.slot), eq_comm, List.countP_eq_length]
  intro u hu
  have h1 := hp u hu
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hu
  have h2 := hc b hb
  simp only [Bool.and_eq_true, decide_eq_true_eq]; omega

/-- **Persistence.** The reader's chain and another one leave a common state `s`. The reader holds a chain at least as
long as every honest one it has heard of; the other's blocks after `s` are in slots won by producers off the rules. With
the margin, a short-range comparison keeps the reader's chain, and with it every block up to `s`. -/
theorem short_range_persistence {p : Params} {mix : Dg → Dg → Dg} {ps : List Producer} {total delay now : Nat}
    {len : Nat → Nat} {s : SamasikaSummary} {hs fs : List Block} {h₁ h₂ : Dg}
    (d : Delivery delay (won ps total true) len) (base : s.chainLength ≤ len s.globalSlot)
    (seen : len (now - delay) ≤ (replay p mix s hs).chainLength) (asc : Ascending s.globalSlot fs)
    (slots : ∀ b, b ∈ fs → b.slot ≤ now ∧ won ps total false b.slot = true)
    (margin : ShortRangeMargin ps total delay s.globalSlot now)
    (short : shortRange p now ⟨replay p mix s fs, h₂⟩ ⟨replay p mix s hs, h₁⟩ = true) :
    selectChain p now ⟨replay p mix s hs, h₁⟩ ⟨replay p mix s fs, h₂⟩ = ⟨replay p mix s hs, h₁⟩ := by
  have grow := chain_growth d (t₀ := s.globalSlot) (T := now - delay) (by have := margin.heard; omega)
  have fork : fs.length ≤ slotsIn (won ps total false) (s.globalSlot + 1) (now + 1) := by
    rw [ascending_length asc fun b hb => (slots b hb).1]
    refine blocksIn_le_slotsIn (List.pairwise_cons.mp (ascending_pairwise asc)).2 fun t ht _ _ => ?_
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ht
    exact (slots b hb).2
  have more := margin.more
  have longer : (replay p mix s fs).chainLength < (replay p mix s hs).chainLength := by
    rw [replay_length p mix s fs]; omega
  have := tieRank_of_longer (a := ⟨replay p mix s fs, h₂⟩) (b := ⟨replay p mix s hs, h₁⟩) longer
  have no : ¬ betterChain p now ⟨replay p mix s fs, h₂⟩ ⟨replay p mix s hs, h₁⟩ = true := by
    rw [better_short short]; omega
  simp [selectChain, no]

/-- Blocks of the state's own epoch leave its lock. -/
theorem replay_same_epoch {p : Params} {mix : Dg → Dg → Dg} {bs : List Block} {s : SamasikaSummary}
    (h : ∀ b, b ∈ bs → p.epochOf b.slot = s.epoch) :
    (replay p mix s bs).epoch = s.epoch ∧ (replay p mix s bs).stakingLock = s.stakingLock := by
  induction bs generalizing s with
  | nil => exact ⟨rfl, rfl⟩
  | cons b bs ih =>
    have e := h b (by simp)
    have e1 : (step p mix s b).epoch = s.epoch := e
    have := ih (s := step p mix s b) fun c hc => e1 ▸ h c (by simp [hc])
    simpa [replay, step, stepDensity, e] using this

/-- What a reader in the epoch after `s`'s finds as the anchor, whether the chain has reached that epoch or not. -/
theorem anchor_after_cutoff {p : Params} {mix : Dg → Dg → Dg} {s : SamasikaSummary} {bs cs : List Block} {now : Nat}
    (hbs : ∀ b, b ∈ bs → PastCutoff p s.epoch b) (hn : p.epochOf now ≠ s.epoch)
    (hcs : ∀ b, b ∈ cs → p.epochOf b.slot = p.epochOf now) :
    anchorAt p now (replay p mix s (bs ++ cs)) = s.nextLock := by
  obtain ⟨e, _, _, l, _⟩ := replay_past_cutoff (mix := mix) hbs
  rw [replay_append]
  generalize replay p mix s bs = u at *
  cases cs with
  | nil => simp [replay, anchorAt, e, hn, l]
  | cons c cs =>
    have hc := hcs c (by simp)
    have e1 : (step p mix u c).epoch = p.epochOf now := hc
    obtain ⟨e2, l2⟩ := replay_same_epoch (p := p) (mix := mix) (bs := cs) (s := step p mix u c)
      fun b hb => (hcs b (by simp [hb])).trans e1.symm
    have l3 : (step p mix u c).stakingLock = u.nextLock := by simp [step, hc, e, hn]
    change anchorAt p now (replay p mix (step p mix u c) cs) = _
    rw [anchorAt, ite_eq_left (by rw [e2, e1]), l2, l3, l]

/-- **A fork after the cutoff is short-range** for a reader in the next epoch. -/
theorem fork_after_cutoff_is_short_range {p : Params} {mix : Dg → Dg → Dg} {s : SamasikaSummary}
    {bs cs bs' cs' : List Block} {now : Nat} {h₁ h₂ : Dg} (hn : p.epochOf now ≠ s.epoch)
    (hbs : ∀ b, b ∈ bs → PastCutoff p s.epoch b) (hcs : ∀ b, b ∈ cs → p.epochOf b.slot = p.epochOf now)
    (hbs' : ∀ b, b ∈ bs' → PastCutoff p s.epoch b) (hcs' : ∀ b, b ∈ cs' → p.epochOf b.slot = p.epochOf now) :
    shortRange p now ⟨replay p mix s (bs ++ cs), h₁⟩ ⟨replay p mix s (bs' ++ cs'), h₂⟩ = true :=
  shortRange_iff.mpr ((anchor_after_cutoff hbs hn hcs).trans (anchor_after_cutoff hbs' hn hcs').symm)

/-! ## Long range -/

/-- The first slot of the critical window: the first sub-window that starts after the fork. -/
def criticalStart (p : Params) (fork : Nat) : Nat := (p.subWindow fork + 1) * p.subWindowSlots

theorem lt_criticalStart (p : Params) (fork : Nat) : fork < criticalStart p fork := by
  have := Nat.lt_div_mul_add (a := fork) p.subWindowSlots_pos
  rwa [criticalStart, Nat.add_mul, Nat.one_mul]

/-- **The critical window bounds a fork for good.** After slot `fork` a chain has blocks only in slots won by producers
off the rules. Its density at `now` is at most the slots they won in the critical window, however dense it is later. -/
theorem fork_density_le {p : Params} {mix : Dg → Dg → Dg} {seed stakes hash : Dg} {ps : List Producer}
    {total fork now : Nat} {fs : List Block} (asc : Ascending 0 fs)
    (last : (replay p mix (genesis p seed stakes hash) fs).globalSlot ≤ now)
    (slots : ∀ b, b ∈ fs → fork < b.slot → won ps total false b.slot = true)
    (measured : p.graceSubWindows ≤ p.subWindow fork + 1) (over : p.subWindow fork + 1 + windowLen ≤ p.subWindow now) :
    densityAt p (replay p mix (genesis p seed stakes hash) fs) now ≤
      slotsIn (won ps total false) (criticalStart p fork) (criticalStart p fork + p.fullDensity) := by
  rw [densityAt_eq_historical p mix seed stakes hash fs asc last]
  refine Nat.le_trans (historicalMin_le measured over) ?_
  rw [windowCount_interval]
  refine blocksIn_le_slotsIn (ascending_pairwise asc) fun t ht h1 _ => ?_
  have h2 : fork < t := Nat.lt_of_lt_of_le (lt_criticalStart p fork) h1
  rcases List.mem_cons.mp ht with rfl | ht
  · omega
  · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ht
    exact slots b hb h2

/-- **The honest chain beats a long-range fork.** The hypothesis is one inequality: producers off the rules won fewer
slots in the critical window than the honest chain's minimum window density, which its summary shows. Nothing is asked
of the fork after that window, neither its length nor its density. -/
theorem honest_chain_beats_long_range_fork {p : Params} {mix : Dg → Dg → Dg} {seed stakes hash : Dg}
    {ps : List Producer} {total fork now : Nat} {fs : List Block} {honest : Tip} {h : Dg} (asc : Ascending 0 fs)
    (last : (replay p mix (genesis p seed stakes hash) fs).globalSlot ≤ now)
    (slots : ∀ b, b ∈ fs → fork < b.slot → won ps total false b.slot = true)
    (measured : p.graceSubWindows ≤ p.subWindow fork + 1) (over : p.subWindow fork + 1 + windowLen ≤ p.subWindow now)
    (sparse : slotsIn (won ps total false) (criticalStart p fork) (criticalStart p fork + p.fullDensity) <
      densityAt p honest.summary now)
    (long : shortRange p now honest ⟨replay p mix (genesis p seed stakes hash) fs, h⟩ = false) :
    betterChain p now honest ⟨replay p mix (genesis p seed stakes hash) fs, h⟩ = true :=
  (better_long long).mpr
    (.of_density (Nat.lt_of_le_of_lt (fork_density_le asc last slots measured over) sparse))

/-- The margin a long-range comparison needs, on the slots really won: off the rules, fewer than `floor` in the critical
window; by honest producers, isolated, at least `floor` in every measured window. The floor is over all windows,
since the honest chain's minimum is (`tooth_a_weak_window_before_the_fork`). -/
structure LongRangeMargin (p : Params) (ps : List Producer) (total delay fork now floor : Nat) : Prop where
  measured : p.graceSubWindows ≤ p.subWindow fork + 1
  over : p.subWindow fork + 1 + windowLen ≤ p.subWindow now
  critical : slotsIn (won ps total false) (criticalStart p fork) (criticalStart p fork + p.fullDensity) < floor
  every : ∀ s, p.graceSubWindows ≤ s → s + windowLen ≤ p.subWindow now →
    floor ≤ slotsIn (isolated delay (won ps total true)) (s * p.subWindowSlots) (s * p.subWindowSlots + p.fullDensity)

/-- Chain quality to density: a chain that holds the block of every isolated honest slot has the floor as its density. -/
theorem floor_le_density {p : Params} {mix : Dg → Dg → Dg} {seed stakes hash : Dg} {ps : List Producer}
    {total delay fork now floor : Nat} {hs : List Block} (m : LongRangeMargin p ps total delay fork now floor)
    (asc : Ascending 0 hs) (last : (replay p mix (genesis p seed stakes hash) hs).globalSlot ≤ now)
    (kept : ∀ t, t < p.subWindow now * p.subWindowSlots → isolated delay (won ps total true) t = true →
      t ∈ 0 :: hs.map Block.slot) :
    floor ≤ densityAt p (replay p mix (genesis p seed stakes hash) hs) now := by
  rw [densityAt_eq_historical p mix seed stakes hash hs asc last]
  obtain ⟨s, h1, h2, e⟩ := historicalMin_attained p (ascending_pairwise asc)
    (Nat.le_trans (Nat.add_le_add_right m.measured _) m.over)
  rw [e, windowCount_interval]
  refine Nat.le_trans (m.every s h1 h2) (slotsIn_le_blocksIn fun t _ ht hw => kept t (Nat.lt_of_lt_of_le ht ?_) hw)
  rw [Params.fullDensity, ← Nat.add_mul]
  exact Nat.mul_le_mul_right _ h2

/-- The same, from the slots won: with the margin, a chain that holds the isolated honest blocks beats every fork. -/
theorem margin_beats_long_range_fork {p : Params} {mix : Dg → Dg → Dg} {seed stakes hash : Dg} {ps : List Producer}
    {total delay fork now floor : Nat} {hs fs : List Block} {h₁ h₂ : Dg}
    (m : LongRangeMargin p ps total delay fork now floor)
    (asc : Ascending 0 hs) (last : (replay p mix (genesis p seed stakes hash) hs).globalSlot ≤ now)
    (kept : ∀ t, t < p.subWindow now * p.subWindowSlots → isolated delay (won ps total true) t = true →
      t ∈ 0 :: hs.map Block.slot)
    (asc' : Ascending 0 fs) (last' : (replay p mix (genesis p seed stakes hash) fs).globalSlot ≤ now)
    (slots : ∀ b, b ∈ fs → fork < b.slot → won ps total false b.slot = true)
    (long : shortRange p now ⟨replay p mix (genesis p seed stakes hash) hs, h₁⟩
      ⟨replay p mix (genesis p seed stakes hash) fs, h₂⟩ = false) :
    betterChain p now ⟨replay p mix (genesis p seed stakes hash) hs, h₁⟩
      ⟨replay p mix (genesis p seed stakes hash) fs, h₂⟩ = true :=
  honest_chain_beats_long_range_fork asc' last' slots m.measured m.over
    (Nat.lt_of_lt_of_le m.critical (floor_le_density m asc last kept)) long

/-! ## A run, and what goes wrong otherwise

Two producers on `toyParams`, a delay of one slot. The honest one, with 600 of 1000, wins every even slot. The other wins
one slot in eight, and every slot from 50 on: by then its old stake is worth nothing and only its own fork counts it. -/

def exampleProducers : List Producer :=
  let out (b : Bool) : Dg := ⟨if b then 0#64 else BitVec.allOnes 64, 0#64, 0#64, 0#64⟩
  [⟨600, true, fun t => out (t % 2 == 0)⟩, ⟨400, false, fun t => out (t % 8 == 7 || decide (50 ≤ t))⟩]

theorem wins_example {stake total : Nat} (h : 0 < thresholdValue stake total) (c : Bool) :
    wins ⟨if c then 0#64 else BitVec.allOnes 64, 0#64, 0#64, 0#64⟩ stake total = c := by
  have h1 := threshold_lt stake total
  have h2 : thresholdValue stake total ≤ 2 ^ 64 - 1 := by omega
  cases c
  · simpa [wins] using h2
  · simpa [wins] using h

theorem example_honest : won exampleProducers 1000 true = fun t => t % 2 == 0 := by
  funext t
  have h : 0 < thresholdValue 600 1000 := by decide +kernel
  simp only [won, exampleProducers, List.any_cons, List.any_nil, wins_example h]
  simp

theorem example_off : won exampleProducers 1000 false = fun t => t % 8 == 7 || decide (50 ≤ t) := by
  funext t
  have h : 0 < thresholdValue 400 1000 := by decide +kernel
  simp only [won, exampleProducers, List.any_cons, List.any_nil, wins_example h]
  simp

theorem example_delivery : Delivery 1 (won exampleProducers 1000 true) (fun t => t / 2 + 1) where
  delay_pos := by decide
  keeps t := by omega
  extends_seen t h hw := by
    rw [example_honest] at hw
    have : t % 2 = 0 := by simpa using hw
    omega

theorem example_short_margin : ShortRangeMargin exampleProducers 1000 1 0 40 where
  heard := by decide
  more := by rw [example_honest, example_off]; decide +kernel

theorem example_long_margin : LongRangeMargin toyParams exampleProducers 1000 1 1 100 10 where
  measured := by decide
  over := by decide
  critical := by rw [example_off]; decide +kernel
  every s _ h := by
    rw [example_honest]
    have hs : s < 41 := by
      have : toyParams.subWindow 100 = 50 := rfl
      have : windowLen = 10 := rfl
      omega
    have all : ∀ s, s < 41 → 10 ≤ slotsIn (isolated 1 fun t => t % 2 == 0) (s * toyParams.subWindowSlots)
        (s * toyParams.subWindowSlots + toyParams.fullDensity) := by decide +kernel
    exact all s hs

/-- Blocks at the given slots, on parents called `name`. -/
def exampleBlocks (name : Nat) (slots : List Nat) : List Block :=
  slots.map fun t => ⟨t, Dg.zero, ⟨BitVec.ofNat 64 name, 0#64, 0#64, 0#64⟩, Dg.zero⟩

def exampleChain (name : Nat) (slots : List Nat) : Tip :=
  ⟨replay toyParams (fun x _ => x) (genesis toyParams Dg.zero Dg.zero Dg.zero) (exampleBlocks name slots),
    ⟨BitVec.ofNat 64 name, 0#64, 0#64, 0#64⟩⟩

/-- **A weak window before the fork.** The chain both share has no block for twelve sub-windows, so both minima are 0 for
ever. After the fork the honest chain has 10 blocks in the critical window against 3, and still loses: the densities tie
and the other chain, which fills every slot from 46 on, is longer. More honest blocks in the critical window alone are not
enough; the honest chain's density must hold in every window. -/
#tooth tooth_a_weak_window_before_the_fork :
    let honest := exampleChain 1 (25 :: (List.range 38).map (2 * · + 26))
    let fork := exampleChain 2 ([25, 27, 31, 35] ++ (List.range 55).map (· + 46))
    let slots (l : List Nat) := blocksIn l 26 46
    slots [25, 27, 31, 35] = 3 ∧ slots ((List.range 38).map (2 * · + 26)) = 10 ∧
      shortRange toyParams 100 honest fork = false ∧ betterChain toyParams 100 fork honest = true := by decide +kernel

/-- **The run itself.** The fork leaves at genesis, is longer at slot 100, 58 blocks against 51, and loses. -/
#tooth tooth_a_longer_fork_loses :
    let honest := exampleChain 1 ((List.range 50).map (2 * · + 2))
    let fork := exampleChain 2 ([7, 15, 23, 31, 39, 47] ++ (List.range 51).map (· + 50))
    honest.summary.chainLength = 51 ∧ fork.summary.chainLength = 58 ∧
      betterChain toyParams 100 honest fork = true := by decide +kernel

#assert_std_axioms chain_growth short_range_persistence fork_after_cutoff_is_short_range
  honest_chain_beats_long_range_fork margin_beats_long_range_fork example_delivery example_short_margin
  example_long_margin tooth_a_weak_window_before_the_fork tooth_a_longer_fork_loses

end PanZk.Zkvm.Samasika
