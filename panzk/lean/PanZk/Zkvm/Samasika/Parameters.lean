-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.Samasika.ConsensusSound

/-!
# Why `ssqParams` and `f = 1/40`

Two numbers come from outside: the honest fraction of the stake that is awake, and how late a block can be. All else here follows from them and
from Theorem 2 of Ouroboros Samasika (Bonneau, Meckler, Rao, Shapiro, ePrint 2020/352, section 7.6), whose premises on the numbers are
`Theorem2Premises`.

**The delay** is counted in slots: the winner of slot `t` has seen every honest block up to `t - delay` (`Delivery`). It is `designDelay = 4`. A slot is
a quarter of the longest time from a slot's beginning until every honest producer holds its block, and that time is what fixes the slot's length,
which is no constant of the ledger: whoever opens a vault says how many of L1's slots one has.

**`f = 1/40`.** A slot must be won by one honest producer alone, with nobody in the `delay` slots after it, more often than off the rules:
`α (1 - f)^(delay + 1) > 1/2`. At `f = 1/2` that fails whatever the delay and even if all stake is honest (`half_never`). At `1/40` it holds with room for
three fifths honest, up to a delay of 6, and for two thirds up to 10 (`delay_tolerated`). A smaller `f` buys more tolerance with rarer blocks.

**The window** is ten sub-windows, nine of them the paper's `s_CG`, one its shift. `s_CG ≥ 48 Δ / (ε β f)` is 138,240 slots both for two thirds honest with
half the stake awake, and for three fifths with all of it. Nine sub-windows of `2^14` are 147,456.

**The epoch.** A fork is drawn like the honest chain for a third of an epoch at least (`fork_draws_alike`). In that time must fit the stretch in which honest producers
may still be on both sides (`s_CG + Δ`), the wait for the next sub-window, and the window: `20 · 2^14 + 4` slots. The third is 21 sub-windows. The same third is
how old a fork is before two chains are compared by density (`long_range_is_old`), which is what the paper takes from its `k`.

The premises are inequalities between numbers. The error terms of the paper's theorem are another matter: its chain growth fails with chance about
`exp(-(ε β f)² s / 256)`, which says something only from some `10^10` slots on (`paper_growth_exponent_small`). What a window of this size is worth is counted
directly from the draws in `MarginNumbers`: `floor_two_thirds_delay4` and `floor_three_fifths_delay4` for a window, `final_*_delay4` for the slots until a block is final.
-/

namespace PanZk.Zkvm.Samasika

open PanZk.Zkvm.SolanaSquared.Book (Dg)

set_option autoImplicit false

/-- The chance that a slot has a winner when all stake draws. `VrfThreshold` computes it: `whole_stake_misses`. -/
def activeSlots : Rat := 1 / 40

/-- Slots within which a block has reached every honest producer. -/
def designDelay : Nat := 4

/-- The slots at an epoch's end that move no seed: the paper's `R / 3`. -/
def Params.quiet (p : Params) : Nat := p.slotsPerEpoch - p.seedCutoff

/-- The premises on the parameters in Theorem 2 of ePrint 2020/352: `alpha` is the honest part of the stake that is awake, `beta` the part of all
stake that is awake, `eps` the honest advantage, `epsS` the paper's `ε_s` (a window is `1 + ε_s` times `s_CG` and shifts by `ε_s` times it). The paper
writes one letter for both. -/
structure Theorem2Premises (p : Params) (f alpha beta eps epsS : Rat) (delay k sCG sECQ : Nat) : Prop where
  advantage : 0 < eps ∧ eps < 1
  honest : (1 + eps) / 2 ≤ alpha * (1 - f) ^ (delay + 1)
  depth : 288 * delay / (eps * beta) < k
  growth : 48 * delay / (eps * beta * f) ≤ sCG
  quality : 12 * delay / (eps * beta * f) ≤ sECQ
  window : (p.fullDensity : Rat) = (1 + epsS) * sCG
  shift : (p.subWindowSlots : Rat) = epsS * sCG
  third : 3 * p.quiet = p.slotsPerEpoch
  critical : 2 * (1 + epsS) * sCG + delay ≤ (p.quiet : Rat)
  stable : sCG + sECQ ≤ p.quiet

/-- **Two thirds honest, half the stake awake.** `k = 6 f s_CG`, as the paper sets it. -/
theorem premises_two_thirds :
    Theorem2Premises ssqParams activeSlots (2 / 3) (1 / 2) (1 / 9) (1 / 9) designDelay 22118 147456 34560 := by
  constructor <;> decide +kernel

/-- **Three fifths honest, all stake awake.** -/
theorem premises_three_fifths :
    Theorem2Premises ssqParams activeSlots (3 / 5) 1 (1 / 18) (1 / 9) designDelay 22118 147456 34560 := by
  constructor <;> decide +kernel

/-- **Later than it was made for.** The honest advantage is there up to a delay of 6 slots with three fifths honest and of 10 with two thirds, and not at one more. -/
theorem delay_tolerated :
    (1 / 2 < (3 / 5 : Rat) * (1 - activeSlots) ^ (6 + 1) ∧ ¬ 1 / 2 < (3 / 5 : Rat) * (1 - activeSlots) ^ (7 + 1)) ∧
      (1 / 2 < (2 / 3 : Rat) * (1 - activeSlots) ^ (10 + 1) ∧ ¬ 1 / 2 < (2 / 3 : Rat) * (1 - activeSlots) ^ (11 + 1)) := by
  decide +kernel

/-- **`f = 1/2` has no delay.** Even if all stake is honest and every block arrives at once. -/
theorem half_never (p : Params) {alpha beta eps epsS : Rat} {delay k sCG sECQ : Nat} (h : alpha ≤ 1) :
    ¬ Theorem2Premises p (1 / 2) alpha beta eps epsS delay k sCG sECQ := by
  intro t
  have pw : ∀ n : Nat, 0 ≤ (1 - 1 / 2 : Rat) ^ n ∧ (1 - 1 / 2 : Rat) ^ (n + 1) ≤ 1 / 2 := by
    intro n
    induction n with
    | zero => decide +kernel
    | succ n ih =>
      have e := Rat.pow_succ (1 - 1 / 2 : Rat) n
      have e' := Rat.pow_succ (1 - 1 / 2 : Rat) (n + 1)
      grind
  have h1 := t.honest
  have h2 := t.advantage.1
  have h3 := (pw (delay + 1)).1
  have h4 := (pw delay).2
  have h5 : alpha * (1 - 1 / 2 : Rat) ^ (delay + 1) ≤ 1 * (1 - 1 / 2 : Rat) ^ (delay + 1) := Rat.mul_le_mul_of_nonneg_right h h3
  grind

/-- The exponent of the paper's chain growth error at `s_CG`, with three fifths honest: about a thousandth, so `exp` of it is no bound. -/
theorem paper_growth_exponent_small :
    ((1 / 18 : Rat) * 1 * activeSlots) ^ 2 * 147456 / 256 < 1 / 500 := by
  decide +kernel

/-! ## What a third of an epoch is for -/

theorem later_slots {t : Nat} {bs : List Block} (h : Ascending t bs) : ∀ b, b ∈ bs → t < b.slot := fun b hb =>
  (List.pairwise_cons.mp (ascending_pairwise h)).1 b.slot (List.mem_map.mpr ⟨b, hb, rfl⟩)

/-- Where a slot lies that is at most `quiet` after a slot `g`: in `g`'s epoch, or in the next one with `g` past the cutoff. -/
theorem quiet_slot {p : Params} {g t : Nat} (h : g ≤ t) (near : t ≤ g + p.quiet) :
    p.epochOf t = p.epochOf g ∨ (p.epochOf t = p.epochOf g + 1 ∧ p.epochOf g * p.slotsPerEpoch + p.seedCutoff ≤ g) := by
  have he := p.slotsPerEpoch_pos
  have hc := p.seedCutoff_le
  have m1 := Nat.div_add_mod g p.slotsPerEpoch
  have m2 := Nat.mod_lt g he
  have n1 := Nat.div_add_mod t p.slotsPerEpoch
  have n2 := Nat.mod_lt t he
  unfold Params.quiet at near
  unfold Params.epochOf
  have low : g / p.slotsPerEpoch ≤ t / p.slotsPerEpoch := Nat.div_le_div_right h
  rw [Nat.mul_comm (g / _)]
  generalize g / p.slotsPerEpoch = e at *
  generalize t / p.slotsPerEpoch = u at *
  generalize p.slotsPerEpoch = n at *
  obtain ⟨d, rfl⟩ : ∃ d, u = e + d := ⟨u - e, by omega⟩
  rw [Nat.mul_add] at n1
  match d with
  | 0 => exact Or.inl rfl
  | 1 => exact Or.inr ⟨rfl, by omega⟩
  | d + 2 => rw [Nat.mul_add] at n1; omega

/-- Blocks of the first `quiet` slots after a slot past the cutoff: first those of its epoch, then those of the next. -/
theorem split_at_epoch {p : Params} {g : Nat} (cut : p.epochOf g * p.slotsPerEpoch + p.seedCutoff ≤ g) {bs : List Block}
    (asc : Ascending g bs) (near : ∀ b, b ∈ bs → b.slot ≤ g + p.quiet) :
    ∃ early late, bs = early ++ late ∧ (∀ b, b ∈ early → PastCutoff p (p.epochOf g) b) ∧
      ∀ b, b ∈ late → p.epochOf b.slot = p.epochOf g + 1 := by
  have after := later_slots asc
  have order := (List.pairwise_cons.mp (ascending_pairwise asc)).2
  clear asc
  induction bs with
  | nil => exact ⟨[], [], rfl, by simp, by simp⟩
  | cons b bs ih =>
    rw [List.map_cons, List.pairwise_cons] at order
    have hb := after b (by simp)
    rcases quiet_slot (Nat.le_of_lt hb) (near b (by simp)) with e | ⟨e, _⟩
    · obtain ⟨l, r, rfl, h1, h2⟩ := ih (fun c hc => near c (by simp [hc])) (fun c hc => after c (by simp [hc])) order.2
      refine ⟨b :: l, r, rfl, fun c hc => ?_, h2⟩
      rcases List.mem_cons.mp hc with rfl | hc
      · refine pastCutoff_of_slot (by omega) ?_
        rw [← e, Params.epochOf, Nat.add_mul, Nat.one_mul]
        exact Nat.lt_div_mul_add p.slotsPerEpoch_pos
      · exact h1 c hc
    · refine ⟨[], b :: bs, rfl, by simp, fun c hc => ?_⟩
      have low : p.epochOf b.slot ≤ p.epochOf c.slot := by
        rcases List.mem_cons.mp hc with rfl | hc
        · exact Nat.le_refl _
        · exact Nat.div_le_div_right (Nat.le_of_lt (order.1 c.slot (List.mem_map.mpr ⟨c, hc, rfl⟩)))
      rcases quiet_slot (Nat.le_of_lt (after c hc)) (near c hc) with f | f <;> omega

/-- No block of an epoch changes what its slots are drawn with. -/
theorem drawn_same_epoch {p : Params} {mix : Dg → Dg → Dg} {bs : List Block} {s : SamasikaSummary}
    (h : ∀ b, b ∈ bs → p.epochOf b.slot = s.epoch) :
    (replay p mix s bs).seedEta = s.seedEta ∧ (replay p mix s bs).stakingRoot = s.stakingRoot := by
  induction bs generalizing s with
  | nil => exact ⟨rfl, rfl⟩
  | cons b bs ih =>
    have e := h b (by simp)
    have e1 : (step p mix s b).epoch = s.epoch := e
    have := ih (s := step p mix s b) fun c hc => e1 ▸ h c (by simp [hc])
    simpa [replay, step, stepDensity, e] using this

/-- What a chain that has reached the next epoch in time is drawn with there: what `s` had gathered. -/
theorem drawn_next_epoch {p : Params} {mix : Dg → Dg → Dg} {s : SamasikaSummary} {early late : List Block}
    (h1 : ∀ b, b ∈ early → PastCutoff p s.epoch b) (h2 : ∀ b, b ∈ late → p.epochOf b.slot = s.epoch + 1) (some_ : late ≠ []) :
    (replay p mix s (early ++ late)).seedEta = s.nextSeedEta ∧ (replay p mix s (early ++ late)).stakingRoot = s.nextStakingRoot := by
  obtain ⟨e, a, b, _, _⟩ := replay_past_cutoff (mix := mix) h1
  rw [replay_append]
  generalize replay p mix s early = u at *
  match late, some_ with
  | c :: cs, _ =>
    have hc := h2 c (by simp)
    have := drawn_same_epoch (mix := mix) (s := step p mix u c) (bs := cs) fun x hx => (h2 x (by simp [hx])).trans hc.symm
    simpa [replay, step, stepDensity, hc, e, a, b] using this

/-- **A fork is drawn like the honest chain for a third of an epoch.** Two chains leave the state `s`. Whatever blocks they have, their blocks in the first
`quiet` slots after it, if they are of one epoch, are drawn with one seed and one stake: a fork cannot have chosen either. -/
theorem fork_draws_alike {p : Params} {mix : Dg → Dg → Dg} {s : SamasikaSummary} {bs cs : List Block} {b c : Block}
    (at_ : s.epoch = p.epochOf s.globalSlot) (hb : Ascending s.globalSlot (bs ++ [b])) (hc : Ascending s.globalSlot (cs ++ [c]))
    (same : p.epochOf b.slot = p.epochOf c.slot) (nb : ∀ x, x ∈ bs ++ [b] → x.slot ≤ s.globalSlot + p.quiet)
    (nc : ∀ x, x ∈ cs ++ [c] → x.slot ≤ s.globalSlot + p.quiet) :
    (replay p mix s (bs ++ [b])).seedEta = (replay p mix s (cs ++ [c])).seedEta ∧
      (replay p mix s (bs ++ [b])).stakingRoot = (replay p mix s (cs ++ [c])).stakingRoot := by
  have one : ∀ {l : List Block} {x : Block}, Ascending s.globalSlot (l ++ [x]) → (∀ y, y ∈ l ++ [x] → y.slot ≤ s.globalSlot + p.quiet) →
      (p.epochOf x.slot = s.epoch → (replay p mix s (l ++ [x])).seedEta = s.seedEta ∧ (replay p mix s (l ++ [x])).stakingRoot = s.stakingRoot) ∧
      (p.epochOf x.slot ≠ s.epoch → (replay p mix s (l ++ [x])).seedEta = s.nextSeedEta ∧
        (replay p mix s (l ++ [x])).stakingRoot = s.nextStakingRoot) := by
    intro l x asc near
    have after := later_slots asc
    constructor
    · intro e
      refine drawn_same_epoch fun y hy => ?_
      have h1 : p.epochOf s.globalSlot ≤ p.epochOf y.slot := Nat.div_le_div_right (Nat.le_of_lt (after y hy))
      have h2 : y.slot ≤ x.slot := by
        have pw := (List.pairwise_cons.mp (ascending_pairwise asc)).2
        rw [List.map_append, List.pairwise_append] at pw
        rcases List.mem_append.mp hy with hy | hy
        · exact Nat.le_of_lt (pw.2.2 y.slot (List.mem_map.mpr ⟨y, hy, rfl⟩) x.slot (by simp))
        · rw [List.mem_singleton.mp hy]; exact Nat.le_refl _
      have h3 : p.epochOf y.slot ≤ p.epochOf x.slot := Nat.div_le_div_right h2
      omega
    · intro e
      rcases quiet_slot (Nat.le_of_lt (after x (by simp))) (near x (by simp)) with f | ⟨f, cut⟩
      · exact absurd (f.trans at_.symm) e
      obtain ⟨early, late, eq, h1, h2⟩ := split_at_epoch cut asc near
      rw [← at_] at h1 h2 f
      rw [eq]
      refine drawn_next_epoch h1 h2 fun none => ?_
      rw [none, List.append_nil] at eq
      have := (h1 x (eq ▸ by simp)).1
      omega
  by_cases e : p.epochOf b.slot = s.epoch
  · obtain ⟨x, y⟩ := (one hb nb).1 e
    obtain ⟨z, w⟩ := (one hc nc).1 (same ▸ e)
    exact ⟨x.trans z.symm, y.trans w.symm⟩
  · obtain ⟨x, y⟩ := (one hb nb).2 e
    obtain ⟨z, w⟩ := (one hc nc).2 (same ▸ e)
    exact ⟨x.trans z.symm, y.trans w.symm⟩

/-- **Chains that are compared by density parted long ago.** Two chains leave `s`, with no block later than `now`. If their lock checkpoints differ for a reader at
`now`, more than `quiet` slots have passed since. -/
theorem long_range_is_old {p : Params} {mix : Dg → Dg → Dg} {s : SamasikaSummary} {bs cs : List Block} {now : Nat} {h₁ h₂ : Dg}
    (at_ : s.epoch = p.epochOf s.globalSlot) (since : s.globalSlot ≤ now) (hb : Ascending s.globalSlot bs) (hc : Ascending s.globalSlot cs)
    (nb : ∀ x, x ∈ bs → x.slot ≤ now) (nc : ∀ x, x ∈ cs → x.slot ≤ now)
    (long : shortRange p now ⟨replay p mix s bs, h₁⟩ ⟨replay p mix s cs, h₂⟩ = false) : s.globalSlot + p.quiet < now := by
  refine Nat.lt_of_not_le fun near => ?_
  have one : ∀ {l : List Block}, Ascending s.globalSlot l → (∀ x, x ∈ l → x.slot ≤ now) →
      anchorAt p now (replay p mix s l) = if p.epochOf now = s.epoch then s.stakingLock else s.nextLock := by
    intro l asc nl
    rcases quiet_slot since near with e | ⟨e, cut⟩
    · have ⟨h1, h2⟩ := replay_same_epoch (p := p) (mix := mix) (bs := l) (s := s) fun y hy => by
        have a : p.epochOf s.globalSlot ≤ p.epochOf y.slot := Nat.div_le_div_right (Nat.le_of_lt (later_slots asc y hy))
        have b : p.epochOf y.slot ≤ p.epochOf now := Nat.div_le_div_right (nl y hy)
        omega
      rw [anchorAt, h1, ite_eq_left (e.trans at_.symm), ite_eq_left (e.trans at_.symm), h2]
    · obtain ⟨early, late, rfl, h1, h2⟩ := split_at_epoch cut asc fun y hy => Nat.le_trans (nl y hy) near
      rw [← at_] at h1 h2 e
      rw [anchor_after_cutoff h1 (by omega) fun y hy => (h2 y hy).trans e.symm, ite_eq_right (by omega)]
  have : shortRange p now ⟨replay p mix s bs, h₁⟩ ⟨replay p mix s cs, h₂⟩ = true :=
    shortRange_iff.mpr ((one hb nb).trans (one hc nc).symm)
  rw [this] at long
  exact absurd long (by decide)

/-- **Then the window that decides is over.** The stretch in which honest producers may still be on both sides (`sCG + delay`), the wait for a sub-window and a
window end within `quiet` slots after the fork: the paper's "consistent distribution". -/
theorem Theorem2Premises.critical_fits {p : Params} {f alpha beta eps epsS : Rat} {delay k sCG sECQ : Nat}
    (t : Theorem2Premises p f alpha beta eps epsS delay k sCG sECQ) :
    sCG + delay + p.subWindowSlots + p.fullDensity ≤ p.quiet := by
  have h1 := t.critical
  have h2 := t.window
  have h3 := t.shift
  have : ((sCG + delay + p.subWindowSlots + p.fullDensity : Nat) : Rat) ≤ (p.quiet : Rat) := by
    push_cast
    grind
  exact_mod_cast this

#assert_std_axioms premises_two_thirds premises_three_fifths delay_tolerated half_never paper_growth_exponent_small fork_draws_alike long_range_is_old
  Theorem2Premises.critical_fits

end PanZk.Zkvm.Samasika
