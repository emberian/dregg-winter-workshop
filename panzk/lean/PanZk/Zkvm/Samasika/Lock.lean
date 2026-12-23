-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.Samasika.ForkChoice

/-!
# What the lock checkpoint is, and what equal checkpoints give

The paper (Ouroboros Samasika, ePrint 2020/352, section 7.7) calls a fork short-range when two chains have the lock
checkpoint of the previous epoch in common, and argues that the slots after such a fork are still drawn alike, so the
longer chain may be taken. That holds when the checkpoint is the chain's last block before the cutoff.

* `anchorAt_eq`: for a chain whose blocks name their parents, the anchor a reader at `now` computes from the tip alone
  is the hash of the chain's last block before the cutoff of the epoch before `now`'s: the name of its blocks up to there.
* `shortRange_of_same_start`, `same_start_of_shortRange`: two chains are short-range exactly when they have the same
  blocks before that cutoff, where no two chains at hand have one hash.
* `seed_of_start`: the seed a chain draws the slots of an epoch with is gathered from its blocks before that cutoff, so
  `short_range_one_seed`: chains that are short-range draw the reader's epoch with one seed.

`tooth_parent_as_lock`: with the parent of the last block of the seed range as the checkpoint, which is what Mina's code
keeps, two chains have one checkpoint and two seeds. A party off the rules that won a slot there has a second draw of
the whole next epoch, compared with the first by length.
-/

namespace PanZk.Zkvm.Samasika

open PanZk.Zkvm.SolanaSquared.Book (Dg)

set_option autoImplicit false

/-- Each block of `bs` names its parent: `name` is the hash of a chain's last block, given its blocks after the genesis
block, and `pre` are the blocks before `bs`. -/
def Linked (name : List Block → Dg) : List Block → List Block → Prop
  | _, [] => True
  | pre, b :: bs => b.parentHash = name pre ∧ Linked name (pre ++ [b]) bs

/-- The slot is before the cutoff of the epoch before epoch `e`. -/
def Params.beforeLock (p : Params) (e slot : Nat) : Bool :=
  decide (slot + p.slotsPerEpoch < e * p.slotsPerEpoch + p.seedCutoff)

theorem Params.epoch_lo (p : Params) (g : Nat) : p.epochOf g * p.slotsPerEpoch ≤ g := Nat.div_mul_le_self g _

theorem Params.epoch_hi (p : Params) (g : Nat) : g < p.epochOf g * p.slotsPerEpoch + p.slotsPerEpoch :=
  Nat.lt_div_mul_add p.slotsPerEpoch_pos

theorem Params.seedRange_iff (p : Params) (g : Nat) :
    p.inSeedRange g = true ↔ g < p.epochOf g * p.slotsPerEpoch + p.seedCutoff := by
  have := Nat.div_add_mod g p.slotsPerEpoch
  rw [Nat.mul_comm] at this
  simp only [Params.inSeedRange, Params.epochOf, decide_eq_true_eq]
  omega

theorem Params.epoch_step (p : Params) {e e' : Nat} (h : e < e') :
    e * p.slotsPerEpoch + p.slotsPerEpoch ≤ e' * p.slotsPerEpoch := by
  have := Nat.mul_le_mul_right p.slotsPerEpoch (show e + 1 ≤ e' from h)
  rwa [Nat.succ_mul] at this

theorem filter_snoc_drop {q : Block → Bool} (pre : List Block) {b : Block} (h : q b = false) :
    (pre ++ [b]).filter q = pre.filter q := by
  rw [List.filter_append, List.filter_cons_of_neg (by simp [h]), List.filter_nil, List.append_nil]

theorem filter_snoc_keep {q : Block → Bool} (pre : List Block) {b : Block} (h : q b = true) :
    (pre ++ [b]).filter q = pre.filter q ++ [b] := by
  rw [List.filter_append, List.filter_cons_of_pos h, List.filter_nil]

/-- What a summary's two lock checkpoints are, of the chain `pre` whose tip it is. -/
structure Locks (p : Params) (name : List Block → Dg) (pre : List Block) (s : SamasikaSummary) : Prop where
  slots : ∀ b ∈ pre, b.slot ≤ s.globalSlot
  epoch : s.epoch = p.epochOf s.globalSlot
  place : s.slotInEpoch = s.globalSlot % p.slotsPerEpoch
  staking : s.stakingLock = name (pre.filter fun b => p.beforeLock s.epoch b.slot)
  next : s.nextLock = name (pre.filter fun b =>
    decide (b.slot < s.globalSlot) && decide (b.slot < s.epoch * p.slotsPerEpoch + p.seedCutoff))

theorem locks_genesis (p : Params) (name : List Block → Dg) (seed stakes : Dg) :
    Locks p name [] (genesis p seed stakes (name [])) :=
  ⟨fun _ h => absurd h (List.not_mem_nil), (Nat.zero_div _).symm, (Nat.zero_mod _).symm, rfl, rfl⟩

/-- The summary's block is before its epoch's cutoff. -/
theorem Locks.early_iff {p : Params} {name : List Block → Dg} {pre : List Block} {s : SamasikaSummary} (l : Locks p name pre s) :
    s.slotInEpoch < p.seedCutoff ↔ s.globalSlot < p.epochOf s.globalSlot * p.slotsPerEpoch + p.seedCutoff := by
  have := Nat.div_add_mod s.globalSlot p.slotsPerEpoch
  rw [Nat.mul_comm] at this
  rw [l.place]
  unfold Params.epochOf
  omega

theorem Locks.step {p : Params} {mix : Dg → Dg → Dg} {name : List Block → Dg} {pre : List Block} {s : SamasikaSummary}
    (l : Locks p name pre s) {b : Block} (lt : s.globalSlot < b.slot) (par : b.parentHash = name pre) :
    Locks p name (pre ++ [b]) (step p mix s b) := by
  have R := p.slotsPerEpoch_pos
  have C := p.seedCutoff_le
  have glo := p.epoch_lo s.globalSlot
  have ghi := p.epoch_hi s.globalSlot
  have tlo := p.epoch_lo b.slot
  have mono : p.epochOf s.globalSlot ≤ p.epochOf b.slot := Nat.div_le_div_right (Nat.le_of_lt lt)
  have sr := l.early_iff
  have le := l.slots
  have ep := l.epoch
  refine ⟨?_, rfl, rfl, ?_, ?_⟩
  · intro x hx
    rcases List.mem_append.mp hx with h | h
    · exact Nat.le_of_lt (Nat.lt_of_le_of_lt (le x h) lt)
    · rw [List.mem_singleton.mp h]; exact Nat.le_refl _
  · show (if p.epochOf b.slot ≠ s.epoch then
        (if p.epochOf b.slot = s.epoch + 1 ∧ ¬ s.slotInEpoch < p.seedCutoff then s.nextLock else b.parentHash)
      else s.stakingLock) = name ((pre ++ [b]).filter fun x => p.beforeLock (p.epochOf b.slot) x.slot)
    have drop : p.beforeLock (p.epochOf b.slot) b.slot = false := by
      simp only [Params.beforeLock, decide_eq_false_iff_not]; omega
    rw [filter_snoc_drop pre drop]
    by_cases cross : p.epochOf b.slot = s.epoch
    · rw [ite_eq_right (fun h => h cross), l.staking, cross]
    · rw [ite_eq_left cross]
      have st := p.epoch_step (show p.epochOf s.globalSlot < p.epochOf b.slot by omega)
      by_cases late : p.epochOf b.slot = s.epoch + 1 ∧ ¬ s.slotInEpoch < p.seedCutoff
      · rw [ite_eq_left late, l.next]
        have nsr : ¬ s.globalSlot < p.epochOf s.globalSlot * p.slotsPerEpoch + p.seedCutoff := fun h => late.2 (sr.mpr h)
        have e1 : p.epochOf b.slot * p.slotsPerEpoch = s.epoch * p.slotsPerEpoch + p.slotsPerEpoch := by
          rw [late.1, Nat.succ_mul]
        congr 1
        refine List.filter_congr fun x hx => ?_
        have := le x hx
        rw [← Bool.decide_and]
        simp only [Params.beforeLock]
        rw [ep] at e1 ⊢
        exact decide_eq_decide.mpr ⟨fun h => by omega, fun h => ⟨by omega, by omega⟩⟩
      · rw [ite_eq_right late, par]
        congr 1
        refine (List.filter_eq_self.mpr fun x hx => ?_).symm
        have := le x hx
        simp only [Params.beforeLock, decide_eq_true_eq]
        by_cases two : p.epochOf b.slot = s.epoch + 1
        · have isr : s.globalSlot < p.epochOf s.globalSlot * p.slotsPerEpoch + p.seedCutoff :=
            sr.mp (Classical.byContradiction fun h => late ⟨two, h⟩)
          rw [two, ep, Nat.succ_mul]
          omega
        · have st2 := p.epoch_step (show p.epochOf s.globalSlot + 1 < p.epochOf b.slot by omega)
          rw [Nat.succ_mul] at st2
          omega
  · show (if p.parentEarly s b.slot then b.parentHash else s.nextLock) = name ((pre ++ [b]).filter fun x =>
        decide (x.slot < b.slot) && decide (x.slot < p.epochOf b.slot * p.slotsPerEpoch + p.seedCutoff))
    rw [filter_snoc_drop pre (by simp)]
    by_cases early : p.parentEarly s b.slot = true
    · rw [ite_eq_left early, par]
      congr 1
      refine (List.filter_eq_self.mpr fun x hx => ?_).symm
      have := le x hx
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      simp only [Params.parentEarly, Bool.or_eq_true, decide_eq_true_eq] at early
      rcases early with cross | isr
      · have st := p.epoch_step (show p.epochOf s.globalSlot < p.epochOf b.slot by omega)
        omega
      · have := sr.mp isr
        by_cases cross : p.epochOf b.slot = p.epochOf s.globalSlot
        · rw [cross]; omega
        · have st := p.epoch_step (show p.epochOf s.globalSlot < p.epochOf b.slot by omega)
          omega
    · rw [ite_eq_right early, l.next]
      simp only [Params.parentEarly, Bool.or_eq_true, decide_eq_true_eq, not_or, Decidable.not_not] at early
      have nsr : ¬ s.globalSlot < p.epochOf s.globalSlot * p.slotsPerEpoch + p.seedCutoff := fun h => early.2 (sr.mpr h)
      congr 1
      refine List.filter_congr fun x hx => ?_
      have := le x hx
      rw [← Bool.decide_and, ← Bool.decide_and, early.1]
      rw [← ep] at nsr
      exact decide_eq_decide.mpr ⟨fun h => ⟨by omega, by omega⟩, fun h => ⟨by omega, by omega⟩⟩

theorem locks_replay {p : Params} {mix : Dg → Dg → Dg} {name : List Block → Dg} : ∀ (bs pre : List Block)
    (s : SamasikaSummary), Locks p name pre s → Ascending s.globalSlot bs → Linked name pre bs →
    Locks p name (pre ++ bs) (replay p mix s bs)
  | [], pre, s, l, _, _ => by rw [List.append_nil]; exact l
  | b :: bs, pre, s, l, asc, lk => by
    have := locks_replay (mix := mix) bs (pre ++ [b]) (step p mix s b) (l.step asc.1 lk.1) asc.2 lk.2
    rwa [List.append_assoc] at this

/-- **The anchor is the chain's last block before the cutoff.** -/
theorem Locks.anchor {p : Params} {name : List Block → Dg} {pre : List Block} {s : SamasikaSummary}
    (l : Locks p name pre s) {now : Nat} (h : s.globalSlot ≤ now) :
    anchorAt p now ⟨s, name pre⟩ = name (pre.filter fun b => p.beforeLock (p.epochOf now) b.slot) := by
  have R := p.slotsPerEpoch_pos
  have C := p.seedCutoff_le
  have glo := p.epoch_lo s.globalSlot
  have ghi := p.epoch_hi s.globalSlot
  have mono : p.epochOf s.globalSlot ≤ p.epochOf now := Nat.div_le_div_right h
  have sr := l.early_iff
  have le := l.slots
  have ep := l.epoch
  unfold anchorAt
  simp only
  by_cases same : p.epochOf now ≤ s.epoch
  · rw [ite_eq_left same, l.staking, show s.epoch = p.epochOf now by omega]
  · rw [ite_eq_right same]
    have st := p.epoch_step (show p.epochOf s.globalSlot < p.epochOf now by omega)
    by_cases late : p.epochOf now = s.epoch + 1 ∧ ¬ s.slotInEpoch < p.seedCutoff
    · rw [ite_eq_left late, l.next]
      have nsr : ¬ s.globalSlot < p.epochOf s.globalSlot * p.slotsPerEpoch + p.seedCutoff := fun h => late.2 (sr.mpr h)
      have e1 : p.epochOf now * p.slotsPerEpoch = s.epoch * p.slotsPerEpoch + p.slotsPerEpoch := by
        rw [late.1, Nat.succ_mul]
      congr 1
      refine List.filter_congr fun x hx => ?_
      have := le x hx
      rw [← Bool.decide_and]
      simp only [Params.beforeLock]
      rw [ep] at e1 ⊢
      exact decide_eq_decide.mpr ⟨fun h => by omega, fun h => ⟨by omega, by omega⟩⟩
    · rw [ite_eq_right late]
      congr 1
      refine (List.filter_eq_self.mpr fun x hx => ?_).symm
      have := le x hx
      simp only [Params.beforeLock, decide_eq_true_eq]
      by_cases two : p.epochOf now = s.epoch + 1
      · have isr : s.globalSlot < p.epochOf s.globalSlot * p.slotsPerEpoch + p.seedCutoff :=
          sr.mp (Classical.byContradiction fun h => late ⟨two, h⟩)
        rw [two, ep, Nat.succ_mul]
        omega
      · have st2 := p.epoch_step (show p.epochOf s.globalSlot + 1 < p.epochOf now by omega)
        rw [Nat.succ_mul] at st2
        omega

section
variable {p : Params} {mix : Dg → Dg → Dg} {name : List Block → Dg} {seed stakes : Dg}

/-- A chain's tip: its summary and its hash. -/
def tipOf (p : Params) (mix : Dg → Dg → Dg) (name : List Block → Dg) (seed stakes : Dg) (bs : List Block) : Tip :=
  ⟨replay p mix (genesis p seed stakes (name [])) bs, name bs⟩

/-- A chain's blocks before the cutoff of the epoch before `now`'s. -/
def startOf (p : Params) (now : Nat) (bs : List Block) : List Block :=
  bs.filter fun b => p.beforeLock (p.epochOf now) b.slot

/-- **The anchor of a chain is the hash of its last block before the cutoff of the epoch before the reader's.** -/
theorem anchorAt_eq {bs : List Block} {now : Nat} (asc : Ascending 0 bs) (lk : Linked name [] bs)
    (h : (tipOf p mix name seed stakes bs).summary.globalSlot ≤ now) :
    anchorAt p now (tipOf p mix name seed stakes bs) = name (startOf p now bs) := by
  have := (locks_replay (mix := mix) bs [] _ (locks_genesis p name seed stakes) asc lk).anchor h
  rwa [List.nil_append] at this

/-- **Chains with the same blocks before the cutoff are short-range.** -/
theorem shortRange_of_same_start {bs cs : List Block} {now : Nat} (ab : Ascending 0 bs) (lb : Linked name [] bs)
    (ac : Ascending 0 cs) (lc : Linked name [] cs) (hb : (tipOf p mix name seed stakes bs).summary.globalSlot ≤ now)
    (hc : (tipOf p mix name seed stakes cs).summary.globalSlot ≤ now) (same : startOf p now bs = startOf p now cs) :
    shortRange p now (tipOf p mix name seed stakes bs) (tipOf p mix name seed stakes cs) = true := by
  rw [shortRange_iff, anchorAt_eq ab lb hb, anchorAt_eq ac lc hc, same]

/-- **Short-range chains have the same blocks before the cutoff**, where their hashes name them. -/
theorem same_start_of_shortRange {bs cs : List Block} {now : Nat} (ab : Ascending 0 bs) (lb : Linked name [] bs)
    (ac : Ascending 0 cs) (lc : Linked name [] cs) (hb : (tipOf p mix name seed stakes bs).summary.globalSlot ≤ now)
    (hc : (tipOf p mix name seed stakes cs).summary.globalSlot ≤ now)
    (names : name (startOf p now bs) = name (startOf p now cs) → startOf p now bs = startOf p now cs)
    (short : shortRange p now (tipOf p mix name seed stakes bs) (tipOf p mix name seed stakes cs) = true) :
    startOf p now bs = startOf p now cs := by
  rw [shortRange_iff, anchorAt_eq ab lb hb, anchorAt_eq ac lc hc] at short
  exact names short

end

/-! ## The seed -/

/-- The seed gathered from a chain's blocks: the VRF outputs of those in the first `seedCutoff` slots of their epochs. -/
def gathered (p : Params) (mix : Dg → Dg → Dg) (seed : Dg) (bs : List Block) : Dg :=
  (bs.filter fun b => p.inSeedRange b.slot).foldl (fun eta b => mix eta b.vrfOut) seed

/-- What a summary's two seeds are, of the chain `pre`. -/
structure Seeds (p : Params) (mix : Dg → Dg → Dg) (seed : Dg) (pre : List Block) (s : SamasikaSummary) : Prop where
  slots : ∀ b ∈ pre, b.slot ≤ s.globalSlot
  epoch : s.epoch = p.epochOf s.globalSlot
  next : s.nextSeedEta = gathered p mix seed pre
  now_ : s.seedEta = gathered p mix seed (pre.filter fun b => decide (b.slot < s.epoch * p.slotsPerEpoch))

theorem seeds_genesis (p : Params) (mix : Dg → Dg → Dg) (seed stakes hash : Dg) :
    Seeds p mix seed [] (genesis p seed stakes hash) :=
  ⟨fun _ h => absurd h (List.not_mem_nil), (Nat.zero_div _).symm, rfl, rfl⟩

theorem Seeds.step {p : Params} {mix : Dg → Dg → Dg} {seed : Dg} {pre : List Block} {s : SamasikaSummary}
    (l : Seeds p mix seed pre s) {b : Block} (lt : s.globalSlot < b.slot) : Seeds p mix seed (pre ++ [b]) (step p mix s b) := by
  have ghi := p.epoch_hi s.globalSlot
  have tlo := p.epoch_lo b.slot
  have mono : p.epochOf s.globalSlot ≤ p.epochOf b.slot := Nat.div_le_div_right (Nat.le_of_lt lt)
  have le := l.slots
  have ep := l.epoch
  refine ⟨?_, rfl, ?_, ?_⟩
  · intro x hx
    rcases List.mem_append.mp hx with h | h
    · exact Nat.le_of_lt (Nat.lt_of_le_of_lt (le x h) lt)
    · rw [List.mem_singleton.mp h]; exact Nat.le_refl _
  · show (if p.inSeedRange b.slot then mix s.nextSeedEta b.vrfOut else s.nextSeedEta) = gathered p mix seed (pre ++ [b])
    unfold gathered
    by_cases r : p.inSeedRange b.slot = true
    · rw [ite_eq_left r, filter_snoc_keep pre r, List.foldl_append, l.next]; rfl
    · rw [ite_eq_right r, filter_snoc_drop pre (Bool.eq_false_iff.mpr r), l.next]; rfl
  · show (if p.epochOf b.slot ≠ s.epoch then s.nextSeedEta else s.seedEta) =
      gathered p mix seed ((pre ++ [b]).filter fun x => decide (x.slot < p.epochOf b.slot * p.slotsPerEpoch))
    rw [filter_snoc_drop pre (by simp only [decide_eq_false_iff_not]; omega)]
    by_cases cross : p.epochOf b.slot = s.epoch
    · rw [ite_eq_right (fun h => h cross), l.now_, cross]
    · rw [ite_eq_left cross, l.next]
      have st := p.epoch_step (show p.epochOf s.globalSlot < p.epochOf b.slot by omega)
      congr 1
      refine (List.filter_eq_self.mpr fun x hx => ?_).symm
      have := le x hx
      simp only [decide_eq_true_eq]
      omega

theorem seeds_replay {p : Params} {mix : Dg → Dg → Dg} {seed : Dg} : ∀ (bs pre : List Block) (s : SamasikaSummary),
    Seeds p mix seed pre s → Ascending s.globalSlot bs → Seeds p mix seed (pre ++ bs) (replay p mix s bs)
  | [], pre, s, l, _ => by rw [List.append_nil]; exact l
  | b :: bs, pre, s, l, asc => by
    have := seeds_replay bs (pre ++ [b]) (step p mix s b) (l.step asc.1) asc.2
    rwa [List.append_assoc] at this

/-- The seed that a block of epoch `e` on a chain with this summary is drawn with. -/
def drawSeed (s : SamasikaSummary) (e : Nat) : Dg := if e = s.epoch then s.seedEta else s.nextSeedEta

/-- Only the blocks before the cutoff of the epoch before `e` are gathered into the seed of `e`. -/
theorem gathered_start (p : Params) (mix : Dg → Dg → Dg) (seed : Dg) (pre : List Block) (e : Nat) :
    gathered p mix seed (pre.filter fun b => decide (b.slot < e * p.slotsPerEpoch)) =
      gathered p mix seed (pre.filter fun b => p.beforeLock e b.slot) := by
  have C := p.seedCutoff_le
  unfold gathered
  rw [List.filter_filter, List.filter_filter]
  congr 1
  refine List.filter_congr fun x _ => ?_
  have sr := p.seedRange_iff x.slot
  have lo := p.epoch_lo x.slot
  by_cases r : p.inSeedRange x.slot = true
  · rw [r, Bool.true_and, Bool.true_and]
    simp only [Params.beforeLock]
    refine decide_eq_decide.mpr ⟨fun h => ?_, fun h => by omega⟩
    have st := p.epoch_step (show p.epochOf x.slot < e from Nat.lt_of_mul_lt_mul_right (Nat.lt_of_le_of_lt lo h))
    have := sr.mp r
    omega
  · rw [Bool.eq_false_iff.mpr r, Bool.false_and, Bool.false_and]

/-- **The seed of an epoch is gathered from the chain's blocks before the cutoff of the epoch before.** For a chain
whose tip is of epoch `e` or earlier. -/
theorem Seeds.draw {p : Params} {mix : Dg → Dg → Dg} {seed : Dg} {pre : List Block} {s : SamasikaSummary}
    (l : Seeds p mix seed pre s) {e : Nat} (h : s.epoch ≤ e) :
    drawSeed s e = gathered p mix seed (pre.filter fun b => p.beforeLock e b.slot) := by
  have ghi := p.epoch_hi s.globalSlot
  unfold drawSeed
  by_cases same : e = s.epoch
  · rw [ite_eq_left same, l.now_, same, gathered_start]
  · rw [ite_eq_right same, l.next, ← gathered_start]
    have st := p.epoch_step (show p.epochOf s.globalSlot < e by rw [← l.epoch]; omega)
    congr 1
    refine (List.filter_eq_self.mpr fun x hx => ?_).symm
    have := l.slots x hx
    simp only [decide_eq_true_eq]
    omega

section
variable {p : Params} {mix : Dg → Dg → Dg} {name : List Block → Dg} {seed stakes : Dg}

theorem seed_of_start {bs : List Block} {now : Nat} (asc : Ascending 0 bs)
    (h : (tipOf p mix name seed stakes bs).summary.globalSlot ≤ now) :
    drawSeed (tipOf p mix name seed stakes bs).summary (p.epochOf now) = gathered p mix seed (startOf p now bs) := by
  have l := seeds_replay (mix := mix) bs [] _ (seeds_genesis p mix seed stakes (name [])) asc
  rw [List.nil_append] at l
  exact l.draw (by rw [l.epoch]; exact Nat.div_le_div_right h)

/-- **Short-range chains draw the reader's epoch with one seed.** Two chains whose blocks name their parents, neither
ahead of the reader's clock: if a reader at `now` finds them short-range, every block either has in the epoch of
`now` is drawn with the same seed. This is what section 7.7 of the paper takes for granted. -/
theorem short_range_one_seed {bs cs : List Block} {now : Nat} (ab : Ascending 0 bs) (lb : Linked name [] bs)
    (ac : Ascending 0 cs) (lc : Linked name [] cs) (hb : (tipOf p mix name seed stakes bs).summary.globalSlot ≤ now)
    (hc : (tipOf p mix name seed stakes cs).summary.globalSlot ≤ now)
    (names : name (startOf p now bs) = name (startOf p now cs) → startOf p now bs = startOf p now cs)
    (short : shortRange p now (tipOf p mix name seed stakes bs) (tipOf p mix name seed stakes cs) = true) :
    drawSeed (tipOf p mix name seed stakes bs).summary (p.epochOf now) =
      drawSeed (tipOf p mix name seed stakes cs).summary (p.epochOf now) := by
  rw [seed_of_start ab hb, seed_of_start ac hc, same_start_of_shortRange ab lb ac lc hb hc names short]

end

/-! ## What goes wrong otherwise -/

/-- **The parent as the checkpoint.** Epochs of 60 slots with the cutoff at 40. Two chains have the block of slot 37 and
then one more before the cutoff each, at slots 38 and 39, with other VRF outputs. The parent of the last block of the
seed range is the block of slot 37 on both, and the seeds of the next epoch differ. With the last block before the
cutoff as the checkpoint, a reader in the next epoch finds them long-range. -/
#tooth tooth_parent_as_lock :
    let d (n : Nat) : Dg := ⟨BitVec.ofNat 64 n, 0#64, 0#64, 0#64⟩
    let mix : Dg → Dg → Dg := fun x y => ⟨x.a * 1000003#64 + y.a + 1#64, x.b, x.c, x.d⟩
    let name : List Block → Dg := fun l => d (l.foldl (fun n b => 100 * n + b.slot + b.vrfOut.a.toNat) 1)
    let a : List Block := [⟨37, d 1, name [], d 0⟩, ⟨38, d 7, name [⟨37, d 1, name [], d 0⟩], d 0⟩]
    let b : List Block := [⟨37, d 1, name [], d 0⟩, ⟨39, d 8, name [⟨37, d 1, name [], d 0⟩], d 0⟩]
    let parentLock (l : List Block) : Dg :=
      ((l.filter fun x => toyParams.inSeedRange x.slot).getLast?.map Block.parentHash).getD (d 0)
    let tip (l : List Block) := tipOf toyParams mix name (d 1) (d 0) l
    parentLock a = parentLock b ∧ drawSeed (tip a).summary 1 ≠ drawSeed (tip b).summary 1 ∧
      shortRange toyParams 70 (tip a) (tip b) = false := by decide +kernel

#assert_std_axioms anchorAt_eq shortRange_of_same_start same_start_of_shortRange seed_of_start short_range_one_seed
  tooth_parent_as_lock

end PanZk.Zkvm.Samasika
