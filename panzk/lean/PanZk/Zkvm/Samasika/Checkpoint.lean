-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.Samasika.WindowDensity

/-!
# What L1 makes of a batch's blocks

A batch that settles on L1 names the tip its blocks end in: the chain's length, the slot, and the eleven counts. Nobody tells L1 the minimum window density.
`BatchTip.span` works it out of the old counts and the new ones, and refuses what no blocks lead to (`dsig_solana_wire::samasika::Tip::span`, line for line).

`span_exact`: whatever the chain before, and however many blocks the batch has, over any gaps, the minimum L1 arrives at is the summary's, which is that of
the whole history (`WindowDensity`). L1 refuses a true tip in one case only, when some of the batch's blocks are in none of the sub-windows that are counted: then its
minimum cannot be known from the counts, and the batch settles in two parts (`one_block_settles`: a part of one block always does).
-/

namespace PanZk.Zkvm.Samasika

set_option autoImplicit false

local macro "omw" : tactic =>
  `(tactic| (have hw : windowLen = 10 := rfl; have hr : registerLen = 11 := rfl; omega))

/-- What a batch says of its last block, and the vault keeps. -/
structure BatchTip where
  length : Nat
  slot : Nat
  counts : List Nat
  deriving DecidableEq, Repr

def SamasikaSummary.tip (s : SamasikaSummary) : BatchTip := ⟨s.chainLength, s.globalSlot, s.subWindows⟩

/-- What the old tip `t` counts in the sub-window that entry `i` of the new one is for. -/
def BatchTip.was (p : Params) (t n : BatchTip) (i : Nat) : Nat :=
  if p.subWindow n.slot - p.subWindow t.slot ≤ i then t.counts.getD (i - (p.subWindow n.slot - p.subWindow t.slot)) 0 else 0

/-- The new blocks there. -/
def BatchTip.more (p : Params) (t n : BatchTip) (i : Nat) : Nat := n.counts.getD i 0 - t.was p n i

/-- The slots it has after the old tip's and up to the new one's. -/
def BatchTip.room (p : Params) (t n : BatchTip) (i : Nat) : Nat :=
  if i ≤ p.subWindow n.slot then
    min ((p.subWindow n.slot - i + 1) * p.subWindowSlots) (n.slot + 1) - max ((p.subWindow n.slot - i) * p.subWindowSlots) (t.slot + 1)
  else 0

/-- Blocks lead from `t` to `n`, and all of them are counted. -/
abbrev BatchTip.Leads (p : Params) (t n : BatchTip) : Prop :=
  p.subWindow t.slot ≤ p.subWindow n.slot ∧
    (∀ i ∈ List.range registerLen, t.was p n i ≤ n.counts.getD i 0 ∧ t.more p n i ≤ t.room p n i) ∧ 0 < t.more p n 0 ∧
    t.length + ((List.range registerLen).map (t.more p n)).sum = n.length

/-- The blocks in sub-window `j`, by the new counts, or the old ones, or neither. -/
def BatchTip.blocks (p : Params) (t n : BatchTip) (j : Nat) : Nat :=
  if p.subWindow n.slot < j + registerLen then n.counts.getD (p.subWindow n.slot - j) 0
  else if j ≤ p.subWindow t.slot ∧ p.subWindow t.slot < j + registerLen then t.counts.getD (p.subWindow t.slot - j) 0
  else 0

/-- The first sub-window after the old tip's at whose beginning a measured window is over. -/
def BatchTip.firstEnd (p : Params) (t : BatchTip) : Nat := max (p.graceSubWindows + windowLen) (p.subWindow t.slot + 1)

/-- The ends to look at: no more than two windows' worth of them. -/
def BatchTip.ends (p : Params) (t n : BatchTip) : List Nat :=
  ((List.range (2 * registerLen + 1)).map (t.firstEnd p + ·)).filter fun e => decide (e ≤ p.subWindow n.slot)

/-- The blocks of the window that is over at the beginning of sub-window `e`. -/
def BatchTip.windowAt (p : Params) (t n : BatchTip) (e : Nat) : Nat :=
  ((List.range windowLen).map fun i => t.blocks p n (e - windowLen + i)).sum

/-- **L1's rule.** The minimum after a batch that goes from `t` to `n`, if it settles. -/
def BatchTip.span (p : Params) (t : BatchTip) (least : Nat) (n : BatchTip) : Option Nat :=
  if t.Leads p n then some (((t.ends p n).map (t.windowAt p n)).foldl min least) else none

/-! ## The counts of a true tip -/

theorem subWindowCount_append (p : Params) (a b : List Nat) (j : Nat) :
    subWindowCount p (a ++ b) j = subWindowCount p a j + subWindowCount p b j := List.countP_append ..

theorem foldl_slot_mem {p : Params} : ∀ (ts : List Nat) (s : SamasikaSummary), ts ≠ [] →
    (ts.foldl (stepDensity p) s).globalSlot ∈ ts
  | [], _, h => absurd rfl h
  | [t], _, _ => by simp [stepDensity]
  | t :: u :: ts, s, _ => by
    have := foldl_slot_mem (p := p) (u :: ts) (stepDensity p s t) (by simp)
    simp only [List.foldl_cons] at this ⊢
    exact List.mem_cons_of_mem _ this

theorem subWindow_bounds (p : Params) (t : Nat) :
    p.subWindow t * p.subWindowSlots ≤ t ∧ t < (p.subWindow t + 1) * p.subWindowSlots := by
  unfold Params.subWindow
  exact ⟨Nat.div_mul_le_self _ _, Nat.lt_mul_of_div_lt (Nat.lt_succ_self _) p.subWindowSlots_pos⟩

/-- A sub-window has at most one block for each of its slots between the tips. -/
theorem subWindowCount_le_room {p : Params} {ts : List Nat} (asc : ts.Pairwise (· < ·)) {lo hi : Nat} (after : ∀ t ∈ ts, lo < t)
    (upto : ∀ t ∈ ts, t ≤ hi) (j : Nat) :
    subWindowCount p ts j ≤ min ((j + 1) * p.subWindowSlots) (hi + 1) - max (j * p.subWindowSlots) (lo + 1) := by
  refine Nat.le_trans (List.countP_mono_left fun t ht hx => ?_) (countP_interval_le asc (max (j * p.subWindowSlots) (lo + 1)) _)
  have e : p.subWindow t = j := by simpa using hx
  have b := subWindow_bounds p t
  rw [e] at b
  have := after t ht; have := upto t ht
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  omega

/-- The eleven sub-windows up to `b`, one at a time. -/
theorem last_eleven (p : Params) (ts : List Nat) (b : Nat) (upto : ∀ t ∈ ts, p.subWindow t ≤ b) :
    ((List.range registerLen).map fun i => if i ≤ b then subWindowCount p ts (b - i) else 0).sum =
      ts.countP fun t => decide (b ≤ p.subWindow t + windowLen) := by
  induction ts with
  | nil =>
    simp only [subWindowCount, List.countP_nil, ite_self]
    decide
  | cons t ts ih =>
    have le := upto t (by simp)
    have ih := ih fun u hu => upto u (by simp [hu])
    have e : (List.range registerLen) = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10] := rfl
    have each : ∀ i, (if i ≤ b then subWindowCount p (t :: ts) (b - i) else 0) =
        (if i ≤ b then subWindowCount p ts (b - i) else 0) + if i = b - p.subWindow t then 1 else 0 := fun i => by
      by_cases hi : i ≤ b
      · simp only [ite_eq_left hi, subWindowCount, List.countP_cons, beq_iff_eq]
        congr 1
        by_cases h : p.subWindow t = b - i
        · rw [ite_eq_left h, ite_eq_left (by omega)]
        · rw [ite_eq_right h, ite_eq_right (by omega)]
      · rw [ite_eq_right hi, ite_eq_right hi, ite_eq_right (by omega)]
    simp only [e, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at ih ⊢
    simp only [each, List.countP_cons, decide_eq_true_eq, ← ih]
    by_cases h : b ≤ p.subWindow t + windowLen
    · rw [ite_eq_left h]
      have : ∃ d, d < 11 ∧ b - p.subWindow t = d := ⟨_, by omw, rfl⟩
      obtain ⟨d, hd, e'⟩ := this
      rw [e']
      have : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 ∨ d = 10 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp <;> omega
    · have z : ∀ i, i < 11 → (if i = b - p.subWindow t then 1 else 0) = 0 := fun i hi => ite_eq_right (by omw)
      rw [ite_eq_right h, z 0 (by decide), z 1 (by decide), z 2 (by decide), z 3 (by decide), z 4 (by decide), z 5 (by decide), z 6 (by decide),
        z 7 (by decide), z 8 (by decide), z 9 (by decide), z 10 (by decide)]
      omega

section True

variable {p : Params} {slots ts : List Nat} {s s' : SamasikaSummary}

/-- A true chain `slots` with the summary `s`, and `ts` after it with `s'`. -/
structure ExtendsSummary (p : Params) (slots ts : List Nat) (s s' : SamasikaSummary) : Prop where
  old : Summarizes p slots s
  new : Summarizes p (slots ++ ts) s'
  asc : ts.Pairwise (· < ·)
  after : ∀ t ∈ ts, s.globalSlot < t
  last : s'.globalSlot ∈ ts

theorem extends_foldl (h : Summarizes p slots s) (ne : ts ≠ []) (asc : (s.globalSlot :: ts).Pairwise (· < ·)) :
    ExtendsSummary p slots ts s (ts.foldl (stepDensity p) s) where
  old := h
  new := foldl_summarizes ts h asc
  asc := (List.pairwise_cons.mp asc).2
  after := (List.pairwise_cons.mp asc).1
  last := foldl_slot_mem ts s ne

namespace ExtendsSummary

theorem oldIn (x : ExtendsSummary p slots ts s s') : ∀ t ∈ slots, p.subWindow t ≤ p.subWindow s.globalSlot :=
  fun t ht => subWindow_mono p (x.old.last t ht)

theorem newFrom (x : ExtendsSummary p slots ts s s') : ∀ t ∈ ts, p.subWindow s.globalSlot ≤ p.subWindow t :=
  fun t ht => subWindow_mono p (Nat.le_of_lt (x.after t ht))

theorem newUpto (x : ExtendsSummary p slots ts s s') : ∀ t ∈ ts, t ≤ s'.globalSlot := fun t ht => x.new.last t (by simp [ht])

theorem newIn (x : ExtendsSummary p slots ts s s') : ∀ t ∈ ts, p.subWindow t ≤ p.subWindow s'.globalSlot :=
  fun t ht => subWindow_mono p (x.newUpto t ht)

theorem on (x : ExtendsSummary p slots ts s s') : p.subWindow s.globalSlot ≤ p.subWindow s'.globalSlot := x.newFrom _ x.last

theorem was (x : ExtendsSummary p slots ts s s') {i : Nat} (hi : i < registerLen) :
    s.tip.was p s'.tip i = if i ≤ p.subWindow s'.globalSlot then subWindowCount p slots (p.subWindow s'.globalSlot - i) else 0 := by
  have le := x.on
  show (if p.subWindow s'.globalSlot - p.subWindow s.globalSlot ≤ i then
    s.subWindows.getD (i - (p.subWindow s'.globalSlot - p.subWindow s.globalSlot)) 0 else 0) = _
  split
  · next h =>
    rw [x.old.register.2 _ (by omega)]
    by_cases g : i ≤ p.subWindow s'.globalSlot
    · rw [ite_eq_left (by omega), ite_eq_left g]; congr 1; omega
    · rw [ite_eq_right (by omega), ite_eq_right g]
  · next h => rw [ite_eq_left (by omega), subWindowCount_later x.oldIn (by omega)]

theorem count (x : ExtendsSummary p slots ts s s') {i : Nat} (hi : i < registerLen) :
    s'.tip.counts.getD i 0 = s.tip.was p s'.tip i +
      if i ≤ p.subWindow s'.globalSlot then subWindowCount p ts (p.subWindow s'.globalSlot - i) else 0 := by
  rw [x.was hi]
  simp only [SamasikaSummary.tip, x.new.register.2 _ hi, subWindowCount_append]
  split <;> simp

theorem more (x : ExtendsSummary p slots ts s s') {i : Nat} (hi : i < registerLen) :
    s.tip.more p s'.tip i = if i ≤ p.subWindow s'.globalSlot then subWindowCount p ts (p.subWindow s'.globalSlot - i) else 0 := by
  rw [BatchTip.more, x.count hi, Nat.add_sub_cancel_left]

/-- A true tip is one that blocks lead to, if all the new blocks are counted, and only then. -/
theorem leads_iff (x : ExtendsSummary p slots ts s s') :
    s.tip.Leads p s'.tip ↔ ∀ t ∈ ts, p.subWindow s'.globalSlot ≤ p.subWindow t + windowLen := by
  have sum : ((List.range registerLen).map (s.tip.more p s'.tip)).sum =
      ts.countP fun t => decide (p.subWindow s'.globalSlot ≤ p.subWindow t + windowLen) := by
    rw [← last_eleven p ts _ x.newIn]
    congr 1
    exact List.map_congr_left fun i hi => x.more (List.mem_range.mp hi)
  have lengths : s.tip.length + ts.length = s'.tip.length := by
    simp [SamasikaSummary.tip, x.old.length, x.new.length]
  constructor
  · intro h
    have e := h.2.2.2
    rw [sum] at e
    have := List.countP_eq_length.mp (Nat.add_left_cancel (e.trans lengths.symm))
    exact fun t ht => by simpa using this t ht
  · intro all
    refine ⟨x.on, fun i hi => ?_, ?_, ?_⟩
    · have hi := List.mem_range.mp hi
      refine ⟨by rw [x.count hi]; omega, ?_⟩
      rw [x.more hi]
      show _ ≤ if i ≤ p.subWindow s'.globalSlot then min ((p.subWindow s'.globalSlot - i + 1) * p.subWindowSlots) (s'.globalSlot + 1) -
        max ((p.subWindow s'.globalSlot - i) * p.subWindowSlots) (s.globalSlot + 1) else 0
      split
      · exact subWindowCount_le_room x.asc x.after x.newUpto _
      · exact Nat.le_refl _
    · rw [x.more (by decide), ite_eq_left (Nat.zero_le _)]
      exact List.countP_pos_iff.mpr ⟨_, x.last, by simp⟩
    · rw [sum, List.countP_eq_length.mpr fun t ht => by simpa using all t ht]
      exact lengths

/-- What L1 takes a sub-window to hold, it holds. -/
theorem blocks (x : ExtendsSummary p slots ts s s') (all : ∀ t ∈ ts, p.subWindow s'.globalSlot ≤ p.subWindow t + windowLen) {j : Nat}
    (le : j ≤ p.subWindow s'.globalSlot) (near : p.subWindow s.globalSlot < j + registerLen) :
    s.tip.blocks p s'.tip j = subWindowCount p (slots ++ ts) j := by
  show (if p.subWindow s'.globalSlot < j + registerLen then s'.subWindows.getD (p.subWindow s'.globalSlot - j) 0
    else if j ≤ p.subWindow s.globalSlot ∧ p.subWindow s.globalSlot < j + registerLen then s.subWindows.getD (p.subWindow s.globalSlot - j) 0
    else 0) = _
  split
  · next h => rw [x.new.register.2 _ (by omega), ite_eq_left (by omega)]; congr 1; omega
  · next h =>
    have none_ : subWindowCount p ts j = 0 := by
      simp only [subWindowCount, List.countP_eq_zero, beq_iff_eq]
      intro t ht e; have := all t ht; omw
    rw [subWindowCount_append, none_]
    split
    · next g =>
      rw [x.old.register.2 _ (by omega), ite_eq_left (by omega)]
      simp only [Nat.add_zero]; congr 1; omega
    · next g => rw [subWindowCount_later x.oldIn (by omega)]

theorem windowAt (x : ExtendsSummary p slots ts s s') (all : ∀ t ∈ ts, p.subWindow s'.globalSlot ≤ p.subWindow t + windowLen) {e : Nat}
    (le : e ≤ p.subWindow s'.globalSlot) (past : p.subWindow s.globalSlot < e) (ten : windowLen ≤ e) :
    s.tip.windowAt p s'.tip e = windowCount p (slots ++ ts) (e - windowLen) := by
  rw [windowCount_split, BatchTip.windowAt]
  congr 1
  refine List.map_congr_left fun i hi => ?_
  have := List.mem_range.mp hi
  exact x.blocks all (by omw) (by omw)

theorem mem_ends {t n : BatchTip} {e : Nat} :
    e ∈ t.ends p n ↔ (t.firstEnd p ≤ e ∧ e ≤ t.firstEnd p + 2 * registerLen) ∧ e ≤ p.subWindow n.slot := by
  simp only [BatchTip.ends, List.mem_filter, List.mem_map, List.mem_range, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨i, hi, rfl⟩, h⟩; omega
  · rintro ⟨h, h'⟩; exact ⟨⟨e - t.firstEnd p, by omega, by omega⟩, h'⟩

/-- A window that was over before the new blocks has what it had. -/
theorem over (x : ExtendsSummary p slots ts s s') {w : Nat} (h : w + windowLen ≤ p.subWindow s.globalSlot) :
    windowCount p (slots ++ ts) w = windowCount p slots w := by
  unfold windowCount
  rw [List.countP_append]
  refine (congrArg _ (List.countP_eq_zero.mpr ?_)).trans (Nat.add_zero _)
  intro t ht
  have := x.newFrom t ht
  simp only [Bool.and_eq_true, decide_eq_true_eq]; omega

/-- The minimum L1 arrives at is the summary's. -/
theorem least (x : ExtendsSummary p slots ts s s') (all : ∀ t ∈ ts, p.subWindow s'.globalSlot ≤ p.subWindow t + windowLen) :
    ((s.tip.ends p s'.tip).map (s.tip.windowAt p s'.tip)).foldl min s.minWindowDensity = s'.minWindowDensity := by
  have on := x.on
  have old := historicalMin_least p slots (p.subWindow s.globalSlot)
  rw [← x.old.minimum] at old
  have mine := foldl_min_least (s.tip.windowAt p s'.tip) (s.tip.ends p s'.tip) s.minWindowDensity
  have at_ : ∀ e ∈ s.tip.ends p s'.tip, s.tip.windowAt p s'.tip e = windowCount p (slots ++ ts) (e - windowLen) ∧
      p.graceSubWindows + windowLen ≤ e ∧ e ≤ p.subWindow s'.globalSlot := fun e he => by
    have h := mem_ends.mp he
    simp only [BatchTip.firstEnd, SamasikaSummary.tip] at h
    exact ⟨x.windowAt all h.2 (by omega) (by omega), by omega, h.2⟩
  rw [x.new.minimum]
  refine LeastOf.unique ⟨Nat.le_trans mine.1 old.1, fun w hw => ?_, ?_⟩ (historicalMin_least p _ _)
  · replace hw := mem_completedWindows.mp hw
    by_cases before : w + windowLen ≤ p.subWindow s.globalSlot
    · rw [x.over before]
      exact Nat.le_trans mine.1 (old.2.1 w (mem_completedWindows.mpr ⟨hw.1, before⟩))
    · by_cases near : w + windowLen ≤ s.tip.firstEnd p + 2 * registerLen
      · have he : w + windowLen ∈ s.tip.ends p s'.tip := mem_ends.mpr (by
          simp only [BatchTip.firstEnd, SamasikaSummary.tip] at near ⊢; omega)
        have := mine.2.1 _ he
        rwa [(at_ _ he).1, Nat.add_sub_cancel] at this
      · -- One of the first windows after the tip is empty.
        have he : s.tip.firstEnd p + windowLen ∈ s.tip.ends p s'.tip := mem_ends.mpr (by
          simp only [BatchTip.firstEnd, SamasikaSummary.tip] at near ⊢; omw)
        have := mine.2.1 _ he
        rw [(at_ _ he).1, Nat.add_sub_cancel] at this
        have empty : windowCount p (slots ++ ts) (s.tip.firstEnd p) = 0 := by
          simp only [windowCount, List.countP_eq_zero, Bool.and_eq_true, decide_eq_true_eq]
          simp only [BatchTip.firstEnd, SamasikaSummary.tip] at near ⊢
          intro t ht
          rcases List.mem_append.mp ht with ht | ht
          · have := x.oldIn t ht; omega
          · have := all t ht; omw
        omega
  · rcases mine.2.2 with e | ⟨e, he, h⟩
    · rw [e]
      refine old.2.2.imp id ?_
      rintro ⟨w, hw, h⟩
      have hw := mem_completedWindows.mp hw
      exact ⟨w, mem_completedWindows.mpr (by omega), by rw [x.over hw.2, h]⟩
    · obtain ⟨h1, h2, h3⟩ := at_ e he
      exact .inr ⟨e - windowLen, mem_completedWindows.mpr (by omega), by rw [h, h1]⟩

end ExtendsSummary
end True

/-! ## What L1 settles -/

/-- **L1's minimum is the chain's.** A chain with the summary `s` goes on with blocks in the slots `ts`. L1, which has `s`'s tip and minimum and is told the new tip, takes it
exactly when every new block is in one of the sub-windows that are counted, and arrives at the minimum of the whole history. -/
theorem span_exact {p : Params} {slots ts : List Nat} {s : SamasikaSummary} (h : Summarizes p slots s) (ne : ts ≠ [])
    (asc : (s.globalSlot :: ts).Pairwise (· < ·)) :
    let s' := ts.foldl (stepDensity p) s
    s.tip.span p s.minWindowDensity s'.tip =
      if ∀ t ∈ ts, p.subWindow s'.globalSlot ≤ p.subWindow t + windowLen then some (historicalMin p (slots ++ ts) (p.subWindow s'.globalSlot)) else none := by
  have x := extends_foldl h ne asc
  dsimp only
  by_cases all : ∀ t ∈ ts, p.subWindow (ts.foldl (stepDensity p) s).globalSlot ≤ p.subWindow t + windowLen
  · rw [BatchTip.span, ite_eq_left (x.leads_iff.mpr all), ite_eq_left all, x.least all, x.new.minimum]
  · rw [BatchTip.span, ite_eq_right (fun l => all (x.leads_iff.mp l)), ite_eq_right all]

/-- A batch of one block settles after any gap: L1 follows whatever chain there is. -/
theorem one_block_settles {p : Params} {slots : List Nat} {s : SamasikaSummary} (h : Summarizes p slots s) {t : Nat} (ht : s.globalSlot < t) :
    s.tip.span p s.minWindowDensity (stepDensity p s t).tip = some (stepDensity p s t).minWindowDensity := by
  have all : ∀ u ∈ [t], p.subWindow ([t].foldl (stepDensity p) s).globalSlot ≤ p.subWindow u + windowLen := fun u hu => by
    rw [List.mem_singleton.mp hu]; exact Nat.le_add_right _ _
  exact (span_exact h (ts := [t]) (by simp) (by simp [ht])).trans ((ite_eq_left all).trans (congrArg some (h.stepDensity ht).minimum.symm))

/-- What settles goes on: a longer chain, in a later slot, whose minimum is no greater. So neither an old tip nor the tip of a shorter chain settles over the vault's. -/
theorem span_goes_on {p : Params} {t n : BatchTip} {least m : Nat} (h : t.span p least n = some m) : t.length < n.length ∧ t.slot < n.slot ∧ m ≤ least := by
  simp only [BatchTip.span] at h
  split at h
  · next l =>
    cases h
    have room := (l.2.1 0 (by decide)).2
    have pos := l.2.2.1
    refine ⟨?_, ?_, (foldl_min_least _ _ _).1⟩
    · have e := l.2.2.2
      have eleven : (List.range registerLen) = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10] := rfl
      simp only [eleven, List.map_cons, List.sum_cons] at e
      omega
    · simp only [BatchTip.room, Nat.zero_le, ite_true] at room
      omega
  · cases h

/-- **A minimum that the batch names is anybody's.** The chain has one block in every window but one, which is empty. L1 finds zero; a vault that wrote down what it is told would
keep the density of a chain that never paused. -/
#tooth tooth_a_named_minimum :
    let p := ssqParams
    let s := [p.subWindowSlots * 27, p.subWindowSlots * 37].foldl (stepDensity p) (genesis p .zero .zero .zero)
    let s' := stepDensity p s (p.subWindowSlots * 157)
    s.tip.span p s.minWindowDensity s'.tip = some 0 ∧ s.minWindowDensity = 1 := by
  decide

/-- **Blocks that no count shows are found by the length.** Two blocks, one in a sub-window that is past counting: the counts show one, the length says two, and L1 takes the
two batches of one block each. -/
#tooth tooth_a_hidden_block :
    let p := ssqParams
    let s := genesis p .zero .zero .zero
    let a := stepDensity p s (p.subWindowSlots + 36)
    let b := stepDensity p a (p.subWindowSlots * 78 + 8)
    s.tip.span p s.minWindowDensity b.tip = none ∧ s.tip.span p s.minWindowDensity a.tip = some a.minWindowDensity ∧
      a.tip.span p a.minWindowDensity b.tip = some b.minWindowDensity := by
  decide

#assert_std_axioms span_exact one_block_settles span_goes_on ExtendsSummary.leads_iff ExtendsSummary.least last_eleven tooth_a_named_minimum tooth_a_hidden_block

end PanZk.Zkvm.Samasika
