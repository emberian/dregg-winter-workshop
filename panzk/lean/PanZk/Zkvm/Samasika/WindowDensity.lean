-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.Samasika.Types
import Dsig.Tooth

/-!
# The minimum window density is the historical one

The summary keeps eleven counts and one minimum. `historicalMin` reads the whole chain: the fewest blocks in any
completed window, from genesis on. `minWindowDensity_eq_historical_min` says the two are equal for every chain, over any
gaps, and `densityAt_eq_historical` says so at any later clock slot.

The step looks at one window however many sub-windows the block skips. That is enough because the chain is empty in the
skipped sub-windows: of the windows completed on the way, each later one holds a subset of the blocks of the earlier.
-/

namespace PanZk.Zkvm.Samasika

open PanZk.Zkvm.SolanaSquared.Book (Dg)

set_option autoImplicit false

/-- `omega`, knowing the two lengths. -/
local macro "omw" : tactic =>
  `(tactic| (have hw : windowLen = 10 := rfl; have hr : registerLen = 11 := rfl; omega))

/-- The blocks of a chain, given by their slots, in sub-window `j`. -/
def subWindowCount (p : Params) (slots : List Nat) (j : Nat) : Nat := slots.countP fun t => p.subWindow t == j

/-- The blocks in the window of ten sub-windows starting at `s`. -/
def windowCount (p : Params) (slots : List Nat) (s : Nat) : Nat :=
  slots.countP fun t => decide (s ≤ p.subWindow t) && decide (p.subWindow t < s + windowLen)

/-- The windows from the grace period's end on that are over when the clock is in sub-window `c`. -/
def completedWindows (p : Params) (c : Nat) : List Nat :=
  (List.range (c + 1 - windowLen)).filter fun s => decide (p.graceSubWindows ≤ s)

/-- The fewest blocks in any completed window of the whole chain; a full window's count while none is completed. -/
def historicalMin (p : Params) (slots : List Nat) (c : Nat) : Nat :=
  ((completedWindows p c).map (windowCount p slots)).foldl min p.fullDensity

theorem mem_completedWindows {p : Params} {c s : Nat} :
    s ∈ completedWindows p c ↔ p.graceSubWindows ≤ s ∧ s + windowLen ≤ c := by
  simp only [completedWindows, List.mem_filter, List.mem_range, decide_eq_true_eq]; omw

/-! ## The minimum of a list -/

/-- `m` is the least of `full` and the values of `f` on `S`. -/
def LeastOf (full : Nat) (S : Nat → Prop) (f : Nat → Nat) (m : Nat) : Prop :=
  m ≤ full ∧ (∀ s, S s → m ≤ f s) ∧ (m = full ∨ ∃ s, S s ∧ m = f s)

theorem LeastOf.unique {full : Nat} {S : Nat → Prop} {f : Nat → Nat} {m n : Nat} (hm : LeastOf full S f m)
    (hn : LeastOf full S f n) : m = n := by
  apply Nat.le_antisymm
  · rcases hn.2.2 with h | ⟨s, hs, h⟩
    · exact h ▸ hm.1
    · exact h ▸ hm.2.1 s hs
  · rcases hm.2.2 with h | ⟨s, hs, h⟩
    · exact h ▸ hn.1
    · exact h ▸ hn.2.1 s hs

theorem foldl_min_least (f : Nat → Nat) (l : List Nat) (full : Nat) :
    LeastOf full (· ∈ l) f ((l.map f).foldl min full) := by
  induction l generalizing full with
  | nil => exact ⟨Nat.le_refl _, by simp, .inl rfl⟩
  | cons a l ih =>
    obtain ⟨h1, h2, h3⟩ := ih (min full (f a))
    simp only [List.map_cons, List.foldl_cons]
    refine ⟨by omw, ?_, ?_⟩
    · intro s hs
      rcases List.mem_cons.mp hs with rfl | hs
      · omw
      · exact h2 s hs
    · rcases h3 with h | ⟨s, hs, h⟩
      · rcases Nat.le_total full (f a) with g | g
        · exact .inl (by omw)
        · exact .inr ⟨a, by simp, by omw⟩
      · exact .inr ⟨s, by simp [hs], h⟩

theorem historicalMin_least (p : Params) (slots : List Nat) (c : Nat) :
    LeastOf p.fullDensity (· ∈ completedWindows p c) (windowCount p slots) (historicalMin p slots c) :=
  foldl_min_least _ _ _

theorem historicalMin_le {p : Params} {slots : List Nat} {c s : Nat} (h : p.graceSubWindows ≤ s)
    (h' : s + windowLen ≤ c) : historicalMin p slots c ≤ windowCount p slots s :=
  (historicalMin_least p slots c).2.1 s (mem_completedWindows.mpr ⟨h, h'⟩)

/-! ## Counts -/

theorem subWindow_mono (p : Params) {a b : Nat} (h : a ≤ b) : p.subWindow a ≤ p.subWindow b :=
  Nat.div_le_div_right h

/-- A window's blocks, one sub-window at a time. -/
theorem windowCount_split (p : Params) (slots : List Nat) (s : Nat) :
    windowCount p slots s = ((List.range windowLen).map fun i => subWindowCount p slots (s + i)).sum := by
  induction slots with
  | nil => rfl
  | cons t ts ih =>
    have e : (List.range windowLen) = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9] := rfl
    simp only [windowCount, subWindowCount, e, List.countP_cons, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at ih ⊢
    rw [ih]
    by_cases h : s ≤ p.subWindow t ∧ p.subWindow t < s + 10
    · obtain ⟨i, hi, e'⟩ : ∃ i, i < 10 ∧ p.subWindow t = s + i := ⟨p.subWindow t - s, by omw, by omw⟩
      rw [ite_eq_left h, e']
      have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 := by omw
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp <;> omw
    · rw [ite_eq_right h]
      repeat rw [ite_eq_right (by omw)]
      omw

/-- More blocks, no smaller a minimum. -/
theorem historicalMin_mono {p : Params} {a b : List Nat} (h : ∀ s, windowCount p a s ≤ windowCount p b s) (c : Nat) :
    historicalMin p a c ≤ historicalMin p b c := by
  rcases (historicalMin_least p b c).2.2 with e | ⟨s, hs, e⟩
  · exact e ▸ (historicalMin_least p a c).1
  · exact e ▸ Nat.le_trans ((historicalMin_least p a c).2.1 s hs) (h s)

/-! ## The register -/

theorem advance_length {d : Nat} {r : List Nat} (h : r.length = registerLen) : (advance d r).length = registerLen := by
  simp [advance, h]

theorem advance_getD {d : Nat} {r : List Nat} (i : Nat) (hi : i < registerLen) :
    (advance d r).getD i 0 = if i < d then 0 else r.getD (i - d) 0 := by
  simp only [advance, List.getD_eq_getElem?_getD, List.getElem?_take, ite_eq_left hi, List.getElem?_append,
    List.length_replicate, List.getElem?_replicate]
  by_cases h : i < d
  · have : i < min d registerLen := by omw
    simp [h, this]
  · have : ¬ i < min d registerLen := by omw
    have e : min d registerLen = d := by omw
    simp [h, e]

/-- A register that says what the chain says: entry `i` counts sub-window `g - i`. -/
def Registers (p : Params) (slots : List Nat) (g : Nat) (r : List Nat) : Prop :=
  r.length = registerLen ∧ ∀ i, i < registerLen → r.getD i 0 = if i ≤ g then subWindowCount p slots (g - i) else 0

theorem list11 {r : List Nat} (h : r.length = registerLen) :
    r.tail.sum = ((List.range windowLen).map fun i => r.getD (i + 1) 0).sum := by
  match r, h with
  | [_, _, _, _, _, _, _, _, _, _, _], _ => simp [List.range, List.range.loop]

/-- What the chain holds when every block is at sub-window `g` or before. -/
theorem subWindowCount_later {p : Params} {slots : List Nat} {g j : Nat} (h : ∀ t ∈ slots, p.subWindow t ≤ g)
    (hj : g < j) : subWindowCount p slots j = 0 := by
  simp only [subWindowCount, List.countP_eq_zero, beq_iff_eq]
  intro t ht e; have := h t ht; omw

theorem Registers.advance {p : Params} {slots : List Nat} {g c : Nat} {r : List Nat} (h : Registers p slots g r)
    (hl : ∀ t ∈ slots, p.subWindow t ≤ g) (hc : g ≤ c) : Registers p slots c (advance (c - g) r) := by
  refine ⟨advance_length h.1, fun i hi => ?_⟩
  rw [advance_getD i hi]
  by_cases hd : i < c - g
  · rw [ite_eq_left hd, ite_eq_left (by omw), subWindowCount_later hl (by omw)]
  · rw [ite_eq_right hd, h.2 _ (by omw)]
    by_cases hg : i ≤ c
    · rw [ite_eq_left (by omw), ite_eq_left hg]; congr 1; omw
    · rw [ite_eq_right (by omw), ite_eq_right hg]

/-- The ten entries behind the current one are the last window completed. -/
theorem Registers.tail_sum {p : Params} {slots : List Nat} {c : Nat} {r : List Nat} (h : Registers p slots c r)
    (hc : windowLen ≤ c) : r.tail.sum = windowCount p slots (c - windowLen) := by
  rw [list11 h.1, windowCount_split]
  have e : (List.range windowLen) = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9] := rfl
  have g : ∀ i, i < windowLen → r.getD (i + 1) 0 = subWindowCount p slots (c - (i + 1)) := fun i hi => by
    rw [h.2 _ (by omw), ite_eq_left (by omw)]
  simp only [e, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [g 0 (by omw), g 1 (by omw), g 2 (by omw), g 3 (by omw), g 4 (by omw), g 5 (by omw), g 6 (by omw),
    g 7 (by omw), g 8 (by omw), g 9 (by omw)]
  have k : ∀ i, i < windowLen → subWindowCount p slots (c - windowLen + i) = subWindowCount p slots (c - (9 - i + 1)) :=
    fun i hi => by congr 1; omw
  rw [k 0 (by omw), k 1 (by omw), k 2 (by omw), k 3 (by omw), k 4 (by omw), k 5 (by omw), k 6 (by omw),
    k 7 (by omw), k 8 (by omw), k 9 (by omw)]
  simp only [Nat.sub_self, Nat.reduceSub, Nat.reduceAdd]
  omw

theorem Registers.bump {p : Params} {slots : List Nat} {r : List Nat} {t : Nat}
    (h : Registers p slots (p.subWindow t) r) : Registers p (slots ++ [t]) (p.subWindow t) (bump r) := by
  obtain ⟨hl, hr⟩ := h
  match r, hl with
  | x :: xs, hl =>
    refine ⟨by simpa [Samasika.bump] using hl, fun i hi => ?_⟩
    have := hr i hi
    match i with
    | 0 =>
      simp only [List.getD_cons_zero, Nat.zero_le, ite_true, Nat.sub_zero] at this
      simp only [Samasika.bump, List.getD_cons_zero, Nat.zero_le, ite_true, Nat.sub_zero, this]
      simp [subWindowCount, List.countP_append]
    | i + 1 =>
      simp only [Samasika.bump, List.getD_cons_succ] at this ⊢
      rw [this]
      by_cases hg : i + 1 ≤ p.subWindow t
      · rw [ite_eq_left hg, ite_eq_left hg]
        have : ¬ p.subWindow t = p.subWindow t - (i + 1) := by omw
        simp [subWindowCount, List.countP_append, this]
      · rw [ite_eq_right hg, ite_eq_right hg]

/-! ## The invariant -/

/-- A summary that says what the chain with these slots says. -/
structure Summarizes (p : Params) (slots : List Nat) (s : SamasikaSummary) : Prop where
  length : s.chainLength = slots.length
  last : ∀ t ∈ slots, t ≤ s.globalSlot
  epoch : s.epoch = p.epochOf s.globalSlot
  slotInEpoch : s.slotInEpoch = s.globalSlot % p.slotsPerEpoch
  register : Registers p slots (p.subWindow s.globalSlot) s.subWindows
  minimum : s.minWindowDensity = historicalMin p slots (p.subWindow s.globalSlot)

theorem genesis_summarizes (p : Params) (seed stakes hash : Dg) :
    Summarizes p [0] (genesis p seed stakes hash) where
  length := rfl
  last := by simp [genesis]
  epoch := by simp [genesis, Params.epochOf]
  slotInEpoch := by simp [genesis]
  register := by
    refine ⟨rfl, fun i hi => ?_⟩
    match i with
    | 0 => simp [genesis, Params.subWindow, subWindowCount]
    | i + 1 =>
      have h : i < 10 := by omw
      simp [genesis, Params.subWindow, h]
  minimum := by simp [genesis, Params.subWindow, historicalMin, completedWindows, windowLen]

/-- **Any later clock slot.** The projected minimum is the minimum over every window completed by then. -/
theorem Summarizes.projected {p : Params} {slots : List Nat} {s : SamasikaSummary} (h : Summarizes p slots s) {c : Nat}
    (hc : p.subWindow s.globalSlot ≤ c) : projectedMin p s c = historicalMin p slots c := by
  have hl : ∀ t ∈ slots, p.subWindow t ≤ p.subWindow s.globalSlot := fun t ht => subWindow_mono p (h.last t ht)
  have old := historicalMin_least p slots (p.subWindow s.globalSlot)
  rw [← h.minimum] at old
  refine LeastOf.unique ?_ (historicalMin_least p slots c)
  unfold projectedMin
  dsimp only
  split
  · rename_i hs
    refine ⟨old.1, fun w hw => old.2.1 w ?_, old.2.2.imp id ?_⟩
    · have := mem_completedWindows.mp hw; exact mem_completedWindows.mpr (by omw)
    · rintro ⟨w, hw, e⟩; have := mem_completedWindows.mp hw; exact ⟨w, mem_completedWindows.mpr (by omw), e⟩
  · rename_i hs
    rw [(h.register.advance hl hc).tail_sum (by omw)]
    have hin : c - windowLen ∈ completedWindows p c := mem_completedWindows.mpr (by omw)
    refine ⟨by have := old.1; omw, fun w hw => ?_, ?_⟩
    · replace hw := mem_completedWindows.mp hw
      by_cases hw' : w + windowLen ≤ p.subWindow s.globalSlot
      · have := old.2.1 w (mem_completedWindows.mpr ⟨hw.1, hw'⟩); omw
      · refine Nat.le_trans (Nat.min_le_right _ _) (List.countP_mono_left fun t ht hx => ?_)
        have := hl t ht
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hx ⊢; omw
    · rcases Nat.le_total s.minWindowDensity (windowCount p slots (c - windowLen)) with g | g
      · rw [Nat.min_eq_left g]
        refine old.2.2.imp id ?_
        rintro ⟨w, hw, e⟩; have := mem_completedWindows.mp hw; exact ⟨w, mem_completedWindows.mpr (by omw), e⟩
      · rw [Nat.min_eq_right g]; exact .inr ⟨_, hin, rfl⟩

/-- A window that is over does not see a later block. -/
theorem historicalMin_append {p : Params} {slots : List Nat} {t : Nat} :
    historicalMin p (slots ++ [t]) (p.subWindow t) = historicalMin p slots (p.subWindow t) := by
  unfold historicalMin
  congr 1
  apply List.map_congr_left
  intro w hw
  rw [mem_completedWindows] at hw
  simp only [windowCount, List.countP_append, List.countP_singleton, Bool.and_eq_true, decide_eq_true_eq]
  rw [ite_eq_right (by omw), Nat.add_zero]

theorem Summarizes.stepDensity {p : Params} {slots : List Nat} {s : SamasikaSummary} (h : Summarizes p slots s) {t : Nat}
    (ht : s.globalSlot < t) : Summarizes p (slots ++ [t]) (stepDensity p s t) where
  length := by simp [Samasika.stepDensity, h.length]
  last := by
    intro u hu
    rcases List.mem_append.mp hu with hu | hu
    · exact Nat.le_of_lt (Nat.lt_of_le_of_lt (h.last u hu) ht)
    · simp [Samasika.stepDensity, List.mem_singleton.mp hu]
  epoch := rfl
  slotInEpoch := rfl
  register := (h.register.advance (fun u hu => subWindow_mono p (h.last u hu)) (subWindow_mono p (Nat.le_of_lt ht))).bump
  minimum := (h.projected (subWindow_mono p (Nat.le_of_lt ht))).trans historicalMin_append.symm

theorem Summarizes.step {p : Params} {mix : Dg → Dg → Dg} {slots : List Nat} {s : SamasikaSummary}
    (h : Summarizes p slots s) {b : Block} (hb : s.globalSlot < b.slot) :
    Summarizes p (slots ++ [b.slot]) (step p mix s b) :=
  let k := h.stepDensity hb
  ⟨k.length, k.last, k.epoch, k.slotInEpoch, k.register, k.minimum⟩

theorem Summarizes.replay {p : Params} {mix : Dg → Dg → Dg} (bs : List Block) {slots : List Nat} {s : SamasikaSummary}
    (h : Summarizes p slots s) (hb : Ascending s.globalSlot bs) :
    Summarizes p (slots ++ bs.map Block.slot) (replay p mix s bs) := by
  induction bs generalizing slots s with
  | nil => simpa [Samasika.replay] using h
  | cons b bs ih => simpa [Samasika.replay] using ih (h.step hb.1) hb.2

/-! ## The equivalence -/

/-- The chain of these slots after genesis, by the density half of the step alone. -/
theorem foldl_summarizes {p : Params} (ts : List Nat) {slots : List Nat} {s : SamasikaSummary} (h : Summarizes p slots s)
    (ht : (s.globalSlot :: ts).Pairwise (· < ·)) :
    Summarizes p (slots ++ ts) (ts.foldl (Samasika.stepDensity p) s) := by
  induction ts generalizing slots s with
  | nil => simpa using h
  | cons t ts ih =>
    rw [List.pairwise_cons] at ht
    simpa using ih (h.stepDensity (ht.1 t (by simp))) ht.2

/-- **Constant size, whole history.** For every chain of strictly later slots, the minimum the summary carries is the
fewest blocks in any completed window since genesis. -/
theorem minWindowDensity_eq_historical_min (p : Params) (seed stakes hash : Dg) (slots : List Nat)
    (h : (0 :: slots).Pairwise (· < ·)) :
    let s := slots.foldl (stepDensity p) (genesis p seed stakes hash)
    s.minWindowDensity = historicalMin p (0 :: slots) (p.subWindow s.globalSlot) :=
  (foldl_summarizes slots (genesis_summarizes p seed stakes hash) h).minimum

/-- The same at any clock slot from the tip's own on: what fork choice compares. -/
theorem densityAt_eq_historical (p : Params) (mix : Dg → Dg → Dg) (seed stakes hash : Dg) (bs : List Block)
    (h : Ascending 0 bs) {now : Nat} (hn : (replay p mix (genesis p seed stakes hash) bs).globalSlot ≤ now) :
    densityAt p (replay p mix (genesis p seed stakes hash) bs) now =
      historicalMin p (0 :: bs.map Block.slot) (p.subWindow now) :=
  ((genesis_summarizes p seed stakes hash).replay bs h).projected (subWindow_mono p hn)

/-! ## A window holds at most one block a slot -/

theorem countP_interval_le {l : List Nat} (h : l.Pairwise (· < ·)) (a n : Nat) :
    l.countP (fun t => decide (a ≤ t) && decide (t < a + n)) ≤ n := by
  induction l generalizing a n with
  | nil => simp
  | cons t ts ih =>
    rw [List.pairwise_cons] at h
    rw [List.countP_cons]
    split
    · rename_i hx
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hx
      have e : ts.countP (fun u => decide (a ≤ u) && decide (u < a + n)) ≤
          ts.countP (fun u => decide (t + 1 ≤ u) && decide (u < t + 1 + (a + n - (t + 1)))) := by
        refine List.countP_mono_left fun u hu hy => ?_
        have := h.1 u hu
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hy ⊢; omw
      have := ih h.2 (t + 1) (a + n - (t + 1))
      omw
    · simpa using ih h.2 a n

/-- A window as an interval of slots. -/
theorem windowCount_interval (p : Params) (slots : List Nat) (s : Nat) :
    windowCount p slots s = slots.countP fun t =>
      decide (s * p.subWindowSlots ≤ t) && decide (t < s * p.subWindowSlots + p.fullDensity) := by
  refine List.countP_congr fun t _ => ?_
  have h1 := Nat.le_div_iff_mul_le (x := s) (y := t) p.subWindowSlots_pos
  have h2 := Nat.div_lt_iff_lt_mul (x := t) (y := s + windowLen) p.subWindowSlots_pos
  rw [Nat.add_mul] at h2
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  exact and_congr h1 h2

theorem windowCount_le_full (p : Params) {slots : List Nat} (h : slots.Pairwise (· < ·)) (s : Nat) :
    windowCount p slots s ≤ p.fullDensity := windowCount_interval p slots s ▸ countP_interval_le h _ _

/-- Once a window is completed, the historical minimum is some completed window's count. -/
theorem historicalMin_attained (p : Params) {slots : List Nat} (h : slots.Pairwise (· < ·)) {c : Nat}
    (hc : p.graceSubWindows + windowLen ≤ c) :
    ∃ s, p.graceSubWindows ≤ s ∧ s + windowLen ≤ c ∧ historicalMin p slots c = windowCount p slots s := by
  rcases (historicalMin_least p slots c).2.2 with e | ⟨s, hs, e⟩
  · refine ⟨p.graceSubWindows, Nat.le_refl _, hc, Nat.le_antisymm (historicalMin_le (Nat.le_refl _) hc) ?_⟩
    rw [e]; exact windowCount_le_full p h _
  · have hs := mem_completedWindows.mp hs; exact ⟨s, hs.1, hs.2, e⟩

/-! ## Chains and their prefixes -/

theorem replay_append (p : Params) (mix : Dg → Dg → Dg) (s : SamasikaSummary) (bs cs : List Block) :
    replay p mix s (bs ++ cs) = replay p mix (replay p mix s bs) cs := List.foldl_append

theorem ascending_append {p : Params} {mix : Dg → Dg → Dg} {bs cs : List Block} {s : SamasikaSummary} :
    Ascending s.globalSlot (bs ++ cs) ↔
      Ascending s.globalSlot bs ∧ Ascending (replay p mix s bs).globalSlot cs := by
  induction bs generalizing s with
  | nil => simp [Ascending, replay]
  | cons b bs ih =>
    have := ih (s := step p mix s b)
    simp only [List.cons_append, Ascending, replay, List.foldl_cons, and_assoc] at this ⊢
    exact and_congr_right fun _ => this

theorem ascending_pairwise {t : Nat} {bs : List Block} (h : Ascending t bs) :
    (t :: bs.map Block.slot).Pairwise (· < ·) := by
  induction bs generalizing t with
  | nil => simp
  | cons b bs ih =>
    have k := ih h.2
    rw [List.map_cons, List.pairwise_cons]
    refine ⟨fun u hu => ?_, k⟩
    rcases List.mem_cons.mp hu with rfl | hu
    · exact h.1
    · exact Nat.lt_trans h.1 ((List.pairwise_cons.mp k).1 u hu)

/-- What a reader checks: the slots, the parent's first, strictly increase. -/
theorem ascending_iff_pairwise {t : Nat} {bs : List Block} :
    Ascending t bs ↔ (t :: bs.map Block.slot).Pairwise (· < ·) := by
  refine ⟨ascending_pairwise, fun h => ?_⟩
  induction bs generalizing t with
  | nil => trivial
  | cons b bs ih =>
    rw [List.map_cons, List.pairwise_cons] at h
    exact ⟨h.1 b.slot (by simp), ih h.2⟩

theorem ascending_of_pairwise {t : Nat} {bs : List Block} (h : (t :: bs.map Block.slot).Pairwise (· < ·)) :
    Ascending t bs := ascending_iff_pairwise.mpr h

theorem replay_slot_le {p : Params} {mix : Dg → Dg → Dg} {bs : List Block} {s : SamasikaSummary}
    (h : Ascending s.globalSlot bs) : s.globalSlot ≤ (replay p mix s bs).globalSlot := by
  induction bs generalizing s with
  | nil => exact Nat.le_refl _
  | cons b bs ih => exact Nat.le_trans (Nat.le_of_lt h.1) (ih (s := step p mix s b) h.2)

theorem replay_length (p : Params) (mix : Dg → Dg → Dg) (s : SamasikaSummary) (bs : List Block) :
    (replay p mix s bs).chainLength = s.chainLength + bs.length := by
  induction bs generalizing s with
  | nil => rfl
  | cons b bs ih =>
    have : (step p mix s b).chainLength = s.chainLength + 1 := rfl
    simp only [replay, List.foldl_cons, List.length_cons] at ih ⊢
    rw [ih, this]; omw

/-! ## What goes wrong otherwise -/

/-- Sub-windows of two slots and no grace period, for the examples. -/
def toyParams : Params where
  subWindowSlots := 2
  slotsPerEpoch := 60
  seedCutoff := 40
  graceSubWindows := 0
  settleSubWindows := 1
  forkSubWindows := 10

/-- **A register that forgets the gap.** Ten sub-windows with two blocks each, then ten empty ones, then a block. A step
that shifts by one whatever the gap keeps the minimum at 20; the window of the ten empty sub-windows holds nothing. -/
#tooth tooth_shift_by_one :
    let slots := List.range 20 ++ [41]
    let forgetful := fun (s : SamasikaSummary) t =>
      let d := min 1 (toyParams.subWindow t - toyParams.subWindow s.globalSlot)
      { s with
        globalSlot := t
        subWindows := bump (advance d s.subWindows)
        minWindowDensity := if d = 0 ∨ toyParams.subWindow t < windowLen then s.minWindowDensity
          else min s.minWindowDensity (advance d s.subWindows).tail.sum }
    let g := genesis toyParams Dg.zero Dg.zero Dg.zero
    ((slots.drop 1).foldl forgetful g).minWindowDensity = 20 ∧
      ((slots.drop 1).foldl (stepDensity toyParams) g).minWindowDensity = 0 ∧
      historicalMin toyParams slots (toyParams.subWindow 41) = 0 := by decide

#assert_std_axioms minWindowDensity_eq_historical_min densityAt_eq_historical historicalMin_attained tooth_shift_by_one

end PanZk.Zkvm.Samasika
