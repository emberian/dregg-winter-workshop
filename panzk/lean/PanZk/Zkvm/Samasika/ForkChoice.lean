-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.Samasika.WindowDensity

/-!
# Choosing between chains from their summaries

Two tips are compared at the reader's clock slot `now`; a tip later than `now` is not a candidate.

* `anchorAt`: the lock checkpoint of the epoch before `now`'s, as the tip's chain has it: its last block before that
  epoch's cutoff. Tips with equal anchors count as a short-range fork.
* Short range: the longer chain. Long range: the higher minimum window density at `now`, then the longer chain. Ties go
  to the larger last VRF output, then to the larger hash.

Both densities are taken at the same slot. Mina takes them at the later of the two tips' slots, so a chain's density
depends on what it is compared with, and three long-range tips can beat each other in a circle. At one `now` the density
is a number of the chain alone: the long-range rule is an order (`betterChain_trans_long`), and a chain always loses to
its own extension (`extension_wins`), so a reader who was away is not held by an old tip.

The two rules together are still not an order: `tooth_three_tips_in_a_circle`. `canonicalTip` first takes the best of
each short-range class and then the densest of those. It depends only on which tips were seen, not on their order
(`canonicalTip_congr`).
-/

namespace PanZk.Zkvm.Samasika

open PanZk.Zkvm.SolanaSquared.Book (Dg)

set_option autoImplicit false

/-- A chain's last block: its summary, and its hash, which the summary cannot hold. -/
@[ext] structure Tip where
  summary : SamasikaSummary
  hash : Dg
  deriving DecidableEq, Repr

/-- Length, then last VRF output, then hash, as one number. -/
def tieRank (t : Tip) : Nat :=
  (t.summary.chainLength * 2 ^ 256 + dgNat t.summary.lastVrfOut) * 2 ^ 256 + dgNat t.hash

/-- The lock checkpoint of the epoch before `now`'s, as the tip's chain has it: its last block before that epoch's
cutoff. A tip of that epoch that is before the cutoff, or of an earlier one, is that block itself. -/
def anchorAt (p : Params) (now : Nat) (t : Tip) : Dg :=
  if p.epochOf now ≤ t.summary.epoch then t.summary.stakingLock
  else if p.epochOf now = t.summary.epoch + 1 ∧ ¬ t.summary.slotInEpoch < p.seedCutoff then t.summary.nextLock
  else t.hash

def shortRange (p : Params) (now : Nat) (a b : Tip) : Bool :=
  decide (anchorAt p now a = anchorAt p now b)

/-- `a` is strictly better than `b`. -/
def betterChain (p : Params) (now : Nat) (a b : Tip) : Bool :=
  if shortRange p now a b then decide (tieRank b < tieRank a)
  else decide (densityAt p b.summary now < densityAt p a.summary now) ||
    (decide (densityAt p b.summary now = densityAt p a.summary now) && decide (tieRank b < tieRank a))

/-- Keep the current tip unless the candidate is better. -/
def selectChain (p : Params) (now : Nat) (current candidate : Tip) : Tip :=
  if betterChain p now candidate current then candidate else current

/-! ## Two tips -/

theorem tieRank_hash {a b : Tip} (h : tieRank a = tieRank b) : a.hash = b.hash := by
  have := dgNat_lt a.hash; have := dgNat_lt b.hash
  unfold tieRank at h
  exact dgNat_inj (by omega)

theorem tieRank_of_longer {a b : Tip} (h : a.summary.chainLength < b.summary.chainLength) : tieRank a < tieRank b := by
  have := dgNat_lt a.hash; have := dgNat_lt a.summary.lastVrfOut
  unfold tieRank; omega

theorem shortRange_iff {p : Params} {now : Nat} {a b : Tip} :
    shortRange p now a b = true ↔ anchorAt p now a = anchorAt p now b := decide_eq_true_iff

theorem better_short {p : Params} {now : Nat} {a b : Tip} (h : shortRange p now a b = true) :
    betterChain p now a b = true ↔ tieRank b < tieRank a := by simp [betterChain, h]

/-- The long-range comparison. -/
def Denser (p : Params) (now : Nat) (a b : Tip) : Prop :=
  densityAt p b.summary now < densityAt p a.summary now ∨
    densityAt p b.summary now = densityAt p a.summary now ∧ tieRank b < tieRank a

theorem better_long {p : Params} {now : Nat} {a b : Tip} (h : shortRange p now a b = false) :
    betterChain p now a b = true ↔ Denser p now a b := by simp [betterChain, h, Denser]

theorem shortRange_symm {p : Params} {now : Nat} (a b : Tip) : shortRange p now a b = shortRange p now b a := by
  simp only [shortRange, eq_comm]

theorem betterChain_irrefl (p : Params) (now : Nat) (a : Tip) : betterChain p now a a = false := by
  simp [betterChain]

theorem betterChain_asymm {p : Params} {now : Nat} {a b : Tip} (h : betterChain p now a b = true) :
    betterChain p now b a = false := by
  rw [Bool.eq_false_iff]
  intro h'
  cases hs : shortRange p now a b with
  | true => rw [better_short hs] at h; rw [better_short (shortRange_symm a b ▸ hs)] at h'; omega
  | false =>
    rw [better_long hs] at h; rw [better_long (shortRange_symm a b ▸ hs)] at h'
    unfold Denser at h h'; omega

/-- Of two tips with different hashes, one is better. -/
theorem betterChain_total {p : Params} {now : Nat} {a b : Tip} (h : a.hash ≠ b.hash) :
    betterChain p now a b = true ∨ betterChain p now b a = true := by
  have hr : tieRank a ≠ tieRank b := fun e => h (tieRank_hash e)
  cases hs : shortRange p now a b with
  | true => rw [better_short hs, better_short (shortRange_symm a b ▸ hs)]; omega
  | false => rw [better_long hs, better_long (shortRange_symm a b ▸ hs)]; unfold Denser; omega

/-- **Two readers, two orders of arrival, one tip.** -/
theorem selectChain_comm {p : Params} {now : Nat} {a b : Tip} (h : a.hash = b.hash → a = b) :
    selectChain p now a b = selectChain p now b a := by
  by_cases e : a.hash = b.hash
  · rw [h e]
  · unfold selectChain
    rcases betterChain_total (p := p) (now := now) e with g | g <;> simp [g, betterChain_asymm g]

theorem betterChain_trans_short {p : Params} {now : Nat} {a b c : Tip} (hab : shortRange p now a b = true)
    (hbc : shortRange p now b c = true) (h1 : betterChain p now a b = true) (h2 : betterChain p now b c = true) :
    betterChain p now a c = true := by
  have hac : shortRange p now a c = true :=
    shortRange_iff.mpr ((shortRange_iff.mp hab).trans (shortRange_iff.mp hbc))
  rw [better_short hab] at h1; rw [better_short hbc] at h2; rw [better_short hac]; omega

theorem Denser.of_density {p : Params} {now : Nat} {a b : Tip}
    (h : densityAt p b.summary now < densityAt p a.summary now) : Denser p now a b := .inl h

theorem Denser.trans {p : Params} {now : Nat} {a b c : Tip} (h1 : Denser p now a b) (h2 : Denser p now b c) :
    Denser p now a c := by unfold Denser at *; omega

theorem betterChain_trans_long {p : Params} {now : Nat} {a b c : Tip} (hab : shortRange p now a b = false)
    (hbc : shortRange p now b c = false) (hac : shortRange p now a c = false) (h1 : betterChain p now a b = true)
    (h2 : betterChain p now b c = true) : betterChain p now a c = true :=
  (better_long hac).mpr (((better_long hab).mp h1).trans ((better_long hbc).mp h2))

/-! ## A chain and its extension -/

/-- **An extension always wins.** Whatever epoch or gap lies between, at any clock slot from the longer chain's tip on,
a chain with more blocks is better than its own prefix. -/
theorem extension_wins {p : Params} {mix : Dg → Dg → Dg} {seed stakes hash : Dg} {bs cs : List Block} {now : Nat}
    {h₁ h₂ : Dg} (hc : cs ≠ []) (ha : Ascending 0 (bs ++ cs))
    (hn : (replay p mix (genesis p seed stakes hash) (bs ++ cs)).globalSlot ≤ now) :
    betterChain p now ⟨replay p mix (genesis p seed stakes hash) (bs ++ cs), h₁⟩
      ⟨replay p mix (genesis p seed stakes hash) bs, h₂⟩ = true := by
  have hs := (ascending_append (p := p) (mix := mix) (s := genesis p seed stakes hash)).mp ha
  have hle := replay_slot_le (p := p) (mix := mix) hs.2
  rw [← replay_append] at hle
  have long : tieRank ⟨replay p mix (genesis p seed stakes hash) bs, h₂⟩ <
      tieRank ⟨replay p mix (genesis p seed stakes hash) (bs ++ cs), h₁⟩ := by
    apply tieRank_of_longer
    simp only [replay_length, List.length_append]
    have := List.length_pos_iff.mpr hc
    omega
  cases hsr : shortRange p now ⟨replay p mix (genesis p seed stakes hash) (bs ++ cs), h₁⟩
      ⟨replay p mix (genesis p seed stakes hash) bs, h₂⟩ with
  | true => exact (better_short hsr).mpr long
  | false =>
    have dense : densityAt p (replay p mix (genesis p seed stakes hash) bs) now ≤
        densityAt p (replay p mix (genesis p seed stakes hash) (bs ++ cs)) now := by
      rw [densityAt_eq_historical p mix seed stakes hash _ ha hn,
        densityAt_eq_historical p mix seed stakes hash _ hs.1 (Nat.le_trans hle hn)]
      refine historicalMin_mono (fun w => ?_) _
      rw [List.map_append, ← List.cons_append]
      simp only [windowCount, List.countP_append]
      omega
    refine (better_long hsr).mpr ?_
    unfold Denser
    simp only
    omega

/-! ## Any number of tips -/

/-- The tips that are not from the reader's future. -/
def candidates (now : Nat) (l : List Tip) : List Tip := l.filter fun t => decide (t.summary.globalSlot ≤ now)

/-- The best of each short-range class. -/
def champions (p : Params) (now : Nat) (l : List Tip) : List Tip :=
  (candidates now l).filter fun t =>
    (candidates now l).all fun u => !(shortRange p now t u && decide (tieRank t < tieRank u))

/-- The champion that beats the others. -/
def canonicalTip (p : Params) (now : Nat) (l : List Tip) : Option Tip :=
  (champions p now l).find? fun t => (champions p now l).all fun u => decide (u = t) || betterChain p now t u

/-- Tips with one hash are one tip: what a collision-free block hash gives for the tips at hand. -/
def HashesName (l : List Tip) : Prop := ∀ a, a ∈ l → ∀ b, b ∈ l → a.hash = b.hash → a = b

theorem hashesName_of_nodup {l : List Tip} (h : (l.map Tip.hash).Nodup) : HashesName l := by
  induction l with
  | nil => intro a ha; simp at ha
  | cons t l ih =>
    rw [List.map_cons, List.nodup_cons] at h
    intro a ha b hb e
    rcases List.mem_cons.mp ha with ea | ha' <;> rcases List.mem_cons.mp hb with eb | hb'
    · exact ea.trans eb.symm
    · exact absurd (List.mem_map.mpr ⟨b, hb', by rw [← e, ea]⟩) h.1
    · exact absurd (List.mem_map.mpr ⟨a, ha', by rw [e, eb]⟩) h.1
    · exact ih h.2 a ha' b hb' e

theorem mem_candidates {now : Nat} {l : List Tip} {t : Tip} :
    t ∈ candidates now l ↔ t ∈ l ∧ t.summary.globalSlot ≤ now := by simp [candidates]

theorem mem_champions {p : Params} {now : Nat} {l : List Tip} {t : Tip} :
    t ∈ champions p now l ↔ t ∈ candidates now l ∧
      ∀ u, u ∈ candidates now l → shortRange p now t u = true → tieRank u ≤ tieRank t := by
  simp only [champions, List.mem_filter, List.all_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
    decide_eq_false_iff_not, Nat.not_lt]
  refine and_congr_right fun _ => forall_congr' fun u => imp_congr_right fun _ => ?_
  cases shortRange p now t u <;> simp

/-- Champions are pairwise long-range. -/
theorem champions_long {p : Params} {now : Nat} {l : List Tip} (hd : HashesName l) {a b : Tip}
    (ha : a ∈ champions p now l) (hb : b ∈ champions p now l) (hne : a ≠ b) : shortRange p now a b = false := by
  rw [mem_champions] at ha hb
  rw [Bool.eq_false_iff]
  intro hs
  have h1 := ha.2 b hb.1 hs
  have h2 := hb.2 a ha.1 (shortRange_symm a b ▸ hs)
  exact hne (hd a (mem_candidates.mp ha.1).1 b (mem_candidates.mp hb.1).1 (tieRank_hash (by omega)))

theorem exists_max {α : Type} (R : α → α → Prop) (ht : ∀ a b c, R a b → R b c → R a c) (l : List α) (hl : l ≠ [])
    (tot : ∀ a, a ∈ l → ∀ b, b ∈ l → a = b ∨ R a b ∨ R b a) : ∃ m, m ∈ l ∧ ∀ u, u ∈ l → u = m ∨ R m u := by
  induction l with
  | nil => exact absurd rfl hl
  | cons a l ih =>
    by_cases h0 : l = []
    · subst h0; exact ⟨a, by simp, fun u hu => .inl (by simpa using hu)⟩
    · obtain ⟨m, hm, hmax⟩ := ih h0 fun x hx y hy => tot x (by simp [hx]) y (by simp [hy])
      rcases tot a (by simp) m (by simp [hm]) with e | e | e
      · exact ⟨m, by simp [hm], fun u hu => (List.mem_cons.mp hu).elim (fun h => .inl (h.trans e)) (hmax u)⟩
      · refine ⟨a, by simp, fun u hu => (List.mem_cons.mp hu).imp id fun h => ?_⟩
        rcases hmax u h with rfl | h
        · exact e
        · exact ht _ _ _ e h
      · exact ⟨m, by simp [hm], fun u hu => (List.mem_cons.mp hu).elim (fun h => .inr (h ▸ e)) (hmax u)⟩

/-- `t` is a champion and better than every other. -/
def IsCanonical (p : Params) (now : Nat) (l : List Tip) (t : Tip) : Prop :=
  t ∈ champions p now l ∧ ∀ u, u ∈ champions p now l → u = t ∨ betterChain p now t u = true

theorem canonical_unique {p : Params} {now : Nat} {l : List Tip} {a b : Tip} (ha : IsCanonical p now l a)
    (hb : IsCanonical p now l b) : a = b := by
  rcases ha.2 b hb.1 with h | h
  · exact h.symm
  · rcases hb.2 a ha.1 with h' | h'
    · exact h'
    · rw [betterChain_asymm h] at h'; exact absurd h' (by decide)

theorem canonicalTip_spec {p : Params} {now : Nat} {l : List Tip} {t : Tip} (h : canonicalTip p now l = some t) :
    IsCanonical p now l t := by
  refine ⟨List.mem_of_find?_eq_some h, fun u hu => ?_⟩
  have := List.find?_some h
  simp only [List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq] at this
  exact this u hu

/-- A reader with any candidate has a canonical tip. -/
theorem canonicalTip_exists {p : Params} {now : Nat} {l : List Tip} (hd : HashesName l) (hl : candidates now l ≠ []) :
    ∃ t, canonicalTip p now l = some t := by
  have rank_tot : ∀ a, a ∈ l → ∀ b, b ∈ l → a = b ∨ tieRank a < tieRank b ∨ tieRank b < tieRank a := by
    intro a ha b hb
    by_cases e : tieRank a = tieRank b
    · exact .inl (hd a ha b hb (tieRank_hash e))
    · exact .inr (by omega)
  obtain ⟨m, hm, hmax⟩ := exists_max (fun a b => tieRank b < tieRank a) (fun _ _ _ h1 h2 => Nat.lt_trans h2 h1)
    (candidates now l) hl fun a ha b hb =>
      (rank_tot a (mem_candidates.mp ha).1 b (mem_candidates.mp hb).1).imp id Or.symm
  have hc : m ∈ champions p now l := mem_champions.mpr ⟨hm, fun u hu _ => (hmax u hu).elim
    (fun e => e ▸ Nat.le_refl _) Nat.le_of_lt⟩
  have inl : ∀ {a}, a ∈ champions p now l → a ∈ l := fun h => (mem_candidates.mp (mem_champions.mp h).1).1
  obtain ⟨t, ht, tmax⟩ := exists_max (Denser p now) (fun _ _ _ h1 h2 => h1.trans h2) (champions p now l)
    (List.ne_nil_of_mem hc) fun a ha b hb => (rank_tot a (inl ha) b (inl hb)).imp id fun h => by unfold Denser; omega
  rw [← Option.isSome_iff_exists, canonicalTip, List.find?_isSome]
  refine ⟨t, ht, ?_⟩
  simp only [List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq]
  intro u hu
  by_cases e : u = t
  · exact .inl e
  · exact .inr ((better_long (champions_long hd ht hu (Ne.symm e))).mpr ((tmax u hu).resolve_left e))

/-- **One canonical tip for everyone.** Two readers at one clock slot who have seen the same tips, in whatever order and
however often, choose the same one. -/
theorem canonicalTip_congr {p : Params} {now : Nat} {l l' : List Tip} (hd : HashesName l)
    (h : ∀ t, t ∈ l ↔ t ∈ l') : canonicalTip p now l = canonicalTip p now l' := by
  have hc : ∀ t, t ∈ candidates now l ↔ t ∈ candidates now l' := fun t => by simp only [mem_candidates, h]
  have hch : ∀ t, t ∈ champions p now l ↔ t ∈ champions p now l' := fun t => by simp only [mem_champions, hc]
  have hd' : HashesName l' := fun a ha b hb => hd a ((h a).mpr ha) b ((h b).mpr hb)
  by_cases e : candidates now l = []
  · have e' : candidates now l' = [] := List.eq_nil_iff_forall_not_mem.mpr fun t ht => by
      have := (hc t).mpr ht; simp [e] at this
    simp [canonicalTip, champions, e, e']
  · have e' : candidates now l' ≠ [] := fun e' => e (List.eq_nil_iff_forall_not_mem.mpr fun t ht => by
      have := (hc t).mp ht; simp [e'] at this)
    obtain ⟨a, ha⟩ := canonicalTip_exists (p := p) hd e
    obtain ⟨b, hb⟩ := canonicalTip_exists (p := p) hd' e'
    have sa := canonicalTip_spec ha
    have sb := canonicalTip_spec hb
    rw [ha, hb, canonical_unique sa ⟨(hch b).mpr sb.1, fun u hu => sb.2 u ((hch u).mp hu)⟩]

/-- **The canonical tip has the longest chain of its short range.** So what a reader follows is decided by the chains it
has seen and not by the blocks of one number: the better of two blocks loses when another stands on the worse one. -/
theorem canonicalTip_longest {p : Params} {now : Nat} {l : List Tip} {t u : Tip} (h : canonicalTip p now l = some t)
    (hu : u ∈ l) (hn : u.summary.globalSlot ≤ now) (hs : shortRange p now t u = true) :
    u.summary.chainLength ≤ t.summary.chainLength := by
  have hr := (mem_champions.mp (canonicalTip_spec h).1).2 u (mem_candidates.mpr ⟨hu, hn⟩) hs
  rcases Nat.lt_or_ge t.summary.chainLength u.summary.chainLength with g | g
  · have := tieRank_of_longer g; omega
  · exact g

/-- What is left after comparing one after another, in one short range: a tip of the list that none outranks. -/
theorem one_by_one_best {p : Params} {now : Nat} : ∀ (l : List Tip) (t : Tip),
    (∀ a, a ∈ t :: l → ∀ b, b ∈ t :: l → shortRange p now a b = true) →
    l.foldl (selectChain p now) t ∈ t :: l ∧ ∀ u, u ∈ t :: l → tieRank u ≤ tieRank (l.foldl (selectChain p now) t)
  | [], t, _ => ⟨by simp, fun u hu => by simp at hu; subst hu; exact Nat.le_refl _⟩
  | c :: l, t, hs => by
    have key : (selectChain p now t c = t ∨ selectChain p now t c = c) ∧
        tieRank t ≤ tieRank (selectChain p now t c) ∧ tieRank c ≤ tieRank (selectChain p now t c) := by
      have hb := better_short (hs c (by simp) t (by simp))
      unfold selectChain
      by_cases g : betterChain p now c t = true
      · have := hb.mp g
        rw [ite_eq_left g]; exact ⟨.inr rfl, by omega, Nat.le_refl _⟩
      · have : ¬ tieRank t < tieRank c := fun h => g (hb.mpr h)
        rw [ite_eq_right g]; exact ⟨.inl rfl, Nat.le_refl _, by omega⟩
    rw [List.foldl_cons]
    generalize selectChain p now t c = m at key
    have sub : ∀ a, a ∈ m :: l → a ∈ t :: c :: l := fun a ha => by
      rcases List.mem_cons.mp ha with e | h
      · rcases key.1 with g | g <;> simp [e, g]
      · simp [h]
    obtain ⟨hin, hmax⟩ := one_by_one_best l m fun a ha b hb => hs a (sub a ha) b (sub b hb)
    refine ⟨sub _ hin, fun u hu => ?_⟩
    have hm := hmax m (by simp)
    rcases List.mem_cons.mp hu with e | h
    · rw [e]; omega
    · rcases List.mem_cons.mp h with e | h
      · rw [e]; omega
      · exact hmax u (by simp [h])

/-- **A node that compares each tip it hears of with the one it holds has the canonical one of all it has heard of**, in
one short range. With `canonicalTip_congr`: two that have heard of the same chains hold the same one, whichever came
first. -/
theorem one_by_one_is_canonical {p : Params} {now : Nat} {t : Tip} {l : List Tip} (hd : HashesName (t :: l))
    (hn : ∀ u, u ∈ t :: l → u.summary.globalSlot ≤ now)
    (hs : ∀ a, a ∈ t :: l → ∀ b, b ∈ t :: l → shortRange p now a b = true) :
    canonicalTip p now (t :: l) = some (l.foldl (selectChain p now) t) := by
  obtain ⟨hin, hmax⟩ := one_by_one_best l t hs
  have cand : ∀ u, u ∈ t :: l → u ∈ candidates now (t :: l) := fun u hu => mem_candidates.mpr ⟨hu, hn u hu⟩
  obtain ⟨x, hx⟩ := canonicalTip_exists (p := p) hd (List.ne_nil_of_mem (cand t (by simp)))
  have hc := mem_champions.mp (canonicalTip_spec hx).1
  have xin := (mem_candidates.mp hc.1).1
  have h1 := hc.2 _ (cand _ hin) (hs x xin _ hin)
  have h2 := hmax x xin
  rw [hx, hd x xin _ hin (tieRank_hash (by omega))]

/-! ## What goes wrong otherwise -/

/-- A tip of `toyParams` in epoch 1, for the examples. -/
def exampleTip (length density lock name : Nat) : Tip :=
  let d (n : Nat) : Dg := ⟨BitVec.ofNat 64 n, 0#64, 0#64, 0#64⟩
  ⟨{ genesis toyParams (d 0) (d 0) (d 0) with
      chainLength := length, globalSlot := 100, epoch := 1, slotInEpoch := 40, stakingLock := d lock,
      minWindowDensity := density }, d name⟩

/-- **The better of two blocks is not always followed.** `b` is better than `a`, and `c` is one block after `a`. Whoever
has seen all three follows `c`, so `a` has the number that `b` would have had. -/
#tooth tooth_the_better_of_two_loses_to_a_second_block :
    let a := exampleTip 10 15 1 1
    let b := exampleTip 10 15 1 2
    let c := exampleTip 11 15 1 0
    canonicalTip toyParams 100 [a, b] = some b ∧ canonicalTip toyParams 100 [a, b, c] = some c := by decide +kernel

/-- **Three tips in a circle.** `b` beats `a` on length, `c` beats `b` on density, `a` beats `c` on density. A reader who
keeps one tip and compares pairwise goes round for ever; `canonicalTip` gives `c` in every order. -/
#tooth tooth_three_tips_in_a_circle :
    let a := exampleTip 10 15 1 1
    let b := exampleTip 20 9 1 2
    let c := exampleTip 15 12 2 3
    betterChain toyParams 100 b a = true ∧ betterChain toyParams 100 c b = true ∧
      betterChain toyParams 100 a c = true ∧ canonicalTip toyParams 100 [a, b, c] = some c ∧
      canonicalTip toyParams 100 [c, b, a] = some c := by decide +kernel

/-- **Short range by length.** If tips within `k` blocks of each other counted as a short-range fork, a sparse chain with
another history would win by being one block longer: its producer chooses its length. -/
#tooth tooth_range_by_length :
    let honest := exampleTip 100 15 1 1
    let sparse := exampleTip 101 3 2 2
    let byLength := fun (k : Nat) (a b : Tip) =>
      if a.summary.chainLength ≤ b.summary.chainLength + k ∧ b.summary.chainLength ≤ a.summary.chainLength + k then
        decide (tieRank b < tieRank a)
      else decide (densityAt toyParams b.summary 100 < densityAt toyParams a.summary 100)
    byLength 10 sparse honest = true ∧ betterChain toyParams 100 honest sparse = true := by decide +kernel

/-- **Densities as stored.** A chain is dense up to slot 21 and then has every other slot. The stored minimum of the old
tip, 20, is above that of the chain's present tip, 10, so a reader back after a break would keep the old tip. At one
clock slot the old tip has fallen below. -/
#tooth tooth_stored_density_holds_an_old_tip :
    let d := Dg.zero
    let blocks := (List.range 21).map (fun i => Block.mk (i + 1) d d d) ++
      (List.range 20).map (fun i => Block.mk (2 * i + 23) d d d)
    let old := replay toyParams (fun x _ => x) (genesis toyParams d d d) (blocks.take 21)
    let new := replay toyParams (fun x _ => x) (genesis toyParams d d d) blocks
    new.minWindowDensity < old.minWindowDensity ∧ densityAt toyParams old 61 < densityAt toyParams new 61 := by
  decide +kernel

#assert_std_axioms selectChain_comm betterChain_trans_short betterChain_trans_long extension_wins canonicalTip_exists
  canonicalTip_congr canonicalTip_longest one_by_one_is_canonical tooth_the_better_of_two_loses_to_a_second_block
  tooth_three_tips_in_a_circle tooth_range_by_length tooth_stored_density_holds_an_old_tip

end PanZk.Zkvm.Samasika
