-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.Samasika.Execution
import PanZk.Zkvm.Samasika.ForkCert
import PanZk.Zkvm.Samasika.Parameters
import PanZk.Zkvm.Samasika.MarginNumbers

/-!
# Theorem 2 of Ouroboros Samasika, for what we run

The paper (Bonneau, Meckler, Rao, Shapiro, ePrint 2020/352, section 7.6) proves that a run with its succinct chain
selection rule is, but with small probability, a run of Ouroboros Genesis, whose common prefix, chain growth, chain
quality and existential chain quality it then has. Its Lemma 3 bounds the least window density of the chain a party
holds from below, Lemma 4 says that no honest party extends the other chain later than `sl_fork + s_CG + Δ`, and
Lemma 5 bounds that chain's density in the first window after that from above. Here the same, in two parts.

**The counting part** is deterministic and is this file and `Execution`. Its premises are comparisons between counts of
the slots won (`Pivots`, and one inequality a window), and a run's shape (`Tree`).

* The four properties themselves are in `Execution`, from pivots, for chains with producers on the rules on both sides
  of a fork.
* Lemma 3 is `Tree.dense`: a viable chain has in every stretch of slots a block for every isolated slot won on the
  rules, but for `k + delay` slots at either end. The paper's own argument counts every uniquely honest slot of the
  window as a block of the chain, which a block left behind in a fork is not.
* Lemma 4 is `Tree.fork_off_rules` and Lemma 5 `Tree.fork_sparse`, in `Execution`.
* `long_range_keeps`: the rule from the summaries (`ForkChoice.betterChain`) does not prefer a long-range fork to a
  viable chain. `fork_shown_keeps`: nor does the rule with the fork shown (`ForkCert.betterWith`), which asks the count
  of one window only.
* `Run.theorem2`: a run whose parties take what their rule prefers among the chains they are shown. If the rule goes
  by length in its short range and keeps a viable chain against any other (`Rule`), every producer on the rules builds
  on a viable chain, and the four properties hold (`Run.Sound`). The paper's proof is this induction, over the slots at
  which a party meets a long-range fork.
* `Run.rule_ours`: `Rule` holds of `betterChain` on the tips of two chains, so `Run.theorem2_ours` assumes nothing of
  the rule, and `Run.theorem2_ssq` nothing of the numbers: `ssqParams`, a delay of four slots, a pivot in every 22,118.
* `Run.rule_shown`: `Rule` holds of `betterWith` too, whatever certificates the parties are given
  (`Run.theorem2_shown`, `Run.theorem2_ssq_shown`), and of a run of the blocks above any chain `base` that every chain
  has: the genesis block alone, or a certified block's chain (`CertifiedRule`). The two chains of a fork have `base` in
  common, so a fork, the window after it and the seeds its slots are drawn with are all after it, and nothing is asked
  of the slots or the windows before the pivots begin. `rule_ours` is from the genesis block only: a least density is
  over a chain's whole history.

**The odds** of the premises, for independent uniform draws, are `MarginOdds` and `MarginNumbers`. They bound the floor
over whole windows (`FloorHolds`); `Floor` and `ForkFloor` here count the isolated slots `k + delay` slots from a
window's ends, which is what Lemma 3 gives a chain, and `Pivots` is a premise as it stands.

## What is assumed, by name

* `Tree`: every chain in it has its blocks off the rules in slots won off the rules, by one pattern of slots.
* `Drawn.seeded`: the seed rule. The slots of an epoch are drawn with what a chain gathered before the cutoff of the
  epoch before (`Lock.seed_of_start`), so a fork with a viable chain's blocks up to there is drawn as the run is to
  that epoch's end, and counts as a chain of the run so far. That is more than a third of an epoch after the two part
  (`Parameters.fork_draws_alike` is the same fact from the summaries); its blocks after that are `ext` below, of which
  nothing is asked. A chain that is short-range to a viable one has its blocks before the reader's own cutoff, and is
  of the run up to the reader's clock (`Lock.short_range_one_seed`, `alike_of_seeded`).
* `Drawn.linked`, `Drawn.sorted`, `Drawn.names`: a block names its parent and is later than it, and no two chains at
  hand have one hash.
* `Records`, for the rule with the fork shown: the blocks hashed are not `Broken`, a tip follows its chain, and the
  blocks of every certificate were asked.
* Stake that is on the rules stays on them: a key is off the rules if its secret ever reaches the party that forks
  (`ForwardSecure` is what limits that to the slots after it does).
* `Seen.told`: a block on the rules is shown to every producer on the rules before it is `delay` slots old.

## The two derivations from the numbers

`long_of_floor`: for `betterChain`, `Rule.long` is `long_range_keeps` with its window found for every fork. Two chains
that are long-range to a reader differ before the cutoff of the epoch before the reader's; a pivot follows the first
slot at which they differ within `k` slots, a measured window begins within a sub-window of the pivot, and it is over
by the reader's clock and inside the slots the fork draws as the run does: `Fits.critical`, which for `ssqParams` is
202,342 slots in a third of an epoch of 344,064. `close_of_pivots`: `Rule.close` is common prefix `k + delay` slots
deep, which reaches that cutoff from a block less than `delay` slots old, with `Lock.shortRange_of_same_start`; where
the pivots begin after the cutoff, the reader is a third of an epoch past `base` and so past the first pivot
(`Fits.settled`, `FitsShown.soon`).

`long_of_fork`: for `betterWith`, `Rule.long` is `fork_shown_keeps` with the certificate's window. The record of a
boundary is of the chain's blocks before it (`recAt_tip`), so a certificate that checks shows the fork in the sub-window
of the first slot at which the chains differ; the window it compares begins `settleSubWindows` later, after the pivot,
and ends with the third of an epoch (`FitsShown`: for `ssqParams` the fork's sub-window, five passed over and fifteen
compared are that third exactly). A fork between `base` and the first pivot has its window after that pivot when the
pivots begin soon after `base` (`FitsShown.settle`). A certificate that does not check prefers nothing, and no second
one turns a verdict (`betterWith_asymm`).
-/

namespace PanZk.Zkvm.Samasika

open PanZk.Zkvm.SolanaSquared.Book (Dg Comp Asked Broken)

set_option autoImplicit false

/-! ## Chains newest first, and their summaries -/

theorem inSpan_mono {β : Type} (slot : β → Nat) (l : List β) {a b a' b' : Nat} (h₁ : a' ≤ a) (h₂ : b ≤ b') :
    inSpan slot a b l ≤ inSpan slot a' b' l := by
  refine List.countP_mono_left fun x _ hx => ?_
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hx ⊢
  omega

theorem inSpan_append {β : Type} (slot : β → Nat) (a b : Nat) (l l' : List β) :
    inSpan slot a b (l ++ l') = inSpan slot a b l + inSpan slot a b l' := List.countP_append ..

theorem inSpan_none {β : Type} (slot : β → Nat) {a b : Nat} {l : List β} (h : ∀ x ∈ l, slot x < a ∨ b ≤ slot x) :
    inSpan slot a b l = 0 :=
  List.countP_eq_zero.mpr fun x hx => by
    have := h x hx
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    omega

theorem blocksIn_reverse (a b : Nat) (l : List Block) : blocksIn (l.reverse.map Block.slot) a b = inSpan Block.slot a b l := by
  unfold blocksIn inSpan
  rw [List.countP_map, List.countP_reverse]
  rfl

section
variable {β : Type} {slot : β → Nat} {W : Wins} {delay upto : Nat} {T : Tree slot W delay upto}

/-- Blocks off the rules are in slots won off the rules. -/
theorem Tree.off_after {s : Nat} : ∀ {u : List β}, T.chain u → (∀ l, l <:+ u → s < label slot l → T.ruled l = false) →
    ∀ x ∈ u, s < slot x → W.off (slot x) = true
  | b :: l, cu, h, x, hx, lt => by
    rcases List.mem_cons.mp hx with e | hx
    · subst e; exact T.off_rules cu (h _ (List.suffix_refl _) lt)
    · exact Tree.off_after (T.tail cu) (fun l' su => h l' (List.IsSuffix.trans su (List.suffix_cons b l))) x hx lt

/-- **Lemma 3: a window of a viable chain.** With a pivot in every `k` slots, a viable chain has in the slots `[a, b)`
a block for every isolated slot won on the rules in `[a + k + delay, b - k - delay)`. -/
theorem Tree.dense {k start now a b : Nat} {t : List β} (ps : Pivots W delay k start upto) (v : T.Viable now t)
    (hu : now ≤ upto) (ha : start ≤ a) (hb : b ≤ now) (wide : a + k + k + delay ≤ b) :
    slotsIn (isolated delay W.hon) (a + k + delay) (b - k - delay) ≤ inSpan slot a b t := by
  obtain ⟨s₁, l₁, u₁, p₁⟩ := ps a ha (by omega)
  obtain ⟨s₂, l₂, u₂, p₂⟩ := ps (b - k - delay) (by omega) (by omega)
  have g := T.growth p₁ p₂ (by omega) v (by omega) hu
  have m1 := slotsIn_anti (isolated delay W.hon) (show s₁ + delay ≤ a + k + delay by omega) (b - k - delay)
  have m2 := slotsIn_mono (isolated delay W.hon) (s₁ + delay) (show b - k - delay ≤ s₂ + 1 by omega)
  have m3 := inSpan_mono slot t (show a ≤ s₁ + 1 by omega) (show s₂ + 1 ≤ b by omega)
  omega

end

section
variable {p : Params} {mix : Dg → Dg → Dg} {name : List Block → Dg} {seed stakes : Dg}

/-- The tip of a chain given newest block first. -/
def tipR (p : Params) (mix : Dg → Dg → Dg) (name : List Block → Dg) (seed stakes : Dg) (l : List Block) : Tip :=
  tipOf p mix name seed stakes l.reverse

/-- A chain's density is at most its blocks in any window that is measured and over. -/
theorem density_le_span {l : List Block} {now w : Nat} (asc : Ascending 0 l.reverse)
    (last : (tipR p mix name seed stakes l).summary.globalSlot ≤ now) (measured : p.graceSubWindows ≤ w)
    (over : w + windowLen ≤ p.subWindow now) (pos : 0 < w) :
    densityAt p (tipR p mix name seed stakes l).summary now ≤
      inSpan Block.slot (w * p.subWindowSlots) (w * p.subWindowSlots + p.fullDensity) l := by
  have sws := p.subWindowSlots_pos
  have : 0 < w * p.subWindowSlots := Nat.mul_pos pos sws
  unfold tipR tipOf at last ⊢
  rw [densityAt_eq_historical p mix seed stakes (name []) l.reverse asc last]
  refine Nat.le_trans (historicalMin_le measured over) ?_
  rw [windowCount_interval, List.countP_cons, ite_eq_right (by simp only [Bool.and_eq_true, decide_eq_true_eq]; omega),
    ← blocksIn_reverse]
  exact Nat.le_refl _

/-- A chain's density is at least the fewest blocks it has in a window that is measured and over. -/
theorem le_density {l : List Block} {now floor : Nat} (asc : Ascending 0 l.reverse)
    (last : (tipR p mix name seed stakes l).summary.globalSlot ≤ now)
    (some_ : p.graceSubWindows + windowLen ≤ p.subWindow now)
    (all : ∀ w, p.graceSubWindows ≤ w → w + windowLen ≤ p.subWindow now →
      floor ≤ inSpan Block.slot (w * p.subWindowSlots) (w * p.subWindowSlots + p.fullDensity) l) :
    floor ≤ densityAt p (tipR p mix name seed stakes l).summary now := by
  unfold tipR tipOf at last ⊢
  rw [densityAt_eq_historical p mix seed stakes (name []) l.reverse asc last]
  obtain ⟨w, h1, h2, e⟩ := historicalMin_attained p (ascending_pairwise asc) some_
  rw [e, windowCount_interval, List.countP_cons]
  have := all w h1 h2
  rw [← blocksIn_reverse] at this
  exact Nat.le_trans this (Nat.le_add_right _ _)

variable {W : Wins} {delay upto : Nat} {T : Tree Block.slot W delay upto}

/-- **A long-range fork does not beat a viable chain, by the summaries.** `t` is viable. The other chain is `u₀` and
then `ext`: `u₀` is drawn as the run is, `ext` are its blocks from slot `lim` on, of which nothing is asked. The two
differ in the blocks up to a pivot `s`. Some window that is measured and over begins after the pivot and ends by `lim`,
and the slots won off the rules in it are fewer than `floor`; every such window has `floor` isolated slots won on the
rules, `k + delay` slots from its ends. Then the fork's least window density is below the viable chain's, whatever
`ext` is: Lemmas 3, 4 and 5 of the paper. -/
theorem long_range_density {k start now s w floor lim : Nat} {t u₀ ext : List Block} (ps : Pivots W delay k start upto)
    (v : T.Viable now t) (hu : now ≤ upto) (at_ : Ascending 0 t.reverse) (au : Ascending 0 (ext ++ u₀).reverse)
    (lt : (tipR p mix name seed stakes t).summary.globalSlot ≤ now)
    (lu : (tipR p mix name seed stakes (ext ++ u₀)).summary.globalSlot ≤ now)
    (cu : T.chain u₀) (far : ∀ x ∈ ext, lim ≤ x.slot) (pv : Pivot W delay s) (hs : s + delay ≤ now)
    (parted : u₀.filter (fun x => decide (x.slot ≤ s)) ≠ t.filter (fun x => decide (x.slot ≤ s)))
    (measured : p.graceSubWindows ≤ w) (over : w + windowLen ≤ p.subWindow now) (after : s < w * p.subWindowSlots)
    (inside : w * p.subWindowSlots + p.fullDensity ≤ lim)
    (sparse : slotsIn W.off (w * p.subWindowSlots) (w * p.subWindowSlots + p.fullDensity) < floor)
    (dense : ∀ w', p.graceSubWindows ≤ w' → w' + windowLen ≤ p.subWindow now →
      floor ≤ slotsIn (isolated delay W.hon) (w' * p.subWindowSlots + k + delay)
        (w' * p.subWindowSlots + p.fullDensity - k - delay))
    (room : start ≤ p.graceSubWindows * p.subWindowSlots) (wide : k + k + delay ≤ p.fullDensity) :
    densityAt p (tipR p mix name seed stakes (ext ++ u₀)).summary now <
      densityAt p (tipR p mix name seed stakes t).summary now := by
  have sws := p.subWindowSlots_pos
  have wpos : 0 < w := Nat.pos_of_ne_zero fun e => by rw [e, Nat.zero_mul] at after; omega
  have upper := density_le_span (mix := mix) (name := name) (seed := seed) (stakes := stakes) au lu measured over wpos
  have none : inSpan Block.slot (w * p.subWindowSlots) (w * p.subWindowSlots + p.fullDensity) ext = 0 := by
    refine List.countP_eq_zero.mpr fun x hx => ?_
    have := far x hx
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    omega
  have split : inSpan Block.slot (w * p.subWindowSlots) (w * p.subWindowSlots + p.fullDensity) (ext ++ u₀) =
      inSpan Block.slot (w * p.subWindowSlots) (w * p.subWindowSlots + p.fullDensity) u₀ := by
    unfold inSpan at none ⊢
    rw [List.countP_append, none, Nat.zero_add]
  have few := T.fork_sparse (a := w * p.subWindowSlots) (b := w * p.subWindowSlots + p.fullDensity) pv v hs hu cu parted
    after
  have lower := le_density (mix := mix) (name := name) (seed := seed) (stakes := stakes) (floor := floor) at_ lt
    (by omega) fun w' h1 h2 => by
      have e : w' * p.subWindowSlots + p.fullDensity = (w' + windowLen) * p.subWindowSlots := by
        rw [Params.fullDensity, Nat.add_mul]
      have b1 : (w' + windowLen) * p.subWindowSlots ≤ now :=
        Nat.le_trans (Nat.mul_le_mul_right _ h2) (Nat.div_mul_le_self now p.subWindowSlots)
      have a1 : p.graceSubWindows * p.subWindowSlots ≤ w' * p.subWindowSlots := Nat.mul_le_mul_right _ h1
      have d := T.dense (a := w' * p.subWindowSlots) (b := w' * p.subWindowSlots + p.fullDensity) ps v hu (by omega)
        (by omega) (by omega)
      exact Nat.le_trans (dense w' h1 h2) d
  rw [split] at upper
  omega

/-- **The rule from the summaries keeps the viable chain**: a long-range fork is not better. -/
theorem long_range_keeps {k start now s w floor lim : Nat} {t u₀ ext : List Block} (ps : Pivots W delay k start upto)
    (v : T.Viable now t) (hu : now ≤ upto) (at_ : Ascending 0 t.reverse) (au : Ascending 0 (ext ++ u₀).reverse)
    (lt : (tipR p mix name seed stakes t).summary.globalSlot ≤ now)
    (lu : (tipR p mix name seed stakes (ext ++ u₀)).summary.globalSlot ≤ now)
    (cu : T.chain u₀) (far : ∀ x ∈ ext, lim ≤ x.slot) (pv : Pivot W delay s) (hs : s + delay ≤ now)
    (parted : u₀.filter (fun x => decide (x.slot ≤ s)) ≠ t.filter (fun x => decide (x.slot ≤ s)))
    (measured : p.graceSubWindows ≤ w) (over : w + windowLen ≤ p.subWindow now) (after : s < w * p.subWindowSlots)
    (inside : w * p.subWindowSlots + p.fullDensity ≤ lim)
    (sparse : slotsIn W.off (w * p.subWindowSlots) (w * p.subWindowSlots + p.fullDensity) < floor)
    (dense : ∀ w', p.graceSubWindows ≤ w' → w' + windowLen ≤ p.subWindow now →
      floor ≤ slotsIn (isolated delay W.hon) (w' * p.subWindowSlots + k + delay)
        (w' * p.subWindowSlots + p.fullDensity - k - delay))
    (room : start ≤ p.graceSubWindows * p.subWindowSlots) (wide : k + k + delay ≤ p.fullDensity)
    (long : shortRange p now (tipR p mix name seed stakes t) (tipR p mix name seed stakes (ext ++ u₀)) = false) :
    betterChain p now (tipR p mix name seed stakes t) (tipR p mix name seed stakes (ext ++ u₀)) = true ∧
      selectChain p now (tipR p mix name seed stakes t) (tipR p mix name seed stakes (ext ++ u₀)) =
        tipR p mix name seed stakes t := by
  have d := long_range_density (mix := mix) (name := name) (seed := seed) (stakes := stakes) ps v hu at_ au lt lu cu far
    pv hs parted measured over after inside sparse dense room wide
  have b := (better_long long).mpr (.of_density d)
  refine ⟨b, ?_⟩
  unfold selectChain
  rw [betterChain_asymm b]
  rfl

end

/-- **In its short range our rule goes by length**: what `Rule.short` asks. -/
theorem short_range_by_length {p : Params} {now : Nat} {a b : Tip} (h : shortRange p now a b = true) :
    (betterChain p now a b = true → b.summary.chainLength ≤ a.summary.chainLength) ∧
      (betterChain p now a b = false → a.summary.chainLength ≤ b.summary.chainLength) := by
  refine ⟨fun g => Nat.le_of_not_lt fun lt => ?_, fun g => Nat.le_of_not_lt fun lt => ?_⟩
  · have := tieRank_of_longer lt
    have := (better_short h).mp g
    omega
  · have := (better_short h).mpr (tieRank_of_longer lt)
    rw [g] at this; exact absurd this (by decide)

/-! ## The rule with the fork shown -/

section
variable {p : Params} {H : Comp} {Q : Asked} {seed stakes hash : Dg} {W : Wins} {delay upto : Nat}
  {T : Tree Block.slot W delay upto}

/-- **The rule with the fork shown keeps the viable chain.** The chains of the tree are the blocks above `base`, which
every chain has: the genesis block alone, or the chain of a certified block. The certificate's window begins after a
pivot up to which the two chains differ and after the blocks of `base`, and ends within the fork's blocks that are
drawn as the run is. Then one inequality between counts of slots won in that window is enough: the fork has in it
only blocks off the rules, by Lemma 4, and the viable chain a block for every isolated slot won on the rules, by
Lemma 3 (`ForkCert.better_long_iff` is the count the rule makes). -/
theorem fork_shown_keeps (nb : ¬ Broken H Q) {k start now s lim : Nat} {t u₀ ext base : List Block} {a b : Tip}
    {c : ForkCert} (pvs : Pivots W delay k start upto) (v : T.Viable now t) (hu : now ≤ upto)
    (fa : Follows p H Q seed stakes hash (t ++ base).reverse a)
    (fb : Follows p H Q seed stakes hash (ext ++ u₀ ++ base).reverse b)
    (q : c.Hashed H Q) (ok : c.check H a b = true) (long : shortRange p now a b = false)
    (cu : T.chain u₀) (far : ∀ x ∈ ext, lim ≤ x.slot) (old : ∀ x ∈ base, x.slot < c.windowStart p a b)
    (pv : Pivot W delay s) (hs : s + delay ≤ now)
    (parted : u₀.filter (fun x => decide (x.slot ≤ s)) ≠ t.filter (fun x => decide (x.slot ≤ s)))
    (after : s < c.windowStart p a b) (inside : c.windowEnd p a b ≤ lim) (over : c.windowEnd p a b ≤ now)
    (room : start ≤ c.windowStart p a b) (wide : c.windowStart p a b + k + k + delay ≤ c.windowEnd p a b)
    (margin : slotsIn W.off (c.windowStart p a b) (c.windowEnd p a b) <
      slotsIn (isolated delay W.hon) (c.windowStart p a b + k + delay) (c.windowEnd p a b - k - delay)) :
    betterWith p H now a b c = true := by
  rw [better_long_iff nb fa fb q ok long, blocksIn_reverse, blocksIn_reverse]
  refine Or.inl ?_
  have e0 : inSpan Block.slot (c.windowStart p a b) (c.windowEnd p a b) ext = 0 :=
    inSpan_none Block.slot fun x hx => .inr (Nat.le_trans inside (far x hx))
  have b0 : inSpan Block.slot (c.windowStart p a b) (c.windowEnd p a b) base = 0 :=
    inSpan_none Block.slot fun x hx => .inl (old x hx)
  have few := T.fork_sparse (a := c.windowStart p a b) (b := c.windowEnd p a b) pv v hs hu cu parted after
  have d := T.dense pvs v hu room over wide
  simp only [inSpan_append]
  omega

end

/-! ## A run with the rule

A party on the rules is shown chains, in the order of its clock, and takes one when its rule finds it better than what
it holds; a producer on the rules builds on what it holds. `heard`, which `Tree` assumes, is then a consequence of what
the rule does (`Rule`), by induction over the slots: up to each slot the run is a `Tree`, so the rule's long-range
comparisons keep viable chains there, so the blocks of the next slot are built on viable chains. This is the
induction of the paper's proof of Theorem 2, over the slots at which a party meets a long-range fork. -/

section run
variable {β : Type} (slot : β → Nat)

/-- The chain a party holds after it was shown the chains `evs` in order, each at a clock slot. -/
def tipAfter (better : Nat → List β → List β → Bool) (evs : List (Nat × List β)) : List β :=
  evs.foldl (fun cur e => if better e.1 e.2 cur then e.2 else cur) []

/-- What a producer on the rules was shown before slot `n`: chains of no later block than its clock, in the order of
its clock, and every block on the rules, before that block was `delay` slots old. -/
structure Seen (ruled : List β → Bool) (shown : List β → Prop) (delay n : Nat) (evs : List (Nat × List β)) : Prop where
  early : ∀ e ∈ evs, e.1 < n ∧ shown e.2 ∧ label slot e.2 ≤ e.1
  order : evs.Pairwise fun e e' => e.1 ≤ e'.1
  told : ∀ g, ruled g = true → label slot g + delay ≤ n → ∃ e ∈ evs, e.2 = g ∧ e.1 < label slot g + delay

/-- A run: the chains made, as in `Tree`, and in place of `heard` how a producer on the rules comes by the chain it
builds on. `shown` are the chains anybody is shown: those of the run, and forks that are drawn otherwise. -/
structure Run (W : Wins) (delay upto : Nat) (better : Nat → List β → List β → Bool) where
  chain : List β → Prop
  ruled : List β → Bool
  shown : List β → Prop
  delay_pos : 0 < delay
  root : chain []
  tail : ∀ {b : β} {l : List β}, chain (b :: l) → chain l
  later : ∀ {b : β} {l : List β}, chain (b :: l) → label slot l < slot b
  ruled_chain : ∀ {l : List β}, ruled l = true → chain l
  ruled_nil : ruled [] = false
  ruled_before : ∀ {l : List β}, ruled l = true → label slot l < upto
  on_rules : ∀ {l : List β}, ruled l = true → W.hon (label slot l) = true
  off_rules : ∀ {b : β} {l : List β}, chain (b :: l) → ruled (b :: l) = false → W.off (slot b) = true
  one : ∀ {l l' : List β}, ruled l = true → ruled l' = true → label slot l = label slot l' →
    W.sole (label slot l) = true → l = l'
  made : ∀ t, 0 < t → t < upto → W.hon t = true → ∃ l, ruled l = true ∧ label slot l = t
  built : ∀ {b : β} {l : List β}, ruled (b :: l) = true →
    ∃ evs, Seen slot ruled shown delay (slot b) evs ∧ tipAfter better evs = l

variable {slot} {W : Wins} {delay upto : Nat} {better : Nat → List β → List β → Bool} (R : Run slot W delay upto better)

/-- Up to slot `n`, a block on the rules is longer than every block on the rules `delay` slots older. -/
def Run.HeardTo (n : Nat) : Prop :=
  ∀ {l l' : List β}, R.ruled l = true → R.ruled l' = true → label slot l ≤ n → label slot l' + delay ≤ label slot l →
    l'.length < l.length

/-- The run up to slot `m`, as a tree. -/
def Run.cut (m : Nat) (hm : m < upto) (h : R.HeardTo m) : Tree slot W delay (m + 1) where
  chain l := R.chain l ∧ label slot l ≤ m
  ruled l := R.ruled l && decide (label slot l ≤ m)
  delay_pos := R.delay_pos
  root := ⟨R.root, Nat.zero_le _⟩
  tail c := ⟨R.tail c.1, Nat.le_of_lt (Nat.lt_of_lt_of_le (R.later c.1) c.2)⟩
  later c := R.later c.1
  ruled_chain r := by
    simp only [Bool.and_eq_true, decide_eq_true_eq] at r
    exact ⟨R.ruled_chain r.1, r.2⟩
  ruled_nil := by simp [R.ruled_nil]
  ruled_before r := by
    simp only [Bool.and_eq_true, decide_eq_true_eq] at r
    omega
  on_rules r := by
    simp only [Bool.and_eq_true, decide_eq_true_eq] at r
    exact R.on_rules r.1
  off_rules c r := by
    refine R.off_rules c.1 ?_
    have := c.2
    simpa [this] using r
  one r r' e s := by
    simp only [Bool.and_eq_true, decide_eq_true_eq] at r r'
    exact R.one r.1 r'.1 e s
  made t pos lt hon := by
    obtain ⟨l, r, e⟩ := R.made t pos (by omega) hon
    exact ⟨l, by simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨r, by omega⟩, e⟩
  heard r r' le := by
    simp only [Bool.and_eq_true, decide_eq_true_eq] at r r'
    exact h r.1 r'.1 r.2 le

/-- **What the parties' rule must do**, on a run. `near` is the rule's short range. The rule is asked only at a clock
`n` up to which the run is already a tree (`n ≤ m`), about a chain `l` that is viable then.

* `short`: between chains that are near, the rule goes by length.
* `long`: against a viable chain, a chain that is not near is not better. For our rule this is `long_range_keeps`, with
  the counts it asks (`long_of_floor`).
* `close`: a block on the rules is near every viable chain while it is less than `delay` slots old. For our rule this
  is common prefix at the cutoff of the epoch before (`close_of_pivots`).
* `alike`: a chain that is near a viable chain is of the run, that is, drawn as it is (`alike_of_seeded`). -/
structure Rule (near : Nat → List β → List β → Prop) : Prop where
  short : ∀ {n : Nat} {c l : List β}, near n c l →
    (better n c l = true → l.length ≤ c.length) ∧ (better n c l = false → c.length ≤ l.length)
  long : ∀ {m : Nat} (hm : m < upto) (h : R.HeardTo m) {n : Nat} {l c : List β}, (R.cut m hm h).Viable n l → R.shown c →
    label slot c ≤ n → n ≤ m → ¬ near n c l → better n c l = false
  close : ∀ {m : Nat} (hm : m < upto) (h : R.HeardTo m) {n : Nat} {l g : List β}, (R.cut m hm h).Viable n l →
    (R.cut m hm h).ruled g = true → label slot g ≤ n → n ≤ m → n < label slot g + delay → near n g l
  alike : ∀ {m : Nat} (hm : m < upto) (h : R.HeardTo m) {n : Nat} {l c : List β}, (R.cut m hm h).Viable n l → R.shown c →
    label slot c ≤ n → n ≤ m → near n c l → R.chain c

variable {R}

/-- What a producer holds after the chains it was shown is as long as every block on the rules it was shown in time. -/
theorem Run.fold {near : Nat → List β → List β → Prop} (rule : Rule R near) {m : Nat} (hm : m < upto) (h : R.HeardTo m)
    {evs : List (Nat × List β)} (seen : Seen slot R.ruled R.shown delay (m + 1) evs) :
    ∀ (rest done : List (Nat × List β)) (cur : List β), evs = done ++ rest → R.chain cur → label slot cur ≤ m →
      (∀ e ∈ rest, label slot cur ≤ e.1) →
      (∀ e ∈ done, R.ruled e.2 = true → e.1 < label slot e.2 + delay → e.2.length ≤ cur.length) →
      ∀ e ∈ evs, R.ruled e.2 = true → e.1 < label slot e.2 + delay →
        e.2.length ≤ (rest.foldl (fun cur e => if better e.1 e.2 cur then e.2 else cur) cur).length
  | [], done, cur, eq, _, _, _, inv => by
    rw [List.append_nil] at eq
    intro e he
    exact inv e (eq ▸ he)
  | e :: rest, done, cur, eq, cc, lc, lr, inv => by
    have ord : (e :: rest).Pairwise fun e e' => e.1 ≤ e'.1 := by
      have := seen.order
      rw [eq, List.pairwise_append] at this
      exact this.2.1
    obtain ⟨o1, o2⟩ := List.pairwise_cons.mp ord
    obtain ⟨et, es, el⟩ := seen.early e (eq ▸ by simp)
    have viable : (R.cut m hm h).Viable e.1 cur := by
      refine ⟨⟨cc, lc⟩, lr e (by simp), fun l' r' due => ?_⟩
      have r'' : R.ruled l' = true := by
        simp only [Run.cut, Bool.and_eq_true] at r'
        exact r'.1
      obtain ⟨e₁, m₁, rfl, t₁⟩ := seen.told l' r'' (by omega)
      rw [eq] at m₁
      rcases List.mem_append.mp m₁ with d | d
      · exact inv e₁ d r'' t₁
      · rcases List.mem_cons.mp d with d | d
        · subst d; omega
        · have := o1 e₁ d; omega
    show ∀ e' ∈ evs, _ → _ → _ ≤ (rest.foldl _ (if better e.1 e.2 cur then e.2 else cur)).length
    by_cases b : better e.1 e.2 cur = true
    · have nr : near e.1 e.2 cur := Classical.byContradiction fun no => by
        rw [rule.long hm h viable es el (Nat.le_of_lt_succ et) no] at b; exact absurd b (by decide)
      have len := (rule.short nr).1 b
      rw [ite_eq_left b]
      refine Run.fold rule hm h seen rest (done ++ [e]) e.2 (by rw [eq, List.append_assoc]; rfl)
        (rule.alike hm h viable es el (Nat.le_of_lt_succ et) nr)
        (by omega) (fun e' he' => Nat.le_trans el (o1 e' he')) fun e' he' r' t' => ?_
      rcases List.mem_append.mp he' with d | d
      · exact Nat.le_trans (inv e' d r' t') len
      · rw [List.mem_singleton.mp d]; exact Nat.le_refl _
    · rw [ite_eq_right b]
      refine Run.fold rule hm h seen rest (done ++ [e]) cur (by rw [eq, List.append_assoc]; rfl) cc lc
        (fun e' he' => lr e' (by simp [he'])) fun e' he' r' t' => ?_
      rcases List.mem_append.mp he' with d | d
      · exact inv e' d r' t'
      · rw [List.mem_singleton.mp d] at r' t' ⊢
        have r'' : (R.cut m hm h).ruled e.2 = true := by
          simp only [Run.cut, Bool.and_eq_true, decide_eq_true_eq]
          exact ⟨r', by omega⟩
        exact (rule.short (rule.close hm h viable r'' el (Nat.le_of_lt_succ et) t')).2 (Bool.eq_false_iff.mpr b)

/-- **A producer on the rules builds on a chain as long as every block on the rules `delay` slots old**, whatever it
was shown, under the rule. -/
theorem Run.heard {near : Nat → List β → List β → Prop} (rule : Rule R near) : ∀ N, R.HeardTo N := by
  intro N
  induction N using Nat.strongRecOn with
  | ind N ih =>
    intro l l' r r' le due
    have hd := R.delay_pos
    by_cases lt : label slot l < N
    · exact ih (label slot l) lt r r' (Nat.le_refl _) due
    · cases l with
      | nil => rw [R.ruled_nil] at r; exact absurd r (by decide)
      | cons b l₀ =>
        have eN : slot b = N := by have : label slot (b :: l₀) = slot b := rfl; omega
        obtain ⟨evs, seen, tip⟩ := R.built r
        have before := R.ruled_before r
        have hm : N - 1 < upto := by have : label slot (b :: l₀) = slot b := rfl; omega
        have seen' : Seen slot R.ruled R.shown delay (N - 1 + 1) evs := by
          rw [show N - 1 + 1 = slot b by have : label slot (b :: l₀) = slot b := rfl; omega]; exact seen
        have all := Run.fold rule hm (ih (N - 1) (by have : label slot (b :: l₀) = slot b := rfl; omega)) seen' evs [] []
          rfl R.root (Nat.zero_le _) (fun _ _ => Nat.zero_le _) (fun _ he => absurd he List.not_mem_nil)
        obtain ⟨e, he, rfl, te⟩ := seen.told l' r' (by have : label slot (b :: l₀) = slot b := rfl; omega)
        have := all e he r' te
        unfold tipAfter at tip
        rw [tip] at this
        exact Nat.lt_succ_of_le this

/-- **The run is a tree**: every theorem of `Execution` holds of it. -/
def Run.tree {near : Nat → List β → List β → Prop} (rule : Rule R near) : Tree slot W delay upto where
  chain := R.chain
  ruled := R.ruled
  delay_pos := R.delay_pos
  root := R.root
  tail := R.tail
  later := R.later
  ruled_chain := R.ruled_chain
  ruled_nil := R.ruled_nil
  ruled_before := R.ruled_before
  on_rules := R.on_rules
  off_rules := R.off_rules
  one := R.one
  made := R.made
  heard r r' le := Run.heard rule _ r r' (Nat.le_refl _) le

/-- What Theorem 2 says of a run under a rule, with a pivot in every `k` slots from slot `start` on: what a producer
on the rules builds on is viable, and viable chains have common prefix, existential chain quality, chain growth and
chain quality. -/
def Run.Sound {near : Nat → List β → List β → Prop} (rule : Rule R near) (k start : Nat) : Prop :=
  (∀ {b : β} {l : List β}, R.ruled (b :: l) = true → (R.tree rule).Viable (slot b) l) ∧
  (∀ {m n₁ n₂ : Nat} {t₁ t₂ : List β}, (R.tree rule).Viable n₁ t₁ → (R.tree rule).Viable n₂ t₂ → start ≤ m →
    m + k + delay ≤ n₁ → n₁ ≤ n₂ → n₂ ≤ upto →
    t₁.filter (fun x => decide (slot x ≤ m)) = t₂.filter (fun x => decide (slot x ≤ m))) ∧
  (∀ {a now : Nat} {t : List β}, (R.tree rule).Viable now t → start ≤ a → a + k + delay ≤ now → now ≤ upto →
    ∃ P, R.ruled P = true ∧ a ≤ label slot P ∧ label slot P < a + k ∧ P <:+ t) ∧
  (∀ {a b now : Nat} {t : List β}, (R.tree rule).Viable now t → now ≤ upto → start ≤ a → b ≤ now →
    a + k + k + delay ≤ b → slotsIn (isolated delay W.hon) (a + k + delay) (b - k - delay) ≤ inSpan slot a b t) ∧
  (∀ {s₁ s₂ now : Nat} {t : List β}, Pivot W delay s₁ → Pivot W delay s₂ → s₁ < s₂ → (R.tree rule).Viable now t →
    s₂ + delay ≤ now → now ≤ upto →
    slotsIn (isolated delay W.hon) (s₁ + delay) (s₂ + 1) ≤
      (R.tree rule).ruledIn (s₁ + 1) (s₂ + 1) t + slotsIn W.off (s₁ + 1) (s₂ + 1))

/-- **Theorem 2, the counting part.** In a run whose parties follow a rule that goes by length in its short range and
keeps a viable chain against any other (`Rule`), with a pivot in every `k` slots: `Run.Sound`. -/
theorem Run.theorem2 {near : Nat → List β → List β → Prop} (rule : Rule R near) {k start : Nat}
    (ps : Pivots W delay k start upto) : R.Sound rule k start := by
  refine ⟨fun {b l} r => ?_, fun v₁ v₂ am h₁ le u₂ => (R.tree rule).common_prefix_slots ps v₁ v₂ am h₁ le u₂,
    fun {a now t} v sa h u => ?_, fun v hu ha hb wide => (R.tree rule).dense ps v hu ha hb wide,
    fun p₁ p₂ lt v h u => (R.tree rule).quality p₁ p₂ lt v h u⟩
  · have c := R.ruled_chain r
    refine ⟨R.tail c, Nat.le_of_lt (R.later c), fun l' r' due => ?_⟩
    exact Nat.le_of_lt_succ (Run.heard rule _ r r' (Nat.le_refl _) due)
  · have := R.delay_pos
    obtain ⟨s, h1, h2, p⟩ := ps a sa (by omega)
    obtain ⟨P, hP, eP, su⟩ := (R.tree rule).exists_ruled p v (by omega) u
    exact ⟨P, hP, by omega, by omega, su⟩

end run

/-! ## Our rule on a run

The chains are lists of blocks, newest first, and a party compares the tips of two chains by `betterChain`. `Rule` for
it, from the slots won and the numbers of `Params`:

* `Drawn`: what the blocks of a run are. They name their parents, a shown chain's slots rise, no two chains at hand
  have one hash, and `seeded`, the seed rule: the slots of an epoch are drawn with what a chain's blocks before the
  cutoff of the epoch before have gathered (`Lock.seed_of_start`), so a shown chain with a viable chain's blocks up to
  there is, to that epoch's end, a chain of the run.
* `Fits`: what the numbers must leave room for. A third of an epoch holds the gap between pivots, the wait for a
  sub-window and a window (`critical`), and the first pivot with the depth of common prefix (`settled`).
* `Floor`: the count a window asks, one inequality a window.

The chains of a run are the blocks above `base`, and a chain's blocks are `c ++ base`; `base` is empty for a run from
the genesis block.

`long_of_floor` finds the window of `long_range_keeps` for every fork. The two chains differ before the cutoff of the
epoch before the reader's, so some slot `f + 1` is the first at which they differ, a third of an epoch before the
reader's clock or earlier, and after `base`. The fork is drawn as the run is to the end of the last epoch `E` whose seed was gathered by
slot `f`, more than a third of an epoch after `f`. A pivot follows `f` within `k` slots, a measured window begins
within a sub-window of the pivot, and it ends inside both. `close_of_pivots` is common prefix `k + delay` slots deep at
the same cutoff. -/

/-- A pivot in every `k` slots up to `b` is one up to any earlier slot. -/
theorem Pivots.before {W : Wins} {delay k a b b' : Nat} (ps : Pivots W delay k a b) (le : b' ≤ b) :
    Pivots W delay k a b' := fun u h1 h2 => ps u h1 (Nat.le_trans h2 le)

/-- From agreement at slot `a` and none at slot `N`: the last slot of agreement before the first of none. -/
theorem first_differ {P : Nat → Prop} (a : Nat) : ∀ N, a ≤ N → P a → ¬ P N → ∃ f, a ≤ f ∧ f < N ∧ P f ∧ ¬ P (f + 1)
  | 0, le, h0, hn => by
    have e : a = 0 := Nat.le_zero.mp le
    subst e
    exact absurd h0 hn
  | N + 1, le, h0, hn => by
    by_cases e : a = N + 1
    · subst e; exact absurd h0 hn
    · by_cases h : P N
      · exact ⟨N, by omega, Nat.lt_succ_self N, h, hn⟩
      · obtain ⟨f, af, lt, x, y⟩ := first_differ a N (by omega) h0 h
        exact ⟨f, af, Nat.lt_succ_of_lt lt, x, y⟩

theorem filter_filter_narrow (l : List Block) {q r : Block → Bool} (h : ∀ x, r x = true → q x = true) :
    (l.filter q).filter r = l.filter r := by
  rw [List.filter_filter]
  refine List.filter_congr fun x _ => ?_
  cases hr : r x
  · rfl
  · rw [h x hr]; rfl

/-- Chains with the same blocks under a test have the same under a narrower one. -/
theorem filter_narrow {l l' : List Block} {q r : Block → Bool} (h : ∀ x, r x = true → q x = true)
    (e : l.filter q = l'.filter q) : l.filter r = l'.filter r := by
  rw [← filter_filter_narrow l h, ← filter_filter_narrow l' h, e]

/-- A chain newest first: its slots fall, and all are after the genesis block's. -/
def Falling (l : List Block) : Prop := l.Pairwise (fun x y => y.slot < x.slot) ∧ ∀ x ∈ l, 0 < x.slot

theorem falling_of_ascending {l : List Block} (h : Ascending 0 l.reverse) : Falling l := by
  have pw := List.pairwise_cons.mp (ascending_pairwise h)
  exact ⟨List.pairwise_reverse.mp (List.pairwise_map.mp pw.2),
    fun x hx => pw.1 x.slot (List.mem_map.mpr ⟨x, List.mem_reverse.mpr hx, rfl⟩)⟩

theorem ascending_of_falling {l : List Block} (h : Falling l) : Ascending 0 l.reverse := by
  refine ascending_of_pairwise (List.pairwise_cons.mpr ⟨fun t ht => ?_, ?_⟩)
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ht
    exact h.2 x (List.mem_reverse.mp hx)
  · exact List.pairwise_map.mpr (List.pairwise_reverse.mpr h.1)

theorem falling_le_label : ∀ {l : List Block}, Falling l → ∀ x ∈ l, x.slot ≤ label Block.slot l
  | [], _, _, hx => absurd hx List.not_mem_nil
  | b :: l, h, x, hx => by
    rcases List.mem_cons.mp hx with e | hx
    · rw [e]; exact Nat.le_refl _
    · exact Nat.le_of_lt ((List.pairwise_cons.mp h.1).1 x hx)

theorem label_le_of_mem {l : List Block} {N : Nat} (h : ∀ x ∈ l, x.slot ≤ N) : label Block.slot l ≤ N := by
  cases l with
  | nil => exact Nat.zero_le _
  | cons b l => exact h b (by simp)

theorem falling_left {l base : List Block} (h : Falling (l ++ base)) : Falling l :=
  ⟨(List.pairwise_append.mp h.1).1, fun x hx => h.2 x (List.mem_append_left _ hx)⟩

theorem falling_right {l base : List Block} (h : Falling (l ++ base)) : Falling base :=
  ⟨(List.pairwise_append.mp h.1).2.1, fun x hx => h.2 x (List.mem_append_right _ hx)⟩

/-- The blocks above `base` are later than its last. -/
theorem falling_above {l base : List Block} (h : Falling (l ++ base)) : ∀ x ∈ l, label Block.slot base < x.slot := by
  intro x hx
  cases base with
  | nil => exact h.2 x (List.mem_append_left _ hx)
  | cons b bs => exact (List.pairwise_append.mp h.1).2.2 x hx b (List.mem_cons_self ..)

theorem label_whole_le {l base : List Block} {n : Nat} (ll : label Block.slot l ≤ n) (lb : label Block.slot base ≤ n) :
    label Block.slot (l ++ base) ≤ n := by
  cases l with
  | nil => exact lb
  | cons b l => exact ll

/-- A chain newest first is its blocks from a slot on, then its blocks before it. -/
theorem falling_split {l : List Block} (h : l.Pairwise (fun x y => y.slot < x.slot)) (lim : Nat) :
    l = l.filter (fun x => decide (lim ≤ x.slot)) ++ l.filter (fun x => decide (x.slot < lim)) := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    obtain ⟨hx, hl⟩ := List.pairwise_cons.mp h
    by_cases c : lim ≤ x.slot
    · have a1 : (x :: l).filter (fun x => decide (lim ≤ x.slot)) = x :: l.filter (fun x => decide (lim ≤ x.slot)) :=
        List.filter_cons_of_pos (decide_eq_true c)
      have a2 : (x :: l).filter (fun x => decide (x.slot < lim)) = l.filter (fun x => decide (x.slot < lim)) :=
        List.filter_cons_of_neg (by simp only [decide_eq_true_eq]; omega)
      rw [a1, a2, List.cons_append, ← ih hl]
    · have a1 : (x :: l).filter (fun x => decide (lim ≤ x.slot)) = l.filter (fun x => decide (lim ≤ x.slot)) :=
        List.filter_cons_of_neg (by simp only [decide_eq_true_eq]; exact c)
      have a2 : (x :: l).filter (fun x => decide (x.slot < lim)) = x :: l.filter (fun x => decide (x.slot < lim)) :=
        List.filter_cons_of_pos (decide_eq_true (by omega))
      have e1 : l.filter (fun x => decide (lim ≤ x.slot)) = [] :=
        List.filter_eq_nil_iff.mpr fun y hy => by have := hx y hy; simp only [decide_eq_true_eq]; omega
      have e2 : l.filter (fun x => decide (x.slot < lim)) = l :=
        List.filter_eq_self.mpr fun y hy => by have := hx y hy; simp only [decide_eq_true_eq]; omega
      rw [a1, a2, e1, e2, List.nil_append]

/-- A measured window that begins after slot `s`: within a sub-window of it, or the first that is measured. -/
theorem window_after (p : Params) (s : Nat) : ∃ w, p.graceSubWindows ≤ w ∧ s < w * p.subWindowSlots ∧
    (w * p.subWindowSlots ≤ s + p.subWindowSlots ∨ w = p.graceSubWindows) := by
  have sws := p.subWindowSlots_pos
  have a1 : s < (s / p.subWindowSlots + 1) * p.subWindowSlots := by
    rw [Nat.add_mul, Nat.one_mul]; exact Nat.lt_div_mul_add sws
  have a2 : (s / p.subWindowSlots + 1) * p.subWindowSlots ≤ s + p.subWindowSlots := by
    rw [Nat.add_mul, Nat.one_mul]; exact Nat.add_le_add_right (Nat.div_mul_le_self s _) _
  by_cases g : s / p.subWindowSlots + 1 ≤ p.graceSubWindows
  · exact ⟨p.graceSubWindows, Nat.le_refl _, Nat.lt_of_lt_of_le a1 (Nat.mul_le_mul_right _ g), .inr rfl⟩
  · exact ⟨s / p.subWindowSlots + 1, by omega, a1, .inl a2⟩

/-- **What the numbers must leave room for**, with a pivot in every `k` slots from slot `start` on.

* `critical`: the gap between pivots, the wait for a sub-window and a window end within the slots of an epoch that move
  no seed. This is `Theorem2Premises.critical_fits` with the gap `k` for the paper's `s_CG + Δ`.
* `settled`: common prefix `k + delay` slots deep, from the first pivot on, reaches the cutoff from a block less than
  `delay` slots old.
* `grace`: the first measured window ends in the first epoch. -/
structure Fits (p : Params) (delay k start : Nat) : Prop where
  room : start ≤ p.graceSubWindows * p.subWindowSlots
  wide : k + k + delay ≤ p.fullDensity
  critical : start + k + p.subWindowSlots + p.fullDensity ≤ p.quiet
  settled : start + k + 2 * delay ≤ p.quiet
  grace : p.graceSubWindows * p.subWindowSlots + p.fullDensity ≤ p.slotsPerEpoch

theorem Fits.earlier {p : Params} {delay k start start' : Nat} (f : Fits p delay k start) (le : start' ≤ start) :
    Fits p delay k start' :=
  ⟨Nat.le_trans le f.room, f.wide, by have := f.critical; omega, by have := f.settled; omega, f.grace⟩

/-- **The count a window asks.** In every measured window that is over by slot `upto`: fewer than `floor` slots won off
the rules, and at least `floor` isolated slots won on the rules `k + delay` slots from its ends. -/
def Floor (p : Params) (W : Wins) (delay k floor upto : Nat) : Prop :=
  ∀ w, p.graceSubWindows ≤ w → (w + windowLen) * p.subWindowSlots ≤ upto →
    slotsIn W.off (w * p.subWindowSlots) (w * p.subWindowSlots + p.fullDensity) < floor ∧
      floor ≤ slotsIn (isolated delay W.hon) (w * p.subWindowSlots + k + delay)
        (w * p.subWindowSlots + p.fullDensity - k - delay)

section ours
variable {p : Params} {mix : Dg → Dg → Dg} {name : List Block → Dg} {seed stakes : Dg}

/-- Our rule on two chains, newest block first: `betterChain` on their tips. -/
abbrev betterTip (p : Params) (mix : Dg → Dg → Dg) (name : List Block → Dg) (seed stakes : Dg) (n : Nat)
    (c l : List Block) : Bool :=
  betterChain p n (tipR p mix name seed stakes c) (tipR p mix name seed stakes l)

/-- Two chains are a short-range fork to a reader at slot `n`. -/
abbrev nearTip (p : Params) (mix : Dg → Dg → Dg) (name : List Block → Dg) (seed stakes : Dg) (n : Nat)
    (c l : List Block) : Prop :=
  shortRange p n (tipR p mix name seed stakes c) (tipR p mix name seed stakes l) = true

theorem tipR_slot : ∀ l : List Block, (tipR p mix name seed stakes l).summary.globalSlot = label Block.slot l
  | [] => rfl
  | b :: l => by
    show (replay p mix (genesis p seed stakes (name [])) (b :: l).reverse).globalSlot = b.slot
    rw [List.reverse_cons, replay_append]
    rfl

theorem tipR_length (l : List Block) : (tipR p mix name seed stakes l).summary.chainLength = 1 + l.length := by
  show (replay p mix (genesis p seed stakes (name [])) l.reverse).chainLength = 1 + l.length
  rw [replay_length, List.length_reverse]
  rfl

/-- **In its short range our rule goes by the chains' lengths.** -/
theorem short_of_tips {n : Nat} {c l : List Block} (h : nearTip p mix name seed stakes n c l) :
    (betterTip p mix name seed stakes n c l = true → l.length ≤ c.length) ∧
      (betterTip p mix name seed stakes n c l = false → c.length ≤ l.length) := by
  have s := short_range_by_length h
  rw [tipR_length, tipR_length] at s
  exact ⟨fun g => by have := s.1 g; omega, fun g => by have := s.2 g; omega⟩

/-- A chain's blocks before the cutoff a reader at `n` compares by are its blocks before one slot. -/
theorem start_filter (p : Params) (e : Nat) (l : List Block) :
    l.filter (fun x => p.beforeLock e x.slot) =
      l.filter (fun x => decide (x.slot < e * p.slotsPerEpoch + p.seedCutoff - p.slotsPerEpoch)) :=
  List.filter_congr fun x _ => by
    simp only [Params.beforeLock]
    exact decide_eq_decide.mpr ⟨fun h => by omega, fun h => by omega⟩

variable {W : Wins} {delay upto : Nat} {better : Nat → List Block → List Block → Bool}

theorem Run.falling (R : Run Block.slot W delay upto better) : ∀ {l : List Block}, R.chain l → Falling l
  | [], _ => ⟨List.Pairwise.nil, fun _ h => absurd h List.not_mem_nil⟩
  | b :: l, h => by
    have ih := Run.falling R (R.tail h)
    have lt : label Block.slot l < b.slot := R.later h
    refine ⟨List.pairwise_cons.mpr ⟨fun x hx => Nat.lt_of_le_of_lt (falling_le_label ih x hx) lt, ih.1⟩, fun x hx => ?_⟩
    rcases List.mem_cons.mp hx with e | hx
    · rw [e]; exact Nat.lt_of_le_of_lt (Nat.zero_le _) lt
    · exact ih.2 x hx

theorem Run.chain_suffix (R : Run Block.slot W delay upto better) :
    ∀ {l l' : List Block}, R.chain l → l' <:+ l → R.chain l'
  | [], _, h, s => by rw [List.eq_nil_of_suffix_nil s]; exact h
  | _ :: l, _, h, s => by
    rcases List.suffix_cons_iff.mp s with e | s
    · rw [e]; exact h
    · exact Run.chain_suffix R (R.tail h) s

/-- **What the blocks of a run are**, beyond the run's shape, whatever rule its parties follow. The run's chains are
the blocks above `base`, which every chain has: nothing for a run from the genesis block, the chain of a certified
block for a run above it. A chain's blocks are then `c ++ base`.

* `linked`: a block names its parent.
* `sorted`: the slots of a chain rise.
* `names`: no two chains at hand have one hash: a shown chain and a chain of the run whose blocks before some slot
  have one hash have the same blocks before it.
* `seeded`: the seed rule. A shown chain `c` has, before the cutoff of the epoch before `E`, the blocks a viable chain
  has. The slots of `E` and of every epoch before it are then drawn on `c` with what those blocks gathered
  (`seed_of_start`), as the run draws them: the blocks of `c` to the end of epoch `E` are a chain of the run. Of its
  later blocks nothing is said. -/
structure Drawn (p : Params) (name : List Block → Dg) (base : List Block) (R : Run Block.slot W delay upto better) :
    Prop where
  linked : ∀ {c : List Block}, R.chain c ∨ R.shown c → Linked name [] (c ++ base).reverse
  sorted : ∀ {c : List Block}, R.chain c ∨ R.shown c → Ascending 0 (c ++ base).reverse
  names : ∀ {c l : List Block} (B : Nat), R.shown c → R.chain l →
    name ((c ++ base).filter fun x => decide (x.slot < B)).reverse =
      name ((l ++ base).filter fun x => decide (x.slot < B)).reverse →
    (c.filter fun x => decide (x.slot < B)) = l.filter fun x => decide (x.slot < B)
  seeded : ∀ {m : Nat} (hm : m < upto) (h : R.HeardTo m) {n E : Nat} {l c : List Block}, (R.cut m hm h).Viable n l →
    R.shown c → label Block.slot c ≤ n → E ≤ p.epochOf n →
    c.filter (fun x => p.beforeLock E x.slot) = l.filter (fun x => p.beforeLock E x.slot) →
    R.chain (c.filter fun x => decide (x.slot < (E + 1) * p.slotsPerEpoch))

variable {base : List Block} {R : Run Block.slot W delay upto better}

/-- **A run from the genesis block in which only its own chains are shown is `Drawn`**, if its blocks name their
parents and no two of its chains have one hash: `seeded` asks nothing of a run without forks drawn otherwise. -/
theorem Drawn.of_run (linked : ∀ {c : List Block}, R.chain c → Linked name [] c.reverse)
    (only : ∀ {c : List Block}, R.shown c → R.chain c)
    (names : ∀ {c l : List Block} (B : Nat), R.chain c → R.chain l →
      name (c.filter fun x => decide (x.slot < B)).reverse = name (l.filter fun x => decide (x.slot < B)).reverse →
      (c.filter fun x => decide (x.slot < B)) = l.filter fun x => decide (x.slot < B)) :
    Drawn p name [] R where
  linked := fun h => by rw [List.append_nil]; exact linked (h.elim id only)
  sorted := fun h => by rw [List.append_nil]; exact ascending_of_falling (R.falling (h.elim id only))
  names := fun B sc cl e => by rw [List.append_nil, List.append_nil] at e; exact names B (only sc) cl e
  seeded := fun _ _ => fun {_ E _ _} _ sc _ _ _ => by
    have split := falling_split (R.falling (only sc)).1 ((E + 1) * p.slotsPerEpoch)
    exact R.chain_suffix (only sc) ⟨_, split.symm⟩

/-- **A chain near a viable chain is of the run**: with the same blocks before the cutoff of the epoch before the
reader's, every slot up to the reader's clock is drawn as the run draws it. -/
theorem alike_of_seeded (D : Drawn p name base R) {m : Nat} (hm : m < upto) (h : R.HeardTo m) {n : Nat} {l c : List Block}
    (v : (R.cut m hm h).Viable n l) (sc : R.shown c) (lc : label Block.slot c ≤ n)
    (near : nearTip p mix name seed stakes n (c ++ base) (l ++ base)) : R.chain c := by
  cases c with
  | nil => exact R.root
  | cons b c₀ =>
    have Fc := falling_of_ascending (D.sorted (.inr sc))
    have lb : label Block.slot base ≤ n :=
      Nat.le_of_lt (Nat.lt_of_lt_of_le (falling_above Fc b (List.mem_cons_self ..)) lc)
    have same := same_start_of_shortRange (mix := mix) (seed := seed) (stakes := stakes) (D.sorted (.inr sc))
      (D.linked (.inr sc)) (D.sorted (.inl v.1.1)) (D.linked (.inl v.1.1))
      (Nat.le_trans (Nat.le_of_eq (tipR_slot _)) (label_whole_le lc lb))
      (Nat.le_trans (Nat.le_of_eq (tipR_slot _)) (label_whole_le v.2.1 lb))
      (fun e => by
        unfold startOf at e ⊢
        rw [List.filter_reverse, List.filter_reverse, start_filter, start_filter] at e ⊢
        rw [List.filter_append, List.filter_append, D.names _ sc v.1.1 e])
      near
    unfold startOf at same
    rw [List.filter_reverse, List.filter_reverse, List.filter_append, List.filter_append] at same
    have c' := D.seeded hm h v sc lc (Nat.le_refl _) (List.append_cancel_right (List.reverse_inj.mp same))
    have full : ((b :: c₀).filter fun x => decide (x.slot < (p.epochOf n + 1) * p.slotsPerEpoch)) = b :: c₀ :=
      List.filter_eq_self.mpr fun x hx => by
        have := falling_le_label (falling_left Fc) x hx
        have := p.epoch_hi n
        have lc' : b.slot ≤ n := lc
        have lx : label Block.slot (b :: c₀) = b.slot := rfl
        simp only [decide_eq_true_eq]
        rw [Nat.add_mul, Nat.one_mul]
        omega
    rwa [full] at c'

/-- **A block on the rules is near every viable chain while it is less than `delay` slots old.** It was built on a
chain viable at its slot, and two viable chains have the same blocks `k + delay` slots back (`Tree.common_prefix_slots`).
The anchor they are compared by is the cutoff of the epoch before the reader's (`shortRange_of_same_start`). Where the
pivots have begun by then, `settled` reaches it; where they begin later, the reader is a third of an epoch past the
base, and by `soon` past the first pivot, up to which viable chains have the same blocks. -/
theorem close_of_pivots (D : Drawn p name base R) {k start : Nat} (ps : Pivots W delay k start upto)
    (settled : k + 2 * delay ≤ p.quiet) (soon : start + k + 2 * delay ≤ label Block.slot base + p.quiet)
    {m : Nat} (hm : m < upto) (h : R.HeardTo m) {n : Nat} {l g : List Block} (v : (R.cut m hm h).Viable n l)
    (r : (R.cut m hm h).ruled g = true) (seen : label Block.slot g ≤ n) (nm : n ≤ m)
    (young : n < label Block.slot g + delay) : nearTip p mix name seed stakes n (g ++ base) (l ++ base) := by
  have hd := R.delay_pos
  have RR := p.slotsPerEpoch_pos
  have C := p.seedCutoff_le
  have rr : R.ruled g = true ∧ label Block.slot g ≤ m := by
    simpa only [Run.cut, Bool.and_eq_true, decide_eq_true_eq] using r
  have cg := R.ruled_chain rr.1
  cases g with
  | nil => rw [R.ruled_nil] at rr; exact absurd rr.1 (by decide)
  | cons b g₀ =>
    have lb : label Block.slot (b :: g₀) = b.slot := rfl
    rw [lb] at seen young rr
    have Fg := falling_of_ascending (D.sorted (.inl cg))
    have Fl := falling_of_ascending (D.sorted (.inl v.1.1))
    have ag := falling_above Fg
    have al := falling_above Fl
    have bn : label Block.slot base ≤ n := Nat.le_of_lt (Nat.lt_of_lt_of_le (ag b (List.mem_cons_self ..)) seen)
    suffices e : (b :: g₀).filter (fun x => p.beforeLock (p.epochOf n) x.slot) =
        l.filter (fun x => p.beforeLock (p.epochOf n) x.slot) by
      refine shortRange_of_same_start (D.sorted (.inl cg)) (D.linked (.inl cg)) (D.sorted (.inl v.1.1))
        (D.linked (.inl v.1.1)) (Nat.le_trans (Nat.le_of_eq (tipR_slot _)) (label_whole_le seen bn))
        (Nat.le_trans (Nat.le_of_eq (tipR_slot _)) (label_whole_le v.2.1 bn)) ?_
      unfold startOf
      rw [List.filter_reverse, List.filter_reverse, List.filter_append, List.filter_append, e]
    have later : label Block.slot g₀ < b.slot := R.later cg
    have v₀ : (R.cut m hm h).Viable b.slot g₀ := by
      refine ⟨⟨R.tail cg, by omega⟩, Nat.le_of_lt later, fun l' r' due => ?_⟩
      have r'' : R.ruled l' = true ∧ label Block.slot l' ≤ m := by
        simpa only [Run.cut, Bool.and_eq_true, decide_eq_true_eq] using r'
      have := h rr.1 r''.1 (by rw [lb]; exact rr.2) (by rw [lb]; exact due)
      rw [List.length_cons] at this
      omega
    have lo := p.epoch_lo n
    have none : ∀ t : List Block, (∀ x ∈ t, p.beforeLock (p.epochOf n) x.slot = false) →
        t.filter (fun x => p.beforeLock (p.epochOf n) x.slot) = [] := fun t ht =>
      List.filter_eq_nil_iff.mpr fun x hx => by rw [ht x hx]; decide
    by_cases e0 : p.epochOf n = 0
    · have no : ∀ x : Block, p.beforeLock (p.epochOf n) x.slot = false := fun x => by
        simp only [Params.beforeLock, decide_eq_false_iff_not]
        rw [e0, Nat.zero_mul]
        omega
      rw [none _ fun x _ => no x, none _ fun x _ => no x]
    · have big : p.slotsPerEpoch ≤ p.epochOf n * p.slotsPerEpoch :=
        Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero e0)
      unfold Params.quiet at settled soon
      -- the slot the two must have the same blocks up to: the last before the cutoff, or the first of the pivots'
      have at_ : ∀ X, start ≤ X → X + k + delay ≤ b.slot →
          (b :: g₀).filter (fun x => decide (x.slot ≤ X)) = l.filter (fun x => decide (x.slot ≤ X)) := fun X sX Xb => by
        have cp := (R.cut m hm h).common_prefix_slots (ps.before (show m + 1 ≤ upto from hm)) v₀ v (m := X) sX Xb seen
          (Nat.le_succ_of_le nm)
        have drop : (b :: g₀).filter (fun x => decide (x.slot ≤ X)) = g₀.filter (fun x => decide (x.slot ≤ X)) :=
          List.filter_cons_of_neg (by simp only [decide_eq_true_eq]; omega)
        exact drop.trans cp
      by_cases pb : start ≤ p.epochOf n * p.slotsPerEpoch + p.seedCutoff - p.slotsPerEpoch - 1
      · refine filter_narrow (fun x hx => ?_) (at_ _ pb (by omega))
        simp only [Params.beforeLock, decide_eq_true_eq] at hx ⊢
        omega
      · by_cases old : p.epochOf n * p.slotsPerEpoch + p.seedCutoff ≤ label Block.slot base + 1 + p.slotsPerEpoch
        · have no : ∀ x : Block, label Block.slot base < x.slot → p.beforeLock (p.epochOf n) x.slot = false :=
            fun x hx => by
              simp only [Params.beforeLock, decide_eq_false_iff_not]
              omega
          rw [none _ fun x hx => no x (ag x hx), none _ fun x hx => no x (al x hx)]
        · refine filter_narrow (fun x hx => ?_) (at_ start (Nat.le_refl _) (by omega))
          simp only [Params.beforeLock, decide_eq_true_eq] at hx ⊢
          omega

/-- **Where a long-range fork is.** A shown chain `c` that is long-range to a viable chain `l` for a reader at `n`
differs from it before the cutoff of the epoch before the reader's, above `base`, which both have. Then:

* `f` is the last slot up to which the two have the same blocks, a third of an epoch before `n` or earlier, and no
  earlier than the last block of `base`;
* `c` is `ext` on `u₀`, where `u₀` is a chain of the run and `ext` are the blocks of `c` from slot `lim` on, more than
  a third of an epoch after `f` and no earlier than the first epoch's end: `lim` ends the last epoch whose seed was
  gathered by slot `f`;
* `s` is a pivot after `f`, within `k` slots of it or of `start`, and `u₀` differs from `l` up to it. -/
theorem fork_found (D : Drawn p name base R) {k start : Nat} (ps : Pivots W delay k start upto)
    (late : label Block.slot base ≤ start) (hk : start + k ≤ label Block.slot base + p.quiet)
    {m : Nat} (hm : m < upto) (h : R.HeardTo m) {n : Nat} {l c : List Block}
    (v : (R.cut m hm h).Viable n l) (sc : R.shown c) (lc : label Block.slot c ≤ n) (nm : n ≤ m)
    (far : ¬ nearTip p mix name seed stakes n (c ++ base) (l ++ base)) :
    ∃ f lim s, ∃ ext u₀ : List Block, c = ext ++ u₀ ∧ (R.cut m hm h).chain u₀ ∧ (∀ x ∈ ext, lim ≤ x.slot) ∧
      Pivot W delay s ∧ max (f + 1) start ≤ s ∧ s < max (f + 1) start + k ∧
      u₀.filter (fun x => decide (x.slot ≤ s)) ≠ l.filter (fun x => decide (x.slot ≤ s)) ∧
      f + 1 + p.quiet ≤ n ∧ f + 1 + p.quiet < lim ∧ p.slotsPerEpoch ≤ lim ∧ p.slotsPerEpoch ≤ n ∧
      label Block.slot base ≤ f ∧
      c.filter (fun x => decide (x.slot ≤ f)) = l.filter (fun x => decide (x.slot ≤ f)) ∧
      c.filter (fun x => decide (x.slot ≤ f + 1)) ≠ l.filter (fun x => decide (x.slot ≤ f + 1)) := by
  have RR := p.slotsPerEpoch_pos
  have C := p.seedCutoff_le
  have Fc := falling_of_ascending (D.sorted (.inr sc))
  have Fl := falling_of_ascending (D.sorted (.inl v.1.1))
  have ac := falling_above Fc
  have al := falling_above Fl
  -- the reader's clock is past the base: one of the two chains has a block above it
  have bn : label Block.slot base ≤ n := by
    cases c with
    | cons b c₀ => exact Nat.le_of_lt (Nat.lt_of_lt_of_le (ac b (List.mem_cons_self ..)) lc)
    | nil =>
      cases l with
      | cons b l₀ => exact Nat.le_of_lt (Nat.lt_of_lt_of_le (al b (List.mem_cons_self ..)) v.2.1)
      | nil => exact absurd (shortRange_iff.mpr rfl) far
  have tc : (tipR p mix name seed stakes (c ++ base)).summary.globalSlot ≤ n :=
    Nat.le_trans (Nat.le_of_eq (tipR_slot _)) (label_whole_le lc bn)
  have tl : (tipR p mix name seed stakes (l ++ base)).summary.globalSlot ≤ n :=
    Nat.le_trans (Nat.le_of_eq (tipR_slot _)) (label_whole_le v.2.1 bn)
  -- the chains differ before the cutoff of the epoch before the reader's
  have ns : c.filter (fun x => p.beforeLock (p.epochOf n) x.slot) ≠ l.filter (fun x => p.beforeLock (p.epochOf n) x.slot) :=
    fun eq => far (shortRange_of_same_start (D.sorted (.inr sc)) (D.linked (.inr sc)) (D.sorted (.inl v.1.1))
      (D.linked (.inl v.1.1)) tc tl (by
        unfold startOf
        rw [List.filter_reverse, List.filter_reverse, List.filter_append, List.filter_append, eq]))
  have lo := p.epoch_lo n
  have none : ∀ (t : List Block) (X : Nat), (∀ x ∈ t, label Block.slot base < x.slot) → X ≤ label Block.slot base →
      t.filter (fun x => decide (x.slot ≤ X)) = [] := fun t X ht le =>
    List.filter_eq_nil_iff.mpr fun x hx => by have := ht x hx; simp only [decide_eq_true_eq]; omega
  have P0 : c.filter (fun x => decide (x.slot ≤ label Block.slot base)) =
      l.filter (fun x => decide (x.slot ≤ label Block.slot base)) := by
    rw [none c _ ac (Nat.le_refl _), none l _ al (Nat.le_refl _)]
  have PX : ¬ c.filter (fun x => decide (x.slot ≤ p.epochOf n * p.slotsPerEpoch + p.seedCutoff - p.slotsPerEpoch)) =
      l.filter (fun x => decide (x.slot ≤ p.epochOf n * p.slotsPerEpoch + p.seedCutoff - p.slotsPerEpoch)) :=
    fun eq => ns (filter_narrow (fun x hx => by
      simp only [Params.beforeLock, decide_eq_true_eq] at hx ⊢; omega) eq)
  have cX : label Block.slot base ≤ p.epochOf n * p.slotsPerEpoch + p.seedCutoff - p.slotsPerEpoch :=
    Nat.le_of_not_lt fun lt => PX (by rw [none c _ ac (Nat.le_of_lt lt), none l _ al (Nat.le_of_lt lt)])
  -- the last slot `f` up to which they have the same blocks
  obtain ⟨f, af, fX, Pf, Pf1⟩ := first_differ
    (P := fun f => c.filter (fun x => decide (x.slot ≤ f)) = l.filter (fun x => decide (x.slot ≤ f)))
    (label Block.slot base) _ cX P0 PX
  have e1 : 0 < p.epochOf n := Nat.pos_of_ne_zero fun z => by rw [z, Nat.zero_mul] at fX; omega
  have big : p.slotsPerEpoch ≤ p.epochOf n * p.slotsPerEpoch := Nat.le_mul_of_pos_left _ e1
  unfold Params.quiet at hk ⊢
  -- the last epoch whose seed was gathered by slot `f`
  have E1 := Nat.div_mul_le_self (f + 1 + p.slotsPerEpoch - p.seedCutoff) p.slotsPerEpoch
  have E2 : f + 1 + p.slotsPerEpoch - p.seedCutoff <
      (f + 1 + p.slotsPerEpoch - p.seedCutoff) / p.slotsPerEpoch * p.slotsPerEpoch + p.slotsPerEpoch :=
    Nat.lt_div_mul_add RR
  have agree : c.filter (fun x => p.beforeLock ((f + 1 + p.slotsPerEpoch - p.seedCutoff) / p.slotsPerEpoch) x.slot) =
      l.filter (fun x => p.beforeLock ((f + 1 + p.slotsPerEpoch - p.seedCutoff) / p.slotsPerEpoch) x.slot) :=
    filter_narrow (fun x hx => by simp only [Params.beforeLock, decide_eq_true_eq] at hx ⊢; omega) Pf
  have Ee : (f + 1 + p.slotsPerEpoch - p.seedCutoff) / p.slotsPerEpoch ≤ p.epochOf n :=
    Nat.le_of_mul_le_mul_right (show _ * p.slotsPerEpoch ≤ p.epochOf n * p.slotsPerEpoch by omega) RR
  have cu := D.seeded hm h v sc lc Ee agree
  rw [Nat.add_mul, Nat.one_mul] at cu
  have E0 : p.slotsPerEpoch ≤ (f + 1 + p.slotsPerEpoch - p.seedCutoff) / p.slotsPerEpoch * p.slotsPerEpoch +
      p.slotsPerEpoch := Nat.le_add_left _ _
  generalize (f + 1 + p.slotsPerEpoch - p.seedCutoff) / p.slotsPerEpoch * p.slotsPerEpoch + p.slotsPerEpoch = lim
    at cu E2 E0
  -- a pivot after `f`
  obtain ⟨s, s1, s2, pv⟩ := ps.before (show m + 1 ≤ upto from hm) (max (f + 1) start) (Nat.le_max_right _ _) (by omega)
  have eu : (c.filter fun x => decide (x.slot < lim)).filter (fun x => decide (x.slot ≤ s)) =
      c.filter (fun x => decide (x.slot ≤ s)) :=
    filter_filter_narrow c fun x hx => by simp only [decide_eq_true_eq] at hx ⊢; omega
  exact ⟨f, lim, s, c.filter (fun x => decide (lim ≤ x.slot)), c.filter (fun x => decide (x.slot < lim)),
    falling_split (falling_left Fc).1 lim,
    ⟨cu, label_le_of_mem fun x hx => by
      have := falling_le_label (falling_left Fc) x (List.mem_filter.mp hx).1; omega⟩,
    fun x hx => of_decide_eq_true (List.mem_filter.mp hx).2, pv, s1, s2,
    fun eq => Pf1 (filter_narrow (fun x hx => by simp only [decide_eq_true_eq] at hx ⊢; omega) (eu.symm.trans eq)),
    by omega, by omega, E0, by omega, af, Pf, Pf1⟩

/-- **Against a viable chain a long-range fork is not better, by the rule from the summaries**, in a run from the
genesis block. The window of `long_range_keeps` is found for every fork from `Fits`, and its counts are `Floor`'s.
The least density is over a chain's whole history, so above a certified block this rule is not `long_of_fork`'s
equal: two chains above it have every earlier window in common, and a weak one there is the least of both. -/
theorem long_of_floor (D : Drawn p name [] R) {k start floor : Nat} (ps : Pivots W delay k start upto)
    (fit : Fits p delay k start) (fl : Floor p W delay k floor upto) {m : Nat} (hm : m < upto) (h : R.HeardTo m)
    {n : Nat} {l c : List Block} (v : (R.cut m hm h).Viable n l) (sc : R.shown c) (lc : label Block.slot c ≤ n)
    (nm : n ≤ m) (far : ¬ nearTip p mix name seed stakes n c l) : betterTip p mix name seed stakes n c l = false := by
  have hd := R.delay_pos
  have sws := p.subWindowSlots_pos
  have crit := fit.critical
  have sett := fit.settled
  have wide := fit.wide
  have grace := fit.grace
  obtain ⟨f, lim, s, ext, u₀, rfl, cu, hext, pv, s1, s2, parted, fn, fl', lR, nR, -, -, -⟩ :=
    fork_found (mix := mix) (seed := seed) (stakes := stakes) D ps (Nat.zero_le _)
      (by show start + k ≤ 0 + p.quiet; omega) hm h v sc lc nm (by simpa only [List.append_nil] using far)
  have ac : Ascending 0 (ext ++ u₀).reverse := by simpa only [List.append_nil] using D.sorted (.inr sc)
  have tc : (tipR p mix name seed stakes (ext ++ u₀)).summary.globalSlot ≤ n :=
    Nat.le_trans (Nat.le_of_eq (tipR_slot _)) lc
  have tl : (tipR p mix name seed stakes l).summary.globalSlot ≤ n := Nat.le_trans (Nat.le_of_eq (tipR_slot l)) v.2.1
  -- a measured window after the pivot
  obtain ⟨w, w1, w2, w3⟩ := window_after p s
  have fd : (w + windowLen) * p.subWindowSlots = w * p.subWindowSlots + p.fullDensity := by
    rw [Params.fullDensity, Nat.add_mul]
  have wend : w * p.subWindowSlots + p.fullDensity ≤ n ∧ w * p.subWindowSlots + p.fullDensity ≤ lim := by
    rcases w3 with w3 | w3
    · omega
    · rw [w3]; omega
  have over : w + windowLen ≤ p.subWindow n := (Nat.le_div_iff_mul_le sws).mpr (by rw [fd]; exact wend.1)
  exact betterChain_asymm (long_range_keeps (T := R.cut m hm h) (floor := floor) (lim := lim) (w := w) (s := s)
    (ps.before (show m + 1 ≤ upto from hm)) v (Nat.le_succ_of_le nm) (ascending_of_falling (R.falling v.1.1)) ac tl tc
    cu hext pv (by omega) parted w1 over w2 wend.2 (fl w w1 (by rw [fd]; omega)).1
    (fun w' h1 h2 => (fl w' h1 (Nat.le_trans (Nat.le_trans (Nat.mul_le_mul_right _ h2)
      (Nat.div_mul_le_self n p.subWindowSlots)) (by omega))).2)
    fit.room wide (by rw [shortRange_symm]; exact Bool.eq_false_iff.mpr far)).1

/-- **Our rule is a rule of the run**: `Rule` for `betterChain` on tips, from the blocks of the run, a pivot in every
`k` slots, the floor of every window and the room the numbers leave. -/
theorem Run.rule_ours {R : Run Block.slot W delay upto (betterTip p mix name seed stakes)} (D : Drawn p name [] R)
    {k start floor : Nat} (ps : Pivots W delay k start upto) (fit : Fits p delay k start)
    (fl : Floor p W delay k floor upto) : Rule R (nearTip p mix name seed stakes) where
  short := short_of_tips
  long hm h := fun v sc lc nm far => long_of_floor D ps fit fl hm h v sc lc nm far
  close hm h := fun v r seen nm young => by
    simpa only [List.append_nil] using close_of_pivots (mix := mix) (seed := seed) (stakes := stakes) D ps
      (by have := fit.settled; omega) (by show start + k + 2 * delay ≤ 0 + p.quiet; have := fit.settled; omega)
      hm h v r seen nm young
  alike hm h := fun v sc lc _ near =>
    alike_of_seeded (mix := mix) (seed := seed) (stakes := stakes) D hm h v sc lc
      (by simpa only [List.append_nil] using near)

/-- **Theorem 2 for the rule we run, the counting part.** Parties compare the tips of the chains they are shown by
`betterChain`. With a pivot in every `k` slots, the floor in every window and numbers that fit, the run is `Sound`.
No property of the rule is assumed. -/
theorem Run.theorem2_ours {R : Run Block.slot W delay upto (betterTip p mix name seed stakes)} (D : Drawn p name [] R)
    {k start floor : Nat} (ps : Pivots W delay k start upto) (fit : Fits p delay k start)
    (fl : Floor p W delay k floor upto) : R.Sound (R.rule_ours D ps fit fl) k start :=
  Run.theorem2 (R.rule_ours D ps fit fl) ps

end ours

/-! ## The rule with the fork shown, on a run

A party that is shown a chain is given a certificate with it, by whoever shows it, and compares the two tips by
`betterWith`. In the short range that is `betterChain`, so `Rule.short`, `close` and `alike` are as before. In the long
range the certificate's window is placed by the boundary records, and what they say of the blocks is `recAt_tip`: the
record at a boundary is the name, the length and the last slot of the chain's blocks before it. So the fork the
certificate shows is the sub-window of the first slot at which the two chains differ (`long_of_fork`), its window
begins `settleSubWindows` later, after a pivot, and ends within a third of an epoch of the fork: `FitsShown`. -/

/-- What a chain's blocks record at a boundary. -/
def markOf (name : List Block → Dg) (pre : List Block) : Record :=
  ⟨name pre, pre.length + 1, (pre.getLast?.map Block.slot).getD 0⟩

theorem markOf_snoc (name : List Block → Dg) (pre : List Block) (b : Block) :
    (markOf name (pre ++ [b])).slot = b.slot ∧ (markOf name (pre ++ [b])).length = (markOf name pre).length + 1 := by
  simp [markOf]

/-- **The record at a boundary is of the chain's blocks before it.** A chain `pre` continued by `bs`, whose blocks name
their parents and whose tip's hash is the chain's name: the last record at or before boundary `j` is `markOf` of the
blocks in the sub-windows up to `j`. -/
theorem recAt_marks (p : Params) (name : List Block → Dg) : ∀ (bs pre : List Block) (j : Nat), Linked name pre bs →
    Ascending (markOf name pre).slot bs → p.subWindow (markOf name pre).slot ≤ j →
    recAt p (marksFrom p (name (pre ++ bs)) (markOf name pre).length (markOf name pre).slot bs) j =
      some (markOf name (pre ++ bs.filter fun b => decide (p.subWindow b.slot ≤ j)))
  | [], pre, j, _, _, hj => by
    have : (marksFrom p (name (pre ++ [])) (markOf name pre).length (markOf name pre).slot []).filter
        (fun r => decide (p.subWindow r.slot ≤ j)) = [⟨name (pre ++ []), (markOf name pre).length, (markOf name pre).slot⟩] :=
      List.filter_cons_of_pos (decide_eq_true hj)
    unfold recAt
    rw [this, List.filter_nil, List.append_nil]
    rfl
  | b :: bs, pre, j, lk, asc, hj => by
    obtain ⟨e1, e2⟩ := markOf_snoc name pre b
    have ih := recAt_marks p name bs (pre ++ [b]) j lk.2 (by rw [e1]; exact asc.2)
    rw [e1, e2] at ih
    simp only [List.append_assoc, List.singleton_append] at ih
    have lt := asc.1
    rw [marksFrom]
    by_cases c : p.subWindow b.slot ≤ j
    · have keep : (b :: bs).filter (fun b => decide (p.subWindow b.slot ≤ j)) =
          b :: bs.filter (fun b => decide (p.subWindow b.slot ≤ j)) := List.filter_cons_of_pos (decide_eq_true c)
      have ih := ih c
      obtain ⟨r, l, e, hr⟩ := marks_head p (name (pre ++ b :: bs)) bs ((markOf name pre).length + 1) b.slot asc.2
      rw [keep]
      split
      · rw [e, recAt_cons_of_head (by omega), ← e]
        exact ih
      · exact ih
    · have pass : p.subWindow (markOf name pre).slot < p.subWindow b.slot := by omega
      have none : (b :: bs).filter (fun b => decide (p.subWindow b.slot ≤ j)) = [] :=
        List.filter_eq_nil_iff.mpr fun x hx => by
          have : b.slot ≤ x.slot := by
            rcases List.mem_cons.mp hx with e | hx
            · rw [e]; exact Nat.le_refl _
            · exact Nat.le_of_lt ((List.pairwise_cons.mp (ascending_pairwise asc.2)).1 x.slot
                (List.mem_map.mpr ⟨x, hx, rfl⟩))
          have := subWindow_mono p this
          simp only [decide_eq_true_eq]
          omega
      have later : (marksFrom p (name (pre ++ b :: bs)) ((markOf name pre).length + 1) b.slot bs).filter
          (fun r => decide (p.subWindow r.slot ≤ j)) = [] :=
        List.filter_eq_nil_iff.mpr fun r hr => by
          have := subWindow_mono p (marks_slot_ge p _ bs _ b.slot asc.2 r hr)
          simp only [decide_eq_true_eq]
          omega
      have first : ((⟨b.parentHash, (markOf name pre).length, (markOf name pre).slot⟩ : Record) ::
          marksFrom p (name (pre ++ b :: bs)) ((markOf name pre).length + 1) b.slot bs).filter
            (fun r => decide (p.subWindow r.slot ≤ j)) =
          ⟨b.parentHash, (markOf name pre).length, (markOf name pre).slot⟩ ::
            (marksFrom p (name (pre ++ b :: bs)) ((markOf name pre).length + 1) b.slot bs).filter
              (fun r => decide (p.subWindow r.slot ≤ j)) := List.filter_cons_of_pos (decide_eq_true hj)
      rw [ite_eq_left pass, none, List.append_nil]
      unfold recAt
      rw [first, later, lk.1]
      rfl

section shown
variable {p : Params} {H : Comp} {Q : Asked} {name : List Block → Dg} {seed stakes : Dg}

/-- **The record of a tip's chain at a boundary**: of its blocks in the sub-windows up to it. -/
theorem recAt_tip {c : List Block} (lk : Linked name [] c.reverse) (asc : Ascending 0 c.reverse) (j : Nat) :
    recAt p (marksFrom p (tipR p H name seed stakes c).hash 1 0 c.reverse) j =
      some (markOf name (c.filter fun b => decide (b.slot < (j + 1) * p.subWindowSlots)).reverse) := by
  have e : c.reverse.filter (fun b => decide (p.subWindow b.slot ≤ j)) =
      (c.filter fun b => decide (b.slot < (j + 1) * p.subWindowSlots)).reverse := by
    rw [List.filter_reverse]
    congr 1
    refine List.filter_congr fun x _ => decide_eq_decide.mpr ?_
    exact (Nat.lt_succ_iff.symm.trans (Nat.div_lt_iff_lt_mul p.subWindowSlots_pos))
  rw [← e]
  exact recAt_marks p name c.reverse [] j lk asc (by
    show 0 / p.subWindowSlots ≤ j
    rw [Nat.zero_div]; exact Nat.zero_le _)

/-- In the short range the rule with the fork shown is the rule from the summaries. -/
theorem betterWith_short {now : Nat} {a b : Tip} (c : ForkCert) (h : shortRange p now a b = true) :
    betterWith p H now a b c = betterChain p now a b := by
  simp [betterWith, betterChain, h]

/-- The rule with the fork shown, on two chains newest block first: `betterWith` on their tips, with the certificate
`cert` that came with the chain shown. -/
abbrev betterShown (p : Params) (H : Comp) (name : List Block → Dg) (seed stakes : Dg)
    (cert : Nat → List Block → List Block → ForkCert) (n : Nat) (c l : List Block) : Bool :=
  betterWith p H n (tipR p H name seed stakes c) (tipR p H name seed stakes l) (cert n c l)

/-- **What the numbers must leave room for, with the fork shown**, in a run above a block of slot `since` (the genesis
block's `0`, or a certified block's), with a pivot in every `k` slots from slot `start` on.

* `late`, `settle`: the pivots begin after the block, and the first has come before the stretch passed over after a
  fork at the block ends. A fork before `start` has its window `settleSubWindows` after it, and nothing is known of the
  slots before the pivots: so the producers have the certificate, and a pivot has come, soon after the certified block
  was made.
* `wide`: the window is wide enough for Lemma 3.
* `critical`: the fork's sub-window, the stretch passed over and the window end within the slots of an epoch that move
  no seed (`ssq_fork_window_fits`).
* `soon`: by a third of an epoch after the block, a pivot is `delay` old for every reader. -/
structure FitsShown (p : Params) (delay k since start : Nat) : Prop where
  late : since ≤ start
  settle : start + k ≤ since + p.settleSubWindows * p.subWindowSlots
  wide : k + k + delay ≤ p.forkSubWindows * p.subWindowSlots
  critical : (1 + p.settleSubWindows + p.forkSubWindows) * p.subWindowSlots ≤ p.quiet
  soon : start + k + 2 * delay ≤ since + p.quiet

/-- **The count the window after a fork asks**, one inequality a window that begins at slot `start` or later: in the
`forkSubWindows` sub-windows after boundary `j`, fewer slots won off the rules than isolated slots won on them
`k + delay` slots from the window's ends. -/
def ForkFloor (p : Params) (W : Wins) (delay k start upto : Nat) : Prop :=
  ∀ j, start ≤ (j + 1) * p.subWindowSlots → (j + p.forkSubWindows + 1) * p.subWindowSlots ≤ upto →
    slotsIn W.off ((j + 1) * p.subWindowSlots) ((j + p.forkSubWindows + 1) * p.subWindowSlots) <
      slotsIn (isolated delay W.hon) ((j + 1) * p.subWindowSlots + k + delay)
        ((j + p.forkSubWindows + 1) * p.subWindowSlots - k - delay)

variable {base : List Block} {W : Wins} {delay upto : Nat} {cert : Nat → List Block → List Block → ForkCert}
  {better : Nat → List Block → List Block → Bool} {R : Run Block.slot W delay upto better}

/-- **What the tips and the certificates of a run are.** The blocks hashed are not `Broken`; every tip follows its
chain, `base` and the blocks above it, with the blocks its records were hashed in asked; and so were the blocks of
every certificate a party is given. -/
structure Records (p : Params) (H : Comp) (Q : Asked) (name : List Block → Dg) (seed stakes : Dg) (base : List Block)
    (cert : Nat → List Block → List Block → ForkCert) (R : Run Block.slot W delay upto better) : Prop where
  sound : ¬ Broken H Q
  follows : ∀ {c : List Block}, R.chain c ∨ R.shown c →
    Follows p H Q seed stakes (name []) (c ++ base).reverse (tipR p H name seed stakes (c ++ base))
  hashed : ∀ (n : Nat) (c l : List Block), (cert n c l).Hashed H Q

/-- **Against a viable chain a long-range fork is not better, with the fork shown.** The run is of the blocks above
`base`, and its parties compare whole chains: `hb`. A certificate that does not check prefers nothing. One that checks
shows the fork in the sub-window of the first slot at which the two chains differ (`fork_point`, `recAt_tip`), whoever
made it, and that slot is after `base`; its window is then the one `fork_shown_keeps` asks, by `FitsShown`, and no other
certificate turns the verdict (`betterWith_asymm`). Nothing is asked of the slots or the windows before `start`. -/
theorem long_of_fork (D : Drawn p name base R) (S : Records p H Q name seed stakes base cert R)
    (hb : ∀ n c l, better n c l = betterShown p H name seed stakes cert n (c ++ base) (l ++ base)) {k start : Nat}
    (ps : Pivots W delay k start upto) (fit : FitsShown p delay k (label Block.slot base) start)
    (fl : ForkFloor p W delay k start upto) {m : Nat} (hm : m < upto) (h : R.HeardTo m) {n : Nat}
    {l c : List Block} (v : (R.cut m hm h).Viable n l) (sc : R.shown c) (lc : label Block.slot c ≤ n) (nm : n ≤ m)
    (far : ¬ nearTip p H name seed stakes n (c ++ base) (l ++ base)) : better n c l = false := by
  rw [hb]
  have hd := R.delay_pos
  have sws := p.subWindowSlots_pos
  have long : shortRange p n (tipR p H name seed stakes (c ++ base)) (tipR p H name seed stakes (l ++ base)) = false :=
    Bool.eq_false_iff.mpr far
  by_cases ok : (cert n (c ++ base) (l ++ base)).check H (tipR p H name seed stakes (c ++ base))
      (tipR p H name seed stakes (l ++ base)) = true
  · have ok' : (cert n (c ++ base) (l ++ base)).swap.check H (tipR p H name seed stakes (l ++ base))
        (tipR p H name seed stakes (c ++ base)) = true := ForkCert.swap_check.trans ok
    have fa := S.follows (.inl v.1.1)
    have fb := S.follows (.inr sc)
    have q := (S.hashed n (c ++ base) (l ++ base)).swap
    have fp := ForkCert.fork_point S.sound fa fb q ok'
    have wsd : (cert n (c ++ base) (l ++ base)).swap.windowStart p (tipR p H name seed stakes (l ++ base))
        (tipR p H name seed stakes (c ++ base)) =
        (cert n (c ++ base) (l ++ base)).swap.forkAt p (tipR p H name seed stakes (l ++ base))
          (tipR p H name seed stakes (c ++ base)) * p.subWindowSlots +
          p.settleSubWindows * p.subWindowSlots + p.subWindowSlots := by
      simp only [ForkCert.windowStart, ForkCert.lo]; rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]
    have wed : (cert n (c ++ base) (l ++ base)).swap.windowEnd p (tipR p H name seed stakes (l ++ base))
        (tipR p H name seed stakes (c ++ base)) =
        (cert n (c ++ base) (l ++ base)).swap.forkAt p (tipR p H name seed stakes (l ++ base))
          (tipR p H name seed stakes (c ++ base)) * p.subWindowSlots +
          p.settleSubWindows * p.subWindowSlots + p.forkSubWindows * p.subWindowSlots + p.subWindowSlots := by
      simp only [ForkCert.windowEnd, ForkCert.hi, ForkCert.lo]
      rw [Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.one_mul]
    have margin := fl ((cert n (c ++ base) (l ++ base)).swap.lo p (tipR p H name seed stakes (l ++ base))
      (tipR p H name seed stakes (c ++ base)))
    have crit := fit.critical
    rw [Nat.add_mul, Nat.add_mul, Nat.one_mul] at crit
    have soon := fit.soon
    have settle := fit.settle
    have wide := fit.wide
    have late := fit.late
    unfold Params.quiet at crit soon
    have C := p.seedCutoff_le
    have Fl := falling_of_ascending (D.sorted (.inl v.1.1))
    have Fb := falling_le_label (falling_right Fl)
    obtain ⟨f, lim, s, ext, u₀, rfl, cu, hext, pv, s1, s2, parted, fn, fl', lR, nR, af, Pf, Pf1⟩ :=
      fork_found D ps late (by unfold Params.quiet; omega) hm h v sc lc nm far
    unfold Params.quiet at fn fl'
    generalize (cert n (ext ++ u₀ ++ base) (l ++ base)).swap.forkAt p (tipR p H name seed stakes (l ++ base))
      (tipR p H name seed stakes (ext ++ u₀ ++ base)) = F at fp wsd wed
    -- the records agree at every boundary up to slot `f`, so the fork shown is not before it
    have lkl := D.linked (.inl v.1.1)
    have ascl := D.sorted (.inl v.1.1)
    have lower : f + 1 < F * p.subWindowSlots + p.subWindowSlots := Nat.lt_of_not_le fun le => fp.2 (by
      rw [recAt_tip lkl ascl, recAt_tip (D.linked (.inr sc)) (D.sorted (.inr sc)), List.filter_append,
        List.filter_append, filter_narrow (fun x hx => by
          simp only [decide_eq_true_eq] at hx ⊢; rw [Nat.add_mul, Nat.one_mul] at hx; omega) Pf])
    -- and they differ at the boundary after slot `f + 1`, so it is not after it
    have upper : F * p.subWindowSlots ≤ f + 1 := Nat.le_of_not_lt fun lt => Pf1 (by
      have j0 : (f + 1) / p.subWindowSlots < F := (Nat.div_lt_iff_lt_mul sws).mpr lt
      have e := fp.1 _ j0
      rw [recAt_tip lkl ascl, recAt_tip (D.linked (.inr sc)) (D.sorted (.inr sc))] at e
      have same := D.names _ sc v.1.1 (congrArg Record.name (Option.some.inj e)).symm
      exact filter_narrow (fun x hx => by
        have := Nat.lt_div_mul_add (a := f + 1) sws
        simp only [decide_eq_true_eq] at hx ⊢; rw [Nat.add_mul, Nat.one_mul]; omega) same)
    have key := fork_shown_keeps (T := R.cut m hm h) S.sound (ps.before (show m + 1 ≤ upto from hm)) v
      (Nat.le_succ_of_le nm) fa fb q ok' (by rw [shortRange_symm]; exact long) cu hext
      (fun x hx => by have := Fb x hx; rw [wsd]; omega) pv (by omega) parted
      (by rw [wsd]; omega) (by rw [wed]; omega) (by rw [wed]; omega) (by rw [wsd]; omega)
      (by rw [wsd, wed]; omega)
      (margin (by rw [← ForkCert.windowStart, wsd]; omega) (by rw [← ForkCert.hi, ← ForkCert.windowEnd, wed]; omega))
    exact betterWith_asymm S.sound fa fb q (S.hashed n (ext ++ u₀ ++ base) (l ++ base)) key
  · show betterWith p H n _ _ _ = false
    simp [betterWith, long, ok]

/-- **The rule with the fork shown is a rule of the run**, of the blocks above `base`: from the genesis block when
`base` is empty, and from a certified block when it is that block's chain. Two chains are near when the whole chains
are short-range. -/
theorem Run.rule_shown (D : Drawn p name base R) (S : Records p H Q name seed stakes base cert R)
    (hb : ∀ n c l, better n c l = betterShown p H name seed stakes cert n (c ++ base) (l ++ base)) {k start : Nat}
    (ps : Pivots W delay k start upto) (fit : FitsShown p delay k (label Block.slot base) start)
    (fl : ForkFloor p W delay k start upto) :
    Rule R (fun n c l => nearTip p H name seed stakes n (c ++ base) (l ++ base)) where
  short := fun {n c l} near => by
    have e : betterShown p H name seed stakes cert n (c ++ base) (l ++ base) =
        betterTip p H name seed stakes n (c ++ base) (l ++ base) := betterWith_short _ near
    have s := short_of_tips near
    rw [hb, e]
    simp only [List.length_append] at s
    exact ⟨fun g => by have := s.1 g; omega, fun g => by have := s.2 g; omega⟩
  long hm h := fun v sc lc nm far => long_of_fork D S hb ps fit fl hm h v sc lc nm far
  close hm h := fun v r seen nm young =>
    close_of_pivots D ps (by have := fit.soon; have := fit.late; omega) fit.soon hm h v r seen nm young
  alike hm h := fun v sc lc _ near => alike_of_seeded D hm h v sc lc near

/-- **Theorem 2 for the rule with the fork shown, the counting part.** Whatever certificates the parties are given,
with a pivot in every `k` slots from `start` on and one inequality for each window from there on, the run is `Sound`. -/
theorem Run.theorem2_shown (D : Drawn p name base R) (S : Records p H Q name seed stakes base cert R)
    (hb : ∀ n c l, better n c l = betterShown p H name seed stakes cert n (c ++ base) (l ++ base)) {k start : Nat}
    (ps : Pivots W delay k start upto) (fit : FitsShown p delay k (label Block.slot base) start)
    (fl : ForkFloor p W delay k start upto) : R.Sound (R.rule_shown D S hb ps fit fl) k start :=
  Run.theorem2 (R.rule_shown D S hb ps fit fl) ps

/-- From the genesis block a chain is its blocks. -/
theorem betterShown_genesis (cert : Nat → List Block → List Block → ForkCert) (n : Nat) (c l : List Block) :
    betterShown p H name seed stakes cert n c l = betterShown p H name seed stakes cert n (c ++ []) (l ++ []) := by
  rw [List.append_nil, List.append_nil]

end shown

/-! ## At the numbers we run

`ssqParams`, a delay of `designDelay` slots and a pivot in every 22,118 slots (the `k` of
`Parameters.premises_two_thirds`), from any slot of the first eight sub-windows on; with the fork shown, from any slot
of the three sub-windows after the block the run is above. -/

/-- **The numbers fit.** A third of an epoch is 344,064 slots; the gap between pivots, a sub-window and a window are
202,342. -/
theorem ssq_fits : Fits ssqParams designDelay 22118 131072 := by
  constructor <;> decide

/-- **They fit with the fork shown**, above a block of slot `since`, when the pivots begin within 49,152 slots of it.
The five sub-windows passed over are 81,920 slots, the window compared is 245,760, and with the fork's own sub-window
they are the third of an epoch exactly. -/
theorem ssq_fits_shown {since start : Nat} (late : since ≤ start) (soon : start ≤ since + 49152) :
    FitsShown ssqParams designDelay 22118 since start := by
  have a : ssqParams.settleSubWindows * ssqParams.subWindowSlots = 81920 := by decide
  have b : ssqParams.quiet = 344064 := by decide
  have d : designDelay = 4 := rfl
  exact ⟨late, by rw [a]; omega, by decide, by decide, by rw [b, d]; omega⟩

/-- **Theorem 2 for `betterChain` at `ssqParams`**, the counting part: `Run.theorem2_ours` with nothing left of the
numbers. -/
theorem Run.theorem2_ssq {mix : Dg → Dg → Dg} {name : List Block → Dg} {seed stakes : Dg} {W : Wins} {upto : Nat}
    {R : Run Block.slot W designDelay upto (betterTip ssqParams mix name seed stakes)} (D : Drawn ssqParams name [] R)
    {start floor : Nat} (early : start ≤ 131072) (ps : Pivots W designDelay 22118 start upto)
    (fl : Floor ssqParams W designDelay 22118 floor upto) :
    R.Sound (R.rule_ours D ps (ssq_fits.earlier early) fl) 22118 start :=
  Run.theorem2_ours D ps (ssq_fits.earlier early) fl

/-- **Theorem 2 for `betterWith` at `ssqParams`**, the counting part, from the genesis block. -/
theorem Run.theorem2_ssq_shown {H : Comp} {Q : Asked} {name : List Block → Dg} {seed stakes : Dg} {W : Wins}
    {upto : Nat} {cert : Nat → List Block → List Block → ForkCert}
    {R : Run Block.slot W designDelay upto (betterShown ssqParams H name seed stakes cert)}
    (D : Drawn ssqParams name [] R) (S : Records ssqParams H Q name seed stakes [] cert R) {start : Nat}
    (early : start ≤ 0 + 49152) (ps : Pivots W designDelay 22118 start upto)
    (fl : ForkFloor ssqParams W designDelay 22118 start upto) :
    R.Sound (R.rule_shown D S (betterShown_genesis cert) ps (ssq_fits_shown (Nat.zero_le _) early) fl) 22118 start :=
  Run.theorem2_shown D S (betterShown_genesis cert) ps (ssq_fits_shown (Nat.zero_le _) early) fl

/-! ## Slots and time

`delay` counts slots, and a slot is as long as whoever opens a vault says. Let `Δ` be the longest time from a slot's
beginning until every producer on the rules holds its block. With `designDelay = 4` a slot is `Δ / 4`, under a second
when `Δ` is under four; with a delay of one slot, a slot is `Δ`. Counts of slots at two delays are compared in `Δ`.

At two thirds on the rules a block is final but for `2^-40` after 32,652 slots of `Δ / 4`
(`final_two_thirds_delay4`): 8,163 `Δ`, in which all stake together wins about 816 slots, one in forty
(`activeSlots`). At a delay of one slot it is final after 28,397 slots of `Δ` (`final_two_thirds_delay1`), with about
710 slots won. The shorter slot waits for more slots and more blocks, and for less than a third of the time. -/

/-- **Final after 8,163 delivery times with four slots to one, after 28,397 with one.** -/
theorem final_in_delivery_times {hs os : List Nat} {total : Nat} (sh : Share hs os total 2 3 maxKeys) :
    FinalAfter hs os total designDelay (8163 * designDelay) 40 ∧ FinalAfter hs os total 1 (28397 * 1) 40 ∧
      3 * 8163 < 28397 ∧
      (816 < ((8163 * designDelay : Nat) : Rat) * activeSlots ∧ ((8163 * designDelay : Nat) : Rat) * activeSlots < 817) ∧
      (709 < ((28397 * 1 : Nat) : Rat) * activeSlots ∧ ((28397 * 1 : Nat) : Rat) * activeSlots < 710) :=
  ⟨(final_two_thirds_delay4 sh).1.1, (final_two_thirds_delay1 sh).1.1, by decide, by decide +kernel, by decide +kernel⟩

#assert_std_axioms Tree.dense long_range_density long_range_keeps short_range_by_length fork_shown_keeps Run.heard
  Run.theorem2 alike_of_seeded close_of_pivots fork_found long_of_floor Run.rule_ours Run.theorem2_ours Drawn.of_run
  recAt_marks recAt_tip long_of_fork Run.rule_shown Run.theorem2_shown ssq_fits ssq_fits_shown Run.theorem2_ssq
  Run.theorem2_ssq_shown final_in_delivery_times

end PanZk.Zkvm.Samasika
