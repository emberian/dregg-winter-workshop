-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.Samasika.Execution
import PanZk.Zkvm.Samasika.ForkCert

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

**The odds** of the premises, for independent uniform draws, are `MarginOdds` and `MarginNumbers`.

## What is assumed, by name

* `Tree`: every chain in it has its blocks off the rules in slots won off the rules, by one pattern of slots. A fork is
  drawn with the seeds of the chain it left for a third of an epoch at least (`Parameters.fork_draws_alike`); its
  blocks after that are `ext` below, of which nothing is asked. A chain that is short-range to a party's own is drawn
  with its seed throughout (`Lock.short_range_one_seed`).
* Stake that is on the rules stays on them: a key is off the rules if its secret ever reaches the party that forks
  (`ForwardSecure` is what limits that to the slots after it does).
* `heard`: a block is with every producer on the rules `delay` slots after its own.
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

/-! ## The rule with the fork shown -/

section
variable {p : Params} {H : Comp} {Q : Asked} {seed stakes hash : Dg} {ps : List Producer} {total delay upto : Nat}
  {T : Tree Block.slot (winsOf ps total) delay upto}

/-- **The rule with the fork shown keeps the viable chain.** The certificate's window begins after a pivot up to which
the two chains differ, and ends within the fork's blocks that are drawn as the run is. Then one inequality between
counts of slots won in that window is enough: this is `ForkCert.honest_chain_beats_fork_shown` with its two hypotheses
on the chains proved, the fork's by Lemma 4 and the viable chain's by Lemma 3. -/
theorem fork_shown_keeps (nb : ¬ Broken H Q) {k start now s lim : Nat} {t u₀ ext : List Block} {a b : Tip} {c : ForkCert}
    (pvs : Pivots (winsOf ps total) delay k start upto) (v : T.Viable now t) (hu : now ≤ upto)
    (fa : Follows p H Q seed stakes hash t.reverse a) (fb : Follows p H Q seed stakes hash (ext ++ u₀).reverse b)
    (q : c.Hashed H Q) (ok : c.check H a b = true) (long : shortRange p now a b = false)
    (cu : T.chain u₀) (far : ∀ x ∈ ext, lim ≤ x.slot) (pv : Pivot (winsOf ps total) delay s) (hs : s + delay ≤ now)
    (parted : u₀.filter (fun x => decide (x.slot ≤ s)) ≠ t.filter (fun x => decide (x.slot ≤ s)))
    (after : s < c.windowStart p a b) (inside : c.windowEnd p a b ≤ lim) (over : c.windowEnd p a b ≤ now)
    (room : start ≤ c.windowStart p a b) (wide : c.windowStart p a b + k + k + delay ≤ c.windowEnd p a b)
    (margin : slotsIn (won ps total false) (c.windowStart p a b) (c.windowEnd p a b) <
      slotsIn (isolated delay (won ps total true)) (c.windowStart p a b + k + delay) (c.windowEnd p a b - k - delay)) :
    betterWith p H now a b c = true := by
  refine honest_chain_beats_fork_shown (ps := ps) (total := total) nb fa fb q ok long (fun x hx h1 h2 => ?_) ?_
  · rcases List.mem_append.mp (List.mem_reverse.mp hx) with e | e
    · have := far x e; omega
    · exact T.off_after cu (T.fork_off_rules pv v hs hu cu parted) x e (by omega)
  · have d := T.dense pvs v hu room over wide
    rw [blocksIn_reverse]
    exact Nat.lt_of_lt_of_le margin d

end

#assert_std_axioms Tree.dense long_range_density long_range_keeps fork_shown_keeps

end PanZk.Zkvm.Samasika
