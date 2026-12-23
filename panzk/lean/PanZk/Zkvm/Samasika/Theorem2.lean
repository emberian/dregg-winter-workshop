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
* `Run.theorem2`: a run whose parties take what their rule prefers among the chains they are shown. If the rule goes
  by length in its short range and keeps a viable chain against any other (`Rule`), every producer on the rules builds
  on a viable chain, and the four properties hold. The paper's proof is this induction, over the slots at which a
  party meets a long-range fork.

**The odds** of the premises, for independent uniform draws, are `MarginOdds` and `MarginNumbers`.

## What is assumed, by name

* `Tree`: every chain in it has its blocks off the rules in slots won off the rules, by one pattern of slots. A fork is
  drawn with the seeds of the chain it left for a third of an epoch at least (`Parameters.fork_draws_alike`); its
  blocks after that are `ext` below, of which nothing is asked. A chain that is short-range to a party's own is drawn
  with its seed throughout (`Lock.short_range_one_seed`).
* Stake that is on the rules stays on them: a key is off the rules if its secret ever reaches the party that forks
  (`ForwardSecure` is what limits that to the slots after it does).
* `Seen.told`: a block on the rules is shown to every producer on the rules before it is `delay` slots old.

## What is not joined yet

`Rule` is stated for any rule. For `betterChain` its `short` is `short_range_by_length` and its `long` is
`long_range_keeps`, whose hypotheses on the window (`after`, `inside`, `over`) must still be found for every fork from
`Parameters`' numbers, and `close` is common prefix at the cutoff with `Lock.shortRange_of_same_start`: these two
derivations are arithmetic on the parameters and are not in Lean.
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

/-- **What the parties' rule must do**, on a run. `near` is the rule's short range.

* `short`: between chains that are near, the rule goes by length.
* `long`: against a viable chain, a chain that is not near is not better. For our rules this is `long_range_keeps` and
  `fork_shown_keeps`, with the counts they ask.
* `close`: a block on the rules is near every viable chain while it is less than `delay` slots old. For our rule this
  is common prefix at the cutoff of the epoch before (`Tree.common_prefix`, `shortRange_of_same_start`).
* `alike`: a chain that is near a chain of the run is of the run, that is, drawn as it is (`short_range_one_seed`). -/
structure Rule (near : Nat → List β → List β → Prop) : Prop where
  short : ∀ {n : Nat} {c l : List β}, near n c l →
    (better n c l = true → l.length ≤ c.length) ∧ (better n c l = false → c.length ≤ l.length)
  long : ∀ {m : Nat} (hm : m < upto) (h : R.HeardTo m) {n : Nat} {l c : List β}, (R.cut m hm h).Viable n l → R.shown c →
    label slot c ≤ n → ¬ near n c l → better n c l = false
  close : ∀ {m : Nat} (hm : m < upto) (h : R.HeardTo m) {n : Nat} {l g : List β}, (R.cut m hm h).Viable n l →
    (R.cut m hm h).ruled g = true → n < label slot g + delay → near n g l
  alike : ∀ {n : Nat} {c l : List β}, R.chain l → R.shown c → near n c l → R.chain c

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
        rw [rule.long hm h viable es el no] at b; exact absurd b (by decide)
      have len := (rule.short nr).1 b
      rw [ite_eq_left b]
      refine Run.fold rule hm h seen rest (done ++ [e]) e.2 (by rw [eq, List.append_assoc]; rfl) (rule.alike cc es nr)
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
        exact (rule.short (rule.close hm h viable r'' t')).2 (Bool.eq_false_iff.mpr b)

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

/-- **Theorem 2, the counting part.** In a run whose parties follow a rule that goes by length in its short range and
keeps a viable chain against any other (`Rule`), with a pivot in every `k` slots: what a producer on the rules builds
on is viable, and viable chains have common prefix, existential chain quality, chain growth and chain quality. -/
theorem Run.theorem2 {near : Nat → List β → List β → Prop} (rule : Rule R near) {k start : Nat}
    (ps : Pivots W delay k start upto) :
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
        (R.tree rule).ruledIn (s₁ + 1) (s₂ + 1) t + slotsIn W.off (s₁ + 1) (s₂ + 1)) := by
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

#assert_std_axioms Tree.dense long_range_density long_range_keeps short_range_by_length fork_shown_keeps Run.heard
  Run.theorem2

end PanZk.Zkvm.Samasika
