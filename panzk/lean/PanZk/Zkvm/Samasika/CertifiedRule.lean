-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.Samasika.CertifiedGrowth

/-!
# Theorem 2 above a certified block, for the rule we run

`CertifiedGrowth` has the run above a certified block as a run of `Theorem2` (`CertifiedRun.after`), and
`CertifiedRun.sound` for every rule that `Theorem2.Rule` holds of. Here `Rule` holds of the rule by which
we compare there: whole chains, by `betterWith`, the rule with the fork shown. The node also stays with a block that a
quorum prevoted whatever is longer, and holds back a chain whose batch it has not checked
(`solana-squared-node/src/core/producers.rs`, `beats` and `choose`). Of those two no theorem speaks.

* `CertifiedRun.rule_shown`, `CertifiedRun.theorem2_shown`: what a producer on the rules builds on is viable, and
  viable chains have common prefix, existential chain quality, chain growth and chain quality above the block, with a
  pivot in every `k` slots from `start` on and one inequality for each window from there on.
  `CertifiedRun.theorem2_ssq_shown` is that at `ssqParams`, with nothing left of the numbers.
* `CertifiedRun.drawn_of_own`: the facts about the blocks (`Drawn`) hold in a run in which only its own chains are shown.

Nothing is asked of the chain before the block: no count of a window there, no pivot, no seed. The two chains of a
fork above the block have the block's own chain in common, so the first slot at which they differ is after it
(`fork_found`), the window that a certificate of the fork compares is after it, and the seeds either draws with were
gathered from blocks that both have or that are above it.

What is asked of the run, beyond the same facts as from the genesis block, is `FitsShown.settle`: the pivots begin,
and the first has come, within the stretch passed over after the certified block. `CertifiedRun` knows nothing of what
was built before `from_`, so a fork there must still be short-range when the first pivot settles it. At `ssqParams`
the pivots begin within 49,152 slots of the block. A quorum certifies a block soon after it is made
(`a_returning_quorum_locks`), and `from_` is by when the producers have that certificate.

The rule from the summaries (`betterChain`) is not here: a chain's least window density is over its whole history, the
two chains of a fork above the block have every earlier window in common, and a weak one there is the least of both.
-/

namespace PanZk.Zkvm.Samasika.Finality

open PanZk.Zkvm.SolanaSquared.Book (Dg Comp Asked Broken)
open PanZk.Zkvm.Samasika

set_option autoImplicit false

section
variable {W : Wins} {delay upto : Nat} {better : Nat → List Block → List Block → Bool}

theorem CertifiedRun.falling (R : CertifiedRun Block.slot W delay upto better) : ∀ {l : List Block}, R.chain l → Falling l
  | [], _ => ⟨List.Pairwise.nil, fun _ h => absurd h List.not_mem_nil⟩
  | b :: l, h => by
    have ih := CertifiedRun.falling R (R.tail h)
    have lt : label Block.slot l < b.slot := R.later h
    refine ⟨List.pairwise_cons.mpr ⟨fun x hx => Nat.lt_of_le_of_lt (falling_le_label ih x hx) lt, ih.1⟩, fun x hx => ?_⟩
    rcases List.mem_cons.mp hx with e | hx
    · rw [e]; exact Nat.lt_of_le_of_lt (Nat.zero_le _) lt
    · exact ih.2 x hx

theorem CertifiedRun.chain_suffix (R : CertifiedRun Block.slot W delay upto better) :
    ∀ {l l' : List Block}, R.chain l → l' <:+ l → R.chain l'
  | [], _, h, s => by rw [List.eq_nil_of_suffix_nil s]; exact h
  | _ :: l, _, h, s => by
    rcases List.suffix_cons_iff.mp s with e | s
    · rw [e]; exact h
    · exact CertifiedRun.chain_suffix R (R.tail h) s

/-- **A run above a certified block in which only its own chains are shown is `Drawn`**, if its blocks name their
parents and no two of its chains have one hash. -/
theorem CertifiedRun.drawn_of_own {p : Params} {name : List Block → Dg} {R : CertifiedRun Block.slot W delay upto better}
    (linked : ∀ {c : List Block}, R.chain c → Linked name [] c.reverse)
    (only : ∀ {c : List Block}, R.shown c → R.chain c)
    (names : ∀ {c l : List Block} (B : Nat), R.chain c → R.chain l →
      name (c.filter fun x => decide (x.slot < B)).reverse = name (l.filter fun x => decide (x.slot < B)).reverse →
      (c.filter fun x => decide (x.slot < B)) = l.filter fun x => decide (x.slot < B)) :
    Drawn p name R.cert R.after where
  linked := fun {c} h => linked (show R.chain (c ++ R.cert) from h.elim id fun s => only s)
  sorted := fun {c} h => ascending_of_falling (R.falling (show R.chain (c ++ R.cert) from h.elim id fun s => only s))
  names := fun {c l} B sc cl e => by
    have := names B (only (show R.shown (c ++ R.cert) from sc)) (show R.chain (l ++ R.cert) from cl) e
    rw [List.filter_append, List.filter_append] at this
    exact List.append_cancel_right this
  seeded := fun _ _ => fun {_ E _ c} _ sc _ _ _ => by
    have own : R.chain (c ++ R.cert) := only sc
    have split := falling_split (falling_left (R.falling own)).1 ((E + 1) * p.slotsPerEpoch)
    show R.chain (c.filter (fun x => decide (x.slot < (E + 1) * p.slotsPerEpoch)) ++ R.cert)
    refine R.chain_suffix own ⟨c.filter (fun x => decide ((E + 1) * p.slotsPerEpoch ≤ x.slot)), ?_⟩
    rw [← List.append_assoc, ← split]

end

variable {p : Params} {H : Comp} {Q : Asked} {name : List Block → Dg} {seed stakes : Dg} {W : Wins} {delay upto : Nat}
  {cert : Nat → List Block → List Block → ForkCert}

/-- **The rule with the fork shown is a rule of the run above a certified block.** The parties compare whole chains,
the certified block's and the blocks above it; `Drawn` and `Records` are of those; the pivots are of the slots from
`from_` on, counted from the block's slot, and the windows counted begin at `start` or later. -/
theorem CertifiedRun.rule_shown {R : CertifiedRun Block.slot W delay upto (betterShown p H name seed stakes cert)}
    (D : Drawn p name R.cert R.after) (S : Records p H Q name seed stakes R.cert cert R.after) {k start : Nat}
    (ps : Pivots (W.after (label Block.slot R.cert) R.from_) delay k start upto) (fit : FitsShown p delay k (label Block.slot R.cert) start)
    (fl : ForkFloor p (W.after (label Block.slot R.cert) R.from_) delay k start upto) :
    Rule R.after (fun n c l => nearTip p H name seed stakes n (c ++ R.cert) (l ++ R.cert)) :=
  Run.rule_shown D S (fun _ _ _ => rfl) ps fit fl

/-- **Theorem 2 above a certified block, for the rule we run, the counting part.** Producers on the rules keep the
block and take, among the chains that have it, what `betterWith` prefers, whatever certificates of forks they are
given. With a pivot in every `k` slots from `start` on and one inequality for each window from there on: what a
producer builds on is viable, and viable chains have common prefix, existential chain quality, chain growth and chain
quality, whether or not another block is ever certified. No property of the rule is assumed, and nothing of the chain
before the block. -/
theorem CertifiedRun.theorem2_shown {R : CertifiedRun Block.slot W delay upto (betterShown p H name seed stakes cert)}
    (D : Drawn p name R.cert R.after) (S : Records p H Q name seed stakes R.cert cert R.after) {k start : Nat}
    (ps : Pivots (W.after (label Block.slot R.cert) R.from_) delay k start upto) (fit : FitsShown p delay k (label Block.slot R.cert) start)
    (fl : ForkFloor p (W.after (label Block.slot R.cert) R.from_) delay k start upto) : R.after.Sound (R.rule_shown D S ps fit fl) k start :=
  R.sound (R.rule_shown D S ps fit fl) ps

/-- **The same at `ssqParams`**, with a delay of `designDelay` slots and a pivot in every 22,118, from any slot of the
three sub-windows after the certified block's on. -/
theorem CertifiedRun.theorem2_ssq_shown
    {R : CertifiedRun Block.slot W designDelay upto (betterShown ssqParams H name seed stakes cert)}
    (D : Drawn ssqParams name R.cert R.after) (S : Records ssqParams H Q name seed stakes R.cert cert R.after)
    {start : Nat} (late : label Block.slot R.cert ≤ start) (soon : start ≤ label Block.slot R.cert + 49152)
    (ps : Pivots (W.after (label Block.slot R.cert) R.from_) designDelay 22118 start upto)
    (fl : ForkFloor ssqParams (W.after (label Block.slot R.cert) R.from_) designDelay 22118 start upto) :
    R.after.Sound (R.rule_shown D S ps (ssq_fits_shown late soon) fl) 22118 start :=
  R.theorem2_shown D S ps (ssq_fits_shown late soon) fl

#assert_std_axioms CertifiedRun.drawn_of_own CertifiedRun.rule_shown CertifiedRun.theorem2_shown
  CertifiedRun.theorem2_ssq_shown

end PanZk.Zkvm.Samasika.Finality
