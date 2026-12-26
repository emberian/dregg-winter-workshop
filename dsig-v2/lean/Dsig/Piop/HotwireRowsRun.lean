-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Compiler.SkewMosaic
import Dsig.Piop.HotwireBlock
import Dsig.BinField.ChallengeField

/-!
# What an accepted Hotwire row sum-check gives the skew mosaic

`Dsig.Compiler.SkewMosaic.run_of_coverage` and `span_block` take the coverage identities, the
one-hot bases and the last-offset check as hypotheses. `Cycle.sound` and `Block.sound`
(`HotwireCycle`, `HotwireBlock`) establish them from the Rust's row sum-check, except on the
counted coin tuples. This module joins the two:

* `Cycle.run_of_static`: on tables that are `Static`, local steps at the decoded cycles are a
  `Run` in execution order. `Cycle.sound_run`: the coin tuples on which `CycleLink`'s rows are
  accepted and that conclusion fails number at most `numerator · |S|^(coins - 1)`.
* `Block.span_of_good`: on tables that are `Good`, a span whose key is a record's byte address
  reads the words `base + l` for every `l` below its length. `Block.sound_span`: if the verifier
  accepts on more than `numerator · |S|^(coins - 1)` tuples, the tables are `Good`.
* `Cycle.sound_field`, `Block.sound_field`: the two bounds over a binary challenge tier.

The model's tier groups are the occupied ones, in the order their scales are drawn; a host whose
ranks skip a value relabels them by an injective map (`tierCoverage_relabel`).
-/

namespace Dsig.Piop.HotwireRows

set_option autoImplicit false

open Dsig.Piop Dsig.Piop.Twist Dsig.Piop.PointerLink CommRingOps LawfulCommRing
open Dsig.Piop.HotwireCarry
open Dsig.Piop.HotwireLink (prefixTable interval Permutes TierCoverage tierCount active)
open Dsig.Compiler.SkewMosaic

/-- Tier coverage under another numbering of the tiers. -/
theorem tierCoverage_relabel {T : Nat} {R : Type} [LawfulCommRing R] (σ tier : Fin T → Nat)
    (bounds bounds' : Nat → Nat) (f : Nat → Nat)
    (finj : ∀ g h : Fin T, f (tier g) = f (tier h) → tier g = tier h)
    (hlo : ∀ g : Fin T, bounds' (f (tier g)) = bounds (tier g))
    (hhi : ∀ g : Fin T, bounds' (f (tier g) + 1) = bounds (tier g + 1))
    (h : TierCoverage (R := R) σ tier bounds) :
    TierCoverage (R := R) σ (fun g => f (tier g)) bounds' := by
  intro g j
  have e1 : tierCount (R := R) σ (fun g => f (tier g)) (f (tier g)) j.val
      = tierCount σ tier (tier g) j.val := by
    apply sumTo_congr
    intro i hi
    have a1 : active (fun g => f (tier g)) i = f (tier ⟨i, hi⟩) := dite_eq_left hi
    have a2 : active tier i = tier ⟨i, hi⟩ := dite_eq_left hi
    show (if active (fun g => f (tier g)) i = f (tier g) then ind (active σ i) j.val else zero)
      = (if active tier i = tier g then ind (active σ i) j.val else (zero : R))
    rw [a1, a2]
    by_cases he : tier ⟨i, hi⟩ = tier g
    · rw [ite_eq_left he, ite_eq_left (congrArg f he)]
    · rw [ite_eq_right he, ite_eq_right (fun h' => he (finj _ _ h'))]
  have e2 : (interval bounds' (f (tier g)) j.val : R) = interval bounds (tier g) j.val := by
    show sub (prefixTable (bounds' (f (tier g) + 1)) j.val) (prefixTable (bounds' (f (tier g))) j.val)
      = sub (prefixTable (bounds (tier g + 1)) j.val) (prefixTable (bounds (tier g)) j.val)
    rw [hlo g, hhi g]
  show tierCount σ (fun g => f (tier g)) (f (tier g)) j.val = interval bounds' (f (tier g)) j.val
  rw [e1, e2]
  exact h g j

namespace Cycle

variable {R : Type} [LawfulIntegralDomain R] (I : Cycle R) (E : Nat → Nat → Nat → R)

/-- **Good pointer rows are a run.** The rows of `Static` tables are a permutation of the
cycles, each tier group on its own interval; local steps reading the state table at the decoded
cycle and the next one are then a `Run` from `state 0` to `state T`, with the effects in
execution order. `f` maps the model's tier group to the host's rank. -/
theorem run_of_static {b : SkewMosaicBook} (a : Nat → Nat → Nat) (hst : I.Static E a)
    (hK : 0 < I.K) (pos : 0 < I.T) (state : Nat → Words) (tier : Fin I.T → Tier)
    (effect : Fin I.T → Effects) (f : Nat → Nat)
    (finj : ∀ g h : Fin I.T, f (I.tier g) = f (I.tier h) → I.tier g = I.tier h)
    (hrank : ∀ g, (tier g).rank = f (I.tier g)) (bounds' : Nat → Nat)
    (mono' : ∀ i j, i ≤ j → bounds' i ≤ bounds' j)
    (hlo : ∀ g : Fin I.T, bounds' (f (I.tier g)) = I.bounds (I.tier g))
    (hhi : ∀ g : Fin I.T, bounds' (f (I.tier g) + 1) = I.bounds (I.tier g + 1))
    (steps : ∀ g, Step b (tier g) (state (I.sig a g)) (state (I.sig a g + 1)) (effect g)) :
    ∃ row : Nat → Fin I.T, (∀ t, t < I.T → I.sig a (row t) = t) ∧
      (∀ g, ∃ t < I.T, row t = g) ∧
      Run b (tier (row 0)) (tier (row (I.T - 1))) (state 0) (state I.T)
        ((List.range I.T).map (fun t => effect (row t))) := by
  have cover : HotwireLink.Coverage (R := R) (I.sig a) :=
    (HotwireLink.coverage_iff _).mpr hst.perm
  have htc := tierCoverage_relabel (R := R) (I.sig a) I.tier I.bounds bounds' f finj hlo hhi
    (hst.tiers hK)
  have hfun : (fun g => (tier g).rank) = fun g => f (I.tier g) := funext hrank
  exact run_of_coverage pos state (I.sig a) tier effect cover steps bounds' mono'
    (by rw [hfun]; exact htc)

variable [DecidableEq R]

/-- **Accepted rows are a run, except on the counted tuples.** For any `access` and round
messages, every set of coin tuples on which `CycleLink`'s row sum-check accepts while the tables
are not `Static` with true `access` values, or are and local steps at the decoded cycles fail to
be a `Run`, has at most `numerator · |S|^(coins - 1)` elements. -/
theorem sound_run (h2 : Char2 R) (hv : I.Valid) (S : List R) (hS : S.Nodup)
    (acc : List R → Nat → R) (P : List R → List R → UniPoly R) {b : SkewMosaicBook}
    (hK : 0 < I.K) (pos : 0 < I.T) (state : Nat → Words) (tier : Fin I.T → Tier)
    (effect : Fin I.T → Effects) (f : Nat → Nat)
    (finj : ∀ g h : Fin I.T, f (I.tier g) = f (I.tier h) → I.tier g = I.tier h)
    (hrank : ∀ g, (tier g).rank = f (I.tier g)) (bounds' : Nat → Nat)
    (mono' : ∀ i j, i ≤ j → bounds' i ≤ bounds' j)
    (hlo : ∀ g : Fin I.T, bounds' (f (I.tier g)) = I.bounds (I.tier g))
    (hhi : ∀ g : Fin I.T, bounds' (f (I.tier g) + 1) = I.bounds (I.tier g + 1))
    (B : List R → Bool)
    (hB : ∀ u, B u = true → I.accepts E acc P u = true ∧
      ¬ ∃ a, (I.Static E a ∧ ∀ q, q < I.Q →
          acc (u.take I.ws.sum) q = I.trueAccess a q (u.take I.ws.sum)) ∧
        ((∀ g, Step b (tier g) (state (I.sig a g)) (state (I.sig a g + 1)) (effect g)) →
          ∃ row : Nat → Fin I.T, (∀ t, t < I.T → I.sig a (row t) = t) ∧
            (∀ g, ∃ t < I.T, row t = g) ∧
            Run b (tier (row 0)) (tier (row (I.T - 1))) (state 0) (state I.T)
              ((List.range I.T).map (fun t => effect (row t))))) :
    ((tuples S I.coins).filter B).length * S.length ≤ I.numerator * S.length ^ I.coins :=
  I.sound E h2 hv S hS acc P B (fun u hu => ⟨(hB u hu).1, fun ⟨a, hst, hacc⟩ =>
    (hB u hu).2 ⟨a, ⟨hst, hacc⟩, fun steps =>
      I.run_of_static E a hst hK pos state tier effect f finj hrank bounds' mono' hlo hhi steps⟩⟩)

end Cycle

namespace Block

variable {R : Type} [LawfulIntegralDomain R] (I : Block R) (E : Nat → Nat → Nat → R)

/-- **Good base rows are spans.** For a record of `Good` tables, a span whose key is the
record's byte address and whose length is the record's public length reads, at every offset, the
word `base + l`: its byte address fits 64 bits, its batch key is that address, and the port's
indicator at any point is `eq(r, base + l)`. -/
theorem span_of_good {a : Nat → Nat → Nat} (h : I.Good E a) (g : Nat) (hg : g < I.M)
    (p : Dsig.Compiler.SlabMemory.SpanPorts) (w : Lane) (width : I.ws.sum ≤ 61)
    (keys : p.span.key = [.key (BitVec.ofNat 64 (8 * Shared.baseOf I.ws (a g))) 3])
    (hn : p.span.n = I.len g) (r : List R) (hr : r.length = I.ws.sum) :
    ∀ l, l < (p.batch w).n →
      let x := Shared.baseOf I.ws (a g) + l
      8 * x < 2 ^ 64 ∧ (p.batch w).key l = [BitVec.ofNat 64 (8 * x)] ∧
        phi I.ws (rowOf E g) l r = eqTab r x :=
  span_block p w I.ws width (rowOf E g) (a g) (h.hot g hg) keys
    (by rw [hn]; exact h.fits g hg) r hr

variable [DecidableEq R]

/-- **Accepted bases are good, except on the counted tuples.** If for some round messages the
verifier accepts on more than `numerator · |S|^(coins - 1)` coin tuples, the tables are `Good`,
and `span_of_good` applies to every record. -/
theorem sound_span (h2 : Char2 R) (hv : I.Valid) (S : List R) (hS : S.Nodup)
    (P : List R → List R → UniPoly R)
    (hacc : I.numerator * S.length ^ I.coins
      < ((tuples S I.coins).filter (I.accepts E P)).length * S.length) :
    ∃ a, I.Good E a :=
  Classical.byContradiction (fun hbad =>
    absurd (I.sound E h2 hv S hS P hbad) (Nat.not_le_of_gt hacc))

end Block

/-! ## Over a binary challenge tier -/

/-- `Cycle.sound` with the uniform draws of either binary challenge tier. -/
theorem Cycle.sound_field (F : Dsig.BinField.ChallengeField) [DecidableEq F.E] (I : Cycle F.E)
    (E : Nat → Nat → Nat → F.E) (hv : I.Valid) (acc : List F.E → Nat → F.E)
    (P : List F.E → List F.E → UniPoly F.E) (B : List F.E → Bool)
    (hB : ∀ u, B u = true → I.accepts E acc P u = true ∧ ¬ I.Good E acc (u.take I.ws.sum)) :
    ((tuples F.elems I.coins).filter B).length * 2 ^ F.bits
      ≤ I.numerator * (2 ^ F.bits) ^ I.coins := by
  have h := I.sound E F.char2 hv F.elems F.nodup_elems acc P B hB
  rwa [F.length_elems] at h

/-- `Block.sound` with the uniform draws of either binary challenge tier. -/
theorem Block.sound_field (F : Dsig.BinField.ChallengeField) [DecidableEq F.E] (I : Block F.E)
    (E : Nat → Nat → Nat → F.E) (hv : I.Valid) (P : List F.E → List F.E → UniPoly F.E)
    (hbad : ¬ ∃ a, I.Good E a) :
    ((tuples F.elems I.coins).filter (I.accepts E P)).length * 2 ^ F.bits
      ≤ I.numerator * (2 ^ F.bits) ^ I.coins := by
  have h := I.sound E F.char2 hv F.elems F.nodup_elems P hbad
  rwa [F.length_elems] at h

#assert_std_axioms tierCoverage_relabel Cycle.run_of_static Cycle.sound_run Block.span_of_good
  Block.sound_span Cycle.sound_field Block.sound_field

end Dsig.Piop.HotwireRows
