/-
# `Dsig.Spine.LinearOpening` — the linear batch composed with the `BinPcs` opening

The slab's verifier runs the coprocessors, then the linear batch (`Dsig.Spine.LinearBatch`) of
every linear claim they returned, which ends in one claim `m~(ρ) = e` on the committed table,
then one `BinPcs` opening of that claim (`Dsig.Spine.Batch.binPcs_opening_sound`).

`linear_binPcs_sound`: if, for every table in the committed word's list (`tables`, the list
`binPcs_opening_sound` is stated for), some linear claim is false, the coins
`((g, ρ), opening coins)` on which the batch and the opening both accept are at most

    l (B |S| + |C| · 2n) |S|^n / |S| · |Y|  +  |C| |S|^n · ε · |Y|

of the `|C| |S|^n · |Y|`, `l` the list's length, `ε = binPcsSoundnessError p l 1` the opening's
error for one claim, `Y` the opening's coins: as fractions, `l (B/|C| + 2n/|S|) + ε`. A pair `(g, ρ)`
either makes the reduced claim true of some listed table while the batch accepts (each table
alone at most `linear_batch_sound`'s count, `length_filter_any_mul_le` over the list), or the one
claim the opening receives is false of every listed table and the opening's bound applies to it.

The opening's prover strategy and the list's members (whose true sums depend on the claim) are
functions of `(g, ρ)`; their tables are the same list at every `(g, ρ)` (`hmem`). `spine` form:
`linear_spine_binPcs_sound` takes coprocessor contracts per listed table instead of `hfalse`.

**The Rust this describes.** `crates/dsig-slab/src/slab.rs`, `SlabProver::open_linear` and
`SlabVerifier::finish_linear`: `claim_batch::prove_claim_batch_linear` /
`verify_claim_batch_linear` over the point claims and the linear claims, then one
`pcs::open_bound` / `pcs::verify_bound` of the reduced claim. The ordinary ending
(`SlabProver::open`, point claims only) is the same composition with `ClaimBatch.claim_batch_sound`
in place of the linear batch (`LinearBatch.claim_batch_sound_of_linear`).

**Not proved here.** The claim list is fixed: a claim whose weight depends on coins drawn before
the batch (the wiring's `r`) is covered for the batch alone by
`Dsig.Spine.WiringLinear.wiring_linear_batch_sound`, and its composition with the opening (a third
coin stage over `r`) is stated nowhere. The receivers are the model ones (`LinearBatch.accepts`,
`binPcs_opening_sound`'s): that `verify_claim_batch_linear`, which checks weights carried beside
the proof against its own Rust evaluations, is that model is not a theorem, and neither is the
Fiat-Shamir step.
-/
import Dsig.Spine.LinearBatch

namespace Dsig.Spine.LinearOpening

open Dsig.Piop Dsig.Category Dsig.Spine Dsig.Spine.ClaimBatch Dsig.Spine.LinearBatch
open Dsig.BinField Dsig.Crypto.RingSwitchSubfield Dsig.ConcreteSecurity
open Dsig.Piop.Twist hiding mle
open CommRingOps LawfulCommRing

set_option autoImplicit false

local notation "E" => BinExt320

/-- A fraction of a positive count bound, cleared: `k / d ≤ ε` gives `k ε.den ≤ ε.num d`. -/
theorem ofDiv_le_cleared {k d : Nat} (hd : 0 < d) {ε : Frac} (h : Frac.ofDiv k d ≤ ε) :
    k * ε.den ≤ ε.num * d := by
  unfold Frac.ofDiv at h
  split at h
  · exact (Frac.le_def _ _).mp h
  · next h' => exact absurd hd h'

/-- **A batch, then an opening of what it reduced to.** Coins `x ∈ X` of the batch, then `y ∈ Y`
of the opening. If for each listed `t` the batch accepts with `t`'s reduced claim true on at most
`Nb / Sl` of `X`, and at every `x` where the batch accepts and no listed reduced claim is true the
opening accepts on at most `num / den` of `Y`, both accept on at most
`(|tables| Nb / Sl + |X| num / den) |Y|` pairs. -/
theorem batch_then_open {A Bt M : Type} (X : List A) (Y : List Bt) (tables : List M)
    (accB : A → Bool) (reducedTrue : M → A → Bool) (ver : A → Bt → Bool) (num den Sl Nb : Nat)
    (hbatch : ∀ t ∈ tables, (X.filter fun x => accB x && reducedTrue t x).length * Sl ≤ Nb)
    (hopen : ∀ x ∈ X, accB x = true → (∀ t ∈ tables, reducedTrue t x = false) →
      (Y.filter (ver x)).length * den ≤ num * Y.length) :
    ((coinPairs X Y).filter fun xy => accB xy.1 && ver xy.1 xy.2).length * (den * Sl)
      ≤ (tables.length * Nb * den + X.length * Sl * num) * Y.length := by
  let bad₁ : A → Bool := fun x => tables.any fun t => accB x && reducedTrue t x
  have hbad : (X.filter bad₁).length * Sl ≤ tables.length * Nb :=
    length_filter_any_mul_le X tables (fun t x => accB x && reducedTrue t x) Sl Nb hbatch
  have h2 : ∀ x ∈ X, bad₁ x = false →
      (Y.filter fun y => (fun xy : A × Bt => accB xy.1 && ver xy.1 xy.2) (x, y)).length * den
        ≤ num * Y.length := by
    intro x hx hb
    cases hacc : accB x with
    | false =>
      have : (Y.filter fun y => (fun xy : A × Bt => accB xy.1 && ver xy.1 xy.2) (x, y)) = [] :=
        List.filter_eq_nil_iff.mpr fun y _ => by simp [hacc]
      rw [this]; simp
    | true =>
      have hnone : ∀ t ∈ tables, reducedTrue t x = false := by
        intro t ht
        cases hr : reducedTrue t x with
        | false => rfl
        | true =>
          have : bad₁ x = true := List.any_eq_true.mpr ⟨t, ht, by simp [hacc, hr]⟩
          rw [hb] at this; exact absurd this (by decide)
      have hc : (Y.filter fun y => (fun xy : A × Bt => accB xy.1 && ver xy.1 xy.2) (x, y)) = Y.filter (ver x) :=
        List.filter_congr fun y _ => by simp [hacc]
      rw [hc]
      exact hopen x hx hacc hnone
  have h := two_stage_weighted_le X Y bad₁ (fun xy => accB xy.1 && ver xy.1 xy.2)
    (X.filter bad₁).length num den (Nat.le_refl _) h2
  have h' := Nat.mul_le_mul_right Sl h
  calc ((coinPairs X Y).filter fun xy => accB xy.1 && ver xy.1 xy.2).length * (den * Sl)
      = (((coinPairs X Y).filter fun xy => accB xy.1 && ver xy.1 xy.2).length * den) * Sl := by
        rw [Nat.mul_assoc]
    _ ≤ ((X.filter bad₁).length * den + X.length * num) * Y.length * Sl := h'
    _ = ((X.filter bad₁).length * Sl * den + X.length * Sl * num) * Y.length := by
        rw [Nat.add_mul, Nat.add_mul, Nat.add_mul]; ac_rfl
    _ ≤ (tables.length * Nb * den + X.length * Sl * num) * Y.length :=
        Nat.mul_le_mul_right _ (Nat.add_le_add_right (Nat.mul_le_mul_right _ hbad) _)

/-- **The linear batch and the `BinPcs` opening of its one reduced claim.** See the module
documentation. Hypotheses: `hbat` (batching coins), `hev` (each claim's evaluator is its weight's
extension), `hfalse` (every listed table fails some claim), and the hypotheses of
`binPcs_opening_sound` at the one claim `(ρ, e g ρ)` for every `(g, ρ)`: `hmem`, `hhonest`, `hbf`,
`hnocoll`. -/
theorem linear_binPcs_sound (p : BinPcsShape) {C : Type} (Cs : List C) (coef : C → Nat → E) (B : Nat)
    (claims : List (WClaim E × (List E → E)))
    (hbat : ∀ (a b : List E), a.length = claims.length → b.length = claims.length → a ≠ b →
      (Cs.filter fun g => decide (comb (coef g) a = comb (coef g) b)).length ≤ B)
    (hev : ∀ c ∈ claims, ∀ ρ : List E, ρ.length = 6 + p.wordVars → mle ρ c.1.w = c.2 ρ)
    (tables : List (Nat → GF2_64))
    (hfalse : ∀ t ∈ tables, ∃ c ∈ claims, ¬ c.1.Holds (6 + p.wordVars) (committedBitTable t))
    (P : C → List E → UniPoly E) (e : C → List E → E)
    (laneEvals : C → List E → Nat → Nat → E)
    (ringP : C → List E → E → E → List (E × E) → UniPoly E × UniPoly E)
    (finalOf : C → List E → E → E → List (E × E) → List E)
    (finalEval : List E → List E → E)
    (wEval : C → List E → E → E → List E → E)
    (baseFoldAccepts : E → E → List (E × E) → List E → List Nat → Bool)
    (merkleCollision : Prop) (members : C → List E → List (BinPcsMember bin320))
    (hmem : ∀ g ρ, (members g ρ).map BinPcsMember.wTable = tables)
    (hhonest : ∀ g ρ, ∀ m ∈ members g ρ, m.Honest p [(ρ, e g ρ)] none finalEval (wEval g ρ))
    (hbf : ∀ g ρ η α, CWYZ26_AffineBaseFoldSound bin320 p (baseFoldAccepts η α)
      ((members g ρ).map BinPcsMember.trueFinal) merkleCollision)
    (hnocoll : ¬ merkleCollision) :
    let S := BinExt320.elems
    let n := 6 + p.wordVars
    let X := coinPairs Cs (tuples S n)
    let Y := coinPairs (coinPairs S S)
      (coinPairs (tuples (coinPairs S S) p.wordVars) (words p.numFibers p.queries))
    let ε := binPcsSoundnessError 320 p tables.length 1
    let acc := (coinPairs X Y).filter fun xy =>
      accepts coef (claims.map Prod.fst) P e (fun g ρ => comb (coef g) (claims.map fun c => c.2 ρ))
          xy.1.1 xy.1.2 &&
        binPcsVerifyAt bin320 p [(xy.1.2, e xy.1.1 xy.1.2)] none (laneEvals xy.1.1 xy.1.2) (ringP xy.1.1 xy.1.2)
          (finalOf xy.1.1 xy.1.2) finalEval (wEval xy.1.1 xy.1.2) baseFoldAccepts
          xy.2.1.1 xy.2.1.2 xy.2.2.1 xy.2.2.2
    acc.length * (ε.den * S.length)
      ≤ (tables.length * ((B * S.length + Cs.length * (n * 2)) * S.length ^ n) * ε.den
          + X.length * S.length * ε.num) * Y.length := by
  intro S n X Y ε acc
  have hS : 0 < S.length := by
    show 0 < BinExt320.elems.length
    rw [BinExt320.length_elems]; exact Nat.two_pow_pos 320
  have hYpos : 0 < Y.length := by
    have hW : 0 < (words p.numFibers p.queries).length := by
      rw [length_words]; exact Nat.pow_pos (Nat.two_pow_pos _)
    show 0 < (coinPairs (coinPairs S S)
      (coinPairs (tuples (coinPairs S S) p.wordVars) (words p.numFibers p.queries))).length
    rw [length_coinPairs, length_coinPairs, length_coinPairs, length_tuples_eq, length_coinPairs]
    exact Nat.mul_pos (Nat.mul_pos hS hS) (Nat.mul_pos (Nat.pow_pos (Nat.mul_pos hS hS)) hW)
  exact batch_then_open X Y tables
    (fun x => accepts coef (claims.map Prod.fst) P e (fun g ρ => comb (coef g) (claims.map fun c => c.2 ρ)) x.1 x.2)
    (fun t x => decide (mle x.2 (committedBitTable t) = e x.1 x.2))
    (fun x c => binPcsVerifyAt bin320 p [(x.2, e x.1 x.2)] none (laneEvals x.1 x.2) (ringP x.1 x.2)
      (finalOf x.1 x.2) finalEval (wEval x.1 x.2) baseFoldAccepts c.1.1 c.1.2 c.2.1 c.2.2)
    ε.num ε.den S.length ((B * S.length + Cs.length * (n * 2)) * S.length ^ n)
    (fun t ht => linear_batch_sound_evals Cs S BinExt320.nodup_elems n (committedBitTable t) claims
      coef B hbat hev (hfalse t ht) P e)
    (fun x hx hacc hnone => by
      have hρlen : x.2.length = 6 + p.wordVars := by
        obtain ⟨_, _, hρ⟩ := List.mem_flatMap.mp hx
        obtain ⟨ρ', hρ', rfl⟩ := List.mem_map.mp hρ
        exact mem_tuples_length S n ρ' hρ'
      have hfalseM : ∀ m ∈ members x.1 x.2, ∃ cl ∈ [(x.2, e x.1 x.2)],
          ¬ Claim.Holds (committedBitTable m.wTable) cl := by
        intro m hm
        refine ⟨(x.2, e x.1 x.2), List.mem_singleton.mpr rfl, fun hh => ?_⟩
        have ht : m.wTable ∈ tables := by rw [← hmem x.1 x.2]; exact List.mem_map.mpr ⟨m, hm, rfl⟩
        have := hnone m.wTable ht
        rw [decide_eq_false_iff_not] at this
        exact this hh
      have hop := binPcs_opening_sound bin320 p [(x.2, e x.1 x.2)] none (fun cl hcl => by
          rw [List.mem_singleton.mp hcl]; exact hρlen)
        (laneEvals x.1 x.2) (ringP x.1 x.2) (finalOf x.1 x.2) finalEval (wEval x.1 x.2) baseFoldAccepts
        merkleCollision (members x.1 x.2) (hhonest x.1 x.2) (fun η α => hbf x.1 x.2 η α) (fun m hm => Or.inl (hfalseM m hm)) hnocoll
      have hlen : (members x.1 x.2).length = tables.length := by
        rw [← hmem x.1 x.2, List.length_map]
      rw [hlen, List.length_singleton] at hop
      exact ofDiv_le_cleared hYpos hop)

/-- **The spine over linear claims, through the batch and the opening.** `linear_binPcs_sound`
with `hfalse` from the coprocessors: for every listed table, each coprocessor's relation follows
from its linear claims being true of that table (`contract`), and some relation fails. -/
theorem linear_spine_binPcs_sound (p : BinPcsShape) {C : Type} (Cs : List C) (coef : C → Nat → E) (B : Nat)
    (cops : List (LinCoprocessor E))
    (hbat : ∀ (a b : List E), a.length = (allLin cops).length → b.length = (allLin cops).length → a ≠ b →
      (Cs.filter fun g => decide (comb (coef g) a = comb (coef g) b)).length ≤ B)
    (hev : ∀ c ∈ allLin cops, ∀ ρ : List E, ρ.length = 6 + p.wordVars → mle ρ c.1.w = c.2 ρ)
    (tables : List (Nat → GF2_64))
    (contract : ∀ t ∈ tables, ∀ c ∈ cops,
      (∀ cl ∈ c.claims, cl.1.Holds (6 + p.wordVars) (committedBitTable t)) → c.relation)
    (failed : ∃ c ∈ cops, ¬ c.relation)
    (P : C → List E → UniPoly E) (e : C → List E → E)
    (laneEvals : C → List E → Nat → Nat → E)
    (ringP : C → List E → E → E → List (E × E) → UniPoly E × UniPoly E)
    (finalOf : C → List E → E → E → List (E × E) → List E)
    (finalEval : List E → List E → E)
    (wEval : C → List E → E → E → List E → E)
    (baseFoldAccepts : E → E → List (E × E) → List E → List Nat → Bool)
    (merkleCollision : Prop) (members : C → List E → List (BinPcsMember bin320))
    (hmem : ∀ g ρ, (members g ρ).map BinPcsMember.wTable = tables)
    (hhonest : ∀ g ρ, ∀ m ∈ members g ρ, m.Honest p [(ρ, e g ρ)] none finalEval (wEval g ρ))
    (hbf : ∀ g ρ η α, CWYZ26_AffineBaseFoldSound bin320 p (baseFoldAccepts η α)
      ((members g ρ).map BinPcsMember.trueFinal) merkleCollision)
    (hnocoll : ¬ merkleCollision) :
    let S := BinExt320.elems
    let n := 6 + p.wordVars
    let X := coinPairs Cs (tuples S n)
    let Y := coinPairs (coinPairs S S)
      (coinPairs (tuples (coinPairs S S) p.wordVars) (words p.numFibers p.queries))
    let ε := binPcsSoundnessError 320 p tables.length 1
    let acc := (coinPairs X Y).filter fun xy =>
      accepts coef ((allLin cops).map Prod.fst) P e
          (fun g ρ => comb (coef g) ((allLin cops).map fun c => c.2 ρ)) xy.1.1 xy.1.2 &&
        binPcsVerifyAt bin320 p [(xy.1.2, e xy.1.1 xy.1.2)] none (laneEvals xy.1.1 xy.1.2) (ringP xy.1.1 xy.1.2)
          (finalOf xy.1.1 xy.1.2) finalEval (wEval xy.1.1 xy.1.2) baseFoldAccepts
          xy.2.1.1 xy.2.1.2 xy.2.2.1 xy.2.2.2
    acc.length * (ε.den * S.length)
      ≤ (tables.length * ((B * S.length + Cs.length * (n * 2)) * S.length ^ n) * ε.den
          + X.length * S.length * ε.num) * Y.length :=
  linear_binPcs_sound p Cs coef B (allLin cops) hbat hev tables
    (fun t ht => Classical.byContradiction fun hno => by
      obtain ⟨c, hc, hrel⟩ := failed
      apply hrel
      apply contract t ht c hc
      intro cl hcl
      exact Classical.byContradiction fun hn => hno ⟨cl, List.mem_flatMap.mpr ⟨c, hc, hcl⟩, hn⟩)
    P e laneEvals ringP finalOf finalEval wEval baseFoldAccepts merkleCollision members hmem hhonest hbf hnocoll

end Dsig.Spine.LinearOpening
