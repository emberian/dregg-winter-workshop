import Dsig.Spine.Batch
import Dsig.Spine.LinearBatch
import Dsig.Tactics.StdAxioms

/-!
# `Dsig.Spine.JointOpening` — one opening for tables committed in different phases

The machine (`~/.dww-xbus/machine/design.md` section 4.10) commits in phases. Phase 1 is the
witness table. A later phase commits an auxiliary table (BitZ's partial sums, an accumulator)
after the challenges it depends on, so its root is absorbed after earlier roots and earlier
challenges. Every phase's claims go through the linear stage on that phase's table. The phases'
tables are then opened TOGETHER: after the last root, coins `γ` are drawn and ONE BaseFold opening
runs on the combined word `u = Σ_p coef(γ, p) · w_p`. That means one final polynomial, one grinding
site, and query indices shared by every tree. A later phase then costs its committed bits plus one
Merkle path per query (`jointQueryBytes`), not a second opening.

**The argument, and which part this module proves.**

1. *Words are fixed before `γ`.* A later phase's table may depend on earlier challenges, so it is
   a function of the transcript prefix. The coins `γ` come after the last root, so at the time
   `γ` is drawn every phase's word is a fixed function of fixed data. Everything below holds for
   every value of the earlier challenges. The adaptivity across phases costs nothing here; it is
   paid where those earlier challenges are used, by the stages' own soundness.
2. *Correlated agreement* (`CorrelatedAgreement`, a hypothesis with its error numerator). If the
   words are not jointly close to the code, a random combination is close for at most `εCA` of the
   coins. One combination of `k` words adds a correlated-agreement term for the extra words.
   Who discharges it: the proximity accounting. Today that is `CWYZ26_AffineBaseFoldSound`, the
   per-fold mutual correlated agreement in `Dsig.Spine.Batch`, which the binary BaseFold opening
   already assumes for its affine folds; [CWYZ26] Thm 4.10 covers combinations of any number of
   words, and ArkLib's formalisation is the candidate discharge. The numerator for `k` words is
   `Dsig.ConcreteSecurity.BinPcsAffine`'s `mcaSumAt` with the list bound for `k` words; that
   accounting entry is not yet written.
3. *One opening of the combination* (`hopen`). For a coin at which the combination is far, the
   single-word opening accepts on at most `num / den` of its coins. Who discharges it:
   `binPcs_opening_sound` on the combined word, with its `CWYZ26` and query-phase hypotheses.
4. **`joint_opening_sound`** (proved here) composes 2 and 3. If the phase words are not jointly
   close, the (combination coin, opening coin) pairs on which the joint opening accepts are at
   most `(εCA · den + |C| · num) · |Y| / den`. The proof goes through
   `Batch.two_stage_weighted_le`.

**Different sizes.** A phase table on fewer variables does not enter the combination
at full size. A word of `2^v` symbols on its own domain joins the combined fold at the level where
the fold has shrunk the combined word to `2^v` symbols: BaseFold's staggered batching, the
opening's counterpart of the stage's zero-suffix selector. The obligation, for the Lean model of the fold, is
that entering at level `ℓ` equals entering at level 0 with the word's evaluation table extended by
zero coefficients above `2^v`. The extension is the larger code's codeword of the same polynomial,
since a polynomial with fewer coefficients is one of the larger code with zero high coefficients.
It is not yet stated in Lean: it is a fact about the additive-FFT encoding (`pcs.rs`
`encode_stage`), to be proved against the Lean model of the fold.

**Hiding.** Each phase table carries its own masks (its uniform rows and pads), so the combination
of masked words is masked. Whether a combination of masks hides the combined stage-0 fibers is a
statement for the hiding simulator (`pcs_uniform`'s general-position argument), not written here.

What this module does NOT state: the BaseFold query phase over the combined word (point 3 is a
hypothesis); the Merkle binding per tree (one collision event per tree, union bound); Fiat–Shamir.
-/

namespace Dsig.Spine.JointOpening

open Dsig.Piop Dsig.Spine CommRingOps LawfulCommRing

set_option autoImplicit false

variable {F : Type} [LawfulCommRing F]

/-- The combination `Σ_p c p · w_p` at one position (words already at the combined size). -/
def combAt (c : Nat → F) (ws : List (Nat → F)) (x : Nat) : F :=
  LinearBatch.comb c (ws.map fun w => w x)

/-- **Correlated agreement**, as the opening's hypothesis about the code: for the words `ws`, if
`close (combAt (coef γ) ws)` holds for more than `εCA` of the coins `Cs`, the words are jointly
close (`jointClose ws`: one agreement set on which every word agrees with a codeword). `close` and
`jointClose` are the code's proximity predicates at the opening's distance. -/
def CorrelatedAgreement {C : Type} (Cs : List C) (coef : C → Nat → F)
    (close : (Nat → F) → Prop) [∀ u, Decidable (close u)] (jointClose : List (Nat → F) → Prop) (εCA : Nat)
    (ws : List (Nat → F)) : Prop :=
  ¬ jointClose ws → (Cs.filter fun γ => decide (close (combAt (coef γ) ws))).length ≤ εCA

/-- **Soundness of the joint opening.** Phase words `ws` (each a fixed function of the earlier
transcript, which this statement holds for every value of), combination coins `Cs` drawn after the
last root, the single-word opening's coins `Y` with verdict `acc γ y` on the combined word at `γ`.
If the words are not jointly close, then whenever correlated agreement (`hca`) bounds the coins
whose combination is close by `εCA`, and the single opening (`hopen`) accepts a far combination on
at most `num / den` of `Y`, the joint opening accepts on at most `(εCA · den + |Cs| · num) · |Y|`
pairs, out of `|Cs| · |Y| · den`.

Who discharges each hypothesis:
- `hca`: [CWYZ26] Thm 4.10, the `CWYZ26_AffineBaseFoldSound` family;
- `hopen`: `binPcs_opening_sound` on the combined word;
- `hfar`: the case being bounded (the complement is the honest case, where every word is close and
  the claims are those of the close codewords). -/
theorem joint_opening_sound {C Y : Type} (Cs : List C) (Ys : List Y) (coef : C → Nat → F)
    (close : (Nat → F) → Prop) [∀ u, Decidable (close u)] (jointClose : List (Nat → F) → Prop)
    (εCA num den : Nat) (ws : List (Nat → F))
    (hca : CorrelatedAgreement Cs coef close jointClose εCA ws) (hfar : ¬ jointClose ws)
    (acc : C → Y → Bool)
    (hopen : ∀ γ ∈ Cs, ¬ close (combAt (coef γ) ws) →
      (Ys.filter (acc γ)).length * den ≤ num * Ys.length) :
    ((coinPairs Cs Ys).filter fun p => acc p.1 p.2).length * den ≤ (εCA * den + Cs.length * num) * Ys.length := by
  have h1 : (Cs.filter fun γ => decide (close (combAt (coef γ) ws))).length ≤ εCA := hca hfar
  exact two_stage_weighted_le Cs Ys (fun γ => decide (close (combAt (coef γ) ws))) (fun p => acc p.1 p.2)
    εCA num den h1 (fun γ hγ hgood => hopen γ hγ (fun hc => by simp [hc] at hgood))

/-! ## The cost line -/

/-- Query-phase bytes of a joint opening of `phases` trees: each query opens one fiber of `fiber`
bytes and one path of `path` bytes in EVERY phase's tree, plus the shared later-stage fibers and the
one final polynomial. A second phase therefore costs its committed bits at commitment and one
fiber plus one path per query here, not a second final polynomial or grinding site. -/
def jointQueryBytes (queries phases fiber path laterFibers finalPoly : Nat) : Nat :=
  queries * (phases * (fiber + path) + laterFibers) + finalPoly

/-- Against separate openings (`phases` full openings), the joint opening saves `phases - 1`
final polynomials and later-stage fiber sets. -/
theorem jointQueryBytes_le_separate (q k f p l fp : Nat) (hk : 1 ≤ k) :
    jointQueryBytes q k f p l fp ≤ k * jointQueryBytes q 1 f p l fp := by
  unfold jointQueryBytes
  have e1 : q * (k * (f + p) + l) = k * (q * (f + p)) + q * l := by
    rw [Nat.mul_add, Nat.mul_left_comm]
  have e2 : k * (q * (1 * (f + p) + l) + fp) = k * (q * (f + p)) + k * (q * l) + k * fp := by
    rw [Nat.one_mul, Nat.mul_add, Nat.mul_add, Nat.mul_add]
  have h1 : q * l ≤ k * (q * l) := Nat.le_mul_of_pos_left _ (by omega)
  have h2 : fp ≤ k * fp := Nat.le_mul_of_pos_left _ (by omega)
  rw [e1, e2]
  omega

#assert_std_axioms joint_opening_sound jointQueryBytes_le_separate

end Dsig.Spine.JointOpening
