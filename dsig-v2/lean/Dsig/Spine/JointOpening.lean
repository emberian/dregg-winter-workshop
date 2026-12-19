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
2. *The code* (`EncLinear`, `CloseTo`, `JointAgree`). Words are jointly close to messages when
   they all agree with them on ONE common set of positions. `comb_agree`: the combination of
   jointly close words is then close to the combination of their messages, on the same set.
3. *Mutual correlated agreement* (`MutualAgreement`, a hypothesis with its error `εMCA`). For all but
   `εMCA` coins, every message close to the combination is the combination of a tuple of the joint
   list. Who discharges it: [CWYZ26] (Thm 4.10 family; `CWYZ26_AffineBaseFoldSound` is the
   per-fold form the opening already assumes; ArkLib's formalisation is the candidate). The
   numerator for `k` words (`mcaSumAt` with the list bound for `k` words) is not yet in
   `Dsig.ConcreteSecurity`.
4. *The claims* (`ClaimLinear`, `hbat`). Phase `p` ends with `L(m_p) = v_p`; the opening proves
   `L(u) = Σ_p coef(γ, p) v_p`. A tuple of the joint list with a false claim survives the
   combination for at most `B` coins, so `l · B` over the list. This is the second batching term over
   the same coins.
5. **`joint_claims_sound`** (proved here) composes 3, 4 and the single-word opening `hopen`
   (`binPcs_opening_sound` on the combined word). If every tuple of the joint list fails some phase's
   claim, the pairs on which the joint opening accepts are at most
   `((εMCA + l · B) · den + |C| · num) · |Y| / den`.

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

/-! ## The code, agreement, and the combination's codeword

A linear code is an encoding `enc` of message tables, linear (`EncLinear`). A word `w` agrees with
the message `u` on a set `S` of positions when `w x = enc u x` for every `x ∈ S`; it is close to
`u` (`CloseTo a w u`) when it agrees on a duplicate-free set of at least `a` positions. Words are
**jointly close** to messages `ms` (`JointAgree`) when they all agree with them on ONE common set:
what [CWYZ26] Thm 4.10 gives, and what makes the combination's codeword the combination's message
(`comb_agree`). -/

/-- The combination of message tables, entry by entry. -/
def combMsg (c : Nat → F) (ms : List (Nat → F)) : Nat → F := fun j => LinearBatch.comb c (ms.map fun m => m j)

/-- The encoding is linear: it carries a combination of messages to the combination of codewords. -/
def EncLinear (enc : (Nat → F) → Nat → F) : Prop :=
  ∀ (c : Nat → F) (ms : List (Nat → F)) (x : Nat), enc (combMsg c ms) x = combAt c (ms.map enc) x

/-- `w` agrees with the codeword of `u` on `S`. -/
def AgreeOn (enc : (Nat → F) → Nat → F) (S : List Nat) (w u : Nat → F) : Prop := ∀ x ∈ S, w x = enc u x

/-- `w` is close to the codeword of `u`: agreement on at least `a` distinct positions. -/
def CloseTo (enc : (Nat → F) → Nat → F) (a : Nat) (w u : Nat → F) : Prop :=
  ∃ S : List Nat, S.Nodup ∧ a ≤ S.length ∧ AgreeOn enc S w u

/-- The phase words `ws` agree with the messages `ms` on one common set of at least `a` positions. -/
def JointAgree (enc : (Nat → F) → Nat → F) (a : Nat) (ws ms : List (Nat → F)) : Prop :=
  ws.length = ms.length ∧ ∃ S : List Nat, S.Nodup ∧ a ≤ S.length ∧
    ∀ i (hi : i < ws.length) (hm : i < ms.length), AgreeOn enc S (ws[i]'hi) (ms[i]'hm)

theorem comb_congr_agree (c : Nat → F) : ∀ (ws vs : List (Nat → F)) (x : Nat), ws.length = vs.length →
    (∀ i (hi : i < ws.length) (hv : i < vs.length), (ws[i]'hi) x = (vs[i]'hv) x) →
    combAt c ws x = combAt c vs x
  | [], [], _, _, _ => rfl
  | w :: ws, v :: vs, x, hl, h => by
    unfold combAt
    simp only [List.map_cons, LinearBatch.comb]
    have h0 := h 0 (by simp) (by simp)
    simp only [List.getElem_cons_zero] at h0
    rw [h0]
    have ih := comb_congr_agree (fun i => c (i + 1)) ws vs x (by simpa using hl)
      (fun i hi hv => h (i + 1) (by simp; omega) (by simp; omega))
    unfold combAt at ih
    rw [ih]
  | [], _ :: _, _, hl, _ => by simp at hl
  | _ :: _, [], _, hl, _ => by simp at hl

/-- **The combination of jointly close words is close to the combination of their messages**, on
the same set: linearity of the code. -/
theorem comb_agree (enc : (Nat → F) → Nat → F) (hlin : EncLinear enc) (a : Nat) (ws ms : List (Nat → F))
    (h : JointAgree enc a ws ms) (c : Nat → F) : CloseTo enc a (combAt c ws) (combMsg c ms) := by
  obtain ⟨hl, S, hS, ha, hag⟩ := h
  refine ⟨S, hS, ha, fun x hx => ?_⟩
  rw [hlin]
  exact comb_congr_agree c ws (ms.map enc) x (by simpa using hl)
    (fun i hi hv => by simpa using hag i hi (by simpa using hv) x hx)

/-! ## The claims

Phase `p` ends its stages with a linear claim `L(m_p) = v_p` on its table's message at the common
point (`L` linear: the claim functional, e.g. the multilinear extension at the stage point). The
joint opening proves ONE claim, `L(u) = Σ_p coef(γ, p) v_p`, about a codeword `u` close to the
combination. The step back to every `v_p` has two parts.

1. *Mutual correlated agreement* (`MutualAgreement`, hypothesis). For all but `εMCA` coins,
   every message close to the combination is the combination of one tuple of the joint list:
   tuples of messages jointly close to the words, at most `l` of them by list decoding. This is
   [CWYZ26]'s mutual correlated agreement.
2. *Batching over the same coins* (`hbat`). For a tuple of the joint list whose claims are false
   (`L(ms_p) ≠ v_p` for some `p`), the combination `Σ coef(γ, p) L(ms_p)` equals
   `Σ coef(γ, p) v_p` for at most `B` coins. Union over the list gives `l · B`.

At every other coin, every list member of the combination fails the combined claim, and the
single-word opening (`hopen`) bounds acceptance by `num / den`. -/

/-- The claim functional is linear. -/
def ClaimLinear (L : (Nat → F) → F) : Prop :=
  ∀ (c : Nat → F) (ms : List (Nat → F)), L (combMsg c ms) = LinearBatch.comb c (ms.map L)

/-- **Mutual correlated agreement** (hypothesis, [CWYZ26]): for the words `ws` and their joint list
`jl`, the coins at which some message close to the combination is not the combination of a tuple
of `jl` are at most `εMCA`. -/
def MutualAgreement {C : Type} (Cs : List C) (coef : C → Nat → F) (enc : (Nat → F) → Nat → F) (a : Nat)
    (ws : List (Nat → F)) (jl : List (List (Nat → F))) (εMCA : Nat) : Prop :=
  (Cs.filter fun γ => @decide (∃ u, CloseTo enc a (combAt (coef γ) ws) u ∧ ∀ ms ∈ jl, u ≠ combMsg (coef γ) ms)
    (Classical.propDecidable _)).length ≤ εMCA

set_option linter.unusedSimpArgs false in
theorem length_filter_or {α : Type} (L : List α) (p q : α → Bool) :
    (L.filter fun x => p x || q x).length ≤ (L.filter p).length + (L.filter q).length := by
  induction L with
  | nil => simp
  | cons x L ih =>
    simp only [List.filter_cons]
    cases hp : p x <;> cases hq : q x <;>
      simp only [hp, hq, Bool.or_self, Bool.or_false, Bool.false_or, Bool.true_or, Bool.or_true, ite_true, ite_false,
        Bool.false_eq_true, List.length_cons] <;> omega

/-- **Soundness of the joint opening, claims included.** Words `ws` of the phases (each a fixed
function of the earlier transcript; the bound holds for every value of it), their joint list `jl`
(`l = jl.length` tuples), the phases' claimed values `vs` under the linear claim functional `L`,
coins `Cs` drawn after the last root, the single-word opening's coins `Ys` with verdict `acc γ y` on
the combined word and the combined claim `comb (coef γ) vs`.

If every tuple of the joint list fails some phase's claim (`hfalse`), the pairs on which the joint
opening accepts are at most `((εMCA + l · B) · den + |Cs| · num) · |Ys|` out of
`|Cs| · |Ys| · den`.

Who discharges each hypothesis:
- `hlinL`: the claim is a linear functional of the message;
- `hmca`: [CWYZ26] mutual correlated agreement, with the `k`-word numerator in
  `Dsig.ConcreteSecurity` (to be written);
- `hbat`: the batching coins (`LinearBatch.powers_bat`, `eq_bat`);
- `hopen`: the single-word opening on the combined word (`binPcs_opening_sound`: when every list
  member fails the claim, acceptance is rare). -/
theorem joint_claims_sound {C Y : Type} [DecidableEq F] (Cs : List C) (Ys : List Y) (coef : C → Nat → F)
    (enc : (Nat → F) → Nat → F) (a : Nat) (L : (Nat → F) → F) (hlinL : ClaimLinear L)
    (ws : List (Nat → F)) (jl : List (List (Nat → F))) (vs : List F)
    (εMCA B num den : Nat)
    (hmca : MutualAgreement Cs coef enc a ws jl εMCA)
    (hbat : ∀ ms ∈ jl, ms.map L ≠ vs →
      (Cs.filter fun γ => decide (LinearBatch.comb (coef γ) (ms.map L) = LinearBatch.comb (coef γ) vs)).length ≤ B)
    (hfalse : ∀ ms ∈ jl, ms.map L ≠ vs)
    (acc : C → Y → Bool)
    (hopen : ∀ γ ∈ Cs, (∀ u, CloseTo enc a (combAt (coef γ) ws) u → L u ≠ LinearBatch.comb (coef γ) vs) →
      (Ys.filter (acc γ)).length * den ≤ num * Ys.length) :
    ((coinPairs Cs Ys).filter fun p => acc p.1 p.2).length * den
      ≤ ((εMCA + jl.length * B) * den + Cs.length * num) * Ys.length := by
  let mcaBad : C → Bool := fun γ =>
    @decide (∃ u, CloseTo enc a (combAt (coef γ) ws) u ∧ ∀ ms ∈ jl, u ≠ combMsg (coef γ) ms) (Classical.propDecidable _)
  let batBad : C → Bool := fun γ =>
    jl.any fun ms => decide (LinearBatch.comb (coef γ) (ms.map L) = LinearBatch.comb (coef γ) vs)
  have hb : (Cs.filter batBad).length * 1 ≤ jl.length * B :=
    length_filter_any_mul_le Cs jl
      (fun ms γ => decide (LinearBatch.comb (coef γ) (ms.map L) = LinearBatch.comb (coef γ) vs)) 1 B
      (fun ms hms => by rw [Nat.mul_one]; exact hbat ms hms (hfalse ms hms))
  have h1 : (Cs.filter fun γ => mcaBad γ || batBad γ).length ≤ εMCA + jl.length * B := by
    have := length_filter_or Cs mcaBad batBad
    rw [Nat.mul_one] at hb
    have hm : (Cs.filter mcaBad).length ≤ εMCA := hmca
    omega
  refine two_stage_weighted_le Cs Ys (fun γ => mcaBad γ || batBad γ) (fun p => acc p.1 p.2)
    (εMCA + jl.length * B) num den h1 (fun γ hγ hgood => hopen γ hγ (fun u hu hv => ?_))
  simp only [Bool.or_eq_false_iff] at hgood
  obtain ⟨hm, hbt⟩ := hgood
  have hex : ∃ ms ∈ jl, u = combMsg (coef γ) ms := by
    refine Classical.byContradiction fun hno => ?_
    have : mcaBad γ = true :=
      @decide_eq_true _ (Classical.propDecidable _) ⟨u, hu, fun ms hms he => hno ⟨ms, hms, he⟩⟩
    rw [hm] at this; exact absurd this (by decide)
  obtain ⟨ms, hms, rfl⟩ := hex
  have : batBad γ = true := List.any_eq_true.mpr ⟨ms, hms, by rw [← hlinL]; exact decide_eq_true hv⟩
  rw [hbt] at this; exact absurd this (by decide)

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

#assert_std_axioms comb_agree joint_claims_sound jointQueryBytes_le_separate

end Dsig.Spine.JointOpening
