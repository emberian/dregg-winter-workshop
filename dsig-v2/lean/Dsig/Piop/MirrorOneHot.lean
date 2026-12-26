-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Piop.PointerLinkRust
import Dsig.Piop.TwistSharedRed
import Dsig.BinField.ChallengeField
import Dsig.Crypto.RmfeBinExt320
import Dsig.Tactics.KernelDecide
import Dsig.Tactics.StdAxioms
import Dsig.Tooth

/-!
# Hotwire's mirror check (ePrint 2026/3226, §4)

`PointerLinkMirror` separates an arbitrary field-valued bad row on a three-point grid.
Here we use that witness to characterize the polynomial identity for bit vectors, including
over the prime field, where testing only field elements loses the converse.

The model of `dsig-slab/src/twist/one_hot.rs` (`MirrorOneHotCo`) uses one degree-three
sum-check for all rows and chunks. Its initial claim is
`Σ_i α_i π(r_i)` and its terminal claim uses two openings per chunk of the same
table. The table must be fixed before the challenge points and independent weights.
The theorem assumes true openings and interactive uniform challenges.
-/

namespace Dsig.Piop.MirrorOneHot

set_option autoImplicit false

open Dsig.Piop Dsig.Piop.Twist Dsig.Piop.PointerLink CommRingOps LawfulCommRing
open Dsig.Crypto.RmfeBinExt320

/-- The first `2^w` bits are the indicator of `y`. -/
def AtIndex (e : Nat → Bool) (w y : Nat) : Prop :=
  y < 2 ^ w ∧ ∀ j, j < 2 ^ w → e j = decide (j = y)

/-- A unique index, with the same low-bit-first convention as `mle`. -/
def UniqueIndex (e : Nat → Bool) (w : Nat) : Prop :=
  ∃ y, AtIndex e w y ∧ ∀ z, AtIndex e w z → z = y

theorem uniqueIndex_of_oneHot {R : Type} [LawfulIntegralDomain R] {e : Nat → Bool} {w : Nat}
    (h : OneHot (fun j => (bitVal (e j) : R)) w) : UniqueIndex e w := by
  obtain ⟨y, hy, he⟩ := h
  have hat : AtIndex e w y := ⟨hy, fun j hj => Wide.bitVal_inj (he j hj)⟩
  refine ⟨y, hat, fun z hz => ?_⟩
  exact of_decide_eq_true (by rw [← hat.2 z hz.1, hz.2 z hz.1]; simp)

theorem oneHot_of_uniqueIndex {R : Type} [LawfulCommRing R] {e : Nat → Bool} {w : Nat}
    (h : UniqueIndex e w) : OneHot (fun j => (bitVal (e j) : R)) w := by
  obtain ⟨y, ⟨hy, he⟩, _⟩ := h
  exact ⟨y, hy, fun j hj => congrArg bitVal (he j hj)⟩

/-- Equality as polynomials over 𝔽₂ by the universal property. Substitute into
*every* commutative 𝔽₂-algebra (in particular the polynomial ring itself). -/
def PolynomialIdentity (e : Nat → Bool) (w : Nat) : Prop :=
  ∀ (R : Type) [LawfulCommRing R], Char2 R → ∀ x : List R, x.length = w →
    mul (mle (fun j => bitVal (e j)) x) (mle (fun j => bitVal (e j)) (mirrorPt x)) = piW x

/-- Lemma 4.1. A single extension containing a third element suffices for the
reverse implication. In the forward construction, substitution works in every ring. -/
theorem polynomial_iff (e : Nat → Bool) (w : Nat) :
    PolynomialIdentity e w ↔ UniqueIndex e w := by
  constructor
  · intro h
    have h2 : Char2 F2_5 := by kernel_decide
    apply uniqueIndex_of_oneHot (R := F2_5)
    apply (mirror_identity_iff h2 F2_5.Y (by kernel_decide) (by kernel_decide) _ w).mpr
    intro x hx
    exact (LawfulIntegralDomain.sub_eq_zero_iff _ _).mpr
      (h F2_5 h2 x (tuples_length _ w x hx))
  · intro h R _ _ x hx
    exact mirror_identity_onehot _ x (oneHot_of_uniqueIndex (by rw [hx]; exact h))

/-- The Schwartz–Zippel bound for the actual equality. The count is cross-multiplied
by the sample size, including at `w = 0`. The entries need not be known bits. -/
theorem mirror_count {R : Type} [LawfulIntegralDomain R] [DecidableEq R]
    (h2 : Char2 R) (S : List R) (hS : S.Nodup) (e : Nat → R) (w : Nat) (hbad : ¬ OneHot e w) :
    ((tuples S w).filter (fun x => decide
      (mul (mle e x) (mle e (mirrorPt x)) = piW x))).length * S.length
      ≤ 2 * w * S.length ^ w := by
  simpa only [mirrorDefect, LawfulIntegralDomain.sub_eq_zero_iff] using mirror_rejects h2 S hS e w hbad

/-- For the complete tier field, the fraction of points passing is at most `2w / 2^bits`. -/
theorem mirror_count_field (F : Dsig.BinField.ChallengeField) [DecidableEq F.E]
    (e : Nat → Bool) (w : Nat) (hbad : ¬ UniqueIndex e w) :
    ((tuples F.elems w).filter (fun x => decide
      (mul (mle (fun j => bitVal (e j)) x)
        (mle (fun j => bitVal (e j)) (mirrorPt x)) = piW x))).length * 2 ^ F.bits
      ≤ 2 * w * (2 ^ F.bits) ^ w := by
  have h := mirror_count F.char2 F.elems F.nodup_elems (fun j => bitVal (e j)) w
    (fun h => hbad (uniqueIndex_of_oneHot h))
  rwa [F.length_elems] at h

/-- At the same non-Boolean point, both `00` and `11` fail and `01` passes. -/
#tooth tooth_zero_and_two_refused :
    mirrorDefect (fun _ => zero) [F2_5.Y] ≠ zero ∧
    mirrorDefect (fun _ => one) [F2_5.Y] ≠ zero ∧
    mirrorDefect (ind 0) [F2_5.Y] = zero := by kernel_decide

#assert_std_axioms polynomial_iff mirror_count mirror_count_field tooth_zero_and_two_refused

/-! ## One cubic sum-check for all records and chunks

`E i g v` is entry `v` of chunk `i` on record `g`. A slot uses the slice
`[shift i, shift i + width i)` of the shared lookup point. Slices may overlap.
The prover sees `r, τ, α` before the rounds begin. -/

section Batch

open Dsig.Piop.Twist.Shared (prodWith evalTerms_eq evalMle_eq evalWith_range
  sumTo_scale affine_zero_count)

variable {R : Type} [LawfulIntegralDomain R]

/-- The verifier in `dsig-slab/src/twist/one_hot.rs` complements coordinates
with addition. The pointer-link and shared Twist defects then coincide. -/
theorem mirrorPt_char2 (h2 : Char2 R) (x : List R) : mirrorPt x = x.map (add one) := by
  simp only [mirrorPt, sub_char2 h2]

theorem shared_defect (h2 : Char2 R) (a : Nat → R) (x : List R) :
    Shared.mirDef a x = mirrorDefect a x := by
  rw [Shared.mirDef, mirrorDefect, mirrorPt_char2 h2, sub_char2 h2, ← mirrorPiRs_eq h2]
  rfl

/-- `mirror_tables` only builds one equality table. Reading it backwards gives
the equality weights at the verifier's reflected point, even for width zero. -/
theorem reversed_weights (h2 : Char2 R) (x : List R) (j : Nat) (hj : j < 2 ^ x.length) :
    eqTab (x.map (add one)) j = eqTab x (2 ^ x.length - 1 - j) := by
  rw [← Shared.mle_ind _ _ (by simpa using hj), Shared.mle_flip h2,
    ← Shared.mle_ind _ _ (by omega)]
  apply mle_congr
  intro k hk
  exact congrArg bitVal (decide_eq_decide.mpr (by omega))

/-- A chunk evaluated first in its entry coordinates and then over the records. -/
def opening (A : Nat → Nat → R) (x z : List R) : R :=
  mle (fun g => mle (A g) x) z

/-- Ordinary point opening of a single committed table, with entry bits low. -/
theorem opening_flat (A : Nat → R) (x z : List R) :
    opening (fun g v => A (v + 2 ^ x.length * g)) x z = mle A (x ++ z) :=
  (mle_append x z A).symm

variable (E : Nat → Nat → Nat → R) (width shift : Nat → Nat) (Q : Nat)

/-- The two linear forms use the same slice and the same table. -/
def terms (r τ α : List R) : List (Term R) :=
  (List.range Q).map fun i =>
    let x := (r.drop (shift i)).take (width i)
    (α.getD i zero, [Factor.full (eqTab τ),
      Factor.full (fun g => mle (E i g) x), Factor.full (fun g => mle (E i g) (mirrorPt x))])

theorem terms_valid (r τ α : List R) : TermsValid (terms E width shift Q r τ α) := by
  intro t ht f hf
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl <;> exact Factor.full_valid _

theorem terms_degree (r τ α : List R) :
    ∀ t, t ∈ terms E width shift Q r τ α → ∀ j, termDeg t j ≤ 3 := by
  intro t ht j
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp ht
  exact List.length_filter_le _ _

/-- The verifier's public right-hand side. -/
def target (r α : List R) : R :=
  sumTo (fun i => mul (α.getD i zero) (piW ((r.drop (shift i)).take (width i)))) Q

/-- The final claim needs two point evaluations per slot. -/
def terminal (r τ α z : List R) : R :=
  mul (eqPoints τ z) (sumTo (fun i =>
    let x := (r.drop (shift i)).take (width i)
    mul (α.getD i zero) (mul (opening (E i) x z) (opening (E i) (mirrorPt x) z))) Q)

theorem terminal_eq (r τ α z : List R) (hz : τ.length = z.length) :
    evalMle (terms E width shift Q r τ α) z = terminal E width shift Q r τ α z := by
  rw [evalMle_eq, terms, evalWith_range, terminal, ← sumTo_scale]
  apply sumTo_congr
  intro i _
  simp only [prodWith, Factor.full, opening, mle_eqTab τ z hz, mul_one]
  rw [← mul_assoc, mul_comm (α.getD i zero), mul_assoc]

/-- The gap between true sum and claimed sum is exactly the pointer-link mirror
defect. In particular, the target is public and independent of the rows. -/
theorem cube_gap (r τ α : List R) :
    sub (cubeSum (terms E width shift Q r τ α) τ.length) (target width shift Q r α)
      = batchedMirror E width shift Q r τ α := by
  have hev : ∀ g, evalTerms (terms E width shift Q r τ α) g =
      mul (eqTab τ g) (sumTo (fun i =>
        let x := (r.drop (shift i)).take (width i)
        mul (α.getD i zero) (mul (mle (E i g) x) (mle (E i g) (mirrorPt x)))) Q) := by
    intro g
    rw [evalTerms_eq, terms, evalWith_range, ← sumTo_scale]
    apply sumTo_congr
    intro i _
    simp only [prodWith, Factor.full, mul_one]
    rw [← mul_assoc, mul_comm (α.getD i zero), mul_assoc]
  rw [cubeSum, funext hev, sum_eq_mul_eq_mle, mle_sumTo (fun i g =>
    let x := (r.drop (shift i)).take (width i)
    mul (α.getD i zero) (mul (mle (E i g) x) (mle (E i g) (mirrorPt x)))),
    target, ← pl_sumTo_sub, batchedMirror, Wide.linComb_range]
  apply sumTo_congr
  intro i _
  simp only [slotDefect, mirrorDefect, mle_sub, mle_const, mle_scale, LawfulCommRing.mul_sub]

/-- If all rows are one-hot the initial claim is true for every point. -/
theorem target_complete (r τ α : List R) (hs : ∀ i, i < Q → shift i + width i ≤ r.length)
    (h : ∀ i, i < Q → ∀ g, g < 2 ^ τ.length → OneHot (E i g) (width i)) :
    cubeSum (terms E width shift Q r τ α) τ.length = target width shift Q r α := by
  apply eq_of_sub_eq_zero
  rw [cube_gap, batchedMirror, Wide.linComb_range]
  apply sumTo_eq_zero
  intro i hi
  rw [mle_congr (w := fun _ => zero) τ (fun g hg => ?_), mle_const, LawfulCommRing.mul_zero]
  apply mirrorDefect_onehot
  rw [List.length_take, List.length_drop, Nat.min_eq_left (by have := hs i hi; omega)]
  exact h i hi g hg

variable [DecidableEq R]

/-- Challenge order `(r, τ, α, z)`. The univariate round polynomial may depend on
the already drawn prefix of `z`. The openings here are true table evaluations. -/
def accepts (w m : Nat) (P : List R → List R → List R → List R → UniPoly R) (t : List R) : Bool :=
  let r := t.take w
  let τ := (t.drop w).take m
  let α := ((t.drop w).drop m).take Q
  let z := ((t.drop w).drop m).drop Q
  decide (scRun (P r τ α) (fun _ => 3) [] (target width shift Q r α) z =
    some (terminal E width shift Q r τ α z))

/-- One bad slot gives a nonzero coefficient after the `r` and `τ` tests.
Independent slot weights cost one in the numerator, regardless of their number. -/
theorem slot_weights_count (S : List R) (hS : S.Nodup) (r τ : List R) (i : Nat) (hi : i < Q)
    (hne : mle (fun g => slotDefect E width shift i g r) τ ≠ zero) :
    ((tuples S Q).filter (fun α => decide (batchedMirror E width shift Q r τ α = zero))).length
      * S.length ≤ 1 * S.length ^ Q := by
  have h := affine_zero_count S hS ((List.range Q).map
    (fun q => mle (fun g => slotDefect E width shift q g r) τ)) zero
    ⟨_, List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩, hne⟩
  rw [List.length_map, List.length_range] at h
  rw [Nat.one_mul]
  exact h

/-- Interactive soundness on fixed tables. One bad entry vector is enough. The
numerator charges `2·width i` for the mirror, `m` for record separation, one for
the independent weights and `3m` for the cubic sum-check. -/
theorem batch_sound (h2 : Char2 R) (S : List R) (hS : S.Nodup) (w m i g : Nat)
    (hi : i < Q) (hg : g < 2 ^ m) (hs : shift i + width i ≤ w) (hbad : ¬ OneHot (E i g) (width i))
    (P : List R → List R → List R → List R → UniPoly R) :
    ((tuples S (w + (m + (Q + m)))).filter (accepts E width shift Q w m P)).length * S.length
      ≤ (2 * width i + (m + (1 + 3 * m))) * S.length ^ (w + (m + (Q + m))) := by
  refine count_compose S w (m + (Q + m)) (2 * width i) (m + (1 + 3 * m))
    (fun r => decide (slotDefect E width shift i g r = zero)) _
    (slotDefect_count h2 S hS E width shift w i g hs hbad) (fun r hr hne => ?_)
  refine count_compose S m (Q + m) m (1 + 3 * m)
    (fun τ => decide (mle (fun u => slotDefect E width shift i u r) τ = zero)) _
    (mle_zero_count S hS _ m ⟨g, hg, of_decide_eq_false hne⟩) (fun τ hτ hrow => ?_)
  refine count_compose S Q m 1 (3 * m)
    (fun α => decide (batchedMirror E width shift Q r τ α = zero)) _
    (slot_weights_count E width shift Q S hS r τ i hi (of_decide_eq_false hrow)) (fun α hα hgap => ?_)
  have lr := tuples_length S w r hr
  have lt := tuples_length S m τ hτ
  have la := tuples_length S Q α hα
  have hfalse : target width shift Q r α ≠ cubeSum (terms E width shift Q r τ α) m := by
    intro he
    apply of_decide_eq_false hgap
    rw [← cube_gap, lt, he, LawfulCommRing.sub_self]
  have h := sumcheck_sound_terms S hS m (terms E width shift Q r τ α)
    (terms_valid _ _ _ _ _ _ _) (fun _ => 3) (terms_degree _ _ _ _ _ _ _) (P r τ α) _ hfalse
  rw [degSum_const _ 3 m 0 (fun _ _ => rfl), Nat.mul_comm m 3] at h
  rwa [List.filter_congr (q := fun z => accepts E width shift Q w m P (r ++ (τ ++ (α ++ z))))
    (fun z hz => by
      unfold accepts
      rw [List.take_left' lr, List.drop_left' lr, List.take_left' lt, List.drop_left' lt,
        List.take_left' la, List.drop_left' la, terminal_eq _ _ _ _ _ _ _ _ (lt.trans (tuples_length S m z hz).symm)])] at h

end Batch

/-- The same bound with the uniform draws of either binary challenge tier. -/
theorem batch_sound_field (F : Dsig.BinField.ChallengeField) [DecidableEq F.E]
    (E : Nat → Nat → Nat → F.E) (width shift : Nat → Nat) (Q w m i g : Nat)
    (hi : i < Q) (hg : g < 2 ^ m) (hs : shift i + width i ≤ w) (hbad : ¬ OneHot (E i g) (width i))
    (P : List F.E → List F.E → List F.E → List F.E → UniPoly F.E) :
    ((tuples F.elems (w + (m + (Q + m)))).filter (accepts E width shift Q w m P)).length * 2 ^ F.bits
      ≤ (2 * width i + (m + (1 + 3 * m))) * (2 ^ F.bits) ^ (w + (m + (Q + m))) := by
  have h := batch_sound E width shift Q F.char2 F.elems F.nodup_elems w m i g hi hg hs hbad P
  rwa [F.length_elems] at h

#assert_std_axioms mirrorPt_char2 shared_defect reversed_weights batch_sound_field
#assert_std_axioms opening_flat terms_valid terms_degree terminal_eq cube_gap target_complete
  slot_weights_count batch_sound

end Dsig.Piop.MirrorOneHot
