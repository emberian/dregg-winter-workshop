-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Piop.TwistFrobeniusOneHot
import Dsig.Crypto.BeepColumns
import Dsig.Crypto.BeepAffine
import Dsig.Crypto.BeepCounting
import Dsig.Crypto.BeepSamples
import Dsig.Crypto.BeepParams

/-!
# BEEP proximity for a linear code (ePrint 2026/2930, §§2, 3 and 6)

`linear_beep_at` gives the tail of the maximum over both replies, chosen
*after* the sample. `linear_beep` specializes it to the two round bounds.
With `D = ⌊δ n⌋`, `M = S.length` and evader error `E / zs.length`, at most
`(M L)³ E / (D+1)²` draws admit replies leaving more than `D+1` consistent
pretender challenges. The list may be the entire field. No estimate on
the number of challenges violating correlated agreement is required.

`univariate` constructs the evader on any information set from the
polynomial root bound. `univariate_beep` gives both errors as exact fractions.
`multilinear_beep` applies the same argument to independent multilinear
evaluations. For interleaved columns see `Columns.interleaved_beep`, and
for affine challenges in the Reed–Solomon case see `Affine.affine_beep`.
-/

namespace Dsig.Crypto.Beep

open Classical Dsig.Piop CommRingOps Dsig.Crypto.LiftWhir Dsig.ConcreteSecurity

set_option autoImplicit false

variable {F Z : Type} [LawfulField F] {n m E D L : Nat} {zs : List Z} {C : Code F n}

/-- Number of challenges with a consistent pretender for these two replies.
A challenge with several consistent pretenders counts once. -/
noncomputable def foldCount (S : List F) (w : Weights F) (D : Nat) (u v : Fin n → F)
    (φ : ZeroEvader C zs m E) (z : Z) (x y : Fin m → F) : Nat :=
  S.countP fun a => decide (∃ c, pret C w D u v a c ∧ consistent w φ (fun _ => x) (fun _ => y) z a c)

/-- Theorem 3.4, with the exact integral Hamming radius. The usable thresholds
are `t ≥ D + 2` where the factor multiplying the seed count is positive. -/
theorem linear_beep_at (S : List F) (hn : S.Nodup) (w : Weights F) (u v : Fin n → F)
    (φ : ZeroEvader C zs m E) (hL : ListDecodable C D L) (t : Nat) :
    zs.countP (fun z => decide (∃ x y, t ≤ foldCount S w D u v φ z x y)) *
      (t * (t - 1) * (t - (D + 1))) ≤ (S.length * L) ^ 3 * E := by
  letI : Nonempty F := ⟨zero⟩
  obtain ⟨b₁, b₂, hb⟩ := adaptive_replies (fun z x y => t ≤ foldCount S w D u v φ z x y)
  have h := counting_bound_at S zs (pret C w D u v) (consistent w φ b₁ b₂) (off C w) t
    hn (pret_lists w u v hL) (pret_line C w D u v) (off_freq w φ b₁ b₂)
  refine Nat.le_trans (Nat.mul_le_mul_right _ (List.countP_mono_left ?_)) h
  intro z _ hz
  exact decide_eq_true ((hb z).mp (of_decide_eq_true hz))

/-- The two round bounds. Drawing uniformly from `zs`, off this exceptional
set *every* reply pair leaves at most `D+1` challenges in `S`. -/
theorem linear_beep (S : List F) (hn : S.Nodup) (w : Weights F) (u v : Fin n → F)
    (φ : ZeroEvader C zs m E) (hL : ListDecodable C D L) :
    zs.countP (fun z => decide (∃ x y, D + 1 < foldCount S w D u v φ z x y)) *
      (D + 1) ^ 2 ≤ (S.length * L) ^ 3 * E := by
  have h := linear_beep_at S hn w u v φ hL (D + 2)
  have le : (D + 1) ^ 2 ≤ (D + 2) * (D + 2 - 1) * (D + 2 - (D + 1)) := by
    rw [Nat.pow_two, show D + 2 - (D + 1) = 1 by omega, Nat.mul_one]
    exact Nat.mul_le_mul_right _ (Nat.le_succ _)
  exact Nat.le_trans (Nat.mul_le_mul_left _ le) h

/-- Optional sharpening. Only challenges admitting a pretender enter the
triple count. Their count is always at most `S.length`. -/
theorem linear_beep_support (S : List F) (hn : S.Nodup) (w : Weights F) (u v : Fin n → F)
    (φ : ZeroEvader C zs m E) (hL : ListDecodable C D L) :
    let M := S.countP fun a => decide (∃ c, pret C w D u v a c)
    zs.countP (fun z => decide (∃ x y, D + 1 < foldCount S w D u v φ z x y)) *
      (D + 1) ^ 2 ≤ (M * L) ^ 3 * E := by
  intro M
  let T := S.filter fun a => decide (∃ c, pret C w D u v a c)
  have len : M = T.length := List.countP_eq_length_filter
  rw [len]
  refine Nat.le_trans (Nat.mul_le_mul_right _ (List.countP_mono_left ?_))
    (linear_beep T (hn.sublist List.filter_sublist) w u v φ hL)
  intro z _ hz
  obtain ⟨x,y,h⟩ := of_decide_eq_true hz
  refine decide_eq_true ⟨x,y,Nat.lt_of_lt_of_le h ?_⟩
  unfold foldCount T
  rw [List.countP_eq_length_filter, List.countP_eq_length_filter]
  apply List.Nodup.length_le_of_subset (hn.sublist List.filter_sublist)
  intro a ha
  obtain ⟨hm,hc⟩ := List.mem_filter.mp ha
  obtain ⟨c,hp,_⟩ := of_decide_eq_true hc
  exact List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨hm, decide_eq_true ⟨c,hp⟩⟩,hc⟩

/-- Minimum distance suffices throughout the strict Johnson regime. -/
theorem johnson_beep {d : Nat} (S : List F) (hn : S.Nodup) (w : Weights F) (u v : Fin n → F)
    (φ : ZeroEvader C zs m E)
    (dist : ∀ x y : CW C, x ≠ y → d ≤ (errors x.val y.val).length)
    (h : BinPcsAffine.johnsonList n (n-D) (n-d) = some L) :
    zs.countP (fun z => decide (∃ x y, D + 1 < foldCount S w D u v φ z x y)) *
      (D + 1) ^ 2 ≤ (S.length * L) ^ 3 * E :=
  linear_beep S hn w u v φ (listDecodable_of_distance C dist h)

private theorem eval_coordinates (a b t : F) (x y : CW C) (I : List (Fin n)) :
    UniPoly.evalCoeffs (I.map (combine C a b x y).val) t =
      add (mul a (UniPoly.evalCoeffs (I.map x.val) t))
          (mul b (UniPoly.evalCoeffs (I.map y.val) t)) := by
  induction I with
  | nil => simp [UniPoly.evalCoeffs, LawfulCommRing.mul_zero, LawfulCommRing.add_zero]
  | cons i I ih =>
    simp only [List.map_cons, UniPoly.evalCoeffs, ih]
    simp only [combine]
    field_alg

/-- Encode a codeword by its entries on an information set `I`. For a
dimension-`ℓ` code take `I.length = ℓ`. Using all coordinates always works.
The one-point error uses degree at most `I.length - 1`. -/
noncomputable def univariate (C : Code F n) (S : List F) (hn : S.Nodup)
    (I : List (Fin n)) (detect : ∀ x : CW C, (∀ i ∈ I, x.val i = zero) → x.val = fun _ => zero)
    (m : Nat) : ZeroEvader C (tuples S m) m ((I.length - 1) ^ m) where
  eval z x i := UniPoly.evalCoeffs (I.map x.val) (z.getD i.val zero)
  linear z a b x y i := eval_coordinates a b _ x y I
  rare x hx := by
    let p : UniPoly F := ⟨I.map x.val⟩
    have nz : ∃ c ∈ p.coeffs, c ≠ zero := by
      apply Classical.byContradiction
      intro h
      apply hx
      apply detect x
      intro i hi
      exact Classical.byContradiction fun he => h ⟨x.val i, List.mem_map.2 ⟨i, hi, rfl⟩, he⟩
    have len : p.coeffs.length ≤ I.length - 1 + 1 := by simp only [p, List.length_map]; omega
    refine Nat.le_trans (List.countP_mono_left ?_) (polynomial_samples S hn m _ p len nz)
    intro z hz h
    apply decide_eq_true
    intro a ha
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ha
    have he := of_decide_eq_true h ⟨i, by rwa [← sample_length hz]⟩
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some] at he
    exact he

/-- Explicit evader for every linear code, without selecting a basis. -/
noncomputable def allCoordinates (C : Code F n) (S : List F) (hn : S.Nodup) (m : Nat) :
    ZeroEvader C (tuples S m) m ((n - 1) ^ m) := by
  have ev := univariate C S hn (List.finRange n)
    (fun x h => funext fun i => h i (List.mem_finRange i)) m
  rwa [List.length_finRange] at ev

/-- Exact DEEP and fold fractions for `m` independent evaluations. The
exceptional event is over seeds alone, before either reply is fixed. -/
theorem univariate_beep (S : List F) (hn : S.Nodup) (hq : 0 < S.length)
    (w : Weights F) (u v : Fin n → F) (hL : ListDecodable C D L)
    (I : List (Fin n)) (detect : ∀ x : CW C, (∀ i ∈ I, x.val i = zero) → x.val = fun _ => zero)
    (m : Nat) :
    let φ := univariate C S hn I detect m
    let bad := fun z => decide (∃ x y, D + 1 < foldCount S w D u v φ z x y)
    Frac.ofDiv ((tuples S m).countP bad) (tuples S m).length ≤
        Params.scalarDeep S.length S.length L D (I.length - 1) m ∧
      ∀ z, bad z = false → ∀ x y,
        Frac.ofDiv (foldCount S w D u v φ z x y) S.length ≤ Params.scalarFold S.length D := by
  intro φ bad
  constructor
  · rw [length_tuples]
    exact Params.scalarDeep_of_count hq (linear_beep S hn w u v φ hL)
  · intro z hz x y
    apply Params.scalarFold_of_count hq
    exact Nat.le_of_not_lt fun h => Bool.false_ne_true (hz.symm.trans (decide_eq_true ⟨x,y,h⟩))

/-! ## Multilinear zero evaders, Lemma 2.8

For a message with at most `2^(t+1)` entries, one sample consists of
`t+1` independent field elements. This is the degree used for multilinear
checks in `BeepParams`. Each entry is read from an information set, and
the unused slots of the cube are zero.
-/

private def padded (I : List (Fin n)) (x : CW C) (j : Nat) : F :=
  if h : j < I.length then x.val I[j] else zero

private theorem padded_linear (I : List (Fin n)) (x y : CW C) (a b : F) :
    padded I (combine C a b x y) = fun j => add (mul a (padded I x j)) (mul b (padded I y j)) := by
  funext j
  by_cases h : j < I.length <;>
    simp [padded, h, combine, LawfulCommRing.mul_zero, LawfulCommRing.add_zero]

noncomputable def multilinear (C : Code F n) (S : List F) (hn : S.Nodup) (hq : 0 < S.length)
    (I : List (Fin n)) (detect : ∀ x : CW C, (∀ i ∈ I, x.val i = zero) → x.val = fun _ => zero)
    (t m : Nat) (size : I.length ≤ 2 ^ (t+1)) :
    ZeroEvader C (tuples (Twist.tuples S (t+1)) m) m (((t+1) * S.length ^ t) ^ m) where
  eval z x i := Twist.mle (padded I x) (z.getD i.val [])
  linear z a b x y i := by rw [padded_linear, Twist.mle_add, Twist.mle_scale, Twist.mle_scale]
  rare x hx := by
    have nz : ∃ j, j < 2 ^ (t+1) ∧ padded I x j ≠ zero := by
      apply Classical.byContradiction
      intro h
      apply hx
      apply detect x
      intro a ha
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ha
      exact Classical.byContradiction fun hne =>
        h ⟨i,Nat.lt_of_lt_of_le hi size, by simpa only [padded, dite_eq_left hi] using hne⟩
    have h1 : (Twist.tuples S (t+1)).countP (fun r => decide (Twist.mle (padded I x) r = zero))
        ≤ (t+1) * S.length ^ t := by
      apply Nat.le_of_mul_le_mul_right _ hq
      rw [List.countP_eq_length_filter, Nat.mul_assoc, ← Nat.pow_succ]
      exact Twist.mle_zero_count S hn _ _ nz
    refine Nat.le_trans (List.countP_mono_left ?_)
      (samples_bound _ m (fun r => Twist.mle (padded I x) r = zero) h1)
    intro z hz h
    apply decide_eq_true
    intro a ha
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ha
    have he := of_decide_eq_true h ⟨i, by rwa [← sample_length hz]⟩
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some] at he
    exact he

/-- Clear the denominator of `((t+1)/|S|)^m` while retaining the full
sample space in the count of exceptional draws. -/
theorem multilinear_beep (S : List F) (hn : S.Nodup) (hq : 0 < S.length)
    (w : Weights F) (u v : Fin n → F) (hL : ListDecodable C D L)
    (I : List (Fin n)) (detect : ∀ x : CW C, (∀ i ∈ I, x.val i = zero) → x.val = fun _ => zero)
    (t m : Nat) (size : I.length ≤ 2 ^ (t+1)) :
    let φ := multilinear C S hn hq I detect t m size
    let seeds := tuples (Twist.tuples S (t+1)) m
    seeds.countP (fun z => decide (∃ x y, D+1 < foldCount S w D u v φ z x y)) *
        (D+1)^2 * S.length ^ m ≤ (S.length * L)^3 * (t+1)^m * seeds.length := by
  intro φ seeds
  refine Nat.le_trans (Nat.mul_le_mul_right _ (linear_beep S hn w u v φ hL)) ?_
  unfold seeds
  rw [length_tuples, Twist.FrobOneHot.tuples_card, Nat.pow_succ S.length t]
  simp only [Nat.mul_pow]
  exact Nat.le_of_eq (by ac_rfl)

#assert_std_axioms multilinear multilinear_beep linear_beep_support johnson_beep linear_beep_at linear_beep univariate allCoordinates univariate_beep

end Dsig.Crypto.Beep
