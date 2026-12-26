import Dsig.Spine.OpeningExtract
import Dsig.Verifier.BinPcsCFinalAt
import Dsig.Crypto.OpeningShipped
import Dsig.Tactics.StdAxioms

/-!
# The evaluation code written by the stage-zero encoder

The array butterflies have the point form proved in BinPcsCFinalAt. Here
we identify the *actual* twiddle table with the folded coset of CosetPads.
At level s, the point above index i is a nonzero multiple of W_s(X_i).
Splitting off the highest coefficient bit then gives the degree bound.
-/

namespace Dsig.Spine.OpeningDistance

set_option autoImplicit false
set_option maxHeartbeats 1200000

open Lean.Grind
open Dsig.BinField (GF2_64)
open Dsig.Piop CommRingOps
open Dsig.Crypto.RingSwitchSubfield (ofLimb0)
open Dsig.Crypto.PadsInterpolation
open Dsig.Crypto.CosetPads
open Dsig.Crypto.CosetZkBaseFold (gf64StdBasis gf2_64_two_eq_zero subspacePt_zero)
open Dsig.Crypto.OpeningShipped
open Dsig.Verifier.BinPcsCFinalAt
open Dsig.Spine.BinPcsVerify Dsig.Spine.OpeningExtract
open Dsig.Spine.BinPcsVerifyEval (mulG_eq ofLimb0_mul ofLimb0_add hcLayers_split length_hcLayers)
open Dsig.ConcreteSecurity.BinPcsPlan (Row)

private abbrev G := GF2_64

private def rowAt (b : Nat → G) (d : Nat) : G × List G :=
  (b d * (b 0)⁻¹, (List.range (d - 1)).map fun j => b (j + 1) * (b 0)⁻¹)

private theorem tableRow (D s k f : Nat) (hs : s < k) (hd : f + s < D) :
    (twBasesGo k ((List.range (D - f)).map (codeBasis gf64StdBasis f))
      (codeBasis gf64StdBasis f (D - f))).getD s (zero, []) =
      rowAt (codeBasis gf64StdBasis (f + s)) (D - (f + s)) := by
  induction s generalizing f k with
  | zero =>
    cases k with
    | zero => omega
    | succ k =>
      rw [show D - f = D - f - 1 + 1 by omega, List.range_succ_eq_map, List.map_cons,
        List.map_map, twBasesGo, Nat.add_zero]
      simp only [List.getD_cons_zero, List.headD_cons, List.tail_cons, List.map_map,
        Function.comp_def, rowAt, Nat.sub_add_cancel (show 1 ≤ D - f by omega)]
      rfl
  | succ s ih =>
    cases k with
    | zero => omega
    | succ k =>
      have h := ih k (f + 1) (by omega) (by omega)
      rw [show f + 1 + s = f + (s + 1) by omega] at h
      rw [show D - f = D - (f + 1) + 1 by omega, List.range_succ_eq_map, List.map_cons,
        List.map_map, twBasesGo]
      simp only [List.getD_cons_succ, List.headD_cons, List.tail_cons, List.map_map,
        Function.comp_def]
      exact h

private theorem twiddleAt (T : Subspaces) (s d : Nat) (b : Nat → G)
    (row : T.getD s (zero, []) = rowAt b d) (j : Nat) (hj : j < 2 ^ (d - 1)) :
    twiddle T s j = b d * (b 0)⁻¹ + subspacePt (fun i => b (i+1) * (b 0)⁻¹) j := by
  induction j using Nat.strongRecOn with
  | ind j ih =>
    by_cases h0 : j = 0
    · rw [h0, twiddle_zero, row, subspacePt_zero, Semiring.add_zero]; rfl
    obtain ⟨l, i, hi, rfl⟩ := exists_two_pow_add_lt j (Nat.pos_of_ne_zero h0)
    have hl : l < d - 1 := Nat.lt_of_not_ge fun h =>
      Nat.not_le.mpr hj (Nat.le_trans (Nat.pow_le_pow_right (by decide) h) (Nat.le_add_right _ _))
    have hp := Nat.two_pow_pos l
    rw [twiddle_add_pow _ _ _ _ hi, ih i (by omega) (by omega), row, subspacePt_two_pow_add _ hi]
    have hv : (rowAt b d).2.getD l zero = b (l+1) * (b 0)⁻¹ := by
      simp [rowAt, List.getD_eq_getElem?_getD, hl]
    rw [hv]
    exact Semiring.add_assoc _ _ _

theorem point_codeBasis (D k s j : Nat) (hs : s < k) (hd : s < D)
    (hj : j < 2 ^ (D - s)) :
    point (twBases D k) s j = codePoint (codeBasis gf64StdBasis s) (D - s) j := by
  have ht : (twBases D k).getD s (zero, []) = rowAt (codeBasis gf64StdBasis s) (D - s) := by
    have h := tableRow D s k 0 hs (by omega)
    simp only [Nat.zero_add, Nat.sub_zero, codeBasis] at h
    unfold twBases twBasesOnCoset
    simp only [Array.getD, List.size_toArray, twBasesGo_length, dite_eq_left hs]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [twBasesGo_length]; exact hs)] at h
    exact h
  have hx : 2 ^ (D - s) = 2 ^ (D - s - 1) * 2 := by
    rw [← Nat.pow_succ]; congr 1; omega
  rw [point, twiddleAt _ _ _ _ ht _ (by omega)]
  have he : GF2_64.ofNat (j % 2) = if j % 2 = 1 then (1 : G) else 0 := by
    rcases show j % 2 = 0 ∨ j % 2 = 1 by omega with e | e <;> rw [e] <;> rfl
  rw [he]; rfl

/-- The scale is independent of the position. All points of the same fiber
map to one point of the folded coset. -/
theorem point_subspace (D k s : Nat) (hs : s < k) (hd : s < D) (hD : D < 64) :
    ∃ c : G, c ≠ 0 ∧ ∀ i < 2 ^ D, point (twBases D k) s (i / 2 ^ s) =
      c * subspacePoly gf64StdBasis s (affinePt gf64StdBasis D i) := by
  have hind := gf64_independent hD
  obtain ⟨a, ha, hb⟩ := codeBasis_eq_foldedBasis gf2_64_two_eq_zero hind s (by omega)
  have hn : foldedBasis gf64StdBasis s a 0 ≠ 0 :=
    mul_ne_zero' ha (basis_norm_ne_zero hind (show s + 0 ≤ D by omega))
  let c := (foldedBasis gf64StdBasis s a 0)⁻¹ * a
  have ht : twiddleBasis (codeBasis gf64StdBasis s) = foldedBasis gf64StdBasis s c := by
    rw [hb]; funext t; simp only [c, twiddleBasis, foldedBasis]; grind
  refine ⟨c, mul_ne_zero' (inv_ne_zero' hn) ha, fun i hi => ?_⟩
  have hj : i / 2 ^ s < 2 ^ (D - s) := Nat.div_lt_of_lt_mul (by
    rw [← Nat.pow_add, Nat.add_sub_of_le (by omega)]; exact hi)
  rw [point_codeBasis _ _ _ _ hs hd hj, ← gf64_shipped_points D s _ hD (by omega) hj, ht,
    folded_affinePt gf2_64_two_eq_zero _ _ (by omega) (Nat.mod_lt i (Nat.two_pow_pos s)),
    Nat.div_add_mod' i (2 ^ s)]

/-- The point form on base-field coefficients, as a polynomial on the
original coset. The coefficient at bit s is multiplied by c_s W_s. -/
theorem point_poly (D k n : Nat) (hd : n ≤ D) (hk : n ≤ k) (hD : D < 64)
    (v : Nat → G) :
    ∃ p : G → G, Poly (2 ^ n) p ∧ ∀ i < 2 ^ D,
      fcAtF (twBases D k) 0 n i (fun j => ofLimb0 (v j)) =
        ofLimb0 (p (affinePt gf64StdBasis D i)) := by
  induction n generalizing v with
  | zero => exact ⟨_, poly_const (Nat.two_pow_pos _) (v 0), fun _ _ => rfl⟩
  | succ n ih =>
    obtain ⟨p, hp, ep⟩ := ih (by omega) (by omega) v
    obtain ⟨q, hq, eq⟩ := ih (by omega) (by omega) (fun j => v (2 ^ n + j))
    obtain ⟨c, _, hc⟩ := point_subspace D k n hk hd hD
    have hmul := poly_smul c (poly_monic_mul (subspacePoly_monicDeg gf64StdBasis n) hq)
    rw [show 2 ^ n + 2 ^ n = 2 ^ (n + 1) by rw [Nat.pow_succ]; omega] at hmul
    refine ⟨_, poly_add (poly_mono (by rw [Nat.pow_succ]; omega) hp) hmul, fun i hi => ?_⟩
    rw [fcAtF_top, ep i hi, eq i hi, Nat.zero_add, hc i hi, mulG_eq, ← ofLimb0_mul, ← ofLimb0_add]
    rw [← Semiring.mul_assoc]; rfl

def values (n : Nat) (w : Nat → G) : List E :=
  (List.range (2 ^ n)).map fun i => ofLimb0 (w i)

def coeffs (n : Nat) (w : Nat → G) : List E := hcLayers n 1 (values n w)

theorem length_coeffs (n : Nat) (w : Nat → G) : (coeffs n w).length = 2 ^ n :=
  length_hcLayers n _ (by simp [values])

theorem coeffs_succ (n : Nat) (w : Nat → G) :
    coeffs (n + 1) w = coeffs n w ++
      List.zipWith add (coeffs n (fun j => w (2 ^ n + j))) (coeffs n w) := by
  have hv : values (n + 1) w = values n w ++ values n (fun j => w (2 ^ n + j)) := by
    unfold values
    rw [show 2 ^ (n+1) = 2 ^ n + 2 ^ n by rw [Nat.pow_succ]; omega, List.range_add,
      List.map_append, List.map_map]; rfl
  unfold coeffs
  rw [hv, hcLayers_split n _ _ (by simp [values]) (by simp [values])]

private theorem coeffs_low (n : Nat) (w : Nat → G) (i : Nat) (hi : i < 2 ^ n) :
    (coeffs (n + 1) w).getD i zero = (coeffs n w).getD i zero := by
  rw [coeffs_succ, List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [length_coeffs]; exact hi),
    ← List.getD_eq_getElem?_getD]

private theorem coeffs_high (n : Nat) (w : Nat → G) (i : Nat) (hi : i < 2 ^ n) :
    (coeffs (n + 1) w).getD (2 ^ n + i) zero =
      add ((coeffs n (fun j => w (2 ^ n + j))).getD i zero) ((coeffs n w).getD i zero) := by
  rw [coeffs_succ]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right
    (show (coeffs n w).length ≤ 2 ^ n + i by rw [length_coeffs]; omega), length_coeffs,
    Nat.add_sub_cancel_left, List.getElem?_eq_getElem (show i < (coeffs n w).length by rw [length_coeffs]; exact hi),
    List.getElem?_eq_getElem (show i < (coeffs n (fun j => w (2 ^ n + j))).length by rw [length_coeffs]; exact hi),
    List.getElem?_zipWith]
  rfl

private theorem coeffs_base (n : Nat) (w : Nat → G) (i : Nat) (hi : i < 2 ^ n) :
    ∃ a : G, (coeffs n w).getD i zero = ofLimb0 a := by
  induction n generalizing w i with
  | zero => rw [show i = 0 by simp at hi; omega]; exact ⟨w 0, rfl⟩
  | succ n ih =>
    rw [Nat.pow_succ] at hi
    by_cases h : i < 2 ^ n
    · rw [coeffs_low _ _ _ h]; exact ih w i h
    obtain ⟨j, hj, rfl⟩ : ∃ j, j < 2 ^ n ∧ i = 2 ^ n + j := ⟨i - 2 ^ n, by omega, by omega⟩
    obtain ⟨a, ha⟩ := ih (fun t => w (2 ^ n + t)) j hj
    obtain ⟨b, hb⟩ := ih w j hj
    exact ⟨add a b, by rw [coeffs_high _ _ _ hj, ha, hb, ofLimb0_add]⟩

theorem coeffs_injective (n : Nat) (w v : Nat → G)
    (h : ∀ i < 2 ^ n, (coeffs n w).getD i zero = (coeffs n v).getD i zero) :
    ∀ i < 2 ^ n, w i = v i := by
  induction n generalizing w v with
  | zero =>
    intro i hi
    rw [show i = 0 by simp at hi; omega]
    exact congrArg (fun x : E => x.1.headD zero) (h 0 (by decide))
  | succ n ih =>
    rw [Nat.pow_succ] at h ⊢
    have low := fun i (hi : i < 2 ^ n) =>
      (coeffs_low n w i hi).symm.trans ((h i (by omega)).trans (coeffs_low n v i hi))
    intro i hi
    by_cases hl : i < 2 ^ n
    · exact ih w v low i hl
    obtain ⟨j, hj, rfl⟩ : ∃ j, j < 2 ^ n ∧ i = 2 ^ n + j := ⟨i - 2 ^ n, by omega, by omega⟩
    refine ih (fun t => w (2 ^ n + t)) (fun t => v (2 ^ n + t)) ?_ j hj
    intro t ht
    have e := h (2 ^ n + t) (by omega)
    rw [coeffs_high n w t ht, coeffs_high n v t ht, low t ht] at e
    exact LawfulCommRing.add_right_cancel e

/-- The low and high outputs above one index have the same low contribution.
Their difference recovers the odd input, then the even input. -/
theorem point_injective (T : Subspaces) (n s : Nat) (a b : Nat → E)
    (h : ∀ i < 2 ^ n, fcAtF T s n i a = fcAtF T s n i b) :
    ∀ i < 2 ^ n, a i = b i := by
  induction n generalizing s a b with
  | zero =>
    intro i hi
    rw [show i = 0 by simp at hi; omega]
    exact h 0 (by decide)
  | succ n ih =>
    let ev := fun (v : Nat → E) k => v (2*k)
    let od := fun (v : Nat → E) k => v (2*k+1)
    let even := fun (v : Nat → E) i => fcAtF T (s+1) n i (ev v)
    let odd := fun (v : Nat → E) i => fcAtF T (s+1) n i (od v)
    have form (v : Nat → E) (i : Nat) :
        fcAtF T s (n+1) i v = add (even v (i/2)) (mulG (odd v (i/2)) (point T s i)) :=
      fcAtF_lin T _ n _ _ (ev v) (od v)
    have both (i : Nat) (hi : i < 2 ^ n) : even a i = even b i ∧ odd a i = odd b i := by
      have e := h (2*i) (by rw [Nat.pow_succ]; omega)
      have o := h (2*i+1) (by rw [Nat.pow_succ]; omega)
      simp only [form, mulG_point, show 2*i/2 = i by omega, show (2*i+1)/2 = i by omega,
        show 2*i % 2 = 0 by omega, show (2*i+1) % 2 = 1 by omega, ↓reduceIte,
        Nat.one_ne_zero, ← LawfulCommRing.add_assoc] at e o
      rw [e] at o
      have ho : odd a i = odd b i := LawfulCommRing.add_left_cancel o
      rw [ho] at e
      exact ⟨LawfulCommRing.add_right_cancel e, ho⟩
    intro i hi
    rw [Nat.pow_succ] at hi
    have hj : i / 2 < 2 ^ n := by omega
    rcases show i = 2 * (i/2) ∨ i = 2 * (i/2) + 1 by omega with h0 | h1
    · exact (congrArg a h0).trans ((ih (s+1) (ev a) (ev b) (fun k hk => (both k hk).1)
        _ hj).trans (congrArg b h0.symm))
    · exact (congrArg a h1).trans ((ih (s+1) (od a) (od b) (fun k hk => (both k hk).2)
        _ hj).trans (congrArg b h1.symm))

private theorem layers_point (D n : Nat) (T : Subspaces) (c : List E) (i : Nat)
    (hn : n ≤ D) (hi : i < 2 ^ D) :
    ((List.range n).reverse.foldl (fun cur s => fcLayer T s (2 ^ (D - s - 1)) cur)
      ((List.range (2 ^ D)).toArray.map fun j =>
        c.toArray.getD (bitRev (j / 2 ^ (D - n)) n) zero)).getD i zero =
      fcAtF T 0 n i (fun j => c.getD j zero) := by
  let f := fun j => c.toArray.getD (bitRev (j / 2 ^ (D - n)) n) zero
  obtain ⟨_, hv⟩ := foldl_fcT T n 0 D ((List.range (2 ^ D)).toArray.map f) hn (by simp)
  simp only [Nat.zero_add] at hv
  rw [hv i (by simpa using hi), fcT_congr T n 0 D (2 ^ D) _ f hn (Nat.dvd_refl _)
    (fun j hj => by simp [Array.getD, hj]) _ hi, fcT_at T n 0 D f i hn hi]
  apply fcAtF_congr
  intro j hj
  have hp : i / 2 ^ n < 2 ^ (D - n) := Nat.div_lt_of_lt_mul (by
    rw [← Nat.pow_add, Nat.add_sub_of_le hn]; exact hi)
  unfold f
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt hp,
    Nat.zero_add, bitRev_eq_rev, rev_rev _ _ hj]
  by_cases h : j < c.length <;> simp [Array.getD, List.getD_eq_getElem?_getD, h]

theorem codeword0_at (r : Row) (w : Nat → G) (i : Nat) (hi : i < 2 ^ d0 r) :
    (codeword0 r w).getD i zero =
      fcAtF (twBases (d0 r) (wordVars r + 1)) 0 (wordVars r) i
        (fun j => (coeffs (wordVars r) w).getD j zero) := by
  have h : hcTransform (values (wordVars r) w) = coeffs (wordVars r) w := by
    have len : (values (wordVars r) w).length = 2 ^ wordVars r := by simp [values]
    rw [hcTransform, len, Nat.log2_two_pow]; rfl
  rw [← h]
  exact layers_point _ _ _ _ _ (Nat.le_add_right _ _) hi

/-- Stage zero as an evaluation of degree strictly below the message length. -/
theorem codeword0_poly (r : Row) (hD : d0 r < 64) (w : Nat → G) :
    ∃ p : G → G, Poly (2 ^ wordVars r) p ∧ ∀ i < 2 ^ d0 r,
      (codeword0 r w).getD i zero = ofLimb0 (p (affinePt gf64StdBasis (d0 r) i)) := by
  let v := fun j => ((coeffs (wordVars r) w).getD j zero).1.headD zero
  obtain ⟨p, hp, he⟩ := point_poly (d0 r) (wordVars r + 1) (wordVars r)
    (Nat.le_add_right _ _) (by omega) hD v
  refine ⟨p, hp, fun i hi => ?_⟩
  rw [codeword0_at r w i hi, ← he _ hi]
  apply fcAtF_congr
  intro j hj
  obtain ⟨a, ha⟩ := coeffs_base _ w j hj
  unfold v
  rw [ha]; rfl

theorem codeword0_injective (r : Row) (w v : Nat → G)
    (h : ∀ i < 2 ^ d0 r, (codeword0 r w).getD i zero = (codeword0 r v).getD i zero) :
    ∀ i < 2 ^ wordVars r, w i = v i := by
  apply coeffs_injective
  refine point_injective (twBases (d0 r) (wordVars r + 1)) _ 0 _ _ ?_
  intro i hi
  have hl : i < 2 ^ d0 r := Nat.lt_of_lt_of_le hi
    (Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _))
  rw [← codeword0_at r w i hl, ← codeword0_at r v i hl]
  exact h i hl

private theorem equal_of_agreement (D n : Nat) (hD : D < 64)
    (p q : G → G) (hp : Poly n p) (hq : Poly n q)
    (I : List Nat) (hn : I.Nodup) (hi : ∀ i ∈ I, i < 2 ^ D)
    (he : ∀ i ∈ I, p (affinePt gf64StdBasis D i) = q (affinePt gf64StdBasis D i))
    (hl : n ≤ I.length) : ∀ x, p x = q x := by
  obtain ⟨a, ha⟩ := poly_sub hp hq
  let pt := fun j => affinePt gf64StdBasis D (I.getD j 0)
  have hz : ∀ i < n, a i = 0 := by
    apply coeffs_zero_of_roots n a pt
    · intro i j h1 h2 ne
      have hi' : i < I.length := by omega
      have hj' : j < I.length := by omega
      simp only [pt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi',
        List.getElem?_eq_getElem hj', Option.getD_some]
      refine affinePt_ne_of_ne _ (gf64_independent hD)
        (hi _ (List.getElem_mem hi')) (hi _ (List.getElem_mem hj')) ?_
      have h := List.pairwise_iff_getElem.mp (List.nodup_iff_pairwise_ne.mp hn)
      rcases Nat.lt_or_gt_of_ne ne with hlt | hgt
      · exact h i j hi' hj' hlt
      · exact Ne.symm (h j i hj' hi' hgt)
    · intro j hj
      rw [← ha]
      have hm : I.getD j 0 ∈ I := by
        have h : j < I.length := by omega
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]
        exact List.getElem_mem h
      have h : p (pt j) = q (pt j) := he _ hm
      dsimp only; rw [h]; grind
  intro x
  have h := ha x
  rw [Dsig.Crypto.ZkSumcheckChar2.psum_congr n _ (fun _ => 0) (fun j hj => by rw [hz j hj]; grind),
    psum_zero'] at h
  grind

/-- Two messages different *on the packed table* agree on fewer than
2^wordVars individual positions, hence also on fewer than that many
positions in whole matching fibers. -/
theorem codeword0_distance (r : Row) (hD : d0 r < 64) (w v : Nat → G)
    (hne : ¬ ∀ i < 2 ^ wordVars r, w i = v i) :
    (List.range (2 ^ d0 r)).countP (fun i =>
      (codeword0 r w).getD i zero == (codeword0 r v).getD i zero) < 2 ^ wordVars r := by
  apply Nat.lt_of_not_ge
  intro h
  rw [List.countP_eq_length_filter] at h
  obtain ⟨p, hp, ep⟩ := codeword0_poly r hD w
  obtain ⟨q, hq, eq⟩ := codeword0_poly r hD v
  have same := equal_of_agreement (d0 r) _ hD p q hp hq _
    (List.nodup_range.sublist List.filter_sublist)
    (fun i hi => List.mem_range.mp (List.mem_filter.mp hi).1) (fun i hi => by
      obtain ⟨hm, e⟩ := List.mem_filter.mp hi
      have il := List.mem_range.mp hm
      rw [ep _ il, eq _ il, beq_iff_eq] at e
      exact congrArg (fun x : E => x.1.headD zero) e) h
  apply hne
  apply codeword0_injective
  intro i hi
  rw [ep _ hi, eq _ hi, same]

#assert_std_axioms point_subspace codeword0_poly codeword0_injective codeword0_distance

end Dsig.Spine.OpeningDistance
