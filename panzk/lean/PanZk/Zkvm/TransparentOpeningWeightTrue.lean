-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.TransparentOpeningWhole
import Dsig.Piop.TwistNodes

/-!
# The weight the opening's steps compute is the ring switch's true weight

`TransparentOpeningWeight.weightSteps` computes `frobSum (sVals α) (tVals tc α) ps`. The opening of the last proof is of one claim `(z, v)`
(`TransparentOpeningWhole.Opened`: one point, one value), and the weight that `Dsig.Spine.Batch.BinPcsMember.Honest` ends its sum-check on
is the multilinear extension at the rounds' challenges `r` of `y ↦ φ_α(eq(z[6..], y))`, `φ_α(e) = Σ_(k < 64 w) [bit_k e] α^k`. This file
proves the two equal (`frobSum_true`, over any challenge field), from two facts of the field, and proves those facts for `GF(2^192)`
(`weight_true192`, `weightOf_true192`).

* **The base field** (`psi_lagrange`). For `g` in `GF(2^64)`, `Σ_(u < 64) [bit_u g] α^u = Σ_(a < 64) s_a(α) g^(2^a)`, with `s_a` the
  steps' `sVals`: `k_a Π_(a' ≠ a) (α + X^(2^a'))`, `k_a = (Π_(a' ≠ a) (X^(2^a) + X^(2^a')))⁻¹`. Both sides are polynomials in `α` of
  fewer than 64 coefficients, and at `α = X^(2^c)` the left one is `g^(2^c)` (`g` is the sum of the powers of `X` at its bits) and the
  right one is Lagrange's interpolant through the values `g^(2^c)` at the 64 distinct conjugates `X^(2^c)` (`nodes_distinct`, a kernel
  fact); so they agree everywhere (`Dsig.Piop.Twist.eval_eq_interpAt`).
* **The extension** (`phi_frob`). Limb `v` of `x` is the relative trace `Σ_(b < w) (e_v x)^(2^(64 b))` (`hlimb`), and the conjugates of
  `e_v` are the constants `tc` (`hconj`); then `φ_α(x) = Σ_(a < 64) s_a Σ_(j < w) t_((a + 64 j) mod w) x^(2^(a + 64 j))`, `t_c` the steps'
  `tVals`.
* **The cube** (`mle_eqCube_conj`). In characteristic two `mle r (c eq(z, ·)^(2^i)) = c Π_t (1 + r_t + z_t^(2^i))`, the steps' `conjProd`.

For `GF(2^192)` (`e = 1, Z^2, Z`, the dual of `1, Z, Z^2` under the trace of `GF(8)`, `tc = dualZ192`) the two facts are kernel
evaluations on nine elements of `GF(8)` inside `K192` (`dual192_ok`, `conj192_ok`).
-/

namespace PanZk.Zkvm.TransparentOpeningWeightTrue

open Dsig.BinField Dsig.Piop CommRingOps LawfulCommRing
open Dsig.Crypto.RingSwitchSubfield (ofLimb0 rsum ind phi cl)
open Dsig.Spine (extBit combinedHiWeight bitsNat lsbBits eqCube rlc mle_congr_len)
open Dsig.Category (mle)
open Dsig.Spine.BinPcsVerifyEval (rsum_congr' rsum_add' rsum_mul' rsum_zero' rsum_comm rsum_blocks rsum_shift evalCoeffs_cl
  frob_add frob_mul frob_rsum frob_mod frob_eqCube frob_zero frob_one sub_char2 mle_rsum mle_mul' rsum_single decompG xPow_eq_npow addG_self frobG_64 lsbBits_bitsNat)
open Dsig.Piop.Twist (prodSkip sumTo interpAt NodesDistinct eval_eq_interpAt prodSkip_ne_zero)
open PanZk.Zkvm.TransparentRun PanZk.Zkvm.TransparentVm
open PanZk.Zkvm.TransparentOpeningWeight
open PanZk.Zkvm.TransparentOpeningPoints (BaseEmb emb_add G ofLimb0_mul_left192)
open PanZk.Zkvm.TransparentClosingSpec (wsum)

set_option autoImplicit false

variable {F : ChallengeField}

/-! ## Sums, products and powers -/

section Ring

variable {R : Type} [LawfulIntegralDomain R]

theorem rsum_mul_right (c : R) (f : Nat → R) (n : Nat) : rsum n (fun y => mul (f y) c) = mul (rsum n f) c := by
  rw [mul_comm, ← rsum_mul']
  exact rsum_congr' n fun y _ => mul_comm _ _

theorem npow_mul' (a : R) (m : Nat) : ∀ n : Nat, npow (npow a m) n = npow a (m * n)
  | 0 => rfl
  | n + 1 => by
    show mul (npow a m) (npow (npow a m) n) = _
    rw [npow_mul' a m n, ← npow_add, Nat.mul_succ, Nat.add_comm]

theorem frob_npow (a : R) (c : Nat) : ∀ u : Nat, sqIter (npow a u) c = npow (sqIter a c) u
  | 0 => frob_one c
  | u + 1 => by
    show sqIter (mul a (npow a u)) c = mul (sqIter a c) (npow (sqIter a c) u)
    rw [frob_mul, frob_npow a c u]

theorem sumTo_eq_rsum (f : Nat → R) : ∀ n : Nat, sumTo f n = rsum n f
  | 0 => rfl
  | n + 1 => by
    show add (sumTo f n) (f n) = add (rsum n f) (f n)
    rw [sumTo_eq_rsum f n]

theorem mul_ind (b : Bool) (y : R) : mul (ind b) y = if b then y else zero := by
  cases b
  · exact zero_mul y
  · exact one_mul y

end Ring

/-! ## `GF(2^64)` in the challenge field -/

/-- The steps' `F.base c.val` is `c` in limb `0`. -/
theorem base_eq (c : G) : (F.base c.val : F.E) = ofLimb0 c := by
  apply Dsig.BinField.K.ext
  show (List.range F.words).map (fun l => GF2_64.ofNat (((List.range F.words).map fun j => if j = 0 then c.val else 0).getD l 0)) =
    c :: List.replicate (F.words - 1) CommRingOps.zero
  have hw := TransparentVmSumcheck.words_pos F
  apply List.ext_getElem
  · rw [List.length_map, List.length_range, List.length_cons, List.length_replicate]; omega
  intro i h1 h2
  rw [List.length_map, List.length_range] at h1
  rw [List.getElem_map, List.getElem_range, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (by rw [List.length_map, List.length_range]; exact h1), List.getElem_map, List.getElem_range, Option.getD_some]
  cases i with
  | zero => exact GF2_64.ofNat_val c
  | succ i => rw [List.getElem_cons_succ, List.getElem_replicate]; rfl

theorem emb_add' (a b : G) : (ofLimb0 (add a b) : F.E) = add (ofLimb0 a) (ofLimb0 b) := emb_add a b

section Emb

variable [BaseEmb F]

theorem emb_mul (a b : G) : (ofLimb0 (mul a b) : F.E) = mul (ofLimb0 a) (ofLimb0 b) := BaseEmb.mul a b

theorem emb_one : (ofLimb0 (one : G) : F.E) = one := BaseEmb.one

theorem emb_zero : (ofLimb0 (zero : G) : F.E) = zero := BaseEmb.zero

theorem emb_sqIter : ∀ (n : Nat) (g : G), sqIter (ofLimb0 g : F.E) n = ofLimb0 (sqIter g n)
  | 0, _ => rfl
  | n + 1, g => by
    show sqIter (mul (ofLimb0 g : F.E) (ofLimb0 g)) n = ofLimb0 (sqIter (mul g g) n)
    rw [← emb_mul, emb_sqIter n (mul g g)]

theorem emb_npow (g : G) : ∀ n : Nat, (ofLimb0 (npow g n) : F.E) = npow (ofLimb0 g) n
  | 0 => emb_one
  | n + 1 => by
    show (ofLimb0 (mul g (npow g n)) : F.E) = mul (ofLimb0 g) (npow (ofLimb0 g) n)
    rw [emb_mul, emb_npow g n]

theorem emb_rsum (f : Nat → G) : ∀ n : Nat, (ofLimb0 (rsum n f) : F.E) = rsum n fun i => ofLimb0 (f i)
  | 0 => emb_zero
  | n + 1 => by
    show (ofLimb0 (add (rsum n f) (f n)) : F.E) = add (rsum n _) (ofLimb0 (f n))
    rw [emb_add', emb_rsum f n]

theorem emb_ind (b : Bool) : (ofLimb0 (ind b : G) : F.E) = ind b := by
  cases b
  · exact emb_zero
  · exact emb_one

theorem emb_prodSkip (f : Nat → G) (i : Nat) : ∀ n : Nat, (ofLimb0 (prodSkip f i n) : F.E) = prodSkip (fun j => ofLimb0 (f j)) i n
  | 0 => emb_one
  | n + 1 => by
    show (ofLimb0 (mul (prodSkip f i n) (if n = i then one else f n)) : F.E) =
      mul (prodSkip (fun j => ofLimb0 (f j)) i n) (if n = i then one else ofLimb0 (f n))
    rw [emb_mul, emb_prodSkip f i n]
    by_cases h : n = i
    · rw [ite_eq_left h, ite_eq_left h, emb_one]
    · rw [ite_eq_right h, ite_eq_right h]

theorem emb_ne_zero {g : G} (hg : g ≠ zero) : (ofLimb0 g : F.E) ≠ zero := fun h =>
  hg (Dsig.Spine.ofLimb0_inj (h.trans emb_zero.symm))

theorem emb_inv {g : G} (hg : g ≠ zero) : (ofLimb0 (LawfulField.inv g) : F.E) = LawfulField.inv (ofLimb0 g) := by
  have hp := emb_ne_zero (F := F) hg
  have h1 : mul (ofLimb0 g : F.E) (ofLimb0 (LawfulField.inv g)) = one := by
    rw [← emb_mul, LawfulField.mul_inv_cancel g hg, emb_one]
  have h2 : mul (LawfulField.inv (ofLimb0 g : F.E)) (ofLimb0 g) = one := by
    rw [mul_comm]; exact LawfulField.mul_inv_cancel _ hp
  calc (ofLimb0 (LawfulField.inv g) : F.E) = mul (mul (LawfulField.inv (ofLimb0 g)) (ofLimb0 g)) (ofLimb0 (LawfulField.inv g)) := by
        rw [h2, one_mul]
    _ = LawfulField.inv (ofLimb0 g) := by rw [mul_assoc, h1, mul_one]

end Emb

/-! ## The conjugates of `X` -/

/-- `X^(2^a)` in the challenge field. -/
def node (F : ChallengeField) (a : Nat) : F.E := ofLimb0 (xConj a)

/-- The 64 conjugates `X^(2^a)` of `GF(2^64)`'s generator, by squaring. -/
def conjList : Nat → G → List G
  | 0, _ => []
  | n + 1, g => g :: conjList n (mul g g)

theorem conjList_getD : ∀ (n : Nat) (g : G) (a : Nat), a < n → (conjList n g).getD a zero = sqIter g a
  | 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, _, 0, _ => rfl
  | n + 1, g, a + 1, h => conjList_getD n (mul g g) a (by omega)

theorem length_conjList : ∀ (n : Nat) (g : G), (conjList n g).length = n
  | 0, _ => rfl
  | n + 1, g => by rw [conjList, List.length_cons, length_conjList n]

/-- **The 64 conjugates of `X` are distinct** (`X` generates `GF(2^64)` over `GF(2)`). -/
theorem conjList_nodup : (conjList 64 GF2_64.X).Nodup := by decide +kernel

theorem conjList_get (a : Nat) (ha : a < 64) (h : a < (conjList 64 GF2_64.X).length) : (conjList 64 GF2_64.X)[a] = xConj a := by
  show _ = sqIter GF2_64.X a
  rw [← conjList_getD 64 GF2_64.X a ha, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]

theorem xConj_inj {a b : Nat} (ha : a < 64) (hb : b < 64) (h : xConj a = xConj b) : a = b := by
  have hn := List.pairwise_iff_getElem.mp conjList_nodup
  have hl := length_conjList 64 GF2_64.X
  rcases Nat.lt_trichotomy a b with hab | hab | hab
  · exact absurd (by rw [conjList_get a ha, conjList_get b hb, h]) (hn a b (by omega) (by omega) hab)
  · exact hab
  · exact absurd (by rw [conjList_get a ha, conjList_get b hb, h]) (hn b a (by omega) (by omega) hab)

theorem nodes_distinct [BaseEmb F] : NodesDistinct (node F) 64 := fun _ _ hi hj h =>
  xConj_inj hi hj (Dsig.Spine.ofLimb0_inj h)

/-! ## The steps' `s_a` are Lagrange's basis at the conjugates -/

section Lists

variable {R : Type} [LawfulField R]

theorem revInd {β : Type} {P : List β → Prop} (h0 : P []) (hs : ∀ L y, P L → P (L ++ [y])) : ∀ L, P L := by
  suffices h : ∀ M : List β, P M.reverse by
    intro L
    have := h L.reverse
    rwa [List.reverse_reverse] at this
  intro M
  induction M with
  | nil => exact h0
  | cons x M ih => rw [List.reverse_cons]; exact hs _ x ih

theorem prefL_snoc : ∀ (L : List F.E) (c y : F.E), prefL c (L ++ [y]) = prefL c L ++ [L.foldl (· * ·) c]
  | [], _, _ => rfl
  | x :: xs, c, y => by
    show c :: prefL (c * x) (xs ++ [y]) = c :: (prefL (c * x) xs ++ [xs.foldl (· * ·) (c * x)])
    rw [prefL_snoc xs (c * x) y]

theorem length_prefL : ∀ (c : F.E) (L : List F.E), (prefL c L).length = L.length
  | _, [] => rfl
  | c, x :: xs => by rw [prefL, List.length_cons, List.length_cons, length_prefL (c * x) xs]

theorem prodSkip_congr (f g : Nat → R) (i : Nat) : ∀ n : Nat, (∀ j, j < n → f j = g j) → prodSkip f i n = prodSkip g i n
  | 0, _ => rfl
  | n + 1, h => by
    show mul (prodSkip f i n) (if n = i then one else f n) = mul (prodSkip g i n) (if n = i then one else g n)
    rw [prodSkip_congr f g i n (fun j hj => h j (by omega)), h n (by omega)]

theorem getD_append_lt (L : List F.E) (y : F.E) (j : Nat) (h : j < L.length) : (L ++ [y]).getD j 0 = L.getD j 0 := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left h]

theorem getD_append_eq (L : List F.E) (y : F.E) : (L ++ [y]).getD L.length 0 = y := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl

theorem foldl_mul_eq : ∀ (L : List F.E) (c : F.E) (i : Nat), L.length ≤ i →
    L.foldl (· * ·) c = mul c (prodSkip (fun j => L.getD j 0) i L.length) := by
  refine revInd (P := fun L => ∀ (c : F.E) (i : Nat), L.length ≤ i →
    L.foldl (· * ·) c = mul c (prodSkip (fun j => L.getD j 0) i L.length)) ?_ ?_
  · intro c _ _; exact (mul_one c).symm
  · intro L y ih c i hi
    rw [List.length_append, List.length_singleton] at hi
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil, ih c i (by omega), List.length_append, List.length_singleton]
    show mul (mul c (prodSkip (fun j => L.getD j 0) i L.length)) y =
      mul c (mul (prodSkip (fun j => (L ++ [y]).getD j 0) i L.length) (if L.length = i then one else (L ++ [y]).getD L.length 0))
    rw [ite_eq_right (by omega), getD_append_eq, prodSkip_congr (fun j => (L ++ [y]).getD j 0) (fun j => L.getD j 0) i L.length
      (fun j hj => getD_append_lt L y j hj), mul_assoc]

/-- **A prefix product times a suffix product** is the product of all the others. -/
theorem prefSuf : ∀ (L : List F.E) (c d : F.E),
    List.zipWith (· * ·) (prefL c L) (prefL d L.reverse).reverse =
      (List.range L.length).map fun a => mul (mul c d) (prodSkip (fun j => L.getD j 0) a L.length) := by
  refine revInd (P := fun L => ∀ (c d : F.E), List.zipWith (· * ·) (prefL c L) (prefL d L.reverse).reverse =
      (List.range L.length).map fun a => mul (mul c d) (prodSkip (fun j => L.getD j 0) a L.length)) ?_ ?_
  · intro c d; rfl
  · intro L y ih c d
    rw [prefL_snoc, List.reverse_append, List.reverse_singleton, List.singleton_append]
    show List.zipWith (· * ·) (prefL c L ++ [L.foldl (· * ·) c]) (d :: prefL (d * y) L.reverse).reverse = _
    rw [List.reverse_cons, List.zipWith_append (by rw [length_prefL, List.length_reverse, length_prefL, List.length_reverse]),
      ih c (d * y), List.length_append, List.length_singleton, List.range_succ, List.map_append, List.zipWith_cons_cons,
      List.zipWith_nil_left]
    congr 1
    · refine List.map_congr_left fun a ha => ?_
      have ha' := List.mem_range.mp ha
      show mul (mul c (mul d y)) (prodSkip (fun j => L.getD j 0) a L.length) =
        mul (mul c d) (mul (prodSkip (fun j => (L ++ [y]).getD j 0) a L.length) (if L.length = a then one else (L ++ [y]).getD L.length 0))
      rw [ite_eq_right (by omega), getD_append_eq, prodSkip_congr (fun j => (L ++ [y]).getD j 0) (fun j => L.getD j 0) a L.length
        (fun j hj => getD_append_lt L y j hj)]
      field_alg
    · show [mul (L.foldl (· * ·) c) d] = [mul (mul c d) (mul (prodSkip (fun j => (L ++ [y]).getD j 0) L.length L.length)
        (if L.length = L.length then one else (L ++ [y]).getD L.length 0))]
      rw [ite_eq_left rfl, foldl_mul_eq L c L.length (Nat.le_refl _), prodSkip_congr (fun j => (L ++ [y]).getD j 0) (fun j => L.getD j 0)
        L.length L.length (fun j hj => getD_append_lt L y j hj)]
      congr 1
      field_alg

theorem filter_foldl_eq (f : Nat → G) (a : Nat) : ∀ n : Nat,
    ((List.range n).filter (· != a)).foldl (fun p a' => mul p (f a')) one = prodSkip f a n
  | 0 => rfl
  | n + 1 => by
    rw [List.range_succ, List.filter_append, List.foldl_append, filter_foldl_eq f a n]
    show _ = mul (prodSkip f a n) (if n = a then one else f n)
    by_cases h : n = a
    · subst h
      rw [ite_eq_left rfl, mul_one]
      rw [show [n].filter (· != n) = [] from by simp only [List.filter_cons, List.filter_nil, bne_self_eq_false]; rfl]
      rfl
    · rw [ite_eq_right h]
      rw [show [n].filter (· != a) = [n] from by simp only [List.filter_cons, List.filter_nil, bne_iff_ne, ne_eq, h, not_false_eq_true, ite_true]]
      rfl

end Lists

/-- `s_a`'s constant, `(Π_(a' ≠ a) (X^(2^a) + X^(2^a')))⁻¹`, in the challenge field. -/
theorem kap_eq [BaseEmb F] (a : Nat) (ha : a < 64) :
    (ofLimb0 (kap a) : F.E) = LawfulField.inv (prodSkip (fun j => sub (node F a) (node F j)) a 64) := by
  have hpe : prodSkip (fun j => sub (node F a) (node F j)) a 64 =
      (ofLimb0 (prodSkip (fun j => add (xConj a) (xConj j)) a 64) : F.E) := by
    rw [emb_prodSkip]
    refine prodSkip_congr _ _ a 64 fun j _ => ?_
    rw [sub_char2 F.add_self, emb_add']; rfl
  have hne : prodSkip (fun j => add (xConj a) (xConj j)) a 64 ≠ zero := by
    refine prodSkip_ne_zero 64 fun j hj hja h => hja ?_
    have : xConj a = xConj j := by
      have e : add (add (xConj a) (xConj j)) (xConj j) = add zero (xConj j) := congrArg (fun t => add t (xConj j)) h
      rwa [add_assoc, addG_self, add_zero, zero_add] at e
    exact (xConj_inj ha hj this).symm
  have hk : kap a = LawfulField.inv (prodSkip (fun j => add (xConj a) (xConj j)) a 64) :=
    congrArg GF2_64.inv (filter_foldl_eq (fun j => add (xConj a) (xConj j)) a 64)
  rw [hpe, ← emb_inv hne, hk]


theorem zipWith_range_map {β γ : Type} (f : Nat → β → γ) (g : Nat → β) (n : Nat) :
    List.zipWith f (List.range n) ((List.range n).map g) = (List.range n).map fun a => f a (g a) := by
  apply List.ext_getElem
  · rw [List.length_zipWith, List.length_map, List.length_map, List.length_range, Nat.min_self]
  intro i h1 h2
  rw [List.getElem_zipWith, List.getElem_map, List.getElem_map, List.getElem_range]

theorem getD_map_range' {β : Type} (f : Nat → β) (n i : Nat) (d : β) (hi : i < n) : ((List.range n).map f).getD i d = f i := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi, Option.map_some, Option.getD_some]

/-- **Entry `a` of the steps' `sVals`** is Lagrange's basis polynomial of the conjugate `a` at `x`. -/
theorem sVals_getD [BaseEmb F] (x : F.E) (a : Nat) (ha : a < 64) :
    (sVals x).getD a 0 = mul (prodSkip (fun j => sub x (node F j)) a 64)
      (LawfulField.inv (prodSkip (fun j => sub (node F a) (node F j)) a 64)) := by
  have hl : (shifts x).length = 64 := by rw [shifts, List.length_map, List.length_range]
  unfold sVals
  rw [prefSuf, hl, zipWith_range_map, getD_map_range' _ _ _ _ ha, base_eq, kap_eq a ha,
    prodSkip_congr (fun j => (shifts x).getD j 0) (fun j => sub x (node F j)) a 64 (fun j hj => by
      rw [shifts, getD_map_range' _ _ _ _ hj, base_eq, sub_char2 F.add_self]
      show add (ofLimb0 (xConj j)) (mul one x) = add x (ofLimb0 (xConj j))
      rw [one_mul, add_comm])]
  generalize prodSkip (fun j => sub x (node F j)) a 64 = P
  generalize LawfulField.inv (prodSkip (fun j => sub (node F a) (node F j)) a 64) = Q
  show (0 : F.E) + Q * (1 * 1 * P) = P * Q
  grind

/-! ## The base field: Lagrange at the conjugates -/

/-- `Σ_(u < 64) [bit_u g] α^u`. -/
def psi (α : F.E) (g : G) : F.E := rsum 64 fun u => mul (ind (g.val.testBit u)) (npow α u)

/-- At a conjugate `X^(2^c)` the sum is `g^(2^c)`. -/
theorem psi_node [BaseEmb F] (g : G) (c : Nat) : psi (node F c) g = sqIter (ofLimb0 g) c := by
  unfold psi node
  rw [rsum_congr' (g := fun u => ofLimb0 (mul (ind (g.val.testBit u)) (npow (xConj c) u))) 64
      (fun u _ => by rw [emb_mul, emb_ind, emb_npow]),
    ← emb_rsum, emb_sqIter]
  congr 1
  conv => rhs; rw [decompG g]
  rw [frob_rsum addG_self]
  refine rsum_congr' 64 fun u hu => ?_
  rw [mul_ind]
  by_cases hb : g.val.testBit u
  · rw [ite_eq_left hb, ite_eq_left hb, xPow_eq_npow u hu, frob_npow]; rfl
  · rw [ite_eq_right hb, ite_eq_right hb, frob_zero]

/-- **`Σ_(u < 64) [bit_u g] α^u = Σ_(a < 64) s_a(α) g^(2^a)`.** -/
theorem psi_lagrange [BaseEmb F] (α : F.E) (g : G) :
    psi α g = rsum 64 fun a => mul ((sVals α).getD a 0) (sqIter (ofLimb0 g) a) := by
  have hs : ∀ y : F.E, (⟨cl 64 fun u => ind (g.val.testBit u)⟩ : UniPoly F.E).eval y = psi y g := fun y => by
    show UniPoly.evalCoeffs _ y = _
    rw [evalCoeffs_cl]; rfl
  rw [← hs α, eval_eq_interpAt (node F) (fun c => sqIter (ofLimb0 g) c) 64 (by decide) nodes_distinct
    (⟨cl 64 fun u => ind (g.val.testBit u)⟩ : UniPoly F.E)
    (Nat.le_of_eq (Dsig.Crypto.RingSwitchSubfield.length_cl 64 fun u => ind (g.val.testBit u)))
    (fun c _ => by rw [hs, psi_node]) α,
    interpAt, sumTo_eq_rsum]
  refine rsum_congr' 64 fun a ha => ?_
  rw [sVals_getD α a ha, mul_comm]

/-! ## The extension -/

theorem extBit_split (x : F.E) (q r : Nat) (hr : r < 64) : extBit x (64 * q + r) = (coeff x.1 q).val.testBit r := by
  unfold extBit
  rw [show (64 * q + r) / 64 = q by omega, show (64 * q + r) % 64 = r by omega]

theorem comb_eq : ∀ (ps ds : List F.E) (c : F.E),
    comb c ps ds = add c (rsum ps.length fun q => mul (ds.getD q 0) (ps.getD q 0))
  | [], _, c => (add_zero c).symm
  | p :: ps, [], c => by
    show c = add c (rsum (ps.length + 1) fun q => mul (([] : List F.E).getD q 0) ((p :: ps).getD q 0))
    have h0 : (rsum (ps.length + 1) fun q => mul (([] : List F.E).getD q 0) ((p :: ps).getD q 0)) = zero :=
      (rsum_congr' (g := fun _ => zero) _ (fun q _ => by show mul (0 : F.E) _ = zero; exact zero_mul _)).trans (rsum_zero' _)
    rw [h0, add_zero]
  | p :: ps, d :: ds, c => by
    show comb (c + d * p) ps ds = _
    rw [comb_eq ps ds, List.length_cons, rsum_shift]
    show add (add c (mul d p)) _ = add c (add (mul d p) _)
    rw [add_assoc]
    rfl

theorem prefL_replicate_getD (β : F.E) : ∀ (n q : Nat) (c : F.E), q < n → (prefL c (List.replicate n β)).getD q 0 = mul c (npow β q)
  | 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, 0, c, _ => (mul_one c).symm
  | n + 1, q + 1, c, h => by
    rw [List.replicate_succ]
    show (prefL (c * β) (List.replicate n β)).getD q 0 = _
    rw [prefL_replicate_getD β n q (c * β) (by omega)]
    show mul (mul c β) (npow β q) = mul c (mul β (npow β q))
    rw [mul_assoc]

/-- **Entry `c` of the steps' `tVals`**: `Σ_(v < w) d_(c,v) α^(64 v)`. -/
theorem tVals_getD (tc : List (List F.E)) (htc : tc.length = F.words) (α : F.E) (c : Nat) (hc : c < F.words) :
    (tVals tc α).getD c 0 = rsum F.words fun v => mul ((tc.getD c []).getD v zero) (npow α (64 * v)) := by
  unfold tVals
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem (by rw [htc]; exact hc), Option.map_some,
    Option.getD_some, comb_eq, show ∀ y : F.E, add 0 y = y from zero_add, length_prefL, List.length_replicate]
  refine rsum_congr' F.words fun v hv => ?_
  have hrow : tc.getD c [] = tc[c]'(by rw [htc]; exact hc) := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem, Option.getD_some]
  rw [prefL_replicate_getD _ _ _ _ hv, show ∀ y : F.E, mul 1 y = y from one_mul, sqIter_eq, npow_mul', hrow]
  rfl

/-- **`φ_α(x)` in the conjugates of `x`**, from the field's two facts: limb `v` is the relative trace of `e_v x`, and the conjugates of
`e_v` are the constants `tc`. -/
theorem phi_frob [BaseEmb F] (tc : List (List F.E)) (htc : tc.length = F.words) (e : Nat → F.E)
    (hlimb : ∀ (x : F.E) (v : Nat), v < F.words →
      (ofLimb0 (coeff x.1 v) : F.E) = rsum F.words fun b => sqIter (mul (e v) x) (64 * b))
    (hconj : ∀ i v, v < F.words → sqIter (e v) i = (tc.getD (i % F.words) []).getD v zero) (α x : F.E) :
    phi F.bits (fun k => extBit x k) α =
      rsum 64 fun a => mul ((sVals α).getD a 0) (rsum F.words fun j =>
        mul ((tVals tc α).getD ((a + 64 * j) % F.words) 0) (sqIter x (a + 64 * j))) := by
  have hw := TransparentVmSumcheck.words_pos F
  unfold phi
  rw [evalCoeffs_cl, F.bits_eq_words, rsum_blocks]
  -- each limb's 64 bits
  rw [rsum_congr' (g := fun q => mul (npow α (64 * q)) (psi α (coeff x.1 q))) F.words (fun q _ => by
      unfold psi
      rw [← rsum_mul']
      refine rsum_congr' 64 fun r hr => ?_
      show mul (ind (extBit x (64 * q + r))) _ = _
      rw [extBit_split x q r hr, npow_add]
      field_alg)]
  rw [rsum_congr' (g := fun q => rsum 64 fun a => rsum F.words fun b =>
        mul (npow α (64 * q)) (mul ((sVals α).getD a 0) (mul ((tc.getD ((a + 64 * b) % F.words) []).getD q zero) (sqIter x (a + 64 * b)))))
      F.words (fun q hq => by
        rw [psi_lagrange, ← rsum_mul']
        refine rsum_congr' 64 fun a _ => ?_
        rw [hlimb x q hq, frob_rsum F.add_self, ← rsum_mul', ← rsum_mul']
        refine rsum_congr' F.words fun b _ => ?_
        rw [BinExt320.sqIter_add, frob_mul, show 64 * b + a = a + 64 * b by omega, hconj _ q hq]),
    rsum_comm]
  refine rsum_congr' 64 fun a _ => ?_
  rw [rsum_comm, ← rsum_mul']
  refine rsum_congr' F.words fun b _ => ?_
  rw [tVals_getD tc htc α _ (Nat.mod_lt _ hw), ← rsum_mul_right, ← rsum_mul']
  refine rsum_congr' F.words fun q _ => ?_
  field_alg

/-! ## The cube -/

theorem prodL_mul (c d : F.E) : ∀ xs : List F.E, prodL (c * d) xs = c * prodL d xs
  | [] => rfl
  | x :: xs => by
    show prodL (c * d * x) xs = c * prodL (d * x) xs
    rw [show c * d * x = c * (d * x) by grind, prodL_mul c (d * x) xs]

theorem conjProd_scale (ps : List (F.E × F.E)) (c : F.E) (i : Nat) : conjProd ps c i = c * conjProd ps 1 i := by
  unfold conjProd
  rw [← prodL_mul, show c * 1 = c by grind]

theorem conjProd_cons (z0 r : F.E) (ps : List (F.E × F.E)) (c : F.E) (i : Nat) :
    conjProd ((z0, r) :: ps) c i = c * (1 + r + sqIter z0 i) * conjProd ps 1 i := by
  unfold conjProd
  rw [List.map_cons, ← prodL_mul, show c * (1 + r + sqIter z0 i) * 1 = c * conjFactor i (z0, r) by unfold conjFactor; grind]
  rfl

/-- **`mle r (c eq(z, ·)^(2^i)) = c Π_t (1 + r_t + z_t^(2^i))`**, in characteristic two. -/
theorem mle_eqCube_conj (i : Nat) : ∀ (rs z : List F.E) (c : F.E), z.length = rs.length →
    mle rs (fun bs => mul c (sqIter (eqCube z bs) i)) = conjProd (z.zip rs) c i
  | [], [], c, _ => by
    show mul c (sqIter one i) = c
    rw [frob_one, mul_one]
  | [], _ :: _, _, h => by simp at h
  | _ :: _, [], _, h => by simp at h
  | r :: rs, z0 :: z, c, h => by
    have hl : z.length = rs.length := by simpa using h
    simp only [mle, eqCube]
    rw [show (fun bs => mul c (sqIter (mul (sub one z0) (eqCube z bs)) i)) =
          (fun bs => mul (mul c (sqIter (sub one z0) i)) (sqIter (eqCube z bs) i)) from funext fun _ => by rw [frob_mul]; field_alg,
      show (fun bs => mul c (sqIter (mul z0 (eqCube z bs)) i)) =
          (fun bs => mul (mul c (sqIter z0 i)) (sqIter (eqCube z bs) i)) from funext fun _ => by rw [frob_mul]; field_alg,
      mle_eqCube_conj i rs z _ hl, mle_eqCube_conj i rs z _ hl, List.zip_cons_cons,
      conjProd_scale (z.zip rs) (mul c (sqIter (sub one z0) i)) i, conjProd_scale (z.zip rs) (mul c (sqIter z0 i)) i, conjProd_cons,
      sub_char2 F.add_self, sub_char2 F.add_self, frob_add F.add_self, frob_one]
    generalize conjProd (z.zip rs) 1 i = P
    generalize sqIter z0 i = w
    show c * (1 + w) * P + r * (c * w * P + c * (1 + w) * P) = c * (1 + r + w) * P
    have h2 : ∀ a : F.E, a + a = 0 := F.add_self
    have e : c * (1 + w) * P + r * (c * w * P + c * (1 + w) * P) = c * (1 + r + w) * P + r * c * P * ((w + w) + (1 + 1)) := by
      grind
    rw [e, h2, h2]
    grind

/-! ## The steps' sums -/

theorem foldr_map_range (g : Nat → F.E) : ∀ (n : Nat) (c : F.E),
    ((List.range n).map g).foldr (· + ·) c = add (rsum n g) c
  | 0, c => (zero_add c).symm
  | n + 1, c => by
    rw [List.range_succ, List.map_append, List.foldr_append, foldr_map_range g n]
    show add (rsum n g) (g n + c) = add (add (rsum n g) (g n)) c
    rw [add_assoc]; rfl

theorem sumE_map_range (g : Nat → F.E) (n : Nat) : sumE ((List.range n).map g) = rsum n g := by
  unfold sumE
  rw [foldr_map_range, show ∀ y : F.E, add y 0 = y from add_zero]

theorem wsum_map_range (L : List F.E) (f : Nat → F.E) {n : Nat} (hL : L.length = n) :
    wsum L ((List.range n).map f) = rsum n fun a => mul (L.getD a 0) (f a) := by
  have e : List.zipWith (· * ·) L ((List.range n).map f) = (List.range n).map fun a => L.getD a 0 * f a := by
    apply List.ext_getElem
    · rw [List.length_zipWith, List.length_map, List.length_map, List.length_range, hL, Nat.min_self]
    intro i h1 h2
    rw [List.length_map, List.length_range] at h2
    rw [List.getElem_zipWith, List.getElem_map, List.getElem_map, List.getElem_range, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by rw [hL]; exact h2), Option.getD_some]
  unfold wsum
  rw [e]
  exact sumE_map_range _ n

theorem length_sVals [BaseEmb F] (x : F.E) : (sVals x).length = 64 := by
  have hl : (shifts x).length = 64 := by rw [shifts, List.length_map, List.length_range]
  unfold sVals
  rw [prefSuf, hl, zipWith_range_map, List.length_map, List.length_range]

/-! ## The weight -/

theorem combinedHiWeight_one (n : Nat) (z : List F.E) (v η : F.E) (y : Nat) :
    combinedHiWeight n [(z, v)] η y = eqCube (z.drop 6) (lsbBits n y) := by
  show add (eqCube (z.drop 6) (lsbBits n y)) (mul η zero) = _
  rw [mul_zero, add_zero]

/-- **The weight the steps compute is the true one**, over any challenge field with the two facts: for one claim `(z, v)` whose point has
as many coordinates after the sixth as there are rounds, `frobSum (sVals α) (tVals tc α)` of the coordinates and the rounds' challenges is
the multilinear extension at the challenges of `y ↦ φ_α(eq(z[6..], y))`, the weight `BinPcsMember.Honest` ends the sum-check on. -/
theorem frobSum_true [BaseEmb F] (tc : List (List F.E)) (htc : tc.length = F.words) (e : Nat → F.E)
    (hlimb : ∀ (x : F.E) (v : Nat), v < F.words →
      (ofLimb0 (coeff x.1 v) : F.E) = rsum F.words fun b => sqIter (mul (e v) x) (64 * b))
    (hconj : ∀ i v, v < F.words → sqIter (e v) i = (tc.getD (i % F.words) []).getD v zero)
    (α η v : F.E) (z rs : List F.E) (hz : (z.drop 6).length = rs.length) :
    frobSum (sVals α) (tVals tc α) ((z.drop 6).zip rs) =
      mle rs fun bs => phi F.bits (fun k => extBit (combinedHiWeight rs.length [(z, v)] η (bitsNat bs)) k) α := by
  rw [mle_congr_len rs _ (fun bs => rsum 64 fun a => mul ((sVals α).getD a 0) (rsum F.words fun j =>
        mul ((tVals tc α).getD ((a + 64 * j) % F.words) 0) (sqIter (eqCube (z.drop 6) bs) (a + 64 * j))))
      (fun bs hbs => by rw [combinedHiWeight_one, ← hbs, lsbBits_bitsNat, phi_frob tc htc e hlimb hconj]),
    mle_rsum]
  unfold frobSum
  rw [wsum_map_range _ _ (length_sVals α)]
  refine rsum_congr' 64 fun a _ => ?_
  rw [mle_mul', mle_rsum, sumE_map_range]
  congr 1
  exact rsum_congr' F.words fun j _ => (mle_eqCube_conj _ rs _ _ hz).symm

/-! ## `GF(2^192)` -/

/-- The dual of `1, Z, Z^2` under the trace of `GF(8)` over `GF(2)`: `1, Z^2, Z`. -/
def e192 (v : Nat) : bin192.E := [K192.ofWords 1 0 0, K192.ofWords 0 0 1, K192.ofWords 0 1 0].getD v zero

/-- `1, Z, Z^2`. -/
def zp192 (u : Nat) : bin192.E := [K192.ofWords 1 0 0, K192.ofWords 0 1 0, K192.ofWords 0 0 1].getD u zero

/-- `e_v Z^u` is in `GF(8)` and its trace there is `1` exactly when `u = v`. -/
theorem dual192_ok : ((List.range 3).all fun v => (List.range 3).all fun u =>
    (sqIter (mul (e192 v) (zp192 u)) 3 == mul (e192 v) (zp192 u)) &&
      (rsum 3 (fun b => sqIter (mul (e192 v) (zp192 u)) b) == if u = v then one else zero)) = true := by
  decide +kernel

/-- `e_v` is in `GF(8)` and its conjugates are `dualZ192`. -/
theorem conj192_ok : ((List.range 3).all fun v => (sqIter (e192 v) 3 == e192 v) &&
    (List.range 3).all fun c => sqIter (e192 v) c == (dualZ192.getD c []).getD v zero) = true := by
  decide +kernel

theorem decomp192 (x : bin192.E) : x = rsum 3 fun u => mul (ofLimb0 (coeff x.1 u)) (zp192 u) := by
  obtain ⟨l, hl⟩ := x
  match l, hl with
  | [a, b, c], _ =>
    apply K.ext
    show [a, b, c] = (add (add (add zero (mul (ofLimb0 a) (zp192 0))) (mul (ofLimb0 b) (zp192 1))) (mul (ofLimb0 c) (zp192 2))).1
    rw [K.add_val, K.add_val, K.add_val, ofLimb0_mul_left192, ofLimb0_mul_left192, ofLimb0_mul_left192]
    show [a, b, c] = padd (padd (padd (List.replicate 3 zero) [mul a one, mul a zero, mul a zero]) [mul b zero, mul b one, mul b zero])
      [mul c zero, mul c zero, mul c one]
    simp only [mul_one, mul_zero]
    show [a, b, c] = [add (add (add zero a) zero) zero, add (add (add zero zero) b) zero, add (add (add zero zero) zero) c]
    simp only [add_zero, zero_add]

/-- **Limb `v` of `x` is `Σ_(b < 3) (e_v x)^(2^(64 b))`.** -/
theorem limb192 (x : bin192.E) (v : Nat) (hv : v < bin192.words) :
    (ofLimb0 (coeff x.1 v) : bin192.E) = rsum bin192.words fun b => sqIter (mul (e192 v) x) (64 * b) := by
  have hv3 : v < 3 := hv
  have hd := fun u (hu : u < 3) => List.all_eq_true.mp (List.all_eq_true.mp dual192_ok v (List.mem_range.mpr hv3)) u (List.mem_range.mpr hu)
  show _ = rsum 3 fun b => sqIter (mul (e192 v) x) (64 * b)
  conv => rhs; rw [decomp192 x]
  rw [rsum_congr' (g := fun b => rsum 3 fun u => mul (ofLimb0 (coeff x.1 u)) (sqIter (mul (e192 v) (zp192 u)) b)) 3 (fun b hb => by
      rw [← rsum_mul', frob_rsum bin192.add_self]
      refine rsum_congr' 3 fun u hu => ?_
      have h := hd u hu
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      rw [show mul (e192 v) (mul (ofLimb0 (coeff x.1 u)) (zp192 u)) = mul (ofLimb0 (coeff x.1 u)) (mul (e192 v) (zp192 u)) by field_alg,
        frob_mul, emb_sqIter, frobG_64, frob_mod _ 3 h.1 (64 * b), show 64 * b % 3 = b by omega])]
  rw [rsum_comm, rsum_congr' (g := fun u => if u = v then ofLimb0 (coeff x.1 u) else zero) 3 (fun u hu => by
      have h := hd u hu
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      rw [rsum_mul', h.2]
      by_cases huv : u = v
      · rw [ite_eq_left huv, ite_eq_left huv, mul_one]
      · rw [ite_eq_right huv, ite_eq_right huv, mul_zero]),
    rsum_single _ v (fun u hu => ite_eq_right hu) 3]
  simp only [hv3, ↓reduceIte]

theorem conj192 (i v : Nat) (hv : v < bin192.words) :
    sqIter (e192 v) i = (dualZ192.getD (i % bin192.words) []).getD v zero := by
  have hv3 : v < 3 := hv
  have h := List.all_eq_true.mp conj192_ok v (List.mem_range.mpr hv3)
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  rw [frob_mod _ 3 h.1 i]
  exact beq_iff_eq.mp (List.all_eq_true.mp h.2 (i % 3) (List.mem_range.mpr (Nat.mod_lt _ (by decide))))

/-- **Over `GF(2^192)` the weight the opening's steps compute is the ring switch's true weight**: for one claim `(z, v)` and as many
rounds as the point has coordinates after the sixth, `frobSum (sVals α) (tVals dualZ192 α)` of the coordinates and the rounds' challenges
is the multilinear extension at the challenges of `y ↦ φ_α(eq(z[6..], y))`. -/
theorem weight_true192 (α η v : bin192.E) (z rs : List bin192.E) (hz : (z.drop 6).length = rs.length) :
    frobSum (sVals α) (tVals dualZ192 α) ((z.drop 6).zip rs) =
      mle rs fun bs => phi bin192.bits (fun k => extBit (combinedHiWeight rs.length [(z, v)] η (bitsNat bs)) k) α :=
  frobSum_true dualZ192 rfl e192 limb192 conj192 α η v z rs hz

/-- **The weight `Opened` reads is the true one**, for every point: `weightOf` with the constants `dualZ192` is the multilinear extension
at the rounds' challenges of `y ↦ φ_α(eq(z[6..], y))`, `α` the coin it reads. -/
theorem weightOf_true192 (S : Streams) (R : TransparentOpeningWhole.Rest bin192) (hR : R.tc = dualZ192) (b : Nat)
    (z : List bin192.E) (η v : bin192.E) :
    TransparentOpeningWhole.weightOf S R b z =
      mle (roundChs bin192 S b (z.length - 6)) fun bs =>
        phi bin192.bits (fun k => extBit (combinedHiWeight (z.length - 6) [(z, v)] η (bitsNat bs)) k)
          (extAt S 1 (17 * b + bin192.words)) := by
  have hl : (roundChs bin192 S b (z.length - 6)).length = z.length - 6 := by
    rw [roundChs, List.length_map, List.length_range]
  have h := weight_true192 (extAt S 1 (17 * b + bin192.words)) η v z (roundChs bin192 S b (z.length - 6))
    (by rw [List.length_drop, hl])
  rw [hl] at h
  unfold TransparentOpeningWhole.weightOf
  rw [hR]
  exact h

#assert_std_axioms conjList_nodup nodes_distinct sVals_getD psi_lagrange tVals_getD phi_frob mle_eqCube_conj frobSum_true
  dual192_ok conj192_ok limb192 conj192 weight_true192 weightOf_true192

end PanZk.Zkvm.TransparentOpeningWeightTrue
