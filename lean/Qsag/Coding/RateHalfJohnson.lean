module
public import Qsag.Coding.BeepReedSolomon
public import Qsag.Coding.Cwyz26
public import Qsag.Coding.AboveJohnsonWhir
public import Qsag.Math.QuinticExt5
public import Qsag.Math.Tactic.CommRing
import Qsag.Tactic.AssuranceKit

/-!
# Rate-1/2 Stage 0 at the Johnson radius

The rate-1/2 zk-Hem v2 profiles (wire tags 18–19) run Stage 0 on `n = 2^(logCells + 1 - s)`
fibers with `s` binary affine folds (`cwyz_duet_fold_fp5`). This module certifies a Stage-0 query
budget at a fiber agreement `A` between the Johnson radius and the unique-decoding radius, at
`2^-266` per round, from proved statements over `F_{p^5}`:

* fold level `j < s` runs at degree `degAt j = (n/2 + 3) 2^j - 1` and threshold
  `agreeAt j = 2^j (A - 2) + 2`, the degree and agreement of the antipodal lift
  (`fold_pair_lift`); with `slicedParamsOk_sound`, a far parent word has a close fold output on at
  most `2^-266 |F|²` challenge pairs, and is far at the next level down otherwise
  (`check_fold_rounds`);
* a Stage-0 word is either in a Johnson list of at most `L` codewords at the top level, which five
  out-of-domain points pin to one member except on a `2^-266` fraction (`check_entry_list`), or
  far at the top (`far_of_not_in_list`);
* a far final word passes the queries with probability below `(A - 1)_Q / (n)_Q < 2^-266`
  (`check_queries`);
* the mask line meets the arithmetic hypotheses of DKT26 Theorem 5.12 (cited) at `maskM`
  (`check_mask`).

`quinticEnum` lists every element of `F_{p^5}` once, so the challenge set and the sample space in
these statements are the whole field. The composition of the rounds into the v2 round-by-round
bound is the accounting of `crates/qsag-agg/src/zk_hem/v2/bounds.rs`, which is not formalized.
-/

public section
namespace Qsag
namespace RateHalfJohnson
set_option autoImplicit false
set_option exponentiation.threshold 4096
open CommRingOps Beep

/-! ## The whole field as a list -/

theorem nodup_map_on {α β : Type} (f : α → β) :
    ∀ {l : List α}, (∀ x ∈ l, ∀ y ∈ l, f x = f y → x = y) → l.Nodup → (l.map f).Nodup
  | [], _, _ => .nil
  | x :: xs, hinj, hnd => by
    obtain ⟨hx, hxs⟩ := List.nodup_cons.mp hnd
    rw [List.map_cons]
    refine List.nodup_cons.mpr ⟨fun hm => ?_,
      nodup_map_on f (fun a ha b hb => hinj a (.tail _ ha) b (.tail _ hb)) hxs⟩
    obtain ⟨y, hy, hyx⟩ := List.mem_map.mp hm
    exact hx (hinj x (.head _) y (.tail _ hy) hyx.symm ▸ hy)

theorem range_nodup : ∀ n : Nat, (List.range n).Nodup
  | 0 => by rw [List.range_zero]; exact .nil
  | n + 1 => by
    rw [List.range_succ]
    refine List.nodup_append.mpr ⟨range_nodup n, List.pairwise_singleton _ _, ?_⟩
    intro a ha b hb hab
    rw [List.mem_singleton] at hb
    have := List.mem_range.mp ha
    omega

/-- Every Goldilocks element, once. -/
def goldilocksEnum : List Goldilocks := (List.range goldilocksPrime).map Goldilocks.ofNat

theorem mem_goldilocksEnum (a : Goldilocks) : a ∈ goldilocksEnum := by
  refine List.mem_map.mpr ⟨a.val, List.mem_range.mpr a.isLt, Goldilocks.ext ?_⟩
  rw [Goldilocks.ofNat_val]
  exact Nat.mod_eq_of_lt a.isLt

theorem goldilocksEnum_nodup : goldilocksEnum.Nodup := by
  refine nodup_map_on _ (fun x hx y hy hxy => ?_) (range_nodup _)
  have h := congrArg Goldilocks.val hxy
  rw [Goldilocks.ofNat_val, Goldilocks.ofNat_val, Nat.mod_eq_of_lt (List.mem_range.mp hx),
    Nat.mod_eq_of_lt (List.mem_range.mp hy)] at h
  exact h

theorem goldilocksEnum_length : goldilocksEnum.length = goldilocksPrime := by
  rw [goldilocksEnum, List.length_map, List.length_range]

theorem flatMap_cons_nodup {α : Type} (T : List (List α)) (hT : T.Nodup) :
    ∀ xs : List α, xs.Nodup → (xs.flatMap (fun x => T.map (x :: ·))).Nodup
  | [], _ => .nil
  | x :: xs, h => by
    obtain ⟨hx, hxs⟩ := List.nodup_cons.mp h
    rw [List.flatMap_cons]
    refine List.nodup_append.mpr ⟨nodup_map_on _ (fun a _ b _ hab => (List.cons.inj hab).2) hT,
      flatMap_cons_nodup T hT xs hxs, ?_⟩
    intro a ha b hb hab
    obtain ⟨t, _, rfl⟩ := List.mem_map.mp ha
    obtain ⟨y, hy, hb'⟩ := List.mem_flatMap.mp hb
    obtain ⟨t', _, rfl⟩ := List.mem_map.mp hb'
    have hxy : x = y := (List.cons.inj hab).1
    exact hx (hxy ▸ hy)

theorem tuples_nodup {α : Type} (Fs : List α) (hFs : Fs.Nodup) :
    ∀ m : Nat, (tuples Fs m).Nodup
  | 0 => by rw [tuples_zero]; exact List.pairwise_singleton _ _
  | m + 1 => by
    rw [tuples_succ]
    exact flatMap_cons_nodup _ (tuples_nodup Fs hFs m) Fs hFs

/-- The element with coordinates `l[0], …, l[4]`. -/
def ofCoords (l : List Goldilocks) : QuinticGoldilocks :=
  ⟨l.getD 0 Goldilocks.zero, l.getD 1 Goldilocks.zero, l.getD 2 Goldilocks.zero,
    l.getD 3 Goldilocks.zero, l.getD 4 Goldilocks.zero⟩

/-- Every element of `F_{p^5}`, once. -/
def quinticEnum : List QuinticGoldilocks := (tuples goldilocksEnum 5).map ofCoords

theorem mem_quinticEnum (x : QuinticGoldilocks) : x ∈ quinticEnum := by
  refine List.mem_map.mpr ⟨[x.c0, x.c1, x.c2, x.c3, x.c4],
    mem_tuples_of_length goldilocksEnum mem_goldilocksEnum _, ?_⟩
  cases x; rfl

theorem quinticEnum_nodup : quinticEnum.Nodup := by
  refine nodup_map_on _ (fun l hl l' hl' h => ?_) (tuples_nodup _ goldilocksEnum_nodup 5)
  have h5 := mem_tuples_length goldilocksEnum 5 l hl
  have h5' := mem_tuples_length goldilocksEnum 5 l' hl'
  match l, l', h5, h5' with
  | [a0, a1, a2, a3, a4], [b0, b1, b2, b3, b4], _, _ =>
    have e : (⟨a0, a1, a2, a3, a4⟩ : QuinticGoldilocks) = ⟨b0, b1, b2, b3, b4⟩ := h
    cases e; rfl

/-- `|F_{p^5}|`. -/
def fieldOrder : Nat := goldilocksPrime ^ 5

theorem quinticEnum_length : quinticEnum.length = fieldOrder := by
  rw [quinticEnum, List.length_map, tuples_length, goldilocksEnum_length]; rfl

theorem fieldOrder_eq : fieldOrder = Beep.quinticGoldilocksOrder := by
  decide +kernel

/-! ## The deployed antipodal fold and its lift

`cwyz_duet_fold_fp5` folds the two values `w(x), w(-x)` of a fiber pair into
`odd + (α + β y)(even + θ odd)` at `y = x²`, with `even = (w(x) + w(-x)) / 2` and
`odd = (w(x) - w(-x)) / (2x)`. `foldPair w r θ` is the pair `(odd, even + θ odd)` on the child
domain, where `r y` is the parent point squaring to `y`; the fold output at challenge `(α, β)` is
the word `affineMcaAccepts` compares with. -/

section Lift
variable {F : Type} [LawfulField F]

/-- `(w(r y) + w(-r y)) / 2`. -/
@[expose] def evenHalf (w r : F → F) (y : F) : F :=
  mul (add (w (r y)) (w (neg (r y)))) (LawfulField.inv (add one one))

/-- `(w(r y) - w(-r y)) / (2 r y)`. -/
@[expose] def oddHalf (w r : F → F) (y : F) : F :=
  mul (sub (w (r y)) (w (neg (r y)))) (LawfulField.inv (mul (add one one) (r y)))

/-- The pair folded by `cwyz_duet_fold_fp5` at the mixing challenge `θ`. -/
@[expose] def foldPair (w r : F → F) (θ : F) : (F → F) × (F → F) :=
  (oddHalf w r, fun y => add (evenHalf w r y) (mul θ (oddHalf w r y)))

/-- The parent domain: both square roots `r y, -r y` of every child point. -/
def parentDom (D : List F) (r : F → F) : List F := D.flatMap (fun y => [r y, neg (r y)])

/-- Coefficients of `a(X²) + X b(X²)`. -/
def interleave : List F → List F → List F
  | [], bs => bs.flatMap (fun b => [zero, b])
  | a :: as, [] => a :: zero :: interleave as []
  | a :: as, b :: bs => a :: b :: interleave as bs

theorem evalCoeffs_odd_only (x : F) : ∀ bs : List F,
    RoundPoly.evalCoeffs (bs.flatMap (fun b => [zero, b])) x =
      mul x (RoundPoly.evalCoeffs bs (mul x x))
  | [] => by
    rw [List.flatMap_nil, RoundPoly.evalCoeffs_nil, RoundPoly.evalCoeffs_nil,
      LawfulCommRing.mul_zero]
  | b :: bs => by
    rw [List.flatMap_cons, List.cons_append, List.cons_append, List.nil_append,
      RoundPoly.evalCoeffs_cons, RoundPoly.evalCoeffs_cons, RoundPoly.evalCoeffs_cons,
      evalCoeffs_odd_only x bs]
    constructive_ring

theorem evalCoeffs_interleave (x : F) : ∀ a b : List F,
    RoundPoly.evalCoeffs (interleave a b) x =
      add (RoundPoly.evalCoeffs a (mul x x)) (mul x (RoundPoly.evalCoeffs b (mul x x)))
  | [], bs => by
    show RoundPoly.evalCoeffs (bs.flatMap (fun b => [zero, b])) x = _
    rw [evalCoeffs_odd_only, RoundPoly.evalCoeffs_nil, LawfulCommRing.zero_add]
  | a :: as, [] => by
    show RoundPoly.evalCoeffs (a :: zero :: interleave as []) x = _
    rw [RoundPoly.evalCoeffs_cons, RoundPoly.evalCoeffs_cons, evalCoeffs_interleave x as [],
      RoundPoly.evalCoeffs_cons]
    simp only [RoundPoly.evalCoeffs_nil]
    constructive_ring
  | a :: as, b :: bs => by
    show RoundPoly.evalCoeffs (a :: b :: interleave as bs) x = _
    rw [RoundPoly.evalCoeffs_cons, RoundPoly.evalCoeffs_cons, evalCoeffs_interleave x as bs,
      RoundPoly.evalCoeffs_cons, RoundPoly.evalCoeffs_cons]
    constructive_ring

theorem interleave_length_le : ∀ (a b : List F) (k : Nat), a.length ≤ k → b.length ≤ k →
    (interleave a b).length ≤ 2 * k
  | [], bs, k, _, hb => by
    show (bs.flatMap (fun b => [zero, b])).length ≤ 2 * k
    rw [flatMap_const_length 2 _ bs (fun _ _ => rfl)]
    omega
  | a :: as, [], k, ha, _ => by
    show (a :: zero :: interleave as []).length ≤ 2 * k
    rw [List.length_cons, List.length_cons]
    rw [List.length_cons] at ha
    have := interleave_length_le as [] (k - 1) (by omega) (by simp)
    omega
  | a :: as, b :: bs, k, ha, hb => by
    show (a :: b :: interleave as bs).length ≤ 2 * k
    rw [List.length_cons, List.length_cons]
    rw [List.length_cons] at ha hb
    have := interleave_length_le as bs (k - 1) (by omega) (by omega)
    omega

/-- `even + r odd = w(r)` and `even - r odd = w(-r)`. -/
theorem halves_recombine [DecidableEq F] (htwo : add (one : F) one ≠ zero) (w r : F → F) (y : F)
    (hr0 : r y ≠ zero) :
    add (evenHalf w r y) (mul (r y) (oddHalf w r y)) = w (r y) ∧
      add (evenHalf w r y) (mul (neg (r y)) (oddHalf w r y)) = w (neg (r y)) := by
  have h2r : mul (add one one) (r y) ≠ zero := fun h => by
    rcases LawfulField.mul_eq_zero h with h | h
    · exact htwo h
    · exact hr0 h
  have hk2 := LawfulField.mul_inv_cancel htwo
  have hk := LawfulField.mul_inv_cancel h2r
  unfold evenHalf oddHalf
  generalize LawfulField.inv (add (one : F) one) = k2 at hk2
  generalize LawfulField.inv (mul (add (one : F) one) (r y)) = k at hk
  generalize w (r y) = a
  generalize w (neg (r y)) = b
  have cancel : ∀ u v : F, mul (add (one : F) one) (sub u v) = zero → u = v := fun u v h => by
    rcases LawfulField.mul_eq_zero h with h | h
    · exact absurd h htwo
    · exact LawfulCommRing.sub_eq_zero_iff.mp h
  constructor
  · apply cancel
    have e : mul (add one one) (sub (add (mul (add a b) k2) (mul (r y) (mul (sub a b) k))) a) =
        sub (add (mul (add a b) (mul (add one one) k2))
          (mul (sub a b) (mul (mul (add one one) (r y)) k))) (mul (add one one) a) := by
      constructive_ring
    rw [e, hk2, hk]
    constructive_ring
  · apply cancel
    have e : mul (add one one)
        (sub (add (mul (add a b) k2) (mul (neg (r y)) (mul (sub a b) k))) b) =
        sub (sub (mul (add a b) (mul (add one one) k2))
          (mul (sub a b) (mul (mul (add one one) (r y)) k))) (mul (add one one) b) := by
      constructive_ring
    rw [e, hk2, hk]
    constructive_ring

/-- The parent polynomial of a correlated pair `(F_p, G_p)` for `foldPair w r θ`:
    `(G_p - θ F_p)(X²) + X F_p(X²)`. -/
def liftPoly (θ : F) (Fp Gp : List F) : List F :=
  interleave (rawAddCoeffs Gp (Fp.map (mul (neg θ)))) Fp

/-- **Antipodal lift.** A correlated pair for the fold pair with joint agreement on `k` child
    points gives a parent polynomial with at most `2d + 2` coefficients agreeing with the parent
    word on `2k` parent points. -/
theorem fold_pair_lift [DecidableEq F] (htwo : add (one : F) one ≠ zero) (D : List F) (r : F → F)
    (hr : ∀ y ∈ D, mul (r y) (r y) = y) (hr0 : ∀ y ∈ D, r y ≠ zero) (w : F → F) (θ : F)
    (d : Nat) (Fp Gp : List F) (hF : Fp.length ≤ d + 1) (hG : Gp.length ≤ d) :
    (liftPoly θ Fp Gp).length ≤ 2 * d + 2 ∧
      2 * (D.filter (fun y => decide (RoundPoly.evalCoeffs Fp y = (foldPair w r θ).1 y) &&
          decide (RoundPoly.evalCoeffs Gp y = (foldPair w r θ).2 y))).length ≤
        ((parentDom D r).filter (fun x =>
          decide (RoundPoly.evalCoeffs (liftPoly θ Fp Gp) x = w x))).length := by
  refine ⟨?_, ?_⟩
  · have h := interleave_length_le (rawAddCoeffs Gp (Fp.map (mul (neg θ)))) Fp (d + 1)
      (rawAddCoeffs_length_le _ _ _ (by omega) (by rw [List.length_map]; exact hF)) hF
    unfold liftPoly
    omega
  · have hval : ∀ y, RoundPoly.evalCoeffs Fp y = (foldPair w r θ).1 y →
        RoundPoly.evalCoeffs Gp y = (foldPair w r θ).2 y → ∀ x, mul x x = y →
        RoundPoly.evalCoeffs (liftPoly θ Fp Gp) x =
          add (evenHalf w r y) (mul x (oddHalf w r y)) := by
      intro y h1 h2 x hx
      unfold liftPoly
      rw [evalCoeffs_interleave, hx, evalCoeffs_rawAdd, Beep.evalCoeffs_map_mul, h1, h2]
      show add (add (add (evenHalf w r y) (mul θ (oddHalf w r y)))
          (mul (neg θ) (oddHalf w r y))) (mul x (oddHalf w r y)) = _
      constructive_ring
    induction D with
    | nil => exact Nat.zero_le _
    | cons y D ih =>
      have ih' := ih (fun z hz => hr z (.tail _ hz)) (fun z hz => hr0 z (.tail _ hz))
      have hpar : parentDom (y :: D) r = r y :: neg (r y) :: parentDom D r := by
        show (y :: D).flatMap (fun y => [r y, neg (r y)]) = _
        rw [List.flatMap_cons]; rfl
      rw [hpar]
      cases hj : (decide (RoundPoly.evalCoeffs Fp y = (foldPair w r θ).1 y) &&
          decide (RoundPoly.evalCoeffs Gp y = (foldPair w r θ).2 y)) with
      | false =>
        rw [List.filter_cons_of_neg (p := fun y => decide (RoundPoly.evalCoeffs Fp y = (foldPair w r θ).1 y) &&
          decide (RoundPoly.evalCoeffs Gp y = (foldPair w r θ).2 y)) (by rw [hj]; decide)]
        refine Nat.le_trans ih' ?_
        have e : ∀ (a : F) (l : List F) (p : F → Bool),
            (l.filter p).length ≤ ((a :: l).filter p).length := by
          intro a l p
          cases hp : p a
          · rw [List.filter_cons_of_neg (by rw [hp]; decide)]; exact Nat.le_refl _
          · rw [List.filter_cons_of_pos hp, List.length_cons]; omega
        exact Nat.le_trans (e _ _ _) (e _ _ _)
      | true =>
        obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp hj
        have hrec := halves_recombine htwo w r y (hr0 y (.head _))
        have hp : RoundPoly.evalCoeffs (liftPoly θ Fp Gp) (r y) = w (r y) := by
          rw [hval y (of_decide_eq_true h1) (of_decide_eq_true h2) (r y) (hr y (.head _))]
          exact hrec.1
        have hm : RoundPoly.evalCoeffs (liftPoly θ Fp Gp) (neg (r y)) = w (neg (r y)) := by
          rw [hval y (of_decide_eq_true h1) (of_decide_eq_true h2) (neg (r y))
            (by rw [LawfulCommRing.neg_mul, LawfulCommRing.mul_neg, LawfulCommRing.neg_neg];
                exact hr y (.head _))]
          exact hrec.2
        rw [List.filter_cons_of_pos (p := fun y => decide (RoundPoly.evalCoeffs Fp y = (foldPair w r θ).1 y) &&
          decide (RoundPoly.evalCoeffs Gp y = (foldPair w r θ).2 y)) hj,
          List.filter_cons_of_pos (p := fun x => decide (RoundPoly.evalCoeffs (liftPoly θ Fp Gp) x = w x)) (decide_eq_true hp),
          List.filter_cons_of_pos (p := fun x => decide (RoundPoly.evalCoeffs (liftPoly θ Fp Gp) x = w x)) (decide_eq_true hm), List.length_cons, List.length_cons,
          List.length_cons]
        omega

/-- The word the fold outputs at challenge `(α, β)`. -/
@[expose] def foldOut (w r : F → F) (θ α β : F) : F → F :=
  fun z => add ((foldPair w r θ).1 z) (mul (add α (mul β z)) ((foldPair w r θ).2 z))

/-- **One fold level.** If the parent word has no polynomial with at most `2d + 2` coefficients
    agreeing with it on `2(A - 1)` parent points, then every duplicate-free list of challenge pairs
    at which the fold output has a polynomial with at most `d + 1` coefficients agreeing on `A`
    child points has at most `bad` entries, for any `AffineFoldDecompBound D S d A bad`. -/
theorem fold_level_far [DecidableEq F] (htwo : add (one : F) one ≠ zero) (D S : List F) (r : F → F)
    (hr : ∀ y ∈ D, mul (r y) (r y) = y) (hr0 : ∀ y ∈ D, r y ≠ zero) (d A bad : Nat)
    (hcert : AffineFoldDecompBound D S d A bad) (w : F → F) (θ : F)
    (hfar : ∀ W : List F, W.length ≤ 2 * d + 2 →
      ((parentDom D r).filter (fun x => decide (RoundPoly.evalCoeffs W x = w x))).length <
        2 * (A - 1))
    (L : List (Fin (prodPool S).length)) (hL : L.Nodup)
    (hclose : ∀ ch ∈ L, ∃ P, affineMcaAccepts D S d A (foldPair w r θ) ch.1 P = true) :
    L.length ≤ bad := by
  refine hcert (foldPair w r θ) L hL (fun ch hch hno => ?_)
  obtain ⟨P, hP⟩ := hclose ch hch
  refine hno ⟨P, hP, fun hdec => ?_⟩
  obtain ⟨Fp, Gp, ⟨hF, hG, hagr⟩, _⟩ := hdec
  have hl := fold_pair_lift htwo D r hr hr0 w θ d Fp Gp hF hG
  have := hfar _ hl.1
  omega

/-- A challenge at which the output has no accepted polynomial leaves the output far. -/
theorem fold_out_far_of_not_close [DecidableEq F] (D S : List F) (d A : Nat) (w r : F → F)
    (θ : F) (c : Nat) (hc : c < (prodPool S).length)
    (hnot : ∀ P, affineMcaAccepts D S d A (foldPair w r θ) c P = false) (W : List F)
    (hW : W.length ≤ d + 1) :
    (D.filter (fun z => decide (RoundPoly.evalCoeffs W z = foldOut w r θ
      ((prodPool S).getD c (zero, zero)).1 ((prodPool S).getD c (zero, zero)).2 z))).length < A := by
  have h := hnot W
  unfold affineMcaAccepts at h
  refine Decidable.byContradiction (fun hge => ?_)
  have hA : A ≤ (D.filter (fun z => decide (RoundPoly.evalCoeffs W z = foldOut w r θ
      ((prodPool S).getD c (zero, zero)).1 ((prodPool S).getD c (zero, zero)).2 z))).length := by
    omega
  unfold foldOut at hA
  rw [decide_eq_true hc, decide_eq_true hW, decide_eq_true hA] at h
  exact Bool.noConfusion h

/-! ### Root towers -/

/-- A tower of fold domains: level `0` is the fiber domain `D₀`, level `j + 1` the parent domain
    of level `j` under the root map `roots j`. -/
def towerDom (D₀ : List F) (roots : Nat → F → F) : Nat → List F
  | 0 => D₀
  | j + 1 => parentDom (towerDom D₀ roots j) (roots j)

theorem parentDom_length (D : List F) (r : F → F) : (parentDom D r).length = 2 * D.length := by
  unfold parentDom
  rw [flatMap_const_length 2 _ D (fun _ _ => rfl)]
  omega

theorem parentDom_nodup [DecidableEq F] (htwo : add (one : F) one ≠ zero) (D : List F) (r : F → F)
    (hD : D.Nodup) (hr : ∀ y ∈ D, mul (r y) (r y) = y) (hr0 : ∀ y ∈ D, r y ≠ zero) :
    (parentDom D r).Nodup := by
  have hsq : ∀ y ∈ D, ∀ x ∈ [r y, neg (r y)], mul x x = y := by
    intro y hy x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hr y hy
    · rw [List.mem_singleton.mp hx, LawfulCommRing.neg_mul, LawfulCommRing.mul_neg,
        LawfulCommRing.neg_neg]
      exact hr y hy
  induction D with
  | nil => exact .nil
  | cons y D ih =>
    obtain ⟨hy, hD'⟩ := List.nodup_cons.mp hD
    have ih' := ih hD' (fun z hz => hr z (.tail _ hz)) (fun z hz => hr0 z (.tail _ hz))
      (fun z hz => hsq z (.tail _ hz))
    show ((y :: D).flatMap (fun y => [r y, neg (r y)])).Nodup
    rw [List.flatMap_cons]
    refine List.nodup_append.mpr ⟨?_, ih', ?_⟩
    · refine List.nodup_cons.mpr ⟨fun h => ?_, List.pairwise_singleton _ _⟩
      have he : r y = neg (r y) := List.mem_singleton.mp h
      have : mul (add one one) (r y) = zero := by
        have e : mul (add one one) (r y) = sub (r y) (neg (r y)) := by constructive_ring
        rw [e, ← he, LawfulCommRing.sub_self]
      rcases LawfulField.mul_eq_zero this with h | h
      · exact htwo h
      · exact hr0 y (.head _) h
    · intro a ha b hb hab
      obtain ⟨z, hz, hbz⟩ := List.mem_flatMap.mp hb
      have h1 := hsq y (.head _) a ha
      have h2 := hsq z (.tail _ hz) b hbz
      rw [hab] at h1
      exact hy (h1 ▸ h2 ▸ hz)

/-- A root tower over `D₀` with square roots that are nonzero, in characteristic not two. -/
structure RootTower (D₀ : List F) (roots : Nat → F → F) (depth : Nat) : Prop where
  two_ne_zero : add (one : F) one ≠ zero
  nodup : D₀.Nodup
  sq : ∀ j, j < depth → ∀ y ∈ towerDom D₀ roots j, mul (roots j y) (roots j y) = y
  ne_zero : ∀ j, j < depth → ∀ y ∈ towerDom D₀ roots j, roots j y ≠ zero

theorem RootTower.dom_nodup [DecidableEq F] {D₀ : List F} {roots : Nat → F → F} {depth : Nat}
    (t : RootTower D₀ roots depth) : ∀ j, j ≤ depth → (towerDom D₀ roots j).Nodup
  | 0, _ => t.nodup
  | j + 1, h => parentDom_nodup t.two_ne_zero _ _ (t.dom_nodup j (by omega))
      (t.sq j (by omega)) (t.ne_zero j (by omega))

theorem towerDom_length (D₀ : List F) (roots : Nat → F → F) :
    ∀ j, (towerDom D₀ roots j).length = D₀.length * 2 ^ j
  | 0 => by rw [Nat.pow_zero, Nat.mul_one]; rfl
  | j + 1 => by
    show (parentDom (towerDom D₀ roots j) (roots j)).length = _
    rw [parentDom_length, towerDom_length D₀ roots j, Nat.pow_succ]
    rw [Nat.mul_comm 2, Nat.mul_assoc]

end Lift

/-! ## The witness and its checker -/

/-- Bits every Stage-0 round error of the certificate meets. -/
def target : Nat := 266

/-- A rate-1/2 Stage-0 witness: fiber agreement `A`, the sliced CWYZ parameters `(B, m, D_y)` of
    each fold level, the mask-line multiplicity and the query count. -/
structure Witness where
  logCells : Nat
  A : Nat
  levels : List (Nat × Nat × Nat)
  maskM : Nat
  queries : Nat
  deriving Repr, DecidableEq

/-- Binary folds of the Stage-0 geometry. -/
def folds (w : Witness) : Nat := stage0Folds w.logCells

/-- Fibers of the rate-1/2 Stage-0 oracle. -/
def fibers (w : Witness) : Nat := 2 * 2 ^ (w.logCells - folds w)

/-- Degree bound of fold level `j` (coefficients `≤ degAt j + 1`): `d₀ = fibers / 2 + 2` on the
    fiber domain and `d_{j+1} = 2 d_j + 1`, the degree of the antipodal lift. -/
def degAt (w : Witness) (j : Nat) : Nat := (fibers w / 2 + 3) * 2 ^ j - 1

/-- Agreement threshold of fold level `j`: `A` on the fiber domain and `A_{j+1} = 2 (A_j - 1)`,
    the agreement of the antipodal lift. -/
def agreeAt (w : Witness) (j : Nat) : Nat := 2 ^ j * (w.A - 2) + 2

theorem degAt_succ (w : Witness) (j : Nat) : degAt w (j + 1) = 2 * degAt w j + 1 := by
  unfold degAt
  have h : 1 ≤ (fibers w / 2 + 3) * 2 ^ j :=
    Nat.le_trans (Nat.one_le_two_pow (n := j)) (Nat.le_mul_of_pos_left _ (by omega))
  rw [Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_comm _ 2]
  generalize (fibers w / 2 + 3) * 2 ^ j = t at h ⊢
  omega

theorem agreeAt_succ (w : Witness) (j : Nat) : agreeAt w (j + 1) = 2 * (agreeAt w j - 1) := by
  unfold agreeAt
  rw [Nat.pow_succ]
  generalize 2 ^ j = t
  rw [Nat.mul_comm t 2, Nat.mul_assoc]
  omega

/-- One fold level on `n` points, degree bound `d`, agreement `A`: the sliced parameters pass and
    the proved exceptional count is at most `2^-266 |F|²`. -/
@[expose] def levelOk (n d A B m Dy : Nat) : Bool :=
  slicedParamsOk n d A B m Dy &&
    decide ((Dy + slicedRest n d A B (m * A - Dy) Dy fieldOrder) * 2 ^ target ≤
      fieldOrder * fieldOrder)

/-- Fold levels `j < k`. -/
@[expose] def levelsOk (w : Witness) : Nat → Bool
  | 0 => true
  | j + 1 => levelsOk w j &&
      (let p := w.levels.getD j (0, 0, 0)
       levelOk (fibers w * 2 ^ j) (degAt w j) (agreeAt w j) p.1 p.2.1 p.2.2)

/-- Entry list on the `fibers 2^s`-point Stage-0 domain at the top threshold: Johnson
    denominator and the out-of-domain pin `L² d⁵ 2^266 ≤ |F|⁵`. -/
@[expose] def entryOk (w : Witness) : Bool :=
  let pts := fibers w * 2 ^ folds w
  let d := degAt w (folds w)
  let a := agreeAt w (folds w)
  let L := pts * (a - d) / (a * a - pts * d)
  decide (d + 1 ≤ a ∧ pts * d < a * a ∧ L * L * d ^ 5 * 2 ^ target ≤ fieldOrder ^ 5)

/-- Hypotheses of DKT26 Theorem 5.12 for the mask line on the fiber domain (code dimension
    `k = 2^(logCells - s) + 2`, degree `D = k - 1`) at multiplicity `maskM`, with the joint-list
    term at agreement `A` and the nonzero scalar denominator `|F| - 1`. -/
@[expose] def maskOk (w : Witness) : Bool :=
  let n := fibers w
  let k := 2 ^ (w.logCells - folds w) + 2
  let D := k - 1
  let m := w.maskM
  let pairs := n * (w.A - D) / (w.A * w.A - n * D)
  let bad := natCeilDiv ((2 * m + 1) ^ 3 * n * n) (3 * D) + pairs
  decide (3 ≤ m ∧ D + 1 ≤ w.A ∧ n * D < w.A * w.A ∧
    (2 * m + 1) ^ 2 * n * k ≤ (2 * m * w.A) ^ 2 ∧ 2 ^ target * bad < fieldOrder - 1)

/-- The full Stage-0 checker. The query bound is at `A - 1`, the largest agreement of a far
    final word with any polynomial of the final degree. -/
@[expose] def check (w : Witness) : Bool :=
  decide (w.levels.length = folds w ∧ w.queries ≤ fibers w ∧ 2 ≤ w.A) &&
    levelsOk w (folds w) && entryOk w && maskOk w &&
    decide (affineFallingFactorial (w.A - 1) w.queries * 2 ^ target <
      affineFallingFactorial (fibers w) w.queries)

/-! ## What an accepted witness proves -/

theorem levelsOk_of_lt (w : Witness) :
    ∀ k : Nat, levelsOk w k = true → ∀ j, j < k →
      let p := w.levels.getD j (0, 0, 0)
      levelOk (fibers w * 2 ^ j) (degAt w j) (agreeAt w j) p.1 p.2.1 p.2.2 = true
  | 0, _, _, hj => absurd hj (Nat.not_lt_zero _)
  | k + 1, h, j, hj => by
    obtain ⟨hk, hlast⟩ := Bool.and_eq_true_iff.mp h
    by_cases hjk : j = k
    · rw [hjk]; exact hlast
    · exact levelsOk_of_lt w k hk j (by omega)

/-- **Fold levels.** Every fold level of an accepted witness has, on every duplicate-free domain of
    its size, an affine decomposition bound over the whole challenge field with at most
    `2^-266 |F|²` exceptional pairs. -/
theorem check_fold_levels (w : Witness) (h : check w = true) (j : Nat) (hj : j < folds w)
    (D : List QuinticGoldilocks) (hD : D.Nodup) (hn : D.length = fibers w * 2 ^ j) :
    ∃ bad, AffineFoldDecompBound D quinticEnum (degAt w j) (agreeAt w j) bad ∧
      bad * 2 ^ target ≤ quinticEnum.length * quinticEnum.length := by
  have hl := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp
    (Bool.and_eq_true_iff.mp h).1).1).1
  have hlev := levelsOk_of_lt w (folds w) hl.2 j hj
  obtain ⟨hs, hc⟩ := Bool.and_eq_true_iff.mp hlev
  refine ⟨_, slicedParamsOk_sound _ _ _ _ _ _ hs D quinticEnum hD quinticEnum_nodup hn, ?_⟩
  rw [quinticEnum_length]
  exact of_decide_eq_true hc

/-- A word on a list has no polynomial with at most `d + 1` coefficients agreeing on `a` points. -/
def Far (D : List QuinticGoldilocks) (d a : Nat) (f : QuinticGoldilocks → QuinticGoldilocks) :
    Prop :=
  ∀ W : List QuinticGoldilocks, W.length ≤ d + 1 →
    (D.filter (fun x => decide (RoundPoly.evalCoeffs W x = f x))).length < a

/-- **Stage-0 fold rounds, composed.** On a root tower over a fiber list of the certified size,
    at every fold level `j < s`: for every parent word far from degree `degAt (j + 1)` at the
    parent threshold, every mixing challenge `θ`, and every duplicate-free list of challenge
    pairs at which the fold output is close (degree `degAt j`, threshold `agreeAt j`), the list
    has at most a `2^-266` fraction of `|F|²` entries; and at every other challenge the output is
    far at level `j`, which is the parent hypothesis of level `j - 1`. -/
theorem check_fold_rounds (w : Witness) (h : check w = true) (D₀ : List QuinticGoldilocks)
    (hn : D₀.length = fibers w) (roots : Nat → QuinticGoldilocks → QuinticGoldilocks)
    (tw : RootTower D₀ roots (folds w)) (j : Nat) (hj : j < folds w)
    (wd : QuinticGoldilocks → QuinticGoldilocks)
    (hfar : Far (towerDom D₀ roots (j + 1)) (degAt w (j + 1)) (agreeAt w (j + 1)) wd)
    (θ : QuinticGoldilocks) :
    (∀ L : List (Fin (prodPool quinticEnum).length), L.Nodup →
      (∀ ch ∈ L, ∃ P, affineMcaAccepts (towerDom D₀ roots j) quinticEnum (degAt w j)
        (agreeAt w j) (foldPair wd (roots j) θ) ch.1 P = true) →
      L.length * 2 ^ target ≤ quinticEnum.length * quinticEnum.length) ∧
    (∀ c, c < (prodPool quinticEnum).length →
      (∀ P, affineMcaAccepts (towerDom D₀ roots j) quinticEnum (degAt w j) (agreeAt w j)
        (foldPair wd (roots j) θ) c P = false) →
      Far (towerDom D₀ roots j) (degAt w j) (agreeAt w j)
        (foldOut wd (roots j) θ ((prodPool quinticEnum).getD c (zero, zero)).1
          ((prodPool quinticEnum).getD c (zero, zero)).2)) := by
  have hD := tw.dom_nodup j (by omega)
  have hlen : (towerDom D₀ roots j).length = fibers w * 2 ^ j := by
    rw [towerDom_length, hn]
  obtain ⟨bad, hcert, hbad⟩ := check_fold_levels w h j hj _ hD hlen
  refine ⟨fun L hL hclose => ?_, fun c hc hnot W hW =>
    fold_out_far_of_not_close _ _ _ _ _ _ θ c hc hnot W hW⟩
  have hfar' : ∀ W : List QuinticGoldilocks, W.length ≤ 2 * degAt w j + 2 →
      ((parentDom (towerDom D₀ roots j) (roots j)).filter
        (fun x => decide (RoundPoly.evalCoeffs W x = wd x))).length < 2 * (agreeAt w j - 1) := by
    intro W hW
    have := hfar W (by rw [degAt_succ]; omega)
    rw [agreeAt_succ] at this
    exact this
  have hle := fold_level_far tw.two_ne_zero _ quinticEnum (roots j) (tw.sq j hj) (tw.ne_zero j hj)
    _ _ bad hcert wd θ hfar' L hL hclose
  exact Nat.le_trans (Nat.mul_le_mul_right _ hle) hbad

/-- **Entry list and out-of-domain pin.** On the top domain of a root tower, every Stage-0 word
    has at most `L` codewords of the top degree within the top threshold (Johnson), and for every
    reply function the five out-of-domain samples at which two of them both match the replies are
    at most a `2^-266` fraction of `|F|⁵`. A word with no such codeword is `Far` at the top level,
    the hypothesis of `check_fold_rounds` at `j = s - 1`. -/
theorem check_entry_list (w : Witness) (h : check w = true) (D : List QuinticGoldilocks)
    (hD : D.Nodup) (hn : D.length = fibers w * 2 ^ folds w) (f : QuinticGoldilocks → QuinticGoldilocks)
    (r : List QuinticGoldilocks → Nat → QuinticGoldilocks) :
    let d := degAt w (folds w)
    let a := agreeAt w (folds w)
    let cs := rsClose quinticEnum mem_quinticEnum D d a f
    cs.length ≤ JohnsonBound.johnsonBound D.length a d ∧
    ((tuples quinticEnum 5).filter (fun z => cs.any (fun c => cs.any (fun c' =>
        @decide (c ≠ c') (@instDecidableNot _ (funDecEq quinticEnum mem_quinticEnum c c')) &&
          oodMatches 5 z (r z) c && oodMatches 5 z (r z) c')))).length * 2 ^ target ≤
      (tuples quinticEnum 5).length := by
  intro d a cs
  have he := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).1).2
  obtain ⟨_, hDen, hood⟩ := of_decide_eq_true he
  have hDen' : D.length * d < a * a := by rw [hn]; exact hDen
  have hL := rsClose_length_le quinticEnum mem_quinticEnum D hD d a f hDen'
  refine ⟨hL, ?_⟩
  have hpin := rs_ood_pins_list quinticEnum mem_quinticEnum quinticEnum_nodup d 5 cs
    (fun c hc => ((mem_rsClose quinticEnum mem_quinticEnum D d a f c).mp hc).1) r
  rw [JohnsonBound.johnsonBound_eq, hn] at hL
  rw [tuples_length, quinticEnum_length]
  refine Nat.le_trans (Nat.mul_le_mul_right _ hpin) (Nat.le_trans ?_ hood)
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul hL hL))

/-- A word with no codeword in the entry list is `Far` at the top level. -/
theorem far_of_not_in_list (w : Witness) (D : List QuinticGoldilocks)
    (f : QuinticGoldilocks → QuinticGoldilocks)
    (hnone : ∀ c, RsCode (degAt w (folds w)) c → agreeOn D c f < agreeAt w (folds w)) :
    Far D (degAt w (folds w)) (agreeAt w (folds w)) f := by
  intro W hW
  exact hnone (RoundPoly.evalCoeffs W) ⟨W, hW, fun _ => rfl⟩

/-- **Mask line.** The arithmetic hypotheses of DKT26 Theorem 5.12 at multiplicity `maskM`. -/
theorem check_mask (w : Witness) (h : check w = true) :
    3 ≤ w.maskM ∧ 2 ^ (w.logCells - folds w) + 2 ≤ w.A ∧
    fibers w * (2 ^ (w.logCells - folds w) + 1) < w.A * w.A ∧
    (2 * w.maskM + 1) ^ 2 * fibers w * (2 ^ (w.logCells - folds w) + 2) ≤
      (2 * w.maskM * w.A) ^ 2 ∧
    2 ^ target * (natCeilDiv ((2 * w.maskM + 1) ^ 3 * fibers w * fibers w)
        (3 * (2 ^ (w.logCells - folds w) + 1)) +
      fibers w * (w.A - (2 ^ (w.logCells - folds w) + 1)) /
        (w.A * w.A - fibers w * (2 ^ (w.logCells - folds w) + 1))) < fieldOrder - 1 := by
  have hm := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).2
  obtain ⟨h3, hD, hden, hc, hb⟩ := of_decide_eq_true hm
  exact ⟨h3, hD, hden, hc, hb⟩

/-- **Queries on a far final word.** If the final folded word is `Far` at level `0` and the claimed
    final polynomial has at most `degAt 0 + 1` coefficients, the fibers where they agree are fewer
    than `A`, and the duplicate-free query tuples inside them are fewer than a `2^-266` fraction. -/
theorem check_queries (w : Witness) (h : check w = true) (U : List QuinticGoldilocks)
    (hU : U.Nodup) (hn : U.length = fibers w) (u : QuinticGoldilocks → QuinticGoldilocks)
    (hfar : Far U (degAt w 0) (agreeAt w 0) u) (Pf : List QuinticGoldilocks)
    (hPf : Pf.length ≤ degAt w 0 + 1) :
    ((affineDistinctTuples w.queries U).filter (fun t =>
        t.all (fun x => decide (RoundPoly.evalCoeffs Pf x = u x)))).length * 2 ^ target <
      (affineDistinctTuples w.queries U).length := by
  have hq := of_decide_eq_true (Bool.and_eq_true_iff.mp h).2
  have hA : 2 ≤ w.A := (of_decide_eq_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).1).1).1).2.2
  have hg := hfar Pf hPf
  have h0 : agreeAt w 0 = w.A := by unfold agreeAt; rw [Nat.pow_zero, Nat.one_mul]; omega
  rw [h0] at hg
  rw [affineDistinctTuples_length w.queries hU, hn]
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _
    (affineDistinctTuples_all_good_le w.queries (w.A - 1) U _ hU (by omega))) hq

/-! ## The rate-1/2 table -/

/-- The certified rate-1/2 Stage-0 witness for `2^logCells` cells, `16 ≤ logCells ≤ 28`. Any other
    size gets a witness with agreement `0`, which `check` rejects (`check_two_le_A`). -/
@[expose] def table (logCells : Nat) : Witness :=
  match logCells with
  | 16 => ⟨16, 5848, [(5795, 70, 1166), (11590, 40, 769), (23179, 33, 647), (46358, 27, 631)], 54, 526⟩
  | 17 => ⟨17, 5848, [(5795, 70, 1166), (11590, 40, 769), (23179, 33, 647), (46358, 27, 631), (92716, 27, 587)], 54, 526⟩
  | 18 => ⟨18, 11694, [(11588, 40, 717), (23175, 27, 724), (46350, 27, 592), (92699, 27, 557), (185398, 22, 656)], 54, 536⟩
  | 19 => ⟨19, 23401, [(23173, 27, 528), (46346, 22, 569), (92691, 22, 521), (185381, 22, 502), (370762, 22, 494)], 51, 543⟩
  | 20 => ⟨20, 46845, [(46344, 22, 407), (92687, 22, 391), (185373, 18, 470), (370745, 18, 460), (741490, 18, 455)], 47, 547⟩
  | 21 => ⟨21, 46894, [(46344, 18, 371), (92687, 18, 352), (185373, 18, 344), (370745, 18, 340), (741490, 18, 338), (1482979, 18, 338)], 43, 549⟩
  | 22 => ⟨22, 93896, [(92685, 15, 314), (185369, 15, 306), (370737, 15, 302), (741473, 15, 300), (1482945, 15, 299), (2965889, 15, 299)], 39, 552⟩
  | 23 => ⟨23, 188042, [(185366, 15, 225), (370732, 15, 224), (741464, 15, 223), (1482928, 15, 223), (2965855, 15, 222), (5931710, 15, 222)], 35, 555⟩
  | 24 => ⟨24, 376673, [(370730, 12, 207), (741460, 12, 206), (1482919, 12, 206), (2965838, 12, 206), (5931676, 12, 205), (11863352, 12, 205)], 32, 558⟩
  | 25 => ⟨25, 754555, [(741458, 12, 153), (1482915, 12, 153), (2965830, 12, 153), (5931659, 12, 153), (11863318, 12, 152), (23726635, 12, 152)], 29, 561⟩
  | 26 => ⟨26, 1511568, [(1482913, 10, 137), (2965826, 10, 137), (5931651, 10, 137), (11863301, 10, 137), (23726601, 10, 136), (47453201, 10, 136)], 26, 564⟩
  | 27 => ⟨27, 3029470, [(2965823, 10, 102), (5931646, 10, 102), (11863292, 10, 102), (23726584, 10, 101), (47453167, 10, 101), (94906334, 10, 101)], 24, 567⟩
  | 28 => ⟨28, 6070352, [(5931644, 8, 96), (11863288, 8, 96), (23726575, 8, 96), (47453150, 8, 96), (94906300, 8, 96), (189812600, 8, 95)], 22, 570⟩
  | _ => ⟨logCells, 0, [], 0, 0⟩

/-- Every size `2^16 … 2^28` is accepted. -/
theorem table_certified :
    (List.range 13).all (fun i => check (table (16 + i))) = true := by
  decide +kernel

/-- `check` needs `A ≥ 2`, so the agreement-`0` witness `table` returns outside `16 … 28` is never
    accepted. -/
theorem check_two_le_A (w : Witness) (h : check w = true) : 2 ≤ w.A :=
  (of_decide_eq_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).1).1).1).2.2

/-- The witnesses just outside the table are rejected. -/
theorem table_out_of_range : check (table 15) = false ∧ check (table 29) = false := by
  decide +kernel

/-- Stage-0 query budget of the certified table (`0` outside `16 … 28`). -/
@[expose] def queries (logCells : Nat) : Nat := (table logCells).queries

theorem queries_table :
    (List.range 13).map (fun i => queries (16 + i)) =
      [526, 526, 536, 543, 547, 549, 552, 555, 558, 561, 564, 567, 570] := by
  decide +kernel

/-! ## Mutations the checker rejects -/

/-- The unique-decoding analysis of the earlier rate-half profile (`checkWhirAboveJohnsonWitness`
    at agreement `3n/4 + 2`) rejects every query count of the table. -/
theorem unique_decoding_checker_rejects_johnson_budget :
    (List.range 13).all (fun i => !checkWhirAboveJohnsonWitness
      { rateHalfWitness (16 + i) with queries := queries (16 + i) }) = true := by
  decide +kernel

/-- One agreement fewer at `2^28` cells is rejected. -/
theorem check_rejects_agreement_minus_one :
    ¬ (check { table 28 with A := (table 28).A - 1 } = true) := by
  decide +kernel

/-- The unique-decoding mask multiplicity 16 does not cover the Johnson-radius agreement. -/
theorem check_rejects_mask_multiplicity_sixteen :
    ¬ (check { table 28 with maskM := 16 } = true) := by
  decide +kernel

/-- At fiber agreement `5931645` the top threshold `agreeAt s` is below the Johnson radius
    (`agreeAt s ^ 2 < |D| · degAt s`), and the entry check rejects it by itself; `5931646` is the
    first fiber agreement whose top threshold clears the radius. -/
theorem entryOk_rejects_agreement_at_johnson_radius :
    ¬ (entryOk { table 28 with A := 5931645 } = true) := by
  decide +kernel

/-- One query fewer misses the exact query bound. -/
theorem check_rejects_one_query_fewer :
    ¬ (check { table 28 with queries := (table 28).queries - 1 } = true) := by
  decide +kernel

/-- The interpolation parameters of the unique-decoding certificate (`m = 3`, `D_y = 14`) fail
    at the Johnson-radius thresholds. -/
theorem check_rejects_unique_decoding_interpolation :
    ¬ (check { table 28 with levels := (table 28).levels.map (fun p => (p.1, 3, 14)) } = true) := by
  decide +kernel

-- Owning-module audit certificates.
#verify_constructive Qsag.RateHalfJohnson.quinticEnum_nodup
#verify_constructive Qsag.RateHalfJohnson.fold_pair_lift
#verify_constructive Qsag.RateHalfJohnson.fold_level_far
#verify_constructive Qsag.RateHalfJohnson.check_fold_levels
#verify_constructive Qsag.RateHalfJohnson.check_fold_rounds
#verify_constructive Qsag.RateHalfJohnson.check_entry_list
#verify_constructive Qsag.RateHalfJohnson.check_queries
#verify_constructive Qsag.RateHalfJohnson.table_certified
#tooth_pair Qsag.RateHalfJohnson.table_certified vs Qsag.RateHalfJohnson.check_rejects_agreement_minus_one
#tooth_pair Qsag.RateHalfJohnson.table_certified vs Qsag.RateHalfJohnson.check_rejects_mask_multiplicity_sixteen
#tooth_pair Qsag.RateHalfJohnson.table_certified vs Qsag.RateHalfJohnson.check_rejects_one_query_fewer
#tooth_pair Qsag.RateHalfJohnson.table_certified vs Qsag.RateHalfJohnson.check_rejects_unique_decoding_interpolation
#tooth_pair Qsag.RateHalfJohnson.table_certified vs Qsag.RateHalfJohnson.entryOk_rejects_agreement_at_johnson_radius

end RateHalfJohnson
end Qsag
end
