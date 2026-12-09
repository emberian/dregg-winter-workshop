/-
# `Dsig.Piop.PointerLinkMirror` — the mirror one-hot identity of `PointerLinkCo`

`crates/dsig-slab/src/pointer_link.rs` checks that every chunk `e : {0,1}^w → R` of every
pointer is one-hot with the mirror identity of Hotwire (Dao, Thaler, Wambsgans, ePrint
2026/3226, Lemma 4.1):

  `ẽ(X) · ẽ(1 - X) = π_w(X) = Π_h X_h (1 - X_h)`.

The model states it with `1 - X` (the paper's form, valid in every characteristic); the Rust
computes `1 + X`, which is the same element when `add one one = zero`
(`Dsig.Piop.PointerLinkRust`). The variables are bound low first, as `mle` and the Rust
`eq_table` do: `xs[h]` is the variable of bit `h` of the chunk index.

* `mirror_identity_onehot`: a one-hot chunk satisfies the identity at **every** point, in any
  commutative ring.
* `mirror_witness`: over an integral domain of characteristic 2 with an element `g ∉ {0, 1}`,
  a chunk that is not one-hot (the zero chunk and every chunk of weight `≥ 2` included) violates
  the identity at a point of the grid `{0, 1, g}^w`. With `mirror_identity_onehot` this gives
  `mirror_identity_iff`.
* `grid_zero_count`: Schwartz–Zippel by rounds, for any function whose every one-variable
  section is a polynomial of degree `≤ degAt i` and that is nonzero somewhere on a grid.
* `mirror_rejects`: if the chunk is not one-hot, the identity holds on at most `2w · |S|^(w-1)`
  of the points of `S^w`, the form of `wiring_sumcheck_sound`. No hypothesis on `R` beyond
  characteristic 2 and an integral domain: when `S` has no element outside `{0, 1}` the bound
  is trivial.
* Falsifiers over `GF(2)` (`Bool`): the weight-three chunk `{1, 2, 3}` of width 2 (the chunk of
  the Rust test `a_weight_three_pointer_that_passes_the_lookup_fails_the_mirror`) and the zero
  chunk violate the identity at concrete points; a one-hot chunk satisfies it at all of them.
-/
import Dsig.Piop.TwistChar2

namespace Dsig.Piop.PointerLink

set_option autoImplicit false

open Dsig.Piop Dsig.Piop.Twist CommRingOps LawfulCommRing

/-! ## 1. Definitions -/

section Defs

variable {R : Type} [LawfulCommRing R]

/-- The mirrored point `1 - X`, coordinatewise. -/
def mirrorPt (xs : List R) : List R := xs.map (fun x => sub one x)

/-- `π_w(X) = Π_h X_h (1 - X_h)`. -/
def piW : List R → R
  | [] => one
  | x :: xs => mul (mul x (sub one x)) (piW xs)

/-- The indicator table of the entry `a`. -/
def ind (a : Nat) : Nat → R := fun j => bitVal (decide (j = a))

/-- The chunk `e` on `2^w` entries is one-hot: it is the indicator of some entry `a < 2^w`. -/
def OneHot (e : Nat → R) (w : Nat) : Prop :=
  ∃ a, a < 2 ^ w ∧ ∀ j, j < 2 ^ w → e j = ind a j

/-- The mirror defect `ẽ(X) ẽ(1 - X) - π_w(X)`. -/
def mirrorDefect (e : Nat → R) (xs : List R) : R :=
  sub (mul (mle e xs) (mle e (mirrorPt xs))) (piW xs)

theorem mirrorPt_cons (x : R) (xs : List R) : mirrorPt (x :: xs) = sub one x :: mirrorPt xs := rfl

theorem mirrorPt_append (xs ys : List R) : mirrorPt (xs ++ ys) = mirrorPt xs ++ mirrorPt ys :=
  List.map_append

theorem length_mirrorPt (xs : List R) : (mirrorPt xs).length = xs.length := List.length_map _

theorem piW_append : ∀ (xs ys : List R), piW (xs ++ ys) = mul (piW xs) (piW ys)
  | [], ys => (one_mul _).symm
  | x :: xs, ys => by
    show mul (mul x (sub one x)) (piW (xs ++ ys)) = mul (mul (mul x (sub one x)) (piW xs)) (piW ys)
    rw [piW_append xs ys]
    exact (mul_assoc _ _ _).symm

theorem sub_sub_self (a b : R) : sub a (sub a b) = b := by
  rw [sub_eq_add_neg a (sub a b), sub_eq_add_neg a b, neg_add, neg_neg, ← add_assoc, add_right_neg,
    zero_add]

theorem sub_one_sub_one (x : R) : sub one (sub one x) = x := sub_sub_self one x

/-- The extension at `x :: xs` is affine in `x`. -/
theorem mle_cons (v : Nat → R) (x : R) (xs : List R) :
    mle v (x :: xs) = add (mle (fun j => v (2 * j)) xs)
      (mul x (mle (fun j => sub (v (2 * j + 1)) (v (2 * j))) xs)) := by
  show mle (fun j => add (v (2 * j)) (mul x (sub (v (2 * j + 1)) (v (2 * j))))) xs = _
  rw [mle_add, mle_scale]

theorem mle_append_left (v : Nat → R) (xs ys : List R) :
    mle v (xs ++ ys) = mle (foldAll v xs) ys := by
  show foldAll v (xs ++ ys) 0 = foldAll (foldAll v xs) ys 0
  rw [foldAll_append]

end Defs

/-! ## 2. A one-hot chunk satisfies the mirror identity everywhere -/

section OneHotIdentity

variable {R : Type} [LawfulCommRing R]

/-- The factor of bit 0 of `a` in `eq(a, X)`: `X_0` if the bit is set, `1 - X_0` if not. -/
def bitFactor (a : Nat) (x : R) : R := if a % 2 = 1 then x else sub one x

theorem foldLow_ind (a : Nat) (x : R) :
    foldLow (ind a) x = fun j => mul (bitFactor a x) (ind (a / 2) j) := by
  funext j
  show add (bitVal (decide (2 * j = a)))
      (mul x (sub (bitVal (decide (2 * j + 1 = a))) (bitVal (decide (2 * j = a))))) = _
  unfold bitFactor ind
  rcases Nat.mod_two_eq_zero_or_one a with h0 | h1
  · have e1 : decide (2 * j + 1 = a) = false := decide_eq_false (by omega)
    have e2 : decide (2 * j = a) = decide (j = a / 2) := decide_eq_decide.mpr (by omega)
    rw [e1, e2]
    simp only [show ¬ (a % 2 = 1) by omega, ↓reduceIte]
    generalize (bitVal (decide (j = a / 2)) : R) = B
    show add B (mul x (sub zero B)) = mul (sub one x) B
    rw [LawfulCommRing.zero_sub, LawfulCommRing.mul_neg, ← sub_eq_add_neg, LawfulCommRing.sub_mul,
      one_mul]
  · have e1 : decide (2 * j + 1 = a) = decide (j = a / 2) := decide_eq_decide.mpr (by omega)
    have e2 : decide (2 * j = a) = false := decide_eq_false (by omega)
    rw [e1, e2]
    simp only [h1, ↓reduceIte]
    generalize (bitVal (decide (j = a / 2)) : R) = B
    show add zero (mul x (sub B zero)) = mul x B
    rw [zero_add, LawfulCommRing.sub_zero]

theorem bitFactor_mirror (a : Nat) (x : R) :
    mul (bitFactor a x) (bitFactor a (sub one x)) = mul x (sub one x) := by
  unfold bitFactor
  by_cases h : a % 2 = 1
  · simp only [h, ↓reduceIte]
  · simp only [h, ↓reduceIte, sub_one_sub_one]
    exact mul_comm _ _

theorem mirror_ind : ∀ (xs : List R) (a : Nat), a < 2 ^ xs.length →
    mul (mle (ind a) xs) (mle (ind a) (mirrorPt xs)) = piW xs
  | [], a, h => by
    have : a = 0 := by simp only [List.length_nil, Nat.pow_zero] at h; omega
    subst this
    show mul (bitVal (decide (0 = 0))) (bitVal (decide (0 = 0))) = (one : R)
    exact mul_one _
  | x :: xs, a, h => by
    have ha2 : a / 2 < 2 ^ xs.length := by
      have : 2 ^ (xs.length + 1) = 2 * 2 ^ xs.length := by rw [Nat.pow_succ, Nat.mul_comm]
      simp only [List.length_cons] at h
      omega
    show mul (mle (foldLow (ind a) x) xs) (mle (foldLow (ind a) (sub one x)) (mirrorPt xs))
      = mul (mul x (sub one x)) (piW xs)
    rw [foldLow_ind, foldLow_ind, mle_scale, mle_scale, ← mirror_ind xs (a / 2) ha2,
      ← bitFactor_mirror a x]
    generalize mle (ind (a / 2)) xs = A
    generalize mle (ind (a / 2)) (mirrorPt xs) = B
    generalize bitFactor a x = P
    generalize bitFactor a (sub one x) = Q
    rw [mul_assoc, ← mul_assoc A Q B, mul_comm A Q, mul_assoc Q A B, ← mul_assoc P Q]

/-- **Mirror identity, one-hot direction.** A one-hot chunk satisfies
`ẽ(x) ẽ(1 - x) = π_w(x)` at every point `x ∈ R^w`, in any commutative ring. -/
theorem mirror_identity_onehot (e : Nat → R) (xs : List R) (h : OneHot e xs.length) :
    mul (mle e xs) (mle e (mirrorPt xs)) = piW xs := by
  obtain ⟨a, ha, he⟩ := h
  rw [mle_congr xs (fun j hj => he j hj),
    mle_congr (mirrorPt xs) (fun j hj => he j (by rw [length_mirrorPt] at hj; exact hj))]
  exact mirror_ind xs a ha

theorem mirrorDefect_onehot (e : Nat → R) (xs : List R) (h : OneHot e xs.length) :
    mirrorDefect e xs = zero := by
  unfold mirrorDefect
  rw [mirror_identity_onehot e xs h, sub_self]

end OneHotIdentity

/-! ## 3. Polynomial sections and Schwartz–Zippel on a grid -/

section PolySections

variable {R : Type} [LawfulCommRing R]

/-- `f` agrees everywhere with a univariate polynomial of degree `≤ d`. -/
def PolyDeg (f : R → R) (d : Nat) : Prop :=
  ∃ p : UniPoly R, p.coeffs.length ≤ d + 1 ∧ ∀ r, p.eval r = f r

theorem polyDeg_congr {f g : R → R} {d : Nat} (h : ∀ r, f r = g r) (hf : PolyDeg f d) :
    PolyDeg g d := by
  obtain ⟨p, hl, hp⟩ := hf
  exact ⟨p, hl, fun r => by rw [hp, h]⟩

theorem polyDeg_mono {f : R → R} {d d' : Nat} (hd : d ≤ d') (hf : PolyDeg f d) : PolyDeg f d' := by
  obtain ⟨p, hl, hp⟩ := hf
  exact ⟨p, by omega, hp⟩

theorem polyDeg_const (c : R) (d : Nat) : PolyDeg (fun _ => c) d :=
  ⟨⟨[c]⟩, by simp, fun r => by
    show add c (mul r zero) = c
    rw [LawfulCommRing.mul_zero, add_zero]⟩

theorem polyDeg_id : PolyDeg (fun r : R => r) 1 :=
  ⟨⟨[zero, one]⟩, by simp, fun r => by
    show add zero (mul r (add one (mul r zero))) = r
    rw [LawfulCommRing.mul_zero, add_zero, mul_one, zero_add]⟩

theorem polyDeg_add {f g : R → R} {d : Nat} (hf : PolyDeg f d) (hg : PolyDeg g d) :
    PolyDeg (fun r => add (f r) (g r)) d := by
  obtain ⟨p, hp1, hp2⟩ := hf
  obtain ⟨q, hq1, hq2⟩ := hg
  refine ⟨p.add q, ?_, fun r => by rw [UniPoly.eval_add, hp2, hq2]⟩
  have := UniPoly.addCoeffs_length_le p.coeffs q.coeffs
  show (UniPoly.addCoeffs p.coeffs q.coeffs).length ≤ d + 1
  omega

theorem polyDeg_sub {f g : R → R} {d : Nat} (hf : PolyDeg f d) (hg : PolyDeg g d) :
    PolyDeg (fun r => sub (f r) (g r)) d := by
  obtain ⟨p, hp1, hp2⟩ := hf
  obtain ⟨q, hq1, hq2⟩ := hg
  refine ⟨p.sub q, ?_, fun r => by rw [UniPoly.eval_sub, hp2, hq2]⟩
  have := UniPoly.subCoeffs_length_le p.coeffs q.coeffs
  show (UniPoly.subCoeffs p.coeffs q.coeffs).length ≤ d + 1
  omega

theorem polyDeg_mul {f g : R → R} {d e : Nat} (hf : PolyDeg f d) (hg : PolyDeg g e) :
    PolyDeg (fun r => mul (f r) (g r)) (d + e) := by
  obtain ⟨p, hp1, hp2⟩ := hf
  obtain ⟨q, hq1, hq2⟩ := hg
  refine ⟨p.mul q, ?_, fun r => by rw [UniPoly.eval_mul, hp2, hq2]⟩
  have := UniPoly.mulCoeffs_length_le (A := d + 1) (B := e) hp1 hq1
  show (UniPoly.mulCoeffs p.coeffs q.coeffs).length ≤ d + e + 1
  omega

/-- A multilinear extension is affine in each variable. -/
theorem polyDeg_mle_section (v : Nat → R) (pref suf : List R) :
    PolyDeg (fun r => mle v (pref ++ r :: suf)) 1 := by
  refine polyDeg_congr (fun r => ?_) (polyDeg_add (polyDeg_const (mle (fun j => foldAll v pref (2 * j)) suf) 1)
    (polyDeg_mul (d := 1) (e := 0) polyDeg_id
      (polyDeg_const (mle (fun j => sub (foldAll v pref (2 * j + 1)) (foldAll v pref (2 * j))) suf) 0)))
  show _ = mle v (pref ++ r :: suf)
  rw [mle_append_left, mle_cons]

/-- … and so is it at the mirrored point. -/
theorem polyDeg_mle_mirror_section (v : Nat → R) (pref suf : List R) :
    PolyDeg (fun r => mle v (mirrorPt (pref ++ r :: suf))) 1 := by
  have h : PolyDeg (fun r => mle v (mirrorPt pref ++ sub one r :: mirrorPt suf)) (1 + 0) := by
    -- the affine map `r ↦ 1 - r` composed with a degree-1 polynomial
    obtain ⟨c0, c1, hc⟩ : ∃ c0 c1 : R, ∀ s, mle v (mirrorPt pref ++ s :: mirrorPt suf) = add c0 (mul s c1) := by
      refine ⟨mle (fun j => foldAll v (mirrorPt pref) (2 * j)) (mirrorPt suf),
        mle (fun j => sub (foldAll v (mirrorPt pref) (2 * j + 1)) (foldAll v (mirrorPt pref) (2 * j)))
          (mirrorPt suf), fun s => ?_⟩
      rw [mle_append_left, mle_cons]
    refine polyDeg_congr (fun r => (hc (sub one r)).symm) ?_
    exact polyDeg_add (polyDeg_const c0 _)
      (polyDeg_mul (polyDeg_sub (polyDeg_const one 1) polyDeg_id) (polyDeg_const c1 0))
  refine polyDeg_congr (fun r => ?_) h
  rw [mirrorPt_append, mirrorPt_cons]

theorem polyDeg_piW_section (pref suf : List R) :
    PolyDeg (fun r => piW (pref ++ r :: suf)) 2 := by
  have h : PolyDeg (fun r => mul (piW pref) (mul (mul r (sub one r)) (piW suf))) (0 + ((1 + 1) + 0)) :=
    polyDeg_mul (polyDeg_const _ 0)
      (polyDeg_mul (polyDeg_mul polyDeg_id (polyDeg_sub (polyDeg_const one 1) polyDeg_id))
        (polyDeg_const _ 0))
  refine polyDeg_congr (fun r => ?_) h
  rw [piW_append]
  rfl

/-- Every one-variable section of the mirror defect has degree `≤ 2`. -/
theorem polyDeg_mirrorDefect_section (e : Nat → R) (pref suf : List R) :
    PolyDeg (fun r => mirrorDefect e (pref ++ r :: suf)) 2 :=
  polyDeg_sub (polyDeg_mul (polyDeg_mle_section e pref suf) (polyDeg_mle_mirror_section e pref suf))
    (polyDeg_piW_section pref suf)

end PolySections

section GridCount

variable {R : Type} [LawfulIntegralDomain R] [DecidableEq R]

/-- The round state of the grid argument: after the challenges `pref`, the function still
vanishes at every completion of `pref` by points of the grid `G`. -/
def gridLive (F : List R → R) (G : List R) (n : Nat) (pref : List R) : Bool :=
  (tuples G (n - pref.length)).all (fun c => decide (F (pref ++ c) = zero))

theorem mem_tuples_succ {α : Type} {G : List α} {n : Nat} {c : List α} (h : c ∈ tuples G (n + 1)) :
    ∃ c0 c', c = c0 :: c' ∧ c0 ∈ G ∧ c' ∈ tuples G n := by
  simp only [tuples, List.mem_flatMap, List.mem_map] at h
  obtain ⟨c0, hc0, c', hc', rfl⟩ := h
  exact ⟨c0, c', rfl, hc0, hc'⟩

theorem cons_mem_tuples {α : Type} {G : List α} {n : Nat} {c0 : α} {c' : List α} (h0 : c0 ∈ G)
    (h : c' ∈ tuples G n) : c0 :: c' ∈ tuples G (n + 1) := by
  simp only [tuples, List.mem_flatMap, List.mem_map]
  exact ⟨c0, h0, c', h, rfl⟩

omit [DecidableEq R] in
theorem exists_coeff_ne_zero_of_eval_ne_zero (p : UniPoly R) (x : R) (h : p.eval x ≠ zero) :
    ∃ c ∈ p.coeffs, c ≠ zero := by
  apply Classical.byContradiction
  intro hno
  apply h
  exact UniPoly.evalCoeffs_eq_zero_of_all_zero x p.coeffs (fun c hc =>
    Classical.byContradiction (fun hne => hno ⟨c, hc, hne⟩))

/-- **Schwartz–Zippel on a grid, by rounds.** If every one-variable section of `F` at variable
`i` is a polynomial of degree `≤ degAt i`, and `F` is nonzero at some point of a grid `G^n`,
then `F` vanishes on at most `Σ_i degAt i · |S|^(n-1)` points of `S^n`. -/
theorem grid_zero_count (S G : List R) (hS : S.Nodup) (F : List R → R) (n : Nat)
    (degAt : Nat → Nat)
    (hdeg : ∀ pref suf : List R, PolyDeg (fun r => F (pref ++ r :: suf)) (degAt pref.length))
    (hwit : ∃ c ∈ tuples G n, F c ≠ zero) :
    ((tuples S n).filter (fun xs => decide (F xs = zero))).length * S.length
      ≤ degSum degAt 0 n * S.length ^ n := by
  have hflip : ∀ pref : List R, pref.length < n → gridLive F G n pref = false →
      (S.filter (fun r => gridLive F G n (pref ++ [r]))).length ≤ degAt pref.length := by
    intro pref hlen hdead
    obtain ⟨m, hm⟩ : ∃ m, n - pref.length = m + 1 := ⟨n - pref.length - 1, by omega⟩
    unfold gridLive at hdead
    rw [hm] at hdead
    obtain ⟨c, hc, hcne⟩ := List.all_eq_false.mp hdead
    obtain ⟨c0, c', rfl, _, hc'⟩ := mem_tuples_succ hc
    obtain ⟨p, hpl, hp⟩ := hdeg pref c'
    have hpne : p.eval c0 ≠ zero := by
      rw [hp]
      intro h0
      exact hcne (decide_eq_true h0)
    have hroots := schwartzZippel_roots_le_deg (degAt pref.length) p S hS hpl
      (exists_coeff_ne_zero_of_eval_ne_zero p c0 hpne)
    refine Nat.le_trans (length_filter_mono S _ _ (fun r _ hr => ?_)) hroots
    unfold gridLive at hr
    have hm' : n - (pref ++ [r]).length = m := by
      simp only [List.length_append, List.length_cons, List.length_nil]; omega
    rw [hm'] at hr
    have h := List.all_eq_true.mp hr c' hc'
    have e : pref ++ [r] ++ c' = pref ++ r :: c' := by simp
    rw [e] at h
    rw [hp]
    exact decide_eq_true (of_decide_eq_true h)
  have hdead : gridLive F G n [] = false := by
    obtain ⟨c, hc, hne⟩ := hwit
    unfold gridLive
    apply List.all_eq_false.mpr
    refine ⟨c, by simpa using hc, ?_⟩
    simpa using hne
  have h := rbr_count S (gridLive F G n) degAt n hflip n [] (by simp) hdead
  rw [countLive_eq_filter_length] at h
  have hcongr : (tuples S n).filter (fun rs => gridLive F G n ([] ++ rs))
      = (tuples S n).filter (fun xs => decide (F xs = zero)) := by
    apply List.filter_congr
    intro rs hrs
    have hl := tuples_length S n rs hrs
    simp only [List.nil_append, gridLive, hl, Nat.sub_self, tuples, List.all_cons, List.all_nil,
      List.append_nil, Bool.and_true]
  rw [hcongr] at h
  exact h

end GridCount

/-! ## 4. A chunk that is not one-hot violates the identity on a grid (characteristic 2) -/

section Witness

variable {R : Type} [LawfulIntegralDomain R] [DecidableEq R]

/-- The table has a nonzero entry below `2^n`. -/
def NonZero (v : Nat → R) (n : Nat) : Prop := ∃ j, j < 2 ^ n ∧ v j ≠ zero

omit [DecidableEq R] in
theorem mle_eq_zero_of_not_nonZero {v : Nat → R} (xs : List R) (h : ¬ NonZero v xs.length) :
    mle v xs = zero := by
  rw [mle_congr (w := fun _ => zero) xs (fun j hj => Classical.byContradiction
    (fun hne => h ⟨j, hj, hne⟩)), mle_const]

omit [DecidableEq R] in
/-- At most one value of the low variable folds a nonzero table to the zero table. -/
theorem foldLow_zero_unique {v : Nat → R} {n : Nat} (hv : NonZero v (n + 1)) {x x' : R}
    (hx : ¬ NonZero (foldLow v x) n) (hx' : ¬ NonZero (foldLow v x') n) : x = x' := by
  obtain ⟨j0, hj0, hne⟩ := hv
  have hj : j0 / 2 < 2 ^ n := by
    have : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
    omega
  have z : ∀ y, ¬ NonZero (foldLow v y) n →
      add (v (2 * (j0 / 2))) (mul y (sub (v (2 * (j0 / 2) + 1)) (v (2 * (j0 / 2))))) = zero :=
    fun y hy => Classical.byContradiction (fun h => hy ⟨j0 / 2, hj, h⟩)
  have h1 := z x hx
  have h2 := z x' hx'
  by_cases hd : sub (v (2 * (j0 / 2) + 1)) (v (2 * (j0 / 2))) = zero
  · exfalso
    rw [hd, LawfulCommRing.mul_zero, add_zero] at h1
    have h3 : v (2 * (j0 / 2) + 1) = zero := by
      rw [eq_of_sub_eq_zero hd, h1]
    rcases (by omega : j0 = 2 * (j0 / 2) ∨ j0 = 2 * (j0 / 2) + 1) with e | e
    · exact hne (by rw [e]; exact h1)
    · exact hne (by rw [e]; exact h3)
  · exact LawfulIntegralDomain.mul_right_cancel hd (add_left_cancel (h1.trans h2.symm))

omit [DecidableEq R] in
theorem sub_one_inj {x y : R} (h : sub one x = sub one y) : x = y := by
  rw [← sub_one_sub_one x, h, sub_one_sub_one]

omit [DecidableEq R] in
/-- Two nonzero tables: some grid point makes `p̃(c)` and `q̃(1 - c)` both nonzero. -/
theorem pair_witness (g : R) (hg0 : g ≠ zero) (hg1 : g ≠ one) :
    ∀ (n : Nat) (p q : Nat → R), NonZero p n → NonZero q n →
      ∃ c ∈ tuples [zero, one, g] n, mle p c ≠ zero ∧ mle q (mirrorPt c) ≠ zero
  | 0, p, q, ⟨j, hj, hpj⟩, ⟨k, hk, hqk⟩ => by
    have hj0 : j = 0 := by simp at hj; omega
    have hk0 : k = 0 := by simp at hk; omega
    subst hj0; subst hk0
    exact ⟨[], by simp [tuples], hpj, hqk⟩
  | n + 1, p, q, hp, hq => by
    have hgood : ∃ x, x ∈ [zero, one, g] ∧ NonZero (foldLow p x) n ∧
        NonZero (foldLow q (sub one x)) n := by
      apply Classical.byContradiction
      intro hno
      have bad : ∀ x, x ∈ [zero, one, g] →
          ¬ NonZero (foldLow p x) n ∨ ¬ NonZero (foldLow q (sub one x)) n := by
        intro x hx
        apply Classical.byContradiction
        intro h
        apply hno
        refine ⟨x, hx, ?_, ?_⟩
        · exact Classical.byContradiction (fun h' => h (Or.inl h'))
        · exact Classical.byContradiction (fun h' => h (Or.inr h'))
      have h01 : (zero : R) ≠ one := LawfulIntegralDomain.zero_ne_one
      have up := fun {x x' : R} (a : ¬ NonZero (foldLow p x) n) (b : ¬ NonZero (foldLow p x') n) =>
        foldLow_zero_unique hp a b
      have uq := fun {x x' : R} (a : ¬ NonZero (foldLow q (sub one x)) n)
          (b : ¬ NonZero (foldLow q (sub one x')) n) => sub_one_inj (foldLow_zero_unique hq a b)
      rcases bad zero (by simp) with a0 | a0 <;> rcases bad one (by simp) with a1 | a1 <;>
        rcases bad g (by simp) with ag | ag
      · exact h01 (up a0 a1)
      · exact h01 (up a0 a1)
      · exact hg0 (up ag a0)
      · exact hg1 (uq ag a1)
      · exact hg1 (up ag a1)
      · exact hg0 (uq ag a0)
      · exact h01 (uq a0 a1)
      · exact h01 (uq a0 a1)
    obtain ⟨x, hx, hpx, hqx⟩ := hgood
    obtain ⟨c, hc, h1, h2⟩ := pair_witness g hg0 hg1 n (foldLow p x) (foldLow q (sub one x)) hpx hqx
    exact ⟨x :: c, cons_mem_tuples hx hc, h1, h2⟩

omit [DecidableEq R] in
theorem onehot_of_even_zero {e : Nat → R} {n : Nat}
    (ha : ¬ NonZero (fun j => e (2 * j)) n) (hb : OneHot (fun j => e (2 * j + 1)) n) :
    OneHot e (n + 1) := by
  obtain ⟨y, hy, he⟩ := hb
  refine ⟨2 * y + 1, by rw [Nat.pow_succ]; omega, fun j hj => ?_⟩
  have hj2 : j / 2 < 2 ^ n := by rw [Nat.pow_succ] at hj; omega
  rcases (by omega : j = 2 * (j / 2) ∨ j = 2 * (j / 2) + 1) with e' | e'
  · have hz : e (2 * (j / 2)) = zero :=
      Classical.byContradiction (fun hne => ha ⟨j / 2, hj2, hne⟩)
    rw [e', hz]
    show zero = bitVal (decide (2 * (j / 2) = 2 * y + 1))
    rw [decide_eq_false (by omega)]
    rfl
  · rw [e']
    refine (he (j / 2) hj2).trans ?_
    show bitVal (decide (j / 2 = y)) = bitVal (decide (2 * (j / 2) + 1 = 2 * y + 1))
    rw [decide_eq_decide.mpr (by omega : j / 2 = y ↔ 2 * (j / 2) + 1 = 2 * y + 1)]

omit [DecidableEq R] in
theorem onehot_of_odd_zero {e : Nat → R} {n : Nat}
    (hb : ¬ NonZero (fun j => e (2 * j + 1)) n) (ha : OneHot (fun j => e (2 * j)) n) :
    OneHot e (n + 1) := by
  obtain ⟨y, hy, he⟩ := ha
  refine ⟨2 * y, by rw [Nat.pow_succ]; omega, fun j hj => ?_⟩
  have hj2 : j / 2 < 2 ^ n := by rw [Nat.pow_succ] at hj; omega
  rcases (by omega : j = 2 * (j / 2) ∨ j = 2 * (j / 2) + 1) with e' | e'
  · rw [e']
    refine (he (j / 2) hj2).trans ?_
    show bitVal (decide (j / 2 = y)) = bitVal (decide (2 * (j / 2) = 2 * y))
    rw [decide_eq_decide.mpr (by omega : j / 2 = y ↔ 2 * (j / 2) = 2 * y)]
  · have hz : e (2 * (j / 2) + 1) = zero :=
      Classical.byContradiction (fun hne => hb ⟨j / 2, hj2, hne⟩)
    rw [e', hz]
    show zero = bitVal (decide (2 * (j / 2) + 1 = 2 * y))
    rw [decide_eq_false (by omega)]
    rfl

omit [DecidableEq R] in
/-- The mirror defect of `e` at `x :: xs`, when one half of `e` vanishes, is
`x (1 - x)` times the defect of the other half `h`: binding the low variable to `x` and to
`1 - x` scales `h` by two factors whose product is `x (1 - x)`. -/
theorem mirrorDefect_cons_half (e h : Nat → R) (x P Q : R) (xs : List R)
    (hPQ : mul P Q = mul x (sub one x))
    (hfold : ∀ j, j < 2 ^ xs.length → foldLow e x j = mul P (h j))
    (hfold' : ∀ j, j < 2 ^ xs.length → foldLow e (sub one x) j = mul Q (h j)) :
    mirrorDefect e (x :: xs) = mul (mul x (sub one x)) (mirrorDefect h xs) := by
  unfold mirrorDefect
  show sub (mul (mle (foldLow e x) xs) (mle (foldLow e (sub one x)) (mirrorPt xs)))
      (mul (mul x (sub one x)) (piW xs)) = _
  rw [mle_congr xs hfold, mle_congr (mirrorPt xs) (fun j hj => hfold' j (by
    rw [length_mirrorPt] at hj; exact hj)), mle_scale, mle_scale]
  generalize mle h xs = A
  generalize mle h (mirrorPt xs) = B
  rw [mul_sub (mul x (sub one x)) (mul A B), ← hPQ]
  congr 1
  rw [mul_assoc P A, ← mul_assoc A Q B, mul_comm A Q, mul_assoc Q A B, ← mul_assoc P Q]

variable (h2 : Char2 R)
include h2

omit [DecidableEq R] in
/-- Width 0: the identity is `e(0)^2 = 1`, which in characteristic 2 forces `e(0) = 1`. -/
theorem mirror_witness_zero (e : Nat → R) (hbad : ¬ OneHot e 0) : mirrorDefect e [] ≠ zero := by
  intro h
  apply hbad
  refine ⟨0, by decide, fun j hj => ?_⟩
  have hj0 : j = 0 := by simp at hj; omega
  subst hj0
  show e 0 = bitVal (decide (0 = 0))
  show e 0 = one
  have hsq : mul (e 0) (e 0) = one := eq_of_sub_eq_zero h
  -- `(e + 1)^2 = e^2 + 1 = 0`
  have hsq' : mul (add (e 0) one) (add (e 0) one) = zero := by
    rw [left_distrib, right_distrib, right_distrib, hsq, one_mul, mul_one, mul_one,
      add_assoc, ← add_assoc (e 0) (e 0) one, add_self_char2 h2, zero_add, h2]
  rcases LawfulIntegralDomain.mul_eq_zero _ _ hsq' with h0 | h0 <;>
  · calc e 0 = add (e 0) (add one one) := by rw [h2, add_zero]
      _ = add (add (e 0) one) one := (add_assoc _ _ _).symm
      _ = one := by rw [h0, zero_add]

omit [DecidableEq R] in
/-- **Mirror witness.** Over an integral domain of characteristic 2 with an element
`g ∉ {0, 1}`, a chunk that is not one-hot violates the mirror identity at some point of
`{0, 1, g}^w`. (Characteristic 2 is used only at width 0, where `e(0)^2 = 1` must force
`e(0) = 1`; in odd characteristic `-1_y` passes, as the paper notes.) -/
theorem mirror_witness (g : R) (hg0 : g ≠ zero) (hg1 : g ≠ one) :
    ∀ (w : Nat) (e : Nat → R), ¬ OneHot e w →
      ∃ c ∈ tuples [zero, one, g] w, mirrorDefect e c ≠ zero
  | 0, e, hbad => ⟨[], by simp [tuples], mirror_witness_zero h2 e hbad⟩
  | n + 1, e, hbad => by
    have hg1' : sub one g ≠ zero := fun h => hg1 (eq_of_sub_eq_zero h).symm
    have hgg : mul g (sub one g) ≠ zero := LawfulIntegralDomain.mul_ne_zero hg0 hg1'
    let a : Nat → R := fun j => e (2 * j)
    let b : Nat → R := fun j => e (2 * j + 1)
    by_cases ha : NonZero a n
    · by_cases hb : NonZero b n
      · -- both halves nonzero: the point `0 :: c` with `ã(c) b̃(1 - c) ≠ 0`
        obtain ⟨c, hc, h1, h3⟩ := pair_witness g hg0 hg1 n a b ha hb
        refine ⟨zero :: c, cons_mem_tuples (by simp) hc, ?_⟩
        unfold mirrorDefect
        show sub (mul (mle (foldLow e zero) c) (mle (foldLow e (sub one zero)) (mirrorPt c)))
          (mul (mul zero (sub one zero)) (piW c)) ≠ zero
        rw [LawfulCommRing.sub_zero, LawfulCommRing.zero_mul, LawfulCommRing.zero_mul,
          LawfulCommRing.sub_zero]
        have e0 : foldLow e zero = a := funext (fun j => foldLow_zero e j)
        have e1 : foldLow e one = b := funext (fun j => foldLow_one e j)
        rw [e0, e1]
        exact LawfulIntegralDomain.mul_ne_zero h1 h3
      · -- odd half zero: the even half is not one-hot
        have ha' : ¬ OneHot a n := fun h => hbad (onehot_of_odd_zero hb h)
        obtain ⟨c, hc, hne⟩ := mirror_witness g hg0 hg1 n a ha'
        have hl := tuples_length _ n c hc
        refine ⟨g :: c, cons_mem_tuples (by simp) hc, ?_⟩
        rw [mirrorDefect_cons_half e a g (sub one g) g c (mul_comm _ _) (fun j hj => ?_)
          (fun j hj => ?_)]
        · exact LawfulIntegralDomain.mul_ne_zero hgg hne
        · have hz : e (2 * j + 1) = zero :=
            Classical.byContradiction (fun h => hb ⟨j, by rw [← hl]; exact hj, h⟩)
          show add (e (2 * j)) (mul g (sub (e (2 * j + 1)) (e (2 * j)))) = mul (sub one g) (e (2 * j))
          rw [hz, LawfulCommRing.zero_sub, LawfulCommRing.mul_neg, ← sub_eq_add_neg,
            LawfulCommRing.sub_mul, one_mul]
        · have hz : e (2 * j + 1) = zero :=
            Classical.byContradiction (fun h => hb ⟨j, by rw [← hl]; exact hj, h⟩)
          show add (e (2 * j)) (mul (sub one g) (sub (e (2 * j + 1)) (e (2 * j)))) = mul g (e (2 * j))
          rw [hz, LawfulCommRing.zero_sub, LawfulCommRing.mul_neg, ← sub_eq_add_neg,
            LawfulCommRing.sub_mul, one_mul]
          exact sub_sub_self _ _
    · -- even half zero: the odd half is not one-hot
      have hb' : ¬ OneHot b n := fun h => hbad (onehot_of_even_zero ha h)
      obtain ⟨c, hc, hne⟩ := mirror_witness g hg0 hg1 n b hb'
      have hl := tuples_length _ n c hc
      refine ⟨g :: c, cons_mem_tuples (by simp) hc, ?_⟩
      rw [mirrorDefect_cons_half e b g g (sub one g) c rfl (fun j hj => ?_) (fun j hj => ?_)]
      · exact LawfulIntegralDomain.mul_ne_zero hgg hne
      · have hz : e (2 * j) = zero :=
          Classical.byContradiction (fun h => ha ⟨j, by rw [← hl]; exact hj, h⟩)
        show add (e (2 * j)) (mul g (sub (e (2 * j + 1)) (e (2 * j)))) = mul g (e (2 * j + 1))
        rw [hz, zero_add, LawfulCommRing.sub_zero]
      · have hz : e (2 * j) = zero :=
          Classical.byContradiction (fun h => ha ⟨j, by rw [← hl]; exact hj, h⟩)
        show add (e (2 * j)) (mul (sub one g) (sub (e (2 * j + 1)) (e (2 * j))))
          = mul (sub one g) (e (2 * j + 1))
        rw [hz, zero_add, LawfulCommRing.sub_zero]

omit [DecidableEq R] in
/-- **Mirror identity (Lemma 4.1, characteristic 2).** With `g ∉ {0, 1}`, a chunk is one-hot
iff the mirror identity holds at every point of the grid `{0, 1, g}^w`; and then it holds at
every point of `R^w` (`mirror_identity_onehot`). -/
theorem mirror_identity_iff (g : R) (hg0 : g ≠ zero) (hg1 : g ≠ one) (e : Nat → R) (w : Nat) :
    OneHot e w ↔ ∀ c ∈ tuples [zero, one, g] w, mirrorDefect e c = zero := by
  constructor
  · intro h c hc
    exact mirrorDefect_onehot e c (by rw [tuples_length _ w c hc]; exact h)
  · intro h
    apply Classical.byContradiction
    intro hbad
    obtain ⟨c, hc, hne⟩ := mirror_witness h2 g hg0 hg1 w e hbad
    exact hne (h c hc)

/-- **The mirror check rejects (Lemma 4.1, characteristic 2).** If the chunk `e` on `2^w`
entries is not one-hot (the zero chunk and every chunk of weight `≥ 2` included), the mirror
identity `ẽ(x) ẽ(1 - x) = π_w(x)` holds on at most `2w · |S|^(w-1)` of the points `x ∈ S^w`. -/
theorem mirror_rejects (S : List R) (hS : S.Nodup) (e : Nat → R) (w : Nat) (hbad : ¬ OneHot e w) :
    ((tuples S w).filter (fun xs => decide (mirrorDefect e xs = zero))).length * S.length
      ≤ (2 * w) * S.length ^ w := by
  have hdeg : ∀ pref suf : List R,
      PolyDeg (fun r => mirrorDefect e (pref ++ r :: suf)) ((fun _ => 2) pref.length) :=
    fun pref suf => polyDeg_mirrorDefect_section e pref suf
  have hsum : degSum (fun _ => 2) 0 w = 2 * w := by
    rw [degSum_const _ 2 w 0 (fun _ _ => rfl), Nat.mul_comm]
  by_cases hg : ∃ g, g ∈ S ∧ g ≠ zero ∧ g ≠ one
  · obtain ⟨g, _, hg0, hg1⟩ := hg
    have h := grid_zero_count S [zero, one, g] hS (mirrorDefect e) w (fun _ => 2) hdeg
      (mirror_witness h2 g hg0 hg1 w e hbad)
    rwa [hsum] at h
  · cases w with
    | zero =>
      have h := grid_zero_count S [] hS (mirrorDefect e) 0 (fun _ => 2) hdeg
        ⟨[], by simp [tuples], mirror_witness_zero h2 e hbad⟩
      rwa [hsum] at h
    | succ n =>
      -- every element of `S` is `0` or `1`, so `|S| ≤ 2` and the bound is trivial
      have hS2 : S.length ≤ 2 := by
        have := nodup_sublist_len_le S [zero, one] hS (fun z hz => by
          by_cases h0 : z = zero
          · simp [h0]
          · by_cases h1 : z = one
            · simp [h1]
            · exact absurd ⟨z, hz, h0, h1⟩ hg)
        simpa using this
      have hf : ((tuples S (n + 1)).filter (fun xs => decide (mirrorDefect e xs = zero))).length
          ≤ S.length ^ (n + 1) :=
        Nat.le_trans (List.length_filter_le _ _) (tuples_length_le S _)
      calc _ ≤ S.length ^ (n + 1) * S.length := Nat.mul_le_mul_right _ hf
        _ ≤ S.length ^ (n + 1) * 2 := Nat.mul_le_mul_left _ hS2
        _ ≤ (2 * (n + 1)) * S.length ^ (n + 1) := by
          generalize S.length ^ (n + 1) = X
          rw [Nat.mul_comm X 2]
          exact Nat.mul_le_mul_right X (by omega)

end Witness

/-! ## 5. Instances over `GF(2)`

The hypotheses are satisfiable and the identity has teeth: an honest one-hot chunk satisfies it,
and the weight-three chunk `{1, 2, 3}` of width 2 (the low chunk of the Rust attack test
`a_weight_three_pointer_that_passes_the_lookup_fails_the_mirror`, with `k = 0`) violates it at
the Boolean point `(1, 0)`, where `e(1) e(2) = 1` and `π = 0`. The zero chunk satisfies it at
every Boolean point (`π` vanishes there), which is why `mirror_witness` needs `g ∉ {0, 1}`. -/

section Instances

attribute [local instance] boolRing

/-- The weight-three chunk `{1, 2, 3}` of width 2. -/
def weightThree : Nat → Bool := fun j => decide (1 ≤ j ∧ j ≤ 3)

theorem weightThree_not_onehot : ¬ OneHot weightThree 2 := by
  unfold OneHot
  decide

theorem weightThree_violates : mirrorDefect weightThree [true, false] ≠ (zero : Bool) := by decide

theorem onehot_ind_two : OneHot (ind 2 : Nat → Bool) 2 := ⟨2, by decide, fun _ _ => rfl⟩

theorem ind_two_satisfies_on_cube :
    ∀ x ∈ tuples [false, true] 2, mirrorDefect (ind 2 : Nat → Bool) x = zero := by decide

theorem zero_chunk_passes_on_cube :
    ∀ x ∈ tuples [false, true] 2, mirrorDefect (fun _ => (zero : Bool)) x = zero := by decide

end Instances

end Dsig.Piop.PointerLink
