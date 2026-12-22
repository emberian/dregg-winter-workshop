import Dsig.Spine.BinPcsVerify
import Dsig.BinField.GF64Spread
import Dsig.Spine.IntMulOrder

/-!
# `Dsig.Spine.BinPcsVerifyEval` — the verifier's two evaluations are the true ones

`BinPcsMember.Honest` (`Dsig.Spine.Batch`) asks that the sum-check of a list member ends at
`trueP · wEval` with `trueP` read through `finalEval`; `verify_opening_sound` instantiates
`finalEval := finalEvalOf r.finalVars` and `wEval := wEvalOf claims`, the formulas
`BinPcsVerify.verify` computes. This file proves both formulas correct, without changing them.

* `finalEvalOf_eq_monoSum`: `finalEvalOf fv fin r = Σ_{y < 2^fv} fin_y Π_{i ∈ y} r_i` (variable `0`
  the low bit of `y`) for `2^fv ≤ |fin|` and `|r| = fv`: `hypercube_monomial_transform` is the zeta
  transform on the cube and `mle_eval` of its output is the monomial evaluation
  (`mleEval_hcLayers_eq_monoSum`).
* `wEvalOf_eq_mle`: for claims on `6 + |r'|` variables, `wEvalOf claims η α r'` is
  `mle r' W`, `W(y) = φ_α(Σ_i η^i eq(z_i[6..], y))` (`trueWeight`), the weight whose hypercube sum
  against the table is the ring switch's `query` (`query_eq_rsum_trueWeight`), the value `Honest`
  starts the sum-check from. The steps:
  - `dualBasisGJ_eq`: the Gauss–Jordan `dualBasisGJ` is `dualBasis` (`dualLit`), evaluated by the kernel after the
    Gram rows are read from a table of `Tr(X^n)`, `n < 127` (`gramRow_eq`, `tau_ok`);
  - `trace_dual_mul`: bit `j` of a word `g` is `Tr(d_j g)` (`dual_ok`: `Tr(d_j X^i) = δ_ij`, and
    the trace is additive, `decompG`, `trace_mul_bits`);
  - `limb_eq_Trel`: limb `v` of `x : E` is `Σ_{b < 5} (dY_v x)^(2^(64 b))` with `dY_v` the
    `F_32` element of `dualY0[v]` (`dY_ok`);
  - `ind_extBit`: bit `k` of `x` is the absolute trace of `dvec_k x`, by `Tabs_eq`
    (`Tr_{E/F_2} = Tr_{F_64/F_2} ∘ Tr_{E/F_64}`) and Fermat in `GF(2^64)`;
  - `phi_extBit`: `φ_α(x) = Σ_{i < 320} c_i x^(2^i)`, and `frobCoeffs_getD`: `frobCoeffs` computes
    exactly these `c_i` (`t_tab[i mod 5] · s_tab[i mod 64]`, `cAt_eq`, `dYFrob_ok`);
  - `frobEval_mle`: `RingFrobCoeffs::eval(r', z, w) = Σ_i c_i mle r' (w eq(z, ·))^(2^i)`, from
    `eq(z, y)^(2^i) = eq(z^(2^i), y)` on the cube and `mle r' (eq(z', ·)) = Π_t (1 + r'_t + z'_t)`
    in characteristic `2` (`mle_eqCube_mul`).

The kernel evaluations (`tau_ok`, `dualBasisGJ_eq`, `dual_ok`, `dY_ok`, `dYFrob_ok`, `Yp_val`,
`xPow_succ_ok`) are `decide +kernel` over at most `127` traces in `GF(2^64)` and a few hundred
products in `E`.
-/

namespace Dsig.Spine.BinPcsVerifyEval

set_option autoImplicit false

open Dsig.BinField Dsig.Piop CommRingOps LawfulCommRing Dsig.Spine.BinPcsVerify
open Dsig.Crypto.RingSwitchSubfield
open Dsig.Category (mle)

/-! ## The final polynomial: `mleEval ∘ hcTransform` is the monomial evaluation -/

/-- `Π_{i < |r|, bit i of y} r_i`: the monomial of the index `y` at the point `r`, variable `0` the
low bit. -/
def mono : List E → Nat → E
  | [], _ => one
  | r :: rs, y => mul (if y % 2 = 1 then r else one) (mono rs (y / 2))

/-- `Σ_{y < 2^|r|} c_y Π_{i ∈ y} r_i`: the multilinear polynomial with monomial coefficients `c` at
`r`. -/
def monoSum (c r : List E) : E := rsum (2 ^ r.length) fun y => mul (c.getD y zero) (mono r y)

section RsumR

variable {R : Type} [LawfulIntegralDomain R]

theorem rsum_append_range (f : Nat → R) (a : Nat) :
    ∀ b : Nat, rsum (a + b) f = add (rsum a f) (rsum b fun y => f (a + y))
  | 0 => (add_zero _).symm
  | b + 1 => by
    show add (rsum (a + b) f) (f (a + b)) = add (rsum a f) (add (rsum b fun y => f (a + y)) (f (a + b)))
    rw [rsum_append_range f a b, add_assoc]

theorem rsum_congr' {f g : Nat → R} : ∀ n : Nat, (∀ y, y < n → f y = g y) → rsum n f = rsum n g
  | 0, _ => rfl
  | n + 1, h => by
    show add (rsum n f) (f n) = add (rsum n g) (g n)
    rw [rsum_congr' n (fun y hy => h y (by omega)), h n (by omega)]

theorem rsum_add' (f g : Nat → R) :
    ∀ n : Nat, rsum n (fun y => add (f y) (g y)) = add (rsum n f) (rsum n g)
  | 0 => (add_zero zero).symm
  | n + 1 => by
    show add (rsum n _) (add (f n) (g n)) = add (add (rsum n f) (f n)) (add (rsum n g) (g n))
    rw [rsum_add' f g n]; field_alg

theorem rsum_mul' (c : R) (f : Nat → R) :
    ∀ n : Nat, rsum n (fun y => mul c (f y)) = mul c (rsum n f)
  | 0 => (mul_zero c).symm
  | n + 1 => by
    show add (rsum n _) (mul c (f n)) = mul c (add (rsum n f) (f n))
    rw [rsum_mul' c f n]; field_alg

theorem rsum_zero' : ∀ n : Nat, rsum n (fun _ => (zero : R)) = zero
  | 0 => rfl
  | n + 1 => by show add (rsum n _) zero = zero; rw [rsum_zero' n, add_zero]

theorem rsum_comm (f : Nat → Nat → R) :
    ∀ n m : Nat, rsum n (fun i => rsum m (f i)) = rsum m (fun j => rsum n (fun i => f i j))
  | 0, m => (rsum_zero' m).symm
  | n + 1, m => by
    show add (rsum n _) (rsum m (f n)) = _
    rw [rsum_comm f n m, ← rsum_add']
    rfl

theorem rsum_blocks (f : Nat → R) (a : Nat) :
    ∀ b : Nat, rsum (a * b) f = rsum b (fun q => rsum a (fun r => f (a * q + r)))
  | 0 => by rw [Nat.mul_zero]; rfl
  | b + 1 => by
    rw [Nat.mul_succ, rsum_append_range]
    show _ = add (rsum b _) (rsum a _)
    rw [rsum_blocks f a b]

theorem rsum_shift (f : Nat → R) (n : Nat) : rsum (n + 1) f = add (f 0) (rsum n fun k => f (k + 1)) := by
  rw [Nat.add_comm, rsum_append_range]
  show add (add zero (f 0)) _ = _
  rw [zero_add]
  congr 1
  exact rsum_congr' n fun y _ => by rw [Nat.add_comm]

/-- `rsum` of a function that is `0` off one index. -/
theorem rsum_single (f : Nat → R) (j : Nat) (hf : ∀ i, i ≠ j → f i = zero) :
    ∀ n : Nat, rsum n f = if j < n then f j else zero
  | 0 => by simp [rsum]
  | n + 1 => by
    show add (rsum n f) (f n) = _
    rw [rsum_single f j hf n]
    by_cases hjn : j = n
    · subst hjn; simp only [Nat.lt_irrefl, ↓reduceIte, Nat.lt_succ_self, zero_add]
    · rw [hf n (Ne.symm hjn), add_zero]
      by_cases hj : j < n
      · simp only [hj, ↓reduceIte, show j < n + 1 by omega]
      · simp only [hj, ↓reduceIte, show ¬ j < n + 1 by omega]

theorem evalCoeffs_cl (α : R) : ∀ (n : Nat) (c : Nat → R),
    UniPoly.evalCoeffs (cl n c) α = rsum n (fun k => mul (c k) (npow α k))
  | 0, _ => rfl
  | n + 1, c => by
    rw [rsum_shift]
    show add (c 0) (mul α (UniPoly.evalCoeffs (cl n fun k => c (k + 1)) α)) = _
    rw [evalCoeffs_cl α n, ← rsum_mul']
    congr 1
    · show c 0 = mul (c 0) one; rw [mul_one]
    · exact rsum_congr' n fun k _ => by show _ = mul (c (k + 1)) (mul α (npow α k)); field_alg

end RsumR

theorem mono_snoc (r : E) : ∀ (rs : List E) (y : Nat),
    mono (rs ++ [r]) y = mul (mono rs y) (if (y / 2 ^ rs.length) % 2 = 1 then r else one)
  | [], y => by simp only [List.nil_append, mono, List.length_nil, Nat.pow_zero, Nat.div_one]; field_alg
  | q :: rs, y => by
    simp only [List.cons_append, mono, List.length_cons]
    have h : y / 2 / 2 ^ rs.length = y / 2 ^ (rs.length + 1) := by
      rw [Nat.div_div_eq_div_mul, Nat.pow_succ, Nat.mul_comm (2 ^ rs.length) 2]
    rw [mono_snoc r rs (y / 2)]
    simp only [h]
    field_alg

theorem mono_add_pow : ∀ (rs : List E) (y : Nat), mono rs (2 ^ rs.length + y) = mono rs y
  | [], _ => rfl
  | q :: rs, y => by
    simp only [mono, List.length_cons]
    have h1 : (2 ^ (rs.length + 1) + y) % 2 = y % 2 := by rw [Nat.pow_succ]; omega
    have h2 : (2 ^ (rs.length + 1) + y) / 2 = 2 ^ rs.length + y / 2 := by rw [Nat.pow_succ]; omega
    simp only [h1, h2, mono_add_pow rs (y / 2)]

theorem getD_append_left (A B : List E) (i : Nat) (h : i < A.length) :
    (A ++ B).getD i zero = A.getD i zero := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

theorem getD_append_right (A B : List E) (i : Nat) (h : A.length ≤ i) :
    (A ++ B).getD i zero = B.getD (i - A.length) zero := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right h]

/-- The top variable splits the monomial sum: `c = A ++ B` with `|A| = |B| = 2^|rs|`. -/
theorem monoSum_append (r : E) (rs A B : List E) (hA : A.length = 2 ^ rs.length)
    (hB : B.length = 2 ^ rs.length) :
    monoSum (A ++ B) (rs ++ [r]) = add (monoSum A rs) (mul r (monoSum B rs)) := by
  unfold monoSum
  rw [List.length_append, List.length_singleton, Nat.pow_succ, Nat.mul_two, rsum_append_range,
    ← rsum_mul']
  congr 1
  · refine rsum_congr' _ fun y hy => ?_
    rw [mono_snoc, getD_append_left _ _ _ (by omega), Nat.div_eq_of_lt hy]
    simp only [Nat.zero_mod, Nat.zero_ne_one, ↓reduceIte]
    field_alg
  · refine rsum_congr' _ fun y hy => ?_
    rw [mono_snoc, getD_append_right _ _ _ (by omega), mono_add_pow,
      show 2 ^ rs.length + y - A.length = y by omega,
      show (2 ^ rs.length + y) / 2 ^ rs.length = 1 by
        rw [Nat.add_comm, Nat.add_div_right _ (Nat.two_pow_pos _), Nat.div_eq_of_lt hy]]
    simp only [Nat.one_mod, ↓reduceIte]
    field_alg

/-! ### `mleEval` -/

theorem pairsOf_append : ∀ (A B : List E), A.length % 2 = 0 → pairsOf (A ++ B) = pairsOf A ++ pairsOf B
  | [], _, _ => rfl
  | [_], _, h => by simp at h
  | a :: b :: A, B, h => by
    simp only [List.cons_append, pairsOf]
    rw [pairsOf_append A B (by simp at h; omega)]

theorem length_pairsOf : ∀ A : List E, (pairsOf A).length = A.length / 2
  | [] => rfl
  | [_] => by simp [pairsOf]
  | a :: b :: A => by
    simp only [pairsOf, List.length_cons, length_pairsOf A]
    omega

theorem pairsOf_zipWith : ∀ (X Y : List E), X.length = Y.length →
    pairsOf (List.zipWith add X Y) =
      List.zipWith (fun p q => (add p.1 q.1, add p.2 q.2)) (pairsOf X) (pairsOf Y)
  | [], [], _ => rfl
  | [_], [_], _ => rfl
  | a :: b :: X, c :: d :: Y, h => by
    simp only [List.zipWith_cons_cons, pairsOf]
    rw [pairsOf_zipWith X Y (by simpa using h)]
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | [_], _ :: _ :: _, h => by simp at h
  | _ :: _ :: _, [_], h => by simp at h

theorem mleEval_append (r : E) : ∀ (rs A B : List E), A.length = 2 ^ rs.length →
    B.length = 2 ^ rs.length →
    mleEval (A ++ B) (rs ++ [r]) =
      add (mleEval A rs) (mul r (sub (mleEval B rs) (mleEval A rs)))
  | [], A, B, hA, hB => by
    match A, B, hA, hB with
    | [a], [b], _, _ => rfl
  | q :: rs, A, B, hA, hB => by
    simp only [List.cons_append, mleEval]
    have hAe : A.length % 2 = 0 := by rw [hA, List.length_cons, Nat.pow_succ]; omega
    rw [pairsOf_append A B hAe, List.map_append]
    apply mleEval_append r rs
    · rw [List.length_map, length_pairsOf, hA, List.length_cons, Nat.pow_succ]; omega
    · rw [List.length_map, length_pairsOf, hB, List.length_cons, Nat.pow_succ]; omega

theorem mleEval_zipWith_add : ∀ (rs X Y : List E), X.length = 2 ^ rs.length →
    Y.length = 2 ^ rs.length →
    mleEval (List.zipWith add X Y) rs = add (mleEval X rs) (mleEval Y rs)
  | [], X, Y, hX, hY => by
    match X, Y, hX, hY with
    | [a], [b], _, _ => rfl
  | q :: rs, X, Y, hX, hY => by
    simp only [mleEval]
    rw [pairsOf_zipWith X Y (by rw [hX, hY])]
    have hmap : ((List.zipWith (fun p q => (add p.1 q.1, add p.2 q.2)) (pairsOf X) (pairsOf Y)).map
        fun (ab : E × E) => add ab.1 (mul q (sub ab.2 ab.1))) =
        List.zipWith add ((pairsOf X).map fun (ab : E × E) => add ab.1 (mul q (sub ab.2 ab.1)))
          ((pairsOf Y).map fun (ab : E × E) => add ab.1 (mul q (sub ab.2 ab.1))) := by
      rw [List.map_zipWith, List.zipWith_map]
      congr 1
      funext p p'
      dsimp only
      field_alg
    rw [hmap]
    apply mleEval_zipWith_add rs
    · rw [List.length_map, length_pairsOf, hX, List.length_cons, Nat.pow_succ]; omega
    · rw [List.length_map, length_pairsOf, hY, List.length_cons, Nat.pow_succ]; omega

/-! ### `hcTransform` -/

theorem go_fuel (k : Nat) (hk : 0 < k) :
    ∀ (f₁ f₂ : Nat) (xs : List E), xs.length ≤ f₁ → xs.length ≤ f₂ →
      chunks.go k f₁ xs = chunks.go k f₂ xs
  | 0, 0, _, _, _ => rfl
  | 0, _ + 1, xs, h, _ => by
    cases xs with
    | nil => simp [chunks.go]
    | cons _ _ => simp at h
  | _ + 1, 0, xs, _, h => by
    cases xs with
    | nil => simp [chunks.go]
    | cons _ _ => simp at h
  | f₁ + 1, f₂ + 1, xs, h₁, h₂ => by
    cases xs with
    | nil => simp [chunks.go]
    | cons x xs =>
      simp only [chunks.go]
      rw [go_fuel k hk f₁ f₂ _ (by simp at h₁ ⊢; omega) (by simp at h₂ ⊢; omega)]

theorem chunks_block (k : Nat) (X B : List E) (hX : X.length = k) (hk : 0 < k) :
    chunks k (X ++ B) = X :: chunks k B := by
  unfold chunks
  rw [List.length_append, hX, show k + B.length = (k - 1 + B.length) + 1 by omega]
  cases hXB : X ++ B with
  | nil => exact absurd (congrArg List.length hXB) (by simp [hX]; omega)
  | cons y ys =>
    simp only [chunks.go]
    rw [← hXB, List.take_left' hX, List.drop_left' hX,
      go_fuel k hk _ _ B (by omega) (Nat.le_refl _)]

theorem chunks_nil (k : Nat) : chunks k ([] : List E) = [] := rfl

theorem chunks_single (k : Nat) (X : List E) (hX : X.length = k) (hk : 0 < k) : chunks k X = [X] := by
  have h := chunks_block k X [] hX hk
  rwa [List.append_nil, chunks_nil] at h

theorem butterfly_block (h : Nat) (X B : List E) (hX : X.length = 2 * h) (hh : 0 < h) :
    butterfly h (X ++ B) = (X.take h ++ List.zipWith add (X.drop h) (X.take h)) ++ butterfly h B := by
  unfold butterfly
  rw [chunks_block (2 * h) X B hX (by omega), List.flatMap_cons]

/-- `butterfly h` acts blockwise: on `A ++ B` with `2h ∣ |A|` it is the two butterflies. -/
theorem butterfly_append (h : Nat) (hh : 0 < h) :
    ∀ (m : Nat) (A B : List E), A.length = m * (2 * h) →
      butterfly h (A ++ B) = butterfly h A ++ butterfly h B ∧ (butterfly h A).length = A.length
  | 0, A, B, hA => by
    have : A = [] := List.eq_nil_of_length_eq_zero (by simpa using hA)
    subst this
    simp [butterfly, chunks_nil]
  | m + 1, A, B, hA => by
    have hX : (A.take (2 * h)).length = 2 * h := by rw [List.length_take]; rw [hA]; simp [Nat.succ_mul]
    have hR : (A.drop (2 * h)).length = m * (2 * h) := by rw [List.length_drop, hA, Nat.succ_mul]; omega
    obtain ⟨ih1, ih2⟩ := butterfly_append h hh m (A.drop (2 * h)) B hR
    have hsplit := List.take_append_drop (2 * h) A
    rw [← hsplit, List.append_assoc, butterfly_block h _ _ hX hh, butterfly_block h _ _ hX hh, ih1]
    refine ⟨by simp only [List.append_assoc], ?_⟩
    simp only [List.length_append, List.length_zipWith, List.length_take, List.length_drop, ih2]
    omega

theorem hcLayers_top : ∀ (n h : Nat) (v : List E),
    hcLayers (n + 1) h v = butterfly (2 ^ n * h) (hcLayers n h v)
  | 0, h, v => by simp [hcLayers]
  | n + 1, h, v => by
    show hcLayers (n + 1) (2 * h) (butterfly h v) = _
    rw [hcLayers_top n (2 * h) (butterfly h v)]
    congr 1
    · rw [Nat.pow_succ]; ac_rfl

theorem hcLayers_append : ∀ (n h : Nat) (A B : List E), 0 < h → (∃ m, A.length = m * (2 ^ n * h)) →
    hcLayers n h (A ++ B) = hcLayers n h A ++ hcLayers n h B ∧ (hcLayers n h A).length = A.length
  | 0, _, _, _, _, _ => ⟨rfl, rfl⟩
  | n + 1, h, A, B, hh, ⟨m, hm⟩ => by
    show hcLayers n (2 * h) (butterfly h (A ++ B)) = hcLayers n (2 * h) (butterfly h A) ++
      hcLayers n (2 * h) (butterfly h B) ∧ (hcLayers n (2 * h) (butterfly h A)).length = A.length
    obtain ⟨hb1, hb2⟩ := butterfly_append h hh (m * 2 ^ n) A B
      (by rw [hm, Nat.pow_succ]; ac_rfl)
    obtain ⟨ih1, ih2⟩ := hcLayers_append n (2 * h) (butterfly h A) (butterfly h B) (by omega)
      ⟨m, by rw [hb2, hm, Nat.pow_succ]; ac_rfl⟩
    rw [hb1, ih1, ih2, hb2]
    exact ⟨rfl, rfl⟩

theorem length_hcLayers (n : Nat) (A : List E) (hA : A.length = 2 ^ n) :
    (hcLayers n 1 A).length = 2 ^ n := by
  have h := (hcLayers_append n 1 A [] (by decide) ⟨1, by rw [hA]; simp⟩).2
  rw [h, hA]

theorem hcLayers_split (n : Nat) (A B : List E) (hA : A.length = 2 ^ n) (hB : B.length = 2 ^ n) :
    hcLayers (n + 1) 1 (A ++ B) =
      hcLayers n 1 A ++ List.zipWith add (hcLayers n 1 B) (hcLayers n 1 A) := by
  rw [hcLayers_top, Nat.mul_one,
    (hcLayers_append n 1 A B (by decide) ⟨1, by rw [hA]; simp⟩).1]
  have hXA := length_hcLayers n A hA
  have hXB := length_hcLayers n B hB
  unfold butterfly
  rw [chunks_single (2 * 2 ^ n) _ (by rw [List.length_append, hXA, hXB]; omega)
    (by have := Nat.two_pow_pos n; omega), List.flatMap_cons, List.flatMap_nil,
    List.append_nil, List.take_left' hXA, List.drop_left' hXA]

theorem mleEval_hcLayers_eq_monoSum : ∀ (n : Nat) (rs c : List E), rs.length = n → c.length = 2 ^ n →
    mleEval (hcLayers n 1 c) rs = monoSum c rs
  | 0, rs, c, hrs, hc => by
    match rs, c, hrs, hc with
    | [], [a], _, _ =>
      show a = add zero (mul (List.getD [a] 0 zero) one)
      simp only [List.getD_cons_zero]; field_alg
  | n + 1, rs, c, hrs, hc => by
    have hne : rs ≠ [] := fun h => by rw [h] at hrs; simp at hrs
    rw [← List.dropLast_concat_getLast hne] at hrs ⊢
    generalize rs.dropLast = rs' at hrs ⊢
    generalize rs.getLast hne = r
    rw [List.length_append, List.length_singleton] at hrs
    have hn : rs'.length = n := by omega
    subst hn
    have hA : (c.take (2 ^ rs'.length)).length = 2 ^ rs'.length := by
      rw [List.length_take, hc, Nat.pow_succ]; omega
    have hB : (c.drop (2 ^ rs'.length)).length = 2 ^ rs'.length := by
      rw [List.length_drop, hc, Nat.pow_succ]; omega
    have hXA := length_hcLayers _ _ hA
    have hXB := length_hcLayers _ _ hB
    rw [← List.take_append_drop (2 ^ rs'.length) c, hcLayers_split _ _ _ hA hB,
      mleEval_append r rs' _ _ hXA (by rw [List.length_zipWith, hXA, hXB]; omega),
      mleEval_zipWith_add rs' _ _ hXB hXA, monoSum_append r rs' _ _ hA hB,
      mleEval_hcLayers_eq_monoSum rs'.length rs' _ rfl hA,
      mleEval_hcLayers_eq_monoSum rs'.length rs' _ rfl hB]
    field_alg

/-- **The verifier's final evaluation is the monomial evaluation.** `finalEvalOf fv fin rTail`
(`mle_eval ∘ hypercube_monomial_transform` on the final polynomial's `2^fv` low coefficients) is
`Σ_{y < 2^fv} fin_y Π_{i ∈ y} rTail_i`: the multilinear polynomial whose monomial coefficients are
those coefficients, evaluated at `rTail`, variable `0` the low bit of `y`. -/
theorem finalEvalOf_eq_monoSum (fv : Nat) (fin rTail : List E) (hfin : 2 ^ fv ≤ fin.length)
    (hr : rTail.length = fv) :
    finalEvalOf fv fin rTail = monoSum (fin.take (2 ^ fv)) rTail := by
  have hlen : (fin.take (2 ^ fv)).length = 2 ^ fv := by rw [List.length_take]; omega
  unfold finalEvalOf hcTransform
  rw [hlen, Nat.log2_two_pow]
  exact mleEval_hcLayers_eq_monoSum fv rTail _ hr hlen


/-! ## The ring-switching weight

`wEvalOf` is the multilinear extension at `r'` of the weight `W(y) = φ_α(Σ_i η^i eq(z_i,hi, y))`
whose hypercube sum against the table is the ring switch's query (`query`, the left side of the
first clause of `BinPcsMember.Honest`). The proof: in characteristic `2` squaring is additive; the
bit `j` of a `GF(2^64)` word `g` is `Tr(d_j g)` (`dualBasis`), the limb `v` of an `E` element `x`
is `Σ_{b < 5} (dY_v x)^(2^(64 b))` (`dualY0`), and the absolute trace of `E` factors through the
two, so `φ_α(x) = Σ_{i < 320} c_i x^(2^i)` with `c_i` the entries of `frobCoeffs`; then
`eq(z, y)^(2^i) = eq(z^(2^i), y)` on the cube and `Σ_y eq(r', y) eq(z', y) = Π_t (1 + r'_t + z'_t)`. -/

section Char2

variable {R : Type} [LawfulIntegralDomain R]

theorem neg_char2 (h2 : ∀ a : R, add a a = zero) (a : R) : neg a = a :=
  add_right_cancel (c := a) (by rw [add_left_neg, h2])

theorem sub_char2 (h2 : ∀ a : R, add a a = zero) (a b : R) : sub a b = add a b := by
  rw [sub_eq_add_neg, neg_char2 h2]

theorem frob_add (h2 : ∀ a : R, add a a = zero) : ∀ (n : Nat) (a b : R),
    sqIter (add a b) n = add (sqIter a n) (sqIter b n)
  | 0, _, _ => rfl
  | n + 1, a, b => by
    show sqIter (mul (add a b) (add a b)) n = add (sqIter (mul a a) n) (sqIter (mul b b) n)
    have h : mul (add a b) (add a b) = add (add (mul a a) (mul b b)) (add (mul a b) (mul a b)) := by
      field_alg
    rw [h, h2, add_zero, frob_add h2 n]

theorem frob_mul : ∀ (n : Nat) (a b : R), sqIter (mul a b) n = mul (sqIter a n) (sqIter b n)
  | 0, _, _ => rfl
  | n + 1, a, b => by
    show sqIter (mul (mul a b) (mul a b)) n = mul (sqIter (mul a a) n) (sqIter (mul b b) n)
    rw [show mul (mul a b) (mul a b) = mul (mul a a) (mul b b) by field_alg, frob_mul n]

theorem frob_zero : ∀ n : Nat, sqIter (zero : R) n = zero
  | 0 => rfl
  | n + 1 => by show sqIter (mul zero zero) n = zero; rw [mul_zero, frob_zero n]

theorem frob_one : ∀ n : Nat, sqIter (one : R) n = one
  | 0 => rfl
  | n + 1 => by show sqIter (mul one one) n = one; rw [mul_one, frob_one n]

theorem frob_succ (a : R) (n : Nat) : sqIter a (n + 1) = mul (sqIter a n) (sqIter a n) :=
  frob_mul n a a

theorem frob_rsum (h2 : ∀ a : R, add a a = zero) (n : Nat) (f : Nat → R) :
    ∀ N : Nat, sqIter (rsum N f) n = rsum N (fun i => sqIter (f i) n)
  | 0 => frob_zero n
  | N + 1 => by
    show sqIter (add (rsum N f) (f N)) n = add (rsum N _) (sqIter (f N) n)
    rw [frob_add h2, frob_rsum h2 n f N]

theorem frob_period (a : R) (p : Nat) (hp : sqIter a p = a) :
    ∀ q r : Nat, sqIter a (p * q + r) = sqIter a r
  | 0, r => by rw [Nat.mul_zero, Nat.zero_add]
  | q + 1, r => by
    rw [show p * (q + 1) + r = p + (p * q + r) by rw [Nat.mul_succ]; omega,
      ← BinExt320.sqIter_add, hp, frob_period a p hp q r]

theorem frob_mod (a : R) (p : Nat) (hp : sqIter a p = a) (i : Nat) : sqIter a i = sqIter a (i % p) := by
  conv => lhs; rw [← Nat.div_add_mod i p]
  exact frob_period a p hp _ _

theorem frob_eqCube (h2 : ∀ a : R, add a a = zero) (i : Nat) :
    ∀ (z : List R) (bs : List Bool), sqIter (eqCube z bs) i = eqCube (z.map (sqIter · i)) bs
  | [], _ => frob_one i
  | _ :: _, [] => frob_zero i
  | r :: z, false :: bs => by
    simp only [eqCube, List.map_cons]
    rw [frob_mul, sub_char2 h2, frob_add h2, frob_one, frob_eqCube h2 i z bs, sub_char2 h2]
  | r :: z, true :: bs => by
    simp only [eqCube, List.map_cons]
    rw [frob_mul, frob_eqCube h2 i z bs]

theorem mle_add' : ∀ (rs : List R) (f g : List Bool → R),
    mle rs (fun bs => add (f bs) (g bs)) = add (mle rs f) (mle rs g)
  | [], _, _ => rfl
  | r :: rs, f, g => by
    simp only [mle]
    rw [mle_add' rs (fun bs => f (false :: bs)) (fun bs => g (false :: bs)),
      mle_add' rs (fun bs => f (true :: bs)) (fun bs => g (true :: bs))]
    field_alg

theorem mle_mul' (c : R) : ∀ (rs : List R) (f : List Bool → R),
    mle rs (fun bs => mul c (f bs)) = mul c (mle rs f)
  | [], _ => rfl
  | r :: rs, f => by
    simp only [mle]
    rw [mle_mul' c rs (fun bs => f (false :: bs)), mle_mul' c rs (fun bs => f (true :: bs))]
    field_alg

theorem mle_zero' : ∀ rs : List R, mle rs (fun _ => zero) = zero
  | [] => rfl
  | r :: rs => by simp only [mle]; rw [mle_zero' rs]; field_alg

theorem mle_rsum (F : Nat → List Bool → R) (rs : List R) :
    ∀ N : Nat, mle rs (fun bs => rsum N fun i => F i bs) = rsum N fun i => mle rs (F i)
  | 0 => mle_zero' rs
  | N + 1 => by
    show mle rs (fun bs => add (rsum N fun i => F i bs) (F N bs)) = add (rsum N _) (mle rs (F N))
    rw [mle_add', mle_rsum F rs N]

end Char2

abbrev G := GF2_64

theorem addG_self (a : G) : add a a = zero := GF2_64.ext (Nat.xor_self _)

theorem addE_self (a : E) : add a a = zero := add_self a

theorem fermatG (g : G) : sqIter g 64 = g := by
  have h := fermat GF2_64.elems GF2_64.nodup_elems GF2_64.mem_elems g
  rw [GF2_64.length_elems] at h
  rw [sqIter_eq]; exact h

/-! ### `GF(2^64)` inside `E` -/

theorem psmul_eq_map (c : G) : ∀ l : List G, psmul c l = l.map (mul c)
  | [] => rfl
  | a :: l => by rw [psmul, psmul_eq_map c l]; rfl

theorem modg_C (c : G) : modg mExt.low [c] = [c, zero, zero, zero, zero] := by
  show addHead c (mulXmod extLow (List.replicate 5 zero)) = _
  have h : mulXmod extLow (List.replicate 5 (zero : G)) = List.replicate 5 zero := by decide
  rw [h]
  show [add c zero, zero, zero, zero, zero] = _
  rw [add_zero]

theorem ofLimb0_eq_red (c : G) : ofLimb0 c = red mExt (Pol.C c) := K.ext (modg_C c).symm

theorem ofLimb0_mul_left (c : G) (a : E) : (mul (ofLimb0 c) a).1 = a.1.map (mul c) := by
  rw [ofLimb0_eq_red, K.C_mul]; exact psmul_eq_map c a.1

theorem mulG_eq (a : E) (s : G) : mulG a s = mul (ofLimb0 s) a := by
  apply K.ext
  rw [ofLimb0_mul_left]
  show a.1.map (fun c => mul c s) = _
  congr 1
  funext c
  exact mul_comm c s

theorem ofLimb0_mul (a b : G) : (ofLimb0 (mul a b) : E) = mul (ofLimb0 a) (ofLimb0 b) := by
  apply K.ext
  rw [ofLimb0_mul_left]
  show [mul a b, zero, zero, zero, zero] = [mul a b, mul a zero, mul a zero, mul a zero, mul a zero]
  rw [mul_zero]

theorem ofLimb0_add (a b : G) : (ofLimb0 (add a b) : E) = add (ofLimb0 a) (ofLimb0 b) := by
  apply K.ext
  show [add a b, zero, zero, zero, zero] = [add a b, add zero zero, add zero zero, add zero zero, add zero zero]
  rw [add_zero]

theorem ofLimb0_one : (ofLimb0 (one : G) : E) = one := by decide

theorem ofLimb0_ind (b : Bool) : (ofLimb0 (ind b : G) : E) = ind b := by
  cases b
  · rfl
  · exact ofLimb0_one

theorem frob_ofLimb0 : ∀ (n : Nat) (g : G), sqIter (ofLimb0 g : E) n = ofLimb0 (sqIter g n)
  | 0, _ => rfl
  | n + 1, g => by
    show sqIter (mul (ofLimb0 g : E) (ofLimb0 g)) n = ofLimb0 (sqIter (mul g g) n)
    rw [← ofLimb0_mul, frob_ofLimb0 n (mul g g)]

theorem ofLimb0_rsum (f : Nat → G) : ∀ n : Nat, (ofLimb0 (rsum n f) : E) = rsum n fun i => ofLimb0 (f i)
  | 0 => rfl
  | n + 1 => by
    show (ofLimb0 (add (rsum n f) (f n)) : E) = add (rsum n _) (ofLimb0 (f n))
    rw [ofLimb0_add, ofLimb0_rsum f n]

/-! ### The trace of `GF(2^64)` and `dualBasis` -/

theorem traceGo_eq (g : G) : ∀ (n m : Nat) (acc : G),
    traceGo n (sqIter g m) acc = add acc (rsum n fun i => sqIter g (m + i))
  | 0, _, acc => (add_zero acc).symm
  | n + 1, m, acc => by
    show traceGo n (mul (sqIter g m) (sqIter g m)) (add acc (sqIter g m)) = _
    rw [← frob_succ, traceGo_eq g n (m + 1), rsum_shift, Nat.add_zero,
      rsum_congr' (f := fun i => sqIter g (m + 1 + i)) (g := fun k => sqIter g (m + (k + 1))) n
        (fun k _ => by rw [Nat.add_assoc, Nat.add_comm 1 k])]
    field_alg

theorem trace_eq (g : G) : trace g = rsum 64 (fun i => sqIter g i) := by
  have h := traceGo_eq g 64 0 zero
  rw [zero_add] at h
  exact h.trans (rsum_congr' 64 fun i _ => by rw [Nat.zero_add])

theorem trace_rsum (F : Nat → G) (n : Nat) : trace (rsum n F) = rsum n fun i => trace (F i) := by
  rw [trace_eq, rsum_congr' (f := fun a => sqIter (rsum n F) a)
      (g := fun a => rsum n fun i => sqIter (F i) a) 64 (fun a _ => frob_rsum addG_self a F n),
    rsum_comm]
  exact rsum_congr' n fun i _ => (trace_eq (F i)).symm

theorem trace_zero : trace (zero : G) = zero := by
  rw [trace_eq]; exact (rsum_congr' 64 fun i _ => frob_zero i).trans (rsum_zero' 64)

theorem zeroG_val : (zero : G).val = 0 := rfl

theorem testBit_rsum_bits (g : G) : ∀ (n t : Nat), n ≤ 64 →
    (rsum n (fun i => if g.val.testBit i then xPow i else zero)).val.testBit t =
      (decide (t < n) && g.val.testBit t)
  | 0, t, _ => by simp [rsum, zeroG_val]
  | n + 1, t, hn => by
    show (add (rsum n _) (if g.val.testBit n then xPow n else zero)).val.testBit t = _
    rw [GF2_64.add_val, Nat.testBit_xor, testBit_rsum_bits g n t (by omega)]
    have hx : (xPow n).val = 2 ^ n := Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) (by omega))
    rcases Nat.lt_trichotomy t n with h | h | h
    · have h1 : decide (t < n) = true := decide_eq_true h
      have h2 : decide (t < n + 1) = true := decide_eq_true (by omega)
      have h3 : (2 ^ n).testBit t = false := by rw [Nat.testBit_two_pow]; exact decide_eq_false (by omega)
      cases hb : g.val.testBit n <;> simp [hx, h1, h2, h3, zeroG_val]
    · subst h
      have h1 : decide (t < t) = false := decide_eq_false (Nat.lt_irrefl t)
      have h2 : decide (t < t + 1) = true := decide_eq_true (Nat.lt_succ_self t)
      have h3 : (2 ^ t).testBit t = true := by rw [Nat.testBit_two_pow]; exact decide_eq_true rfl
      cases hb : g.val.testBit t
      · simp [hx, h3, zeroG_val]
      · simp [hx, h1, h2, h3, zeroG_val]
    · have h1 : decide (t < n) = false := decide_eq_false (by omega)
      have h2 : decide (t < n + 1) = false := decide_eq_false (by omega)
      have h3 : (2 ^ n).testBit t = false := by rw [Nat.testBit_two_pow]; exact decide_eq_false (by omega)
      cases hb : g.val.testBit n <;> simp [hx, h1, h2, h3, zeroG_val]

/-- A word is the sum of the powers of `X` at its set bits. -/
theorem decompG (g : G) : g = rsum 64 (fun i => if g.val.testBit i then xPow i else zero) := by
  apply GF2_64.ext
  apply Nat.eq_of_testBit_eq
  intro t
  rw [testBit_rsum_bits g 64 t (Nat.le_refl _)]
  by_cases ht : t < 64
  · simp [ht]
  · have hpow : 2 ^ 64 ≤ 2 ^ t := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le g.isLt hpow)]
    simp [ht]

theorem trace_mul_bits (d g : G) :
    trace (mul d g) = rsum 64 (fun i => if g.val.testBit i then trace (mul d (xPow i)) else zero) := by
  conv => lhs; rw [decompG g]
  rw [← rsum_mul', trace_rsum]
  refine rsum_congr' 64 fun i _ => ?_
  by_cases hb : g.val.testBit i
  · simp only [hb, ↓reduceIte]
  · simp only [hb, Bool.false_eq_true, ↓reduceIte, mul_zero, trace_zero]

/-- The trace of `X^n` for `n < 127`: bit `n` of `tauMask`. -/
def tauMask : Nat := 0x6e00000000000000a000000000000000

def tauG (n : Nat) : G := if (tauMask >>> n) % 2 = 1 then one else zero

theorem xPow_succ_ok : ((List.range 63).all fun l => xPow (l + 1) == mul (xPow l) GF2_64.X) = true := by
  decide +kernel

theorem xPow_eq_npow : ∀ l : Nat, l < 64 → xPow l = npow GF2_64.X l
  | 0, _ => by decide
  | l + 1, hl => by
    have h := List.all_eq_true.mp xPow_succ_ok l (List.mem_range.mpr (by omega))
    rw [beq_iff_eq.mp h, xPow_eq_npow l (by omega), npow_succ']

/-! The trace table is evaluated on spread words (`Dsig.BinField.GF64Spread`): a `GF2_64`
product is one integer product and one reduction there, where `rmul` takes one kernel step per
bit of the multiplier. -/

section Spread

open Dsig.BinField.GF64 (spread spread_xor spread_zero testBit_spread mulP redS redS_mulP_spread)

theorem spread_inj {x y : Nat} (hx : x < 2 ^ 128) (hy : y < 2 ^ 128) (h : spread x = spread y) :
    x = y := by
  apply Nat.eq_of_testBit_eq
  intro m
  by_cases hm : m < 128
  · have hb := congrArg (Nat.testBit · (8 * m)) h
    have e1 : 8 * m % 8 = 0 := by omega
    have e2 : 8 * m / 8 = m := by omega
    simp only [testBit_spread, e1, e2, hm, decide_true, Bool.true_and] at hb
    exact hb
  · have hp : 2 ^ 128 ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx hp),
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hy hp)]

theorem spread_mul_val (x y : G) :
    redS (mulP (spread x.val) (spread y.val)) = spread (mul x y).val :=
  redS_mulP_spread x.isLt y.isLt

/-- `npow` on spread words. -/
def npowS (z : Nat) : Nat → Nat
  | 0 => 1
  | n + 1 => redS (mulP z (npowS z n))

theorem npowS_spread (g : G) : ∀ n, npowS (spread g.val) n = spread (npow g n).val
  | 0 => show (1 : Nat) = spread 1 by decide +kernel
  | n + 1 => by rw [npowS, npowS_spread g n, spread_mul_val]; rfl

/-- `traceGo` on spread words. -/
def traceGoS : Nat → Nat → Nat → Nat
  | 0, _, acc => acc
  | n + 1, cur, acc => traceGoS n (redS (mulP cur cur)) (Nat.xor acc cur)

theorem traceGoS_spread : ∀ (n : Nat) (cur acc : G),
    traceGoS n (spread cur.val) (spread acc.val) = spread (traceGo n cur acc).val
  | 0, _, _ => rfl
  | n + 1, cur, acc => by
    rw [traceGoS, spread_mul_val, show Nat.xor (spread acc.val) (spread cur.val) =
      spread (add acc cur).val from (spread_xor acc.val cur.val).symm, traceGoS_spread n]
    rfl

theorem tau_okS : ((List.range 127).all fun n =>
    traceGoS 64 (npowS 256 n) 0 == if (tauMask >>> n) % 2 = 1 then 1 else 0) = true := by
  decide +kernel

end Spread

theorem tau_ok : ((List.range 127).all fun n => trace (npow GF2_64.X n) == tauG n) = true := by
  refine List.all_eq_true.mpr fun n hn => beq_iff_eq.mpr ?_
  have h := beq_iff_eq.mp (List.all_eq_true.mp tau_okS n hn)
  have h2 : npowS 256 n = Dsig.BinField.GF64.spread (npow GF2_64.X n).val :=
    (congrArg (npowS · n) (by decide +kernel : (256 : Nat) = Dsig.BinField.GF64.spread GF2_64.X.val)).trans
      (npowS_spread GF2_64.X n)
  have h0 : (0 : Nat) = Dsig.BinField.GF64.spread (zero : G).val :=
    Dsig.BinField.GF64.spread_zero.symm
  have ht : (if (tauMask >>> n) % 2 = 1 then 1 else 0) = Dsig.BinField.GF64.spread (tauG n).val := by
    unfold tauG
    split
    · show (1 : Nat) = Dsig.BinField.GF64.spread 1
      decide +kernel
    · exact Dsig.BinField.GF64.spread_zero.symm
  rw [ht, h2, h0, traceGoS_spread] at h
  exact GF2_64.ext (spread_inj (Nat.lt_trans (traceGo 64 (npow GF2_64.X n) zero).isLt (by decide))
    (Nat.lt_trans (tauG n).isLt (by decide)) h)

theorem trace_xPow_mul (i l : Nat) (hi : i < 64) (hl : l < 64) :
    trace (mul (xPow i) (xPow l)) = tauG (i + l) := by
  rw [xPow_eq_npow i hi, xPow_eq_npow l hl, ← npow_add]
  exact beq_iff_eq.mp (List.all_eq_true.mp tau_ok (i + l) (List.mem_range.mpr (by omega)))

/-- The rows of the trace Gram matrix, read from the trace table. -/
def gramRowT (j : Nat) : Nat :=
  (List.range 64).foldl (fun acc k => if tauG (j + k) == one then acc ||| 2 ^ k else acc) 0

theorem foldl_congr_mem {α β : Type} (f g : β → α → β) :
    ∀ (l : List α) (b : β), (∀ x ∈ l, ∀ acc, f acc x = g acc x) → l.foldl f b = l.foldl g b
  | [], _, _ => rfl
  | x :: l, b, h => by
    simp only [List.foldl_cons]
    rw [h x List.mem_cons_self b]
    exact foldl_congr_mem f g l _ fun y hy acc => h y (List.mem_cons_of_mem _ hy) acc

theorem gramRow_eq (j : Nat) (hj : j < 64) : gramRow j = gramRowT j := by
  unfold gramRow gramRowT
  refine foldl_congr_mem _ _ _ _ fun k hk acc => ?_
  rw [trace_xPow_mul j k hj (List.mem_range.mp hk)]

/-! ### Gauss–Jordan with one pass over the rows

`gaussCol` builds each new row list as `(List.range 64).map fun r => … l.getD r 0 …`, which the
kernel evaluates by walking the list from its head for every row. `gaussColF` makes the same
lists in one pass (`mapIdxFrom`, `mapIdx2From`); `gaussCol_eq` says they agree on 64-row
states, so the kernel evaluates the elimination through `gaussColF`. -/

/-- `f r x` over the entries `x` of a list, `r` their position counted from `i`. -/
def mapIdxFrom (f : Nat → Nat → Nat) : Nat → List Nat → List Nat
  | _, [] => []
  | i, x :: l => f i x :: mapIdxFrom f (i + 1) l

/-- `f r x y` over the entries of two lists side by side. -/
def mapIdx2From (f : Nat → Nat → Nat → Nat) : Nat → List Nat → List Nat → List Nat
  | i, x :: l, y :: l' => f i x y :: mapIdx2From f (i + 1) l l'
  | _, _, _ => []

theorem length_mapIdxFrom (f : Nat → Nat → Nat) : ∀ (i : Nat) (l : List Nat),
    (mapIdxFrom f i l).length = l.length
  | _, [] => rfl
  | i, _ :: l => by simp [mapIdxFrom, length_mapIdxFrom f (i + 1) l]

theorem length_mapIdx2From (f : Nat → Nat → Nat → Nat) : ∀ (i : Nat) (l l' : List Nat),
    l.length = l'.length → (mapIdx2From f i l l').length = l.length
  | _, [], _, _ => by simp [mapIdx2From]
  | _, _ :: _, [], h => by simp at h
  | i, _ :: l, _ :: l', h => by
    simp only [mapIdx2From, List.length_cons] at h ⊢
    rw [length_mapIdx2From f (i + 1) l l' (by omega)]

theorem getElem_mapIdxFrom (f : Nat → Nat → Nat) : ∀ (i : Nat) (l : List Nat) (r : Nat)
    (h : r < (mapIdxFrom f i l).length), (mapIdxFrom f i l)[r] = f (i + r) (l.getD r 0)
  | _, [], _, h => by simp [mapIdxFrom] at h
  | i, x :: l, 0, _ => by simp [mapIdxFrom]
  | i, x :: l, r + 1, h => by
    simp only [mapIdxFrom, List.getElem_cons_succ, List.getD_cons_succ]
    rw [getElem_mapIdxFrom f (i + 1) l r]
    congr 1
    omega

theorem getElem_mapIdx2From (f : Nat → Nat → Nat → Nat) : ∀ (i : Nat) (l l' : List Nat) (r : Nat)
    (h : r < (mapIdx2From f i l l').length),
    (mapIdx2From f i l l')[r] = f (i + r) (l.getD r 0) (l'.getD r 0)
  | _, [], _, _, h => by simp [mapIdx2From] at h
  | _, _ :: _, [], _, h => by simp [mapIdx2From] at h
  | i, x :: l, y :: l', 0, _ => by simp [mapIdx2From]
  | i, x :: l, y :: l', r + 1, h => by
    simp only [mapIdx2From, List.getElem_cons_succ, List.getD_cons_succ]
    rw [getElem_mapIdx2From f (i + 1) l l' r]
    congr 1
    omega

theorem map_range_getD (f : Nat → Nat → Nat) (l : List Nat) (hl : l.length = 64) :
    ((List.range 64).map fun r => f r (l.getD r 0)) = mapIdxFrom f 0 l := by
  apply List.ext_getElem
  · simp [length_mapIdxFrom, hl]
  · intro r h1 h2
    rw [getElem_mapIdxFrom, List.getElem_map, List.getElem_range, Nat.zero_add]

theorem map_range_getD2 (f : Nat → Nat → Nat → Nat) (l l' : List Nat) (hl : l.length = 64)
    (hl' : l'.length = 64) :
    ((List.range 64).map fun r => f r (l.getD r 0) (l'.getD r 0)) = mapIdx2From f 0 l l' := by
  apply List.ext_getElem
  · simp [length_mapIdx2From f 0 l l' (by omega), hl]
  · intro r h1 h2
    rw [getElem_mapIdx2From, List.getElem_map, List.getElem_range, Nat.zero_add]

/-- Row `r` after exchanging rows `col` and `piv`. -/
def swRow (col piv : Nat) (l : List Nat) (r x : Nat) : Nat :=
  if r = col then l.getD piv 0 else if r = piv then l.getD col 0 else x

/-- Row `r` of the matrix after clearing column `col` with the pivot row `prow`. -/
def elimRow (col prow r m : Nat) : Nat := if r ≠ col ∧ m.testBit col then m ^^^ prow else m

/-- Row `r` of the inverse after the same step, `m` the matrix row before it. -/
def elimInv (col pinv r v m : Nat) : Nat := if r ≠ col ∧ m.testBit col then v ^^^ pinv else v

/-- `gaussCol` with its row lists made in one pass. -/
def gaussColF (st : List Nat × List Nat) (col : Nat) : List Nat × List Nat :=
  let (mat, inv) := st
  match (List.range' col (64 - col)).find? fun r => (mat.getD r 0).testBit col with
  | none => (mat, inv)
  | some piv =>
    let mat := mapIdxFrom (swRow col piv mat) 0 mat
    let inv := mapIdxFrom (swRow col piv inv) 0 inv
    (mapIdxFrom (elimRow col (mat.getD col 0)) 0 mat,
      mapIdx2From (elimInv col (inv.getD col 0)) 0 inv mat)

theorem sw_eq (col piv : Nat) (l : List Nat) (hl : l.length = 64) :
    ((List.range 64).map fun r =>
      if r = col then l.getD piv 0 else if r = piv then l.getD col 0 else l.getD r 0) =
    mapIdxFrom (swRow col piv l) 0 l :=
  map_range_getD (swRow col piv l) l hl

theorem elim_eq (col : Nat) (M : List Nat) (hM : M.length = 64) :
    ((List.range 64).map fun r =>
      if r ≠ col ∧ (M.getD r 0).testBit col then M.getD r 0 ^^^ M.getD col 0 else M.getD r 0) =
    mapIdxFrom (elimRow col (M.getD col 0)) 0 M :=
  map_range_getD (elimRow col (M.getD col 0)) M hM

theorem elimInv_eq (col : Nat) (I M : List Nat) (hI : I.length = 64) (hM : M.length = 64) :
    ((List.range 64).map fun r =>
      if r ≠ col ∧ (M.getD r 0).testBit col then I.getD r 0 ^^^ I.getD col 0 else I.getD r 0) =
    mapIdx2From (elimInv col (I.getD col 0)) 0 I M :=
  map_range_getD2 (elimInv col (I.getD col 0)) I M hI hM

theorem gaussCol_eq (mat inv : List Nat) (col : Nat) (h1 : mat.length = 64) (h2 : inv.length = 64) :
    gaussCol (mat, inv) col = gaussColF (mat, inv) col := by
  unfold gaussCol gaussColF
  dsimp only
  cases (List.range' col (64 - col)).find? fun r => (mat.getD r 0).testBit col with
  | none => rfl
  | some piv =>
    dsimp only
    have hm : (mapIdxFrom (swRow col piv mat) 0 mat).length = 64 := by rw [length_mapIdxFrom, h1]
    have hi : (mapIdxFrom (swRow col piv inv) 0 inv).length = 64 := by rw [length_mapIdxFrom, h2]
    simp only [sw_eq col piv mat h1, sw_eq col piv inv h2]
    simp only [elim_eq col _ hm, elimInv_eq col _ _ hi hm]

theorem gaussColF_length (mat inv : List Nat) (col : Nat) (h1 : mat.length = 64) (h2 : inv.length = 64) :
    (gaussColF (mat, inv) col).1.length = 64 ∧ (gaussColF (mat, inv) col).2.length = 64 := by
  unfold gaussColF
  dsimp only
  cases (List.range' col (64 - col)).find? fun r => (mat.getD r 0).testBit col with
  | none => exact ⟨h1, h2⟩
  | some piv =>
    dsimp only
    refine ⟨?_, ?_⟩
    · rw [length_mapIdxFrom, length_mapIdxFrom, h1]
    · rw [length_mapIdx2From _ _ _ _ (by rw [length_mapIdxFrom, length_mapIdxFrom, h1, h2]),
        length_mapIdxFrom, h2]

theorem foldl_gaussCol_eq : ∀ (cols : List Nat) (mat inv : List Nat),
    mat.length = 64 → inv.length = 64 → cols.foldl gaussCol (mat, inv) = cols.foldl gaussColF (mat, inv)
  | [], _, _, _, _ => rfl
  | c :: cols, mat, inv, h1, h2 => by
    rw [List.foldl_cons, List.foldl_cons, gaussCol_eq mat inv c h1 h2]
    obtain ⟨l1, l2⟩ := gaussColF_length mat inv c h1 h2
    exact foldl_gaussCol_eq cols _ _ l1 l2

-- Evaluate the elimination in blocks. Quotation supplies intermediate
-- *data* only. Each equality, including the first block from gramRowT,
-- is checked by the kernel, so a wrong intermediate row fails the proof.
private abbrev MatrixPair := List Nat × List Nat
private def startRows : MatrixPair :=
  ((List.range 64).map gramRowT, (List.range 64).map (2 ^ ·))

private def rowsAfter (n : Nat) : MatrixPair :=
  (List.range n).foldl gaussColF startRows

private def rows16 : MatrixPair := by_elab return Lean.toExpr (rowsAfter 16)
private def rows32 : MatrixPair := by_elab return Lean.toExpr (rowsAfter 32)
private def rows48 : MatrixPair := by_elab return Lean.toExpr (rowsAfter 48)

private theorem rowsAfter_add (n : Nat) :
    rowsAfter (n + 16) = (List.range' n 16).foldl gaussColF (rowsAfter n) := by
  unfold rowsAfter
  rw [List.range_eq_range', ← List.range'_append_1, List.foldl_append,
    Nat.zero_add, List.range_eq_range']

private theorem rows16_eq : rowsAfter 16 = rows16 := by decide +kernel
private theorem rows32_eq : rowsAfter 32 = rows32 := by
  rw [rowsAfter_add 16, rows16_eq]
  decide +kernel
private theorem rows48_eq : rowsAfter 48 = rows48 := by
  rw [rowsAfter_add 32, rows32_eq]
  decide +kernel

theorem dualBasisGJF_eq :
    ((List.range 64).foldl gaussColF ((List.range 64).map gramRowT, (List.range 64).map (2 ^ ·))).2 =
      dualLit := by
  change (rowsAfter 64).2 = dualLit
  rw [rowsAfter_add 48, rows48_eq]
  decide +kernel

/-- The Gauss–Jordan inverse of the trace Gram matrix (`dualBasisGJ`, the Rust's
`gf64::dual_basis`) is the verifier's `dualBasis`, `dualLit`. -/
theorem dualBasisGJ_eq : dualBasisGJ = dualBasis := by
  have hrows : (List.range 64).map gramRow = (List.range 64).map gramRowT :=
    List.map_congr_left fun j hj => gramRow_eq j (List.mem_range.mp hj)
  unfold dualBasisGJ
  dsimp only
  rw [hrows, foldl_gaussCol_eq (List.range 64) ((List.range 64).map gramRowT)
    ((List.range 64).map (2 ^ ·)) (by simp) (by simp), dualBasisGJF_eq]
  rfl

theorem dualBasis_eq : dualBasis = dualLit.map GF2_64.ofNat := rfl

/-! ### `dual_ok` as parities

The sum in `dual_ok` is the parity of the bits that `d_j` shares with `tauMask >>> i`
(`rsum_tauG`). `par n x` is the parity of bits `0 .. n-1` of `x`, and `fold64` computes it for
`n = 64` with six shifts and `xor`s (`par_fold64`), so the kernel checks the `4096` entries with
integer operations. -/

/-- The parity of bits `0 .. n-1` of `x`. -/
def par : Nat → Nat → Bool
  | 0, _ => false
  | n + 1, x => par n x ^^ x.testBit n

theorem par_xor (x y : Nat) : ∀ n, par n (x ^^^ y) = (par n x ^^ par n y)
  | 0 => rfl
  | n + 1 => by
    simp only [par, par_xor x y n, Nat.testBit_xor]
    cases par n x <;> cases par n y <;> cases x.testBit n <;> cases y.testBit n <;> rfl

theorem par_shiftRight (x k : Nat) : ∀ n, par n (x >>> k) = (par (k + n) x ^^ par k x)
  | 0 => by simp [par]
  | n + 1 => by
    rw [par, par_shiftRight x k n, Nat.testBit_shiftRight, show k + (n + 1) = (k + n) + 1 by omega, par]
    cases par (k + n) x <;> cases par k x <;> cases x.testBit (k + n) <;> rfl

theorem par_fold (x k : Nat) : par k (x ^^^ (x >>> k)) = par (2 * k) x := by
  rw [par_xor, par_shiftRight, show k + k = 2 * k by omega]
  cases par k x <;> cases par (2 * k) x <;> rfl

/-- `par 64` by folding halves: bit `0` of the result. -/
def fold64 (x : Nat) : Nat :=
  let x := x ^^^ (x >>> 32)
  let x := x ^^^ (x >>> 16)
  let x := x ^^^ (x >>> 8)
  let x := x ^^^ (x >>> 4)
  let x := x ^^^ (x >>> 2)
  x ^^^ (x >>> 1)

theorem par_fold64 (x : Nat) : par 64 x = (fold64 x).testBit 0 := by
  have h1 : (fold64 x).testBit 0 = par 1 (fold64 x) := by simp [par]
  rw [h1]
  unfold fold64
  simp only []
  rw [par_fold, par_fold, par_fold, par_fold, par_fold, par_fold]

theorem tauG_eq (i l : Nat) : tauG (i + l) = if (tauMask >>> i).testBit l then one else zero := by
  unfold tauG
  rw [Nat.testBit_shiftRight, Nat.testBit_eq_decide_div_mod_eq, ← Nat.shiftRight_eq_div_pow]
  by_cases h : (tauMask >>> (i + l)) % 2 = 1 <;> simp [h]

theorem add_ite_one (a b : Bool) :
    add (if a then (one : G) else zero) (if b then one else zero) = if (a ^^ b) then one else zero := by
  cases a <;> cases b <;> decide

theorem rsum_tauG (d i : Nat) : ∀ n,
    rsum n (fun l => if d.testBit l then tauG (i + l) else zero) =
      if par n (d &&& (tauMask >>> i)) then one else zero
  | 0 => rfl
  | n + 1 => by
    rw [rsum, rsum_tauG d i n, par, Nat.testBit_and, tauG_eq]
    have e : (if d.testBit n = true then (if (tauMask >>> i).testBit n = true then (one : G) else zero)
        else zero) = if (d.testBit n && (tauMask >>> i).testBit n) then one else zero := by
      cases d.testBit n <;> cases (tauMask >>> i).testBit n <;> rfl
    rw [e, add_ite_one]

theorem dual_okN : ((List.range 64).all fun j => (List.range 64).all fun i =>
    (fold64 ((GF2_64.ofNat (dualLit.getD j 0)).val &&& (tauMask >>> i))).testBit 0 == decide (i = j)) =
    true := by
  decide +kernel

theorem dual_ok : ((List.range 64).all fun j => (List.range 64).all fun i =>
    rsum 64 (fun l => if (GF2_64.ofNat (dualLit.getD j 0)).val.testBit l then tauG (i + l) else zero) ==
      if i = j then one else zero) = true := by
  refine List.all_eq_true.mpr fun j hj => List.all_eq_true.mpr fun i hi => ?_
  have h := beq_iff_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp dual_okN j hj) i hi)
  rw [rsum_tauG, par_fold64, h]
  by_cases hij : i = j <;> simp [hij]

/-- **The trace-dual basis.** `Tr(d_j X^i) = δ_ij` for the verifier's `dualBasis`. -/
theorem trace_dual_xPow (j i : Nat) (hj : j < 64) (hi : i < 64) :
    trace (mul (dualBasis.getD j zero) (xPow i)) = if i = j then one else zero := by
  rw [mul_comm, trace_mul_bits]
  have hd : dualBasis.getD j zero = GF2_64.ofNat (dualLit.getD j 0) := by
    rw [dualBasis_eq, List.getD_eq_getElem?_getD, List.getElem?_map, List.getD_eq_getElem?_getD]
    have hl : j < dualLit.length := by unfold dualLit; simp; omega
    rw [List.getElem?_eq_getElem hl]; rfl
  rw [hd]
  have h := beq_iff_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp dual_ok j (List.mem_range.mpr hj)) i
    (List.mem_range.mpr hi))
  rw [← h]
  refine rsum_congr' 64 fun l hl => ?_
  by_cases hb : (GF2_64.ofNat (dualLit.getD j 0)).val.testBit l
  · simp only [hb, ↓reduceIte]; exact trace_xPow_mul i l hi hl
  · simp only [hb, Bool.false_eq_true, ↓reduceIte]

/-- Bit `j` of a word is `Tr(d_j g)`. -/
theorem trace_dual_mul (j : Nat) (hj : j < 64) (g : G) :
    trace (mul (dualBasis.getD j zero) g) = ind (g.val.testBit j) := by
  rw [trace_mul_bits]
  rw [rsum_congr' (g := fun i => if i = j then (if g.val.testBit j then (one : G) else zero) else zero) 64
    (fun i hi => by
      rw [trace_dual_xPow j i hj hi]
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij])]
  rw [rsum_single _ j (fun i hij => by simp [hij]) 64]
  simp only [hj, ↓reduceIte]
  cases g.val.testBit j <;> rfl


/-! ### `E` over `GF(2^64)`: the limbs, the relative trace and `dualY0` -/

/-- `Y^u`. -/
def Yp (u : Nat) : E := npow BinExt320.Y u

theorem Yp_val : (Yp 0).1 = [one, zero, zero, zero, zero] ∧ (Yp 1).1 = [zero, one, zero, zero, zero] ∧
    (Yp 2).1 = [zero, zero, one, zero, zero] ∧ (Yp 3).1 = [zero, zero, zero, one, zero] ∧
    (Yp 4).1 = [zero, zero, zero, zero, one] := by decide +kernel

/-- An element is the sum of its limbs times the powers of `Y`. -/
theorem decompE (x : E) : x = rsum 5 (fun u => mul (ofLimb0 (limb x u)) (Yp u)) := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := Yp_val
  apply K.ext
  obtain ⟨l, hl⟩ := x
  match l, hl with
  | [a0, a1, a2, a3, a4], _ =>
    simp only [rsum, K.add_val, ofLimb0_mul_left, h0, h1, h2, h3, h4, limb, K.zero_val,
      List.map_cons, List.map_nil, List.getD_cons_zero, List.getD_cons_succ, padd, mul_one, mul_zero,
      add_zero, zero_add]

theorem mulY_eq (a : E) : mulY a = mul BinExt320.Y a := by
  rw [show BinExt320.Y = K.X mExt from rfl, K.X_mul]
  apply K.ext
  obtain ⟨l, hl⟩ := a
  match l, hl with
  | [a0, a1, a2, a3, a4], _ =>
    show [a4, a0, add a1 a4, a2, a3] = mulXmod extLow [a0, a1, a2, a3, a4]
    simp only [mulXmod, extLow, List.dropLast, List.getLastD, List.getLast?, psmul, padd, mul_one,
      mul_zero, zero_add, add_zero]
    rfl

theorem iterList_getD (a : E) : ∀ (n d : Nat), d < n → (iterList mulY n a).getD d zero = mul (Yp d) a
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, 0, _ => by show a = mul one a; rw [one_mul]
  | n + 1, d + 1, h => by
    show (iterList mulY n (mulY a)).getD d zero = _
    rw [iterList_getD (mulY a) n d (by omega), mulY_eq]
    show _ = mul (mul BinExt320.Y (npow BinExt320.Y d)) a
    unfold Yp
    field_alg

/-- The trace of `E` over `GF(2^64)`: `Σ_{b < 5} z^(2^(64 b))`. -/
def Trel (z : E) : E := rsum 5 fun b => sqIter z (64 * b)

theorem Trel_rsum (F : Nat → E) (n : Nat) : Trel (rsum n F) = rsum n fun i => Trel (F i) := by
  unfold Trel
  rw [rsum_congr' (f := fun b => sqIter (rsum n F) (64 * b))
      (g := fun b => rsum n fun i => sqIter (F i) (64 * b)) 5 (fun b _ => frob_rsum addE_self _ F n),
    rsum_comm]

theorem frobG_64 (g : G) (q : Nat) : sqIter g (64 * q) = g := by
  have h := frob_period g 64 (fermatG g) q 0
  rwa [Nat.add_zero] at h

theorem Trel_smul (g : G) (w : E) : Trel (mul (ofLimb0 g) w) = mul (ofLimb0 g) (Trel w) := by
  unfold Trel
  rw [← rsum_mul']
  exact rsum_congr' 5 fun b _ => by rw [frob_mul, frob_ofLimb0, frobG_64]

/-- The element of `F_32 = F_2[Y]/(Y^5 + Y^2 + 1)` with bit mask `m`. -/
def F32e (m : Nat) : E := rsum 5 fun d => if m.testBit d then Yp d else zero

/-- The trace-dual basis of `{1, Y, …, Y^4}` that `dualY0` names. -/
def dY (v : Nat) : E := F32e (dualY0.getD v 0)

/-! ### `E` on spread words

`dY_ok` and `dYFrob_ok` are products and squares in `E`, each `25` (or `15`) `GF2_64` products
that the kernel evaluates one bit at a time. On the spread coefficient words of
`Dsig.Spine.IntMulOrder` (`enc`, `mulN`, `sqN`) a coefficient product is one integer product.
`enc` is injective and carries `mul`, `sqIter`, `add` and `rsum` to `mulN`, `sqIterN`, `xorL`
and `rsumN`; `enc (F32e m)` is `encF32 m`, the bits of `m`. -/

section ESpread

open Dsig.BinField.GF64 (spread)
open Dsig.Spine.IntMulOrder (enc mulN sqN mulN_enc sqN_enc mul_eq_mulK mul_self_eq_sqK
  spread_add_val nat_xor)

/-- Coefficientwise `xor` of spread words. -/
def xorL (a b : List Nat) : List Nat := List.zipWith Nat.xor a b

/-- `sqIter` on spread words. -/
def sqIterN (l : List Nat) : Nat → List Nat
  | 0 => l
  | k + 1 => sqIterN (sqN l) k

/-- `rsum` on spread words. -/
def rsumN (g : Nat → List Nat) : Nat → List Nat
  | 0 => [0, 0, 0, 0, 0]
  | n + 1 => xorL (rsumN g n) (g n)

/-- `1` if bit `d` of `m` is set. -/
def bitN (m d : Nat) : Nat := if m.testBit d then 1 else 0

/-- The spread words of `F32e m`. -/
def encF32 (m : Nat) : List Nat := [bitN m 0, bitN m 1, bitN m 2, bitN m 3, bitN m 4]

/-- The spread words of `Yp u`. -/
def encYp (u : Nat) : List Nat := encF32 (2 ^ u)

/-- The spread words of `dY v`. -/
abbrev encDY (v : Nat) : List Nat := encF32 (dualY0.getD v 0)

theorem map_inj_of_inj {α β : Type} {f : α → β} (hf : Function.Injective f) :
    ∀ {l l' : List α}, l.map f = l'.map f → l = l'
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | _ :: _, _ :: _, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    rw [hf h.1, map_inj_of_inj hf h.2]

theorem enc_inj {a b : E} (h : enc a = enc b) : a = b := by
  apply K.ext
  have hinj : Function.Injective fun c : GF2_64 => spread c.val := fun x y hxy =>
    GF2_64.ext (spread_inj (Nat.lt_trans x.isLt (by decide)) (Nat.lt_trans y.isLt (by decide)) hxy)
  exact map_inj_of_inj hinj h

theorem enc_mul (a b : E) : enc (mul a b) = mulN (enc a) (enc b) := by
  rw [mul_eq_mulK, mulN_enc]

theorem enc_sqIter (a : E) : ∀ k, enc (sqIter a k) = sqIterN (enc a) k
  | 0 => rfl
  | k + 1 => by
    show enc (sqIter (mul a a) k) = sqIterN (sqN (enc a)) k
    rw [enc_sqIter (mul a a) k, mul_self_eq_sqK, sqN_enc]

theorem enc_add (a b : E) : enc (add a b) = xorL (enc a) (enc b) := by
  obtain ⟨l, hl⟩ := a
  obtain ⟨l', hl'⟩ := b
  show (padd l l').map (fun c => spread c.val) =
    xorL (l.map fun c => spread c.val) (l'.map fun c => spread c.val)
  match l, hl, l', hl' with
  | [a0, a1, a2, a3, a4], _, [b0, b1, b2, b3, b4], _ =>
    simp only [padd, List.map, xorL, List.zipWith, spread_add_val, nat_xor]

theorem enc_zero : enc (zero : E) = [0, 0, 0, 0, 0] := by decide +kernel

theorem enc_one : enc (one : E) = [1, 0, 0, 0, 0] := by decide +kernel

theorem enc_rsum (f : Nat → E) : ∀ n, enc (rsum n f) = rsumN (fun i => enc (f i)) n
  | 0 => enc_zero
  | n + 1 => by
    show enc (add (rsum n f) (f n)) = xorL (rsumN (fun i => enc (f i)) n) (enc (f n))
    rw [enc_add, enc_rsum f n]

theorem enc_Yp : ∀ u, u < 5 → enc (Yp u) = encYp u := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := Yp_val
  intro u hu
  have e : ∀ x : E, ∀ l, x.1 = l → enc x = l.map fun c => spread c.val := fun x l hx => by
    rw [← hx]; rfl
  match u, hu with
  | 0, _ => rw [e _ _ h0]; decide +kernel
  | 1, _ => rw [e _ _ h1]; decide +kernel
  | 2, _ => rw [e _ _ h2]; decide +kernel
  | 3, _ => rw [e _ _ h3]; decide +kernel
  | 4, _ => rw [e _ _ h4]; decide +kernel
  | _ + 5, h => exact absurd h (by omega)

theorem enc_F32e (m : Nat) : enc (F32e m) = encF32 m := by
  have e : ∀ d, d < 5 → enc (if m.testBit d then Yp d else zero) =
      if m.testBit d then encYp d else [0, 0, 0, 0, 0] := fun d hd => by
    split
    · exact enc_Yp d hd
    · exact enc_zero
  unfold F32e
  rw [enc_rsum]
  simp only [rsumN]
  rw [e 0 (by decide), e 1 (by decide), e 2 (by decide), e 3 (by decide), e 4 (by decide)]
  unfold encF32 bitN
  cases m.testBit 0 <;> cases m.testBit 1 <;> cases m.testBit 2 <;> cases m.testBit 3 <;>
    cases m.testBit 4 <;> rfl

theorem dY_okN : ((List.range 5).all fun v => (List.range 5).all fun u =>
    (sqIterN (mulN (encDY v) (encYp u)) 5 == mulN (encDY v) (encYp u)) &&
    (rsumN (fun b => sqIterN (mulN (encDY v) (encYp u)) ((64 * b) % 5)) 5 ==
      if u = v then [1, 0, 0, 0, 0] else [0, 0, 0, 0, 0])) = true := by
  decide +kernel

theorem dYFrob_okN : ((List.range 5).all fun v => (sqIterN (encDY v) 5 == encDY v) &&
    (List.range 5).all fun b => sqIterN (encDY v) b == encF32 ((dualYFrob b).getD v 0)) = true := by
  decide +kernel

end ESpread

theorem dY_ok : ((List.range 5).all fun v => (List.range 5).all fun u =>
    (sqIter (mul (dY v) (Yp u)) 5 == mul (dY v) (Yp u)) &&
    ((rsum 5 fun b => sqIter (mul (dY v) (Yp u)) ((64 * b) % 5)) == if u = v then one else zero)) = true := by
  refine List.all_eq_true.mpr fun v hv => List.all_eq_true.mpr fun u hu => ?_
  have h := List.all_eq_true.mp (List.all_eq_true.mp dY_okN v hv) u hu
  simp only [Bool.and_eq_true, beq_iff_eq] at h ⊢
  have eM : Dsig.Spine.IntMulOrder.enc (mul (dY v) (Yp u)) = Dsig.Spine.IntMulOrder.mulN (encDY v) (encYp u) := by
    rw [enc_mul, show dY v = F32e (dualY0.getD v 0) from rfl, enc_F32e,
      enc_Yp u (List.mem_range.mp hu)]
  refine ⟨enc_inj ?_, enc_inj ?_⟩
  · rw [enc_sqIter, eM, h.1]
  · rw [enc_rsum]
    have hf : (fun b => Dsig.Spine.IntMulOrder.enc (sqIter (mul (dY v) (Yp u)) ((64 * b) % 5))) =
        fun b => sqIterN (Dsig.Spine.IntMulOrder.mulN (encDY v) (encYp u)) ((64 * b) % 5) :=
      funext fun b => by rw [enc_sqIter, eM]
    rw [hf, h.2]
    by_cases huv : u = v
    · simp only [huv, ↓reduceIte, enc_one]
    · simp only [huv, ↓reduceIte, enc_zero]

theorem Trel_dY_Yp (v u : Nat) (hv : v < 5) (hu : u < 5) :
    Trel (mul (dY v) (Yp u)) = if u = v then one else zero := by
  have h := List.all_eq_true.mp (List.all_eq_true.mp dY_ok v (List.mem_range.mpr hv)) u
    (List.mem_range.mpr hu)
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  rw [← h.2]
  unfold Trel
  exact rsum_congr' 5 fun b _ => frob_mod _ 5 h.1 (64 * b)

/-- Limb `v` of `x` is `Trel(dY_v x)`. -/
theorem limb_eq_Trel (x : E) (v : Nat) (hv : v < 5) : ofLimb0 (limb x v) = Trel (mul (dY v) x) := by
  conv => rhs; rw [decompE x]
  rw [← rsum_mul', Trel_rsum,
    rsum_congr' (g := fun u => if u = v then ofLimb0 (limb x v) else zero) 5 (fun u hu => by
      rw [show mul (dY v) (mul (ofLimb0 (limb x u)) (Yp u)) =
          mul (ofLimb0 (limb x u)) (mul (dY v) (Yp u)) by field_alg, Trel_smul, Trel_dY_Yp v u hv hu]
      by_cases huv : u = v
      · subst huv; simp only [↓reduceIte, mul_one]
      · simp only [huv, ↓reduceIte, mul_zero]),
    rsum_single _ v (fun u huv => by simp only [huv, ↓reduceIte]) 5]
  simp only [hv, ↓reduceIte]

/-- The absolute trace of `E`. -/
def Tabs (z : E) : E := rsum 320 fun i => sqIter z i

theorem Tabs_eq (z : E) : Tabs z = rsum 64 fun a => sqIter (Trel z) a := by
  unfold Tabs Trel
  rw [show (320 : Nat) = 64 * 5 from rfl, rsum_blocks,
    rsum_congr' (g := fun q => rsum 64 fun r => sqIter (sqIter z (64 * q)) r) 5
      (fun q _ => rsum_congr' 64 fun r _ => (BinExt320.sqIter_add z (64 * q) r).symm),
    rsum_comm]
  exact rsum_congr' 64 fun r _ => (frob_rsum addE_self r _ 5).symm

/-- `ofLimb0 d_{k mod 64} · dY_{k / 64}`: the element whose trace against `x` is bit `k` of `x`. -/
def dvec (k : Nat) : E := mul (ofLimb0 (dualBasis.getD (k % 64) zero)) (dY (k / 64))

theorem extBit_eq (x : E) (k : Nat) : extBit x k = (limb x (k / 64)).val.testBit (k % 64) := by
  unfold extBit limb
  rw [GF64.coeff_eq_getD]

/-- **Bit `k` of `x` is `Tr(dvec_k x)`.** -/
theorem ind_extBit (x : E) (k : Nat) (hk : k < 320) : ind (extBit x k) = Tabs (mul (dvec k) x) := by
  have hj : k % 64 < 64 := Nat.mod_lt _ (by decide)
  have hv : k / 64 < 5 := by omega
  rw [extBit_eq, ← ofLimb0_ind, ← trace_dual_mul _ hj, trace_eq, ofLimb0_rsum, Tabs_eq]
  refine rsum_congr' 64 fun a _ => ?_
  rw [← frob_ofLimb0, ofLimb0_mul, limb_eq_Trel x _ hv, ← Trel_smul, dvec, mul_assoc]

/-- The Frobenius coefficients `c_i = Σ_k α^k dvec_k^(2^i)`. -/
def cAt (α : E) (i : Nat) : E := rsum 320 fun k => mul (npow α k) (sqIter (dvec k) i)

/-- **The Frobenius linearisation of `φ_α`**: `φ_α(x) = Σ_{i < 320} c_i x^(2^i)`. -/
theorem phi_extBit (x α : E) :
    phi 320 (fun k => extBit x k) α = rsum 320 fun i => mul (cAt α i) (sqIter x i) := by
  unfold phi
  rw [evalCoeffs_cl,
    rsum_congr' (g := fun k => rsum 320 fun i => mul (npow α k) (mul (sqIter (dvec k) i) (sqIter x i))) 320
      (fun k hk => by
        rw [ind_extBit x k hk, Tabs, mul_comm, ← rsum_mul']
        exact rsum_congr' 320 fun i _ => by rw [frob_mul]),
    rsum_comm]
  refine rsum_congr' 320 fun i _ => ?_
  unfold cAt
  rw [mul_comm, ← rsum_mul']
  exact rsum_congr' 320 fun k _ => by field_alg

/-! ### `frobCoeffs` computes the `c_i` -/

def sT (α : E) (a : Nat) : E := rsum 64 fun u => mul (ofLimb0 (sqIter (dualBasis.getD u zero) a)) (npow α u)

def tT (α : E) (b : Nat) : E := rsum 5 fun v => mul (F32e ((dualYFrob b).getD v 0)) (npow α (64 * v))

theorem dYFrob_ok : ((List.range 5).all fun v => (sqIter (dY v) 5 == dY v) &&
    (List.range 5).all fun b => sqIter (dY v) b == F32e ((dualYFrob b).getD v 0)) = true := by
  refine List.all_eq_true.mpr fun v hv => ?_
  have h := List.all_eq_true.mp dYFrob_okN v hv
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h ⊢
  have eD : Dsig.Spine.IntMulOrder.enc (dY v) = encDY v := enc_F32e _
  refine ⟨enc_inj ?_, fun b hb => enc_inj ?_⟩
  · rw [enc_sqIter, eD, h.1]
  · rw [enc_sqIter, eD, enc_F32e]
    exact h.2 b hb

theorem frob_dvec (k i : Nat) (hk : k < 320) :
    sqIter (dvec k) i = mul (ofLimb0 (sqIter (dualBasis.getD (k % 64) zero) (i % 64)))
      (F32e ((dualYFrob (i % 5)).getD (k / 64) 0)) := by
  have hv : k / 64 < 5 := by omega
  have h := List.all_eq_true.mp dYFrob_ok (k / 64) (List.mem_range.mpr hv)
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  rw [dvec, frob_mul, frob_ofLimb0, frob_mod _ 64 (fermatG _) i, frob_mod _ 5 h.1 i,
    beq_iff_eq.mp (List.all_eq_true.mp h.2 (i % 5) (List.mem_range.mpr (Nat.mod_lt _ (by decide))))]

theorem rsum_mul_rsum (A B : Nat → E) (n m : Nat) :
    mul (rsum n A) (rsum m B) = rsum n fun q => rsum m fun r => mul (A q) (B r) := by
  rw [mul_comm, ← rsum_mul']
  exact rsum_congr' n fun q _ => by rw [mul_comm, ← rsum_mul']

theorem cAt_eq (α : E) (i : Nat) : cAt α i = mul (tT α (i % 5)) (sT α (i % 64)) := by
  unfold cAt tT sT
  rw [show (320 : Nat) = 64 * 5 from rfl, rsum_blocks, rsum_mul_rsum]
  refine rsum_congr' 5 fun q hq => rsum_congr' 64 fun r hr => ?_
  rw [frob_dvec _ _ (by omega), show (64 * q + r) % 64 = r by omega, show (64 * q + r) / 64 = q by omega,
    npow_add]
  field_alg

theorem esum_foldl : ∀ (L : List E) (acc : E), L.foldl add acc = add acc (esum L)
  | [], acc => (add_zero acc).symm
  | a :: L, acc => by
    show L.foldl add (add acc a) = add acc (L.foldl add (add zero a))
    rw [esum_foldl L (add acc a), esum_foldl L (add zero a)]
    field_alg

theorem esum_append (L M : List E) : esum (L ++ M) = add (esum L) (esum M) := by
  unfold esum
  rw [List.foldl_append, esum_foldl]
  rfl

theorem esum_single (a : E) : esum [a] = a := by
  show add zero a = a; rw [zero_add]

theorem esum_map_range (f : Nat → E) : ∀ n : Nat, esum ((List.range n).map f) = rsum n f
  | 0 => rfl
  | n + 1 => by
    rw [List.range_succ, List.map_append, esum_append, esum_map_range f n]
    simp only [List.map_cons, List.map_nil, esum_single]
    rfl

theorem esum_flatMap_range (g : Nat → List E) :
    ∀ n : Nat, esum ((List.range n).flatMap g) = rsum n fun v => esum (g v)
  | 0 => rfl
  | n + 1 => by
    rw [List.range_succ, List.flatMap_append, esum_append, esum_flatMap_range g n]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rfl

theorem esum_filterMap_range (p : Nat → Bool) (h : Nat → E) : ∀ n : Nat,
    esum ((List.range n).filterMap fun d => if p d then some (h d) else none) =
      rsum n fun d => if p d then h d else zero
  | 0 => rfl
  | n + 1 => by
    rw [List.range_succ, List.filterMap_append, esum_append, esum_filterMap_range p h n]
    show _ = add _ (if p n then h n else zero)
    congr 1
    cases hp : p n
    · simp only [List.filterMap_cons, List.filterMap_nil, hp, Bool.false_eq_true, ↓reduceIte]; rfl
    · simp only [List.filterMap_cons, List.filterMap_nil, hp, ↓reduceIte, esum_single]

theorem powList_getD (a : E) : ∀ (n u : Nat) (cur : E), u < n →
    (powList n cur a).getD u zero = mul cur (npow a u)
  | 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, 0, cur, _ => by show cur = mul cur one; rw [mul_one]
  | n + 1, u + 1, cur, h => by
    show (powList n (mul cur a) a).getD u zero = _
    rw [powList_getD a n u (mul cur a) (by omega)]
    show _ = mul cur (mul a (npow a u))
    field_alg

theorem toArray_getD {β : Type} (l : List β) (u : Nat) (d : β) : l.toArray.getD u d = l.getD u d := by
  simp [Array.getD, List.getD_eq_getElem?_getD]
  split <;> simp_all

theorem pows_getD (α : E) (u : Nat) (hu : u < 320) : (powersAlpha α).getD u zero = npow α u := by
  unfold powersAlpha
  rw [toArray_getD, powList_getD α 320 u one hu, one_mul]

theorem sqIterG_eq : ∀ (n : Nat) (a : G), sqIterG n a = sqIter a n
  | 0, _ => rfl
  | n + 1, a => sqIterG_eq n (mul a a)

theorem getD_map_range {β : Type} (f : Nat → β) (n i : Nat) (d : β) (hi : i < n) :
    ((List.range n).map f).getD i d = f i := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi, Option.map_some,
    Option.getD_some]

theorem toArray_map_getD (l : List Nat) (f : Nat → E) (i : Nat) :
    (l.toArray.map f).getD i zero = (l.map f).getD i zero := by
  simp [List.getD_eq_getElem?_getD]

/-- `frobCoeffs`'s `s_tab`. -/
def sTabOf (pows : Array E) : List E :=
  (List.range 64).map fun a =>
    esum ((List.range 64).map fun u => mulG (pows.getD u zero) (sqIterG a (dualBasis.getD u zero)))

/-- `frobCoeffs`'s `t_tab`. -/
def tTabOf (pows : Array E) : List E :=
  (List.range 5).map fun b =>
    esum ((List.range 5).flatMap fun v => (List.range 5).filterMap fun d =>
      if ((dualYFrob b).getD v 0).testBit d then
        some ((((List.range 5).map fun v => iterList mulY 5 (pows.getD (64 * v) zero)).getD v []).getD d zero)
      else none)

theorem frobCoeffs_eq (pows : Array E) :
    frobCoeffs pows = (List.range 320).toArray.map fun i =>
      mul ((tTabOf pows).getD (i % 5) zero) ((sTabOf pows).getD (i % 64) zero) := rfl

theorem mul_congr {a b c d : E} (h1 : a = c) (h2 : b = d) : mul a b = mul c d := by rw [h1, h2]

/-- **`frobCoeffs` is the table of the `c_i`.** -/
theorem frobCoeffs_getD (α : E) (i : Nat) (hi : i < 320) :
    (frobCoeffs (powersAlpha α)).getD i zero = cAt α i := by
  rw [cAt_eq, frobCoeffs_eq, toArray_map_getD, getD_map_range _ _ _ _ hi]
  unfold tTabOf sTabOf
  rw [getD_map_range _ _ _ _ (Nat.mod_lt _ (by decide)), getD_map_range _ _ _ _ (Nat.mod_lt _ (by decide)),
    esum_flatMap_range, esum_map_range]
  refine mul_congr ?_ ?_
  · unfold tT
    refine rsum_congr' 5 fun v hv => ?_
    rw [esum_filterMap_range, getD_map_range _ _ _ _ hv, F32e, mul_comm, ← rsum_mul']
    refine rsum_congr' 5 fun d hd => ?_
    rw [iterList_getD _ 5 d hd, pows_getD α _ (by omega)]
    by_cases hb : ((dualYFrob (i % 5)).getD v 0).testBit d
    · simp only [hb, ↓reduceIte]; exact mul_comm _ _
    · simp only [hb, Bool.false_eq_true, ↓reduceIte, mul_zero]
  · unfold sT
    refine rsum_congr' 64 fun u hu => ?_
    rw [pows_getD α u (by omega), mulG_eq, sqIterG_eq]

/-! ### `frobEval` and the assembly -/

/-- `Π_t (o_t + z_t)` over the common length. -/
def prodT : List E → List E → E
  | o :: os, z :: zs => mul (add o z) (prodT os zs)
  | _, _ => one

theorem foldl_prodT (f : E → E × E → E) (hf : ∀ p o z, f p (o, z) = mul p (add o z)) :
    ∀ (os zs : List E) (w : E), (os.zip zs).foldl f w = mul w (prodT os zs)
  | o :: os, z :: zs, w => by
    rw [List.zip_cons_cons, List.foldl_cons, hf, foldl_prodT f hf os zs]
    show _ = mul w (mul (add o z) (prodT os zs))
    field_alg
  | [], _, w => by show w = mul w one; rw [mul_one]
  | _ :: _, [], w => by show w = mul w one; rw [mul_one]

theorem frobProds_eq (o : List E) : ∀ (n : Nat) (w : E) (z : List E),
    frobProds o n w z = (List.range n).map fun i => mul (sqIter w i) (prodT o (z.map (sqIter · i)))
  | 0, _, _ => rfl
  | n + 1, w, z => by
    rw [List.range_succ_eq_map, List.map_cons, List.map_map]
    show (o.zip z).foldl _ w :: frobProds o n (mul w w) (z.map fun x => mul x x) = _
    rw [foldl_prodT _ (fun _ _ _ => rfl), frobProds_eq o n (mul w w) (z.map fun x => mul x x)]
    congr 1
    · show _ = mul w (prodT o (z.map fun x => x))
      rw [List.map_id']
    · refine List.map_congr_left fun i _ => ?_
      show _ = mul (sqIter (mul w w) i) (prodT o (z.map fun x => sqIter x (i + 1)))
      rw [List.map_map]
      rfl

theorem zip_range_map {β : Type} (g : Nat → β) :
    ∀ n : Nat, (List.range n).zip ((List.range n).map g) = (List.range n).map fun i => (i, g i)
  | 0 => rfl
  | n + 1 => by
    rw [List.range_succ, List.map_append, List.zip_append (by simp), zip_range_map g n, List.map_append]
    rfl

theorem frobEval_eq (α : E) (rp z : List E) (w : E) :
    frobEval (frobCoeffs (powersAlpha α)) rp z w =
      rsum 320 fun i => mul (cAt α i) (mul (sqIter w i) (prodT (rp.map (add one ·)) (z.map (sqIter · i)))) := by
  unfold frobEval
  by_cases hw : w = zero
  · simp only [hw, ↓reduceIte]
    refine (rsum_congr' (g := fun _ => zero) 320 fun i _ => by rw [frob_zero, zero_mul, mul_zero]).trans
      (rsum_zero' 320) |>.symm
  · simp only [hw, ↓reduceIte]
    rw [frobProds_eq, zip_range_map, List.map_map, esum_map_range]
    refine rsum_congr' 320 fun i hi => ?_
    show mul ((frobCoeffs (powersAlpha α)).getD i zero) _ = _
    rw [frobCoeffs_getD α i hi]

theorem mle_eqCube_mul (c : E) : ∀ (rp z : List E), z.length = rp.length →
    mle rp (fun bs => mul c (eqCube z bs)) = mul c (prodT (rp.map (add one ·)) z)
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | r :: rp, z0 :: z, h => by
    simp only [mle, eqCube, List.map_cons, prodT]
    rw [show (fun bs => mul c (mul (sub one z0) (eqCube z bs))) =
          (fun bs => mul (mul c (sub one z0)) (eqCube z bs)) from funext fun _ => by field_alg,
      show (fun bs => mul c (mul z0 (eqCube z bs))) = (fun bs => mul (mul c z0) (eqCube z bs)) from
        funext fun _ => by field_alg,
      mle_eqCube_mul _ rp z (by simpa using h), mle_eqCube_mul _ rp z (by simpa using h)]
    generalize prodT (rp.map (add one ·)) z = P
    have e : add (mul (mul c (sub one z0)) P) (mul r (sub (mul (mul c z0) P) (mul (mul c (sub one z0)) P))) =
        add (mul c (mul (add (add one r) z0) P))
          (mul (add one one) (mul (mul c P) (add (sub (mul r z0) z0) (neg r)))) := by field_alg
    rw [e, addE_self, zero_mul, add_zero]

theorem frobEval_mle (α : E) (rp z : List E) (hz : z.length = rp.length) (w : E) :
    frobEval (frobCoeffs (powersAlpha α)) rp z w =
      rsum 320 fun i => mul (cAt α i) (mle rp fun bs => sqIter (mul w (eqCube z bs)) i) := by
  rw [frobEval_eq]
  refine rsum_congr' 320 fun i _ => ?_
  rw [show (fun bs => sqIter (mul w (eqCube z bs)) i) =
        fun bs => mul (sqIter w i) (eqCube (z.map (sqIter · i)) bs) from
      funext fun bs => by rw [frob_mul, frob_eqCube addE_self],
    mle_eqCube_mul _ rp _ (by rw [List.length_map, hz])]

theorem foldl_wEval (α η : E) (rp : List E) (f : E × E → Claim E → E × E)
    (hf : ∀ acc ep cl, f (acc, ep) cl =
      (add acc (frobEval (frobCoeffs (powersAlpha α)) rp (cl.1.drop 6) ep), mul ep η)) :
    ∀ (cls : List (Claim E)) (acc ep : E), (∀ cl ∈ cls, (cl.1.drop 6).length = rp.length) →
      (cls.foldl f (acc, ep)).1 = add acc (rsum 320 fun i => mul (cAt α i)
        (mle rp fun bs => sqIter (mul ep (rlc η (cls.map fun cl => eqCube (cl.1.drop 6) bs))) i))
  | [], acc, ep, _ => by
    show acc = add acc (rsum 320 fun i => mul (cAt α i) (mle rp fun bs => sqIter (mul ep zero) i))
    rw [rsum_congr' (g := fun _ => zero) 320 (fun i _ => by
        rw [show (fun _ : List Bool => sqIter (mul ep (zero : E)) i) = fun _ => zero from
          funext fun _ => by rw [mul_zero, frob_zero], mle_zero', mul_zero]),
      rsum_zero', add_zero]
  | cl :: cls, acc, ep, h => by
    rw [List.foldl_cons, hf, foldl_wEval α η rp f hf cls _ _ (fun c hc => h c (List.mem_cons_of_mem _ hc)),
      frobEval_mle α rp _ (h cl List.mem_cons_self), add_assoc, ← rsum_add']
    refine congrArg (add acc) ?_
    refine rsum_congr' 320 fun i _ => ?_
    rw [← left_distrib, ← mle_add']
    congr 2
    funext bs
    rw [← frob_add addE_self]
    congr 1
    show _ = mul ep (add (eqCube (cl.1.drop 6) bs) (mul η (rlc η (cls.map fun cl => eqCube (cl.1.drop 6) bs))))
    field_alg

theorem lsbBits_bitsNat : ∀ bs : List Bool, lsbBits bs.length (bitsNat bs) = bs
  | [] => rfl
  | false :: bs => by
    show lsbBits (bs.length + 1) (0 + 2 * bitsNat bs) = false :: bs
    rw [Nat.zero_add, lsbBits_even, lsbBits_bitsNat bs]
  | true :: bs => by
    show lsbBits (bs.length + 1) (1 + 2 * bitsNat bs) = true :: bs
    rw [show 1 + 2 * bitsNat bs = 2 * bitsNat bs + 1 by omega, lsbBits_odd, lsbBits_bitsNat bs]

/-- The ring-switching weight at the hypercube point `y`: `W(y) = φ_α(Σ_i η^i eq(z_i[6..], y))`.
`BinPcsMember.Honest` starts the sum-check at `query`, which is `Σ_y P(y) W(y)`
(`query_eq_rsum_trueWeight`). -/
def trueWeight (wordVars : Nat) (claims : List (Claim E)) (η α : E) (y : Nat) : E :=
  phi 320 (fun k => extBit (combinedHiWeight wordVars claims η y) k) α

theorem query_eq_rsum_trueWeight (wordVars : Nat) (claims : List (Claim E)) (η α : E) (P : Nat → E) :
    query 320 (2 ^ wordVars) (fun k y => extBit (combinedHiWeight wordVars claims η y) k) P α =
      rsum (2 ^ wordVars) fun y => mul (P y) (trueWeight wordVars claims η α y) := rfl

/-- **The verifier's weight is the true one.** `wEvalOf claims η α r'` (`RingFrobCoeffs::eval`
summed over the claims, with the Gauss–Jordan `dualBasis` and the table `dualY0`) is the
multilinear extension at `r'` of the ring-switching weight `W(y) = φ_α(Σ_i η^i eq(z_i[6..], y))`,
for claims on `6 + |r'|` variables. -/
theorem wEvalOf_eq_mle (claims : List (Claim E)) (η α : E) (rp : List E)
    (hcl : ∀ cl ∈ claims, cl.1.length = 6 + rp.length) :
    wEvalOf claims η α rp = mle rp fun bs => trueWeight rp.length claims η α (bitsNat bs) := by
  have hcl' : ∀ cl ∈ claims, (cl.1.drop 6).length = rp.length := fun cl h => by
    rw [List.length_drop, hcl cl h]; omega
  unfold wEvalOf
  dsimp only
  rw [foldl_wEval α η rp _ (fun _ _ _ => rfl) claims zero one hcl', zero_add,
    mle_congr_len rp _ (fun bs => rsum 320 fun i =>
        mul (cAt α i) (sqIter (mul one (rlc η (claims.map fun cl => eqCube (cl.1.drop 6) bs))) i))
      (fun bs hbs => by
        unfold trueWeight combinedHiWeight
        rw [phi_extBit, ← hbs, lsbBits_bitsNat]
        exact rsum_congr' 320 fun i _ => by rw [one_mul]),
    mle_rsum]
  exact rsum_congr' 320 fun i _ => (mle_mul' _ rp _).symm

#assert_std_axioms finalEvalOf_eq_monoSum dualBasisGJ_eq dualBasis_eq trace_dual_mul limb_eq_Trel ind_extBit phi_extBit
  frobCoeffs_getD frobEval_mle wEvalOf_eq_mle

end Dsig.Spine.BinPcsVerifyEval
