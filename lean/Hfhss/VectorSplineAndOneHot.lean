import Lean
import Hfhss.DeepSoundness

/-!
# Vector-payload DPF spline recombination and the one-hot sketch (`VectorSplineAndOneHot.lean`)

Models `crates/dark-nonlin/src/vec_spline3pc.rs`.

1. **Spline recombination.** Evaluators hold additive shares of `S_{m,j} = r^m * c_j[b]` and output
   `y = ∑_m (-1)^m ∑_{j ≥ m} binom(j,m) h^{j-m} S_{m,j}`. With `S_{m,j} = r^m c_j` this equals the
   shifted spline `∑_j c_j (h - r)^j` (`vector_payload_spline_deg2`, `vector_payload_spline_deg3`,
   and the general-`d` recombination specialised in `recombine_deg2_eq_spline` /
   `recombine_deg3_eq_spline`). The recombination is additive in `S`, so shares recombine locally
   (`vector_payload_recombine_additive`).
2. **The `unit_sum == 1` check is not a one-hot check** (`rejects_unit_sum_is_not_one_hot`):
   `u = [1 - 5, 5]` over `Fp61` sums to `1`, is not `c * e_α`, and is rejected by the
   sketch `A(χ)^2 - C * A(χ^2)` at `χ = 2`.
3. **One-hot sketch completeness** (`one_hot_sketch_complete`): `u = c * e_α` gives
   `A(χ)^2 = (∑ u) * A(χ^2)` for every `χ`.
4. **One-hot sketch soundness** (`one_hot_sketch_soundness`): over any `FinFieldSpec` with
   `2 ≠ 0`, if `u` (length `K ≥ 1`) has two nonzero entries then, for every `C`, the sketch
   vanishes at at most `2K - 2` challenge points. `one_hot_sketch_soundness_fp61` instantiates
   `K = 256` over `Fp61`: at most `510` bad challenges, i.e. probability `≤ 510 / p61`.
-/

namespace Hfhss

/-- Elaboration-time audit gate (same transitive check as `#falsifier` in `VerifiableDcfSpline.lean`):
    verifies a theorem exists, depends ONLY on standard Lean kernel axioms transitively (rejecting
    transitive `sorryAx`, `Lean.ofReduceBool`, `Lean.trustCompiler`, and custom axioms), and is
    non-trivial (not `True` or reflexive `a = a`). -/
elab "#falsifier_vs " id:ident : command => do
  let declName ← Lean.Elab.Command.liftCoreM (Lean.Elab.realizeGlobalConstNoOverloadWithInfo id)
  let env ← Lean.getEnv
  let some ci := env.find? declName
    | throwError "unknown declaration '{declName}'"
  let axioms ← Lean.collectAxioms declName
  for ax in axioms do
    unless [``propext, ``Quot.sound, ``Classical.choice].contains ax do
      throwError "#falsifier_vs audit failed: '{declName}' depends on disallowed axiom '{ax}'"
  if ci.type.isConstOf ``True then
    throwError "#falsifier_vs audit failed: '{declName}' has trivial type True"
  if let some (a, b) := ci.type.eqOrIff? then
    if a == b then
      throwError "#falsifier_vs audit failed: '{declName}' has reflexive type"

instance instNeZeroP61VectorSpline : NeZero p61 := ⟨by decide⟩

namespace VectorSpline

/-! ## 1. Spline recombination over `Fp61` -/

/-- Degree-2 recombination with `S_{m,j} = r^m * c_j` substituted:
    `S_{0,0} + h S_{0,1} + h^2 S_{0,2} - (S_{1,1} + 2h S_{1,2}) + S_{2,2} = ∑_j c_j (h - r)^j`. -/
theorem vector_payload_spline_deg2 (c0 c1 c2 h r : Fp61) :
    c0 + h * c1 + h ^ 2 * c2 - (r * c1 + 2 * h * (r * c2)) + r ^ 2 * c2
      = c0 + c1 * (h - r) + c2 * (h - r) ^ 2 := by
  grind

/-- Degree-3 recombination with `S_{m,j} = r^m * c_j` substituted. -/
theorem vector_payload_spline_deg3 (c0 c1 c2 c3 h r : Fp61) :
    (c0 + h * c1 + h ^ 2 * c2 + h ^ 3 * c3)
      - (r * c1 + 2 * h * (r * c2) + 3 * h ^ 2 * (r * c3))
      + (r ^ 2 * c2 + 3 * h * (r ^ 2 * c3))
      - r ^ 3 * c3
      = c0 + c1 * (h - r) + c2 * (h - r) ^ 2 + c3 * (h - r) ^ 3 := by
  grind

/-- `∑_{t < n} f t` over `Fp61`. -/
def sumRange (f : Nat → Fp61) : Nat → Fp61
  | 0 => 0
  | n + 1 => sumRange f n + f n

/-- Binomial coefficient in `Fp61` (Pascal recursion). -/
def binom : Nat → Nat → Fp61
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => binom n k + binom n (k + 1)

/-- The evaluator recombination of `vec_spline3pc.rs` at degree `d`:
    `y = ∑_{m ≤ d} (-1)^m ∑_{t ≤ d - m} binom(m+t, m) h^t S_{m, m+t}`. -/
def recombine (d : Nat) (h : Fp61) (S : Nat → Nat → Fp61) : Fp61 :=
  sumRange (fun m => (-1 : Fp61) ^ m *
    sumRange (fun t => binom (m + t) m * h ^ t * S m (m + t)) (d + 1 - m)) (d + 1)

theorem sumRange_add (f g : Nat → Fp61) (n : Nat) :
    sumRange (fun t => f t + g t) n = sumRange f n + sumRange g n := by
  induction n with
  | zero => exact (Fin.add_zero (0 : Fp61)).symm
  | succ n ih =>
    show sumRange (fun t => f t + g t) n + (f n + g n)
      = (sumRange f n + f n) + (sumRange g n + g n)
    rw [ih]; grind

theorem sumRange_congr {f g : Nat → Fp61} (hfg : ∀ t, f t = g t) : ∀ n,
    sumRange f n = sumRange g n
  | 0 => rfl
  | n + 1 => by simp only [sumRange]; rw [sumRange_congr hfg n, hfg n]

/-- Recombination is additive in the share tensor: if `S = Sa + Sb` pointwise (each evaluator
    holds one summand), the two local recombinations add up to the recombination of `S`. -/
theorem vector_payload_recombine_additive (d : Nat) (h : Fp61) (Sa Sb : Nat → Nat → Fp61) :
    recombine d h (fun m j => Sa m j + Sb m j) = recombine d h Sa + recombine d h Sb := by
  unfold recombine
  rw [← sumRange_add]
  apply sumRange_congr
  intro m
  dsimp only
  have hin : sumRange (fun t => binom (m + t) m * h ^ t * (Sa m (m + t) + Sb m (m + t))) (d + 1 - m)
      = sumRange (fun t => binom (m + t) m * h ^ t * Sa m (m + t)) (d + 1 - m)
        + sumRange (fun t => binom (m + t) m * h ^ t * Sb m (m + t)) (d + 1 - m) := by
    rw [← sumRange_add]
    apply sumRange_congr
    intro t
    grind
  rw [hin]
  grind

/-- The general-`d` recombination with `S_{m,j} = r^m c_j` at `d = 2` is the shifted spline. -/
theorem recombine_deg2_eq_spline (c : Nat → Fp61) (h r : Fp61) :
    recombine 2 h (fun m j => r ^ m * c j) = c 0 + c 1 * (h - r) + c 2 * (h - r) ^ 2 := by
  simp only [recombine, sumRange, binom, Nat.reduceAdd, Nat.reduceSub]
  grind

/-- The general-`d` recombination with `S_{m,j} = r^m c_j` at `d = 3` is the shifted spline. -/
theorem recombine_deg3_eq_spline (c : Nat → Fp61) (h r : Fp61) :
    recombine 3 h (fun m j => r ^ m * c j)
      = c 0 + c 1 * (h - r) + c 2 * (h - r) ^ 2 + c 3 * (h - r) ^ 3 := by
  simp only [recombine, sumRange, binom, Nat.reduceAdd, Nat.reduceSub]
  grind

end VectorSpline

/-! ## 2–4. The one-hot sketch `A(χ)^2 - C * A(χ^2)` over a `FinFieldSpec` -/

namespace FinFieldSpec

section OneHotSketch
variable {E : Type} [DecidableEq E] (F : FinFieldSpec E)

instance addAssoc : Std.Associative F.add := ⟨F.add_assoc⟩
instance addComm : Std.Commutative F.add := ⟨F.add_comm⟩
instance mulAssoc : Std.Associative F.mul := ⟨F.mul_assoc⟩
instance mulComm : Std.Commutative F.mul := ⟨F.mul_comm⟩

/-- Coefficient `k` of a coefficient list (zero past the end). -/
def coef (p : List E) (k : Nat) : E := p.getD k F.zero

/-- Coefficientwise sum with zero padding. -/
def polyAdd : List E → List E → List E
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => F.add a b :: polyAdd p q

def polyScale (c : E) (q : List E) : List E := q.map (F.mul c)

/-- Schoolbook product. -/
def polyMul : List E → List E → List E
  | [], _ => []
  | c :: cs, q => polyAdd F (polyScale F c q) (F.zero :: polyMul cs q)

/-- `p(X) ↦ p(X^2)` (no trailing zero: length `2n - 1`). -/
def spread : List E → List E
  | [] => []
  | [c] => [c]
  | c :: d :: cs => c :: F.zero :: spread (d :: cs)

/-- Coefficient list of `A(X)^2 - C * A(X^2)`. -/
def sketchPoly (u : List E) (C : E) : List E :=
  polyAdd F (polyMul F u u) (polyScale F (F.neg C) (spread F u))

/-- `c * e_α` of length `K` (`α < K`). -/
def oneHot (K α : Nat) (c : E) : List E :=
  List.replicate α F.zero ++ [c] ++ List.replicate (K - α - 1) F.zero

/-! ### Evaluation homomorphisms -/

theorem evalPoly_polyAdd (x : E) : ∀ p q : List E,
    evalPoly F (polyAdd F p q) x = F.add (evalPoly F p x) (evalPoly F q x)
  | [], q => by simp only [polyAdd, evalPoly]; rw [zero_add]
  | a :: p, [] => by simp only [polyAdd, evalPoly]; rw [F.add_zero]
  | a :: p, b :: q => by
    simp only [polyAdd, evalPoly]
    rw [evalPoly_polyAdd x p q, F.left_distrib]
    ac_rfl

theorem evalPoly_polyScale (x c : E) : ∀ q : List E,
    evalPoly F (polyScale F c q) x = F.mul c (evalPoly F q x)
  | [] => by simp only [polyScale, List.map, evalPoly]; rw [mul_zero]
  | b :: q => by
    have ih := evalPoly_polyScale x c q
    simp only [polyScale, List.map, evalPoly] at ih ⊢
    rw [ih, F.left_distrib]
    ac_rfl

theorem evalPoly_polyMul (x : E) : ∀ p q : List E,
    evalPoly F (polyMul F p q) x = F.mul (evalPoly F p x) (evalPoly F q x)
  | [], q => by simp only [polyMul, evalPoly]; rw [zero_mul]
  | c :: cs, q => by
    simp only [polyMul]
    rw [evalPoly_polyAdd, evalPoly_polyScale]
    simp only [evalPoly]
    rw [evalPoly_polyMul x cs q, zero_add, right_distrib]
    ac_rfl

theorem evalPoly_spread (x : E) : ∀ p : List E,
    evalPoly F (spread F p) x = evalPoly F p (F.mul x x)
  | [] => rfl
  | [c] => by simp only [spread, evalPoly]; rw [mul_zero, mul_zero]
  | c :: d :: cs => by
    have ih := evalPoly_spread x (d :: cs)
    simp only [spread, evalPoly] at ih ⊢
    rw [ih, zero_add]
    ac_rfl

theorem evalPoly_sketchPoly (u : List E) (C x : E) :
    evalPoly F (sketchPoly F u C) x
      = F.sub (F.mul (evalPoly F u x) (evalPoly F u x)) (F.mul C (evalPoly F u (F.mul x x))) := by
  unfold sketchPoly
  rw [evalPoly_polyAdd, evalPoly_polyMul, evalPoly_polyScale, evalPoly_spread, F.sub_eq_add_neg,
    neg_mul]

/-! ### Lengths -/

theorem length_polyAdd : ∀ p q : List E, (polyAdd F p q).length = max p.length q.length
  | [], q => by simp [polyAdd]
  | a :: p, [] => by simp [polyAdd]
  | a :: p, b :: q => by
    simp only [polyAdd, List.length_cons, length_polyAdd p q]; omega

theorem length_polyMul_le (q : List E) (hq : 1 ≤ q.length) : ∀ p : List E,
    (polyMul F p q).length ≤ p.length + q.length - 1
  | [] => by simp [polyMul]
  | c :: cs => by
    have ih := length_polyMul_le q hq cs
    simp only [polyMul, length_polyAdd, polyScale, List.length_map, List.length_cons]
    omega

theorem length_spread_le : ∀ p : List E, (spread F p).length ≤ 2 * p.length - 1
  | [] => by simp [spread]
  | [c] => by simp [spread]
  | c :: d :: cs => by
    have ih := length_spread_le (d :: cs)
    simp only [spread, List.length_cons] at ih ⊢
    omega

theorem length_sketchPoly_le (u : List E) (C : E) (hu : 1 ≤ u.length) :
    (sketchPoly F u C).length ≤ 2 * u.length - 1 := by
  unfold sketchPoly
  rw [length_polyAdd]
  have h1 := length_polyMul_le F u hu u
  have h2 := length_spread_le F u
  simp only [polyScale, List.length_map]
  omega

/-! ### Coefficients -/

theorem coef_nil (k : Nat) : coef F [] k = F.zero := rfl

theorem coef_cons_zero (a : E) (p : List E) : coef F (a :: p) 0 = a := rfl

theorem coef_cons_succ (a : E) (p : List E) (k : Nat) : coef F (a :: p) (k + 1) = coef F p k := rfl

theorem coef_polyAdd : ∀ (p q : List E) (k : Nat),
    coef F (polyAdd F p q) k = F.add (coef F p k) (coef F q k)
  | [], q, k => by simp only [polyAdd, coef_nil]; rw [zero_add]
  | a :: p, [], k => by simp only [polyAdd, coef_nil]; rw [F.add_zero]
  | a :: p, b :: q, 0 => by simp only [polyAdd, coef_cons_zero]
  | a :: p, b :: q, k + 1 => by simp only [polyAdd, coef_cons_succ]; exact coef_polyAdd p q k

theorem coef_polyScale (c : E) : ∀ (q : List E) (k : Nat),
    coef F (polyScale F c q) k = F.mul c (coef F q k)
  | [], k => by simp only [polyScale, List.map, coef_nil]; rw [mul_zero]
  | b :: q, 0 => by simp only [polyScale, List.map, coef_cons_zero]
  | b :: q, k + 1 => by
    have ih := coef_polyScale c q k
    simp only [polyScale, List.map, coef_cons_succ] at ih ⊢
    exact ih

theorem coef_polyMul_cons_zero (c : E) (cs q : List E) :
    coef F (polyMul F (c :: cs) q) 0 = F.mul c (coef F q 0) := by
  simp only [polyMul]
  rw [coef_polyAdd, coef_polyScale, coef_cons_zero, F.add_zero]

theorem coef_polyMul_cons_succ (c : E) (cs q : List E) (k : Nat) :
    coef F (polyMul F (c :: cs) q) (k + 1)
      = F.add (F.mul c (coef F q (k + 1))) (coef F (polyMul F cs q) k) := by
  simp only [polyMul]
  rw [coef_polyAdd, coef_polyScale, coef_cons_succ]

theorem coef_polyMul_nil (q : List E) (k : Nat) : coef F (polyMul F [] q) k = F.zero := rfl

/-- A leading zero of the right factor shifts the product by one. -/
theorem coef_polyMul_zero_right (q : List E) : ∀ (p : List E),
    coef F (polyMul F p (F.zero :: q)) 0 = F.zero ∧
    ∀ k, coef F (polyMul F p (F.zero :: q)) (k + 1) = coef F (polyMul F p q) k
  | [] => ⟨rfl, fun _ => rfl⟩
  | c :: cs => by
    obtain ⟨ih0, ihs⟩ := coef_polyMul_zero_right q cs
    refine ⟨?_, ?_⟩
    · rw [coef_polyMul_cons_zero, coef_cons_zero, mul_zero]
    · intro k
      rw [coef_polyMul_cons_succ, coef_cons_succ]
      cases k with
      | zero => rw [ih0, coef_polyMul_cons_zero, F.add_zero]
      | succ k => rw [ihs k, coef_polyMul_cons_succ]

/-- A leading zero of the left factor shifts the product by one. -/
theorem coef_polyMul_zero_left (p q : List E) (k : Nat) :
    coef F (polyMul F (F.zero :: p) q) (k + 1) = coef F (polyMul F p q) k := by
  rw [coef_polyMul_cons_succ, zero_mul, zero_add]

theorem coef_spread_zero_cons_succ_succ (p : List E) (k : Nat) :
    coef F (spread F (F.zero :: p)) (k + 2) = coef F (spread F p) k := by
  cases p with
  | nil => rfl
  | cons d cs => rfl

theorem coef_replicate_append (s : List E) : ∀ (n k : Nat),
    coef F (List.replicate n F.zero ++ s) (n + k) = coef F s k
  | 0, k => by simp
  | n + 1, k => by
    rw [List.replicate_succ, List.cons_append, show n + 1 + k = (n + k) + 1 by omega,
      coef_cons_succ]
    exact coef_replicate_append s n k

theorem coef_polyMul_replicate_append (s q : List E) : ∀ (n k : Nat),
    coef F (polyMul F (List.replicate n F.zero ++ s) q) (n + k) = coef F (polyMul F s q) k
  | 0, k => by simp
  | n + 1, k => by
    rw [List.replicate_succ, List.cons_append, show n + 1 + k = (n + k) + 1 by omega,
      coef_polyMul_zero_left]
    exact coef_polyMul_replicate_append s q n k

theorem coef_spread_replicate_append (s : List E) : ∀ (n k : Nat), k < 2 * n →
    coef F (spread F (List.replicate n F.zero ++ s)) k = F.zero
  | 0, k, hk => by omega
  | n + 1, k, hk => by
    rw [List.replicate_succ, List.cons_append]
    match k, hk with
    | 0, _ =>
      cases h : (List.replicate n F.zero ++ s) with
      | nil => rfl
      | cons d cs => rfl
    | 1, _ =>
      cases h : (List.replicate n F.zero ++ s) with
      | nil => rfl
      | cons d cs => rfl
    | k + 2, hk =>
      rw [coef_spread_zero_cons_succ_succ]
      exact coef_spread_replicate_append s n k (by omega)

theorem coef_sketch_zero_cons (u : List E) (C : E) (k : Nat) :
    coef F (sketchPoly F (F.zero :: u) C) (k + 2) = coef F (sketchPoly F u C) k := by
  unfold sketchPoly
  rw [coef_polyAdd, coef_polyAdd, coef_polyScale, coef_polyScale,
    coef_spread_zero_cons_succ_succ, coef_polyMul_zero_left,
    (coef_polyMul_zero_right F u u).2 k]

theorem mem_of_coef_ne_zero {p : List E} {k : Nat} (h : coef F p k ≠ F.zero) :
    ∃ c ∈ p, c ≠ F.zero := by
  unfold coef at h
  rw [List.getD_eq_getElem?_getD] at h
  cases hk : p[k]? with
  | none => rw [hk] at h; exact absurd rfl h
  | some c =>
    rw [hk] at h
    exact ⟨c, List.mem_of_getElem? hk, h⟩

theorem first_nonzero_split : ∀ w : List E, (∃ c ∈ w, c ≠ F.zero) →
    ∃ g b rest, w = List.replicate g F.zero ++ b :: rest ∧ b ≠ F.zero
  | [], ⟨_, hc, _⟩ => by cases hc
  | a :: w, ⟨c, hc, hcz⟩ => by
    by_cases ha : a = F.zero
    · rcases List.mem_cons.mp hc with rfl | hw
      · exact absurd ha hcz
      · obtain ⟨g, b, rest, hsplit, hb⟩ := first_nonzero_split w ⟨c, hw, hcz⟩
        exact ⟨g + 1, b, rest, by rw [hsplit, ha]; rfl, hb⟩
    · exact ⟨0, a, w, rfl, ha⟩

/-- The degree-`(i₀ + j₀)` coefficient: if `u = a :: (0^g ++ b :: rest)` with `a, b ≠ 0`
    (two smallest support indices `0` and `g + 1`), then the coefficient of `A^2 - C A(X^2)` at
    `g + 1` is `a b + b a`. -/
theorem coef_sketch_two_lead (a b : E) (g : Nat) (rest : List E) (C : E) :
    coef F (sketchPoly F (a :: (List.replicate g F.zero ++ b :: rest)) C) (g + 1)
      = F.add (F.mul a b) (F.mul b a) := by
  unfold sketchPoly
  rw [coef_polyAdd, coef_polyScale, coef_polyMul_cons_succ, coef_cons_succ]
  have hb : coef F (List.replicate g F.zero ++ b :: rest) g = b := by
    have := coef_replicate_append F (b :: rest) g 0
    rw [Nat.add_zero] at this
    rw [this]; rfl
  have hba : coef F (polyMul F (List.replicate g F.zero ++ b :: rest)
      (a :: (List.replicate g F.zero ++ b :: rest))) g = F.mul b a := by
    have := coef_polyMul_replicate_append F (b :: rest)
      (a :: (List.replicate g F.zero ++ b :: rest)) g 0
    rw [Nat.add_zero] at this
    rw [this, coef_polyMul_cons_zero, coef_cons_zero]
  have hsp : coef F (spread F (a :: (List.replicate g F.zero ++ b :: rest))) (g + 1) = F.zero := by
    cases h : (List.replicate g F.zero ++ b :: rest) with
    | nil => cases g <;> simp at h
    | cons d cs =>
      simp only [spread]
      cases g with
      | zero => rfl
      | succ g =>
        rw [coef_cons_succ, coef_cons_succ, ← h]
        exact coef_spread_replicate_append F (b :: rest) (g + 1) g (by omega)
  rw [hb, hba, hsp, mul_zero, F.add_zero]

theorem two_mul_ne_zero (h2 : F.add F.one F.one ≠ F.zero) {a b : E}
    (ha : a ≠ F.zero) (hb : b ≠ F.zero) : F.add (F.mul a b) (F.mul b a) ≠ F.zero := by
  have : F.add (F.mul a b) (F.mul b a) = F.mul (F.add F.one F.one) (F.mul a b) := by
    rw [right_distrib, one_mul, F.mul_comm b a]
  rw [this]
  exact mul_ne_zero F h2 (mul_ne_zero F ha hb)

/-- If `u` has two nonzero entries, the sketch polynomial has a nonzero coefficient. -/
theorem sketch_has_nonzero_coef (h2 : F.add F.one F.one ≠ F.zero) (C : E) : ∀ u : List E,
    (∃ i j, i < j ∧ coef F u i ≠ F.zero ∧ coef F u j ≠ F.zero) →
    ∃ k, coef F (sketchPoly F u C) k ≠ F.zero
  | [], ⟨i, _, _, hi, _⟩ => absurd rfl hi
  | c :: u, ⟨i, j, hij, hi, hj⟩ => by
    by_cases hc : c = F.zero
    · subst hc
      match i, j, hij, hi, hj with
      | 0, _, _, hi, _ => exact absurd rfl hi
      | i + 1, j + 1, hij, hi, hj =>
        rw [coef_cons_succ] at hi hj
        obtain ⟨k, hk⟩ := sketch_has_nonzero_coef h2 C u ⟨i, j, by omega, hi, hj⟩
        exact ⟨k + 2, by rw [coef_sketch_zero_cons]; exact hk⟩
    · match j, hij, hj with
      | j + 1, _, hj =>
        rw [coef_cons_succ] at hj
        obtain ⟨g, b, rest, hsplit, hb⟩ := first_nonzero_split F u (mem_of_coef_ne_zero F hj)
        subst hsplit
        exact ⟨g + 1, by rw [coef_sketch_two_lead]; exact two_mul_ne_zero F h2 hc hb⟩

/-! ### Completeness -/

theorem evalPoly_replicate_zero (x : E) : ∀ n : Nat,
    evalPoly F (List.replicate n F.zero) x = F.zero
  | 0 => rfl
  | n + 1 => by
    rw [List.replicate_succ]
    simp only [evalPoly]
    rw [evalPoly_replicate_zero x n, mul_zero, F.add_zero]

theorem evalPoly_replicate_append (x : E) (s : List E) : ∀ n : Nat,
    evalPoly F (List.replicate n F.zero ++ s) x = F.mul (pow F x n) (evalPoly F s x)
  | 0 => by simp only [List.replicate, List.nil_append, pow]; rw [one_mul]
  | n + 1 => by
    rw [List.replicate_succ, List.cons_append]
    simp only [evalPoly, pow]
    rw [evalPoly_replicate_append x s n, zero_add, F.mul_assoc]

theorem pow_mul_self (x : E) : ∀ n : Nat, pow F (F.mul x x) n = F.mul (pow F x n) (pow F x n)
  | 0 => by simp only [pow]; rw [F.mul_one]
  | n + 1 => by
    simp only [pow]
    rw [pow_mul_self x n]
    ac_rfl

theorem foldr_add_replicate_zero : ∀ n : Nat,
    (List.replicate n F.zero).foldr F.add F.zero = F.zero
  | 0 => rfl
  | n + 1 => by
    rw [List.replicate_succ, List.foldr_cons, foldr_add_replicate_zero n, F.add_zero]

theorem foldr_add_oneHot (K α : Nat) (c : E) : (oneHot F K α c).foldr F.add F.zero = c := by
  unfold oneHot
  rw [List.foldr_append, List.foldr_append, foldr_add_replicate_zero]
  simp only [List.foldr_cons, List.foldr_nil]
  rw [F.add_zero]
  generalize α = n
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ, List.foldr_cons, ih, zero_add]

theorem evalPoly_oneHot (K α : Nat) (c x : E) :
    evalPoly F (oneHot F K α c) x = F.mul (pow F x α) c := by
  unfold oneHot
  rw [List.append_assoc, evalPoly_replicate_append]
  simp only [List.singleton_append, evalPoly]
  rw [evalPoly_replicate_zero, mul_zero, F.add_zero]

theorem length_oneHot (K α : Nat) (c : E) (hα : α < K) : (oneHot F K α c).length = K := by
  simp [oneHot]; omega

/-- **One-hot sketch completeness**: for `u = c * e_α` of length `K`, every challenge `χ` gives
    `A(χ)^2 - (∑ u) * A(χ^2) = 0`. -/
theorem one_hot_sketch_complete (K α : Nat) (hα : α < K) (c χ : E) :
    (oneHot F K α c).length = K ∧
    F.sub (F.mul (evalPoly F (oneHot F K α c) χ) (evalPoly F (oneHot F K α c) χ))
      (F.mul ((oneHot F K α c).foldr F.add F.zero) (evalPoly F (oneHot F K α c) (F.mul χ χ)))
      = F.zero := by
  refine ⟨length_oneHot F K α c hα, ?_⟩
  rw [foldr_add_oneHot, evalPoly_oneHot, evalPoly_oneHot, pow_mul_self]
  have : F.mul (F.mul (pow F χ α) c) (F.mul (pow F χ α) c)
      = F.mul c (F.mul (F.mul (pow F χ α) (pow F χ α)) c) := by ac_rfl
  rw [this, sub_self]

/-! ### Soundness -/

/-- **One-hot sketch soundness**: over a field with `2 ≠ 0`, if `u` (length `K ≥ 1`) has two
    nonzero entries at `i < j` (so `j < K`), then for every `C` the challenges `χ` with
    `A(χ)^2 - C * A(χ^2) = 0` number at most `2K - 2`. -/
theorem one_hot_sketch_soundness (h2 : F.add F.one F.one ≠ F.zero) (C : E) (K : Nat)
    (u : List E) (hlen : u.length = K) (hK : 1 ≤ K) (i j : Nat) (hij : i < j)
    (hi : u.getD i F.zero ≠ F.zero) (hj : u.getD j F.zero ≠ F.zero) :
    finCount F.card (fun x =>
      F.sub (F.mul (evalPoly F u (F.ofFin x)) (evalPoly F u (F.ofFin x)))
        (F.mul C (evalPoly F u (F.mul (F.ofFin x) (F.ofFin x)))) == F.zero) ≤ 2 * K - 2 := by
  have hfun : (fun x : Fin F.card =>
      F.sub (F.mul (evalPoly F u (F.ofFin x)) (evalPoly F u (F.ofFin x)))
        (F.mul C (evalPoly F u (F.mul (F.ofFin x) (F.ofFin x)))) == F.zero)
      = (fun x => evalPoly F (sketchPoly F u C) (F.ofFin x) == F.zero) := by
    funext x; rw [evalPoly_sketchPoly]
  rw [hfun]
  apply poly_roots_count_le_deg F (2 * K - 2) (sketchPoly F u C)
  · have := length_sketchPoly_le F u C (by omega)
    omega
  · obtain ⟨k, hk⟩ := sketch_has_nonzero_coef F h2 C u ⟨i, j, hij, hi, hj⟩
    exact mem_of_coef_ne_zero F hk

end OneHotSketch

end FinFieldSpec

/-! ## Concrete `Fp61` instances -/

namespace VectorSpline

open FinFieldSpec

theorem fp61_two_ne_zero : fp61Field.add fp61Field.one fp61Field.one ≠ fp61Field.zero := by
  decide

/-- `u = [1 - δ, δ]`, `δ = 5`, as `Fp61` elements: `[p61 - 4, 5]`. -/
def blendedUnitCounterexample : List Fp61 := [⟨p61 - 4, by decide⟩, ⟨5, by decide⟩]

/-- **Falsifier for the old `unit_sum == 1` check**: `u = [1 - 5, 5]` over `Fp61` sums to `1`,
    has two nonzero entries, is not `c * e_α` for any `c, α`, and the new sketch at `χ = 2`
    (`A(2)^2 - (∑ u) * A(4) = 6^2 - 1 * 16 = 20`) is nonzero, so the dealer is caught. -/
theorem rejects_unit_sum_is_not_one_hot :
    blendedUnitCounterexample.foldr fp61Field.add fp61Field.zero = fp61Field.one ∧
    blendedUnitCounterexample.getD 0 fp61Field.zero ≠ fp61Field.zero ∧
    blendedUnitCounterexample.getD 1 fp61Field.zero ≠ fp61Field.zero ∧
    (∀ (c : Fp61) (α : Nat), blendedUnitCounterexample ≠ oneHot fp61Field 2 α c) ∧
    fp61Field.sub
        (fp61Field.mul (evalPoly fp61Field blendedUnitCounterexample ⟨2, by decide⟩)
          (evalPoly fp61Field blendedUnitCounterexample ⟨2, by decide⟩))
        (fp61Field.mul (blendedUnitCounterexample.foldr fp61Field.add fp61Field.zero)
          (evalPoly fp61Field blendedUnitCounterexample (fp61Field.mul ⟨2, by decide⟩ ⟨2, by decide⟩)))
      = ⟨20, by decide⟩ := by
  refine ⟨by decide, by decide, by decide, ?_, by decide⟩
  intro c α h
  cases α with
  | zero =>
    have h1 : blendedUnitCounterexample.getD 1 fp61Field.zero = fp61Field.zero :=
      congrArg (fun l => l.getD 1 fp61Field.zero) h
    exact absurd h1 (by decide)
  | succ n =>
    have h0 : blendedUnitCounterexample.getD 0 fp61Field.zero = fp61Field.zero :=
      congrArg (fun l => l.getD 0 fp61Field.zero) h
    exact absurd h0 (by decide)

theorem rejects_sketch_value_ne_zero : (⟨20, by decide⟩ : Fp61) ≠ fp61Field.zero := by decide

/-- **`Fp61`, `K = 256`**: a non-one-hot DPF output vector (two nonzero entries) passes the
    sketch check for at most `510` of the `p61` challenges, i.e. with probability `≤ 510 / p61`. -/
theorem one_hot_sketch_soundness_fp61 (C : Fp61) (u : List Fp61) (hlen : u.length = 256)
    (i j : Nat) (hij : i < j)
    (hi : u.getD i fp61Field.zero ≠ fp61Field.zero)
    (hj : u.getD j fp61Field.zero ≠ fp61Field.zero) :
    finCount p61 (fun x =>
      fp61Field.sub (fp61Field.mul (evalPoly fp61Field u x) (evalPoly fp61Field u x))
        (fp61Field.mul C (evalPoly fp61Field u (fp61Field.mul x x))) == fp61Field.zero) ≤ 510 ∧
    RatProb.le
      (finUniformProb p61 p61_pos (fun x =>
        fp61Field.sub (fp61Field.mul (evalPoly fp61Field u x) (evalPoly fp61Field u x))
          (fp61Field.mul C (evalPoly fp61Field u (fp61Field.mul x x))) == fp61Field.zero))
      ⟨510, p61, p61_pos⟩ := by
  have hc := one_hot_sketch_soundness fp61Field fp61_two_ne_zero C 256 u hlen (by omega) i j hij
    hi hj
  have hc' : finCount p61 (fun x =>
      fp61Field.sub (fp61Field.mul (evalPoly fp61Field u x) (evalPoly fp61Field u x))
        (fp61Field.mul C (evalPoly fp61Field u (fp61Field.mul x x))) == fp61Field.zero) ≤ 510 :=
    hc
  refine ⟨hc', ?_⟩
  show _ * p61 ≤ 510 * p61
  exact Nat.mul_le_mul_right _ hc'

end VectorSpline

#falsifier_vs VectorSpline.rejects_unit_sum_is_not_one_hot
#falsifier_vs VectorSpline.one_hot_sketch_soundness_fp61
#falsifier_vs FinFieldSpec.one_hot_sketch_soundness
#falsifier_vs FinFieldSpec.one_hot_sketch_complete

end Hfhss

/-- info: 'Hfhss.VectorSpline.vector_payload_spline_deg2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.VectorSpline.vector_payload_spline_deg2

/-- info: 'Hfhss.VectorSpline.vector_payload_spline_deg3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.VectorSpline.vector_payload_spline_deg3

/-- info: 'Hfhss.VectorSpline.vector_payload_recombine_additive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.VectorSpline.vector_payload_recombine_additive

/-- info: 'Hfhss.VectorSpline.recombine_deg2_eq_spline' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.VectorSpline.recombine_deg2_eq_spline

/-- info: 'Hfhss.VectorSpline.recombine_deg3_eq_spline' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.VectorSpline.recombine_deg3_eq_spline

/-- info: 'Hfhss.VectorSpline.rejects_unit_sum_is_not_one_hot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.VectorSpline.rejects_unit_sum_is_not_one_hot

/-- info: 'Hfhss.FinFieldSpec.one_hot_sketch_complete' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.FinFieldSpec.one_hot_sketch_complete

/-- info: 'Hfhss.FinFieldSpec.one_hot_sketch_soundness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.FinFieldSpec.one_hot_sketch_soundness

/-- info: 'Hfhss.VectorSpline.one_hot_sketch_soundness_fp61' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.VectorSpline.one_hot_sketch_soundness_fp61
