import Hfhss.VectorSplineAndOneHot

/-!
# The one-hot check of the scalar DPF spline gates over its challenge pair (`ScalarOneHot.lean`)

Models `crates/dark-nonlin/src/spline3pc.rs::scalar_one_hot_residual`. For the reconstructed `DPF` output
`u = DPF_a + DPF_b` of length `K` (`4096`, `256`, `64` for the linear, quadratic and cubic gates) the evaluator
pair computes on shares

`Z(χ, ν) = (C_0 - 1) ν + (A(χ)^2 - 1 * A(χ^2))`,  `A(x) = ∑_i u_i x^i`,  `C_0 = ∑_i u_i`,

which is the payload-`1` case of the vector-spline check (`μ`-term absent), with `χ, ν` independent challenges
the dealer cannot predict. Results:

1. `scalar_one_hot_complete`: for `u = e_α`, `Z(χ, ν) = 0` for every challenge pair.
2. `scalar_one_hot_sound`: for every `u` that is not a unit vector, at most `(2K - 1) |F|` of the `|F|^2`
   challenge pairs give `Z = 0`. Two non-zero entries leave `A^2 - A(χ^2)` with at most `2K - 2` roots
   (`one_hot_sketch_soundness`), and off those roots at most one `ν` works; at most one non-zero entry with
   `C_0 ≠ 1` (the zero vector, or `c e_α` with `c ≠ 1`) leaves at most one `ν` per `χ`.
3. `scalar_one_hot_sound_fp61_k4096`: over `Fp61` at `K = 4096`, error `≤ 8191 / p61`.

The batched opening `∑_g ρ_g Z_g` adds at most `1 / |F|` (one non-zero `Z_g` and a uniform `ρ_g`). The code reads
`χ, ν, ρ` as 128-bit `TurboSHAKE256` outputs reduced modulo `p61` (statistical distance `< 2^-66` from uniform per
value); neither that step nor the hash is mechanized here.
-/

namespace Hfhss

namespace FinFieldSpec

section ScalarOneHot
variable {E : Type} [DecidableEq E] (F : FinFieldSpec E)

/-- Sum of `f` over `Fin M`, peeling the last index like `finCount`. -/
def sumFin : (M : Nat) → (Fin M → Nat) → Nat
  | 0, _ => 0
  | m + 1, f => sumFin m (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) + f ⟨m, Nat.lt_succ_self m⟩

theorem finCount_false : ∀ N : Nat, finCount N (fun _ => false) = 0
  | 0 => rfl
  | n + 1 => by simp only [finCount, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]; exact finCount_false n

theorem sumFin_le : ∀ (M : Nat) (f g : Fin M → Nat), (∀ q, f q ≤ g q) → sumFin M f ≤ sumFin M g
  | 0, _, _, _ => Nat.le_refl 0
  | m + 1, _, _, h => Nat.add_le_add (sumFin_le m _ _ (fun _ => h _)) (h _)

theorem sumFin_ite_le (N : Nat) : ∀ (M : Nat) (R : Fin M → Bool),
    sumFin M (fun q => if R q then N else 1) ≤ N * finCount M R + M
  | 0, _ => Nat.zero_le _
  | m + 1, R => by
    have ih := sumFin_ite_le N m (fun i => R ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
    show sumFin m (fun i => if R ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ then N else 1) +
        (if R ⟨m, Nat.lt_succ_self m⟩ then N else 1) ≤
      N * (finCount m (fun i => R ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) + (if R ⟨m, Nat.lt_succ_self m⟩ then 1 else 0)) + (m + 1)
    cases R ⟨m, Nat.lt_succ_self m⟩
    · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]; omega
    · simp only [↓reduceIte, Nat.mul_add, Nat.mul_one]; omega

theorem sumFin_const : ∀ (M c : Nat), sumFin M (fun _ => c) = M * c
  | 0, c => (Nat.zero_mul c).symm
  | m + 1, c => by show sumFin m (fun _ => c) + c = _; rw [sumFin_const m c, Nat.succ_mul]

/-- Number of challenge pairs `(χ, ν) ∈ Fin |F| × Fin |F|` accepted by `R`. -/
def pairCount (R : Fin F.card → Fin F.card → Bool) : Nat :=
  sumFin F.card (fun q => finCount F.card (R q))

/-- The pair's residual `(C_0 - 1) ν + (A(χ)^2 - 1 * A(χ^2))` of one scalar gate. -/
def scalarResidual (u : List E) (χ ν : E) : E :=
  F.add (F.mul (F.sub (u.foldr F.add F.zero) F.one) ν)
    (F.sub (F.mul (evalPoly F u χ) (evalPoly F u χ)) (F.mul F.one (evalPoly F u (F.mul χ χ))))

/-- `u` is the unit vector `e_α` for some `α < K`. -/
def IsUnitVec (u : List E) (K : Nat) : Prop :=
  ∃ α, α < K ∧ u.getD α F.zero = F.one ∧ ∀ i, i ≠ α → u.getD i F.zero = F.zero

theorem foldr_add_cons (a : E) (u : List E) : (a :: u).foldr F.add F.zero = F.add a (u.foldr F.add F.zero) := rfl

/-- A list with at most one non-zero entry is zero (with sum zero) or has its sum at its single support index. -/
theorem le_one_nonzero_split : ∀ u : List E,
    (∀ i j, i < j → u.getD i F.zero ≠ F.zero → u.getD j F.zero = F.zero) →
    (u.foldr F.add F.zero = F.zero ∧ ∀ i, u.getD i F.zero = F.zero) ∨
      (∃ α, α < u.length ∧ u.getD α F.zero = u.foldr F.add F.zero ∧ ∀ i, i ≠ α → u.getD i F.zero = F.zero)
  | [], _ => Or.inl ⟨rfl, fun _ => rfl⟩
  | a :: rest, h => by
    have h' : ∀ i j, i < j → rest.getD i F.zero ≠ F.zero → rest.getD j F.zero = F.zero :=
      fun i j hij hi => h (i + 1) (j + 1) (by omega) hi
    have ih := le_one_nonzero_split rest h'
    rw [foldr_add_cons]
    by_cases ha : a = F.zero
    · rw [ha, zero_add F]
      rcases ih with ⟨hs, hz⟩ | ⟨α, hα, hv, hz⟩
      · left; refine ⟨hs, fun i => ?_⟩
        cases i with
        | zero => rfl
        | succ i => exact hz i
      · right; refine ⟨α + 1, by simp; omega, hv, fun i hi => ?_⟩
        cases i with
        | zero => rfl
        | succ i => exact hz i (by omega)
    · have hrest : ∀ j, rest.getD j F.zero = F.zero := fun j => h 0 (j + 1) (by omega) ha
      have hs : rest.foldr F.add F.zero = F.zero := by
        rcases ih with ⟨hs, _⟩ | ⟨α, _, hv, _⟩
        · exact hs
        · rw [← hv]; exact hrest α
      right; refine ⟨0, by simp, ?_, fun i hi => ?_⟩
      · rw [hs, F.add_zero]; rfl
      · cases i with
        | zero => exact absurd rfl hi
        | succ i => exact hrest i

theorem ofFin_inj {q r : Fin F.card} (h : F.ofFin q = F.ofFin r) : q = r := by
  rw [← F.toFin_ofFin q, ← F.toFin_ofFin r, h]

theorem finCount_le_card (P : Fin F.card → Bool) : finCount F.card P ≤ F.card := by
  have := finCount_mono (N := F.card) (P := P) (Q := fun _ => true) (fun _ _ => rfl)
  rwa [finCount_const_true] at this

/-- For `C_0 ≠ 1`, each `χ` has at most one `ν` with `Z = 0`. -/
theorem fiber_le_one_of_sum_ne_one (u : List E) (hs : u.foldr F.add F.zero ≠ F.one) (q : Fin F.card) :
    finCount F.card (fun r => scalarResidual F u (F.ofFin q) (F.ofFin r) == F.zero) ≤ 1 := by
  apply finCount_le_one_of_unique
  intro r1 r2 h1 h2
  have hne : F.sub (u.foldr F.add F.zero) F.one ≠ F.zero := fun h0 => hs (eq_of_sub_eq_zero F h0)
  exact ofFin_inj F (linear_unique F hne (beq_iff_eq.mp h1) (beq_iff_eq.mp h2))

/-- **Completeness**: `e_α` gives `Z = 0` at every challenge pair. -/
theorem scalar_one_hot_complete (K α : Nat) (hα : α < K) (χ ν : E) :
    scalarResidual F (oneHot F K α F.one) χ ν = F.zero := by
  have hc := (one_hot_sketch_complete F K α hα F.one χ).2
  rw [foldr_add_oneHot] at hc
  unfold scalarResidual
  rw [foldr_add_oneHot, sub_self F, zero_mul F, zero_add F, hc]

/-- **Soundness**: if `u` (length `K ≥ 1`) is not a unit vector, at most `(2K - 1) |F|` challenge pairs give
    `Z = 0`, i.e. probability `≤ (2K - 1) / |F|` over independent uniform `χ, ν`. -/
theorem scalar_one_hot_sound (h2 : F.add F.one F.one ≠ F.zero) (K : Nat) (u : List E) (hlen : u.length = K)
    (hK : 1 ≤ K) (hnot : ¬ IsUnitVec F u K) :
    pairCount F (fun q r => scalarResidual F u (F.ofFin q) (F.ofFin r) == F.zero) ≤ (2 * K - 1) * F.card := by
  unfold pairCount
  by_cases htwo : ∃ i j, i < j ∧ u.getD i F.zero ≠ F.zero ∧ u.getD j F.zero ≠ F.zero
  · obtain ⟨i, j, hij, hi, hj⟩ := htwo
    let root : Fin F.card → Bool := fun q =>
      F.sub (F.mul (evalPoly F u (F.ofFin q)) (evalPoly F u (F.ofFin q)))
        (F.mul F.one (evalPoly F u (F.mul (F.ofFin q) (F.ofFin q)))) == F.zero
    have hroots : finCount F.card root ≤ 2 * K - 2 :=
      one_hot_sketch_soundness F h2 F.one K u hlen hK i j hij hi hj
    have hfib : ∀ q, finCount F.card (fun r => scalarResidual F u (F.ofFin q) (F.ofFin r) == F.zero) ≤
        (if root q then F.card else 1) := by
      intro q
      by_cases hq : root q = true
      · simp only [hq, ↓reduceIte]; exact finCount_le_card F _
      · simp only [hq, Bool.false_eq_true, ↓reduceIte]
        by_cases hs : u.foldr F.add F.zero = F.one
        · have hnz : F.sub (F.mul (evalPoly F u (F.ofFin q)) (evalPoly F u (F.ofFin q)))
              (F.mul F.one (evalPoly F u (F.mul (F.ofFin q) (F.ofFin q)))) ≠ F.zero :=
            fun h0 => hq (beq_iff_eq.mpr h0)
          have : finCount F.card (fun r => scalarResidual F u (F.ofFin q) (F.ofFin r) == F.zero) = 0 := by
            have hfalse : ∀ r, (scalarResidual F u (F.ofFin q) (F.ofFin r) == F.zero) = false := by
              intro r
              apply beq_eq_false_iff_ne.mpr
              unfold scalarResidual
              rw [hs, sub_self F, zero_mul F, zero_add F]
              exact hnz
            have := finCount_mono (N := F.card) (P := fun r => scalarResidual F u (F.ofFin q) (F.ofFin r) == F.zero)
              (Q := fun _ => false) (fun r hr => by rw [hfalse r] at hr; exact hr)
            have h0 := finCount_false F.card
            omega
          omega
        · exact fiber_le_one_of_sum_ne_one F u hs q
    calc sumFin F.card (fun q => finCount F.card (fun r => scalarResidual F u (F.ofFin q) (F.ofFin r) == F.zero))
        ≤ sumFin F.card (fun q => if root q then F.card else 1) := sumFin_le _ _ _ hfib
      _ ≤ F.card * finCount F.card root + F.card := sumFin_ite_le F.card F.card root
      _ ≤ F.card * (2 * K - 2) + F.card := Nat.add_le_add_right (Nat.mul_le_mul_left _ hroots) _
      _ = (2 * K - 1) * F.card := by
        rw [Nat.mul_comm F.card, ← Nat.succ_mul]; congr 1; omega
  · have hle : ∀ i j, i < j → u.getD i F.zero ≠ F.zero → u.getD j F.zero = F.zero := by
      intro i j hij hi
      by_cases hj : u.getD j F.zero = F.zero
      · exact hj
      · exact absurd ⟨i, j, hij, hi, hj⟩ htwo
    have hs : u.foldr F.add F.zero ≠ F.one := by
      intro hs1
      rcases le_one_nonzero_split F u hle with ⟨hs0, _⟩ | ⟨α, hα, hv, hz⟩
      · exact F.one_ne_zero (hs1.symm.trans hs0)
      · exact hnot ⟨α, hlen ▸ hα, hv.trans hs1, hz⟩
    calc sumFin F.card (fun q => finCount F.card (fun r => scalarResidual F u (F.ofFin q) (F.ofFin r) == F.zero))
        ≤ sumFin F.card (fun _ => 1) := sumFin_le _ _ _ (fiber_le_one_of_sum_ne_one F u hs)
      _ = F.card * 1 := sumFin_const _ _
      _ ≤ (2 * K - 1) * F.card := by rw [Nat.mul_one]; exact Nat.le_mul_of_pos_left _ (by omega)

end ScalarOneHot

end FinFieldSpec

namespace VectorSpline

open FinFieldSpec

/-- **`Fp61`, `K = 4096`** (the linear spline and RMSNorm rsqrt gates): a non-unit `DPF` output passes the
    scalar check for at most `8191 p61` of the `p61^2` challenge pairs. -/
theorem scalar_one_hot_sound_fp61_k4096 (u : List Fp61) (hlen : u.length = 4096) (hnot : ¬ IsUnitVec fp61Field u 4096) :
    pairCount fp61Field (fun q r => scalarResidual fp61Field u (fp61Field.ofFin q) (fp61Field.ofFin r) == fp61Field.zero)
      ≤ 8191 * p61 :=
  scalar_one_hot_sound fp61Field fp61_two_ne_zero 4096 u hlen (by decide) hnot

/-- **Counterexample**: the blended key `[1 - 5, 5]` of `rejects_unit_sum_is_not_one_hot` sums to one, is not a unit vector,
    and has residual `20 ≠ 0` at `(χ, ν) = (2, 0)`. -/
theorem rejects_scalar_residual_blend :
    blendedUnitCounterexample.foldr fp61Field.add fp61Field.zero = fp61Field.one ∧
    ¬ IsUnitVec fp61Field blendedUnitCounterexample 2 ∧
    scalarResidual fp61Field blendedUnitCounterexample ⟨2, by decide⟩ fp61Field.zero = ⟨20, by decide⟩ := by
  refine ⟨by decide, ?_, by decide⟩
  rintro ⟨α, hα, h1, hz⟩
  have : α = 0 ∨ α = 1 := by omega
  rcases this with rfl | rfl
  · exact absurd (hz 1 (by decide)) (by decide)
  · exact absurd (hz 0 (by decide)) (by decide)

/-- **Counterexample (`ν` term)**: the zero vector (a dealer dealing `β = 0`) has `A(χ)^2 - A(χ^2) = 0` at every `χ`, so the
    sketch alone accepts it at every challenge; its residual is `-ν`, non-zero at `ν = 1`. -/
theorem rejects_zero_vector_needs_nu :
    (∀ χ : Fp61, fp61Field.sub (fp61Field.mul (evalPoly fp61Field [fp61Field.zero, fp61Field.zero] χ)
        (evalPoly fp61Field [fp61Field.zero, fp61Field.zero] χ))
      (fp61Field.mul fp61Field.one (evalPoly fp61Field [fp61Field.zero, fp61Field.zero] (fp61Field.mul χ χ))) = fp61Field.zero) ∧
    ¬ IsUnitVec fp61Field [fp61Field.zero, fp61Field.zero] 2 ∧
    scalarResidual fp61Field [fp61Field.zero, fp61Field.zero] ⟨2, by decide⟩ fp61Field.one ≠ fp61Field.zero := by
  refine ⟨fun χ => ?_, ?_, by decide⟩
  · simp only [evalPoly]
    simp only [fp61Field.add_zero, mul_zero fp61Field, sub_self fp61Field]
  · rintro ⟨α, hα, h1, _⟩
    have : α = 0 ∨ α = 1 := by omega
    rcases this with rfl | rfl <;> exact absurd h1 (by decide)

end VectorSpline

end Hfhss
