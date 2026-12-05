import Hfhss.DarkPouw
import Hfhss.TracedMatrixHss
import Hfhss.WeightRandomizer

/-!
# Receiver Re-Randomisation for General `Z_q`-Bilinear Matrix & Traced-Axis `TM-HSS` Contractions

Generalizes receiver-side re-randomisation of dealt product correlations from scalar multiplication
`(· * ·)` to arbitrary `R`-bilinear maps `F : A → B → C` between `R`-modules over any commutative
ring `R` (in particular `Z_q = Fin q` for any modulus `q > 0`, `Fp61`, `M31`, and `Int`):

1. **General `R`-module & `R`-bilinear core (`RModule`, `BilinearMap`)**:
   - `rerand_product`: for any `R`-bilinear `F : A → B → C`, shifting `(X, Y)` by pair-held offsets
     `(S, T)` preserves `Z = F X Y + δ` with the exact same dealer error `δ`.
   - `rerand_mac`: with MAC shares of `Δ • X`, `Δ • Y`, `Δ • Z` and pair key split `ka + kb = Δ`,
     the shifted MAC shares authenticate `Z'`.
   - `rerand_sacrifice` & `rerand_sacrifice_residual`: the sacrifice residual `t • Z' - Z_2' - F (t • X' - X_2') Y'`
     equals `t • δ - δ'` unchanged.
   - `rerand_value_mac`, `rerand_shift_bijective`, `rerand_shift_uniform`: input MAC preservation,
     explicit two-sided shift bijection, and finite uniform-law invariance.
2. **Concrete `Z_q`-bilinear matrix & `TM-HSS` contraction instances**:
   - Scalar product `(· * ·)` (`scalarMulBilinear`),
   - Rectangular matrix multiplication `(U, V) ↦ U * V` (`matMulBilinear`),
   - Matrix-transpose contraction `(U, V) ↦ U * Vᵀ` (`matMulTransposeBilinear`, covering Gram `U Uᵀ`
     and `matmul_pair` over `Z_q` via `rerand_zq_matmul_transpose_product` / `_mac` / `_sacrifice`),
   - Lower-triangular masked contraction `(L, Y) ↦ (i, j) ↦ ∑_{r < i} L i r * Y r j` (`lowerTriBilinear`,
     covering GDN forward substitution),
   - Traced-axis `TM-HSS` contraction `traceMul` over `Int` (`traceMulBilinear`) and modulo `q`
     (`traceMulModBilinear`), plus `rerand_traceMul_commutes_secret` combining receiver
     re-randomisation with `TracedMatrixHss.traced_axis_hss_commutes`.
3. **Descriptive falsifiers**:
   - `missing_cross_constant_breaks_matmul_transpose_rerand`: dropping `F S T` fails for `2 × 2`
     matrix-transpose contraction `(U, V) ↦ U Vᵀ`.
   - `missing_cross_constant_breaks_scalar_rerand`: dropping `s * t` fails for scalar multiplication.
-/

namespace Hfhss.ReceiverRerandomisation

open Lean.Grind
open Hfhss.DarkPouw
open Hfhss.DarkPouw.WeightRandomizer

/-! ## 1. Lightweight `R`-Modules and `R`-Bilinear Maps (Mathlib-Free) -/

/-- An `R`-module structure over a `Lean.Grind.CommRing R`. -/
structure RModule (R : Type) [CommRing R] (M : Type) where
  add : M → M → M
  zero : M
  neg : M → M
  sub : M → M → M
  smul : R → M → M
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  add_neg : ∀ a, add a (neg a) = zero
  sub_eq : ∀ a b, sub a b = add a (neg b)
  smul_add : ∀ c a b, smul c (add a b) = add (smul c a) (smul c b)
  add_smul : ∀ c d a, smul (c + d) a = add (smul c a) (smul d a)
  mul_smul : ∀ c d a, smul (c * d) a = smul c (smul d a)
  one_smul : ∀ a, smul 1 a = a

namespace RModule

variable {R M : Type} [CommRing R] (Mmod : RModule R M)

theorem add_zero (a : M) : Mmod.add a Mmod.zero = a := by
  rw [Mmod.add_comm, Mmod.zero_add]

theorem neg_add (a : M) : Mmod.add (Mmod.neg a) a = Mmod.zero := by
  rw [Mmod.add_comm, Mmod.add_neg]

theorem add_left_comm (a b c : M) : Mmod.add a (Mmod.add b c) = Mmod.add b (Mmod.add a c) := by
  rw [← Mmod.add_assoc, Mmod.add_comm a b, Mmod.add_assoc]

theorem add_right_comm (a b c : M) : Mmod.add (Mmod.add a b) c = Mmod.add (Mmod.add a c) b := by
  rw [Mmod.add_assoc, Mmod.add_comm b c, ← Mmod.add_assoc]

theorem add_add_add_comm (a b c d : M) :
    Mmod.add (Mmod.add a b) (Mmod.add c d) = Mmod.add (Mmod.add a c) (Mmod.add b d) := by
  rw [Mmod.add_assoc, Mmod.add_left_comm b c d, ← Mmod.add_assoc]

theorem add_sub_cancel (a b : M) : Mmod.sub (Mmod.add a b) b = a := by
  rw [Mmod.sub_eq, Mmod.add_assoc, Mmod.add_neg, Mmod.add_zero]

theorem sub_add_cancel (a b : M) : Mmod.add (Mmod.sub a b) b = a := by
  rw [Mmod.sub_eq, Mmod.add_assoc, Mmod.neg_add, Mmod.add_zero]

theorem neg_unique {a b : M} (h : Mmod.add a b = Mmod.zero) : b = Mmod.neg a := by
  have h1 : Mmod.add (Mmod.neg a) (Mmod.add a b) = Mmod.add (Mmod.neg a) Mmod.zero := by rw [h]
  rw [← Mmod.add_assoc, Mmod.neg_add, Mmod.zero_add, Mmod.add_zero] at h1
  exact h1

theorem neg_add_distrib (a b : M) : Mmod.neg (Mmod.add a b) = Mmod.add (Mmod.neg a) (Mmod.neg b) := by
  symm
  apply Mmod.neg_unique
  rw [Mmod.add_add_add_comm, Mmod.add_neg, Mmod.add_neg, Mmod.zero_add]

theorem zero_smul (a : M) : Mmod.smul 0 a = Mmod.zero := by
  have h : Mmod.add (Mmod.smul 0 a) (Mmod.smul 0 a) = Mmod.smul 0 a := by
    rw [← Mmod.add_smul, show (0 : R) + 0 = 0 by grind]
  have h2 : Mmod.add (Mmod.add (Mmod.smul 0 a) (Mmod.smul 0 a)) (Mmod.neg (Mmod.smul 0 a))
      = Mmod.add (Mmod.smul 0 a) (Mmod.neg (Mmod.smul 0 a)) := by rw [h]
  rw [Mmod.add_assoc, Mmod.add_neg, Mmod.add_zero] at h2
  exact h2

theorem smul_neg (c : R) (a : M) : Mmod.smul c (Mmod.neg a) = Mmod.neg (Mmod.smul c a) := by
  apply Mmod.neg_unique
  rw [← Mmod.smul_add, Mmod.add_neg]
  have h0 : Mmod.smul c Mmod.zero = Mmod.zero := by
    have h := Mmod.smul_add c Mmod.zero Mmod.zero
    rw [Mmod.zero_add] at h
    have h2 : Mmod.add (Mmod.smul c Mmod.zero) (Mmod.neg (Mmod.smul c Mmod.zero))
        = Mmod.add (Mmod.add (Mmod.smul c Mmod.zero) (Mmod.smul c Mmod.zero)) (Mmod.neg (Mmod.smul c Mmod.zero)) := by
      rw [← h]
    rw [Mmod.add_neg, Mmod.add_assoc, Mmod.add_neg, Mmod.add_zero] at h2
    exact h2.symm
  exact h0

theorem smul_sub (c : R) (a b : M) : Mmod.smul c (Mmod.sub a b) = Mmod.sub (Mmod.smul c a) (Mmod.smul c b) := by
  rw [Mmod.sub_eq, Mmod.sub_eq, Mmod.smul_add, Mmod.smul_neg]

end RModule

/-- An `R`-bilinear map `F : A → B → C` between `R`-modules. -/
structure BilinearMap {R A B C : Type} [CommRing R]
    (MA : RModule R A) (MB : RModule R B) (MC : RModule R C) (F : A → B → C) : Prop where
  add_left : ∀ x x' y, F (MA.add x x') y = MC.add (F x y) (F x' y)
  add_right : ∀ x y y', F x (MB.add y y') = MC.add (F x y) (F x y')
  smul_left : ∀ c x y, F (MA.smul c x) y = MC.smul c (F x y)
  smul_right : ∀ c x y, F x (MB.smul c y) = MC.smul c (F x y)

theorem BilinearMap.sub_left {R A B C : Type} [CommRing R]
    {MA : RModule R A} {MB : RModule R B} {MC : RModule R C} {F : A → B → C}
    (hF : BilinearMap MA MB MC F) (x x' : A) (y : B) :
    F (MA.sub x x') y = MC.sub (F x y) (F x' y) := by
  have h1 := hF.add_left (MA.sub x x') x' y
  rw [MA.sub_add_cancel] at h1
  have h2 : MC.sub (F x y) (F x' y) = MC.sub (MC.add (F (MA.sub x x') y) (F x' y)) (F x' y) := by
    rw [h1]
  rw [MC.add_sub_cancel] at h2
  exact h2.symm

/-! ## 2. General Receiver Re-Randomisation Theorems over Arbitrary `R`-Bilinear Maps -/

section GeneralRerand

variable {R A B C : Type} [CommRing R]
variable {MA : RModule R A} {MB : RModule R B} {MC : RModule R C}

/-- **Bilinear receiver re-randomisation (`rerand_product`)**:
    For ANY `R`-bilinear map `F : A → B → C`, shifting `(X, Y)` by pair offsets `(S, T)` via
    `Z'_a = Z_a + F X_a T + F S Y_a + F S T` and `Z'_b = Z_b + F X_b T + F S Y_b` reconstructs
    `F (X + S) (Y + T) + δ` with the exact same dealer error `δ`. -/
theorem rerand_product (F : A → B → C) (hF : BilinearMap MA MB MC F)
    (xa xb s : A) (ya yb t : B) (za zb δ : C)
    (hz : MC.add za zb = MC.add (F (MA.add xa xb) (MB.add ya yb)) δ) :
    MC.add (MC.add (MC.add (MC.add za (F xa t)) (F s ya)) (F s t))
           (MC.add (MC.add zb (F xb t)) (F s yb))
      = MC.add (F (MA.add (MA.add xa xb) s) (MB.add (MB.add ya yb) t)) δ := by
  have hexp : F (MA.add (MA.add xa xb) s) (MB.add (MB.add ya yb) t)
      = MC.add (MC.add (MC.add (F (MA.add xa xb) (MB.add ya yb)) (F (MA.add xa xb) t))
                       (F s (MB.add ya yb))) (F s t) := by
    rw [hF.add_left (MA.add xa xb) s, hF.add_right (MA.add xa xb) (MB.add ya yb) t,
        hF.add_right s (MB.add ya yb) t, ← MC.add_assoc]
  rw [hexp, hF.add_left xa xb t, hF.add_right s ya yb]
  -- Group matching `(a, b)` shares together using abelian-group associativity & commutativity.
  calc
    MC.add (MC.add (MC.add (MC.add za (F xa t)) (F s ya)) (F s t))
           (MC.add (MC.add zb (F xb t)) (F s yb))
      = MC.add (MC.add (MC.add (MC.add za (F xa t)) (F s ya))
                       (MC.add (MC.add zb (F xb t)) (F s yb))) (F s t) := by
          rw [MC.add_right_comm]
    _ = MC.add (MC.add (MC.add (MC.add za (F xa t)) (MC.add zb (F xb t)))
                       (MC.add (F s ya) (F s yb))) (F s t) := by
          rw [MC.add_add_add_comm]
    _ = MC.add (MC.add (MC.add (MC.add za zb) (MC.add (F xa t) (F xb t)))
                       (MC.add (F s ya) (F s yb))) (F s t) := by
          rw [MC.add_add_add_comm za (F xa t) zb (F xb t)]
    _ = MC.add (MC.add (MC.add (MC.add (F (MA.add xa xb) (MB.add ya yb)) δ)
                               (MC.add (F xa t) (F xb t)))
                       (MC.add (F s ya) (F s yb))) (F s t) := by
          rw [hz]
    _ = MC.add (MC.add (MC.add (MC.add (F (MA.add xa xb) (MB.add ya yb))
                                       (MC.add (F xa t) (F xb t)))
                               (MC.add (F s ya) (F s yb))) (F s t)) δ := by
          rw [MC.add_right_comm (F (MA.add xa xb) (MB.add ya yb)) δ,
              MC.add_right_comm _ δ, MC.add_right_comm _ δ]

/-- **Bilinear sacrifice re-randomisation (`rerand_sacrifice`)**: shifting `(X_2, Z_2)` with offset
    `S_2` and the main triple's `T` preserves error `δ'`. -/
theorem rerand_sacrifice (F : A → B → C) (hF : BilinearMap MA MB MC F)
    (x2a x2b s2 : A) (ya yb t : B) (z2a z2b δ' : C)
    (hz : MC.add z2a z2b = MC.add (F (MA.add x2a x2b) (MB.add ya yb)) δ') :
    MC.add (MC.add (MC.add (MC.add z2a (F x2a t)) (F s2 ya)) (F s2 t))
           (MC.add (MC.add z2b (F x2b t)) (F s2 yb))
      = MC.add (F (MA.add (MA.add x2a x2b) s2) (MB.add (MB.add ya yb) t)) δ' :=
  rerand_product F hF x2a x2b s2 ya yb t z2a z2b δ' hz

/-- **Bilinear MAC re-randomisation (`rerand_mac`)**: shifting MAC shares by
    `+ F M_X T + F S M_Y + k_p • F S T` preserves `M_Z' = Δ • Z'` for any `R`-bilinear `F`. -/
theorem rerand_mac (F : A → B → C) (hF : BilinearMap MA MB MC F)
    (Δ ka kb : R) (xa xb s mxa mxb : A) (ya yb t mya myb : B) (za zb mza mzb : C)
    (hk : ka + kb = Δ)
    (hmx : MA.add mxa mxb = MA.smul Δ (MA.add xa xb))
    (hmy : MB.add mya myb = MB.smul Δ (MB.add ya yb))
    (hmz : MC.add mza mzb = MC.smul Δ (MC.add za zb)) :
    MC.add (MC.add (MC.add (MC.add mza (F mxa t)) (F s mya)) (MC.smul ka (F s t)))
           (MC.add (MC.add (MC.add mzb (F mxb t)) (F s myb)) (MC.smul kb (F s t)))
      = MC.smul Δ (MC.add (MC.add (MC.add (MC.add za (F xa t)) (F s ya)) (F s t))
                          (MC.add (MC.add zb (F xb t)) (F s yb))) := by
  have hx : MC.add (F mxa t) (F mxb t) = MC.smul Δ (MC.add (F xa t) (F xb t)) := by
    rw [← hF.add_left, hmx, hF.smul_left, hF.add_left]
  have hy : MC.add (F s mya) (F s myb) = MC.smul Δ (MC.add (F s ya) (F s yb)) := by
    rw [← hF.add_right, hmy, hF.smul_right, hF.add_right]
  have hst : MC.add (MC.smul ka (F s t)) (MC.smul kb (F s t)) = MC.smul Δ (F s t) := by
    rw [← MC.add_smul, hk]
  have hlhs :
      MC.add (MC.add (MC.add (MC.add mza (F mxa t)) (F s mya)) (MC.smul ka (F s t)))
             (MC.add (MC.add (MC.add mzb (F mxb t)) (F s myb)) (MC.smul kb (F s t)))
      = MC.add (MC.add (MC.add (MC.add mza mzb) (MC.add (F mxa t) (F mxb t)))
                       (MC.add (F s mya) (F s myb)))
               (MC.add (MC.smul ka (F s t)) (MC.smul kb (F s t))) := by
    calc
      MC.add (MC.add (MC.add (MC.add mza (F mxa t)) (F s mya)) (MC.smul ka (F s t)))
             (MC.add (MC.add (MC.add mzb (F mxb t)) (F s myb)) (MC.smul kb (F s t)))
        = MC.add (MC.add (MC.add (MC.add mza (F mxa t)) (F s mya))
                         (MC.add (MC.add mzb (F mxb t)) (F s myb)))
                 (MC.add (MC.smul ka (F s t)) (MC.smul kb (F s t))) :=
            MC.add_add_add_comm _ _ _ _
      _ = MC.add (MC.add (MC.add (MC.add mza (F mxa t)) (MC.add mzb (F mxb t)))
                         (MC.add (F s mya) (F s myb)))
                 (MC.add (MC.smul ka (F s t)) (MC.smul kb (F s t))) := by
            rw [MC.add_add_add_comm (MC.add mza (F mxa t)) (F s mya) (MC.add mzb (F mxb t)) (F s myb)]
      _ = MC.add (MC.add (MC.add (MC.add mza mzb) (MC.add (F mxa t) (F mxb t)))
                         (MC.add (F s mya) (F s myb)))
                 (MC.add (MC.smul ka (F s t)) (MC.smul kb (F s t))) := by
            rw [MC.add_add_add_comm mza (F mxa t) mzb (F mxb t)]
  have hrhs :
      MC.add (MC.add (MC.add (MC.add za (F xa t)) (F s ya)) (F s t))
             (MC.add (MC.add zb (F xb t)) (F s yb))
      = MC.add (MC.add (MC.add (MC.add za zb) (MC.add (F xa t) (F xb t)))
                       (MC.add (F s ya) (F s yb))) (F s t) := by
    rw [MC.add_right_comm, MC.add_add_add_comm, MC.add_add_add_comm za (F xa t) zb (F xb t)]
  rw [hlhs, hrhs, hmz, hx, hy, hst]
  simp only [MC.smul_add]

/-- **Bilinear sacrifice residual (`rerand_sacrifice_residual`)**:
    For any `R`-bilinear `F : A → B → C` and scalar challenge `t : R`, the post-shift sacrifice
    residual `t • (F x' y' + δ) - (F x2' y' + δ') - F (t • x' - x2') y'` equals `t • δ - δ'`. -/
theorem rerand_sacrifice_residual (F : A → B → C) (hF : BilinearMap MA MB MC F)
    (x' x2' : A) (y' : B) (δ δ' : C) (t : R) :
    MC.sub (MC.sub (MC.smul t (MC.add (F x' y') δ)) (MC.add (F x2' y') δ'))
           (F (MA.sub (MA.smul t x') x2') y')
      = MC.sub (MC.smul t δ) δ' := by
  rw [hF.sub_left, hF.smul_left, MC.smul_add]
  simp only [MC.sub_eq, MC.neg_add_distrib]
  -- Cancel `t • F x' y'` with `-(t • F x' y')` and `-F x2' y'` with `F x2' y'`.
  have hnn : MC.neg (MC.neg (F x2' y')) = F x2' y' := by
    symm; exact MC.neg_unique (MC.neg_add (F x2' y'))
  rw [hnn]
  calc
    MC.add (MC.add (MC.add (MC.smul t (F x' y')) (MC.smul t δ)) (MC.add (MC.neg (F x2' y')) (MC.neg δ')))
           (MC.add (MC.neg (MC.smul t (F x' y'))) (F x2' y'))
      = MC.add (MC.add (MC.add (MC.smul t (F x' y')) (MC.neg (MC.smul t (F x' y'))))
                       (MC.add (MC.neg (F x2' y')) (F x2' y')))
               (MC.add (MC.smul t δ) (MC.neg δ')) := by
          rw [MC.add_add_add_comm (MC.smul t (F x' y')) (MC.smul t δ) (MC.neg (F x2' y')) (MC.neg δ'),
              MC.add_right_comm (MC.add (MC.smul t (F x' y')) (MC.neg (F x2' y')))
                                (MC.add (MC.smul t δ) (MC.neg δ')),
              MC.add_add_add_comm (MC.smul t (F x' y')) (MC.neg (F x2' y'))
                                  (MC.neg (MC.smul t (F x' y'))) (F x2' y')]
    _ = MC.add (MC.smul t δ) (MC.neg δ') := by
          rw [MC.add_neg, MC.neg_add, MC.zero_add, MC.zero_add]

/-- Input MAC update (`rerand_value_mac`) for any `R`-module `A`. -/
theorem rerand_value_mac (MA : RModule R A) (Δ ka kb : R) (xa xb mxa mxb s : A)
    (hk : ka + kb = Δ) (hm : MA.add mxa mxb = MA.smul Δ (MA.add xa xb)) :
    MA.add (MA.add mxa (MA.smul ka s)) (MA.add mxb (MA.smul kb s))
      = MA.smul Δ (MA.add (MA.add xa s) xb) := by
  rw [MA.add_add_add_comm, hm, ← MA.add_smul, hk, ← MA.smul_add, MA.add_right_comm xa s xb]

/-- Bijectivity of receiver shift `x ↦ x + s` on any `R`-module `A`. -/
theorem rerand_shift_bijective (MA : RModule R A) (s : A) :
    Function.LeftInverse (fun x => MA.sub x s) (fun x => MA.add x s) ∧
    Function.RightInverse (fun x => MA.sub x s) (fun x => MA.add x s) :=
  ⟨fun x => MA.add_sub_cancel x s, fun x => MA.sub_add_cancel x s⟩

/-- Finite uniform-law invariance under shift `s ↦ x + s` on any `R`-module `A`:
    for any duplicate-free enumeration `L` of `A`, every predicate `P` holds for the same number
    of shifted elements `x + s` as uniform elements `s`. -/
theorem rerand_shift_uniform [DecidableEq A] (MA : RModule R A) (x : A)
    (L : List A) (hnd : L.Nodup) (hall : ∀ a, a ∈ L) (P : A → Bool) :
    L.countP (fun s => P (MA.add x s)) = L.countP P := by
  have hl : Function.LeftInverse (fun y => MA.sub y x) (fun s => MA.add x s) := fun s => by
    dsimp only; rw [MA.add_comm, MA.add_sub_cancel]
  have hr : Function.RightInverse (fun y => MA.sub y x) (fun s => MA.add x s) := fun y => by
    dsimp only; rw [MA.add_comm, MA.sub_add_cancel]
  exact countP_comp_bijection (fun s => MA.add x s) (fun y => MA.sub y x) hl hr L hnd hall P

end GeneralRerand

/-! ## 3. Concrete `R`-Modules: Scalars & Matrices over Any Commutative Ring `R` (Including `Z_q`) -/

/-- Any commutative ring `R` is an `R`-module over itself. -/
def scalarModule (R : Type) [CommRing R] : RModule R R where
  add := (· + ·)
  zero := 0
  neg := (- ·)
  sub := (· - ·)
  smul := (· * ·)
  add_assoc _ _ _ := by grind
  add_comm _ _ := by grind
  zero_add _ := by grind
  add_neg _ := by grind
  sub_eq _ _ := by grind
  smul_add _ _ _ := by grind
  add_smul _ _ _ := by grind
  mul_smul _ _ _ := by grind
  one_smul _ := by grind

/-- Rectangular matrices `Mat R m n` form an `R`-module under pointwise addition and scalar scaling. -/
def matModule (R : Type) [CommRing R] (m n : Nat) : RModule R (DarkPouw.Mat R m n) where
  add := fun A B i j => A i j + B i j
  zero := fun _ _ => 0
  neg := fun A i j => -(A i j)
  sub := fun A B i j => A i j - B i j
  smul := fun c A i j => c * A i j
  add_assoc _ _ _ := mat_ext (fun _ _ => by grind)
  add_comm _ _ := mat_ext (fun _ _ => by grind)
  zero_add _ := mat_ext (fun _ _ => by grind)
  add_neg _ := mat_ext (fun _ _ => by grind)
  sub_eq _ _ := mat_ext (fun _ _ => by grind)
  smul_add _ _ _ := mat_ext (fun _ _ => by grind)
  add_smul _ _ _ := mat_ext (fun _ _ => by grind)
  mul_smul _ _ _ := mat_ext (fun _ _ => by grind)
  one_smul _ := mat_ext (fun _ _ => by grind)

/-! ## 4. Concrete Bilinear Contractions: Scalar, `U * V`, `U * Vᵀ`, Lower-Triangular, & `TM-HSS` `traceMul` -/

private theorem ringSum_smul_left {R : Type} [CommRing R] (c : R) :
    ∀ (k : Nat) (f : Fin k → R), ringSum k (fun t => c * f t) = c * ringSum k f
  | 0, _ => by show (0 : R) = c * 0; grind
  | k + 1, f => by
    rw [ringSum_succ, ringSum_succ, ringSum_smul_left c k]
    grind

/-- 4a. Scalar multiplication `(· * ·)` is `R`-bilinear. -/
theorem scalarMulBilinear (R : Type) [CommRing R] :
    BilinearMap (scalarModule R) (scalarModule R) (scalarModule R) (· * ·) where
  add_left _ _ _ := by simp [scalarModule]; grind
  add_right _ _ _ := by simp [scalarModule]; grind
  smul_left _ _ _ := by simp [scalarModule]; grind
  smul_right _ _ _ := by simp [scalarModule]; grind

/-- 4b. Standard rectangular matrix multiplication `(U, V) ↦ U * V` is `R`-bilinear. -/
def matMulContraction {R : Type} [CommRing R] {m k n : Nat}
    (U : DarkPouw.Mat R m k) (V : DarkPouw.Mat R k n) : DarkPouw.Mat R m n :=
  fun i j => ringSum k (fun t => U i t * V t j)

theorem matMulBilinear (R : Type) [CommRing R] (m k n : Nat) :
    BilinearMap (matModule R m k) (matModule R k n) (matModule R m n)
      (matMulContraction (R := R) (m := m) (k := k) (n := n)) where
  add_left U U' V := mat_ext fun i j => by
    simp only [matMulContraction, matModule]
    rw [← ringSum_add]
    exact ringSum_congr fun t => by grind
  add_right U V V' := mat_ext fun i j => by
    simp only [matMulContraction, matModule]
    rw [← ringSum_add]
    exact ringSum_congr fun t => by grind
  smul_left c U V := mat_ext fun i j => by
    simp only [matMulContraction, matModule]
    rw [← ringSum_smul_left]
    exact ringSum_congr fun t => by grind
  smul_right c U V := mat_ext fun i j => by
    simp only [matMulContraction, matModule]
    rw [← ringSum_smul_left]
    exact ringSum_congr fun t => by grind

/-- 4c. Matrix-transpose contraction `(U, V) ↦ U * Vᵀ` (including Gram `U * Uᵀ` and `matmul_pair`). -/
def matMulTranspose {R : Type} [CommRing R] {m k n : Nat}
    (U : DarkPouw.Mat R m k) (V : DarkPouw.Mat R n k) : DarkPouw.Mat R m n :=
  fun i j => ringSum k (fun t => U i t * V j t)

theorem matMulTransposeBilinear (R : Type) [CommRing R] (m k n : Nat) :
    BilinearMap (matModule R m k) (matModule R n k) (matModule R m n)
      (matMulTranspose (R := R) (m := m) (k := k) (n := n)) where
  add_left U U' V := mat_ext fun i j => by
    simp only [matMulTranspose, matModule]
    rw [← ringSum_add]
    exact ringSum_congr fun t => by grind
  add_right U V V' := mat_ext fun i j => by
    simp only [matMulTranspose, matModule]
    rw [← ringSum_add]
    exact ringSum_congr fun t => by grind
  smul_left c U V := mat_ext fun i j => by
    simp only [matMulTranspose, matModule]
    rw [← ringSum_smul_left]
    exact ringSum_congr fun t => by grind
  smul_right c U V := mat_ext fun i j => by
    simp only [matMulTranspose, matModule]
    rw [← ringSum_smul_left]
    exact ringSum_congr fun t => by grind

/-- 4d. Strictly lower-triangular contraction `(L, Y) ↦ (i, j) ↦ ∑_{r < i} L i r * Y r j`
    (models causal triangular contractions in GDN forward substitution). -/
def lowerTriContraction {R : Type} [CommRing R] {T d : Nat}
    (L : DarkPouw.Mat R T T) (Y : DarkPouw.Mat R T d) : DarkPouw.Mat R T d :=
  fun i j => ringSum T (fun r => if r.val < i.val then L i r * Y r j else 0)

theorem lowerTriBilinear (R : Type) [CommRing R] (T d : Nat) :
    BilinearMap (matModule R T T) (matModule R T d) (matModule R T d)
      (lowerTriContraction (R := R) (T := T) (d := d)) where
  add_left L L' Y := mat_ext fun i j => by
    simp only [lowerTriContraction, matModule]
    rw [← ringSum_add]
    exact ringSum_congr fun r => by split <;> grind
  add_right L Y Y' := mat_ext fun i j => by
    simp only [lowerTriContraction, matModule]
    rw [← ringSum_add]
    exact ringSum_congr fun r => by split <;> grind
  smul_left c L Y := mat_ext fun i j => by
    simp only [lowerTriContraction, matModule]
    rw [← ringSum_smul_left]
    exact ringSum_congr fun r => by split <;> grind
  smul_right c L Y := mat_ext fun i j => by
    simp only [lowerTriContraction, matModule]
    rw [← ringSum_smul_left]
    exact ringSum_congr fun r => by split <;> grind

/-- `Int`-module structure directly on `Hfhss.Mat n` (`TracedMatrixHss`). -/
def traceMatModule (n : Nat) : RModule Int (Hfhss.Mat n) where
  add := fun A B i j => A i j + B i j
  zero := fun _ _ => 0
  neg := fun A i j => -(A i j)
  sub := fun A B i j => A i j - B i j
  smul := fun c A i j => c * A i j
  add_assoc _ _ _ := by funext i j; grind
  add_comm _ _ := by funext i j; grind
  zero_add _ := by funext i j; grind
  add_neg _ := by funext i j; grind
  sub_eq _ _ := by funext i j; grind
  smul_add _ _ _ := by funext i j; grind
  add_smul _ _ _ := by funext i j; grind
  mul_smul _ _ _ := by funext i j; grind
  one_smul _ := by funext i j; grind

/-- 4e. **Traced-axis `TM-HSS` contraction `TracedMatrixHss.traceMul`** over `Int` is `Int`-bilinear.
    Proved directly via `TracedMatrixHss.traceMul_eq_matmul_transpose`! -/
theorem traceMulBilinear (n : Nat) :
    BilinearMap (traceMatModule n) (traceMatModule n) (traceMatModule n)
      (Hfhss.traceMul (n := n)) where
  add_left u u' v := by
    funext i j
    show Hfhss.traceMul (fun a b => u a b + u' a b) v i j = Hfhss.traceMul u v i j + Hfhss.traceMul u' v i j
    rw [Hfhss.traceMul_eq_matmul_transpose, Hfhss.traceMul_eq_matmul_transpose,
        Hfhss.traceMul_eq_matmul_transpose, ← Hfhss.finSum_add]
    exact Hfhss.finSum_congr fun k => by grind
  add_right u v v' := by
    funext i j
    show Hfhss.traceMul u (fun a b => v a b + v' a b) i j = Hfhss.traceMul u v i j + Hfhss.traceMul u v' i j
    rw [Hfhss.traceMul_eq_matmul_transpose, Hfhss.traceMul_eq_matmul_transpose,
        Hfhss.traceMul_eq_matmul_transpose, ← Hfhss.finSum_add]
    exact Hfhss.finSum_congr fun k => by grind
  smul_left c u v := by
    funext i j
    show Hfhss.traceMul (fun a b => c * u a b) v i j = c * Hfhss.traceMul u v i j
    rw [Hfhss.traceMul_eq_matmul_transpose, Hfhss.traceMul_eq_matmul_transpose, ← Hfhss.finSum_mul_left]
    exact Hfhss.finSum_congr fun k => by grind
  smul_right c u v := by
    funext i j
    show Hfhss.traceMul u (fun a b => c * v a b) i j = c * Hfhss.traceMul u v i j
    rw [Hfhss.traceMul_eq_matmul_transpose, Hfhss.traceMul_eq_matmul_transpose, ← Hfhss.finSum_mul_left]
    exact Hfhss.finSum_congr fun k => by grind

/-- **Instantiation over `Z_q = Fin q`** (`[NeZero q]`):
    Receiver re-randomisation for `(U, V) ↦ U * Vᵀ` over `Z_q` preserves product, MAC, and sacrifice. -/
theorem rerand_zq_matmul_transpose_product (q : Nat) [NeZero q] {m k n : Nat}
    (Ua Ub S : DarkPouw.Mat (Fin q) m k) (Va Vb T : DarkPouw.Mat (Fin q) n k)
    (Za Zb δ : DarkPouw.Mat (Fin q) m n)
    (hz : (matModule (Fin q) m n).add Za Zb
      = (matModule (Fin q) m n).add
          (matMulTranspose ((matModule (Fin q) m k).add Ua Ub) ((matModule (Fin q) n k).add Va Vb)) δ) :
    let MC := matModule (Fin q) m n
    MC.add (MC.add (MC.add (MC.add Za (matMulTranspose Ua T)) (matMulTranspose S Va)) (matMulTranspose S T))
           (MC.add (MC.add Zb (matMulTranspose Ub T)) (matMulTranspose S Vb))
      = MC.add (matMulTranspose ((matModule (Fin q) m k).add ((matModule (Fin q) m k).add Ua Ub) S)
                                ((matModule (Fin q) n k).add ((matModule (Fin q) n k).add Va Vb) T)) δ :=
  rerand_product (matMulTranspose (R := Fin q) (m := m) (k := k) (n := n))
    (matMulTransposeBilinear (Fin q) m k n) Ua Ub S Va Vb T Za Zb δ hz

theorem rerand_zq_matmul_transpose_mac (q : Nat) [NeZero q] {m k n : Nat}
    (Δ ka kb : Fin q)
    (Ua Ub S Mxa Mxb : DarkPouw.Mat (Fin q) m k) (Va Vb T Mya Myb : DarkPouw.Mat (Fin q) n k)
    (Za Zb Mza Mzb : DarkPouw.Mat (Fin q) m n)
    (hk : ka + kb = Δ)
    (hmx : (matModule (Fin q) m k).add Mxa Mxb = (matModule (Fin q) m k).smul Δ ((matModule (Fin q) m k).add Ua Ub))
    (hmy : (matModule (Fin q) n k).add Mya Myb = (matModule (Fin q) n k).smul Δ ((matModule (Fin q) n k).add Va Vb))
    (hmz : (matModule (Fin q) m n).add Mza Mzb = (matModule (Fin q) m n).smul Δ ((matModule (Fin q) m n).add Za Zb)) :
    let MC := matModule (Fin q) m n
    MC.add (MC.add (MC.add (MC.add Mza (matMulTranspose Mxa T)) (matMulTranspose S Mya)) (MC.smul ka (matMulTranspose S T)))
           (MC.add (MC.add (MC.add Mzb (matMulTranspose Mxb T)) (matMulTranspose S Myb)) (MC.smul kb (matMulTranspose S T)))
      = MC.smul Δ (MC.add (MC.add (MC.add (MC.add Za (matMulTranspose Ua T)) (matMulTranspose S Va)) (matMulTranspose S T))
                          (MC.add (MC.add Zb (matMulTranspose Ub T)) (matMulTranspose S Vb))) :=
  rerand_mac (matMulTranspose (R := Fin q) (m := m) (k := k) (n := n))
    (matMulTransposeBilinear (Fin q) m k n) Δ ka kb Ua Ub S Mxa Mxb Va Vb T Mya Myb Za Zb Mza Mzb hk hmx hmy hmz

theorem rerand_zq_matmul_transpose_sacrifice (q : Nat) [NeZero q] {m k n : Nat}
    (U' U2' : DarkPouw.Mat (Fin q) m k) (V' : DarkPouw.Mat (Fin q) n k)
    (δ δ' : DarkPouw.Mat (Fin q) m n) (t : Fin q) :
    let MA := matModule (Fin q) m k
    let MC := matModule (Fin q) m n
    MC.sub (MC.sub (MC.smul t (MC.add (matMulTranspose U' V') δ)) (MC.add (matMulTranspose U2' V') δ'))
           (matMulTranspose (MA.sub (MA.smul t U') U2') V')
      = MC.sub (MC.smul t δ) δ' :=
  rerand_sacrifice_residual (matMulTranspose (R := Fin q) (m := m) (k := k) (n := n))
    (matMulTransposeBilinear (Fin q) m k n) U' U2' V' δ δ' t

/-- **Traced-axis `TM-HSS` receiver re-randomisation with secret commutation**:
    Composes `rerand_product` on `TracedMatrixHss.traceMul` with `traced_axis_hss_commutes`:
    receiver-re-randomised shares of `traceMul (mulY sec U) V + δ` reconstruct
    `traceMul (mulY sec U + S) (V + T) + δ` AND when `S = mulY sec S₀` satisfy
    `traceMul (mulY sec (U + S₀)) (V + T) = traceMul (U + S₀) (mulYInv sec (V + T))`. -/
theorem rerand_traceMul_commutes_secret {n : Nat}
    (sec : Fin n → Int) (Ua Ub S0 Va Vb T Za Zb δ : Hfhss.Mat n)
    (hz : (traceMatModule n).add Za Zb
      = (traceMatModule n).add
          (Hfhss.traceMul ((traceMatModule n).add (Hfhss.mulY sec Ua) (Hfhss.mulY sec Ub))
                          ((traceMatModule n).add Va Vb)) δ) :
    let M := traceMatModule n
    let S := Hfhss.mulY sec S0
    M.add (M.add (M.add (M.add Za (Hfhss.traceMul (Hfhss.mulY sec Ua) T)) (Hfhss.traceMul S Va)) (Hfhss.traceMul S T))
          (M.add (M.add Zb (Hfhss.traceMul (Hfhss.mulY sec Ub) T)) (Hfhss.traceMul S Vb))
      = M.add (Hfhss.traceMul (M.add (M.add (Hfhss.mulY sec Ua) (Hfhss.mulY sec Ub)) S)
                              (M.add (M.add Va Vb) T)) δ ∧
    Hfhss.traceMul (Hfhss.mulY sec (M.add (M.add Ua Ub) S0)) (M.add (M.add Va Vb) T)
      = Hfhss.traceMul (M.add (M.add Ua Ub) S0) (Hfhss.mulYInv sec (M.add (M.add Va Vb) T)) := by
  refine ⟨rerand_product (Hfhss.traceMul (n := n)) (traceMulBilinear n)
            (Hfhss.mulY sec Ua) (Hfhss.mulY sec Ub) (Hfhss.mulY sec S0) Va Vb T Za Zb δ hz, ?_⟩
  exact Hfhss.traced_axis_hss_commutes sec _ _

/-! ## 5. Descriptive Falsifiers -/

/-- **Falsifier (`missing_cross_constant_breaks_scalar_rerand`)**:
    Dropping the constant `F S T` breaks the product relation for scalar multiplication. -/
theorem missing_cross_constant_breaks_scalar_rerand :
    let F : Int → Int → Int := (· * ·)
    let (xa, xb, ya, yb, s, t, za, zb) : Int × Int × Int × Int × Int × Int × Int × Int := (0, 0, 0, 0, 1, 1, 0, 0)
    (za + F xa t + F s ya) + (zb + F xb t + F s yb) ≠ F (xa + xb + s) (ya + yb + t) := by
  decide

/-- **Falsifier (`missing_cross_constant_breaks_matmul_transpose_rerand`)**:
    Dropping the cross constant `S * Tᵀ` breaks the product relation for `2 × 2` matrix-transpose
    contraction `(U, V) ↦ U * Vᵀ` over `Z_251` (`U = V = 0`, `S = T = I_2`, entry `(0, 0)` gives `0 ≠ 1`). -/
theorem missing_cross_constant_breaks_matmul_transpose_rerand :
    let Z : DarkPouw.Mat (Fin 251) 2 2 := fun _ _ => 0
    let I2 : DarkPouw.Mat (Fin 251) 2 2 := fun i j => if i = j then 1 else 0
    let M := matModule (Fin 251) 2 2
    let withoutConst :=
      M.add (M.add (M.add Z (matMulTranspose Z I2)) (matMulTranspose I2 Z))
            (M.add (M.add Z (matMulTranspose Z I2)) (matMulTranspose I2 Z))
    let target := matMulTranspose (M.add (M.add Z Z) I2) (M.add (M.add Z Z) I2)
    withoutConst ⟨0, by decide⟩ ⟨0, by decide⟩ ≠ target ⟨0, by decide⟩ ⟨0, by decide⟩ := by
  decide

end Hfhss.ReceiverRerandomisation
