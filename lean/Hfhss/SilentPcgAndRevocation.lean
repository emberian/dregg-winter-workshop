import Hfhss.DeepSoundness

/-!
# Silent PCG, Revocable Custody & Rabin Irreducibility of `X^5 - X - 5` over `Fp61`

1. **Irreducibility of `X^5 - X - 5` over `GF(p61)`** (`x5_x_5_irreducible_fp61`), the modulus
   of `B61Ext5` / `Fp61Ext5`. A monic quintic that factors has a monic factor of degree 1 or 2,
   so it suffices to exclude both:
   - *no root*: an evaluation homomorphism `ev_a : Fp61Ext5 → Fp61` exists for any root `a`;
     it sends the kernel-checked Rabin-Bezout identity `u_1 (X^p - X) = 1`
     (`fp61Ext5_rabin_bezout_certs`) to `u_1(a) (a^p - a) = 1`, contradicting Fermat `a^p = a`.
   - *no quadratic factor*: a factor `X^2 + bX + c` without roots makes
     `K = GF(p61)[U]/(U^2 + bU + c)` a field with `|K| = p61^2` (`mkQuadFieldFp61`), `U` is a
     root of `X^5 - X - 5` in `K`, and `ev_U` sends `u_2 (X^{p^2} - X) = 1` to
     `u_2(U) (U^{p^2} - U) = 1`, contradicting `U^{p^2} = U` in `K`.
   All ring algebra runs through a `Lean.Grind.CommRing` structure built from `FinFieldSpec`.
2. **Silent PCG homomorphism**: the sparse Ring-LPN expansion `x(e) = Σ_k a_k e_k` is additive
   and scalar-linear in the noise (MAC'd noise expands to MAC'd output), and the replicated
   (CNF) ownership rule of `crates/dark-pcg-custody/src/silent_pcg.rs` assembles additive shares
   of `x`, `α x` and `x y` whose sums are exact.
3. **Revocable custody**: revocation (`agg - t*` plus a zero-sharing refresh) reconstructs to
   the sum over the remaining episodes, i.e. exactly the fresh enrollment without the target,
   and zero-sharing refresh is uniform: between any two sharings of the same value there is
   exactly one zero-sharing.
-/

namespace Hfhss
namespace SilentPcg

open Lean.Grind

attribute [local instance] Semiring.natCast Ring.intCast

/-! ## 1. A `Lean.Grind.CommRing` structure on every `FinFieldSpec` -/

section RingOfSpec

variable {E : Type} [DecidableEq E] (F : FinFieldSpec E)

def natE : Nat → E
  | 0 => F.zero
  | n + 1 => F.add (natE n) F.one

def intE : Int → E
  | .ofNat n => natE F n
  | .negSucc n => F.neg (natE F (n + 1))

theorem spec_neg_zero : F.neg F.zero = F.zero := by
  have h := F.add_neg F.zero
  rw [F.zero_add] at h
  exact h

theorem spec_neg_neg (a : E) : F.neg (F.neg a) = a := by
  apply F.add_left_cancel (a := F.neg a)
  rw [F.add_neg, F.neg_add]

/-- `FinFieldSpec` as a commutative ring for `grind`: `+ * - ^` are the spec's operations. -/
@[instance_reducible] def toCommRing : Lean.Grind.CommRing E where
  add := F.add
  mul := F.mul
  neg := F.neg
  sub := F.sub
  natCast := ⟨natE F⟩
  ofNat := fun n => ⟨natE F n⟩
  intCast := ⟨intE F⟩
  nsmul := ⟨fun n x => F.mul (natE F n) x⟩
  zsmul := ⟨fun i x => F.mul (intE F i) x⟩
  npow := ⟨fun x n => FinFieldSpec.pow F x n⟩
  add_zero := F.add_zero
  add_comm := F.add_comm
  add_assoc := F.add_assoc
  mul_assoc := F.mul_assoc
  mul_one := fun a => by
    show F.mul a (F.add F.zero F.one) = a
    rw [F.zero_add, F.mul_one]
  one_mul := fun a => by
    show F.mul (F.add F.zero F.one) a = a
    rw [F.zero_add, F.one_mul]
  left_distrib := F.left_distrib
  right_distrib := F.right_distrib
  zero_mul := F.zero_mul
  mul_zero := F.mul_zero
  pow_zero := fun a => by
    show F.one = F.add F.zero F.one
    rw [F.zero_add]
  pow_succ := fun a n => F.mul_comm a _
  ofNat_succ := fun n => by
    show F.add (natE F n) F.one = F.add (natE F n) (F.add F.zero F.one)
    rw [F.zero_add]
  ofNat_eq_natCast := fun _ => rfl
  nsmul_eq_natCast_mul := fun _ _ => rfl
  neg_add_cancel := F.neg_add
  sub_eq_add_neg := F.sub_eq_add_neg
  neg_zsmul := fun i a => by
    show F.mul (intE F (-i)) a = F.neg (F.mul (intE F i) a)
    rw [← F.neg_mul]
    congr 1
    match i with
    | .ofNat 0 => exact (spec_neg_zero F).symm
    | .ofNat (n + 1) => rfl
    | .negSucc n => exact (spec_neg_neg F _).symm
  zsmul_natCast_eq_nsmul := fun _ _ => rfl
  intCast_ofNat := fun _ => rfl
  intCast_neg := fun i => by
    show intE F (-i) = F.neg (intE F i)
    match i with
    | .ofNat 0 => exact (spec_neg_zero F).symm
    | .ofNat (n + 1) => rfl
    | .negSucc n => exact (spec_neg_neg F _).symm
  mul_comm := F.mul_comm

theorem spec_add_eq (a b : E) : F.add a b = (letI := toCommRing F; a + b) := rfl
theorem spec_mul_eq (a b : E) : F.mul a b = (letI := toCommRing F; a * b) := rfl
theorem spec_sub_eq (a b : E) : F.sub a b = (letI := toCommRing F; a - b) := rfl
theorem spec_zero_eq : F.zero = (letI := toCommRing F; (0 : E)) := rfl
theorem spec_natE_eq (n : Nat) : natE F n = (letI := toCommRing F; ((n : Nat) : E)) := rfl
theorem spec_one_eq : F.one = (letI := toCommRing F; (1 : E)) := by
  show F.one = F.add F.zero F.one
  rw [F.zero_add]

end RingOfSpec

/-! ## 2. Evaluation of `Fp61Ext5` at a root of `X^5 - X - 5` -/

section Eval

variable {E : Type} [CommRing E]

/-- `α` is a root of `X^5 - X - 5`. -/
def IsQuinticRoot (α : E) : Prop := α ^ 5 = α + 5

/-- `ev α c = c_0 + c_1 α + c_2 α^2 + c_3 α^3 + c_4 α^4`. -/
def ev (α : E) (c : Fp61Ext5) : E :=
  (c.c0.val : E) + (c.c1.val : E) * α + (c.c2.val : E) * α ^ 2 + (c.c3.val : E) * α ^ 3 +
    (c.c4.val : E) * α ^ 4

theorem cast_mod (hchar : ((p61 : Nat) : E) = 0) (n : Nat) : (((n % p61 : Nat)) : E) = (n : E) := by
  have h := Nat.div_add_mod n p61
  have hc : ((p61 * (n / p61) + n % p61 : Nat) : E) = (n : E) := by rw [h]
  rw [Semiring.natCast_add, Semiring.natCast_mul, hchar] at hc
  grind

theorem cast_sub_of_lt (hchar : ((p61 : Nat) : E) = 0) {y : Nat} (hy : y ≤ p61) :
    (((p61 - y : Nat)) : E) = -(y : E) := by
  have hc : ((p61 - y + y : Nat) : E) = ((p61 : Nat) : E) := by rw [Nat.sub_add_cancel hy]
  rw [Semiring.natCast_add, hchar] at hc
  grind

theorem ev_mul (hchar : ((p61 : Nat) : E) = 0) (α : E) (hα : α ^ 5 = α + 5) (u v : Fp61Ext5) :
    ev α (mulFp61Ext5 u v) = ev α u * ev α v := by
  unfold ev mulFp61Ext5
  simp only [cast_mod hchar, Semiring.natCast_add, Semiring.natCast_mul]
  have h5 : ((5 : Nat) : E) = 5 := (Semiring.ofNat_eq_natCast 5).symm
  rw [h5]
  grind

theorem ev_one : ev (E := E) α oneFp61Ext5 = 1 := by
  unfold ev oneFp61Ext5
  simp only [Semiring.natCast_zero, Semiring.natCast_one]
  grind

theorem ev_genX : ev (E := E) α genXFp61Ext5 = α := by
  unfold ev genXFp61Ext5
  simp only [Semiring.natCast_zero, Semiring.natCast_one]
  grind

theorem cast_fp61_add (hchar : ((p61 : Nat) : E) = 0) (x y : Fp61) :
    ((fp61Field.add x y).val : E) = (x.val : E) + (y.val : E) := by
  show (((x.val + y.val) % p61 : Nat) : E) = _
  rw [cast_mod hchar, Semiring.natCast_add]

theorem cast_fp61_neg (hchar : ((p61 : Nat) : E) = 0) (x : Fp61) :
    ((fp61Field.neg x).val : E) = -(x.val : E) := by
  show (((p61 - x.val) % p61 : Nat) : E) = _
  rw [cast_mod hchar, cast_sub_of_lt hchar (Nat.le_of_lt x.isLt)]

theorem ev_sub (hchar : ((p61 : Nat) : E) = 0) (α : E) (a b : Fp61Ext5) :
    ev α (subFp61Ext5 a b) = ev α a - ev α b := by
  unfold ev subFp61Ext5 addFp61Ext5 negFp61Ext5
  simp only [cast_fp61_add hchar, cast_fp61_neg hchar]
  grind

theorem pow_two_mul (x : E) : ∀ k : Nat, (x * x) ^ k = x ^ (2 * k)
  | 0 => by rw [Nat.mul_zero, Semiring.pow_zero, Semiring.pow_zero]
  | k + 1 => by
    rw [Semiring.pow_succ, pow_two_mul x k, show 2 * (k + 1) = 2 * k + 1 + 1 by omega,
      Semiring.pow_succ, Semiring.pow_succ]
    grind

theorem ev_pow (hchar : ((p61 : Nat) : E) = 0) (α : E) (hα : α ^ 5 = α + 5) :
    ∀ (fuel : Nat) (base : Fp61Ext5) (e : Nat), e < 2 ^ fuel →
      ev α (powExt5Fuel fuel base e) = ev α base ^ e
  | 0, base, e, he => by
    have : e = 0 := by rw [Nat.pow_zero] at he; omega
    subst this
    rw [Semiring.pow_zero]
    exact ev_one
  | fuel + 1, base, e, he => by
    unfold powExt5Fuel
    by_cases h0 : e = 0
    · subst h0
      simp only [BEq.rfl, ↓reduceIte, Semiring.pow_zero]
      exact ev_one
    · have hne : (e == 0) = false := by simp [h0]
      have hlt : e / 2 < 2 ^ fuel := by rw [Nat.pow_succ] at he; omega
      have ih := ev_pow hchar α hα fuel (mulFp61Ext5 base base) (e / 2) hlt
      rw [ev_mul hchar α hα] at ih
      by_cases hodd : e % 2 = 1
      · have hb : (e % 2 == 1) = true := by simp [hodd]
        simp only [hne, hb, Bool.false_eq_true, ↓reduceIte]
        rw [ev_mul hchar α hα, ih, pow_two_mul,
          show e = 2 * (e / 2) + 1 by omega, Semiring.pow_succ]
        simp only [show (2 * (e / 2) + 1) / 2 = e / 2 by omega]
        grind
      · have hb : (e % 2 == 1) = false := by simp [hodd]
        simp only [hne, hb, Bool.false_eq_true, ↓reduceIte]
        rw [ih, pow_two_mul, show 2 * (e / 2) = e by omega]

/-- Any root of `X^5 - X - 5` in a ring of characteristic `p61` with `1 ≠ 0` and a Frobenius-type
    identity `α^e = α` contradicts a Rabin-Bezout certificate `u (X^e - X) = 1` in `Fp61Ext5`. -/
theorem no_root_of_rabin_cert (hchar : ((p61 : Nat) : E) = 0) (hone : (1 : E) ≠ 0)
    (α : E) (hα : IsQuinticRoot α) (fuel e : Nat) (he : e < 2 ^ fuel) (hfrob : α ^ e = α)
    (u : Fp61Ext5)
    (hcert : mulFp61Ext5 u (subFp61Ext5 (powExt5Fuel fuel genXFp61Ext5 e) genXFp61Ext5) =
      oneFp61Ext5) : False := by
  unfold IsQuinticRoot at hα
  have h := congrArg (ev α) hcert
  rw [ev_mul hchar α hα, ev_sub hchar, ev_pow hchar α hα fuel _ e he, ev_genX, hfrob, ev_one] at h
  apply hone
  rw [← h]
  grind

end Eval

/-! ## 3. Monic factor equations and the root lemmas they force -/

/-- `X^5 + (p - A1) X + (p - A0) = (X + r)(X^4 + h3 X^3 + h2 X^2 + h1 X + h0)` over `GF(p61)`,
    coefficientwise (`A1 = 1, A0 = 5` is `X^5 - X - 5`). -/
def MonicLinearFactorization (A1 A0 r h0 h1 h2 h3 : Nat) : Prop :=
  (h3 + r) % p61 = 0 ∧ (h2 + r * h3) % p61 = 0 ∧ (h1 + r * h2) % p61 = 0 ∧
    (h0 + r * h1 + A1) % p61 = 0 ∧ (r * h0 + A0) % p61 = 0

/-- `X^5 + (p - A1) X + (p - A0) = (X^2 + bX + c)(X^3 + g2 X^2 + g1 X + g0)` over `GF(p61)`. -/
def MonicQuadraticFactorization (A1 A0 b c g0 g1 g2 : Nat) : Prop :=
  (g2 + b) % p61 = 0 ∧ (g1 + b * g2 + c) % p61 = 0 ∧ (g0 + b * g1 + c * g2) % p61 = 0 ∧
    (b * g0 + c * g1 + A1) % p61 = 0 ∧ (c * g0 + A0) % p61 = 0

section FactorAlgebra

variable {E : Type} [CommRing E]

theorem cast_eq_zero_of_mod (hchar : ((p61 : Nat) : E) = 0) {n : Nat} (h : n % p61 = 0) :
    (n : E) = 0 := by
  rw [← cast_mod hchar, h, Semiring.natCast_zero]

theorem quintic_root_of_quadratic_factor (hchar : ((p61 : Nat) : E) = 0) {b c g0 g1 g2 : Nat}
    (h : MonicQuadraticFactorization 1 5 b c g0 g1 g2) (α : E) (hq : α ^ 2 + (b : E) * α + (c : E) = 0) :
    IsQuinticRoot α := by
  unfold IsQuinticRoot
  obtain ⟨h4, h3, h2, h1, h0⟩ := h
  have e4 := cast_eq_zero_of_mod hchar h4
  have e3 := cast_eq_zero_of_mod hchar h3
  have e2 := cast_eq_zero_of_mod hchar h2
  have e1 := cast_eq_zero_of_mod hchar h1
  have e0 := cast_eq_zero_of_mod hchar h0
  simp only [Semiring.natCast_add, Semiring.natCast_mul, Semiring.natCast_one] at e4 e3 e2 e1 e0
  have h5 : ((5 : Nat) : E) = 5 := (Semiring.ofNat_eq_natCast 5).symm
  rw [h5] at e0
  have hprod : (α ^ 2 + (b : E) * α + (c : E)) *
      (α ^ 3 + (g2 : E) * α ^ 2 + (g1 : E) * α + (g0 : E)) = 0 := by rw [hq]; grind
  grind

theorem quintic_root_of_linear_factor (hchar : ((p61 : Nat) : E) = 0) {r h0 h1 h2 h3 : Nat}
    (h : MonicLinearFactorization 1 5 r h0 h1 h2 h3) : IsQuinticRoot (-(r : E)) := by
  unfold IsQuinticRoot
  obtain ⟨k4, k3, k2, k1, k0⟩ := h
  have e4 := cast_eq_zero_of_mod hchar k4
  have e3 := cast_eq_zero_of_mod hchar k3
  have e2 := cast_eq_zero_of_mod hchar k2
  have e1 := cast_eq_zero_of_mod hchar k1
  have e0 := cast_eq_zero_of_mod hchar k0
  simp only [Semiring.natCast_add, Semiring.natCast_mul, Semiring.natCast_one] at e4 e3 e2 e1 e0
  have h5 : ((5 : Nat) : E) = 5 := (Semiring.ofNat_eq_natCast 5).symm
  rw [h5] at e0
  grind

theorem root_of_nat_eq (hchar : ((p61 : Nat) : E) = 0) (a : Nat) (h : (a ^ 5) % p61 = (a + 5) % p61) :
    IsQuinticRoot (a : E) := by
  unfold IsQuinticRoot
  have hc := congrArg (fun n : Nat => (n : E)) h
  simp only [cast_mod hchar, Semiring.natCast_pow, Semiring.natCast_add] at hc
  rw [hc, (Semiring.ofNat_eq_natCast 5).symm]

end FactorAlgebra

/-! ## 4. `Fp61` and `GF(p61)[U]/(U^2 + bU + c)` as `Lean.Grind.CommRing`s -/

theorem natE_fp61 : ∀ n : Nat, natE fp61Field n = ⟨n % p61, Nat.mod_lt _ p61_pos⟩
  | 0 => rfl
  | n + 1 => by
    apply Fin.ext
    show ((natE fp61Field n).val + 1 % p61) % p61 = (n + 1) % p61
    rw [natE_fp61 n]
    simp only []
    have h1 : 1 % p61 = 1 := by rw [p61_eq_dec]
    rw [h1, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]

section Fp61Ring

local instance fp61Ring : CommRing Fp61 := toCommRing fp61Field

theorem fp61_char : ((p61 : Nat) : Fp61) = 0 := by
  show natE fp61Field p61 = natE fp61Field 0
  rw [natE_fp61, natE_fp61]
  apply Fin.ext
  simp

theorem fp61_one_ne_zero : (1 : Fp61) ≠ 0 := by
  show natE fp61Field 1 ≠ natE fp61Field 0
  rw [natE_fp61, natE_fp61]
  intro h
  have := congrArg Fin.val h
  simp only [Nat.zero_mod] at this
  rw [p61_eq_dec] at this
  omega

/-- `X^5 - X - 5` has no root in `Fp61` (Rabin degree-1 certificate). -/
theorem fp61_no_quintic_root (α : Fp61) (hα : IsQuinticRoot α) : False :=
  no_root_of_rabin_cert fp61_char fp61_one_ne_zero α hα 64 p61
    (by rw [p61_eq_dec]; omega) (FinFieldSpec.pow_card_eq_self fp61Field α) rabinBezoutU1
    fp61Ext5_rabin_bezout_certs.2.1

end Fp61Ring

/-- `a^5 ≢ a + 5 (mod p61)` for every natural `a`. -/
theorem x5_x_5_no_root_mod_p61 (a : Nat) : (a ^ 5) % p61 ≠ (a + 5) % p61 := by
  intro h
  exact fp61_no_quintic_root _ (@root_of_nat_eq Fp61 (toCommRing fp61Field) fp61_char a h)

/-! ## 5. The quadratic extension `K = GF(p61)[U]/(U^2 + bU + c)` for a rootless factor -/

/-- The no-root hypothesis of `mkQuadFieldFp61` for `U^2 + bU + c`. -/
def QuadNoRoot (b c : Nat) : Prop :=
  ∀ x : Fp61, fp61Field.add (fp61Field.mul x x)
    (fp61Field.add (fp61Field.mul (natE fp61Field b) x) (natE fp61Field c)) ≠ fp61Field.zero

def quadK (b c : Nat) (hno : QuadNoRoot b c) : FinFieldSpec QuadFp61 :=
  mkQuadFieldFp61 (natE fp61Field b) (natE fp61Field c) hno

theorem natE_quad (b c : Nat) (hno : QuadNoRoot b c) :
    ∀ n : Nat, natE (quadK b c hno) n = ⟨natE fp61Field n, fp61Field.zero⟩
  | 0 => rfl
  | n + 1 => by
    show (quadK b c hno).add (natE (quadK b c hno) n) (quadK b c hno).one = _
    rw [natE_quad b c hno n]
    show (⟨fp61Field.add (natE fp61Field n) fp61Field.one,
      fp61Field.add fp61Field.zero fp61Field.zero⟩ : QuadFp61) = _
    rw [fp61Field.add_zero]
    rfl

theorem fp61_natE_char : natE fp61Field p61 = natE fp61Field 0 := by
  rw [natE_fp61, natE_fp61]
  apply Fin.ext
  simp

section QuadAlgebra

variable {E : Type} [CommRing E]

/-- Multiplication of `GF[U]/(U^2 + bU + c)` on coordinate pairs, as `mkQuadFieldFp61` defines it. -/
def quadMul (b c : E) (u v : E × E) : E × E :=
  (u.1 * v.1 - c * (u.2 * v.2), (u.1 * v.2 + u.2 * v.1) - b * (u.2 * v.2))

def quadAdd (u v : E × E) : E × E := (u.1 + v.1, u.2 + v.2)

theorem quadU_is_root (b c z o : E) (hz : z = 0) (ho : o = 1) :
    quadAdd (quadAdd (quadMul b c (z, o) (quadMul b c (z, o) (o, z))) (quadMul b c (b, z) (z, o)))
      (c, z) = (z, z) := by
  subst hz ho
  unfold quadAdd quadMul
  simp only [Prod.mk.injEq]
  constructor <;> grind

theorem quad_sq_of_mul (x b c : E) (hx : x * x + (b * x + c) = 0) : x ^ 2 + b * x + c = 0 := by
  grind

end QuadAlgebra

theorem quad_root_U (b c : Nat) (hno : QuadNoRoot b c) :
    letI : CommRing QuadFp61 := toCommRing (quadK b c hno)
    (⟨fp61Field.zero, fp61Field.one⟩ : QuadFp61) ^ 2 +
      (b : QuadFp61) * ⟨fp61Field.zero, fp61Field.one⟩ + (c : QuadFp61) = 0 := by
  let F := fp61Field
  let K := quadK b c hno
  have hmul : ∀ u v : QuadFp61, K.mul u v =
      ⟨F.sub (F.mul u.a0 v.a0) (F.mul (natE F c) (F.mul u.a1 v.a1)),
       F.sub (F.add (F.mul u.a0 v.a1) (F.mul u.a1 v.a0)) (F.mul (natE F b) (F.mul u.a1 v.a1))⟩ :=
    fun _ _ => rfl
  have hadd : ∀ u v : QuadFp61, K.add u v = ⟨F.add u.a0 v.a0, F.add u.a1 v.a1⟩ := fun _ _ => rfl
  show K.add (K.add (FinFieldSpec.pow K ⟨F.zero, F.one⟩ 2)
      (K.mul (natE K b) ⟨F.zero, F.one⟩)) (natE K c) = natE K 0
  simp only [FinFieldSpec.pow]
  rw [natE_quad, natE_quad, natE_quad]
  have hk1 : K.one = ⟨F.one, F.zero⟩ := rfl
  rw [hk1]
  simp only [hmul, hadd, QuadFp61.mk.injEq]
  have g := @quadU_is_root Fp61 (toCommRing fp61Field) (natE F b) (natE F c) F.zero F.one rfl
    (spec_one_eq F)
  exact ⟨congrArg Prod.fst g, congrArg Prod.snd g⟩

/-- `X^5 - X - 5` has no monic quadratic factor over `GF(p61)` (Rabin degree-2 certificate). -/
theorem x5_x_5_no_quadratic_factor {b c g0 g1 g2 : Nat}
    (h : MonicQuadraticFactorization 1 5 b c g0 g1 g2) : False := by
  by_cases hno : QuadNoRoot b c
  · letI : CommRing QuadFp61 := toCommRing (quadK b c hno)
    have hchar : ((p61 : Nat) : QuadFp61) = 0 := by
      show natE (quadK b c hno) p61 = natE (quadK b c hno) 0
      rw [natE_quad, natE_quad, fp61_natE_char]
    have hone : (1 : QuadFp61) ≠ 0 := by
      show natE (quadK b c hno) 1 ≠ natE (quadK b c hno) 0
      rw [natE_quad, natE_quad, natE_fp61, natE_fp61]
      intro hq
      have := congrArg (fun u : QuadFp61 => u.a0.val) hq
      simp only [Nat.zero_mod] at this
      rw [p61_eq_dec] at this
      omega
    exact no_root_of_rabin_cert hchar hone _ (quintic_root_of_quadratic_factor hchar h _
        (quad_root_U b c hno)) 128 (p61 * p61) (by rw [p61_eq_dec]; omega)
      (FinFieldSpec.pow_card_eq_self (quadK b c hno) _) rabinBezoutU2
      fp61Ext5_rabin_bezout_certs.2.2
  · have hx : ∃ x : Fp61, fp61Field.add (fp61Field.mul x x)
        (fp61Field.add (fp61Field.mul (natE fp61Field b) x) (natE fp61Field c)) = fp61Field.zero := by
      apply Classical.byContradiction
      intro hne
      exact hno (fun x hx => hne ⟨x, hx⟩)
    obtain ⟨x, hx⟩ := hx
    exact fp61_no_quintic_root x
      (@quintic_root_of_quadratic_factor Fp61 (toCommRing fp61Field) fp61_char _ _ _ _ _ h x
        (@quad_sq_of_mul Fp61 (toCommRing fp61Field) x _ _ hx))

/-- `X^5 - X - 5` has no monic linear factor over `GF(p61)`. -/
theorem x5_x_5_no_linear_factor {r h0 h1 h2 h3 : Nat}
    (h : MonicLinearFactorization 1 5 r h0 h1 h2 h3) : False := by
  exact fp61_no_quintic_root _ (@quintic_root_of_linear_factor Fp61 (toCommRing fp61Field) fp61_char _ _ _ _ _ h)

/-- **Irreducibility of `X^5 - X - 5` over `GF(p61)`.** A monic quintic splits as (1, 4),
    (2, 3), (3, 2) or (4, 1); each split has a monic factor of degree 1 or 2 (the
    factorization equations are symmetric in the two factors), and neither exists. -/
theorem x5_x_5_irreducible_fp61 :
    (∀ r h0 h1 h2 h3, ¬ MonicLinearFactorization 1 5 r h0 h1 h2 h3) ∧
    (∀ b c g0 g1 g2, ¬ MonicQuadraticFactorization 1 5 b c g0 g1 g2) :=
  ⟨fun _ _ _ _ _ h => x5_x_5_no_linear_factor h, fun _ _ _ _ _ h => x5_x_5_no_quadratic_factor h⟩

/-- `#falsifier`: the same predicates are inhabited for the reducible `X^5 - X = X (X^4 - 1)`
    `= (X^2 - 1)(X^3 + X)`, so they are not vacuous. -/
theorem rejects_x5_minus_x_factors :
    MonicLinearFactorization 1 0 0 (p61 - 1) 0 0 0 ∧
    MonicQuadraticFactorization 1 0 0 (p61 - 1) 0 1 0 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩⟩ <;> simp only [p61_eq_dec] <;> rfl

/-! ## 6. Silent PCG: linear expansion, CNF assembly, Beaver and sacrifice identities

`R` stands for the ring in which the custodians compute (`F_p61[X]/(X^N + 1)` or its CRT slots,
with MAC keys in an extension containing it); everything below holds in any commutative ring. -/

section Pcg

variable {R : Type} [CommRing R]

/-- Dual Ring-LPN expansion with `c = 4` compression polynomials and `a_0 = 1`
    (`PublicParams::expand_noise`). -/
def lpnExpand (a1 a2 a3 : R) (e : Fin 4 → R) : R :=
  e 0 + a1 * e 1 + a2 * e 2 + a3 * e 3

theorem lpnExpand_add (a1 a2 a3 : R) (e e' : Fin 4 → R) :
    lpnExpand a1 a2 a3 (fun k => e k + e' k) = lpnExpand a1 a2 a3 e + lpnExpand a1 a2 a3 e' := by
  unfold lpnExpand; grind

/-- MAC'd noise expands to MAC'd output: `x(α e) = α x(e)`. -/
theorem lpnExpand_smul (a1 a2 a3 α : R) (e : Fin 4 → R) :
    lpnExpand a1 a2 a3 (fun k => α * e k) = α * lpnExpand a1 a2 a3 e := by
  unfold lpnExpand; grind

/-- Replicated values: `v j = x_{S_j}` for the pair `S_j = {j, j+1}`; custodian `i` holds
    `v i` and `v (i - 1)`. Three parties, indices `0, 1, 2`. -/
def recon (v : Fin 3 → R) : R := v 0 + v 1 + v 2

/-- Pseudorandom zero-sharing from pairwise values: `ρ_i = F(S_i) - F(S_{i-1})`. -/
def pairZero (f : Fin 3 → R) : Fin 3 → R := fun i => f i - f (i + 2)

theorem pairZero_sum (f : Fin 3 → R) : recon (pairZero f) = 0 := by
  unfold recon pairZero
  simp only [show (0 : Fin 3) + 2 = 2 from rfl, show (1 : Fin 3) + 2 = 0 from rfl,
    show (2 : Fin 3) + 2 = 1 from rfl]
  grind

/-- Every zero-sharing arises from pairwise values (so uniform pairwise seeds give a
    uniform zero-sharing), and the pairwise values are determined up to a common constant. -/
theorem pairZero_surjective (ρ : Fin 3 → R) (hρ : recon ρ = 0) :
    pairZero (fun i => if i = 0 then 0 else if i = 1 then ρ 1 else ρ 1 + ρ 2) = ρ := by
  unfold recon at hρ
  funext i
  unfold pairZero
  match i with
  | ⟨0, _⟩ => simp; grind
  | ⟨1, _⟩ => simp; grind
  | ⟨2, _⟩ => simp; grind

theorem pairZero_kernel (f g : Fin 3 → R) (h : pairZero f = pairZero g) :
    f 1 - g 1 = f 0 - g 0 ∧ f 2 - g 2 = f 0 - g 0 := by
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  unfold pairZero at h1 h2
  simp only [show (1 : Fin 3) + 2 = 0 from rfl, show (2 : Fin 3) + 2 = 1 from rfl] at h1 h2
  constructor <;> grind

/-- Custodian `i`'s additive share of `x y` (`CustodianPcg::triples`): it owns the products
    `(S_i, S_i)`, `(S_{i-1}, S_i)`, `(S_i, S_{i-1})`. -/
def prodShare (x y ρ : Fin 3 → R) (i : Fin 3) : R :=
  x i * y i + x (i + 2) * y i + x i * y (i + 2) + ρ i

/-- The ownership rule partitions all nine cross terms: shares reconstruct to `x y`. -/
theorem prodShare_recon (x y ρ : Fin 3 → R) (hρ : recon ρ = 0) :
    recon (prodShare x y ρ) = recon x * recon y := by
  unfold recon at hρ ⊢
  unfold prodShare
  simp only [show (0 : Fin 3) + 2 = 2 from rfl, show (1 : Fin 3) + 2 = 0 from rfl,
    show (2 : Fin 3) + 2 = 1 from rfl]
  grind

/-- MAC shares are the same rule with `α = Σ α_{S_j}` in place of `y`. -/
theorem macShare_recon (α x ζ : Fin 3 → R) (hζ : recon ζ = 0) :
    recon (prodShare α x ζ) = recon α * recon x :=
  prodShare_recon α x ζ hζ

/-- Additive shares of `x`: custodian `i` contributes `x_{S_i}`. -/
theorem additive_share_recon (x : Fin 3 → R) : recon (fun i => x i) = recon x := rfl

/-- Batched SPDZ MAC check: `Σ_i (m_i - α_i v) = (Σ m_i) - (Σ α_i) v`, zero iff the opened `v`
    carries the MAC `α v`. -/
theorem mac_check_sum (m α : Fin 3 → R) (v : R) :
    recon (fun i => m i - α i * v) = recon m - recon α * v := by
  unfold recon; grind

/-- Sacrifice relation: with `ε = r x - x'`, `δ = y - y'`, the opened check value is
    `r Δ - Δ'` where `Δ = z - x y`, `Δ' = z' - x' y'`; it vanishes for correct triples and
    detects `Δ ≠ 0` except for the single `r = Δ' / Δ`. -/
theorem sacrifice_value (r x y z x' y' z' : R) :
    r * z - z' - r * (y - y') * x - (r * x - x') * y + (r * x - x') * (y - y') =
      r * (z - x * y) - (z' - x' * y') := by
  grind

end Pcg

/-! ## 7. Beaver dot products over vectors -/

section Dot

variable {R : Type} [CommRing R]

def dotN : Nat → (Nat → R) → (Nat → R) → R
  | 0, _, _ => 0
  | n + 1, u, v => dotN n u v + u n * v n

theorem dotN_add_left (n : Nat) (u u' v : Nat → R) :
    dotN n (fun k => u k + u' k) v = dotN n u v + dotN n u' v := by
  induction n with
  | zero => simp only [dotN]; grind
  | succ n ih => simp only [dotN, ih]; grind

theorem dotN_add_right (n : Nat) (u v v' : Nat → R) :
    dotN n u (fun k => v k + v' k) = dotN n u v + dotN n u v' := by
  induction n with
  | zero => simp only [dotN]; grind
  | succ n ih => simp only [dotN, ih]; grind

/-- Beaver dot product: `<q, t> = <x, y> + <x, δ> + <ε, y> + <ε, δ>` for `ε = q - x`, `δ = t - y`. -/
theorem beaver_dot (n : Nat) (q t x y : Nat → R) :
    dotN n q t = dotN n x y + dotN n x (fun k => t k - y k) + dotN n (fun k => q k - x k) y +
      dotN n (fun k => q k - x k) (fun k => t k - y k) := by
  induction n with
  | zero => simp only [dotN]; grind
  | succ n ih => simp only [dotN, ih]; grind

/-- Score shares of the custody query reconstruct to `<q, t>` when the dot-triple shares
    `z_i` reconstruct to `<Σ x_i, Σ y_i>` (`Custodian::query`). -/
theorem query_score_recon (n : Nat) (x y : Fin 3 → Nat → R) (z : Fin 3 → R) (q t : Nat → R)
    (hz : recon z = dotN n (fun k => x 0 k + x 1 k + x 2 k) (fun k => y 0 k + y 1 k + y 2 k)) :
    let X := fun k => x 0 k + x 1 k + x 2 k
    let Y := fun k => y 0 k + y 1 k + y 2 k
    let ε := fun k => q k - X k
    let δ := fun k => t k - Y k
    recon (fun i => z i + dotN n (x i) δ + dotN n ε (y i) + (if i = 0 then dotN n ε δ else 0)) =
      dotN n q t := by
  intro X Y ε δ
  rw [beaver_dot n q t X Y]
  unfold recon at hz ⊢
  simp only [Fin.isValue, ite_true, show ((1 : Fin 3) = 0) = False from by decide,
    show ((2 : Fin 3) = 0) = False from by decide, ite_false]
  have hx : dotN n X δ = dotN n (x 0) δ + dotN n (x 1) δ + dotN n (x 2) δ := by
    show dotN n (fun k => x 0 k + x 1 k + x 2 k) δ = _
    rw [dotN_add_left, dotN_add_left]
  have hy : dotN n ε Y = dotN n ε (y 0) + dotN n ε (y 1) + dotN n ε (y 2) := by
    show dotN n ε (fun k => y 0 k + y 1 k + y 2 k) = _
    rw [dotN_add_right, dotN_add_right]
  have hε : (dotN n (fun k => q k - X k) fun k => t k - Y k) = dotN n ε δ := rfl
  have hXY : dotN n X Y = z 0 + z 1 + z 2 := hz.symm
  rw [hx, hy, hε, hXY]
  grind

end Dot

/-! ## 8. Revocable custody: exact counterfactual erasure and refresh uniformity -/

section Custody

variable {R : Type} [CommRing R]

/-- Aggregate share vector of a list of per-episode share triples. -/
def aggShare : List (Fin 3 → R) → Fin 3 → R
  | [] => fun _ => 0
  | s :: rest => fun i => s i + aggShare rest i

theorem recon_aggShare_cons (s : Fin 3 → R) (L : List (Fin 3 → R)) :
    recon (aggShare (s :: L)) = recon s + recon (aggShare L) := by
  unfold recon; simp only [aggShare]; grind

theorem recon_aggShare_append (L1 L2 : List (Fin 3 → R)) :
    recon (aggShare (L1 ++ L2)) = recon (aggShare L1) + recon (aggShare L2) := by
  induction L1 with
  | nil => unfold recon; simp only [List.nil_append, aggShare]; grind
  | cons s L ih => rw [List.cons_append, recon_aggShare_cons, recon_aggShare_cons, ih]; grind

/-- Two share lists reconstructing episode-by-episode to the same templates. -/
def SameTemplates : List (Fin 3 → R) → List (Fin 3 → R) → Prop
  | [], [] => True
  | s :: L, s' :: L' => recon s = recon s' ∧ SameTemplates L L'
  | _, _ => False

theorem recon_aggShare_of_same : ∀ (L L' : List (Fin 3 → R)), SameTemplates L L' →
    recon (aggShare L) = recon (aggShare L')
  | [], [], _ => rfl
  | s :: L, s' :: L', ⟨h, hL⟩ => by
    rw [recon_aggShare_cons, recon_aggShare_cons, h, recon_aggShare_of_same L L' hL]
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim

/-- **Exact counterfactual erasure** (`Custodian::revoke`): the aggregate after removing the
    target share `st` and adding a zero-sharing `ρ` reconstructs to exactly the aggregate of
    any fresh enrollment `F1 ++ F2` of the remaining templates (`L1 ++ L2`). -/
theorem revoke_eq_fresh_enroll (L1 L2 F1 F2 : List (Fin 3 → R)) (st ρ : Fin 3 → R)
    (hρ : recon ρ = 0) (h1 : SameTemplates L1 F1) (h2 : SameTemplates L2 F2) :
    recon (fun i => aggShare (L1 ++ st :: L2) i - st i + ρ i) = recon (aggShare (F1 ++ F2)) := by
  have hA := recon_aggShare_append L1 (st :: L2)
  rw [recon_aggShare_cons] at hA
  have hB := recon_aggShare_append F1 F2
  rw [← recon_aggShare_of_same L1 F1 h1, ← recon_aggShare_of_same L2 F2 h2] at hB
  unfold recon at hA hB hρ ⊢
  grind

/-- Refreshed episode shares keep their templates: `recon (s + ρ) = recon s`. -/
theorem refresh_preserves (s ρ : Fin 3 → R) (hρ : recon ρ = 0) :
    recon (fun i => s i + ρ i) = recon s := by
  unfold recon at hρ ⊢; grind

/-- **Zero-share refresh uniformity**: between any two sharings `s`, `s'` of the same value there
    is exactly one zero-sharing `ρ` with `s + ρ = s'`. Hence a uniform zero-sharing makes the
    refreshed shares a uniform sharing of the value, independent of the shares before. -/
theorem refresh_unique (s s' : Fin 3 → R) (h : recon s = recon s') :
    (recon (fun i => s' i - s i) = 0 ∧ ∀ i, s i + (s' i - s i) = s' i) ∧
    ∀ ρ : Fin 3 → R, (∀ i, s i + ρ i = s' i) → ρ = fun i => s' i - s i := by
  refine ⟨⟨?_, fun i => by grind⟩, fun ρ hρ => funext fun i => ?_⟩
  · unfold recon at h ⊢; grind
  · have := hρ i; grind

/-- Enrollment through a public masked opening: shares `r_i + [i = 0] (t - r)` reconstruct to `t`. -/
theorem enroll_recon (r : Fin 3 → R) (t : R) :
    recon (fun i => r i + (if i = 0 then t - recon r else 0)) = t := by
  unfold recon
  simp only [Fin.isValue, ite_true, show ((1 : Fin 3) = 0) = False from by decide,
    show ((2 : Fin 3) = 0) = False from by decide, ite_false]
  grind

/-- Fingerprint proof soundness core: the owner's check `Σ_i φ(Δ_i) = 0` for a linear `φ`
    equals `φ(Σ_i Δ_i)`, which is `φ(0) = 0` exactly when the state deltas reconstruct to zero. -/
theorem fingerprint_sum (φ : R → R) (hφ : ∀ a b, φ (a + b) = φ a + φ b) (Δ : Fin 3 → R) :
    φ (Δ 0) + φ (Δ 1) + φ (Δ 2) = φ (recon Δ) := by
  unfold recon; rw [hφ, hφ]

/-- `#falsifier`: a refresh vector that is not a zero-sharing moves the reconstructed value. -/
theorem rejects_refresh_needs_zero_sum :
    recon (R := Int) (fun i => (0 : Int) + (if i = 0 then 1 else 0)) ≠ recon (R := Int) (fun _ => 0) := by
  decide

/-- **Pair-known SPDZ authentication** (`CustodianPcg::pair_known_auth`): for pair `S_j = {j, j+1}`,
    `j` holds `(v, (α_{S_j} + α_{S_{j-1}}) v)` and `j+1` holds `(0, α_{S_{j+1}} v)`. The value
    shares reconstruct to `v` and the MAC shares reconstruct to `α v = (α_0 + α_1 + α_2) v`. -/
theorem pair_known_auth_recon (α : Fin 3 → R) (v : R) :
    recon (fun i : Fin 3 => if i = 0 then v else 0) = v ∧
    recon (fun i : Fin 3 =>
      if i = 0 then (α 0 + α 2) * v else if i = 1 then α 1 * v else 0) = recon α * v := by
  constructor
  · unfold recon; simp only [Fin.isValue, ite_true,
      show ((1 : Fin 3) = 0) = False from by decide,
      show ((2 : Fin 3) = 0) = False from by decide, ite_false]; grind
  · unfold recon; simp only [Fin.isValue, ite_true,
      show ((1 : Fin 3) = 0) = False from by decide,
      show ((2 : Fin 3) = 0) = False from by decide,
      show ((2 : Fin 3) = 1) = False from by decide, ite_false]; grind

/-- **Authenticated replicated masked opening** (`Owner::query` / `PlasticOwner::query`): given
    the custodian-MAC-checked public masked score `u = s + (r_0 + r_1 + r_2)` and the pairwise
    replicated mask components `(r_0, r_1, r_2)` verified by the owner across pairs, subtracting
    `r_0 + r_1 + r_2` recovers `s` exactly without revealing `α`. -/
theorem replicated_masked_open_recon (s : R) (r : Fin 3 → R) :
    (s + recon r) - recon r = s := by
  unfold recon; grind

/-- Scalar right-pullout for `dotN`: `Σ_i c_i (u_i s) = (Σ_i c_i u_i) s`. -/
theorem dotN_scale_right (m : Nat) (c u : Nat → R) (s : R) :
    dotN m c u * s = dotN m c (fun i => u i * s) := by
  induction m with
  | zero => simp only [dotN]; grind
  | succ m ih => simp only [dotN]; rw [← ih]; grind

/-- **Compact rank-1 query equivalence** (`verifiable_unlearn`): storing rank-1 factors `(U_e, V_e)`
    and evaluating `(c · U_e)(V_e · q)` equals the dense quadratic form `c^T (U_e V_e^T) q`. -/
theorem rank1_bilinear_eq_dense (n : Nat) (c u v q : Nat → R) :
    dotN n c u * dotN n v q = dotN n c (fun i => u i * dotN n v q) :=
  dotN_scale_right n c u (dotN n v q)

end Custody

/-! ## 9. Axiom audit -/

/-- info: 'Hfhss.SilentPcg.x5_x_5_irreducible_fp61' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms x5_x_5_irreducible_fp61

/-- info: 'Hfhss.SilentPcg.x5_x_5_no_root_mod_p61' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms x5_x_5_no_root_mod_p61

/-- info: 'Hfhss.SilentPcg.lpnExpand_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms lpnExpand_add

/-- info: 'Hfhss.SilentPcg.lpnExpand_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms lpnExpand_smul

/-- info: 'Hfhss.SilentPcg.pairZero_surjective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms pairZero_surjective

/-- info: 'Hfhss.SilentPcg.prodShare_recon' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms prodShare_recon

/-- info: 'Hfhss.SilentPcg.sacrifice_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms sacrifice_value

/-- info: 'Hfhss.SilentPcg.query_score_recon' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms query_score_recon

/-- info: 'Hfhss.SilentPcg.revoke_eq_fresh_enroll' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms revoke_eq_fresh_enroll

/-- info: 'Hfhss.SilentPcg.refresh_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms refresh_unique

/-- info: 'Hfhss.SilentPcg.enroll_recon' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms enroll_recon

/-- info: 'Hfhss.SilentPcg.pair_known_auth_recon' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms pair_known_auth_recon

/-- info: 'Hfhss.SilentPcg.replicated_masked_open_recon' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms replicated_masked_open_recon

/-- info: 'Hfhss.SilentPcg.rank1_bilinear_eq_dense' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rank1_bilinear_eq_dense

/-- info: 'Hfhss.SilentPcg.rejects_x5_minus_x_factors' depends on axioms: [propext] -/
#guard_msgs in
#print axioms rejects_x5_minus_x_factors

end SilentPcg
end Hfhss
