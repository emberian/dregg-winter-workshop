import DsigReal.JauneField
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Field.ZMod

/-!
# `DsigReal.JauneMirror` — Jaune's Jacobian formulas over `FieldElement m`, read in `ZMod n`

Jaune runs `Jacobian.double`, `add`, `mixedAdd`, `ofAffine` and `toAffine` at
`F = FieldElement m`. Their definitions are generic in the field operations, so the same
functions also run at `F = ZMod n`. `mapJ n` reads a Jacobian triple of residues in `ZMod n`
coordinatewise. For `m = n` prime and canonical inputs (`CanonJ`), each formula over residues,
read in `ZMod n`, is the same formula over `ZMod n` (`map_double`, `map_add`, `map_mixedAdd`,
`map_ofAffine`, `map_toAffine`), and its output is canonical again: the branch tests compare
canonical residues, which is comparing them in `ZMod n` (`DsigReal.JauneField.eq_iff`).
-/

namespace DsigReal.JauneMirror

open Jaune (FieldElement)
open Jaune.EllipticCurve (JacobianPoint Jacobian.double Jacobian.add Jacobian.mixedAdd
  Jacobian.ofAffine Jacobian.toAffine Jacobian.infinity Jacobian.isInfinity Jacobian.canonicalize)
open DsigReal.JauneField

set_option autoImplicit false

variable {m : ℕ}

/-- A Jacobian triple of residues, read in `ZMod n`. -/
def mapJ (n : ℕ) (A : JacobianPoint (FieldElement m)) : JacobianPoint (ZMod n) :=
  ⟨fe n A.x, fe n A.y, fe n A.z⟩

/-- An affine point of residues, read in `ZMod n` (the curve parameters are phantom). -/
def mapA (n : ℕ) {a b : FieldElement m} (q : Jaune.EllipticCurve (FieldElement m) a b) :
    Jaune.EllipticCurve (ZMod n) 0 0 :=
  ⟨fe n q.x, fe n q.y⟩

/-- All three coordinates are canonical. -/
def CanonJ (A : JacobianPoint (FieldElement m)) : Prop := Canon A.x ∧ Canon A.y ∧ Canon A.z

@[simp] theorem mapJ_x (n : ℕ) (A : JacobianPoint (FieldElement m)) : (mapJ n A).x = fe n A.x := rfl
@[simp] theorem mapJ_y (n : ℕ) (A : JacobianPoint (FieldElement m)) : (mapJ n A).y = fe n A.y := rfl
@[simp] theorem mapJ_z (n : ℕ) (A : JacobianPoint (FieldElement m)) : (mapJ n A).z = fe n A.z := rfl

variable {n : ℕ} [NeZero m] (hm : m = n)
include hm

omit [NeZero m] in
theorem fe_zero : fe n (0 : FieldElement m) = 0 := by
  subst hm; show ((0 % m : ℕ) : ZMod m) = 0; simp

theorem zero_iff {x : FieldElement m} (hx : Canon x) : x = 0 ↔ fe n x = 0 := by
  rw [← fe_zero hm]
  subst hm
  exact eq_iff hx (canon_ofNat 0)

omit [NeZero m] in
theorem eq_iff' {x y : FieldElement m} (hx : Canon x) (hy : Canon y) : x = y ↔ fe n x = fe n y := by
  subst hm; exact eq_iff hx hy

omit hm in
theorem canon_zero : Canon (0 : FieldElement m) := canon_ofNat 0

omit hm in
theorem canonJ_infinity : CanonJ (Jacobian.infinity : JacobianPoint (FieldElement m)) :=
  ⟨canon_zero, canon_zero, canon_zero⟩

omit [NeZero m] in
theorem map_infinity : mapJ n (Jacobian.infinity : JacobianPoint (FieldElement m)) =
    Jacobian.infinity := by
  simp [mapJ, Jacobian.infinity, fe_zero hm]

theorem map_double {A : JacobianPoint (FieldElement m)} (hA : CanonJ A) :
    mapJ n (Jacobian.double A) = Jacobian.double (mapJ n A) := by
  have hz := zero_iff hm hA.2.2
  have hy := zero_iff hm hA.2.1
  unfold Jacobian.double Jacobian.isInfinity
  by_cases h1 : fe n A.z = 0 <;> by_cases h2 : fe n A.y = 0 <;>
    simp [hz, hy, h1, h2, mapJ, Jacobian.infinity, fe_zero hm, fe_add hm, fe_mul hm, fe_sub hm, fe_lit hm]

omit hm in
theorem canonJ_double (A : JacobianPoint (FieldElement m)) : CanonJ (Jacobian.double A) := by
  unfold Jacobian.double
  split
  · exact canonJ_infinity
  · exact ⟨canon_sub _ _, canon_sub _ _, canon_mul _ _⟩

theorem map_canonicalize {A : JacobianPoint (FieldElement m)} (hA : CanonJ A) :
    mapJ n (Jacobian.canonicalize A) = Jacobian.canonicalize (mapJ n A) := by
  have hz := zero_iff hm hA.2.2
  unfold Jacobian.canonicalize Jacobian.isInfinity
  by_cases h1 : fe n A.z = 0 <;> simp [hz, h1, mapJ, Jacobian.infinity, fe_zero hm]

omit hm in
theorem canonJ_canonicalize {A : JacobianPoint (FieldElement m)} (hA : CanonJ A) :
    CanonJ (Jacobian.canonicalize A) := by
  unfold Jacobian.canonicalize
  split
  · exact canonJ_infinity
  · exact hA

theorem map_add {A B : JacobianPoint (FieldElement m)} (hA : CanonJ A) (hB : CanonJ B) :
    mapJ n (Jacobian.add A B) = Jacobian.add (mapJ n A) (mapJ n B) := by
  have hzA := zero_iff hm hA.2.2
  have hzB := zero_iff hm hB.2.2
  have k1 := eq_iff' hm (canon_mul A.x (B.z * B.z)) (canon_mul B.x (A.z * A.z))
  have k2 := eq_iff' hm (canon_mul (A.y * B.z) (B.z * B.z)) (canon_mul (B.y * A.z) (A.z * A.z))
  simp only [fe_mul hm] at k1 k2
  unfold Jacobian.add Jacobian.isInfinity
  simp only [mapJ_x, mapJ_y, mapJ_z, hzA, hzB, k1, k2, decide_eq_true_eq]
  by_cases h1 : fe n A.z = 0
  · simp only [h1, ↓reduceIte]; exact map_canonicalize hm hB
  by_cases h2 : fe n B.z = 0
  · simp only [h1, h2, ↓reduceIte]; exact map_canonicalize hm hA
  simp only [h1, h2, ↓reduceIte]
  by_cases c1 : fe n A.x * (fe n B.z * fe n B.z) = fe n B.x * (fe n A.z * fe n A.z)
  · simp only [c1, ↓reduceIte]
    by_cases c2 : fe n A.y * fe n B.z * (fe n B.z * fe n B.z) = fe n B.y * fe n A.z * (fe n A.z * fe n A.z)
    · simp only [c2, ↓reduceIte]; exact map_double hm hA
    · simp only [c2, ↓reduceIte]; exact map_infinity hm
  · simp only [c1, ↓reduceIte, mapJ, fe_add hm, fe_mul hm, fe_sub hm]
    congr 1

omit hm in
theorem canonJ_add {A B : JacobianPoint (FieldElement m)} (hA : CanonJ A) (hB : CanonJ B) :
    CanonJ (Jacobian.add A B) := by
  unfold Jacobian.add
  split
  · exact canonJ_canonicalize hB
  split
  · exact canonJ_canonicalize hA
  dsimp only
  split
  · split
    · exact canonJ_double _
    · exact canonJ_infinity
  · exact ⟨canon_sub _ _, canon_sub _ _, canon_mul _ _⟩

theorem map_ofAffine {a b : FieldElement m} {q : Jaune.EllipticCurve (FieldElement m) a b}
    (hx : Canon q.x) (hy : Canon q.y) :
    mapJ n (Jacobian.ofAffine q) = Jacobian.ofAffine (mapA n q) := by
  have h1 := zero_iff hm hx
  have h2 := zero_iff hm hy
  unfold Jacobian.ofAffine
  by_cases e1 : fe n q.x = 0 <;> by_cases e2 : fe n q.y = 0 <;>
    simp [h1, h2, e1, e2, mapJ, mapA, Jacobian.infinity, fe_zero hm, fe_sub hm, fe_lit hm]

omit hm in
theorem canonJ_ofAffine {a b : FieldElement m} {q : Jaune.EllipticCurve (FieldElement m) a b}
    (hx : Canon q.x) (hy : Canon q.y) : CanonJ (Jacobian.ofAffine q) := by
  unfold Jacobian.ofAffine
  split
  · exact canonJ_infinity
  · exact ⟨hx, hy, canon_sub _ _⟩

theorem map_mixedAdd {a b : FieldElement m} {A : JacobianPoint (FieldElement m)}
    {q : Jaune.EllipticCurve (FieldElement m) a b} (hA : CanonJ A) (hx : Canon q.x)
    (hy : Canon q.y) :
    mapJ n (Jacobian.mixedAdd A q) = Jacobian.mixedAdd (mapJ n A) (mapA n q) := by
  have hzA := zero_iff hm hA.2.2
  have hqx := zero_iff hm hx
  have hqy := zero_iff hm hy
  have k1 := eq_iff' hm hA.1 (canon_mul q.x (A.z * A.z))
  have k2 := eq_iff' hm hA.2.1 (canon_mul (q.y * A.z) (A.z * A.z))
  simp only [fe_mul hm] at k1 k2
  unfold Jacobian.mixedAdd Jacobian.isInfinity
  simp only [mapJ_x, mapJ_y, mapJ_z, mapA, hzA, hqx, hqy, k1, k2, decide_eq_true_eq]
  by_cases h1 : fe n A.z = 0
  · simp only [h1, ↓reduceIte]; exact map_ofAffine hm hx hy
  by_cases e : fe n q.x = 0 ∧ fe n q.y = 0
  · simp only [h1, e, and_self, ↓reduceIte]; exact map_canonicalize hm hA
  simp only [h1, e, ↓reduceIte]
  by_cases c1 : fe n A.x = fe n q.x * (fe n A.z * fe n A.z)
  · simp only [c1, ↓reduceIte]
    by_cases c2 : fe n A.y = fe n q.y * fe n A.z * (fe n A.z * fe n A.z)
    · simp only [c2, ↓reduceIte]; exact map_double hm hA
    · simp only [c2, ↓reduceIte]; exact map_infinity hm
  · simp only [c1, ↓reduceIte, mapJ, fe_add hm, fe_mul hm, fe_sub hm]
    congr 1

omit hm in
theorem canonJ_mixedAdd {a b : FieldElement m} {A : JacobianPoint (FieldElement m)}
    {q : Jaune.EllipticCurve (FieldElement m) a b} (hA : CanonJ A) (hx : Canon q.x)
    (hy : Canon q.y) : CanonJ (Jacobian.mixedAdd A q) := by
  unfold Jacobian.mixedAdd
  split
  · exact canonJ_ofAffine hx hy
  split
  · exact canonJ_canonicalize hA
  dsimp only
  split
  · split
    · exact canonJ_double _
    · exact canonJ_infinity
  · exact ⟨canon_sub _ _, canon_sub _ _, canon_sub _ _⟩

theorem map_toAffine [Fact n.Prime] {a b : FieldElement m} {A : JacobianPoint (FieldElement m)}
    (hA : CanonJ A) :
    mapA n (Jacobian.toAffine A : Jaune.EllipticCurve (FieldElement m) a b) =
      Jacobian.toAffine (mapJ n A) := by
  have hp : m.Prime := hm ▸ Fact.out
  have hz := zero_iff hm hA.2.2
  unfold Jacobian.toAffine Jacobian.isInfinity
  simp only [hz, decide_eq_true_eq]
  by_cases h1 : fe n A.z = 0
  · simp only [h1, ↓reduceIte, mapA, mapJ_z, fe_zero hm]
  · simp only [h1, ↓reduceIte, mapA]
    rw [fe_mul hm, fe_mul hm, fe_mul hm, fe_mul hm, fe_mul hm, fe_div hm hp _ hA.2.2, fe_sub hm,
      fe_lit hm, fe_lit hm, div_eq_mul_inv]
    norm_num [h1]

end DsigReal.JauneMirror
