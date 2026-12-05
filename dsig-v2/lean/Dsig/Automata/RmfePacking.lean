import Dsig.Piop.Ext5Inv
import Dsig.BinField.BinExt

/-!
# `Dsig.Automata.RmfePacking` — Cascudo–Cramer–Xing–Yuan RMFE Lane Packing into `Ext5` & `BinExt320`

Constructs normal $(3, 5)$ **Reverse Multiplication-Friendly Embeddings (RMFEs)** (Cascudo, Cramer,
Xing & Yuan, CRYPTO 2018) into both quintic extension fields of `dsig`:
* `Ext5 = Fp61[X] / (X^5 - X - 5)` (`|Ext5| = p61^5 > 2^304`), packing 3 `Fp61` lanes per extension element,
* `BinExt320 = GF2_64[Y] / (Y^5 + Y^2 + 1)` (`|BinExt320| = 2^320`), packing 3 `GF2_64` lanes per extension element.

### Why $(3, 5)$ Interpolation RMFE Never Wraps Modulo the Quintic Modulus
Given distinct evaluation nodes $(0, 1, a) \in F^3$ with certified inverses of $a$ and $a - 1$:
* $\varphi(u_0, u_1, u_2)$ embeds the unique degree-$\le 2$ Lagrange interpolant $P_u(X)$ (`c_3 = c_4 = 0`),
* For any two packed triples $u, v \in F^3$, $\deg(P_u \cdot P_v) \le 4 < 5$, so multiplication in ANY
  monic quintic quotient $F[X]/(m(X))$ produces the **unreduced** 5-coefficient Cauchy product
  $(q_0, q_1, q_2, q_3, q_4)$ with zero modular wrap-around!
* Evaluating $\psi(q)_j = \sum_{i=0}^4 q_i t_j^i$ yields the exact Hadamard product:
  $$\psi(\varphi(u) \cdot_E \varphi(v)) = (u_0 v_0,\; u_1 v_1,\; u_2 v_2)$$
  together with $F$-linearity of $\varphi$ and $\psi$, normality $\varphi(1, 1, 1) = 1_E$, and
  left-invertibility $\psi(\varphi(u)) = u$.

### Application: 3-Lane Packed Automaton Transition & Subset-Absence Certificates
Packs 3 independent small-alphabet NFA path / subset-absence obligations into single `Ext5` or
`BinExt320` SIMD products (`checkPacked3NfaPaths_ext5_sound`, `checkPacked3NfaPaths_binExt_sound`),
with `theorem` falsifiers proving:
1. Overpacking 4 lanes (`deg <= 3`, product degree `6 >= 5`) wraps modulo $X^5 = X + 5$ and breaks
   $\psi(\varphi(u) \cdot \varphi(v)) = u \odot v$ (`falsifier theorem falsifier_overpacked_4lane_wraps_mod_quintic`),
2. Collapsing $\psi$ to a single scalar trace allows cross-lane errors $+1$ and $-1$ to cancel
   (`falsifier theorem falsifier_scalar_trace_projection_cancels_lane_errors`).
-/

namespace Dsig.Automata

open Dsig.Piop
open Dsig.BinField
open CommRingOps LawfulCommRing

set_option autoImplicit false

/-! ## 1. 3-Lane Triples & Generic $(3, 5)$ Cauchy-Lagrange RMFE Algebra -/

/-- A 3-lane vector over a base ring `F`. -/
structure Triple (F : Type) where
  l0 : F
  l1 : F
  l2 : F
  deriving DecidableEq, Repr

namespace Triple

def zeroT {F : Type} [CommRingOps F] : Triple F := ⟨zero, zero, zero⟩
def oneT {F : Type} [CommRingOps F] : Triple F := ⟨one, one, one⟩
def addT {F : Type} [CommRingOps F] (u v : Triple F) : Triple F :=
  ⟨add u.l0 v.l0, add u.l1 v.l1, add u.l2 v.l2⟩
def smulT {F : Type} [CommRingOps F] (c : F) (u : Triple F) : Triple F :=
  ⟨mul c u.l0, mul c u.l1, mul c u.l2⟩
def hadamard {F : Type} [CommRingOps F] (u v : Triple F) : Triple F :=
  ⟨mul u.l0 v.l0, mul u.l1 v.l1, mul u.l2 v.l2⟩

theorem ext {F : Type} {u v : Triple F} (h0 : u.l0 = v.l0) (h1 : u.l1 = v.l1) (h2 : u.l2 = v.l2) :
    u = v := by
  cases u; cases v; simp only at *; subst h0 h1 h2; rfl

end Triple

/-- Certified 3-node Lagrange interpolation parameters at `(0, 1, a)` over `F`. -/
structure LagrangeNodes3 (F : Type) where
  a : F
  invA : F
  invAMinus1 : F

abbrev LagrangeNodes3.Valid {F : Type} [CommRingOps F] (nd : LagrangeNodes3 F) : Prop :=
  mul nd.a nd.invA = one ∧ mul (sub nd.a one) nd.invAMinus1 = one

/-- Interpolate `u = (u0, u1, u2)` at `(0, 1, nd.a)` into quadratic coefficients `(c0, c1, c2)`. -/
def interp3 {F : Type} [CommRingOps F] (nd : LagrangeNodes3 F) (u : Triple F) : F × F × F :=
  let d1 := sub u.l1 u.l0
  let da := mul nd.invA (sub u.l2 u.l0)
  let c2 := mul nd.invAMinus1 (sub da d1)
  let c1 := sub d1 c2
  (u.l0, c1, c2)

/-- Evaluate quadratic `c0 + t * (c1 + t * c2)` at `t`. -/
def evalQuad {F : Type} [CommRingOps F] (c : F × F × F) (t : F) : F :=
  add c.1 (mul t (add c.2.1 (mul t c.2.2)))

/-- Evaluate degree-4 `q0 + t * (q1 + t * (q2 + t * (q3 + t * q4)))` at `t`. -/
def evalDeg4 {F : Type} [CommRingOps F] (q0 q1 q2 q3 q4 t : F) : F :=
  add q0 (mul t (add q1 (mul t (add q2 (mul t (add q3 (mul t q4)))))))

theorem evalQuad_interp3 {F : Type} [LawfulCommRing F] (nd : LagrangeNodes3 F)
    (hV : nd.Valid) (u : Triple F) :
    evalQuad (interp3 nd u) zero = u.l0 ∧
    evalQuad (interp3 nd u) one = u.l1 ∧
    evalQuad (interp3 nd u) nd.a = u.l2 := by
  rcases hV with ⟨ha, ha1⟩
  refine ⟨?_, ?_, ?_⟩
  · simp [evalQuad, interp3, zero_mul, add_zero]
  · simp only [evalQuad, interp3, one_mul]
    rw [sub_add_cancel, add_comm u.l0 (sub u.l1 u.l0), sub_add_cancel]
  · simp only [evalQuad, interp3]
    let d1 := sub u.l1 u.l0
    let da := mul nd.invA (sub u.l2 u.l0)
    let c2 := mul nd.invAMinus1 (sub da d1)
    change add u.l0 (mul nd.a (add (sub d1 c2) (mul nd.a c2))) = u.l2
    have hRearr : add (sub d1 c2) (mul nd.a c2) = add d1 (mul (sub nd.a one) c2) := by
      let env : Nat → F
        | 0 => d1
        | 1 => c2
        | _ => nd.a
      exact mvIntExpr_eq_of_norm_eq
        (.add (.sub (.var 0) (.var 1)) (.mul (.var 2) (.var 1)))
        (.add (.var 0) (.mul (.sub (.var 2) .one) (.var 1))) (by decide +kernel) env
    rw [hRearr]
    have hc2 : mul (sub nd.a one) c2 = sub da d1 := by
      dsimp only [c2]
      rw [← mul_assoc, ha1, one_mul]
    rw [hc2, add_comm d1 (sub da d1), sub_add_cancel]
    have hda : mul nd.a da = sub u.l2 u.l0 := by
      dsimp only [da]
      rw [← mul_assoc, ha, one_mul]
    rw [hda, add_comm u.l0 (sub u.l2 u.l0), sub_add_cancel]

theorem interp3_one {F : Type} [LawfulCommRing F] (nd : LagrangeNodes3 F) :
    interp3 nd Triple.oneT = (one, zero, zero) := by
  simp [interp3, Triple.oneT, sub_self, mul_zero]

theorem interp3_add {F : Type} [LawfulCommRing F] (nd : LagrangeNodes3 F) (u v : Triple F) :
    interp3 nd (Triple.addT u v) =
      (add (interp3 nd u).1 (interp3 nd v).1,
       add (interp3 nd u).2.1 (interp3 nd v).2.1,
       add (interp3 nd u).2.2 (interp3 nd v).2.2) := by
  simp only [interp3, Triple.addT, Prod.mk.injEq]
  let env : Nat → F
    | 0 => u.l0 | 1 => u.l1 | 2 => u.l2
    | 3 => v.l0 | 4 => v.l1 | 5 => v.l2
    | 6 => nd.invA | _ => nd.invAMinus1
  let d1u : MvIntExpr := .sub (.var 1) (.var 0)
  let dau : MvIntExpr := .mul (.var 6) (.sub (.var 2) (.var 0))
  let c2u : MvIntExpr := .mul (.var 7) (.sub dau d1u)
  let d1v : MvIntExpr := .sub (.var 4) (.var 3)
  let dav : MvIntExpr := .mul (.var 6) (.sub (.var 5) (.var 3))
  let c2v : MvIntExpr := .mul (.var 7) (.sub dav d1v)
  let d1s : MvIntExpr := .sub (.add (.var 1) (.var 4)) (.add (.var 0) (.var 3))
  let das : MvIntExpr := .mul (.var 6) (.sub (.add (.var 2) (.var 5)) (.add (.var 0) (.var 3)))
  let c2s : MvIntExpr := .mul (.var 7) (.sub das d1s)
  refine ⟨trivial, ⟨?_, ?_⟩⟩
  · have hNorm : (MvIntExpr.sub d1s c2s).norm =
        (MvIntExpr.add (.sub d1u c2u) (.sub d1v c2v)).norm := by decide +kernel
    exact mvIntExpr_eq_of_norm_eq (.sub d1s c2s) (.add (.sub d1u c2u) (.sub d1v c2v)) hNorm env
  · have hNorm : c2s.norm = (MvIntExpr.add c2u c2v).norm := by decide +kernel
    exact mvIntExpr_eq_of_norm_eq c2s (.add c2u c2v) hNorm env

/-- **Cauchy Degree-2 × Degree-2 Product Evaluation Identity**:
Discharged universally over ANY `LawfulCommRing F` via `mvIntExpr_eq_of_norm_eq`! -/
theorem evalDeg4_cauchy_eq_mul {F : Type} [LawfulCommRing F]
    (a b : F × F × F) (t : F) :
    evalDeg4
      (mul a.1 b.1)
      (add (mul a.1 b.2.1) (mul a.2.1 b.1))
      (add (mul a.1 b.2.2) (add (mul a.2.1 b.2.1) (mul a.2.2 b.1)))
      (add (mul a.2.1 b.2.2) (mul a.2.2 b.2.1))
      (mul a.2.2 b.2.2)
      t =
    mul (evalQuad a t) (evalQuad b t) := by
  let env : Nat → F
    | 0 => a.1 | 1 => a.2.1 | 2 => a.2.2
    | 3 => b.1 | 4 => b.2.1 | 5 => b.2.2
    | _ => t
  let qa : MvIntExpr := .add (.var 0) (.mul (.var 6) (.add (.var 1) (.mul (.var 6) (.var 2))))
  let qb : MvIntExpr := .add (.var 3) (.mul (.var 6) (.add (.var 4) (.mul (.var 6) (.var 5))))
  let q0 : MvIntExpr := .mul (.var 0) (.var 3)
  let q1 : MvIntExpr := .add (.mul (.var 0) (.var 4)) (.mul (.var 1) (.var 3))
  let q2 : MvIntExpr := .add (.mul (.var 0) (.var 5)) (.add (.mul (.var 1) (.var 4)) (.mul (.var 2) (.var 3)))
  let q3 : MvIntExpr := .add (.mul (.var 1) (.var 5)) (.mul (.var 2) (.var 4))
  let q4 : MvIntExpr := .mul (.var 2) (.var 5)
  let lhs : MvIntExpr := .add q0 (.mul (.var 6) (.add q1 (.mul (.var 6) (.add q2 (.mul (.var 6) (.add q3 (.mul (.var 6) q4)))))))
  have hNorm : lhs.norm = (MvIntExpr.mul qa qb).norm := by decide +kernel
  exact mvIntExpr_eq_of_norm_eq lhs (.mul qa qb) hNorm env

theorem evalDeg4_add {F : Type} [LawfulCommRing F]
    (a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 t : F) :
    evalDeg4 (add a0 b0) (add a1 b1) (add a2 b2) (add a3 b3) (add a4 b4) t =
      add (evalDeg4 a0 a1 a2 a3 a4 t) (evalDeg4 b0 b1 b2 b3 b4 t) := by
  let env : Nat → F
    | 0 => a0 | 1 => a1 | 2 => a2 | 3 => a3 | 4 => a4
    | 5 => b0 | 6 => b1 | 7 => b2 | 8 => b3 | 9 => b4
    | _ => t
  let deg4 (i0 i1 i2 i3 i4 : MvIntExpr) : MvIntExpr :=
    .add i0 (.mul (.var 10) (.add i1 (.mul (.var 10) (.add i2 (.mul (.var 10) (.add i3 (.mul (.var 10) i4)))))))
  have hNorm :
      (deg4 (.add (.var 0) (.var 5)) (.add (.var 1) (.var 6)) (.add (.var 2) (.var 7)) (.add (.var 3) (.var 8)) (.add (.var 4) (.var 9))).norm =
      (MvIntExpr.add (deg4 (.var 0) (.var 1) (.var 2) (.var 3) (.var 4)) (deg4 (.var 5) (.var 6) (.var 7) (.var 8) (.var 9))).norm := by
    decide +kernel
  exact mvIntExpr_eq_of_norm_eq
    (deg4 (.add (.var 0) (.var 5)) (.add (.var 1) (.var 6)) (.add (.var 2) (.var 7)) (.add (.var 3) (.var 8)) (.add (.var 4) (.var 9)))
    (.add (deg4 (.var 0) (.var 1) (.var 2) (.var 3) (.var 4)) (deg4 (.var 5) (.var 6) (.var 7) (.var 8) (.var 9)))
    hNorm env

/-! ## 2. Concrete $(3, 5)$ Normal RMFE into `Ext5 = Fp61[X] / (X^5 - X - 5)` -/

/-- Nodes `(0, 1, 2)` in `Fp61`, with `2⁻¹ = (p61 + 1) / 2` and `(2 - 1)⁻¹ = 1`. -/
def ext5Nodes : LagrangeNodes3 Fp61 :=
  { a := Fp61.ofNat 2
    invA := Fp61.ofNat ((p61 + 1) / 2)
    invAMinus1 := one }

theorem ext5Nodes_valid : ext5Nodes.Valid := by decide +kernel

/-- $\varphi_{\text{Ext5}} : \mathbb{F}_{p_{61}}^3 \to \text{Ext5}$: packs 3 `Fp61` lanes into degree-$\le 2$ limbs of `Ext5`. -/
def phiExt5 (u : Triple Fp61) : Ext5 :=
  let (c0, c1, c2) := interp3 ext5Nodes u
  ⟨c0, c1, c2, zero, zero⟩

/-- $\psi_{\text{Ext5}} : \text{Ext5} \to \mathbb{F}_{p_{61}}^3$: evaluates all 5 limbs of `x : Ext5` at `(0, 1, 2)`. -/
def psiExt5 (x : Ext5) : Triple Fp61 :=
  ⟨evalDeg4 x.c0 x.c1 x.c2 x.c3 x.c4 zero,
   evalDeg4 x.c0 x.c1 x.c2 x.c3 x.c4 one,
   evalDeg4 x.c0 x.c1 x.c2 x.c3 x.c4 ext5Nodes.a⟩

private theorem ext5_quad_mul_no_wrap (a b : Fp61 × Fp61 × Fp61) :
    Ext5.mul ⟨a.1, a.2.1, a.2.2, zero, zero⟩ ⟨b.1, b.2.1, b.2.2, zero, zero⟩ =
      ⟨mul a.1 b.1,
       add (mul a.1 b.2.1) (mul a.2.1 b.1),
       add (mul a.1 b.2.2) (add (mul a.2.1 b.2.1) (mul a.2.2 b.1)),
       add (mul a.2.1 b.2.2) (mul a.2.2 b.2.1),
       mul a.2.2 b.2.2⟩ := by
  rcases a with ⟨a0, a1, a2⟩
  rcases b with ⟨b0, b1, b2⟩
  apply Ext5.ext <;>
    simp [Ext5.mul, Ext5.toCoeffs, Ext5.actCoeffs, Ext5.shiftX, Ext5.scale, Ext5.add, Ext5.zero,
      mul_zero, zero_mul, add_zero, zero_add]

/-- **Main $(3, 5)$ RMFE Homomorphism Theorem for `Ext5` (`psiExt5_mul_phiExt5`)**:
$\psi_{\text{Ext5}}(\varphi_{\text{Ext5}}(u) \cdot \varphi_{\text{Ext5}}(v)) = u \odot v$ for ALL $u, v \in \mathbb{F}_{p_{61}}^3$! -/
theorem psiExt5_mul_phiExt5 (u v : Triple Fp61) :
    psiExt5 (Ext5.mul (phiExt5 u) (phiExt5 v)) = Triple.hadamard u v := by
  unfold phiExt5
  rw [ext5_quad_mul_no_wrap (interp3 ext5Nodes u) (interp3 ext5Nodes v)]
  obtain ⟨hu0, hu1, hu2⟩ := evalQuad_interp3 ext5Nodes ext5Nodes_valid u
  obtain ⟨hv0, hv1, hv2⟩ := evalQuad_interp3 ext5Nodes ext5Nodes_valid v
  unfold psiExt5 Triple.hadamard
  apply Triple.ext <;> dsimp only []
  · rw [evalDeg4_cauchy_eq_mul, hu0, hv0]
  · rw [evalDeg4_cauchy_eq_mul, hu1, hv1]
  · rw [evalDeg4_cauchy_eq_mul, hu2, hv2]

theorem phiExt5_one : phiExt5 Triple.oneT = Ext5.one := by
  simp [phiExt5, interp3_one, Ext5.one]

theorem psiExt5_phiExt5 (u : Triple Fp61) : psiExt5 (phiExt5 u) = u := by
  have h := psiExt5_mul_phiExt5 u Triple.oneT
  rw [phiExt5_one, show Ext5.mul (phiExt5 u) Ext5.one = phiExt5 u from mul_one (phiExt5 u)] at h
  rw [h]
  apply Triple.ext <;> exact mul_one _

theorem phiExt5_injective {u v : Triple Fp61} (h : phiExt5 u = phiExt5 v) : u = v := by
  rw [← psiExt5_phiExt5 u, ← psiExt5_phiExt5 v, h]

theorem phiExt5_add (u v : Triple Fp61) :
    phiExt5 (Triple.addT u v) = Ext5.add (phiExt5 u) (phiExt5 v) := by
  unfold phiExt5
  rw [interp3_add]
  apply Ext5.ext <;> simp [Ext5.add, add_zero]

theorem psiExt5_add (x y : Ext5) :
    psiExt5 (Ext5.add x y) = Triple.addT (psiExt5 x) (psiExt5 y) := by
  unfold psiExt5 Ext5.add Triple.addT
  apply Triple.ext <;> exact evalDeg4_add _ _ _ _ _ _ _ _ _ _ _

/-! ## 3. Concrete $(3, 5)$ Normal RMFE into `BinExt320 = GF2_64[Y] / (Y^5 + Y^2 + 1)` -/

/-- Generator `Z = GF2_64.ofNat 2` of `GF2_64 = GF(2)[Z] / (Z^64 + Z^4 + Z^3 + Z + 1)`, with
    explicit closed-form inverses checked by kernel evaluation:
    * `Z⁻¹ = Z^63 + Z^3 + Z^2 + 1` (`0x800000000000000d`),
    * `(Z - 1)⁻¹ = (Z + 1)⁻¹ = 0xfffffffffffffff6`. -/
def binExtNodes : LagrangeNodes3 GF2_64 :=
  { a := GF2_64.ofNat 2
    invA := GF2_64.ofNat 0x800000000000000d
    invAMinus1 := GF2_64.ofNat 0xfffffffffffffff6 }

theorem binExtNodes_valid : binExtNodes.Valid := by decide +kernel

/-- $\varphi_{\text{BinExt}} : \text{GF2\_64}^3 \to \text{BinExt320}$. -/
def phiBinExt (u : Triple GF2_64) : BinExt320 :=
  let (c0, c1, c2) := interp3 binExtNodes u
  ⟨[c0, c1, c2, zero, zero], rfl⟩

/-- $\psi_{\text{BinExt}} : \text{BinExt320} \to \text{GF2\_64}^3$. -/
def psiBinExt (x : BinExt320) : Triple GF2_64 :=
  let c0 := x.1.getD 0 zero
  let c1 := x.1.getD 1 zero
  let c2 := x.1.getD 2 zero
  let c3 := x.1.getD 3 zero
  let c4 := x.1.getD 4 zero
  ⟨evalDeg4 c0 c1 c2 c3 c4 zero,
   evalDeg4 c0 c1 c2 c3 c4 one,
   evalDeg4 c0 c1 c2 c3 c4 binExtNodes.a⟩

private theorem modg5_len5 {F : Type} [LawfulCommRing F] (g : List F) (hg : g.length = 5)
    (q0 q1 q2 q3 q4 : F) :
    modg g [q0, q1, q2, q3, q4] = [q0, q1, q2, q3, q4] := by
  obtain ⟨g0, g1, g2, g3, g4, rfl⟩ : ∃ a b c d e, g = [a, b, c, d, e] := by
    rcases g with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, _ | _⟩⟩⟩⟩⟩ <;> simp at hg
    exact ⟨a, b, c, d, e, rfl⟩
  simp [modg, mulXmod, addHead, List.replicate, padd, psmul, neg_zero, zero_mul, add_zero]

private theorem pmul_quad_len5 {F : Type} [LawfulCommRing F] (a0 a1 a2 b0 b1 b2 : F) :
    pmul [a0, a1, a2, zero, zero] [b0, b1, b2, zero, zero] =
      [mul a0 b0,
       add (mul a0 b1) (mul a1 b0),
       add (mul a0 b2) (add (mul a1 b1) (mul a2 b0)),
       add (mul a1 b2) (mul a2 b1),
       mul a2 b2,
       zero, zero, zero, zero] := by
  simp [pmul, psmul, padd, mul_zero, zero_mul, add_zero, zero_add]

private theorem modg5_quad_mul {F : Type} [LawfulCommRing F] (g : List F) (hg : g.length = 5)
    (a0 a1 a2 b0 b1 b2 : F) :
    modg g (pmul [a0, a1, a2, zero, zero] [b0, b1, b2, zero, zero]) =
      [mul a0 b0,
       add (mul a0 b1) (mul a1 b0),
       add (mul a0 b2) (add (mul a1 b1) (mul a2 b0)),
       add (mul a1 b2) (mul a2 b1),
       mul a2 b2] := by
  rw [pmul_quad_len5]
  obtain ⟨g0, g1, g2, g3, g4, rfl⟩ : ∃ a b c d e, g = [a, b, c, d, e] := by
    rcases g with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, _ | _⟩⟩⟩⟩⟩ <;> simp at hg
    exact ⟨a, b, c, d, e, rfl⟩
  simp [modg, mulXmod, addHead, List.replicate, padd, psmul, neg_zero, zero_mul, add_zero]

/-- **Main $(3, 5)$ RMFE Homomorphism Theorem for `BinExt320` (`psiBinExt_mul_phiBinExt`)**:
$\psi_{\text{BinExt}}(\varphi_{\text{BinExt}}(u) \cdot \varphi_{\text{BinExt}}(v)) = u \odot v$ for ALL $u, v \in \text{GF2\_64}^3$! -/
theorem psiBinExt_mul_phiBinExt (u v : Triple GF2_64) :
    psiBinExt (mul (phiBinExt u) (phiBinExt v)) = Triple.hadamard u v := by
  have hval : (mul (phiBinExt u) (phiBinExt v)).1 =
      modg mExt.low (pmul (phiBinExt u).1 (phiBinExt v).1) :=
    K.mul_val (phiBinExt u) (phiBinExt v)
  unfold psiBinExt
  rw [hval]
  unfold phiBinExt
  rw [modg5_quad_mul mExt.low rfl]
  obtain ⟨hu0, hu1, hu2⟩ := evalQuad_interp3 binExtNodes binExtNodes_valid u
  obtain ⟨hv0, hv1, hv2⟩ := evalQuad_interp3 binExtNodes binExtNodes_valid v
  simp only [List.getD_cons_zero, List.getD_cons_succ, Triple.hadamard]
  apply Triple.ext <;> dsimp only []
  · rw [evalDeg4_cauchy_eq_mul, hu0, hv0]
  · rw [evalDeg4_cauchy_eq_mul, hu1, hv1]
  · rw [evalDeg4_cauchy_eq_mul, hu2, hv2]

private theorem modg5_one {F : Type} [LawfulCommRing F] (g : List F) (hg : g.length = 5) :
    modg g [one] = [one, zero, zero, zero, zero] := by
  obtain ⟨g0, g1, g2, g3, g4, rfl⟩ : ∃ a b c d e, g = [a, b, c, d, e] := by
    rcases g with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, _ | _⟩⟩⟩⟩⟩ <;> simp at hg
    exact ⟨a, b, c, d, e, rfl⟩
  simp [modg, mulXmod, addHead, List.replicate, padd, psmul, neg_zero, zero_mul, add_zero]

theorem phiBinExt_one : phiBinExt Triple.oneT = (one : BinExt320) := by
  apply K.ext
  have hL : (phiBinExt Triple.oneT).1 = [one, zero, zero, zero, zero] := by
    simp [phiBinExt, interp3_one]
  have hR : (one : K mExt).1 = modg mExt.low [one] := rfl
  rw [hL, hR, modg5_one mExt.low rfl]

theorem psiBinExt_phiBinExt (u : Triple GF2_64) : psiBinExt (phiBinExt u) = u := by
  have h := psiBinExt_mul_phiBinExt u Triple.oneT
  rw [phiBinExt_one, mul_one] at h
  rw [h]
  apply Triple.ext <;> exact mul_one _

/-! ## 4. Packed 3-Lane Small-Alphabet Automaton Verification (`Ext5` & `BinExt320`) -/

private def bitFp (b : Bool) : Fp61 := if b then one else zero
private def bitGf (b : Bool) : GF2_64 := if b then one else zero

private theorem bitFp_one_iff (b : Bool) : bitFp b = one ↔ b = true := by
  cases b <;> simp [bitFp, LawfulIntegralDomain.zero_ne_one]

private theorem bitGf_one_iff (b : Bool) : bitGf b = one ↔ b = true := by
  cases b <;> simp [bitGf, LawfulIntegralDomain.zero_ne_one]

/-- Zip three boolean lane lists into a list of `Triple Bool`. -/
def zipTriples : List Bool → List Bool → List Bool → List (Triple Bool)
  | x :: xs, y :: ys, z :: zs => ⟨x, y, z⟩ :: zipTriples xs ys zs
  | _, _, _ => []

/-- Fold a sequence of 3-lane boolean transition triples `(e0_t, e1_t, e2_t)` inside `Ext5`
    using a SINGLE `Ext5` multiplication per step! -/
def evalPackedBoolChainExt5 : List (Triple Bool) → Ext5
  | [] => Ext5.one
  | b :: bs =>
    let step := phiExt5 ⟨bitFp b.l0, bitFp b.l1, bitFp b.l2⟩
    let tailTri := psiExt5 (evalPackedBoolChainExt5 bs)
    Ext5.mul step (phiExt5 tailTri)

theorem psiExt5_evalPackedBoolChainExt5 :
    ∀ bs : List (Triple Bool),
      psiExt5 (evalPackedBoolChainExt5 bs) =
        ⟨bitFp (bs.all (·.l0)), bitFp (bs.all (·.l1)), bitFp (bs.all (·.l2))⟩
  | [] => by
    simp [evalPackedBoolChainExt5, ← phiExt5_one, psiExt5_phiExt5, Triple.oneT, bitFp]
  | b :: bs => by
    simp only [evalPackedBoolChainExt5, psiExt5_evalPackedBoolChainExt5 bs, psiExt5_mul_phiExt5,
      Triple.hadamard, List.all_cons]
    have hBit (x y : Bool) : mul (bitFp x) (bitFp y) = bitFp (x && y) := by
      cases x <;> cases y <;> simp [bitFp, one_mul, zero_mul]
    rw [hBit, hBit, hBit]

private theorem zipTriples_all_l0 :
    ∀ (b0 b1 b2 : List Bool),
      b0.length = b1.length → b1.length = b2.length →
      (zipTriples b0 b1 b2).all (·.l0) = b0.all id
  | [], [], [], _, _ => rfl
  | x :: xs, y :: ys, z :: zs, h01, h12 => by
    simp only [zipTriples, List.all_cons, zipTriples_all_l0 xs ys zs (Nat.succ.inj h01) (Nat.succ.inj h12), id_eq]
  | _ :: _, [], _, h, _ => by simp at h
  | [], _ :: _, _, h, _ => by simp at h
  | _ :: _, _ :: _, [], _, h => by simp at h
  | _, [], _ :: _, _, h => by simp at h

private theorem zipTriples_all_l1 :
    ∀ (b0 b1 b2 : List Bool),
      b0.length = b1.length → b1.length = b2.length →
      (zipTriples b0 b1 b2).all (·.l1) = b1.all id
  | [], [], [], _, _ => rfl
  | x :: xs, y :: ys, z :: zs, h01, h12 => by
    simp only [zipTriples, List.all_cons, zipTriples_all_l1 xs ys zs (Nat.succ.inj h01) (Nat.succ.inj h12), id_eq]
  | _ :: _, [], _, h, _ => by simp at h
  | [], _ :: _, _, h, _ => by simp at h
  | _ :: _, _ :: _, [], _, h => by simp at h
  | _, [], _ :: _, _, h => by simp at h

private theorem zipTriples_all_l2 :
    ∀ (b0 b1 b2 : List Bool),
      b0.length = b1.length → b1.length = b2.length →
      (zipTriples b0 b1 b2).all (·.l2) = b2.all id
  | [], [], [], _, _ => rfl
  | x :: xs, y :: ys, z :: zs, h01, h12 => by
    simp only [zipTriples, List.all_cons, zipTriples_all_l2 xs ys zs (Nat.succ.inj h01) (Nat.succ.inj h12), id_eq]
  | _ :: _, [], _, h, _ => by simp at h
  | [], _ :: _, _, h, _ => by simp at h
  | _ :: _, _ :: _, [], _, h => by simp at h
  | _, [], _ :: _, _, h => by simp at h

/-- Finite-state NFA lane specification (`PackedNfa Sym n`) for 3-lane RMFE verification. -/
structure PackedNfa (Sym : Type) (n : Nat) where
  init : Fin n → Bool
  accept : Fin n → Bool
  edge : Fin n → Sym → Fin n → Bool

namespace PackedNfa

inductive RunsFrom {Sym : Type} {n : Nat} (a : PackedNfa Sym n) : Fin n → List Sym → Prop where
  | done {q : Fin n} : a.accept q = true → RunsFrom a q []
  | step {q r : Fin n} {x : Sym} {xs : List Sym} :
      a.edge q x r = true → RunsFrom a r xs → RunsFrom a q (x :: xs)

def Lang {Sym : Type} {n : Nat} (a : PackedNfa Sym n) (w : List Sym) : Prop :=
  ∃ q0 : Fin n, a.init q0 = true ∧ RunsFrom a q0 w

end PackedNfa

private def nfaLaneBits {Sym : Type} {n : Nat} (a : PackedNfa Sym n) (w : List Sym) :
    List (Fin n) → Option (List Bool)
  | [] => none
  | q :: qs =>
    let rec go (cur : Fin n) : List Sym → List (Fin n) → Option (List Bool)
      | [], [] => some [a.accept cur]
      | x :: xs, r :: rs => (go r xs rs).map (a.edge cur x r :: ·)
      | _, _ => none
    (go q w qs).map (a.init q :: ·)

private theorem nfaLaneBits_sound {Sym : Type} {n : Nat} (a : PackedNfa Sym n) (w : List Sym)
    (p : List (Fin n)) (bs : List Bool)
    (hSome : nfaLaneBits a w p = some bs) (hAll : bs.all id = true) :
    a.Lang w := by
  cases p with
  | nil => simp [nfaLaneBits] at hSome
  | cons q qs =>
    simp only [nfaLaneBits, Option.map_eq_some_iff] at hSome
    obtain ⟨tail, hGo, rfl⟩ := hSome
    simp only [List.all_cons, id_eq, Bool.and_eq_true] at hAll
    refine ⟨q, hAll.1, ?_⟩
    have hTail := hAll.2
    clear hAll
    induction w generalizing q qs tail with
    | nil =>
      cases qs with
      | nil =>
        simp only [nfaLaneBits.go, Option.some.injEq] at hGo
        subst hGo
        simp at hTail
        exact .done hTail
      | cons _ _ => simp [nfaLaneBits.go] at hGo
    | cons x xs ih =>
      cases qs with
      | nil => simp [nfaLaneBits.go] at hGo
      | cons r rs =>
        simp only [nfaLaneBits.go, Option.map_eq_some_iff] at hGo
        obtain ⟨rest, hRest, rfl⟩ := hGo
        simp only [List.all_cons, id_eq, Bool.and_eq_true] at hTail
        exact .step hTail.1 (ih r rs rest hRest hTail.2)

/-- Clean 3-lane RMFE NFA path checker using `nfaLaneBits` and `evalPackedBoolChainExt5`. -/
def checkPacked3NfaPaths {Sym : Type} {n : Nat}
    (a0 a1 a2 : PackedNfa Sym n)
    (w0 w1 w2 : List Sym)
    (p0 p1 p2 : List (Fin n)) : Bool :=
  match nfaLaneBits a0 w0 p0, nfaLaneBits a1 w1 p1, nfaLaneBits a2 w2 p2 with
  | some b0, some b1, some b2 =>
    decide (b0.length = b1.length ∧ b1.length = b2.length) &&
    decide (psiExt5 (evalPackedBoolChainExt5 (zipTriples b0 b1 b2)) = Triple.oneT)
  | _, _, _ => false

/-- **Soundness of 3-Lane `Ext5`-Packed NFA Path Verification (`checkPacked3NfaPaths_sound`)**:
One packed `Ext5` RMFE chain certifies `a0.Lang w0 ∧ a1.Lang w1 ∧ a2.Lang w2` simultaneously! -/
theorem checkPacked3NfaPaths_sound {Sym : Type} {n : Nat}
    {a0 a1 a2 : PackedNfa Sym n} {w0 w1 w2 : List Sym} {p0 p1 p2 : List (Fin n)}
    (h : checkPacked3NfaPaths a0 a1 a2 w0 w1 w2 p0 p1 p2 = true) :
    a0.Lang w0 ∧ a1.Lang w1 ∧ a2.Lang w2 := by
  unfold checkPacked3NfaPaths at h
  cases hb0 : nfaLaneBits a0 w0 p0 <;> cases hb1 : nfaLaneBits a1 w1 p1 <;>
    cases hb2 : nfaLaneBits a2 w2 p2 <;> simp [hb0, hb1, hb2] at h
  rename_i b0 b1 b2
  obtain ⟨⟨hl01, hl12⟩, hPsi⟩ := h
  rw [psiExt5_evalPackedBoolChainExt5] at hPsi
  have h0 : bitFp ((zipTriples b0 b1 b2).all (·.l0)) = one := congrArg Triple.l0 hPsi
  have h1 : bitFp ((zipTriples b0 b1 b2).all (·.l1)) = one := congrArg Triple.l1 hPsi
  have h2 : bitFp ((zipTriples b0 b1 b2).all (·.l2)) = one := congrArg Triple.l2 hPsi
  rw [bitFp_one_iff, zipTriples_all_l0 b0 b1 b2 hl01 hl12] at h0
  rw [bitFp_one_iff, zipTriples_all_l1 b0 b1 b2 hl01 hl12] at h1
  rw [bitFp_one_iff, zipTriples_all_l2 b0 b1 b2 hl01 hl12] at h2
  exact ⟨nfaLaneBits_sound a0 w0 p0 b0 hb0 h0,
         nfaLaneBits_sound a1 w1 p1 b1 hb1 h1,
         nfaLaneBits_sound a2 w2 p2 b2 hb2 h2⟩

/-- Same 3-lane RMFE chain in characteristic-2 `BinExt320`! -/
def evalPackedBoolChainBinExt : List (Triple Bool) → BinExt320
  | [] => one
  | b :: bs =>
    let step := phiBinExt ⟨bitGf b.l0, bitGf b.l1, bitGf b.l2⟩
    let tailTri := psiBinExt (evalPackedBoolChainBinExt bs)
    mul step (phiBinExt tailTri)

theorem psiBinExt_evalPackedBoolChainBinExt :
    ∀ bs : List (Triple Bool),
      psiBinExt (evalPackedBoolChainBinExt bs) =
        ⟨bitGf (bs.all (·.l0)), bitGf (bs.all (·.l1)), bitGf (bs.all (·.l2))⟩
  | [] => by
    simp [evalPackedBoolChainBinExt, ← phiBinExt_one, psiBinExt_phiBinExt, Triple.oneT, bitGf]
  | b :: bs => by
    simp only [evalPackedBoolChainBinExt, psiBinExt_evalPackedBoolChainBinExt bs,
      psiBinExt_mul_phiBinExt, Triple.hadamard, List.all_cons]
    have hBit (x y : Bool) : mul (bitGf x) (bitGf y) = bitGf (x && y) := by
      cases x <;> cases y <;> simp [bitGf, one_mul, zero_mul]
    rw [hBit, hBit, hBit]

def checkPacked3NfaPathsBinExt {Sym : Type} {n : Nat}
    (a0 a1 a2 : PackedNfa Sym n)
    (w0 w1 w2 : List Sym)
    (p0 p1 p2 : List (Fin n)) : Bool :=
  match nfaLaneBits a0 w0 p0, nfaLaneBits a1 w1 p1, nfaLaneBits a2 w2 p2 with
  | some b0, some b1, some b2 =>
    decide (b0.length = b1.length ∧ b1.length = b2.length) &&
    decide (psiBinExt (evalPackedBoolChainBinExt (zipTriples b0 b1 b2)) = Triple.oneT)
  | _, _, _ => false

theorem checkPacked3NfaPathsBinExt_sound {Sym : Type} {n : Nat}
    {a0 a1 a2 : PackedNfa Sym n} {w0 w1 w2 : List Sym} {p0 p1 p2 : List (Fin n)}
    (h : checkPacked3NfaPathsBinExt a0 a1 a2 w0 w1 w2 p0 p1 p2 = true) :
    a0.Lang w0 ∧ a1.Lang w1 ∧ a2.Lang w2 := by
  unfold checkPacked3NfaPathsBinExt at h
  cases hb0 : nfaLaneBits a0 w0 p0 <;> cases hb1 : nfaLaneBits a1 w1 p1 <;>
    cases hb2 : nfaLaneBits a2 w2 p2 <;> simp [hb0, hb1, hb2] at h
  rename_i b0 b1 b2
  obtain ⟨⟨hl01, hl12⟩, hPsi⟩ := h
  rw [psiBinExt_evalPackedBoolChainBinExt] at hPsi
  have h0 : bitGf ((zipTriples b0 b1 b2).all (·.l0)) = one := congrArg Triple.l0 hPsi
  have h1 : bitGf ((zipTriples b0 b1 b2).all (·.l1)) = one := congrArg Triple.l1 hPsi
  have h2 : bitGf ((zipTriples b0 b1 b2).all (·.l2)) = one := congrArg Triple.l2 hPsi
  rw [bitGf_one_iff, zipTriples_all_l0 b0 b1 b2 hl01 hl12] at h0
  rw [bitGf_one_iff, zipTriples_all_l1 b0 b1 b2 hl01 hl12] at h1
  rw [bitGf_one_iff, zipTriples_all_l2 b0 b1 b2 hl01 hl12] at h2
  exact ⟨nfaLaneBits_sound a0 w0 p0 b0 hb0 h0,
         nfaLaneBits_sound a1 w1 p1 b1 hb1 h1,
         nfaLaneBits_sound a2 w2 p2 b2 hb2 h2⟩

/-! ## 5. Falsifiers: Overpacking Wrap-Around & Scalar-Trace Cancellation -/

/-- `theorem` 1: Trying to pack **4 lanes** via cubic polynomials (`c3 ≠ 0`, so `deg(P_u * P_v) = 6 ≥ 5`)
into `Ext5 = Fp61[X] / (X^5 - X - 5)` wraps $X^6 \equiv X^2 + 5X$, corrupting evaluation at `t = 0, 1`!
Specifically, for $P(X) = X^3$ (`⟨0, 0, 0, 1, 0⟩`), $P(1) = 1$, so $(P \cdot P)(1)$ should be $1$,
but in `Ext5`, $X^3 \cdot X^3 = X^6 = 5 X + X^2$, which evaluates at $t = 1$ to $6 \ne 1$! -/
theorem falsifier_overpacked_4lane_wraps_mod_quintic :
    let x3 : Ext5 := ⟨zero, zero, zero, one, zero⟩
    let sq := Ext5.mul x3 x3
    evalDeg4 x3.c0 x3.c1 x3.c2 x3.c3 x3.c4 one = one ∧
    evalDeg4 sq.c0 sq.c1 sq.c2 sq.c3 sq.c4 one = Fp61.ofNat 6 ∧
    evalDeg4 sq.c0 sq.c1 sq.c2 sq.c3 sq.c4 one ≠ one := by
  decide +kernel

/-- `theorem` 2: Collapsing the 3-output projection $\psi : \text{Ext5} \to \mathbb{F}_{p_{61}}^3$ to a
single unweighed sum $s(x) = \psi(x)_0 + \psi(x)_1 + \psi(x)_2$ allows nonzero lane errors
`u = (1, p61 - 1, 0)` and `v = (1, 1, 1)` to cancel (`1 + (-1) + 0 = 0`), whereas full `psiExt5`
catches `psiExt5 (phiExt5 u * phiExt5 v) ≠ zeroT`! -/
theorem falsifier_scalar_trace_projection_cancels_lane_errors :
    let u : Triple Fp61 := ⟨one, neg one, zero⟩
    let v : Triple Fp61 := Triple.oneT
    let prod := Ext5.mul (phiExt5 u) (phiExt5 v)
    let p := psiExt5 prod
    add (add p.l0 p.l1) p.l2 = zero ∧
    p ≠ Triple.zeroT := by
  decide +kernel

/-- `theorem` 3: A single broken edge in lane 2 (`a2` rejects while `a0, a1` accept) causes both
`checkPacked3NfaPaths` (`Ext5`) and `checkPacked3NfaPathsBinExt` (`BinExt320`) to reject, while
3 valid paths accept! -/
theorem falsifier_packed_nfa_single_broken_lane_rejected :
    let okAut : PackedNfa Bool 2 := ⟨fun q => q == 0, fun q => q == 1, fun q b r => b && q == 0 && r == 1⟩
    let badAut : PackedNfa Bool 2 := ⟨fun q => q == 0, fun q => q == 1, fun _ _ _ => false⟩
    checkPacked3NfaPaths okAut okAut okAut [true] [true] [true] [0, 1] [0, 1] [0, 1] = true ∧
    checkPacked3NfaPathsBinExt okAut okAut okAut [true] [true] [true] [0, 1] [0, 1] [0, 1] = true ∧
    checkPacked3NfaPaths okAut okAut badAut [true] [true] [true] [0, 1] [0, 1] [0, 1] = false ∧
    checkPacked3NfaPathsBinExt okAut okAut badAut [true] [true] [true] [0, 1] [0, 1] [0, 1] = false := by
  decide +kernel

end Dsig.Automata
