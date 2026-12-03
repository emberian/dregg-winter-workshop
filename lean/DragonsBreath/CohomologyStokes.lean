import DragonsBreath.Algebra

/-!
# Two-dimensional simplicial cochain complex and discrete Stokes identities

Over an arbitrary commutative ring `R`, a finite oriented triangle complex has vertices
`Fin nV`, edges `Fin nE` and triangles `Fin nF`. Its cochain complex is
`C0 --d0--> C1 --d1--> C2`, with `C0 = Fin nV -> R`, `C1 = Fin nE -> R`, `C2 = Fin nF -> R`.

Results:

* `d1_d0`: `d1 (d0 phi) = 0`.
* `pair_bd1_d0`: the boundary map `bd1 : C1 -> C0` is adjoint to `d0`,
  `<bd1 gamma, phi> = <gamma, d0 phi>`; likewise `pair_bd2_d1` for `bd2 : C2 -> C1` and `d1`.
* `coboundary_vanishes_on_cycles` (zero-noise gauge cancellation): if `gamma` is a closed
  1-chain (`bd1 gamma = 0`) then `<gamma, d0 phi> = 0` for every 0-cochain `phi`. Equivalently,
  adding a coboundary `d0 phi` to a 1-cochain (a gauge transformation) does not change its sum
  around any closed 1-chain (`gauge_invariance`).

The results are first proved for arbitrary incidence matrices whose composite vanishes
(`Incidence`), and then for every oriented triangulation (`Triangulation`) whose triangles are
given by three vertices and three edges with the standard simplicial boundary
`[v1 v2] - [v0 v2] + [v0 v1]`. A single triangle is checked at the end.

Scope: these are exact algebraic identities over the coefficient ring. Nothing here concerns
noise models or hardness assumptions.
-/

namespace DragonsBreath.Cohomology

open Lean.Grind DragonsBreath

universe u

/-- The pairing `<u, v> = sum_i u_i v_i` of two cochains on `n` cells. -/
def pair {R : Type u} [CommRing R] (n : Nat) (u v : Fin n → R) : R :=
  fsum n (fun i => u i * v i)

/-- Incidence data of a 2-complex over `R`: `b1 e v` is the coefficient of vertex `v` in the
boundary of edge `e`, and `b2 f e` the coefficient of edge `e` in the boundary of triangle `f`.
The hypothesis `b1_b2` says the boundary of a boundary vanishes. -/
structure Incidence (R : Type u) [CommRing R] (nV nE nF : Nat) where
  b1 : Fin nE → Fin nV → R
  b2 : Fin nF → Fin nE → R
  b1_b2 : ∀ f v, fsum nE (fun e => b2 f e * b1 e v) = 0

section Complex

variable {R : Type u} [CommRing R] {nV nE nF : Nat} (C : Incidence R nV nE nF)

/-- Coboundary `C0 -> C1`: `(d0 phi)(e) = sum_v b1 e v * phi v`. -/
def d0 (φ : Fin nV → R) : Fin nE → R := fun e => fsum nV (fun v => C.b1 e v * φ v)

/-- Coboundary `C1 -> C2`: `(d1 psi)(f) = sum_e b2 f e * psi e`. -/
def d1 (ψ : Fin nE → R) : Fin nF → R := fun f => fsum nE (fun e => C.b2 f e * ψ e)

/-- Boundary `C1 -> C0` of a 1-chain: `(bd1 gamma)(v) = sum_e gamma e * b1 e v`. -/
def bd1 (γ : Fin nE → R) : Fin nV → R := fun v => fsum nE (fun e => γ e * C.b1 e v)

/-- Boundary `C2 -> C1` of a 2-chain: `(bd2 sigma)(e) = sum_f sigma f * b2 f e`. -/
def bd2 (σ : Fin nF → R) : Fin nE → R := fun e => fsum nF (fun f => σ f * C.b2 f e)

/-- Sum interchange in the form used by every identity below. -/
theorem fsum_swap_mul (n m : Nat) (f : Fin n → Fin m → R) (g : Fin m → R) :
    fsum n (fun i => fsum m (fun j => f i j * g j)) =
      fsum m (fun j => fsum n (fun i => f i j) * g j) := by
  rw [fsum_comm]
  refine fsum_congr (fun j => ?_)
  rw [fsum_mul]

/-- `d1 ∘ d0 = 0`. -/
theorem d1_d0 (φ : Fin nV → R) : d1 C (d0 C φ) = fun _ => 0 := by
  funext f
  unfold d1 d0
  have h : ∀ e, C.b2 f e * fsum nV (fun v => C.b1 e v * φ v) =
      fsum nV (fun v => (C.b2 f e * C.b1 e v) * φ v) := by
    intro e
    rw [mul_fsum]
    exact fsum_congr (fun v => (Semiring.mul_assoc _ _ _).symm)
  rw [fsum_congr h, fsum_swap_mul nE nV (fun e v => C.b2 f e * C.b1 e v) φ]
  have : ∀ v, fsum nE (fun e => C.b2 f e * C.b1 e v) * φ v = 0 := by
    intro v; rw [C.b1_b2 f v, Semiring.zero_mul]
  rw [fsum_congr this, fsum_const_zero]

/-- `bd1 ∘ bd2 = 0`. -/
theorem bd1_bd2 (σ : Fin nF → R) : bd1 C (bd2 C σ) = fun _ => 0 := by
  funext v
  unfold bd1 bd2
  have h : ∀ e, fsum nF (fun f => σ f * C.b2 f e) * C.b1 e v =
      fsum nF (fun f => σ f * (C.b2 f e * C.b1 e v)) := by
    intro e
    rw [fsum_mul]
    exact fsum_congr (fun f => Semiring.mul_assoc _ _ _)
  rw [fsum_congr h, fsum_comm]
  have : ∀ f, fsum nE (fun e => σ f * (C.b2 f e * C.b1 e v)) = 0 := by
    intro f
    rw [← mul_fsum, C.b1_b2 f v, Semiring.mul_zero]
  rw [fsum_congr this, fsum_const_zero]

/-- Adjointness of `bd1` and `d0`: `<bd1 gamma, phi> = <gamma, d0 phi>`. -/
theorem pair_bd1_d0 (γ : Fin nE → R) (φ : Fin nV → R) :
    pair nV (bd1 C γ) φ = pair nE γ (d0 C φ) := by
  unfold pair bd1 d0
  have h1 : ∀ v, fsum nE (fun e => γ e * C.b1 e v) * φ v =
      fsum nE (fun e => (γ e * C.b1 e v) * φ v) := fun v => by rw [fsum_mul]
  have h2 : ∀ e, γ e * fsum nV (fun v => C.b1 e v * φ v) =
      fsum nV (fun v => (γ e * C.b1 e v) * φ v) := by
    intro e
    rw [mul_fsum]
    exact fsum_congr (fun v => (Semiring.mul_assoc _ _ _).symm)
  rw [fsum_congr h1, fsum_congr h2, fsum_comm]

/-- Adjointness of `bd2` and `d1`: `<bd2 sigma, psi> = <sigma, d1 psi>`. -/
theorem pair_bd2_d1 (σ : Fin nF → R) (ψ : Fin nE → R) :
    pair nE (bd2 C σ) ψ = pair nF σ (d1 C ψ) := by
  unfold pair bd2 d1
  have h1 : ∀ e, fsum nF (fun f => σ f * C.b2 f e) * ψ e =
      fsum nF (fun f => (σ f * C.b2 f e) * ψ e) := fun e => by rw [fsum_mul]
  have h2 : ∀ f, σ f * fsum nE (fun e => C.b2 f e * ψ e) =
      fsum nE (fun e => (σ f * C.b2 f e) * ψ e) := by
    intro f
    rw [mul_fsum]
    exact fsum_congr (fun e => (Semiring.mul_assoc _ _ _).symm)
  rw [fsum_congr h1, fsum_congr h2, fsum_comm]

/-- A closed 1-chain. -/
def IsCycle (γ : Fin nE → R) : Prop := bd1 C γ = fun _ => 0

/-- **Zero-noise gauge cancellation.** A closed 1-chain pairs to zero with every coboundary. -/
theorem coboundary_vanishes_on_cycles (γ : Fin nE → R) (hγ : IsCycle C γ) (φ : Fin nV → R) :
    pair nE γ (d0 C φ) = 0 := by
  rw [← pair_bd1_d0, hγ]
  unfold pair
  have : ∀ v, (fun _ : Fin nV => (0 : R)) v * φ v = 0 := fun v => Semiring.zero_mul _
  rw [fsum_congr this, fsum_const_zero]

/-- Every boundary of a 2-chain is a closed 1-chain. -/
theorem isCycle_bd2 (σ : Fin nF → R) : IsCycle C (bd2 C σ) := bd1_bd2 C σ

theorem pair_add_right (n : Nat) (u v w : Fin n → R) :
    pair n u (fun i => v i + w i) = pair n u v + pair n u w := by
  unfold pair
  rw [← fsum_add]
  exact fsum_congr (fun i => Semiring.left_distrib _ _ _)

/-- Gauge invariance: replacing a 1-cochain `A` by `A + d0 phi` does not change its pairing with
any closed 1-chain. -/
theorem gauge_invariance (γ : Fin nE → R) (hγ : IsCycle C γ) (A : Fin nE → R) (φ : Fin nV → R) :
    pair nE γ (fun e => A e + d0 C φ e) = pair nE γ A := by
  rw [pair_add_right, coboundary_vanishes_on_cycles C γ hγ φ]
  grind

/-- `d0` is additive. -/
theorem d0_add (φ ψ : Fin nV → R) : d0 C (fun v => φ v + ψ v) = fun e => d0 C φ e + d0 C ψ e := by
  funext e
  unfold d0
  rw [← fsum_add]
  exact fsum_congr (fun v => Semiring.left_distrib _ _ _)

end Complex

/-! ## Oriented triangulations -/

/-- An oriented triangle complex. Edge `e` runs from `src e` to `tgt e`. Triangle `f` has vertices
`faceV f 0, faceV f 1, faceV f 2` and edges `faceE f 0 = [v1 v2]`, `faceE f 1 = [v0 v2]`,
`faceE f 2 = [v0 v1]`, each oriented from the lower to the higher vertex index. -/
structure Triangulation (nV nE nF : Nat) where
  src : Fin nE → Fin nV
  tgt : Fin nE → Fin nV
  faceV : Fin nF → Fin 3 → Fin nV
  faceE : Fin nF → Fin 3 → Fin nE
  edge0 : ∀ f, src (faceE f 0) = faceV f 1 ∧ tgt (faceE f 0) = faceV f 2
  edge1 : ∀ f, src (faceE f 1) = faceV f 0 ∧ tgt (faceE f 1) = faceV f 2
  edge2 : ∀ f, src (faceE f 2) = faceV f 0 ∧ tgt (faceE f 2) = faceV f 1

namespace Triangulation

variable {nV nE nF : Nat} (X : Triangulation nV nE nF) (R : Type u) [CommRing R]

/-- Boundary of an edge: `tgt - src`. -/
def b1 (e : Fin nE) (v : Fin nV) : R :=
  (if v = X.tgt e then 1 else 0) - (if v = X.src e then 1 else 0)

/-- Boundary of a triangle: `[v1 v2] - [v0 v2] + [v0 v1]`. -/
def b2 (f : Fin nF) (e : Fin nE) : R :=
  (if e = X.faceE f 0 then 1 else 0) - (if e = X.faceE f 1 then 1 else 0)
    + (if e = X.faceE f 2 then 1 else 0)

/-- Every oriented triangulation gives incidence data with `boundary ∘ boundary = 0`. -/
def incidence : Incidence R nV nE nF where
  b1 := X.b1 R
  b2 := X.b2 R
  b1_b2 := by
    intro f v
    have key : ∀ (e0 : Fin nE), fsum nE (fun e => (if e = e0 then (1 : R) else 0) * X.b1 R e v)
        = X.b1 R e0 v := fun e0 => fsum_ite_mul e0 (fun e => X.b1 R e v)
    have h : ∀ e, X.b2 R f e * X.b1 R e v =
        (if e = X.faceE f 0 then (1 : R) else 0) * X.b1 R e v
        - (if e = X.faceE f 1 then (1 : R) else 0) * X.b1 R e v
        + (if e = X.faceE f 2 then (1 : R) else 0) * X.b1 R e v := by
      intro e; unfold b2; grind
    rw [fsum_congr h, fsum_add, fsum_sub, key, key, key]
    obtain ⟨s0, t0⟩ := X.edge0 f
    obtain ⟨s1, t1⟩ := X.edge1 f
    obtain ⟨s2, t2⟩ := X.edge2 f
    unfold b1
    rw [s0, t0, s1, t1, s2, t2]
    grind

end Triangulation

/-! ## A single triangle -/

/-- One triangle on vertices `0, 1, 2` with edges `[12]`, `[02]`, `[01]`. -/
def triangle : Triangulation 3 3 1 where
  src := fun | 0 => 1 | 1 => 0 | 2 => 0
  tgt := fun | 0 => 2 | 1 => 2 | 2 => 1
  faceV := fun _ => fun | 0 => 0 | 1 => 1 | 2 => 2
  faceE := fun _ => fun | 0 => 0 | 1 => 1 | 2 => 2
  edge0 := by decide
  edge1 := by decide
  edge2 := by decide

/-- The incidence data of the triangle over `Int`, as explicit matrices. -/
theorem triangle_b1 :
    (fun e v => (triangle.b1 Int e v)) =
      (fun e v => match e, v with
        | 0, 0 => (0 : Int) | 0, 1 => -1 | 0, 2 => 1
        | 1, 0 => -1 | 1, 1 => 0 | 1, 2 => 1
        | 2, 0 => -1 | 2, 1 => 1 | 2, 2 => 0) := by
  funext e v
  revert e v
  decide

/-- The boundary of the triangle is `[12] - [02] + [01]`, and it is a closed 1-chain over `Int`. -/
theorem triangle_boundary_cycle :
    Cohomology.IsCycle (triangle.incidence Int) (bd2 (triangle.incidence Int) (fun _ => (1 : Int))) :=
  isCycle_bd2 _ _

/-- The boundary 1-chain of the triangle, computed explicitly. -/
theorem triangle_bd2_values :
    bd2 (triangle.incidence Int) (fun _ => (1 : Int)) = fun e => match e with
      | 0 => 1 | 1 => -1 | 2 => 1 := by
  funext e
  revert e
  decide

/-- Gauge cancellation on the triangle, for an arbitrary ring and arbitrary 0-cochain. -/
theorem triangle_gauge_cancellation (R : Type) [CommRing R] (φ : Fin 3 → R) :
    pair 3 (bd2 (triangle.incidence R) (fun _ => (1 : R))) (d0 (triangle.incidence R) φ) = 0 :=
  coboundary_vanishes_on_cycles _ _ (isCycle_bd2 _ _) φ

/-- A numeric check of `<boundary, d0 phi> = 0` for `phi = (5, 7, 11)` over `Int`. -/
theorem triangle_gauge_numeric :
    pair 3 (bd2 (triangle.incidence Int) (fun _ => (1 : Int)))
      (d0 (triangle.incidence Int) (fun | 0 => 5 | 1 => 7 | 2 => 11)) = 0 := by
  decide

end DragonsBreath.Cohomology
