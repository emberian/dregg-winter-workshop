import Dsig.Crypto.ZkSumcheckChar2

/-!
# `Dsig.Crypto.BitzZkGkr`

The layer masks of the zero-knowledge grand-product GKR (`crates/dsig-ring-switch/src/bitz_gkr.rs`,
`prove_zk`). Layer `m` (variables `(x_0, y)`) is replaced by
`V'_m(x_0, y) = V_m~(x_0, y) + y_t (1 + y_t) R_m(x_0, y_w)`, `R_m(x_0, w) = a + b x_0 + c w`.
Per layer the protocol reveals, besides masked sumcheck transcripts,

* the children `A = V'_m(0, y*) = V0 + κ (a + c y*_w)` and `B = V'_m(1, y*) = V1 + κ (a + b + c y*_w)`
  with `κ = y*_t (1 + y*_t)` and `V0, V1` the true children `V_m~(0, y*)`, `V_m~(1, y*)`;
* `C = R_m(x*_0, x*_w)` at the next sumcheck's point `x*`.

`layerTriple` is that map. `layer_mask_bijection`: if `κ` and `x*_w - y*_w` are invertible, the
translation `(a, b, c) ↦ (a + da, b + db, c + dc)` (explicit in `layerShift`) sends the triple of
true children `(V0, V1)` to the triple of any other `(V0', V1')`, with exact two-sided inverse
`layerShift_symm_neg` / `layerShift_add_cancel`. `layer_triple_bijective`: for
fixed children the map `(a, b, c) ↦ (A, B, C)` is a bijection of `F^3` (explicit preimage
`layerPreimage`, and injective), so under uniform `(a, b, c)` the triple is uniform.
`layer_joint_simulator_bijection` composes `layer_mask_bijection` directly with
`Dsig.Crypto.ZkSumcheckChar2.char2_masked_sumcheck_simulator_bijection` into a single-layer joint
`(R_m, G_m)` bijection preserving both `(A, B, C)` and the masked sumcheck transcript.
`Dsig.Crypto.BitzZkGkrCompose` composes all `L` layers together with the final leaf claim and
inhabits `Honest` with the concrete grand-product GKR witness.

`vanish_bool`: the factor `x (1 + x)` is zero on `{0, 1}` in characteristic 2, so `V'_m = V_m`
on the cube and every layer relation is unchanged.

Falsifiers: `falsifier_boolean_point_unmasks` (`κ = 0`: `A = V0` for every mask) and
`falsifier_equal_coordinates_leak` (`x*_w = y*_w`: `κ C - A - x*_0 (B - A) = -(V0 + x*_0 (V1 - V0))`
for every mask, i.e. the triple reveals `V_m~(x*_0, y*)`).

The bad events have probability at most `2 / q` per layer (`y*_t ∈ {0, 1}`) plus `1 / q`
(`x*_w = y*_w`), `q = 2^320`.
-/

namespace Dsig.Crypto.BitzZkGkr

set_option autoImplicit false

open Lean.Grind

variable {F : Type} [CommRing F]

/-- `(A, B, C)` from the true children `(V0, V1)` and the mask `(a, b, c)`. -/
def layerTriple (κ yw x0 xw V0 V1 a b c : F) : F × F × F :=
  (V0 + κ * (a + c * yw), V1 + κ * (a + b + c * yw), a + b * x0 + c * xw)

/-- The mask translation taking children `(V0, V1)` to `(V0', V1')`. -/
def layerShift (kinv sinv yw x0 V0 V1 V0' V1' : F) : F × F × F :=
  let u := kinv * (V0 - V0')
  let v := kinv * (V1 - V1')
  let dc := -(u + (v - u) * x0) * sinv
  (u - dc * yw, v - u, dc)

theorem layer_mask_bijection (κ kinv yw x0 xw sinv V0 V1 V0' V1' : F)
    (hk : κ * kinv = 1) (hs : (xw - yw) * sinv = 1) :
    ∀ a b c : F,
      layerTriple κ yw x0 xw V0 V1 a b c =
        layerTriple κ yw x0 xw V0' V1'
          (a + (layerShift kinv sinv yw x0 V0 V1 V0' V1').1)
          (b + (layerShift kinv sinv yw x0 V0 V1 V0' V1').2.1)
          (c + (layerShift kinv sinv yw x0 V0 V1 V0' V1').2.2) := by
  intro a b c
  simp only [layerTriple, layerShift, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_⟩ <;> grind

/-- The mask that produces a given triple. -/
def layerPreimage (kinv sinv yw x0 V0 V1 A B C : F) : F × F × F :=
  let u := kinv * (A - V0)
  let v := kinv * (B - V1)
  let c := (C - u - (v - u) * x0) * sinv
  (u - c * yw, v - u, c)

/-- For fixed true children the triple map is a bijection of `F^3`: every triple has the
explicit preimage `layerPreimage`, and two masks with the same triple are equal. Under a uniform
mask the revealed triple is therefore uniform, whatever the witness. -/
theorem layer_triple_bijective (κ kinv yw x0 xw sinv V0 V1 : F)
    (hk : κ * kinv = 1) (hs : (xw - yw) * sinv = 1) :
    (∀ A B C : F,
      layerTriple κ yw x0 xw V0 V1 (layerPreimage kinv sinv yw x0 V0 V1 A B C).1
        (layerPreimage kinv sinv yw x0 V0 V1 A B C).2.1 (layerPreimage kinv sinv yw x0 V0 V1 A B C).2.2 =
        (A, B, C)) ∧
    (∀ a b c a' b' c' : F,
      layerTriple κ yw x0 xw V0 V1 a b c = layerTriple κ yw x0 xw V0 V1 a' b' c' →
        a = a' ∧ b = b' ∧ c = c') := by
  refine ⟨fun A B C => ?_, fun a b c a' b' c' h => ?_⟩
  · simp only [layerTriple, layerPreimage, Prod.mk.injEq]
    refine ⟨?_, ?_, ?_⟩ <;> grind
  · simp only [layerTriple, Prod.mk.injEq] at h
    obtain ⟨h1, h2, h3⟩ := h
    have e1 : a + c * yw = a' + c' * yw := by
      have := congrArg (· * kinv) h1; grind
    have e2 : b = b' := by
      have := congrArg (· * kinv) h2; grind
    have e3 : c = c' := by
      have hx : (c - c') * (xw - yw) = 0 := by grind
      have := congrArg (· * sinv) hx; grind
    refine ⟨?_, e2, e3⟩
    rw [e3] at e1; grind

theorem vanish_bool (h2 : (2 : F) = 0) (x : F) (hx : x = 0 ∨ x = 1) : x * (1 + x) = 0 := by
  rcases hx with rfl | rfl <;> grind

/-- Translate a layer mask `R = (a, b, c)` by `layerShift`. -/
def addLayerShift (kinv sinv yw x0 V0 V1 V0' V1' : F) (R : F × F × F) : F × F × F :=
  let s := layerShift kinv sinv yw x0 V0 V1 V0' V1'
  (R.1 + s.1, R.2.1 + s.2.1, R.2.2 + s.2.2)

/-- Swapping `(V0, V1)` and `(V0', V1')` negates `layerShift` over any commutative ring. -/
theorem layerShift_symm_neg (kinv sinv yw x0 V0 V1 V0' V1' : F) :
    layerShift kinv sinv yw x0 V0' V1' V0 V1 =
      (-(layerShift kinv sinv yw x0 V0 V1 V0' V1').1,
       -(layerShift kinv sinv yw x0 V0 V1 V0' V1').2.1,
       -(layerShift kinv sinv yw x0 V0 V1 V0' V1').2.2) := by
  simp only [layerShift, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_⟩ <;> grind

/-- Two-sided inverse of `addLayerShift` over any commutative ring: shifting `(V0, V1) → (V0', V1')`
and then `(V0', V1') → (V0, V1)` returns `R`. -/
theorem layerShift_add_cancel (kinv sinv yw x0 V0 V1 V0' V1' : F) (R : F × F × F) :
    addLayerShift kinv sinv yw x0 V0' V1' V0 V1
      (addLayerShift kinv sinv yw x0 V0 V1 V0' V1' R) = R := by
  rcases R with ⟨a, b, c⟩
  simp only [addLayerShift, layerShift, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_⟩ <;> grind

/-- In characteristic 2, `addLayerShift` is an involution (`s + s = 0`). -/
theorem layerShift_char2_involutive (h2 : (2 : F) = 0) (kinv sinv yw x0 V0 V1 V0' V1' : F)
    (R : F × F × F) :
    addLayerShift kinv sinv yw x0 V0 V1 V0' V1'
      (addLayerShift kinv sinv yw x0 V0 V1 V0' V1' R) = R := by
  rcases R with ⟨a, b, c⟩
  simp only [addLayerShift, layerShift, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_⟩ <;> grind

section SingleLayerJoint

open Dsig.Crypto.ZkSumcheckChar2 (Transcript transcript Consistent pre delta addMask
  char2_masked_sumcheck_simulator_bijection)

/-- Single-layer joint simulator map `(R, G) ↦ (R', G + δ(W R, W' R'))`. -/
def layerJointMap (n : Nat) (deg : Nat → Nat) (r : Nat → F) (rhoInv : F) (pinv : Nat → F)
    (kinv sinv yw x0 V0 V1 V0' V1' : F)
    (W W' : (F × F × F) → Nat → Nat → F)
    (R : F × F × F) (G : Nat → Nat → F) : (F × F × F) × (Nat → Nat → F) :=
  let R' := addLayerShift kinv sinv yw x0 V0 V1 V0' V1' R
  (R', addMask G (delta n deg r rhoInv pinv (W R) (W' R')))

/-- **Single-layer joint `(R_m, G_m)` simulator bijection.**
Composes `layer_mask_bijection` with `char2_masked_sumcheck_simulator_bijection` for one layer:
shifting `R` by `layerShift` matches `(A, B, C)`, hence matches the layer sumcheck's final value
`eqv * (A * B + prevTerm)`, and shifting `G` by `delta` matches the masked sumcheck transcript;
reversing `(V0, V1, W) ↔ (V0', V1', W')` is the exact two-sided inverse. -/
theorem layer_joint_simulator_bijection (h2 : (2 : F) = 0)
    (n : Nat) (deg : Nat → Nat) (r : Nat → F) (rho rhoInv : F) (pinv : Nat → F)
    (claim prevTerm eqv κ kinv yw x0 xw sinv V0 V1 V0' V1' : F)
    (W W' : (F × F × F) → Nat → Nat → F)
    (hk : κ * kinv = 1) (hs : (xw - yw) * sinv = 1)
    (hrho : rho * rhoInv = 1) (hdeg : ∀ k, 1 ≤ deg k)
    (hpinv : ∀ k, k < n → pre r k * pinv k = 1)
    (hW : ∀ R : F × F × F,
      let T := layerTriple κ yw x0 xw V0 V1 R.1 R.2.1 R.2.2
      Consistent n deg r (W R) claim (eqv * (T.1 * T.2.1 + prevTerm)))
    (hW' : ∀ R : F × F × F,
      let T := layerTriple κ yw x0 xw V0' V1' R.1 R.2.1 R.2.2
      Consistent n deg r (W' R) claim (eqv * (T.1 * T.2.1 + prevTerm))) :
    (∀ (R : F × F × F) (G : Nat → Nat → F),
      let RG' := layerJointMap n deg r rhoInv pinv kinv sinv yw x0 V0 V1 V0' V1' W W' R G
      (layerTriple κ yw x0 xw V0 V1 R.1 R.2.1 R.2.2, transcript n deg r rho (W R) G) =
        (layerTriple κ yw x0 xw V0' V1' RG'.1.1 RG'.1.2.1 RG'.1.2.2,
         transcript n deg r rho (W' RG'.1) RG'.2)) ∧
    (∀ (R : F × F × F) (G : Nat → Nat → F),
      let RG' := layerJointMap n deg r rhoInv pinv kinv sinv yw x0 V0 V1 V0' V1' W W' R G
      layerJointMap n deg r rhoInv pinv kinv sinv yw x0 V0' V1' V0 V1 W' W RG'.1 RG'.2 = (R, G)) := by
  refine ⟨fun R G => ?_, fun R G => ?_⟩
  · have hT : layerTriple κ yw x0 xw V0 V1 R.1 R.2.1 R.2.2 =
        layerTriple κ yw x0 xw V0' V1'
          (addLayerShift kinv sinv yw x0 V0 V1 V0' V1' R).1
          (addLayerShift kinv sinv yw x0 V0 V1 V0' V1' R).2.1
          (addLayerShift kinv sinv yw x0 V0 V1 V0' V1' R).2.2 :=
      layer_mask_bijection κ kinv yw x0 xw sinv V0 V1 V0' V1' hk hs R.1 R.2.1 R.2.2
    have h1 := hW R
    have h2' := hW' (addLayerShift kinv sinv yw x0 V0 V1 V0' V1' R)
    dsimp only at h1 h2'
    rw [← hT] at h2'
    have hsc := (char2_masked_sumcheck_simulator_bijection h2 hrho hdeg hpinv h1 h2').1 G
    simp only [layerJointMap]
    exact Prod.ext hT hsc
  · simp only [layerJointMap]
    rw [layerShift_add_cancel kinv sinv yw x0 V0 V1 V0' V1' R]
    refine Prod.ext rfl (funext fun k => funext fun cc => ?_)
    simp only [addMask]
    unfold delta ZkSumcheckChar2.E ZkSumcheckChar2.Dc
    split <;> grind

end SingleLayerJoint

theorem falsifier_boolean_point_unmasks :
    ∀ {F : Type} [CommRing F] (yw x0 xw V0 V1 a b c : F),
      (layerTriple 0 yw x0 xw V0 V1 a b c).1 = V0 := by
  intro F _ yw x0 xw V0 V1 a b c
  simp only [layerTriple]; grind

theorem falsifier_equal_coordinates_leak :
    ∀ {F : Type} [CommRing F] (κ y x0 V0 V1 a b c : F),
      κ * (layerTriple κ y x0 y V0 V1 a b c).2.2 - (layerTriple κ y x0 y V0 V1 a b c).1 -
          x0 * ((layerTriple κ y x0 y V0 V1 a b c).2.1 - (layerTriple κ y x0 y V0 V1 a b c).1) =
        -(V0 + x0 * (V1 - V0)) := by
  intro F _ κ y x0 V0 V1 a b c
  simp only [layerTriple]; grind

end Dsig.Crypto.BitzZkGkr
