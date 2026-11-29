import Dsig.Tooth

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
true children `(V0, V1)` to the triple of any other `(V0', V1')`, and has an explicit inverse, so
under uniform `(a, b, c)` the triple is distributed independently of the witness. The layer's
masked sumcheck has claim `A_{m-1} + λ (A_{m-1} + B_{m-1})` and final value
`eq(z, y*) (A B + κ_{m-1} C_{m-1})`, functions of the triples and the coins, so
`Dsig.Crypto.ZkSumcheckChar2.char2_masked_sumcheck_simulator_bijection` applies to it with the
`R` masks fixed: the joint translation of `(R, g)` is triangular (first `R`, then each `g` given
`R`), hence a bijection.

`vanish_bool`: the factor `x (1 + x)` is zero on `{0, 1}` in characteristic 2, so `V'_m = V_m`
on the cube and every layer relation is unchanged.

Teeth: `tooth_boolean_point_unmasks` (`κ = 0`: `A = V0` for every mask) and
`tooth_equal_coordinates_leak` (`x*_w = y*_w`: `κ C - A - x*_0 (B - A) = -(V0 + x*_0 (V1 - V0))`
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
    (∀ a b c : F,
      layerTriple κ yw x0 xw V0 V1 a b c =
        layerTriple κ yw x0 xw V0' V1'
          (a + (layerShift kinv sinv yw x0 V0 V1 V0' V1').1)
          (b + (layerShift kinv sinv yw x0 V0 V1 V0' V1').2.1)
          (c + (layerShift kinv sinv yw x0 V0 V1 V0' V1').2.2)) ∧
    (∀ a b c : F,
      (a + (layerShift kinv sinv yw x0 V0 V1 V0' V1').1 - (layerShift kinv sinv yw x0 V0 V1 V0' V1').1,
       b + (layerShift kinv sinv yw x0 V0 V1 V0' V1').2.1 - (layerShift kinv sinv yw x0 V0 V1 V0' V1').2.1,
       c + (layerShift kinv sinv yw x0 V0 V1 V0' V1').2.2 - (layerShift kinv sinv yw x0 V0 V1 V0' V1').2.2) =
        (a, b, c)) := by
  refine ⟨fun a b c => ?_, fun a b c => ?_⟩
  · simp only [layerTriple, layerShift, Prod.mk.injEq]
    refine ⟨?_, ?_, ?_⟩ <;> grind
  · simp only [Prod.mk.injEq]; refine ⟨?_, ?_, ?_⟩ <;> grind

theorem vanish_bool (h2 : (2 : F) = 0) (x : F) (hx : x = 0 ∨ x = 1) : x * (1 + x) = 0 := by
  rcases hx with rfl | rfl <;> grind

#tooth tooth_boolean_point_unmasks :
    ∀ {F : Type} [CommRing F] (yw x0 xw V0 V1 a b c : F),
      (layerTriple 0 yw x0 xw V0 V1 a b c).1 = V0 := by
  intro F _ yw x0 xw V0 V1 a b c
  simp only [layerTriple]; grind

#tooth tooth_equal_coordinates_leak :
    ∀ {F : Type} [CommRing F] (κ y x0 V0 V1 a b c : F),
      κ * (layerTriple κ y x0 y V0 V1 a b c).2.2 - (layerTriple κ y x0 y V0 V1 a b c).1 -
          x0 * ((layerTriple κ y x0 y V0 V1 a b c).2.1 - (layerTriple κ y x0 y V0 V1 a b c).1) =
        -(V0 + x0 * (V1 - V0)) := by
  intro F _ κ y x0 V0 V1 a b c
  simp only [layerTriple]; grind

end Dsig.Crypto.BitzZkGkr
