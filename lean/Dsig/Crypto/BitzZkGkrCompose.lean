import Dsig.Crypto.ZkSumcheckChar2
import Dsig.Crypto.BitzZkGkr

/-!
# `Dsig.Crypto.BitzZkGkrCompose`

The multi-layer composition of the zero-knowledge grand-product GKR
(`crates/dsig-ring-switch/src/bitz_gkr.rs`, `prove_zk` / `verify_zk`). An `L`-layer run reveals,
per layer `m`, the masked sumcheck transcript of `ZkSumcheckChar2` and the triple
`(A_m, B_m, C_m)` of `BitzZkGkr.layerTriple`. The sumcheck of layer `m` has the claim
`claimOf` (the output claim, then `A + λ (A + B)` of the previous layer) and the final value
`finalOf` (`eq(z, y*) (A_m B_m + κ_{m-1} C_{m-1})`), which are exactly what `verify_zk` checks. Its
round polynomials depend on the witness and on the layer masks `R`.

`gkr_zk_composition`: for fixed coins under the per-layer unit hypotheses of the two component
theorems, two witnesses that are honest for the same output claim have equal views under the mask
map `(R, G) ↦ (shiftR R, shiftG R G)`. The map is triangular: it first moves every `R_m` by
`layerShift`, which makes all the triples, and so every claim and final value, agree; it then moves
every sumcheck mask `G_m` by the translation `delta` between the two witnesses' round polynomials
under their respective `R`. The map for `w' → w` undoes it (characteristic 2), so it is a
bijection of the joint mask space, and under uniform masks the view depends on the witness only
through the output claim.

Bad events, per layer: `κ_m = 0` (`y*_t ∈ {0, 1}`, `2 / q`), `x*_w = y*_w` (`1 / q`), and the
sumcheck's zero coins (`n_m / q`, `ZkSumcheckChar2.zero_challenge_count`); `q = 2^320`. The
counting over all layers is the union of these and is not mechanised here. The teeth of the
hypotheses are `BitzZkGkr.tooth_boolean_point_unmasks`, `BitzZkGkr.tooth_equal_coordinates_leak` and
`ZkSumcheckChar2.tooth_zero_challenge_unmasks`. For the last mask, `C` is opened by the caller's
leaf reduction at its own point: `x0`, `xw` are that point's coordinates, and `xw` must differ
from `yw`.
-/

namespace Dsig.Crypto.BitzZkGkrCompose

set_option autoImplicit false

open Lean.Grind
open Dsig.Crypto.ZkSumcheckChar2
open Dsig.Crypto.BitzZkGkr

variable {F : Type} [CommRing F]

/-- Fixed verifier coins of a zero-knowledge GKR, layer by layer: sumcheck `m` has `n m` rounds
of degrees `deg m`, challenges `r m` and combiner `rho m`; `lam m` merges the children of layer
`m`; `eqv m = eq(z_m, y*_m)`; `κ m, yw m, x0 m, xw m` are the coordinates of mask `m`'s triple
(`x0 m, xw m` belong to the next sumcheck's point, or to the leaf reduction's for the last mask). -/
structure Coins (F : Type) where
  n : Nat → Nat
  deg : Nat → Nat → Nat
  r : Nat → Nat → F
  rho : Nat → F
  lam : Nat → F
  eqv : Nat → F
  κ : Nat → F
  yw : Nat → F
  x0 : Nat → F
  xw : Nat → F

/-- A witness: the true children of every layer at the fixed points, and the honest round
polynomials of every layer's sumcheck as a function of the layer masks `R` (layer `m`'s summand
reads `R m` and `R (m - 1)`). -/
structure Witness (F : Type) where
  V0 : Nat → F
  V1 : Nat → F
  W : (Nat → F × F × F) → Nat → Nat → Nat → F

/-- The revealed triple `(A_m, B_m, C_m)` of mask `m`. -/
def triples (c : Coins F) (w : Witness F) (R : Nat → F × F × F) (m : Nat) : F × F × F :=
  layerTriple (c.κ m) (c.yw m) (c.x0 m) (c.xw m) (w.V0 m) (w.V1 m) (R m).1 (R m).2.1 (R m).2.2

/-- Claim of sumcheck `m`: the output claim for `m = 0`, else `A + λ (A + B)` of the previous
layer, as `verify_zk` computes it. -/
def claimOf (c : Coins F) (out : F) (T : Nat → F × F × F) : Nat → F
  | 0 => out
  | m + 1 => (T m).1 + c.lam m * ((T m).1 + (T m).2.1)

/-- Final value of sumcheck `m`: `eq(z, y*) (A_m B_m + κ_{m-1} C_{m-1})`, the check of
`verify_zk` (no `C` term on the first layer). -/
def finalOf (c : Coins F) (T : Nat → F × F × F) : Nat → F
  | 0 => c.eqv 0 * ((T 0).1 * (T 0).2.1)
  | m + 1 => c.eqv (m + 1) * ((T (m + 1)).1 * (T (m + 1)).2.1 + c.κ m * (T m).2.2)

/-- The witness's round polynomials are honest for the claims and final values its own triples
give, under every choice of layer masks. -/
def Honest (c : Coins F) (out : F) (L : Nat) (w : Witness F) : Prop :=
  ∀ (R : Nat → F × F × F) (m : Nat), m < L →
    Consistent (c.n m) (c.deg m) (c.r m) (w.W R m) (claimOf c out (triples c w R) m)
      (finalOf c (triples c w R) m)

/-- Everything an `L`-layer run reveals: every mask triple and every sumcheck transcript. -/
def view (c : Coins F) (L : Nat) (w : Witness F) (R : Nat → F × F × F) (G : Nat → Nat → Nat → F) :
    (Fin L → F × F × F) × ((m : Fin L) → Transcript F (c.n m)) :=
  (fun m => triples c w R m, fun m => transcript (c.n m) (c.deg m) (c.r m) (c.rho m) (w.W R m) (G m))

/-- First the layer masks: `R_m ↦ R_m + layerShift`. -/
def shiftR (c : Coins F) (kinv sinv : Nat → F) (w w' : Witness F) (R : Nat → F × F × F) :
    Nat → F × F × F := fun m =>
  ((R m).1 + (layerShift (kinv m) (sinv m) (c.yw m) (c.x0 m) (w.V0 m) (w.V1 m) (w'.V0 m) (w'.V1 m)).1,
   (R m).2.1 + (layerShift (kinv m) (sinv m) (c.yw m) (c.x0 m) (w.V0 m) (w.V1 m) (w'.V0 m) (w'.V1 m)).2.1,
   (R m).2.2 + (layerShift (kinv m) (sinv m) (c.yw m) (c.x0 m) (w.V0 m) (w.V1 m) (w'.V0 m) (w'.V1 m)).2.2)

/-- Then every sumcheck mask, by the translation of `char2_masked_sumcheck_simulator_bijection`
between the round polynomials of `w` under `R` and of `w'` under the shifted `R`. -/
def shiftG (c : Coins F) (kinv sinv rhoInv : Nat → F) (pinv : Nat → Nat → F) (w w' : Witness F)
    (R : Nat → F × F × F) (G : Nat → Nat → Nat → F) : Nat → Nat → Nat → F := fun m =>
  addMask (G m) (delta (c.n m) (c.deg m) (c.r m) (rhoInv m) (pinv m) (w.W R m)
    (w'.W (shiftR c kinv sinv w w' R) m))

theorem claimOf_congr (c : Coins F) (out : F) (L : Nat) (T T' : Nat → F × F × F)
    (h : ∀ j, j < L → T j = T' j) (m : Nat) (hm : m < L) : claimOf c out T m = claimOf c out T' m := by
  cases m with
  | zero => rfl
  | succ m => simp only [claimOf, h m (by omega)]

theorem finalOf_congr (c : Coins F) (L : Nat) (T T' : Nat → F × F × F)
    (h : ∀ j, j < L → T j = T' j) (m : Nat) (hm : m < L) : finalOf c T m = finalOf c T' m := by
  cases m with
  | zero => simp only [finalOf, h 0 hm]
  | succ m => simp only [finalOf, h m (by omega), h (m + 1) hm]

theorem shiftR_triples (c : Coins F) (kinv sinv : Nat → F) (w w' : Witness F) (L : Nat)
    (hk : ∀ m, m < L → c.κ m * kinv m = 1) (hs : ∀ m, m < L → (c.xw m - c.yw m) * sinv m = 1)
    (R : Nat → F × F × F) (m : Nat) (hm : m < L) :
    triples c w R m = triples c w' (shiftR c kinv sinv w w' R) m := by
  unfold triples shiftR
  exact layer_mask_bijection (c.κ m) (kinv m) (c.yw m) (c.x0 m) (c.xw m) (sinv m) (w.V0 m) (w.V1 m)
    (w'.V0 m) (w'.V1 m) (hk m hm) (hs m hm) (R m).1 (R m).2.1 (R m).2.2

theorem shiftR_inv (h2 : (2 : F) = 0) (c : Coins F) (kinv sinv : Nat → F) (w w' : Witness F)
    (R : Nat → F × F × F) : shiftR c kinv sinv w' w (shiftR c kinv sinv w w' R) = R := by
  funext m
  simp only [shiftR, layerShift]
  apply Prod.ext <;> simp only
  · grind
  · apply Prod.ext <;> simp only <;> grind

/-- **Composition.** For fixed coins with `κ_m`, `x*_w - y*_w` (per layer), `ρ_m` and the
sumcheck prefixes invertible, two honest witnesses with the same output claim have the same view
under masks related by `(R, G) ↦ (shiftR R, shiftG R G)`, and the map for `w' → w` undoes the map
for `w → w'`, so it is a bijection of the joint mask space `(R, G)`. Under uniform masks the view
of an `L`-layer zero-knowledge GKR (all triples, all sumcheck transcripts) depends on the witness
only through its output claim. -/
theorem gkr_zk_composition (h2 : (2 : F) = 0) (L : Nat) (c : Coins F) (out : F)
    (kinv sinv rhoInv : Nat → F) (pinv : Nat → Nat → F)
    (hk : ∀ m, m < L → c.κ m * kinv m = 1) (hs : ∀ m, m < L → (c.xw m - c.yw m) * sinv m = 1)
    (hrho : ∀ m, m < L → c.rho m * rhoInv m = 1) (hdeg : ∀ m k, 1 ≤ c.deg m k)
    (hpinv : ∀ m k, m < L → k < c.n m → pre (c.r m) k * pinv m k = 1)
    (w w' : Witness F) (hw : Honest c out L w) (hw' : Honest c out L w') :
    (∀ R G, view c L w R G =
      view c L w' (shiftR c kinv sinv w w' R) (shiftG c kinv sinv rhoInv pinv w w' R G)) ∧
    (∀ R G, shiftR c kinv sinv w' w (shiftR c kinv sinv w w' R) = R ∧
      shiftG c kinv sinv rhoInv pinv w' w (shiftR c kinv sinv w w' R)
        (shiftG c kinv sinv rhoInv pinv w w' R G) = G) := by
  refine ⟨fun R G => ?_, fun R G => ⟨shiftR_inv h2 c kinv sinv w w' R, ?_⟩⟩
  · have hT : ∀ j, j < L → triples c w R j = triples c w' (shiftR c kinv sinv w w' R) j :=
      fun j hj => shiftR_triples c kinv sinv w w' L hk hs R j hj
    unfold view
    apply Prod.ext
    · funext m; exact hT m.val m.isLt
    · funext m
      have hm := m.isLt
      have h1 := hw R m.val hm
      have h2' := hw' (shiftR c kinv sinv w w' R) m.val hm
      rw [← claimOf_congr c out L _ _ hT m.val hm, ← finalOf_congr c L _ _ hT m.val hm] at h2'
      exact (char2_masked_sumcheck_simulator_bijection h2 (hrho m.val hm) (hdeg m.val)
        (fun k hk' => hpinv m.val k hm hk') h1 h2').1 (G m.val)
  · funext m k cc
    simp only [shiftG, addMask, shiftR_inv h2 c kinv sinv w w' R]
    unfold delta E Dc
    split <;> grind
