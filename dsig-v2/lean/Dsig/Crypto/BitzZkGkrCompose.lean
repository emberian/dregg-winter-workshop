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

`gkr_zk_composition` / `gkr_zk_full_simulator_bijection`: for fixed coins under the per-layer unit
hypotheses of the two component theorems, two witnesses that are honest for the same output claim
have equal views — including all `L` mask triples, all `L` masked sumcheck transcripts, and the
final `ZkLeafClaim` (`leafClaimOf`, `fullGkrView`) — under the mask map
`(R, G) ↦ (shiftR R, shiftG R G)`. The map is triangular: it first moves every `R_m` by
`layerShift`, which makes all the triples, and so every claim, final value and leaf claim, agree;
it then moves every sumcheck mask `G_m` by the translation `delta` between the two witnesses' round
polynomials under their respective `R`. The map for `w' → w` undoes it (characteristic 2), so it is
a bijection of the joint mask space, and under uniform masks the view depends on the witness only
through the output claim (`Dsig.Crypto.BitzZkHvzk.gkr_zk_uniform_mask_count_eq` mechanises the
finite-mask counting corollary).

`gpWitness` / `gpWitness_honest`: constructs the concrete `L`-layer grand-product GKR witness from
any hypercube leaf table (`V_{m-1}(y) = V_m(0, y) · V_m(1, y)` and randomized layer extension
`V'_m(x_0, y) = V_m~(x_0, y) + y_{last}(1 + y_{last}) R_m(x_0, y_0)` with round degrees
`if k + 1 = n_m then 5 else 3` matching `zk_layer_degrees` in `bitz_gkr.rs`) and proves `Honest`,
windowing, and the final randomized leaf-claim identity `gpWitness_leafClaim`.

Bad events, per layer: `κ_m = 0` (`y*_t ∈ {0, 1}`, `2 / q`), `x*_w = y*_w` (`1 / q`), and the
sumcheck's zero coins (`n_m / q`, `ZkSumcheckChar2.zero_challenge_count`); `q = 2^320`. The
counting over all layers is the union of these and is not mechanised here. The falsifiers of the
hypotheses are `BitzZkGkr.falsifier_boolean_point_unmasks`, `BitzZkGkr.falsifier_equal_coordinates_leak` and
`ZkSumcheckChar2.falsifier_zero_challenge_unmasks`. For the last mask, `C` is opened by the caller's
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

/-! ## Extended view with the final `ZkLeafClaim` -/

/-- Final `ZkLeafClaim.value` (`bitz_gkr.rs:593`):
`A_{L-1} + λ_{L-1} (A_{L-1} + B_{L-1})` from the last layer's triple. -/
def leafClaimOf (c : Coins F) (T : Nat → F × F × F) (L : Nat) : F :=
  (T (L - 1)).1 + c.lam (L - 1) * ((T (L - 1)).1 + (T (L - 1)).2.1)

/-- Everything an `L`-layer zero-knowledge GKR outputs to the verifier and caller: all `L` triples,
all `L` masked sumcheck transcripts, and the final `ZkLeafClaim` value. -/
def fullGkrView (c : Coins F) (L : Nat) (w : Witness F) (R : Nat → F × F × F)
    (G : Nat → Nat → Nat → F) :
    ((Fin L → F × F × F) × ((m : Fin L) → Transcript F (c.n m))) × F :=
  (view c L w R G, leafClaimOf c (triples c w R) L)

theorem leafClaimOf_congr (c : Coins F) (L : Nat) (hL : 0 < L) (T T' : Nat → F × F × F)
    (h : ∀ j, j < L → T j = T' j) : leafClaimOf c T L = leafClaimOf c T' L := by
  unfold leafClaimOf
  rw [h (L - 1) (by omega)]

/-- **Full multi-layer GKR simulator bijection (including `ZkLeafClaim`).**
For `L ≥ 1` under the per-layer invertibility hypotheses, the joint map `(R, G) ↦ (shiftR R, shiftG R G)`
is a two-sided bijection preserving all `L` mask triples, all `L` masked sumcheck transcripts, and
the final `ZkLeafClaim`. -/
theorem gkr_zk_full_simulator_bijection (h2 : (2 : F) = 0) (L : Nat) (hL : 0 < L)
    (c : Coins F) (out : F)
    (kinv sinv rhoInv : Nat → F) (pinv : Nat → Nat → F)
    (hk : ∀ m, m < L → c.κ m * kinv m = 1) (hs : ∀ m, m < L → (c.xw m - c.yw m) * sinv m = 1)
    (hrho : ∀ m, m < L → c.rho m * rhoInv m = 1) (hdeg : ∀ m k, 1 ≤ c.deg m k)
    (hpinv : ∀ m k, m < L → k < c.n m → pre (c.r m) k * pinv m k = 1)
    (w w' : Witness F) (hw : Honest c out L w) (hw' : Honest c out L w') :
    (∀ R G, fullGkrView c L w R G =
      fullGkrView c L w' (shiftR c kinv sinv w w' R) (shiftG c kinv sinv rhoInv pinv w w' R G)) ∧
    (∀ R G, shiftR c kinv sinv w' w (shiftR c kinv sinv w w' R) = R ∧
      shiftG c kinv sinv rhoInv pinv w' w (shiftR c kinv sinv w w' R)
        (shiftG c kinv sinv rhoInv pinv w w' R G) = G) := by
  have hcomp := gkr_zk_composition h2 L c out kinv sinv rhoInv pinv hk hs hrho hdeg hpinv w w' hw hw'
  refine ⟨fun R G => ?_, hcomp.2⟩
  unfold fullGkrView
  refine Prod.ext (hcomp.1 R G) ?_
  exact leafClaimOf_congr c L hL _ _ fun j hj => shiftR_triples c kinv sinv w w' L hk hs R j hj

/-! ## Concrete grand-product GKR witness inhabitant (`gpWitness`, `gpWitness_honest`) -/

section ConcreteGrandProduct

/-- Prepend `x0` as coordinate `0`, shifting `y` up by one. -/
def consPt (x0 : F) (y : Nat → F) : Nat → F
  | 0 => x0
  | j + 1 => y j

/-- Zero out coordinates `i ≥ n`. -/
def truncPt (n : Nat) (y : Nat → F) : Nat → F :=
  fun i => if i < n then y i else 0

/-- Restrict a hypercube table to its first `n` coordinates. -/
def cleanTable (n : Nat) (f : (Nat → F) → F) (y : Nat → F) : F :=
  f (truncPt n y)

theorem cleanTable_congr (n : Nat) (f : (Nat → F) → F) {y y' : Nat → F}
    (h : ∀ i, i < n → y i = y' i) : cleanTable n f y = cleanTable n f y' := by
  unfold cleanTable
  congr 1
  funext i
  by_cases hi : i < n
  · simp [truncPt, hi, h i hi]
  · simp [truncPt, hi]

theorem cleanTable_idem (n : Nat) (f : (Nat → F) → F) (y : Nat → F) :
    cleanTable n (cleanTable n f) y = cleanTable n f y := by
  unfold cleanTable
  congr 1
  funext i
  by_cases hi : i < n <;> simp [truncPt, hi]

/-- `k` product folds from a leaf table: `V(y) = V'(0, y) · V'(1, y)`. -/
def gpFromLeaf : Nat → ((Nat → F) → F) → (Nat → F) → F
  | 0, leaf, y => leaf y
  | k + 1, leaf, y => gpFromLeaf k leaf (consPt 0 y) * gpFromLeaf k leaf (consPt 1 y)

/-- Layer `t` (`0 ≤ t ≤ L`) of an `L`-layer grand-product tree (`t = 0` outputs, `t = L` leaves). -/
def gpLayerVal (L : Nat) (leaf : (Nat → F) → F) (t : Nat) : (Nat → F) → F :=
  gpFromLeaf (L - t) leaf

theorem gpLayerVal_step (L : Nat) (leaf : (Nat → F) → F) {m : Nat} (hm : m < L) (y : Nat → F) :
    gpLayerVal L leaf m y =
      gpLayerVal L leaf (m + 1) (consPt 0 y) * gpLayerVal L leaf (m + 1) (consPt 1 y) := by
  unfold gpLayerVal
  rw [show L - m = (L - (m + 1)) + 1 by omega]
  rfl

theorem gpFromLeaf_congr : ∀ (k n : Nat) (leaf : (Nat → F) → F),
    (∀ y y', (∀ i, i < n + k → y i = y' i) → leaf y = leaf y') →
    ∀ y y', (∀ i, i < n → y i = y' i) → gpFromLeaf k leaf y = gpFromLeaf k leaf y'
  | 0, n, leaf, hleaf, y, y', hy => hleaf y y' (by simpa using hy)
  | k + 1, n, leaf, hleaf, y, y', hy => by
      have ih := gpFromLeaf_congr k (n + 1) leaf
        (fun u v huv => hleaf u v fun i hi => huv i (by omega))
      have hstep : ∀ bit : F, ∀ i, i < n + 1 → consPt bit y i = consPt bit y' i := by
        intro bit i hi
        cases i with
        | zero => rfl
        | succ j => exact hy j (by omega)
      simp only [gpFromLeaf]
      rw [ih (consPt 0 y) (consPt 0 y') (hstep 0), ih (consPt 1 y) (consPt 1 y') (hstep 1)]

theorem cleanTable_gpLayerVal (b L m : Nat) (hm : m ≤ L) (leaf : (Nat → F) → F) (y : Nat → F) :
    cleanTable (b + m) (gpLayerVal L (cleanTable (b + L) leaf) m) y =
      gpLayerVal L (cleanTable (b + L) leaf) m y := by
  unfold cleanTable gpLayerVal
  refine gpFromLeaf_congr (L - m) (b + m) (cleanTable (b + L) leaf)
    (fun u v huv => cleanTable_congr (b + L) leaf fun i hi => huv i (by omega))
    (truncPt (b + m) y) y fun i hi => ?_
  simp [truncPt, hi]

/-- Single-variable equality polynomial `eq1(z, x) = (1 - z)(1 - x) + z x`. -/
def eq1 (z x : F) : F := (1 - z) * (1 - x) + z * x

/-- `n`-variable equality polynomial `Π_{i < n} eq1(z_i, y_i)`. -/
def eqPoly (n : Nat) (z y : Nat → F) : F :=
  pprod n (fun i => eq1 (z i) (y i))

/-- Multilinear extension of `f` on `n` variables evaluated at `z`. -/
def mle (n : Nat) (f : (Nat → F) → F) (z : Nat → F) : F :=
  cube (fun y => cleanTable n f y * eqPoly n z y) 0 n (fun _ => 0)

/-- Vanishing polynomial `x (1 + x)` of `{0, 1}` in characteristic 2. -/
def vanish (x : F) : F := x * (1 + x)

/-- Bivariate affine mask `R(u, v) = a + b u + c v`. -/
def ldeEval (R : F × F × F) (u v : F) : F :=
  R.1 + R.2.1 * u + R.2.2 * v

/-- Randomized layer polynomial `V'_m(x_0, y) = V_{m+1}~(x_0, y) + vanish(y_{n-1}) R_m(x_0, y_0)`. -/
def gpRandExt (n : Nat) (V : (Nat → F) → F) (R : F × F × F) (x0 : F) (y : Nat → F) : F :=
  mle (1 + n) V (consPt x0 y) + vanish (y (n - 1)) * ldeEval R x0 (y 0)

/-- `eq` challenge point `z_m` of layer `m` (`z_0` on layer `0`, `(λ_{m-1}, y*_{m-1})` thereafter). -/
def gkrPoint (c : Coins F) (z0 : Nat → F) : Nat → Nat → F
  | 0 => z0
  | m + 1 => consPt (c.lam m) (c.r m)

/-- Coin-coupling invariants of `prove_zk` / `verify_zk` (`bitz_gkr.rs`) for `b` batch variables and
`L` product layers starting at output evaluation point `z0`. -/
structure GkrShape (c : Coins F) (b L : Nat) (z0 : Nat → F) : Prop where
  hb : 2 ≤ b
  hn : ∀ m, m < L → c.n m = b + m
  hdeg : ∀ m k, m < L → k < c.n m → c.deg m k = if k + 1 = c.n m then 5 else 3
  heqv : ∀ m, m < L → c.eqv m = eqPoly (c.n m) (gkrPoint c z0 m) (c.r m)
  hκ : ∀ m, m < L → c.κ m = vanish (c.r m (c.n m - 1))
  hyw : ∀ m, m < L → c.yw m = c.r m 0
  hx0 : ∀ m, m + 1 < L → c.x0 m = c.r (m + 1) 0
  hxw : ∀ m, m + 1 < L → c.xw m = c.r (m + 1) 1

/-- Master congruence and boolean-range invariant for `cube`. -/
theorem cube_congr_lt (N : Nat) (f g : (Nat → F) → F) :
    ∀ (m lo : Nat) (x x' : Nat → F), lo + m ≤ N →
    (∀ j, j < N → ¬ (lo ≤ j ∧ j < lo + m) → x j = x' j) →
    (∀ y y',
      (∀ j, ¬ (lo ≤ j ∧ j < lo + m) → y j = x j) →
      (∀ j, lo ≤ j → j < lo + m → y j = 0 ∨ y j = 1) →
      (∀ j, j < N → y j = y' j) → f y = g y') →
    cube f lo m x = cube g lo m x'
  | 0, lo, x, x', _, hx, hfg =>
      hfg x x' (fun _ _ => rfl) (fun _ h1 h2 => by omega) (fun j hj => hx j hj (by omega))
  | m + 1, lo, x, x', hle, hx, hfg => by
      simp only [cube]
      have hbranch : ∀ (v : F), (v = 0 ∨ v = 1) →
          cube f (lo + 1) m (upd x lo v) = cube g (lo + 1) m (upd x' lo v) := by
        intro v hv
        refine cube_congr_lt N f g m (lo + 1) (upd x lo v) (upd x' lo v) (by omega)
          (fun j hj hnot => ?_) (fun y y' hyfix hybool hy => ?_)
        · by_cases hjl : j = lo
          · subst hjl; simp [upd]
          · simp only [upd, hjl, ↓reduceIte]
            exact hx j hj (by omega)
        · refine hfg y y' (fun j hnot => ?_) (fun j hj1 hj2 => ?_) hy
          · have hnot' : ¬ (lo + 1 ≤ j ∧ j < lo + 1 + m) := by omega
            have hjl : j ≠ lo := by omega
            rw [hyfix j hnot']
            simp [upd, hjl]
          · by_cases hjl : j = lo
            · subst hjl
              have hnot' : ¬ (j + 1 ≤ j ∧ j < j + 1 + m) := by omega
              rw [hyfix j hnot']
              simpa [upd] using hv
            · exact hybool j (by omega) (by omega)
      rw [hbranch 0 (Or.inl rfl), hbranch 1 (Or.inr rfl)]

theorem cube_smul_left (s : F) (f : (Nat → F) → F) : ∀ (m lo : Nat) (x : Nat → F),
    cube (fun y => s * f y) lo m x = s * cube f lo m x
  | 0, _, _ => rfl
  | m + 1, lo, x => by simp only [cube, cube_smul_left s f m]; grind

theorem cube_smul_right (s : F) (f : (Nat → F) → F) : ∀ (m lo : Nat) (x : Nat → F),
    cube (fun y => f y * s) lo m x = cube f lo m x * s
  | 0, _, _ => rfl
  | m + 1, lo, x => by simp only [cube, cube_smul_right s f m]; grind

omit [CommRing F] in
theorem upd_consPt (v : F) (x : Nat → F) (lo : Nat) (b : F) :
    upd (consPt v x) (lo + 1) b = consPt v (upd x lo b) := by
  funext i
  cases i with
  | zero => simp [upd, consPt]
  | succ j =>
      change (if j + 1 = lo + 1 then b else x j) = (if j = lo then b else x j)
      by_cases h : j = lo <;> simp [h]

theorem cube_consPt (h : (Nat → F) → F) : ∀ (m lo : Nat) (v : F) (x : Nat → F),
    cube h (lo + 1) m (consPt v x) = cube (fun y => h (consPt v y)) lo m x
  | 0, _, _, _ => rfl
  | m + 1, lo, v, x => by
      simp only [cube, upd_consPt, cube_consPt h m (lo + 1)]

theorem pprod_succ_head (n : Nat) (f : Nat → F) :
    pprod (n + 1) f = f 0 * pprod n (fun i => f (i + 1)) := by
  induction n with
  | zero => simp [pprod]; grind
  | succ n ih =>
      change pprod (n + 1) f * f (n + 1) = f 0 * (pprod n (fun i => f (i + 1)) * f (n + 1))
      rw [ih]
      grind

theorem eqPoly_consPt (n : Nat) (x0 v : F) (z y : Nat → F) :
    eqPoly (n + 1) (consPt x0 z) (consPt v y) = eq1 x0 v * eqPoly n z y := by
  unfold eqPoly
  rw [pprod_succ_head]
  rfl

/-- Variable-0 folding of `mle`: `f~(λ, z) = (1 - λ) f~(0, z) + λ f~(1, z)`. -/
theorem mle_consPt (n : Nat) (f : (Nat → F) → F) (lam : F) (z : Nat → F) :
    mle (1 + n) f (consPt lam z) =
      (1 - lam) * mle n (fun y => cleanTable (1 + n) f (consPt 0 y)) z +
        lam * mle n (fun y => cleanTable (1 + n) f (consPt 1 y)) z := by
  unfold mle
  rw [show 1 + n = n + 1 by omega]
  simp only [cube]
  have hu0 : upd (fun _ => (0 : F)) 0 0 = consPt 0 (fun _ => 0) := by
    funext i; cases i <;> simp [upd, consPt]
  have hu1 : upd (fun _ => (0 : F)) 0 1 = consPt 1 (fun _ => 0) := by
    funext i; cases i <;> simp [upd, consPt]
  rw [hu0, hu1, cube_consPt, cube_consPt]
  have heq_clean : ∀ (bit : F) (y : Nat → F),
      cleanTable n (fun u => cleanTable (n + 1) f (consPt bit u)) y =
        cleanTable (n + 1) f (consPt bit y) := by
    intro bit y
    change f (truncPt (n + 1) (consPt bit (truncPt n y))) = f (truncPt (n + 1) (consPt bit y))
    congr 1
    funext i
    cases i with
    | zero =>
        have hpos : 0 < n + 1 := Nat.succ_pos n
        simp [truncPt, hpos, consPt]
    | succ j =>
        by_cases hj : j < n
        · have hj1 : j + 1 < n + 1 := by omega
          simp [truncPt, hj, hj1, consPt]
        · have hj1 : ¬ (j + 1 < n + 1) := by omega
          simp [truncPt, hj1]
  have hb0 : cube (fun y => cleanTable (n + 1) f (consPt 0 y) * eqPoly (n + 1) (consPt lam z) (consPt 0 y)) 0 n (fun _ => 0) =
      (1 - lam) * cube (fun y => cleanTable n (fun u => cleanTable (n + 1) f (consPt 0 u)) y * eqPoly n z y) 0 n (fun _ => 0) := by
    rw [← cube_smul_left]
    refine cube_congr_lt n _ _ n 0 _ _ (by omega) (fun _ _ _ => rfl) fun y y' _ _ hy => ?_
    have hy_eq : eqPoly n z y = eqPoly n z y' := pprod_congr n _ _ fun i hi => by rw [hy i hi]
    have hf_eq : cleanTable (n + 1) f (consPt 0 y) = cleanTable (n + 1) f (consPt 0 y') :=
      cleanTable_congr (n + 1) f fun i hi => by cases i with | zero => rfl | succ j => exact hy j (by omega)
    rw [eqPoly_consPt, heq_clean 0 y', hy_eq, hf_eq]
    unfold eq1; grind
  have hb1 : cube (fun y => cleanTable (n + 1) f (consPt 1 y) * eqPoly (n + 1) (consPt lam z) (consPt 1 y)) 0 n (fun _ => 0) =
      lam * cube (fun y => cleanTable n (fun u => cleanTable (n + 1) f (consPt 1 u)) y * eqPoly n z y) 0 n (fun _ => 0) := by
    rw [← cube_smul_left]
    refine cube_congr_lt n _ _ n 0 _ _ (by omega) (fun _ _ _ => rfl) fun y y' _ _ hy => ?_
    have hy_eq : eqPoly n z y = eqPoly n z y' := pprod_congr n _ _ fun i hi => by rw [hy i hi]
    have hf_eq : cleanTable (n + 1) f (consPt 1 y) = cleanTable (n + 1) f (consPt 1 y') :=
      cleanTable_congr (n + 1) f fun i hi => by cases i with | zero => rfl | succ j => exact hy j (by omega)
    rw [eqPoly_consPt, heq_clean 1 y', hy_eq, hf_eq]
    unfold eq1; grind
  rw [hb0, hb1]

/-- Tail equality polynomial `Π_{j < n, lo ≤ j} eq1(b_j, y_j)`. -/
def eqFrom (lo n : Nat) (b y : Nat → F) : F :=
  pprod n (fun j => if lo ≤ j then eq1 (b j) (y j) else 1)

theorem eqFrom_step {lo n : Nat} (hlo : lo < n) (b y : Nat → F) :
    eqFrom lo n b y = eq1 (b lo) (y lo) * eqFrom (lo + 1) n b y := by
  unfold eqFrom
  have hrew : (fun j => if lo ≤ j then eq1 (b j) (y j) else 1) =
      (fun j => if j = lo then eq1 (b lo) (y lo) else (if lo + 1 ≤ j then eq1 (b j) (y j) else 1)) := by
    funext j
    by_cases hjl : j = lo
    · subst hjl; simp
    · have : (lo ≤ j) = (lo + 1 ≤ j) := propext ⟨by omega, by omega⟩
      simp [hjl, this]
  rw [hrew, pprod_factor lo _ _ n hlo]
  congr 1
  refine pprod_congr n _ _ fun j _ => ?_
  by_cases hjl : j = lo
  · subst hjl; simp [show ¬ (j + 1 ≤ j) by omega]
  · simp [hjl]

theorem cube_eqFrom_bool (n : Nat) (g : (Nat → F) → F)
    (hg : ∀ u v, (∀ j, j < n → u j = v j) → g u = g v) :
    ∀ (m lo : Nat) (b x : Nat → F), lo + m = n →
    (∀ j, lo ≤ j → j < n → b j = 0 ∨ b j = 1) →
    cube (fun y => g y * eqFrom lo n b y) lo m x =
      g (fun j => if lo ≤ j ∧ j < n then b j else x j)
  | 0, lo, b, x, hlm, _ => by
      simp only [cube]
      have hon : eqFrom lo n b x = 1 := by
        unfold eqFrom
        rw [pprod_congr n _ (fun _ => 1) fun j hj => by simp [show ¬ lo ≤ j by omega], pprod_one]
      rw [hon]
      have hgx : g x = g (fun j => if lo ≤ j ∧ j < n then b j else x j) :=
        hg _ _ fun j hj => by simp [show ¬ (lo ≤ j ∧ j < n) by omega]
      rw [← hgx]; grind
  | m + 1, lo, b, x, hlm, hbool => by
      have hlo : lo < n := by omega
      simp only [cube]
      rcases hbool lo (Nat.le_refl lo) hlo with hb0 | hb1
      · have hz1 : cube (fun y => g y * eqFrom lo n b y) (lo + 1) m (upd x lo 1) = 0 := by
          refine Eq.trans ?_ (cube_zero m (lo + 1) (upd x lo 1))
          refine cube_congr_lt n _ _ m (lo + 1) _ _ (by omega) (fun _ _ _ => rfl) fun y _ hyfix _ _ => ?_
          have hylo : y lo = 1 := by
            have := hyfix lo (by omega)
            simpa [upd] using this
          rw [eqFrom_step hlo, hb0, hylo]
          unfold eq1; grind
        have hz0 : cube (fun y => g y * eqFrom lo n b y) (lo + 1) m (upd x lo 0) =
            cube (fun y => g y * eqFrom (lo + 1) n b y) (lo + 1) m (upd x lo 0) := by
          refine cube_congr_lt n _ _ m (lo + 1) _ _ (by omega) (fun _ _ _ => rfl) fun y y' hyfix _ hy => ?_
          have hylo : y lo = 0 := by
            have := hyfix lo (by omega)
            simpa [upd] using this
          have hgy : g y = g y' := hg y y' hy
          have heqy : eqFrom (lo + 1) n b y = eqFrom (lo + 1) n b y' :=
            pprod_congr n _ _ fun j hj => by rw [hy j hj]
          rw [eqFrom_step hlo, hb0, hylo, hgy, heqy]
          unfold eq1; grind
        rw [hz1, hz0, cube_eqFrom_bool n g hg m (lo + 1) b (upd x lo 0) (by omega)
          (fun j hj1 hj2 => hbool j (by omega) hj2)]
        have hge : g (fun j => if lo + 1 ≤ j ∧ j < n then b j else upd x lo 0 j) =
            g (fun j => if lo ≤ j ∧ j < n then b j else x j) := by
          refine hg _ _ fun j hj => ?_
          by_cases hjl : j = lo
          · subst hjl; simp [upd, hb0, hlo]
          · have : (lo + 1 ≤ j ∧ j < n) = (lo ≤ j ∧ j < n) := propext ⟨by omega, by omega⟩
            simp [upd, hjl, this]
        rw [hge]; grind
      · have hz0 : cube (fun y => g y * eqFrom lo n b y) (lo + 1) m (upd x lo 0) = 0 := by
          refine Eq.trans ?_ (cube_zero m (lo + 1) (upd x lo 0))
          refine cube_congr_lt n _ _ m (lo + 1) _ _ (by omega) (fun _ _ _ => rfl) fun y _ hyfix _ _ => ?_
          have hylo : y lo = 0 := by
            have := hyfix lo (by omega)
            simpa [upd] using this
          rw [eqFrom_step hlo, hb1, hylo]
          unfold eq1; grind
        have hz1 : cube (fun y => g y * eqFrom lo n b y) (lo + 1) m (upd x lo 1) =
            cube (fun y => g y * eqFrom (lo + 1) n b y) (lo + 1) m (upd x lo 1) := by
          refine cube_congr_lt n _ _ m (lo + 1) _ _ (by omega) (fun _ _ _ => rfl) fun y y' hyfix _ hy => ?_
          have hylo : y lo = 1 := by
            have := hyfix lo (by omega)
            simpa [upd] using this
          have hgy : g y = g y' := hg y y' hy
          have heqy : eqFrom (lo + 1) n b y = eqFrom (lo + 1) n b y' :=
            pprod_congr n _ _ fun j hj => by rw [hy j hj]
          rw [eqFrom_step hlo, hb1, hylo, hgy, heqy]
          unfold eq1; grind
        rw [hz0, hz1, cube_eqFrom_bool n g hg m (lo + 1) b (upd x lo 1) (by omega)
          (fun j hj1 hj2 => hbool j (by omega) hj2)]
        have hge : g (fun j => if lo + 1 ≤ j ∧ j < n then b j else upd x lo 1 j) =
            g (fun j => if lo ≤ j ∧ j < n then b j else x j) := by
          refine hg _ _ fun j hj => ?_
          by_cases hjl : j = lo
          · subst hjl; simp [upd, hb1, hlo]
          · have : (lo + 1 ≤ j ∧ j < n) = (lo ≤ j ∧ j < n) := propext ⟨by omega, by omega⟩
            simp [upd, hjl, this]
        rw [hge]; grind

/-- On boolean points `{0, 1}^n`, `mle n f` agrees with `cleanTable n f`. -/
theorem mle_on_bool (n : Nat) (f : (Nat → F) → F) (b : Nat → F)
    (hb : ∀ j, j < n → b j = 0 ∨ b j = 1) : mle n f b = cleanTable n f b := by
  unfold mle
  have heq : (fun y => cleanTable n f y * eqPoly n b y) =
      (fun y => cleanTable n f y * eqFrom 0 n b y) := by
    funext y; unfold eqPoly eqFrom; simp
  rw [heq, cube_eqFrom_bool n (cleanTable n f) (fun _ _ h => cleanTable_congr n f h) n 0 b (fun _ => 0)
    (by omega) (fun j _ hj => hb j hj)]
  exact cleanTable_congr n f fun j hj => by simp [hj]

/-- `Σ_{y ∈ {0,1}^n} eq(z, y) = 1`. -/
theorem cube_eqPoly_sum (n : Nat) (z : Nat → F) :
    cube (eqPoly n z) 0 n (fun _ => 0) = 1 := by
  unfold eqPoly
  rw [cube_pprod n (fun j v => eq1 (z j) v) n 0 (fun _ => 0) (by omega)]
  rw [pprod_congr n _ (fun _ => 1) fun j hj => by
    simp only [Nat.zero_le, Nat.zero_add, hj, and_self, ↓reduceIte, eq1]; grind]
  exact pprod_one n

/-- `Σ_{y ∈ {0,1}^n} eq(z, y) y_t = z_t` for `t < n`. -/
theorem cube_eqPoly_coord (n : Nat) (z : Nat → F) {t : Nat} (ht : t < n) :
    cube (fun y => eqPoly n z y * y t) 0 n (fun _ => 0) = z t := by
  have hfac : (fun y : Nat → F => eqPoly n z y * y t) =
      (fun y => pprod n (fun j => (if j = t then fun v => eq1 (z j) v * v else fun v => eq1 (z j) v) (y j))) := by
    funext y
    unfold eqPoly
    have hp := pprod_factor t (eq1 (z t) (y t) * y t) (fun j => eq1 (z j) (y j)) n ht
    have hp1 := pprod_factor t (eq1 (z t) (y t)) (fun j => eq1 (z j) (y j)) n ht
    have heq0 : pprod n (fun i => eq1 (z i) (y i)) =
        pprod n (fun j => if j = t then eq1 (z t) (y t) else eq1 (z j) (y j)) :=
      pprod_congr n _ _ fun j _ => by
        by_cases hjt : j = t
        · subst j; simp
        · simp [hjt]
    have hcongr : pprod n (fun j => (if j = t then fun v => eq1 (z j) v * v else fun v => eq1 (z j) v) (y j)) =
        pprod n (fun j => if j = t then eq1 (z t) (y t) * y t else eq1 (z j) (y j)) :=
      pprod_congr n _ _ fun j _ => by
        by_cases hjt : j = t
        · subst j; simp
        · simp [hjt]
    rw [heq0, hp1, hcongr, hp]; grind
  rw [hfac, cube_pprod n _ n 0 (fun _ => 0) (by omega)]
  have hsimp : pprod n (fun j =>
      if 0 ≤ j ∧ j < 0 + n then
        (if j = t then fun v => eq1 (z j) v * v else fun v => eq1 (z j) v) 0 +
        (if j = t then fun v => eq1 (z j) v * v else fun v => eq1 (z j) v) 1
      else (if j = t then fun v => eq1 (z j) v * v else fun v => eq1 (z j) v) 0) =
      pprod n (fun j => if j = t then z t else 1) := by
    refine pprod_congr n _ _ fun j hj => ?_
    simp only [Nat.zero_le, Nat.zero_add, hj, and_self, ↓reduceIte]
    by_cases hjt : j = t
    · subst hjt; simp only [↓reduceIte, eq1]; grind
    · simp only [hjt, ↓reduceIte, eq1]; grind
  rw [hsimp, pprod_factor t (z t) (fun _ => 1) n ht,
    pprod_congr n _ (fun _ => 1) (fun j _ => by by_cases h : j = t <;> simp [h]), pprod_one]
  grind

/-- `Σ_{y ∈ {0,1}^n} eq(z, y) κ R(y_0, y_1) = κ R(z_0, z_1)` whenever `2 ≤ n`. -/
theorem cube_eqPoly_ldeEval {n : Nat} (hn : 2 ≤ n) (z : Nat → F) (κ : F) (R : F × F × F) :
    cube (fun y => eqPoly n z y * (κ * ldeEval R (y 0) (y 1))) 0 n (fun _ => 0) =
      κ * ldeEval R (z 0) (z 1) := by
  have hexpand : (fun y : Nat → F => eqPoly n z y * (κ * ldeEval R (y 0) (y 1))) =
      (fun y => ((κ * R.1) * eqPoly n z y + (κ * R.2.1) * (eqPoly n z y * y 0)) +
        (κ * R.2.2) * (eqPoly n z y * y 1)) := by
    funext y; unfold ldeEval; grind
  rw [hexpand, cube_add, cube_add, cube_smul_left, cube_smul_left, cube_smul_left,
    cube_eqPoly_sum n z, cube_eqPoly_coord n z (by omega), cube_eqPoly_coord n z (by omega)]
  unfold ldeEval; grind

/-! ### Windowed univariate round-polynomial constructors -/

def uAff (a0 a1 : F) : Nat → F :=
  fun c => if c = 0 then a0 else if c = 1 then a1 else 0

def uQuad (a0 a1 a2 : F) : Nat → F :=
  fun c => if c = 0 then a0 else if c = 1 then a1 else if c = 2 then a2 else 0

def uShift (p : Nat → F) : Nat → F
  | 0 => 0
  | c + 1 => p c

def uMulAff (a0 a1 : F) (p : Nat → F) : Nat → F :=
  fun c => a0 * p c + a1 * uShift p c

def uMulQuad (a0 a1 a2 : F) (p : Nat → F) : Nat → F :=
  fun c => a0 * p c + a1 * uShift p c + a2 * uShift (uShift p) c

def affAt (g : F → F) : Nat → F :=
  uAff (g 0) (g 1 - g 0)

theorem ev_uAff (a0 a1 X : F) : ev 1 (uAff a0 a1) X = a0 + a1 * X := by
  simp only [ev, psum, uAff, ↓reduceIte, show ¬ (1 : Nat) = 0 by decide]
  have := Semiring.pow_zero X
  have := Semiring.pow_succ X 0
  grind

theorem ev_uQuad (a0 a1 a2 X : F) : ev 2 (uQuad a0 a1 a2) X = a0 + a1 * X + a2 * (X * X) := by
  simp only [ev, psum, uQuad, ↓reduceIte,
    show ¬ (1 : Nat) = 0 by decide, show ¬ (2 : Nat) = 0 by decide, show ¬ (2 : Nat) = 1 by decide]
  have := Semiring.pow_zero X
  have := Semiring.pow_succ X 0
  have := Semiring.pow_succ X 1
  grind

theorem ev_uShift (p : Nat → F) (X : F) : ∀ d : Nat, ev (d + 1) (uShift p) X = X * ev d p X
  | 0 => by
      simp only [ev, psum, uShift]
      have := Semiring.pow_zero X
      have := Semiring.pow_succ X 0
      grind
  | d + 1 => by
      have ih := ev_uShift p X d
      change ev (d + 1) (uShift p) X + uShift p (d + 2) * X ^ (d + 2) =
        X * (ev d p X + p (d + 1) * X ^ (d + 1))
      rw [ih]
      simp only [uShift, Semiring.pow_succ X (d + 1)]
      grind

theorem ev_pad_zero {d : Nat} (p : Nat → F) (X : F) : ∀ k : Nat,
    (∀ c, d < c → p c = 0) → ev (d + k) p X = ev d p X
  | 0, _ => rfl
  | k + 1, hp => by
      change ev (d + k) p X + p (d + k + 1) * X ^ (d + k + 1) = ev d p X
      rw [hp (d + k + 1) (by omega), ev_pad_zero p X k hp]
      grind

theorem uMulAff_zero_above {d : Nat} (a0 a1 : F) (p : Nat → F)
    (hp : ∀ c, d < c → p c = 0) {c : Nat} (hc : d + 1 < c) : uMulAff a0 a1 p c = 0 := by
  obtain ⟨c', rfl⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by omega⟩
  change a0 * p (c' + 1) + a1 * p c' = 0
  rw [hp (c' + 1) (by omega), hp c' (by omega)]
  grind

theorem ev_uMulAff {d : Nat} (a0 a1 : F) (p : Nat → F) (hp : ∀ c, d < c → p c = 0) (X : F) :
    ev (d + 1) (uMulAff a0 a1 p) X = (a0 + a1 * X) * ev d p X := by
  unfold uMulAff
  rw [ev_add, ev_smul, ev_smul, ev_pad_zero p X 1 hp, ev_uShift]
  grind

theorem uMulQuad_zero_above {d : Nat} (a0 a1 a2 : F) (p : Nat → F)
    (hp : ∀ c, d < c → p c = 0) {c : Nat} (hc : d + 2 < c) : uMulQuad a0 a1 a2 p c = 0 := by
  obtain ⟨c', rfl⟩ : ∃ c', c = c' + 2 := ⟨c - 2, by omega⟩
  change (a0 * p (c' + 2) + a1 * p (c' + 1)) + a2 * p c' = 0
  rw [hp (c' + 2) (by omega), hp (c' + 1) (by omega), hp c' (by omega)]
  grind

theorem ev_uMulQuad {d : Nat} (a0 a1 a2 : F) (p : Nat → F) (hp : ∀ c, d < c → p c = 0) (X : F) :
    ev (d + 2) (uMulQuad a0 a1 a2 p) X = (a0 + a1 * X + a2 * (X * X)) * ev d p X := by
  unfold uMulQuad
  have hs1 : ∀ c, d + 1 < c → uShift p c = 0 := by
    intro c hc; cases c with | zero => omega | succ c' => exact hp c' (by omega)
  rw [ev_add, ev_add, ev_smul, ev_smul, ev_smul,
    ev_pad_zero p X 2 hp,
    show d + 2 = (d + 1) + 1 from rfl,
    ev_pad_zero (uShift p) X 1 hs1,
    ev_uShift (uShift p) X (d + 1),
    ev_uShift p X d]
  grind

theorem eqPoly_upd_affine (n : Nat) (z y0 : Nat → F) {k : Nat} (hk : k < n) (X : F) :
    eqPoly n z (upd y0 k X) = ev 1 (affAt (fun t => eqPoly n z (upd y0 k t))) X := by
  rw [affAt, ev_uAff]
  have hfac : ∀ t : F, eqPoly n z (upd y0 k t) =
      eq1 (z k) t * pprod n (fun i => if i = k then 1 else eq1 (z i) (y0 i)) := by
    intro t
    unfold eqPoly
    have hcongr : pprod n (fun i => eq1 (z i) (upd y0 k t i)) =
        pprod n (fun i => if i = k then eq1 (z k) t else eq1 (z i) (y0 i)) :=
      pprod_congr n _ _ fun i _ => by
        by_cases hik : i = k
        · subst i; simp [upd]
        · simp [upd, hik]
    rw [hcongr, pprod_factor k _ _ n hk]
  rw [hfac X, hfac 0, hfac 1]
  unfold eq1
  grind

theorem mle_consPt_upd_affine (n : Nat) (V : (Nat → F) → F) (bit : F) (y0 : Nat → F)
    {k : Nat} (hk : k < n) (X : F) :
    mle (1 + n) V (consPt bit (upd y0 k X)) =
      ev 1 (affAt (fun t => mle (1 + n) V (consPt bit (upd y0 k t)))) X := by
  rw [affAt, ev_uAff]
  unfold mle
  have hterm : ∀ (w : Nat → F) (t : F),
      cleanTable (1 + n) V w * eqPoly (1 + n) (consPt bit (upd y0 k t)) w =
        cleanTable (1 + n) V w * eqPoly (1 + n) (upd (consPt bit y0) (k + 1) t) w := by
    intro w t; rw [upd_consPt]
  have haff : (fun w : Nat → F => cleanTable (1 + n) V w * eqPoly (1 + n) (consPt bit (upd y0 k X)) w) =
      (fun w => cleanTable (1 + n) V w * eqPoly (1 + n) (consPt bit (upd y0 k 0)) w +
        (cleanTable (1 + n) V w * eqPoly (1 + n) (consPt bit (upd y0 k 1)) w -
         cleanTable (1 + n) V w * eqPoly (1 + n) (consPt bit (upd y0 k 0)) w) * X) := by
    funext w
    rw [hterm w X, hterm w 0, hterm w 1]
    have heq := eqPoly_upd_affine (1 + n) (upd (consPt bit y0) (k + 1) 0) w (k := k + 1) (by omega) X
    have hupd : ∀ t : F, upd (upd (consPt bit y0) (k + 1) 0) (k + 1) t = upd (consPt bit y0) (k + 1) t := by
      intro t; funext i; by_cases hi : i = k + 1 <;> simp [upd, hi]
    have heq' : ∀ t : F, eqPoly (1 + n) (upd (consPt bit y0) (k + 1) t) w =
        eqPoly (1 + n) w (upd (consPt bit y0) (k + 1) t) := by
      intro t; unfold eqPoly; refine pprod_congr _ _ _ fun i _ => ?_; unfold eq1; grind
    rw [heq' X, heq' 0, heq' 1]
    have hlin := eqPoly_upd_affine (1 + n) w (consPt bit y0) (k := k + 1) (by omega) X
    rw [affAt, ev_uAff] at hlin
    rw [hlin]
    grind
  rw [haff, cube_add, cube_smul_right]
  have hsub : cube (fun w => cleanTable (1 + n) V w * eqPoly (1 + n) (consPt bit (upd y0 k 1)) w -
      cleanTable (1 + n) V w * eqPoly (1 + n) (consPt bit (upd y0 k 0)) w) 0 (1 + n) (fun _ => 0) =
      cube (fun w => cleanTable (1 + n) V w * eqPoly (1 + n) (consPt bit (upd y0 k 1)) w) 0 (1 + n) (fun _ => 0) -
      cube (fun w => cleanTable (1 + n) V w * eqPoly (1 + n) (consPt bit (upd y0 k 0)) w) 0 (1 + n) (fun _ => 0) := by
    have hrew : (fun w : Nat → F => cleanTable (1 + n) V w * eqPoly (1 + n) (consPt bit (upd y0 k 1)) w -
        cleanTable (1 + n) V w * eqPoly (1 + n) (consPt bit (upd y0 k 0)) w) =
        (fun w => cleanTable (1 + n) V w * eqPoly (1 + n) (consPt bit (upd y0 k 1)) w +
          (-1) * (cleanTable (1 + n) V w * eqPoly (1 + n) (consPt bit (upd y0 k 0)) w)) := by
      funext w; grind
    rw [hrew, cube_add, cube_smul_left]; grind
  rw [hsub]

theorem prevMask_upd_affine (m : Nat) (κprev : F) (Rprev : F × F × F) (y0 : Nat → F) (k : Nat) (X : F) :
    (if m = 0 then 0 else κprev * ldeEval Rprev (upd y0 k X 0) (upd y0 k X 1)) =
      ev 1 (affAt (fun t => if m = 0 then 0 else κprev * ldeEval Rprev (upd y0 k t 0) (upd y0 k t 1))) X := by
  rw [affAt, ev_uAff]
  by_cases hm : m = 0
  · simp [hm]; grind
  · simp only [hm, ↓reduceIte, ldeEval]
    by_cases hk0 : k = 0
    · subst hk0; simp [upd]; grind
    · by_cases hk1 : k = 1
      · subst hk1; simp [upd]; grind
      · have h0 : (0 : Nat) ≠ k := by omega
        have h1 : (1 : Nat) ≠ k := by omega
        simp [upd, h0, h1]; grind

/-- Layer `m` sumcheck summand `F_m(y)`. -/
def gpLayerSummand (c : Coins F) (b L : Nat) (z0 : Nat → F) (leaf : (Nat → F) → F)
    (R : Nat → F × F × F) (m : Nat) (y : Nat → F) : F :=
  let n := c.n m
  let Vnext := gpLayerVal L (cleanTable (b + L) leaf) (m + 1)
  let prev := if m = 0 then 0 else c.κ (m - 1) * ldeEval (R (m - 1)) (y 0) (y 1)
  eqPoly n (gkrPoint c z0 m) y *
    (gpRandExt n Vnext (R m) 0 y * gpRandExt n Vnext (R m) 1 y + prev)

/-- Honest round-`k` polynomial coefficients of layer `m` (windowed to `0` outside
`m < L ∧ k < c.n m ∧ coeff ≤ c.deg m k`). -/
def gpRoundPoly (c : Coins F) (b L : Nat) (z0 : Nat → F) (leaf : (Nat → F) → F)
    (R : Nat → F × F × F) (m k coeff : Nat) : F :=
  if m < L ∧ k < c.n m then
    let n := c.n m
    let Vnext := gpLayerVal L (cleanTable (b + L) leaf) (m + 1)
    if k + 1 < n then
      let polyAt := fun (y0 : Nat → F) =>
        let eA := affAt (fun t => eqPoly n (gkrPoint c z0 m) (upd y0 k t))
        let v0A := affAt (fun t => mle (1 + n) Vnext (consPt 0 (upd y0 k t)))
        let v1A := affAt (fun t => mle (1 + n) Vnext (consPt 1 (upd y0 k t)))
        let pA := affAt (fun t => if m = 0 then 0 else c.κ (m - 1) * ldeEval (R (m - 1)) (upd y0 k t 0) (upd y0 k t 1))
        fun j => uMulAff (eA 0) (eA 1) (uMulAff (v0A 0) (v0A 1) v1A) j +
          uMulAff (eA 0) (eA 1) pA j
      cube (fun y0 => polyAt y0 coeff) (k + 1) (n - (k + 1)) (roundPoint (c.r m) k 0)
    else
      let y0 := roundPoint (c.r m) k 0
      let eA := affAt (fun t => eqPoly n (gkrPoint c z0 m) (upd y0 k t))
      let v0A := affAt (fun t => mle (1 + n) Vnext (consPt 0 (upd y0 k t)))
      let v1A := affAt (fun t => mle (1 + n) Vnext (consPt 1 (upd y0 k t)))
      let rho0 := ldeEval (R m) 0 (y0 0)
      let rho1 := ldeEval (R m) 1 (y0 0)
      let q0 := uQuad (v0A 0) (v0A 1 + rho0) rho0
      let q1 := uQuad (v1A 0) (v1A 1 + rho1) rho1
      let pA := affAt (fun t => if m = 0 then 0 else c.κ (m - 1) * ldeEval (R (m - 1)) (upd y0 k t 0) (upd y0 k t 1))
      uMulAff (eA 0) (eA 1) (uMulQuad (q0 0) (q0 1) (q0 2) q1) coeff +
        uMulAff (eA 0) (eA 1) pA coeff
  else 0

/-- **Concrete `L`-layer grand-product GKR witness** from any hypercube leaf table `leaf`. -/
def gpWitness (c : Coins F) (b L : Nat) (z0 : Nat → F) (leaf : (Nat → F) → F) : Witness F where
  V0 m := if m < L then mle (1 + c.n m) (gpLayerVal L (cleanTable (b + L) leaf) (m + 1)) (consPt 0 (c.r m)) else 0
  V1 m := if m < L then mle (1 + c.n m) (gpLayerVal L (cleanTable (b + L) leaf) (m + 1)) (consPt 1 (c.r m)) else 0
  W R m k coeff := gpRoundPoly c b L z0 leaf R m k coeff

theorem uAff_zero_above (a0 a1 : F) {c : Nat} (hc : 1 < c) : uAff a0 a1 c = 0 := by
  unfold uAff; simp [show c ≠ 0 by omega, show c ≠ 1 by omega]

theorem uQuad_zero_above (a0 a1 a2 : F) {c : Nat} (hc : 2 < c) : uQuad a0 a1 a2 c = 0 := by
  unfold uQuad; simp [show c ≠ 0 by omega, show c ≠ 1 by omega, show c ≠ 2 by omega]

/-- `gpWitness` is `0` off the coordinates `m < L ∧ k < c.n m ∧ coeff ≤ c.deg m k`
(matching `BitzZkHvzk.Windowed`). -/
theorem gpWitness_windowed {c : Coins F} {b L : Nat} {z0 : Nat → F}
    (hsh : GkrShape c b L z0) (leaf : (Nat → F) → F) :
    (∀ m, L ≤ m → (gpWitness c b L z0 leaf).V0 m = 0) ∧
    (∀ m, L ≤ m → (gpWitness c b L z0 leaf).V1 m = 0) ∧
    (∀ R m k coeff, ¬ (m < L ∧ k < c.n m ∧ coeff ≤ c.deg m k) →
      (gpWitness c b L z0 leaf).W R m k coeff = 0) := by
  refine ⟨fun m hm => by simp [gpWitness, show ¬ m < L by omega],
    fun m hm => by simp [gpWitness, show ¬ m < L by omega],
    fun R m k coeff hnot => ?_⟩
  simp only [gpWitness, gpRoundPoly]
  by_cases hmk : m < L ∧ k < c.n m
  · simp only [hmk, and_self, ↓reduceIte]
    have hdeg := hsh.hdeg m k hmk.1 hmk.2
    have hgt : c.deg m k < coeff := by omega
    rw [hdeg] at hgt
    by_cases hk1 : k + 1 < c.n m
    · have hkne : k + 1 ≠ c.n m := by omega
      simp only [hk1, hkne, ↓reduceIte] at hgt ⊢
      refine Eq.trans ?_ (cube_zero (c.n m - (k + 1)) (k + 1) (roundPoint (c.r m) k 0))
      refine cube_congr_lt (c.n m) _ _ _ _ _ _ (by omega) (fun _ _ _ => rfl) fun y0 _ _ _ _ => ?_
      let eA := affAt (fun t => eqPoly (c.n m) (gkrPoint c z0 m) (upd y0 k t))
      let v0A := affAt (fun t => mle (1 + c.n m) (gpLayerVal L (cleanTable (b + L) leaf) (m + 1)) (consPt 0 (upd y0 k t)))
      let v1A := affAt (fun t => mle (1 + c.n m) (gpLayerVal L (cleanTable (b + L) leaf) (m + 1)) (consPt 1 (upd y0 k t)))
      let pA := affAt (fun t => if m = 0 then 0 else c.κ (m - 1) * ldeEval (R (m - 1)) (upd y0 k t 0) (upd y0 k t 1))
      have h1 : uMulAff (eA 0) (eA 1) (uMulAff (v0A 0) (v0A 1) v1A) coeff = 0 :=
        uMulAff_zero_above _ _ _ (fun c' hc' => uMulAff_zero_above _ _ _ (fun c'' hc'' => uAff_zero_above _ _ hc'') hc') hgt
      have h2 : uMulAff (eA 0) (eA 1) pA coeff = 0 :=
        uMulAff_zero_above _ _ _ (fun c' hc' => uAff_zero_above _ _ hc') (by omega)
      change uMulAff (eA 0) (eA 1) (uMulAff (v0A 0) (v0A 1) v1A) coeff + uMulAff (eA 0) (eA 1) pA coeff = 0
      rw [h1, h2]; grind
    · have hkeq : k + 1 = c.n m := by omega
      simp only [hk1, ↓reduceIte]
      simp only [hkeq, ↓reduceIte] at hgt
      let y0 := roundPoint (c.r m) k 0
      let eA := affAt (fun t => eqPoly (c.n m) (gkrPoint c z0 m) (upd y0 k t))
      let v0A := affAt (fun t => mle (1 + c.n m) (gpLayerVal L (cleanTable (b + L) leaf) (m + 1)) (consPt 0 (upd y0 k t)))
      let v1A := affAt (fun t => mle (1 + c.n m) (gpLayerVal L (cleanTable (b + L) leaf) (m + 1)) (consPt 1 (upd y0 k t)))
      let rho0 := ldeEval (R m) 0 (y0 0)
      let rho1 := ldeEval (R m) 1 (y0 0)
      let q0 := uQuad (v0A 0) (v0A 1 + rho0) rho0
      let q1 := uQuad (v1A 0) (v1A 1 + rho1) rho1
      let pA := affAt (fun t => if m = 0 then 0 else c.κ (m - 1) * ldeEval (R (m - 1)) (upd y0 k t 0) (upd y0 k t 1))
      have h1 : uMulAff (eA 0) (eA 1) (uMulQuad (q0 0) (q0 1) (q0 2) q1) coeff = 0 :=
        uMulAff_zero_above _ _ _ (fun c' hc' => uMulQuad_zero_above _ _ _ _ (fun c'' hc'' => uQuad_zero_above _ _ _ hc'') hc') hgt
      have h2 : uMulAff (eA 0) (eA 1) pA coeff = 0 :=
        uMulAff_zero_above _ _ _ (fun c' hc' => uAff_zero_above _ _ hc') (by omega)
      change uMulAff (eA 0) (eA 1) (uMulQuad (q0 0) (q0 1) (q0 2) q1) coeff + uMulAff (eA 0) (eA 1) pA coeff = 0
      rw [h1, h2]; grind
  · simp [hmk]

theorem gpLayerSummand_congr (c : Coins F) (b L : Nat) (z0 : Nat → F) (leaf : (Nat → F) → F)
    (R : Nat → F × F × F) (m : Nat) (hn2 : 2 ≤ c.n m) {y y' : Nat → F}
    (hy : ∀ j, j < c.n m → y j = y' j) :
    gpLayerSummand c b L z0 leaf R m y = gpLayerSummand c b L z0 leaf R m y' := by
  unfold gpLayerSummand gpRandExt
  dsimp only
  have heq : eqPoly (c.n m) (gkrPoint c z0 m) y = eqPoly (c.n m) (gkrPoint c z0 m) y' :=
    pprod_congr _ _ _ fun i hi => by rw [hy i hi]
  have hmle : ∀ bit : F, mle (1 + c.n m) (gpLayerVal L (cleanTable (b + L) leaf) (m + 1)) (consPt bit y) =
      mle (1 + c.n m) (gpLayerVal L (cleanTable (b + L) leaf) (m + 1)) (consPt bit y') := by
    intro bit; unfold mle
    refine cube_congr_lt (1 + c.n m) _ _ _ 0 _ _ (by omega) (fun _ _ _ => rfl) fun w w' _ _ hw => ?_
    rw [cleanTable_congr _ _ hw]
    congr 1
    refine pprod_congr _ _ _ fun i hi => ?_
    cases i with
    | zero => simp only [consPt, hw 0 hi]
    | succ j => rw [hw (j + 1) hi]; simp only [consPt, hy j (by omega)]
  rw [heq, hmle 0, hmle 1, hy 0 (by omega), hy 1 (by omega), hy (c.n m - 1) (by omega)]

theorem cube_upd_below (F_m : (Nat → F) → F) : ∀ (m lo k : Nat) (x : Nat → F) (X : F),
    k < lo → cube F_m lo m (upd x k X) = cube (fun y0 => F_m (upd y0 k X)) lo m x
  | 0, _, _, _, _, _ => rfl
  | m + 1, lo, k, x, X, hk => by
      have hcomm : ∀ v : F, upd (upd x k X) lo v = upd (upd x lo v) k X := by
        intro v; funext i
        by_cases hil : i = lo
        · subst hil; simp [upd, show i ≠ k by omega]
        · by_cases hik : i = k
          · subst hik; simp [upd, hil]
          · simp [upd, hil, hik]
      simp only [cube, hcomm, cube_upd_below F_m m (lo + 1) k _ X (by omega)]

theorem roundPoint_eq_upd (r : Nat → F) (k : Nat) (X : F) :
    roundPoint r k X = upd (roundPoint r k 0) k X := by
  funext i
  by_cases hik : i = k
  · subst hik; simp [roundPoint, upd]
  · by_cases hilt : i < k
    · simp [roundPoint, upd, hik, hilt]
    · simp [roundPoint, upd, hik, hilt]

/-- Every round polynomial of `gpWitness` evaluates to the partial hypercube sum of
`gpLayerSummand`. -/
theorem gpRoundPoly_eval {c : Coins F} {b L : Nat} {z0 : Nat → F}
    (h2 : (2 : F) = 0) (hsh : GkrShape c b L z0) (leaf : (Nat → F) → F)
    (R : Nat → F × F × F) {m k : Nat} (hm : m < L) (hk : k < c.n m) (X : F) :
    ev (c.deg m k) (gpRoundPoly c b L z0 leaf R m k) X =
      cube (gpLayerSummand c b L z0 leaf R m) (k + 1) (c.n m - (k + 1)) (roundPoint (c.r m) k X) := by
  have hn_eq := hsh.hn m hm
  have hb2 := hsh.hb
  have hn2 : 2 ≤ c.n m := by omega
  rw [hsh.hdeg m k hm hk]
  unfold gpRoundPoly
  have hmk : m < L ∧ k < c.n m := ⟨hm, hk⟩
  simp only [hmk, and_self, ↓reduceIte]
  by_cases hk1 : k + 1 < c.n m
  · have hkne : k + 1 ≠ c.n m := by omega
    simp only [hk1, hkne, ↓reduceIte]
    unfold ev
    dsimp only
    have hcomm : psum 4 (fun coeff =>
        cube (fun y0 =>
          let eA := affAt (fun t => eqPoly (c.n m) (gkrPoint c z0 m) (upd y0 k t))
          let v0A := affAt (fun t => mle (1 + c.n m) (gpLayerVal L (cleanTable (b + L) leaf) (m + 1)) (consPt 0 (upd y0 k t)))
          let v1A := affAt (fun t => mle (1 + c.n m) (gpLayerVal L (cleanTable (b + L) leaf) (m + 1)) (consPt 1 (upd y0 k t)))
          let pA := affAt (fun t => if m = 0 then 0 else c.κ (m - 1) * ldeEval (R (m - 1)) (upd y0 k t 0) (upd y0 k t 1))
          uMulAff (eA 0) (eA 1) (uMulAff (v0A 0) (v0A 1) v1A) coeff + uMulAff (eA 0) (eA 1) pA coeff)
          (k + 1) (c.n m - (k + 1)) (roundPoint (c.r m) k 0) * X ^ coeff) =
        cube (fun y0 => ev 3 (fun coeff =>
          let eA := affAt (fun t => eqPoly (c.n m) (gkrPoint c z0 m) (upd y0 k t))
          let v0A := affAt (fun t => mle (1 + c.n m) (gpLayerVal L (cleanTable (b + L) leaf) (m + 1)) (consPt 0 (upd y0 k t)))
          let v1A := affAt (fun t => mle (1 + c.n m) (gpLayerVal L (cleanTable (b + L) leaf) (m + 1)) (consPt 1 (upd y0 k t)))
          let pA := affAt (fun t => if m = 0 then 0 else c.κ (m - 1) * ldeEval (R (m - 1)) (upd y0 k t 0) (upd y0 k t 1))
          uMulAff (eA 0) (eA 1) (uMulAff (v0A 0) (v0A 1) v1A) coeff + uMulAff (eA 0) (eA 1) pA coeff) X)
          (k + 1) (c.n m - (k + 1)) (roundPoint (c.r m) k 0) := by
      unfold ev
      rw [cube_psum]
      exact psum_congr 4 _ _ fun coeff _ => (cube_smul_right (X ^ coeff) _ _ _ _).symm
    rw [hcomm, roundPoint_eq_upd (c.r m) k X,
      cube_upd_below (gpLayerSummand c b L z0 leaf R m) (c.n m - (k + 1)) (k + 1) k (roundPoint (c.r m) k 0) X (by omega)]
    refine cube_congr_lt (c.n m) _ _ (c.n m - (k + 1)) (k + 1) _ _ (by omega)
      (fun _ _ _ => rfl) (fun y0 y0' _ hybool hy => ?_)
    have hy_upd : ∀ j, j < c.n m → upd y0 k X j = upd y0' k X j := by
      intro j hj; by_cases hjk : j = k <;> simp [upd, hjk, hy j hj]
    rw [← gpLayerSummand_congr c b L z0 leaf R m hn2 hy_upd]
    let eA := affAt (fun t => eqPoly (c.n m) (gkrPoint c z0 m) (upd y0 k t))
    let v0A := affAt (fun t => mle (1 + c.n m) (gpLayerVal L (cleanTable (b + L) leaf) (m + 1)) (consPt 0 (upd y0 k t)))
    let v1A := affAt (fun t => mle (1 + c.n m) (gpLayerVal L (cleanTable (b + L) leaf) (m + 1)) (consPt 1 (upd y0 k t)))
    let pA := affAt (fun t => if m = 0 then 0 else c.κ (m - 1) * ldeEval (R (m - 1)) (upd y0 k t 0) (upd y0 k t 1))
    change ev 3 (fun coeff => uMulAff (eA 0) (eA 1) (uMulAff (v0A 0) (v0A 1) v1A) coeff +
        uMulAff (eA 0) (eA 1) pA coeff) X = gpLayerSummand c b L z0 leaf R m (upd y0 k X)
    rw [ev_add,
      ev_uMulAff (eA 0) (eA 1) (uMulAff (v0A 0) (v0A 1) v1A)
        (fun c' hc' => uMulAff_zero_above _ _ _ (fun c'' hc'' => uAff_zero_above _ _ hc'') hc') X,
      ev_uMulAff (v0A 0) (v0A 1) v1A (fun c'' hc'' => uAff_zero_above _ _ hc'') X,
      show (3 : Nat) = 2 + 1 from rfl,
      ev_pad_zero (uMulAff (eA 0) (eA 1) pA) X 1
        (fun c' hc' => uMulAff_zero_above _ _ _ (fun c'' hc'' => uAff_zero_above _ _ hc'') hc'),
      ev_uMulAff (eA 0) (eA 1) pA (fun c'' hc'' => uAff_zero_above _ _ hc'') X]
    have hev_e : eA 0 + eA 1 * X = ev 1 eA X := (ev_uAff (eA 0) (eA 1) X).symm
    have hev_v0 : v0A 0 + v0A 1 * X = ev 1 v0A X := (ev_uAff (v0A 0) (v0A 1) X).symm
    have hev_v1 : ev 1 v1A X = mle (1 + c.n m) (gpLayerVal L (cleanTable (b + L) leaf) (m + 1)) (consPt 1 (upd y0 k X)) :=
      (mle_consPt_upd_affine (c.n m) _ 1 y0 hk X).symm
    have hev_p : ev 1 pA X = (if m = 0 then 0 else c.κ (m - 1) * ldeEval (R (m - 1)) (upd y0 k X 0) (upd y0 k X 1)) :=
      (prevMask_upd_affine m (c.κ (m - 1)) (R (m - 1)) y0 k X).symm
    rw [hev_e, hev_v0, hev_v1, hev_p,
      ← eqPoly_upd_affine (c.n m) (gkrPoint c z0 m) y0 hk X,
      ← mle_consPt_upd_affine (c.n m) _ 0 y0 hk X]
    have hlast_bool : upd y0 k X (c.n m - 1) = 0 ∨ upd y0 k X (c.n m - 1) = 1 := by
      have hne : c.n m - 1 ≠ k := by omega
      simp only [upd, hne, ↓reduceIte]
      exact hybool (c.n m - 1) (by omega) (by omega)
    have hvan : vanish (upd y0 k X (c.n m - 1)) = 0 := vanish_bool h2 _ hlast_bool
    unfold gpLayerSummand gpRandExt
    dsimp only
    rw [hvan]
    grind
  · have hkn : k + 1 = c.n m := by omega
    have hsub0 : c.n m - (k + 1) = 0 := by omega
    simp only [hk1, ↓reduceIte, hsub0, cube]
    simp only [hkn, ↓reduceIte]
    let y0 := roundPoint (c.r m) k 0
    let eA := affAt (fun t => eqPoly (c.n m) (gkrPoint c z0 m) (upd y0 k t))
    let v0A := affAt (fun t => mle (1 + c.n m) (gpLayerVal L (cleanTable (b + L) leaf) (m + 1)) (consPt 0 (upd y0 k t)))
    let v1A := affAt (fun t => mle (1 + c.n m) (gpLayerVal L (cleanTable (b + L) leaf) (m + 1)) (consPt 1 (upd y0 k t)))
    let rho0 := ldeEval (R m) 0 (y0 0)
    let rho1 := ldeEval (R m) 1 (y0 0)
    let q0 := uQuad (v0A 0) (v0A 1 + rho0) rho0
    let q1 := uQuad (v1A 0) (v1A 1 + rho1) rho1
    let pA := affAt (fun t => if m = 0 then 0 else c.κ (m - 1) * ldeEval (R (m - 1)) (upd y0 k t 0) (upd y0 k t 1))
    change ev 5 (fun coeff => uMulAff (eA 0) (eA 1) (uMulQuad (q0 0) (q0 1) (q0 2) q1) coeff +
        uMulAff (eA 0) (eA 1) pA coeff) X = gpLayerSummand c b L z0 leaf R m (roundPoint (c.r m) k X)
    rw [ev_add,
      ev_uMulAff (eA 0) (eA 1) (uMulQuad (q0 0) (q0 1) (q0 2) q1)
        (fun c' hc' => uMulQuad_zero_above _ _ _ _ (fun c'' hc'' => uQuad_zero_above _ _ _ hc'') hc') X,
      ev_uMulQuad (q0 0) (q0 1) (q0 2) q1 (fun c'' hc'' => uQuad_zero_above _ _ _ hc'') X,
      show (5 : Nat) = 2 + 3 from rfl,
      ev_pad_zero (uMulAff (eA 0) (eA 1) pA) X 3
        (fun c' hc' => uMulAff_zero_above _ _ _ (fun c'' hc'' => uAff_zero_above _ _ hc'') hc'),
      ev_uMulAff (eA 0) (eA 1) pA (fun c'' hc'' => uAff_zero_above _ _ hc'') X]
    have hq0 : q0 0 + q0 1 * X + q0 2 * (X * X) = (v0A 0 + v0A 1 * X) + vanish X * rho0 := by
      simp only [q0, uQuad, ↓reduceIte,
        show ¬ (1 : Nat) = 0 by decide, show ¬ (2 : Nat) = 0 by decide, show ¬ (2 : Nat) = 1 by decide, vanish]
      grind
    have hq1 : ev 2 q1 X = (v1A 0 + v1A 1 * X) + vanish X * rho1 := by
      rw [ev_uQuad]
      simp only [vanish]
      grind
    rw [hq0, hq1,
      show eA 0 + eA 1 * X = ev 1 eA X from (ev_uAff _ _ _).symm,
      show v0A 0 + v0A 1 * X = ev 1 v0A X from (ev_uAff _ _ _).symm,
      show v1A 0 + v1A 1 * X = ev 1 v1A X from (ev_uAff _ _ _).symm,
      ← eqPoly_upd_affine (c.n m) (gkrPoint c z0 m) y0 hk X,
      ← mle_consPt_upd_affine (c.n m) _ 0 y0 hk X,
      ← mle_consPt_upd_affine (c.n m) _ 1 y0 hk X,
      ← prevMask_upd_affine m (c.κ (m - 1)) (R (m - 1)) y0 k X,
      roundPoint_eq_upd (c.r m) k X]
    have hk_ge1 : 1 ≤ k := by omega
    have hy0_0 : upd y0 k X 0 = y0 0 := by simp [upd, show (0 : Nat) ≠ k by omega]
    have hy_last : upd y0 k X (c.n m - 1) = X := by
      rw [show c.n m - 1 = k by omega]; simp [upd]
    unfold gpLayerSummand gpRandExt
    dsimp only [y0, rho0, rho1] at hy0_0 hy_last ⊢
    rw [hy0_0, hy_last]
    grind

/-- Generic sumcheck consistency from partial hypercube evaluations. -/
theorem consistent_of_round_cube {n : Nat} (hn : 0 < n) (deg : Nat → Nat) (r : Nat → F)
    (W : Nat → Nat → F) (F_m : (Nat → F) → F)
    (hF : ∀ u v, (∀ j, j < n → u j = v j) → F_m u = F_m v)
    (hev : ∀ k, k < n → ∀ X, ev (deg k) (W k) X = cube F_m (k + 1) (n - (k + 1)) (roundPoint r k X)) :
    Consistent n deg r W (cube F_m 0 n (fun _ => 0)) (F_m r) where
  top _ := by
    rw [hev 0 hn 0, hev 0 hn 1]
    conv => rhs; rw [show n = (n - 1) + 1 by omega]
    simp only [cube, Nat.zero_add]
    have hb : ∀ v : F, cube F_m 1 (n - 1) (roundPoint r 0 v) = cube F_m 1 (n - 1) (upd (fun _ => 0) 0 v) := by
      intro v
      refine cube_congr_lt n _ _ (n - 1) 1 _ _ (by omega) (fun j hj hnot => ?_) (fun u w _ _ huw => hF u w huw)
      have hj0 : j = 0 := by omega
      subst hj0; simp [roundPoint, upd]
    rw [hb 0, hb 1]
  chain k hk := by
    rw [hev (k + 1) hk 0, hev (k + 1) hk 1, hev k (by omega) (r k)]
    conv => rhs; rw [show n - (k + 1) = (n - (k + 2)) + 1 by omega]
    simp only [cube]
    have hb : ∀ v : F, cube F_m (k + 2) (n - (k + 2)) (roundPoint r (k + 1) v) =
        cube F_m (k + 2) (n - (k + 2)) (upd (roundPoint r k (r k)) (k + 1) v) := by
      intro v
      refine cube_congr_lt n _ _ (n - (k + 2)) (k + 2) _ _ (by omega) (fun j hj hnot => ?_)
        (fun u w _ _ huw => hF u w huw)
      by_cases hjk1 : j = k + 1
      · subst hjk1; simp [roundPoint, upd]
      · by_cases hjk : j = k
        · subst j; simp [roundPoint, upd, show k < k + 1 by omega]
        · have hjlt : j < k := by omega
          simp [roundPoint, upd, hjk1, hjlt, show j < k + 1 by omega]
    rw [hb 0, hb 1]
  last k hk := by
    rw [hev k (by omega) (r k), show n - (k + 1) = 0 by omega]
    simp only [cube]
    refine hF _ _ fun j hj => ?_
    by_cases hjk : j < k
    · simp [roundPoint, hjk]
    · have : j = k := by omega
      subst this; simp [roundPoint]

theorem char2_merge_eq (h2 : (2 : F) = 0) (lam A B : F) :
    (1 - lam) * A + lam * B = A + lam * (A + B) := by
  have : (2 : F) * (lam * A) = 0 := by rw [h2]; grind
  grind

/-- Hypercube sum of `gpLayerSummand` equals `claimOf`. -/
theorem gpLayerSummand_cube_sum {c : Coins F} {b L : Nat} {z0 : Nat → F}
    (h2 : (2 : F) = 0) (hsh : GkrShape c b L z0) (leaf : (Nat → F) → F)
    (R : Nat → F × F × F) {m : Nat} (hm : m < L) :
    cube (gpLayerSummand c b L z0 leaf R m) 0 (c.n m) (fun _ => 0) =
      claimOf c (mle b (gpLayerVal L (cleanTable (b + L) leaf) 0) z0)
        (triples c (gpWitness c b L z0 leaf) R) m := by
  have hn_eq := hsh.hn m hm
  have hb2 := hsh.hb
  have hn2 : 2 ≤ c.n m := by omega
  let leafC := cleanTable (b + L) leaf
  -- On `{0, 1}^{c.n m}`, `gpRandExt` collapses to `gpLayerVal L leafC (m + 1)` and their product
  -- collapses to `gpLayerVal L leafC m`.
  have hsplit : cube (gpLayerSummand c b L z0 leaf R m) 0 (c.n m) (fun _ => 0) =
      mle (c.n m) (gpLayerVal L leafC m) (gkrPoint c z0 m) +
        cube (fun y => eqPoly (c.n m) (gkrPoint c z0 m) y *
          (if m = 0 then 0 else c.κ (m - 1) * ldeEval (R (m - 1)) (y 0) (y 1))) 0 (c.n m) (fun _ => 0) := by
    unfold mle
    rw [← cube_add]
    refine cube_congr_lt (c.n m) _ _ (c.n m) 0 _ _ (by omega) (fun _ _ _ => rfl)
      fun y y' _ hybool hy => ?_
    have hyb : ∀ j, j < c.n m → y j = 0 ∨ y j = 1 := fun j hj => hybool j (by omega) (by omega)
    have hcons_b : ∀ (bit : F), (bit = 0 ∨ bit = 1) → ∀ i, i < 1 + c.n m → consPt bit y i = 0 ∨ consPt bit y i = 1 := by
      intro bit hbit i hi
      cases i with
      | zero => exact hbit
      | succ j => exact hyb j (by omega)
    have hvan : vanish (y (c.n m - 1)) = 0 := vanish_bool h2 _ (hyb (c.n m - 1) (by omega))
    have hv0 : gpRandExt (c.n m) (gpLayerVal L leafC (m + 1)) (R m) 0 y =
        gpLayerVal L leafC (m + 1) (consPt 0 y) := by
      unfold gpRandExt
      rw [hvan, mle_on_bool (1 + c.n m) _ _ (hcons_b 0 (Or.inl rfl)),
        show 1 + c.n m = b + (m + 1) by omega, cleanTable_gpLayerVal b L (m + 1) (by omega)]
      grind
    have hv1 : gpRandExt (c.n m) (gpLayerVal L leafC (m + 1)) (R m) 1 y =
        gpLayerVal L leafC (m + 1) (consPt 1 y) := by
      unfold gpRandExt
      rw [hvan, mle_on_bool (1 + c.n m) _ _ (hcons_b 1 (Or.inr rfl)),
        show 1 + c.n m = b + (m + 1) by omega, cleanTable_gpLayerVal b L (m + 1) (by omega)]
      grind
    have heq_y : eqPoly (c.n m) (gkrPoint c z0 m) y = eqPoly (c.n m) (gkrPoint c z0 m) y' :=
      pprod_congr _ _ _ fun i hi => by rw [hy i hi]
    have hclean_m : cleanTable (c.n m) (gpLayerVal L leafC m) y' = gpLayerVal L leafC m y := by
      rw [cleanTable_congr (c.n m) _ (fun i hi => (hy i hi).symm),
        hn_eq, cleanTable_gpLayerVal b L m (by omega)]
    unfold gpLayerSummand
    dsimp only
    rw [hv0, hv1, ← gpLayerVal_step L leafC hm y, hclean_m, heq_y, hy 0 (by omega), hy 1 (by omega)]
    grind
  rw [hsplit]
  cases m with
  | zero =>
      simp only [ite_true, claimOf, gkrPoint]
      have hz : cube (fun y : Nat → F => eqPoly (c.n 0) z0 y * 0) 0 (c.n 0) (fun _ => 0) = 0 := by
        refine Eq.trans ?_ (cube_zero (c.n 0) 0 (fun _ => 0))
        exact cube_congr_lt (c.n 0) _ _ _ _ _ _ (by omega) (fun _ _ _ => rfl) fun _ _ _ _ _ => by grind
      rw [hz, show c.n 0 = b by omega]
      grind
  | succ m' =>
      have hm' : m' < L := by omega
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, claimOf, gkrPoint]
      rw [cube_eqPoly_ldeEval hn2 (consPt (c.lam m') (c.r m')) (c.κ m') (R m')]
      simp only [consPt, ← hsh.hyw m' hm']
      have hn_step : c.n (m' + 1) = 1 + c.n m' := by
        rw [hsh.hn (m' + 1) hm, hsh.hn m' hm']; omega
      rw [hn_step, mle_consPt (c.n m') (gpLayerVal L leafC (m' + 1)) (c.lam m') (c.r m')]
      have hc0 : mle (1 + c.n m') (gpLayerVal L leafC (m' + 1)) (consPt 0 (c.r m')) =
          mle (c.n m') (fun y => cleanTable (1 + c.n m') (gpLayerVal L leafC (m' + 1)) (consPt 0 y)) (c.r m') := by
        rw [mle_consPt (c.n m') (gpLayerVal L leafC (m' + 1)) 0 (c.r m')]; grind
      have hc1 : mle (1 + c.n m') (gpLayerVal L leafC (m' + 1)) (consPt 1 (c.r m')) =
          mle (c.n m') (fun y => cleanTable (1 + c.n m') (gpLayerVal L leafC (m' + 1)) (consPt 1 y)) (c.r m') := by
        rw [mle_consPt (c.n m') (gpLayerVal L leafC (m' + 1)) 1 (c.r m')]; grind
      rw [← hc0, ← hc1, char2_merge_eq h2]
      unfold triples layerTriple gpWitness ldeEval
      simp only [hm', ↓reduceIte]
      have h2m : ∀ x : F, x + x = 0 := fun x => by
        have : x + x = (2 : F) * x := by grind
        rw [this, h2]; grind
      have hkap := h2m (c.κ m' * ((R m').1 + (R m').2.2 * c.yw m'))
      grind

/-- Final evaluation of `gpLayerSummand` at `c.r m` equals `finalOf`. -/
theorem gpLayerSummand_at_r {c : Coins F} {b L : Nat} {z0 : Nat → F}
    (hsh : GkrShape c b L z0) (leaf : (Nat → F) → F)
    (R : Nat → F × F × F) {m : Nat} (hm : m < L) :
    gpLayerSummand c b L z0 leaf R m (c.r m) =
      finalOf c (triples c (gpWitness c b L z0 leaf) R) m := by
  unfold gpLayerSummand gpRandExt
  dsimp only
  cases m with
  | zero =>
      simp only [finalOf, triples, layerTriple, gpWitness, hm, ↓reduceIte, ldeEval,
        hsh.heqv 0 hm, hsh.hκ 0 hm, hsh.hyw 0 hm]
      grind
  | succ m' =>
      have hm' : m' < L := by omega
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, finalOf, triples, layerTriple,
        gpWitness, hm, hm', ldeEval,
        hsh.heqv (m' + 1) hm, hsh.hκ (m' + 1) hm, hsh.hyw (m' + 1) hm,
        hsh.hx0 m' hm, hsh.hxw m' hm]
      grind

/-- **Concrete inhabitance of `Honest` (`gpWitness_honest`).**
In characteristic 2, for any `b ≥ 2`, any `L` layers (`L ≥ 1` or `L = 0`), any coins `c` matching
`GkrShape c b L z0`, and any hypercube leaf table `leaf`, `gpWitness c b L z0 leaf` is `Honest` for
the true output evaluation `mle b (gpLayerVal L (cleanTable (b + L) leaf) 0) z0`. -/
theorem gpWitness_honest {c : Coins F} {b L : Nat} {z0 : Nat → F}
    (h2 : (2 : F) = 0) (hsh : GkrShape c b L z0) (leaf : (Nat → F) → F) :
    Honest c (mle b (gpLayerVal L (cleanTable (b + L) leaf) 0) z0) L
      (gpWitness c b L z0 leaf) := by
  intro R m hm
  have hn_eq := hsh.hn m hm
  have hb2 := hsh.hb
  have hn_pos : 0 < c.n m := by omega
  have hn2 : 2 ≤ c.n m := by omega
  rw [← gpLayerSummand_cube_sum h2 hsh leaf R hm, ← gpLayerSummand_at_r hsh leaf R hm]
  exact consistent_of_round_cube hn_pos (c.deg m) (c.r m) ((gpWitness c b L z0 leaf).W R m)
    (gpLayerSummand c b L z0 leaf R m)
    (fun u v huv => gpLayerSummand_congr c b L z0 leaf R m hn2 huv)
    (fun k hk X => gpRoundPoly_eval h2 hsh leaf R hm hk X)

/-- For `L ≥ 1`, the final leaf claim `leafClaimOf` of `gpWitness` equals the randomized leaf
extension `V'_L(λ_{L-1}, y*_{L-1})` (`ZkLeafClaim` in `bitz_gkr.rs:412`). -/
theorem gpWitness_leafClaim {c : Coins F} {b L : Nat} {z0 : Nat → F}
    (h2 : (2 : F) = 0) (hL : 0 < L) (hsh : GkrShape c b L z0) (leaf : (Nat → F) → F)
    (R : Nat → F × F × F) :
    leafClaimOf c (triples c (gpWitness c b L z0 leaf) R) L =
      mle (b + L) (cleanTable (b + L) leaf) (gkrPoint c z0 L) +
        c.κ (L - 1) * ldeEval (R (L - 1)) (c.lam (L - 1)) (c.yw (L - 1)) := by
  have hm : L - 1 < L := by omega
  unfold leafClaimOf triples layerTriple gpWitness ldeEval
  simp only [hm, ↓reduceIte]
  obtain ⟨L', rfl⟩ : ∃ L', L = L' + 1 := ⟨L - 1, by omega⟩
  simp only [Nat.add_sub_cancel, gkrPoint]
  let leafC := cleanTable (b + (L' + 1)) leaf
  have hn_last : 1 + c.n L' = b + (L' + 1) := by rw [hsh.hn L' hm]; omega
  have hval : gpLayerVal (L' + 1) leafC (L' + 1) = leafC := by
    unfold gpLayerVal
    simp [Nat.sub_self, gpFromLeaf]
  have hmle_rhs : mle (b + (L' + 1)) leafC (consPt (c.lam L') (c.r L')) =
      mle (1 + c.n L') leafC (consPt (c.lam L') (c.r L')) := by
    rw [hn_last]
  change (mle (1 + c.n L') (gpLayerVal (L' + 1) leafC (L' + 1)) (consPt 0 (c.r L')) + _) + _ =
    mle (b + (L' + 1)) leafC (consPt (c.lam L') (c.r L')) + _
  rw [hval, hmle_rhs, mle_consPt (c.n L') leafC (c.lam L') (c.r L')]
  have hc0 : mle (1 + c.n L') leafC (consPt 0 (c.r L')) =
      mle (c.n L') (fun y => cleanTable (1 + c.n L') leafC (consPt 0 y)) (c.r L') := by
    rw [mle_consPt (c.n L') leafC 0 (c.r L')]; grind
  have hc1 : mle (1 + c.n L') leafC (consPt 1 (c.r L')) =
      mle (c.n L') (fun y => cleanTable (1 + c.n L') leafC (consPt 1 y)) (c.r L') := by
    rw [mle_consPt (c.n L') leafC 1 (c.r L')]; grind
  rw [← hc0, ← hc1, char2_merge_eq h2]
  have h2m : ∀ x : F, x + x = 0 := fun x => by
    have : x + x = (2 : F) * x := by grind
    rw [this, h2]; grind
  have hkap := h2m (c.κ L' * ((R L').1 + (R L').2.2 * c.yw L'))
  grind

end ConcreteGrandProduct

end Dsig.Crypto.BitzZkGkrCompose
