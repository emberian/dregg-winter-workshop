import Dsig.Crypto.ZkSumcheckChar2
import Dsig.Crypto.ZkBitPcs
import Dsig.Tooth

/-!
# `Dsig.Crypto.BitzZkLeaf`

The algebra of the blinding variable in the zero-knowledge leaf reductions of the BitZ bridge
(`crates/dsig-ring-switch/src/bitz_zk.rs`, §3). Each bit table gets a top variable `b`, and its
`b = 1` half holds uniform bits. The leaf sumcheck sums over `b` too, with every summand carrying
the factor `1 + b`. The same lemma covers the dummy variables that align the hat-leaf and
correction-leaf spaces in one batched sumcheck (weight `1 + z` on each).

* `cube_peel_last`: summing coordinates `lo, …, lo + m` is summing `lo, …, lo + m - 1` of the
  function with coordinate `lo + m` already summed.
* `weighted_coordinate_keeps_zero_slice`: in characteristic 2, summing a coordinate under the
  weight `1 + x` keeps exactly the `x = 0` slice. So `Σ_{x, b} (1 + b) w(x) T'(x, b) = Σ_x w(x) D(x)`
  for any contents of the blinding half: the relations the bridge proves (`<u, bits>`, the
  column sums, the grand products) are unchanged by the blinding rows.
* `tooth_unweighted_coordinate_reads_one_slice`: without the weight the `x = 1` slice (the
  blinding bits) is added in.
* `leaf_zk_simulator`: the simulator of the leaf reduction (`bitz_bridge::zk_leaf`) with its two
  table openings. What it reveals is both tables' lanes (`zk_bitpcs`) and the masked sumcheck's
  transcript. The verifier's final value is a function of the lanes: the opened table values are
  `sum_u eq(z_lo, u) s_u`, and the two `R` values are fixed here, because they are the last-layer
  triples that `BitzZkGkr.layer_triple_bijective` simulates. Two witnesses, both honest for the same public claim,
  then give equal views under `(B_D, B_M, G) ↦ (B_D ⊕ flip_D, B_M ⊕ flip_M, G + δ)`, and the same
  map undoes it. It composes `ZkBitPcs.lanes_blinding_bijection` (once per table) with
  `ZkSumcheckChar2.char2_masked_sumcheck_simulator_bijection`.
* `tooth_unblinded_leaf_views_differ`: with `z_b = 0` (no blinding coordinate) two witnesses
  whose data lanes differ give different views under every choice of blinding halves and masks.
-/

namespace Dsig.Crypto.BitzZkLeaf

set_option autoImplicit false

open Lean.Grind
open Dsig.Crypto.ZkSumcheckChar2

variable {F : Type} [CommRing F]

theorem cube_congr (f g : (Nat → F) → F) (h : ∀ y, f y = g y) : ∀ (m lo : Nat) (x : Nat → F),
    cube f lo m x = cube g lo m x
  | 0, _, x => h x
  | m + 1, lo, x => by simp only [cube, cube_congr f g h m]

/-- Peel the last summed coordinate. -/
theorem cube_peel_last (f : (Nat → F) → F) : ∀ (m lo : Nat) (x : Nat → F),
    cube f lo (m + 1) x = cube (fun y => f (upd y (lo + m) 0) + f (upd y (lo + m) 1)) lo m x
  | 0, lo, x => by simp only [cube, Nat.add_zero]
  | m + 1, lo, x => by
      rw [show cube f lo (m + 1 + 1) x = cube f (lo + 1) (m + 1) (upd x lo 0) + cube f (lo + 1) (m + 1) (upd x lo 1)
        from rfl, cube_peel_last f m (lo + 1), cube_peel_last f m (lo + 1)]
      rw [show lo + 1 + m = lo + (m + 1) by omega]
      rfl

/-- **The blinding variable.** Summing coordinate `lo + m` under the weight `1 + x` keeps the
`x = 0` slice, whatever the function does on the `x = 1` slice. -/
theorem weighted_coordinate_keeps_zero_slice (h2 : (2 : F) = 0) (g : (Nat → F) → F)
    (m lo : Nat) (x : Nat → F) :
    cube (fun y => (1 + y (lo + m)) * g y) lo (m + 1) x = cube (fun y => g (upd y (lo + m) 0)) lo m x := by
  rw [cube_peel_last]
  apply cube_congr; intro y
  simp only [upd, ite_true]
  have : (1 : F) + 1 = 0 := by grind
  rw [this]; grind

#tooth tooth_unweighted_coordinate_reads_one_slice :
    ∀ {F : Type} [CommRing F] (g : (Nat → F) → F) (lo : Nat) (x : Nat → F),
      cube g lo 1 x = g (upd x lo 0) + g (upd x lo 1) := by
  intro F _ g lo x; rfl

section Simulator

open Dsig.Crypto.ZkBitPcs (Blind lane flip xorWith Spans lanes_blinding_bijection xorWith_involutive)

variable {F : Type} [CommRing F]

/-- What the leaf reduction and its two table openings reveal. -/
structure LeafView (F : Type) (n : Nat) where
  dataLanes : Nat → F
  maskLanes : Nat → F
  sumcheck : Transcript F n

/-- The view of witness `x` (data lanes `DD x`, mask lanes `DM x`; its round polynomials
`W x BD BM` under blinding halves `BD`, `BM`) with sumcheck mask `G`, for fixed coins. -/
def leafView (blD blM : Blind F) (n : Nat) (deg : Nat → Nat) (r : Nat → F) (rho : F) {X : Type}
    (DD DM : X → Nat → F) (W : X → (Nat → Nat → Bool) → (Nat → Nat → Bool) → Nat → Nat → F)
    (x : X) (BD BM : Nat → Nat → Bool) (G : Nat → Nat → F) : LeafView F n :=
  ⟨fun u => lane blD (DD x u) (BD u), fun u => lane blM (DM x u) (BM u), transcript n deg r rho (W x BD BM) G⟩

/-- **The leaf reduction's simulator.** `hcons` is the honest prover: for every witness and
blinding halves its round polynomials are consistent with the public `claim` and with the
verifier's final value `final`, a function of the two lane vectors. -/
theorem leaf_zk_simulator (h2 : (2 : F) = 0) {n : Nat} {deg : Nat → Nat} {r : Nat → F} {rho rhoInv : F}
    {pinv : Nat → F} (hrho : rho * rhoInv = 1) (hdeg : ∀ k, 1 ≤ deg k)
    (hpinv : ∀ k, k < n → pre r k * pinv k = 1)
    (blD blM : Blind F) (zbInvD zbInvM : F) (hzD : zbInvD * blD.zb = 1) (hzM : zbInvM * blM.zb = 1)
    (hspanD : Spans blD) (hspanM : Spans blM) {X : Type} (DD DM : X → Nat → F)
    (W : X → (Nat → Nat → Bool) → (Nat → Nat → Bool) → Nat → Nat → F)
    (claim : F) (final : (Nat → F) → (Nat → F) → F)
    (hcons : ∀ x BD BM, Consistent n deg r (W x BD BM) claim
      (final (fun u => lane blD (DD x u) (BD u)) (fun u => lane blM (DM x u) (BM u))))
    (x x' : X) (BD BM : Nat → Nat → Bool) :
    let flD := flip blD zbInvD hspanD (DD x) (DD x')
    let flM := flip blM zbInvM hspanM (DM x) (DM x')
    let BD' := xorWith BD flD
    let BM' := xorWith BM flM
    let δ := delta n deg r rhoInv pinv (W x BD BM) (W x' BD' BM')
    (∀ G, leafView blD blM n deg r rho DD DM W x BD BM G =
        leafView blD blM n deg r rho DD DM W x' BD' BM' (addMask G δ)) ∧
      xorWith BD' flD = BD ∧ xorWith BM' flM = BM ∧ (∀ G, addMask (addMask G δ) δ = G) := by
  intro flD flM BD' BM' δ
  have hl : (fun u => lane blD (DD x u) (BD u)) = fun u => lane blD (DD x' u) (BD' u) :=
    funext fun u => lanes_blinding_bijection blD h2 zbInvD hzD hspanD (DD x) (DD x') BD u
  have hm : (fun u => lane blM (DM x u) (BM u)) = fun u => lane blM (DM x' u) (BM' u) :=
    funext fun u => lanes_blinding_bijection blM h2 zbInvM hzM hspanM (DM x) (DM x') BM u
  have hW := hcons x BD BM
  have hW' := hcons x' BD' BM'
  rw [← hl, ← hm] at hW'
  obtain ⟨hT, hInv⟩ := char2_masked_sumcheck_simulator_bijection h2 hrho hdeg hpinv hW hW'
  refine ⟨fun G => ?_, xorWith_involutive BD flD, xorWith_involutive BM flM, hInv⟩
  simp only [leafView, LeafView.mk.injEq]
  exact ⟨hl, hm, hT G⟩

/-- **Without the blinding coordinate the leaf reveals the data.** With `z_b = 0`, if the data
lanes of `x` and `x'` differ at `u`, their views differ for all blinding halves and masks. -/
theorem tooth_unblinded_leaf_views_differ (blD blM : Blind F) (hz : blD.zb = 0) (n : Nat)
    (deg : Nat → Nat) (r : Nat → F) (rho : F) {X : Type} (DD DM : X → Nat → F)
    (W : X → (Nat → Nat → Bool) → (Nat → Nat → Bool) → Nat → Nat → F) (x x' : X) (u : Nat)
    (hu : DD x u ≠ DD x' u) :
    ∀ BD BM BD' BM' G G', leafView blD blM n deg r rho DD DM W x BD BM G ≠
      leafView blD blM n deg r rho DD DM W x' BD' BM' G' := by
  intro BD BM BD' BM' G G' h
  have := congrArg (fun v => v.dataLanes u) h
  simp only [leafView, lane, hz] at this
  apply hu; grind

end Simulator

end Dsig.Crypto.BitzZkLeaf
