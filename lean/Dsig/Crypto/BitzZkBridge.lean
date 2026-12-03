import Dsig.Crypto.BitzZkGkrCompose
import Dsig.Crypto.BitzZkLeaf

/-!
# `Dsig.Crypto.BitzZkBridge`

The composition of the zero-knowledge BitZ bridge's simulators after its integer round
(`crates/dsig-ring-switch/src/bitz_bridge/zk.rs`, `commit_and_open_zk`), at fixed verifier coins.

After the masked integer round has published `(hat, R)`, the bridge reveals
* the views of two zero-knowledge grand-product GKRs (`BitzZkGkrCompose.view`): every layer
  triple `(A, B, C)` and every masked sumcheck transcript, on the outputs `outH`, `outC` that
  `(hat, R)` fix;
* the leaf reduction's view (`BitzZkLeaf.leafView`): both tables' 64 lanes and the masked leaf
  sumcheck's transcript. Its claim is a function `leafClaim` of the two GKRs' last triples (the
  GKR leaf claims), and its final value a function `leafFinal` of the lanes and the two last
  triples (the opened table values are `Σ_u eq(z_lo, u) s_u`, and `R_a(r_0, r_1)`, `R_c(r_0, r_1)`
  are the last triples' `C`);
* one hiding opening of the shared oracle (`ZkBaseFold.view`), whose batched query value is a
  function `openVal` of everything revealed before it (the bank values are revealed mask values,
  and the ring-switch values are functions of the lanes and the coins).

`bridge_zk_composition` composes `BitzZkGkrCompose.gkr_zk_composition` (both GKRs),
`ZkBitPcs.lanes_blinding_bijection` (both tables), `ZkSumcheckChar2.char2_masked_sumcheck_simulator_bijection`
(the leaf sumcheck, with the claim and final value that the GKR triples and the lanes give) and
`ZkBaseFold.basefold_simulator_bijection`. For two witnesses whose GKRs are honest for the same
outputs, the map `mapRand` (GKR masks by `shiftR`/`shiftG`, blinding halves XOR the flips, the leaf
mask by its translation) together with the opening's coin map `phi` sends the whole view of one
witness to the other's. `mapRand_involutive` and `ZkBaseFold.phi_left_inverse` undo it, so it is
a bijection of the prover's randomness after the integer round, and under uniform randomness the
view after `(hat, R)` depends on the witness only through `(outH, outC)`, i.e. through `(hat, R)`.

Named hypotheses, none discharged here:
* `GoodCoins`: `κ_m`, `x*_w - y*_w`, `ρ`, the sumcheck prefixes and `z_b` invertible, degrees at
  least 1, at least one layer per GKR;
  their failure is the bad event of each component (`BitzZkGkrCompose`, `ZkSumcheckChar2`,
  `BitzZkGkr.falsifier_boolean_point_unmasks`, `BitzZkGkr.falsifier_equal_coordinates_leak`);
* `Spans` for both tables' blinding points (decided at run time, `zk_bitpcs::blinding_spans`);
* `hDD`, `hDM`: both tables' lane contributions past the `U` lanes do not depend on the witness;
* `hLemma44 : RightInverse S Ainv`, \[Dia25, Lemma 4.4\] for the opening's pads;
* the honest-prover couplings `hwh`, `hwc`, `hleaf`, `hopen`: each component's honest
  messages are consistent with the claim and final value the verifier computes, and the committed
  message satisfies the batched query whose value the verifier computes. These are completeness
  facts about the honest prover; they hold of the Rust prover by construction and are tested by
  `the_view_is_simulated_under_the_mask_maps`, which runs these maps on the Rust bridge except the
  opening's `phi` (it checks that the opening's three queries agree on the two messages).

Scope. The model is that of the components: interactive, fixed verifier coins, ideal
commitments (`ZkBaseFold` does not model the salted Merkle root, its authentication paths, or
Fiat–Shamir), and the theorems are pointwise equalities and inverse laws of the randomness map;
under uniform randomness they give equal view distributions. The `Model`'s functions (`W`, `pack`,
`leafClaim`, `leafFinal`, `openVal`) are abstract: that the Rust leaf, packing, bank queries and
ring-switch batching instantiate them is checked by the Rust test on runs, not proved.

The statement is conditional on both witnesses' GKRs having the same initial claims, which the
published `(hat, R)` fix. `BitzZkHvzk.bridge_hvzk` composes it with the integer round, whose
simulator is statistical (`BitzMaskedRound.bitz_masked_round_abort_distance`). The flips act on the
`U` lanes and the `Y` bits only (`flipW`), with data on the lanes past `U` that does not depend
on the witness (`hDD`, `hDM`), so the map keeps randomness that is `0` off the coordinates the
bridge draws (`BitzZkHvzk.mapRand_supported`).

Falsifier: `falsifier_unshifted_gkr_masks_differ` (under the same mask, two witnesses whose last
children differ give different triples, so without `shiftR` the triples, which the GKR view
reveals, would tell them apart).

[Dia25] Diamond. Zero-knowledge polynomial commitment in binary fields. ePrint 2025/1015.
-/

namespace Dsig.Crypto.BitzZkBridge

set_option autoImplicit false

open Lean.Grind
open Dsig.Crypto.ZkSumcheckChar2
open Dsig.Crypto.BitzZkGkr
open Dsig.Crypto.BitzZkGkrCompose (Witness Honest triples shiftR shiftG shiftR_triples shiftR_inv
  gkr_zk_composition)
open Dsig.Crypto.ZkBitPcs (Blind lane flip flip_spec xorWith Spans lanes_blinding_bijection
  xorWith_involutive)
open Dsig.Crypto.BitzZkLeaf (LeafView leafView)

variable {F : Type} [CommRing F]

/-- Fixed verifier coins after the integer round. -/
structure Coins (F : Type) where
  hat : BitzZkGkrCompose.Coins F
  corr : BitzZkGkrCompose.Coins F
  Lh : Nat
  Lc : Nat
  /-- The leaf sumcheck: rounds, degrees, challenges, combiner. -/
  n : Nat
  deg : Nat → Nat
  r : Nat → F
  rho : F
  /-- Blinding data of the two tables' claim points. -/
  blD : Blind F
  blM : Blind F
  /-- The number of lanes of each table (64 in the bridge). -/
  U : Nat
  /-- The opening's mask combiner. -/
  α : F

/-- The prover's random choices after the integer round, except the opening's coins. -/
structure Rand (F : Type) where
  Rh : Nat → F × F × F
  Gh : Nat → Nat → Nat → F
  Rc : Nat → F × F × F
  Gc : Nat → Nat → Nat → F
  BD : Nat → Nat → Bool
  BM : Nat → Nat → Bool
  G : Nat → Nat → F

/-- What a witness `x` contributes to each component, and the public functions that couple them. -/
structure Model (F : Type) (X : Type) where
  /-- The two GKR witnesses. -/
  wh : X → Witness F
  wc : X → Witness F
  /-- The data and mask tables' lane contributions at their claim points. -/
  DD : X → Nat → F
  DM : X → Nat → F
  /-- The leaf sumcheck's honest round polynomials, given the GKR masks and blinding halves. -/
  W : X → (Nat → F × F × F) → (Nat → F × F × F) → (Nat → Nat → Bool) → (Nat → Nat → Bool) → Nat → Nat → F
  /-- The leaf's claim from the two GKRs' last triples. -/
  leafClaim : F × F × F → F × F × F → F
  /-- The leaf's final value from both tables' lanes and the two last triples. -/
  leafFinal : (Nat → F) → (Nat → F) → F × F × F → F × F × F → F
  /-- The committed message of the one opening. -/
  pack : X → Rand F → Nat → F

variable (C : Coins F) {X : Type} (M : Model F X)

/-- The last triple of the hat GKR. -/
def lastH (x : X) (R : Nat → F × F × F) : F × F × F := triples C.hat (M.wh x) R (C.Lh - 1)

/-- The last triple of the correction GKR. -/
def lastC (x : X) (R : Nat → F × F × F) : F × F × F := triples C.corr (M.wc x) R (C.Lc - 1)

/-- The data lanes. -/
def lanesD (x : X) (B : Nat → Nat → Bool) : Nat → F := fun u => lane C.blD (M.DD x u) (B u)

/-- The mask lanes. -/
def lanesM (x : X) (B : Nat → Nat → Bool) : Nat → F := fun u => lane C.blM (M.DM x u) (B u)

/-- The type of everything revealed before the opening. -/
abbrev PreView (C : Coins F) : Type :=
  ((Fin C.Lh → F × F × F) × ((m : Fin C.Lh) → Transcript F (C.hat.n m))) ×
    ((Fin C.Lc → F × F × F) × ((m : Fin C.Lc) → Transcript F (C.corr.n m))) × LeafView F C.n

/-- Everything revealed before the opening. -/
def preView (x : X) (ρ : Rand F) : PreView C :=
  (BitzZkGkrCompose.view C.hat C.Lh (M.wh x) ρ.Rh ρ.Gh,
   BitzZkGkrCompose.view C.corr C.Lc (M.wc x) ρ.Rc ρ.Gc,
   leafView C.blD C.blM C.n C.deg C.r C.rho M.DD M.DM (fun x BD BM => M.W x ρ.Rh ρ.Rc BD BM) x ρ.BD ρ.BM ρ.G)

/-- The whole view after the integer round: the pre-opening view and the opening's. -/
def fullView (S : ZkBaseFold.Shape F) (x : X) (ρ : Rand F) (c : ZkBaseFold.Coins F) :=
  (preView C M x ρ, ZkBaseFold.view S C.α (M.pack x ρ) c.p c.a c.b)

/-- Inverses the coin map needs. -/
structure Inverses (F : Type) where
  kinvH : Nat → F
  sinvH : Nat → F
  rhoInvH : Nat → F
  pinvH : Nat → Nat → F
  kinvC : Nat → F
  sinvC : Nat → F
  rhoInvC : Nat → F
  pinvC : Nat → Nat → F
  rhoInvL : F
  pinvL : Nat → F
  zbInvD : F
  zbInvM : F

variable (I : Inverses F)

/-- The flip on the lanes `u < U` and the bits `y < Y` that `beta` reads, `false` elsewhere: the
map then keeps blinding halves that are `false` outside the lanes and bits the bridge draws. -/
noncomputable def flipW (bl : Blind F) (zbInv : F) (hspan : Spans bl) (U : Nat) (D D' : Nat → F) :
    Nat → Nat → Bool :=
  fun u y => decide (u < U) && decide (y < bl.Y) && flip bl zbInv hspan D D' u y

/-- **The randomness map** from witness `x` to `x'`: both GKRs' masks by `shiftR`/`shiftG`, both
blinding halves XOR their flips on the `U` lanes (`flipW`), and the leaf mask by the translation between the two leaf
sumchecks' round polynomials (each under its own GKR masks and blinding halves). -/
noncomputable def mapRand (hspanD : Spans C.blD) (hspanM : Spans C.blM) (x x' : X) (ρ : Rand F) :
    Rand F :=
  let Rh' := shiftR C.hat I.kinvH I.sinvH (M.wh x) (M.wh x') ρ.Rh
  let Rc' := shiftR C.corr I.kinvC I.sinvC (M.wc x) (M.wc x') ρ.Rc
  let BD' := xorWith ρ.BD (flipW C.blD I.zbInvD hspanD C.U (M.DD x) (M.DD x'))
  let BM' := xorWith ρ.BM (flipW C.blM I.zbInvM hspanM C.U (M.DM x) (M.DM x'))
  { Rh := Rh'
    Gh := shiftG C.hat I.kinvH I.sinvH I.rhoInvH I.pinvH (M.wh x) (M.wh x') ρ.Rh ρ.Gh
    Rc := Rc'
    Gc := shiftG C.corr I.kinvC I.sinvC I.rhoInvC I.pinvC (M.wc x) (M.wc x') ρ.Rc ρ.Gc
    BD := BD'
    BM := BM'
    G := addMask ρ.G (delta C.n C.deg C.r I.rhoInvL I.pinvL (M.W x ρ.Rh ρ.Rc ρ.BD ρ.BM)
      (M.W x' Rh' Rc' BD' BM')) }

/-- The good-coin conditions, per component: the invertibility each map needs, the sumchecks'
degree bounds, and at least one layer per GKR. -/
structure GoodCoins : Prop where
  hkH : ∀ m, m < C.Lh → C.hat.κ m * I.kinvH m = 1
  hsH : ∀ m, m < C.Lh → (C.hat.xw m - C.hat.yw m) * I.sinvH m = 1
  hrhoH : ∀ m, m < C.Lh → C.hat.rho m * I.rhoInvH m = 1
  hdegH : ∀ m k, 1 ≤ C.hat.deg m k
  hpinvH : ∀ m k, m < C.Lh → k < C.hat.n m → pre (C.hat.r m) k * I.pinvH m k = 1
  hkC : ∀ m, m < C.Lc → C.corr.κ m * I.kinvC m = 1
  hsC : ∀ m, m < C.Lc → (C.corr.xw m - C.corr.yw m) * I.sinvC m = 1
  hrhoC : ∀ m, m < C.Lc → C.corr.rho m * I.rhoInvC m = 1
  hdegC : ∀ m k, 1 ≤ C.corr.deg m k
  hpinvC : ∀ m k, m < C.Lc → k < C.corr.n m → pre (C.corr.r m) k * I.pinvC m k = 1
  hrhoL : C.rho * I.rhoInvL = 1
  hdegL : ∀ k, 1 ≤ C.deg k
  hpinvL : ∀ k, k < C.n → pre C.r k * I.pinvL k = 1
  hzD : I.zbInvD * C.blD.zb = 1
  hzM : I.zbInvM * C.blM.zb = 1
  hLh : 0 < C.Lh
  hLc : 0 < C.Lc

/-- The leaf's honest prover: under any GKR masks and blinding halves its round polynomials are
consistent with the claim of the GKRs' last triples and the final value of the lanes and the last
triples. -/
def LeafHonest : Prop :=
  ∀ x Rh Rc BD BM, Consistent C.n C.deg C.r (M.W x Rh Rc BD BM)
    (M.leafClaim (lastH C M x Rh) (lastC C M x Rc))
    (M.leafFinal (lanesD C M x BD) (lanesM C M x BM) (lastH C M x Rh) (lastC C M x Rc))

theorem lastH_shift (U : GoodCoins C I) (x x' : X) (R : Nat → F × F × F) :
    lastH C M x R = lastH C M x' (shiftR C.hat I.kinvH I.sinvH (M.wh x) (M.wh x') R) :=
  shiftR_triples C.hat I.kinvH I.sinvH (M.wh x) (M.wh x') C.Lh U.hkH U.hsH R (C.Lh - 1)
    (by have := U.hLh; omega)

theorem lastC_shift (U : GoodCoins C I) (x x' : X) (R : Nat → F × F × F) :
    lastC C M x R = lastC C M x' (shiftR C.corr I.kinvC I.sinvC (M.wc x) (M.wc x') R) :=
  shiftR_triples C.corr I.kinvC I.sinvC (M.wc x) (M.wc x') C.Lc U.hkC U.hsC R (C.Lc - 1)
    (by have := U.hLc; omega)

/-- `beta` reads only the bits `y < Y`. -/
theorem beta_window (bl : Blind F) (c : Nat → Bool) :
    ZkBitPcs.beta bl (fun y => decide (y < bl.Y) && c y) = ZkBitPcs.beta bl c := by
  unfold ZkBitPcs.beta
  exact psum_congr _ _ _ fun y hy => by simp [hy]

/-- XOR with `flipW` matches every lane, given data that agree on the lanes `u ≥ U`. -/
theorem lane_flipW (h2 : (2 : F) = 0) (bl : Blind F) (zbInv : F) (hz : zbInv * bl.zb = 1)
    (hspan : Spans bl) (U : Nat) (D D' : Nat → F) (hD : ∀ u, U ≤ u → D u = D' u)
    (B : Nat → Nat → Bool) (u : Nat) :
    lane bl (D u) (B u) = lane bl (D' u) (xorWith B (flipW bl zbInv hspan U D D') u) := by
  by_cases hu : u < U
  · rw [lanes_blinding_bijection bl h2 zbInv hz hspan D D' B u]
    unfold lane
    congr 2
    unfold xorWith flipW
    rw [ZkBitPcs.beta_xor bl h2, ZkBitPcs.beta_xor bl h2]
    simp only [hu, decide_true, Bool.true_and]
    rw [beta_window bl (flip bl zbInv hspan D D' u)]
  · have hB : xorWith B (flipW bl zbInv hspan U D D') u = B u := by
      funext y; simp [xorWith, flipW, hu]
    rw [hB, hD u (by omega)]

theorem lanesD_map (h2 : (2 : F) = 0) (U : GoodCoins C I) (hspanD : Spans C.blD)
    (hDD : ∀ x x' u, C.U ≤ u → M.DD x u = M.DD x' u) (x x' : X) (B : Nat → Nat → Bool) :
    lanesD C M x B = lanesD C M x' (xorWith B (flipW C.blD I.zbInvD hspanD C.U (M.DD x) (M.DD x'))) :=
  funext fun u => lane_flipW h2 C.blD I.zbInvD U.hzD hspanD C.U (M.DD x) (M.DD x')
    (fun u hu => hDD x x' u hu) B u

theorem lanesM_map (h2 : (2 : F) = 0) (U : GoodCoins C I) (hspanM : Spans C.blM)
    (hDM : ∀ x x' u, C.U ≤ u → M.DM x u = M.DM x' u) (x x' : X) (B : Nat → Nat → Bool) :
    lanesM C M x B = lanesM C M x' (xorWith B (flipW C.blM I.zbInvM hspanM C.U (M.DM x) (M.DM x'))) :=
  funext fun u => lane_flipW h2 C.blM I.zbInvM U.hzM hspanM C.U (M.DM x) (M.DM x')
    (fun u hu => hDM x x' u hu) B u

/-- **Everything before the opening** is the same under `mapRand`. -/
theorem preView_map (h2 : (2 : F) = 0) (U : GoodCoins C I) (hspanD : Spans C.blD) (hspanM : Spans C.blM)
    (hDD : ∀ x x' u, C.U ≤ u → M.DD x u = M.DD x' u)
    (hDM : ∀ x x' u, C.U ≤ u → M.DM x u = M.DM x' u) (outH outC : F) (hwh : ∀ x, Honest C.hat outH C.Lh (M.wh x))
    (hwc : ∀ x, Honest C.corr outC C.Lc (M.wc x)) (hleaf : LeafHonest C M) (x x' : X) (ρ : Rand F) :
    preView C M x ρ = preView C M x' (mapRand C M I hspanD hspanM x x' ρ) := by
  have gh := (gkr_zk_composition h2 C.Lh C.hat outH I.kinvH I.sinvH I.rhoInvH I.pinvH U.hkH U.hsH
    U.hrhoH U.hdegH U.hpinvH (M.wh x) (M.wh x') (hwh x) (hwh x')).1 ρ.Rh ρ.Gh
  have gc := (gkr_zk_composition h2 C.Lc C.corr outC I.kinvC I.sinvC I.rhoInvC I.pinvC U.hkC U.hsC
    U.hrhoC U.hdegC U.hpinvC (M.wc x) (M.wc x') (hwc x) (hwc x')).1 ρ.Rc ρ.Gc
  have hD := lanesD_map C M I h2 U hspanD hDD x x' ρ.BD
  have hM := lanesM_map C M I h2 U hspanM hDM x x' ρ.BM
  have hW := hleaf x ρ.Rh ρ.Rc ρ.BD ρ.BM
  have hW' := hleaf x' (mapRand C M I hspanD hspanM x x' ρ).Rh (mapRand C M I hspanD hspanM x x' ρ).Rc
    (mapRand C M I hspanD hspanM x x' ρ).BD (mapRand C M I hspanD hspanM x x' ρ).BM
  simp only [mapRand] at hW'
  rw [← lastH_shift C M I U, ← lastC_shift C M I U, ← hD, ← hM] at hW'
  have hT := (char2_masked_sumcheck_simulator_bijection h2 U.hrhoL U.hdegL U.hpinvL hW hW').1 ρ.G
  simp only [preView, mapRand]
  refine Prod.ext gh (Prod.ext gc ?_)
  simp only [leafView, LeafView.mk.injEq]
  exact ⟨hD, hM, hT⟩

/-- **The composed simulator after the integer round.** For fixed coins with the good-coin conditions
`U`, blinding points that span (`hspanD`, `hspanM`), \[Dia25, Lemma 4.4\] (`hLemma44`), and the
honest-prover couplings (`hwh`, `hwc`: both GKRs honest for the outputs `outH`, `outC` that
`(hat, R)` fix; `hleaf`; `hopen`: the committed message satisfies the batched query whose value
`openVal` the verifier computes from the pre-opening view), two witnesses `x`, `x'` have the same
whole view under `ρ ↦ mapRand ρ` and the opening's coin map `phi`. -/
theorem bridge_zk_composition (h2 : (2 : F) = 0) (U : GoodCoins C I)
    (hspanD : Spans C.blD) (hspanM : Spans C.blM)
    (hDD : ∀ x x' u, C.U ≤ u → M.DD x u = M.DD x' u) (hDM : ∀ x x' u, C.U ≤ u → M.DM x u = M.DM x' u)
    (S : ZkBaseFold.Shape F) (Ainv : (Nat → F) → Nat → F) (hLemma44 : ZkBaseFold.RightInverse S Ainv)
    (outH outC : F) (hwh : ∀ x, Honest C.hat outH C.Lh (M.wh x))
    (hwc : ∀ x, Honest C.corr outC C.Lc (M.wc x)) (hleaf : LeafHonest C M)
    (openVal : PreView C → F) (hopen : ∀ x ρ, ZkBaseFold.query S (M.pack x ρ) = openVal (preView C M x ρ))
    (x x' : X) (ρ : Rand F) (c : ZkBaseFold.Coins F) :
    fullView C M S x ρ c =
      fullView C M S x' (mapRand C M I hspanD hspanM x x' ρ)
        (ZkBaseFold.phi S Ainv C.α (M.pack x ρ) (M.pack x' (mapRand C M I hspanD hspanM x x' ρ)) c) := by
  have hp := preView_map C M I h2 U hspanD hspanM hDD hDM outH outC hwh hwc hleaf x x' ρ
  have hq : ZkBaseFold.query S (M.pack x ρ) = ZkBaseFold.query S (M.pack x' (mapRand C M I hspanD hspanM x x' ρ)) := by
    rw [hopen, hopen, hp]
  exact Prod.ext hp (ZkBaseFold.basefold_simulator_bijection S Ainv hLemma44 _ _ hq C.α c)

/-! ## The map is a bijection -/

theorem flip_symm (h2 : (2 : F) = 0) (bl : Blind F) (zbInv : F) (hspan : Spans bl) (D D' : Nat → F) :
    flip bl zbInv hspan D' D = flip bl zbInv hspan D D' := by
  funext u
  unfold ZkBitPcs.flip
  have h : zbInv * ((1 + bl.zb) * (D' u - D u)) = zbInv * ((1 + bl.zb) * (D u - D' u)) := by
    have hneg : D' u - D u = D u - D' u := by
      have : D' u - D u - (D u - D' u) = (2 : F) * (D' u - D u) := by grind
      grind
    rw [hneg]
  exact congrArg (fun k => Classical.choose (hspan k)) h

theorem flipW_symm (h2 : (2 : F) = 0) (bl : Blind F) (zbInv : F) (hspan : Spans bl) (U : Nat)
    (D D' : Nat → F) : flipW bl zbInv hspan U D' D = flipW bl zbInv hspan U D D' := by
  unfold flipW; rw [flip_symm h2]

theorem Dc_symm (h2 : (2 : F) = 0) (rhoInv : F) (W W' : Nat → Nat → F) :
    Dc rhoInv W' W = Dc rhoInv W W' := by
  funext k c
  unfold Dc
  have : W' k c - W k c = W k c - W' k c := by
    have : W' k c - W k c - (W k c - W' k c) = (2 : F) * (W' k c - W k c) := by grind
    grind
  rw [this]

theorem delta_symm (h2 : (2 : F) = 0) (n : Nat) (deg : Nat → Nat) (r : Nat → F) (rhoInv : F)
    (pinv : Nat → F) (W W' : Nat → Nat → F) :
    delta n deg r rhoInv pinv W' W = delta n deg r rhoInv pinv W W' := by
  funext k c
  unfold delta E
  rw [Dc_symm h2]

theorem addMask_twice (h2 : (2 : F) = 0) (G D : Nat → Nat → F) : addMask (addMask G D) D = G := by
  funext k c
  unfold addMask
  have : G k c + D k c + D k c = G k c + (2 : F) * D k c := by grind
  rw [this, h2]; grind

/-- **`mapRand` is a bijection**: the map for `x' → x` undoes the map for `x → x'`. With
`ZkBaseFold.phi_left_inverse` for the opening's coins, the composed map is a bijection of all the
prover's randomness after the integer round. -/
theorem mapRand_involutive (h2 : (2 : F) = 0) (U : GoodCoins C I) (hspanD : Spans C.blD)
    (hspanM : Spans C.blM) (outH outC : F) (hwh : ∀ x, Honest C.hat outH C.Lh (M.wh x))
    (hwc : ∀ x, Honest C.corr outC C.Lc (M.wc x)) (x x' : X) (ρ : Rand F) :
    mapRand C M I hspanD hspanM x' x (mapRand C M I hspanD hspanM x x' ρ) = ρ := by
  have gh := (gkr_zk_composition h2 C.Lh C.hat outH I.kinvH I.sinvH I.rhoInvH I.pinvH U.hkH U.hsH
    U.hrhoH U.hdegH U.hpinvH (M.wh x) (M.wh x') (hwh x) (hwh x')).2 ρ.Rh ρ.Gh
  have gc := (gkr_zk_composition h2 C.Lc C.corr outC I.kinvC I.sinvC I.rhoInvC I.pinvC U.hkC U.hsC
    U.hrhoC U.hdegC U.hpinvC (M.wc x) (M.wc x') (hwc x) (hwc x')).2 ρ.Rc ρ.Gc
  obtain ⟨Rh, Gh, Rc, Gc, BD, BM, G⟩ := ρ
  simp only [mapRand] at gh gc ⊢
  rw [gh.1, gc.1, gh.2, gc.2, flipW_symm h2 C.blD, flipW_symm h2 C.blM, xorWith_involutive,
    xorWith_involutive, delta_symm h2, addMask_twice h2]

/-! ## Falsifiers -/

/-- **Without `shiftR` the GKR triples tell witnesses apart.** Under the same mask, two witnesses
whose true child `V0` differs give different `A`: the first component of `mapRand` is needed. -/
theorem falsifier_unshifted_gkr_masks_differ (κ yw x0 xw V0 V1 V0' a b c : F) (hV : V0 ≠ V0') :
    layerTriple κ yw x0 xw V0 V1 a b c ≠ layerTriple κ yw x0 xw V0' V1 a b c := by
  intro h
  simp only [layerTriple, Prod.mk.injEq] at h
  exact hV (by grind)

end Dsig.Crypto.BitzZkBridge
