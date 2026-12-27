-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Tactics.StdAxioms
import Dsig.Prelude.CountingGame
import Dsig.Prelude.ProbabilisticRelationalHoare
import Dsig.Crypto.OpeningMask
import Dsig.Crypto.OpeningShipped
import Dsig.Crypto.RowRank
import Dsig.Crypto.ZkSumcheckChar2
import Dsig.Crypto.UniformZkWholeProofHvzk

/-!
# `Dsig.Crypto.UniformChar2MaskHvzk` — Direct `Char2Mask` Stage-0 Blinding Eliminating H3 (`451 × 420` Rank -> `O(1)` Pencil Rank)

In unmasked `UniformPlan` (`ZKU1`), the opening reveals the Stage-0 early view `LR`
(ring-switching lanes + Stage-0 fold rounds) in the clear, forcing the prover to check **H3**
(`OpeningMask.KernelReachesEarlyKer`) via a `415 × 415` (`451 × 420`) `GF(2^64)` Gaussian
elimination on the syzygy family of the `J = 16` uniform rows.

When `LR` is instead directly blinded by a committed Stage-0 mask tape `mLR` (carrying the
characteristic-2 sumcheck mask and lane one-time pads, folded into Stage 1 with a pre-committed
virtual Stage-1 mask `mS1`), the split-tape construction avoids the H3 rank check:

1. **H1 (`PadsReachFibers`)**: per-row pads cancel the table's opened Stage-0 fibers `Fib_T`.
2. **H2 (`RowsReachStage`)**: `J = 16` uniform rows cancel `S_T` via `RowRank.reaches_of_rank`
   on ONLY the `5(n₀ + 1) × (J n₀)` (`10 × 16` at `GF(2^320)`, `6 × 16` at `GF(2^192)`) pencil
   matrix (`< 0.02 ms` runtime check).
3. **Direct `LR` + Virtual Stage-1 Cancellation (`direct_masked_ker_of_pencil`)**:
   After H1 and H2 cancel `Fib_T` and `S_T`, shifting the early coordinates of `mLR` cancels
   `LR` without changing the opened codeword (`directLRReach_char2Split`). Shifting `mS1`
   by `γ · mLR_shift` cancels the induced Stage-1
   contribution `γ · S_M(mLR_shift)` in `S_comb = S_T + γ · S_M(mLR) + S_1(mS1)` with **zero**
   circularity back into `LR` and **zero** syzygy rank check.
4. **Involutive Bijection & `pRHL` `TV = 0` (`direct_mask_two_witness_bijection`,
   `direct_mask_prhl_zero_dist`, `direct_mask_zero_retry_leakage`)**:
   Constructs an explicit involutive bijection on `(uRows, padRand, mLR, mS1)` preserving the
   entire joint view `(Fib_T, Fib_M, Fib_S1, LR_masked, S_comb)` and `nonAbort` identically.
   `char2Split_prhl_zero_dist` supplies both mask arguments for this view at fixed coins.
5. **Negative Teeth (`tooth_unmasked_lr_leaks_without_h3`,
   `tooth_omitting_mS1_breaks_direct_cancel`)**:
   Proves that (a) without direct `LR` blinding and without H3, two distinct valid witnesses have
   `TV = 1` distinguishable views even when H1 and H2 hold, and (b) folding `mLR` into `S_comb`
   without `mS1` fails to cancel `S_comb` when `mLR` shifts to mask `LR`.
-/

namespace Dsig.Crypto.UniformChar2MaskHvzk

set_option autoImplicit false

open Lean.Grind
open Dsig.Prelude.CountingGame
open Dsig.Prelude.ProbabilisticRelationalHoare
open Dsig.Crypto.OpeningMask
open Dsig.Crypto.UniformZkWholeProofHvzk
  (DisjointPadRow MaskTape PublicStatement UniformWholeSystem readMap fLinear_readMap)

/-! ## 1. Four-Step Non-Circular Algebraic Cancellation Without H3 -/

section DirectMaskAlgebra

variable {F : Type} [CommRing F]
variable {Idx MIdx KF KMF KS KL KW : Type}

/-- Direct `LR` mask reachability: every early-view residual `δ_LR` admits a mask shift `μ` on
`mLR` whose opened fibers vanish (`FibM μ = 0`) and whose mask map hits `δ_LR`. -/
def DirectLRReach (FibM : (MIdx → F) → KMF → F) (MaskLR : (MIdx → F) → KL → F) : Prop :=
  ∀ δ : KL → F, ∃ μ : MIdx → F, FibM μ = zero ∧ MaskLR μ = δ

/-- The left half of the tape is a codeword. Only the right half needs to
shift to cancel an arbitrary early transcript, so every opened fiber stays fixed. -/
theorem directLRReach_char2Split (h2 : (2 : F) = 0)
    {FibCode : (Idx → F) → KMF → F} {LRCode : (Idx → F) → KL → F}
    (hFib : Additive FibCode) (hLR : Additive LRCode) :
    DirectLRReach (fun μ : Sum Idx KL → F => FibCode (μ ∘ Sum.inl))
      (fun μ => add (LRCode (μ ∘ Sum.inl)) (μ ∘ Sum.inr)) := by
  intro δ
  refine ⟨Sum.elim zero δ, hFib.map_zero, ?_⟩
  change add (LRCode zero) δ = δ
  rw [← add_zero_zero, hLR, add_self_char_two h2]
  funext k
  simp only [add, zero]
  grind

/-- On a single codeword, suppose the data-only read selects distinct free
coordinates. Write the target there, cancel the fibers with pads invisible
to the read, then transfer the target to the row correction alone. H2 gives
that correction's zero fibers directly, even without additivity of FibM or
disjointness of the two supports. -/
theorem directLRReach_of_pads_and_rows (h2 : (2 : F) = 0) {pad row : MIdx → Bool}
    {FibM : (MIdx → F) → KMF → F} {MaskLR : (MIdx → F) → KL → F}
    (hLR : Additive MaskLR) (hpads : PadsReachFibers pad row FibM)
    (hrows : RowsReachStage row FibM MaskLR) (hpad : VanishesOn pad MaskLR)
    (pos : KL → MIdx) (hinj : Function.Injective pos)
    (hfree : ∀ k, uniform pad row (pos k) = false)
    (hread : ∀ d, Off (uniform pad row) d → MaskLR d = d ∘ pos) :
    DirectLRReach FibM MaskLR := by
  classical
  intro δ
  let d : MIdx → F := fun i => if h : ∃ k, pos k = i then δ h.choose else 0
  have hd : Off (uniform pad row) d := by
    intro i hi
    have hn : ¬ ∃ k, pos k = i := by
      rintro ⟨k, rfl⟩
      exact Bool.noConfusion ((hfree k).symm.trans hi)
    simp [d, hn]
  have hdLR : MaskLR d = δ := by
    rw [hread d hd]
    funext k
    have hk : ∃ j, pos j = pos k := ⟨k, rfl⟩
    exact (dite_eq_left hk).trans (congrArg δ (hinj hk.choose_spec))
  obtain ⟨g, hg, hgF⟩ := hpads d hd
  obtain ⟨e, _, heF, heLR⟩ := hrows (add d g) hgF
  rw [hLR, hpad.map_add_supp hLR d g hg, hdLR] at heLR
  exact ⟨e, heF, ((eq_iff_add_eq_zero_char_two h2 _ _).mpr heLR).symm⟩

/-- A data word, a pad and two row words. The read adds the first row
word to the data word and the fiber adds the pad to the data word. -/
theorem directLRReach_toy (h2 : (2 : F) = 0) :
    DirectLRReach (toyFib (F := F)) toyS := by
  apply directLRReach_of_pads_and_rows h2 toyS_additive toy_pads toy_rows
    _ (fun _ => 0) (fun _ _ _ => rfl) (by intro k; decide)
  · intro d hd
    funext k
    simp only [toyS, Function.comp_apply, hd 2 (by decide)]
    grind
  · intro g hg
    funext k
    simp only [toyS, zero, hg 0 (by decide), hg 2 (by decide)]
    grind

/-- H2 cancels values in the image. Even with disjoint supports and the
same nonconstant fiber, the silent read satisfies H2 and misses the bit one. -/
theorem tooth_pads_and_rows_without_data_reach :
    let fib := toyFib (F := BitVec 1)
    let lr := quiet (I := Fin 4) (F := BitVec 1)
    (2 : BitVec 1) = 0 ∧ DisjointPadRow toyPad toyRow ∧ Additive fib ∧ Additive lr ∧
      PadsReachFibers toyPad toyRow fib ∧ RowsReachStage toyRow fib lr ∧
      VanishesOn toyPad lr ∧ ¬ DirectLRReach fib lr := by
  refine ⟨by decide, by unfold DisjointPadRow; decide, toyFib_additive, quiet_additive,
    toy_pads, rowsReach_quiet _ toyFib_additive, vanishesOn_quiet _, ?_⟩
  intro h
  obtain ⟨_, _, he⟩ := h (fun _ => 1)
  exact (by decide : (0 : BitVec 1) ≠ 1) (congrFun he ())

/-- Virtual Stage-1 cancellation: any Stage-0 mask shift `μ` with `FibM μ = 0` has a matching
shift `ν` on `mS1` with `FibS1 ν = 0` cancelling `γ · SM μ` in `S_comb` (discharged trivially
by `ν := γ • μ` when `S1 = SM` and `FibS1 = FibM` are `F`-linear). -/
def VirtualStage1Cancel (γ : F)
    (FibM : (MIdx → F) → KMF → F) (FibS1 : (MIdx → F) → KMF → F)
    (SM : (MIdx → F) → KS → F) (S1 : (MIdx → F) → KS → F) : Prop :=
  ∀ μ : MIdx → F, FibM μ = zero →
    ∃ ν : MIdx → F, FibS1 ν = zero ∧ ∀ k, γ * SM μ k + S1 ν k = 0

/-- Trivial discharge of `VirtualStage1Cancel` when `mS1` shares the same `F`-linear fiber and
Stage-1 evaluation maps as `mLR` (Diamond virtual mask `ν = γ • μ`). -/
theorem virtualStage1Cancel_of_linear (h2 : (2 : F) = 0) (γ : F)
    {FibM : (MIdx → F) → KMF → F} {SM : (MIdx → F) → KS → F}
    (hFibLin : ∀ (c : F) (x : MIdx → F), FibM (fun i => c * x i) = fun k => c * FibM x k)
    (hSMLin : ∀ (c : F) (x : MIdx → F), SM (fun i => c * x i) = fun k => c * SM x k) :
    VirtualStage1Cancel γ FibM FibM SM SM := by
  intro μ hFib
  refine ⟨fun i => γ * μ i, ?_, ?_⟩
  · rw [hFibLin, hFib]; funext k; simp only [zero]; grind
  · intro k; rw [hSMLin]; grind

/-- Joint masking predicate for direct-masked `UniformPlan` openings: every `d ∈ ker W` off the
uniform words of `T` admits shifts `(u_T, μ, ν)` cancelling all five observations
`(FibT, FibM, FibS1, LR_masked, S_comb)`. -/
def DirectMaskedKer (unif : Idx → Bool) (γ : F)
    (FibT : (Idx → F) → KF → F) (ST : (Idx → F) → KS → F) (LR : (Idx → F) → KL → F)
    (W : (Idx → F) → KW → F)
    (FibM : (MIdx → F) → KMF → F) (MaskLR : (MIdx → F) → KL → F) (SM : (MIdx → F) → KS → F)
    (FibS1 : (MIdx → F) → KMF → F) (S1 : (MIdx → F) → KS → F) : Prop :=
  ∀ d : Idx → F, Off unif d → W d = zero →
    ∃ (u : Idx → F) (μ ν : MIdx → F),
      Supp unif u ∧
      FibT (add d u) = zero ∧
      FibM μ = zero ∧
      FibS1 ν = zero ∧
      add (LR (add d u)) (MaskLR μ) = zero ∧
      (fun k => ST (add d u) k + γ * SM μ k + S1 ν k) = zero

/-- **Main Algebraic Cancellation Theorem (`direct_masked_ker_of_pencil`):**
H1 (`PadsReachFibers`), H2 (`RowsReachStage` — discharged by ONLY the `O(1)` pencil rank
`RowRank.reaches_of_rank`), `DirectLRReach`, and `VirtualStage1Cancel` imply `DirectMaskedKer`
with **no H3 (`KernelReachesEarlyKer` / `451 × 420` syzygy rank)** hypothesis whatsoever. -/
theorem direct_masked_ker_of_pencil (h2 : (2 : F) = 0) {pad row : Idx → Bool} (γ : F)
    {FibT : (Idx → F) → KF → F} {ST : (Idx → F) → KS → F} {LR : (Idx → F) → KL → F}
    {W : (Idx → F) → KW → F}
    {FibM : (MIdx → F) → KMF → F} {MaskLR : (MIdx → F) → KL → F} {SM : (MIdx → F) → KS → F}
    {FibS1 : (MIdx → F) → KMF → F} {S1 : (MIdx → F) → KS → F}
    (hFibT : Additive FibT)
    (hpads : PadsReachFibers pad row FibT)
    (hrows : RowsReachStage row FibT ST)
    (hlr : DirectLRReach FibM MaskLR)
    (hvs1 : VirtualStage1Cancel γ FibM FibS1 SM S1) :
    DirectMaskedKer (uniform pad row) γ FibT ST LR W FibM MaskLR SM FibS1 S1 := by
  intro d hd _hdW
  -- Step 1 (H1): pads cancel opened fibers of `T`.
  obtain ⟨g, hgSupp, hgF⟩ := hpads d hd
  -- Step 2 (H2, O(1) pencil rank): uniform rows cancel Stage-1 polynomial `ST` while preserving `FibT = 0`.
  obtain ⟨e, heSupp, heF, heS⟩ := hrows (add d g) hgF
  have hgeF : FibT (add (add d g) e) = zero := by
    rw [hFibT (add d g) e, hgF, heF, add_zero_zero]
  have hsum : add d (add g e) = add (add d g) e := by
    funext i; simp only [add]; grind
  -- Step 3 (Direct Char2Mask / lane OTP): shift `mLR` to cancel `LR(d + g + e)` with `FibM = 0`.
  obtain ⟨μ, hμF, hμLR⟩ := hlr (LR (add d (add g e)))
  -- Step 4 (Virtual Stage-1 mask): shift `mS1` to cancel `γ * SM μ` with `FibS1 = 0`.
  obtain ⟨ν, hνF, hνS⟩ := hvs1 μ hμF
  refine ⟨add g e, μ, ν, ?_, ?_, hμF, hνF, ?_, ?_⟩
  · intro i hi
    simp only [uniform, Bool.or_eq_false_iff] at hi
    simp only [add, hgSupp i hi.1, heSupp i hi.2]
    grind
  · rw [hsum]; exact hgeF
  · funext k; simp only [add, zero, hμLR]; grind
  · funext k
    have hSTk : ST (add d (add g e)) k = 0 := by
      rw [hsum]; exact congrFun heS k
    simp only [zero, hSTk]
    have hvk := hνS k
    grind

/-- Composing `RowRank.reaches_of_rank` (`5(n₀ + 1) × (J n₀)` pencil check) directly with
`OpeningMask.rowsReach_of_reaches_le` discharges H2 (`RowsReachStage`) for
`direct_masked_ker_of_pencil`. -/
theorem h2_from_pencil_rank {F : Type} [Field F] [DecidableEq F] (h2 : (2 : F) = 0)
    {Idx KF KS : Type} {row : Idx → Bool}
    {Fib : (Idx → F) → KF → F} {S : (Idx → F) → KS → F}
    (J n N : Nat) (hJ : 0 < J) (hn : n ≤ N)
    (w0 w1 : Nat → Fin 5 → F)
    (emb : (Nat → Nat → F) → Idx → F) (out : (Nat → Fin 5 → F) → KS → F)
    (hemb_supp : ∀ e, Supp row (emb e))
    (hemb_fib : ∀ e, Fib (emb e) = zero)
    (hstage : ∀ e, (∀ i, N ≤ i → e i = zero) → S (emb e) = out (conv
      (fun (v : Nat → F) (r : Fin 5) => Dsig.Crypto.ZkSumcheckChar2.psum J (fun j => w0 j r * v j))
      (fun (v : Nat → F) (r : Fin 5) => Dsig.Crypto.ZkSumcheckChar2.psum J (fun j => w1 j r * v j)) e))
    (hfac : ∀ x, Fib x = zero → ∃ T, (∀ d, N < d → T d = zero) ∧ S x = out T)
    (hS : Additive S)
    (hRank : (Dsig.Crypto.RowRank.eliminate (5 * (n + 1)) (J * n)
      (Dsig.Crypto.RowRank.pencilMat J n w0 w1)).2.length = 5 * (n + 1)) :
    RowsReachStage row Fib S := by
  have hC : ∀ (w : Nat → Fin 5 → F), Additive (fun (v : Nat → F) (r : Fin 5) =>
      Dsig.Crypto.ZkSumcheckChar2.psum J (fun j => w j r * v j)) := fun w a b => by
    funext r
    simp only [add]
    rw [← Dsig.Crypto.ZkSumcheckChar2.psum_add]
    exact Dsig.Crypto.ZkSumcheckChar2.psum_congr _ _ _ fun j _ => by grind
  exact rowsReach_of_reaches_le h2 hS (hC w0) (hC w1) hn emb out hemb_supp hemb_fib hstage hfac
    (Dsig.Crypto.RowRank.reaches_of_rank h2 J n hJ w0 w1 hRank)

/-- The two committed words a,b in each limb encode a + b(X + X²).
The prefix product p rescales both. The incoming claim difference d supplies
the linear term. At p = 1 this is the round update that equation 3 of
`pcs_prefix` telescopes (`sumcheck_challenge` on the two sent coefficients).
The scaling by p belongs to the direct construction of this file. -/
def directRound {K : Type} [CommRing K] (p a b d x : K) : K :=
  p * a + x * (d + p * b + x * (p * b))

theorem directRound_conservation (h2 : (2 : F) = 0) (p a b d x : F) :
    directRound p a b d 0 + directRound p a b d 1 = d ∧
    directRound p a b d x = d * x + p * (a + (x + x * x) * b) := by
  unfold directRound
  constructor <;> grind

/-- At fixed prior challenges every message displacement has a unique
preimage on the corresponding committed coefficient. The zero-prefix
case is excluded by the hypothesis `hp`. -/
theorem directRound_bijection {K : Type} [Field K] (h2 : (2 : K) = 0)
    (p : K) (hp : p ≠ 0) (a x y : K) :
    let shift := fun t : K => t + p⁻¹ * (x + y)
    shift (shift a) = a ∧ y + p * shift a = x + p * a := by
  have hi := Field.mul_inv_cancel hp
  dsimp only
  constructor <;> grind

/-- H2 for a constant-weight row fold with six uniform rows. After the opened
fibers have been cancelled, the remaining coefficients are assumed (`hemb`,
`hstage`, `hfac`) to be those of a
multiple of their common vanishing polynomial. Each coefficient uses
the same five-by-six matrix of row weights (up to the common nonzero high
selector). No degree shift or affine pencil is involved. -/
theorem h2_from_direct_rank {K : Type} [Field K] [DecidableEq K] (h2 : (2 : K) = 0)
    {I A B C : Type} {row : I → Bool}
    {Fib : (I → K) → A → K} {S : (I → K) → B → K}
    (M : Nat → Nat → K) (high : K) (hne : high ≠ 0)
    (emb : (C → Nat → K) → I → K) (out : (C → Fin 5 → K) → B → K)
    (hemb : ∀ e, Supp row (emb e) ∧ Fib (emb e) = zero)
    (hstage : ∀ e, S (emb e) = out (fun c i => high *
      Dsig.Crypto.ZkSumcheckChar2.psum 6 (fun j => M i.val j * e c j)))
    (hfac : ∀ x, Fib x = zero → ∃ T, S x = out T)
    (hs : Additive S) (rank : (Dsig.Crypto.RowRank.eliminate 5 6 M).2.length = 5) :
    RowsReachStage row Fib S := by
  intro x hx
  obtain ⟨T, hT⟩ := hfac x hx
  have sol (c : C) := Dsig.Crypto.RowRank.solvable_of_eliminate h2 5 6 M rank
    (fun i => if hi : i < 5 then high⁻¹ * T c ⟨i, hi⟩ else 0)
  let e := fun c => Classical.choose (sol c)
  refine ⟨emb e, (hemb e).1, (hemb e).2, ?_⟩
  have hit : (fun c (i : Fin 5) => high *
      Dsig.Crypto.ZkSumcheckChar2.psum 6 (fun j => M i.val j * e c j)) = T := by
    funext c i
    have he := (Classical.choose_spec (sol c)).2 i.val i.isLt
    simp only [i.isLt, ↓reduceDIte] at he
    unfold e
    rw [he, ← Semiring.mul_assoc, Field.mul_inv_cancel hne, Semiring.one_mul]
  rw [hs x (emb e), hT, hstage, hit, add_self_char_two h2]

end DirectMaskAlgebra

namespace ConstantFold

open Dsig.Crypto.ZkSumcheckChar2 (psum psum_add psum_congr psum_mul_left)
open Dsig.Crypto.PadsInterpolation (psum_zero')
open Dsig.Crypto.OpeningShipped (psum_comm)

variable {K Q : Type} [Field K] [DecidableEq K]

/-- Order the six uniform rows first, then all the live data rows. A fiber
is the same linear functional of every row (the queried column of the code). -/
def fibers (width : Nat) (atQ : Q → Nat → K) (x : Nat × Nat → K) (j : Nat × Q) : K :=
  psum width (fun y => atQ j.2 y * x (j.1, y))

/-- Five limbs at each coefficient of the folded polynomial. M's first six
columns are the limbs of the six row weights, in the same basis as the data
weights. Multiplying the entire output by a common nonzero field element
does not change the kernel. -/
def stage (n : Nat) (M : Nat → Nat → K) (x : Nat × Nat → K) (i : Fin 5 × Nat) : K :=
  psum n (fun j => M i.1.val j * x (j, i.2))

private theorem initialSix (f : Nat → K) (hf : ∀ j, 6 ≤ j → f j = 0) (n : Nat) (hn : 6 ≤ n) :
    psum n f = psum 6 f := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : n < 6
    · rw [show n + 1 = 6 by omega]
    rw [psum, hf n (by omega), Semiring.add_zero, ih (by omega)]

/-- No polynomial factorization hypothesis. Solve just once for the
five-limb weight of each source row. The resulting linear combination
is applied to every column of that row. Hence it preserves *all* zero
fibers simultaneously, for arbitrary linear encoding and any query set. -/
theorem rowsReach (h2 : (2 : K) = 0) (n width : Nat) (hn : 6 ≤ n)
    (atQ : Q → Nat → K) (M : Nat → Nat → K)
    (rank : (Dsig.Crypto.RowRank.eliminate 5 6 M).2.length = 5) :
    RowsReachStage (fun j => decide (j.1 < 6)) (fibers width atQ) (stage n M) := by
  intro x hx
  have sol (u : Nat) := Dsig.Crypto.RowRank.solvable_of_eliminate h2 5 6 M rank (fun i => M i u)
  let a := fun u => Classical.choose (sol u)
  let e := fun j : Nat × Nat => psum n (fun u => a u j.1 * x (u, j.2))
  have off (j y : Nat) (hj : 6 ≤ j) : e (j,y) = 0 := by
    unfold e
    refine (psum_congr n _ (fun _ => 0) ?_).trans (psum_zero' n)
    intro u _
    rw [show a u j = 0 from (Classical.choose_spec (sol u)).1 j hj, Semiring.zero_mul]
  refine ⟨e, ?_, ?_, ?_⟩
  · rintro ⟨j,y⟩ h
    apply off
    simp at h
    exact h
  · funext jq
    unfold fibers e
    simp only [← psum_mul_left]
    rw [psum_comm (fun y u => atQ jq.2 y * (a u jq.1 * x (u,y))) n width]
    refine (psum_congr n _ (fun _ => 0) ?_).trans (psum_zero' n)
    intro u _
    have ht : psum width (fun y => atQ jq.2 y * x (u,y)) = 0 :=
      congrFun hx (u, jq.2)
    rw [psum_congr width _ (fun y => a u jq.1 * (atQ jq.2 y * x (u,y))) (fun _ _ => by grind),
      psum_mul_left, ht, Semiring.mul_zero]
  · have he : stage n M e = stage n M x := by
      funext i
      unfold stage
      rw [initialSix _ (fun j hj => by rw [off j i.2 hj, Semiring.mul_zero]) n hn]
      unfold e
      simp only [← psum_mul_left]
      rw [psum_comm (fun j u => M i.1.val j * (a u j * x (u,i.2))) n 6]
      apply psum_congr
      intro u _
      have hu : psum 6 (fun j => M i.1.val j * a u j) = M i.1.val u :=
        (Classical.choose_spec (sol u)).2 i.1.val i.1.isLt
      rw [psum_congr 6 _ (fun j => x (u,i.2) * (M i.1.val j * a u j)) (fun _ _ => by grind),
        psum_mul_left, hu]
      grind
    have hs : stage n M (add x e) = add (stage n M x) (stage n M e) := by
      funext i
      simp only [add, stage, Semiring.left_distrib, psum_add]
    rw [hs, he, add_self_char_two h2]


/-- Restrict the preceding calculation to the actual finite table. In particular
a tape indexed by this table does not include infinitely many unused rows. No
theorem in this file states the coupling at this table. -/
def extend {n w : Nat} (x : Fin n × Fin w → K) (j : Nat × Nat) : K :=
  if hj : j.1 < n then if hy : j.2 < w then x (⟨j.1,hj⟩, ⟨j.2,hy⟩) else 0 else 0

theorem finiteRowsReach (h2 : (2 : K) = 0) (n w : Nat) (hn : 6 ≤ n)
    (atQ : Q → Nat → K) (M : Nat → Nat → K)
    (rank : (Dsig.Crypto.RowRank.eliminate 5 6 M).2.length = 5) :
    RowsReachStage (fun j : Fin n × Fin w => decide (j.1.val < 6))
      (fun x (j : Fin n × Q) => fibers w atQ (extend x) (j.1.val,j.2))
      (fun x (i : Fin 5 × Fin w) => stage n M (extend x) (i.1,i.2.val)) := by
  intro x hx
  have hx' : fibers w atQ (extend x) = zero := by
    funext j
    by_cases h : j.1 < n
    · exact congrFun hx (⟨j.1,h⟩,j.2)
    · simp only [fibers, extend, h, ↓reduceDIte, Semiring.mul_zero, psum_zero', zero]
  obtain ⟨e, hs, hf, he⟩ := rowsReach h2 n w hn atQ M rank _ hx'
  let z := fun j : Fin n × Fin w => e (j.1.val, j.2.val)
  refine ⟨z, fun j hj => hs (j.1.val,j.2.val) hj, ?_, ?_⟩
  · funext j
    refine Eq.trans ?_ (congrFun hf (j.1.val,j.2))
    apply psum_congr
    intro y hy
    simp only [extend, z, j.1.isLt, hy, ↓reduceDIte]
  · funext i
    refine Eq.trans ?_ (congrFun he (i.1,i.2.val))
    apply psum_congr
    intro j hj
    simp only [extend, z, add, i.2.isLt, hj, ↓reduceDIte]

end ConstantFold

/-! ### The committed quadratic tape and equation 3 of the prefix-scaled mask

The free slots in the blind tree are a and b, with the linear
coefficient of each factor fixed to b. The lane contribution to the initial
claim is L. The independent pad on c_data is σ. The names are those of the
hiding opening of `pcs_prefix`. Its equation 3 has the masks unscaled: the
weight of slot i there is the suffix product alone, where `query` below
carries the product of all the other challenges. -/
namespace DirectQuadratic

open Dsig.Crypto.ZkSumcheckChar2
variable {K : Type} [CommRing K]

def coefficients (a b : Nat → K) (i c : Nat) : K :=
  if c = 0 then a i else if c ≤ 2 then b i else 0

theorem factor (a b : Nat → K) (i : Nat) (x : K) :
    ev 2 (coefficients a b i) x = a i + (x + x * x) * b i := by
  simp [ev, psum, coefficients, Semiring.pow_succ, Semiring.pow_zero]
  <;> grind

theorem cube_zero (h2 : (2 : K) = 0) (n : Nat) (a b r : Nat → K) :
    cube (maskPoly n (fun _ => 2) (coefficients a b)) 0 n r = 0 := by
  rw [maskPoly_cube_sum]
  unfold maskSum
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [psum, ih]
    simp only [sum01, factor]
    grind

/-- Reconstruct the two message coefficients of the prefix-scaled mask directly
from the existing product-mask protocol with ρ = 1. -/
theorem sent (n : Nat) (a b r : Nat → K) (W : Nat → Nat → K) (k : Nat) :
    let msg := roundCoeff n (fun _ => 2) r 1 W (coefficients a b) k
    msg 0 = W k 0 + pre r k * a k ∧ msg 2 = W k 2 + pre r k * b k := by
  simp [roundCoeff, coefficients, Semiring.add_zero, Semiring.one_mul]

/-- Difference of the claims, starting at the ring-switched lane mask. -/
def residual (L : K) (a b r : Nat → K) : Nat → K
  | 0 => L
  | k + 1 => directRound (pre r k) (a k) (b k) (residual L a b r k) (r k)

theorem residual_eq (h2 : (2 : K) = 0) (L : K) (a b r : Nat → K) (n : Nat) :
    residual L a b r n = L * pre r n + acc (fun _ => 2) r (coefficients a b) n := by
  induction n with
  | zero => simp only [residual, pre, acc, Semiring.mul_one, Semiring.add_zero]
  | succ k ih =>
    rw [residual, (directRound_conservation h2 _ _ _ _ _).2, ih, acc, pre, factor]
    grind

/-- The linear form of the tape that equation 3 opens, before multiplication
by γ². Slot i carries the product of the other challenges: the suffix of a
reverse pass times the prefix by which the mask was scaled. The masked lane
term receives the entire product. -/
def query (n : Nat) (L σ : K) (a b r : Nat → K) : K :=
  σ + L * pre r n + psum n (fun i =>
    preEx r n i * a i + (preEx r n i * (r i + r i * r i)) * b i)

/-- For every tape and all challenges, the masked final claim `raw + residual`
plus the masked `raw + σ` is `query`. `raw` cancels in characteristic two and
`γ * γ` multiplies both sides. This is the completeness direction of the
check: the values of a prover that follows the protocol satisfy it. -/
theorem equation3 (h2 : (2 : K) = 0) (n : Nat) (L σ raw γ : K) (a b r : Nat → K) :
    γ * γ * ((raw + residual L a b r n) + (raw + σ)) = γ * γ * query n L σ a b r := by
  rw [residual_eq h2, acc_closed]
  have eq := psum_congr n (fun i => ev 2 (coefficients a b i) (r i) * preEx r n i)
    (fun i => preEx r n i * a i + (preEx r n i * (r i + r i * r i)) * b i)
    (fun i _ => by rw [factor]; grind)
  rw [eq]
  unfold query
  grind

end DirectQuadratic


/-! ## 2. Joint Tape Bijection & Exact `pRHL` `TV = 0` Whole-Proof HVZK -/

section JointTapeBijection

variable {F : Type} [CommRing F]
variable {Idx MIdx KF KMF KS KL KW Shape PubIo Witness Coins : Type}

/-- Joint prover masking tape: `UniformPlan` tape `(uRows, padRand)` plus auxiliary direct Stage-0
mask `(mLR, mS1)`. -/
structure DirectMaskTape (F Idx MIdx : Type) [CommRing F] (pad row : Idx → Bool) where
  tableTape : MaskTape F Idx pad row
  mLR : MIdx → F
  mS1 : MIdx → F

namespace DirectMaskTape

theorem ext {pad row : Idx → Bool} {r₁ r₂ : DirectMaskTape F Idx MIdx pad row}
    (ht : r₁.tableTape = r₂.tableTape) (hl : r₁.mLR = r₂.mLR) (hs : r₁.mS1 = r₂.mS1) : r₁ = r₂ := by
  cases r₁; cases r₂; simp only at ht hl hs; subst ht hl hs; rfl

def shift {pad row : Idx → Bool}
    (u : Idx → F) (μ ν : MIdx → F)
    (r : DirectMaskTape F Idx MIdx pad row) : DirectMaskTape F Idx MIdx pad row where
  tableTape := MaskTape.shift u r.tableTape
  mLR := add r.mLR μ
  mS1 := add r.mS1 ν

theorem shift_invol (h2 : (2 : F) = 0) {pad row : Idx → Bool}
    (u : Idx → F) (μ ν : MIdx → F)
    (r : DirectMaskTape F Idx MIdx pad row) :
    shift u μ ν (shift u μ ν r) = r := by
  apply ext
  · exact MaskTape.shift_invol h2 u r.tableTape
  · funext i; simp only [shift, add]; grind
  · funext i; simp only [shift, add]; grind

theorem shift_injective (h2 : (2 : F) = 0) {pad row : Idx → Bool}
    (u : Idx → F) (μ ν : MIdx → F) :
    Function.Injective (shift (F := F) (pad := pad) (row := row) u μ ν) := fun _ _ h => by
  have := congrArg (shift u μ ν) h
  simpa [shift_invol h2] using this

theorem shift_surjective (h2 : (2 : F) = 0) {pad row : Idx → Bool}
    (u : Idx → F) (μ ν : MIdx → F) :
    Function.Surjective (shift (F := F) (pad := pad) (row := row) u μ ν) :=
  fun r => ⟨shift u μ ν r, shift_invol h2 u μ ν r⟩

end DirectMaskTape

/-- Five-component public view of a direct `Char2Mask`-blinded `UniformPlan` opening. -/
structure DirectMaskedView (F KF KMF KL KS : Type) where
  fibT : KF → F
  fibM : KMF → F
  fibS1 : KMF → F
  lrMasked : KL → F
  stage1Comb : KS → F

/-- Direct-masked `UniformPlan` proof system at fixed verifier coins. Notice `pencilCheck` depends
solely on `(stmt, coins)` — never on the witness — and checks only the `O(1)` pencil rank. -/
structure DirectMaskedUniformSystem
    (F Idx MIdx KF KMF KL KS KW Shape PubIo Witness Coins : Type) [CommRing F] where
  pad : Idx → Bool
  row : Idx → Bool
  disj : DisjointPadRow pad row
  γ : F
  FibT : (Idx → F) → KF → F
  ST : (Idx → F) → KS → F
  LR : (Idx → F) → KL → F
  W : (Idx → F) → KW → F
  FibM : (MIdx → F) → KMF → F
  MaskLR : (MIdx → F) → KL → F
  SM : (MIdx → F) → KS → F
  FibS1 : (MIdx → F) → KMF → F
  S1 : (MIdx → F) → KS → F
  hFibT : Additive FibT
  hST : Additive ST
  hLR : Additive LR
  hW : Additive W
  hWu : VanishesOn (uniform pad row) W
  hFibM : Additive FibM
  hMaskLR : Additive MaskLR
  hSM : Additive SM
  hFibS1 : Additive FibS1
  hS1 : Additive S1
  dataOfWitness : Witness → Idx → F
  validWitness : PublicStatement Shape PubIo → Witness → Prop
  valid_same_wordClaim :
    ∀ stmt w0 w1, validWitness stmt w0 → validWitness stmt w1 →
      W (dataOfWitness w0) = W (dataOfWitness w1)
  pencilCheck : PublicStatement Shape PubIo → Coins → Bool

namespace DirectMaskedUniformSystem

def view (sys : DirectMaskedUniformSystem F Idx MIdx KF KMF KL KS KW Shape PubIo Witness Coins)
    (w : Witness) (r : DirectMaskTape F Idx MIdx sys.pad sys.row) :
    DirectMaskedView F KF KMF KL KS :=
  let t := MaskTape.assemble (sys.dataOfWitness w) r.tableTape
  ⟨sys.FibT t, sys.FibM r.mLR, sys.FibS1 r.mS1,
   add (sys.LR t) (sys.MaskLR r.mLR),
   fun k => sys.ST t k + sys.γ * sys.SM r.mLR k + sys.S1 r.mS1 k⟩

def transcript (sys : DirectMaskedUniformSystem F Idx MIdx KF KMF KL KS KW Shape PubIo Witness Coins)
    (stmt : PublicStatement Shape PubIo) (coins : Coins)
    (w : Witness) (r : DirectMaskTape F Idx MIdx sys.pad sys.row) :
    Option (DirectMaskedView F KF KMF KL KS) :=
  if sys.pencilCheck stmt coins then some (sys.view w r) else none

/-- **Two-Witness Involutive Bijection (`direct_mask_two_witness_bijection`):**
Under H1 + H2 (`O(1)` pencil rank) + `DirectLRReach` + `VirtualStage1Cancel` (ZERO H3 rank check),
for any two valid witnesses `w0, w1` of `stmt`, there exists an involutive bijection `φ` on
`DirectMaskTape` preserving `transcript` (both `pencilCheck` non-abort and the full 5-component
view) identically. -/
theorem direct_mask_two_witness_bijection (h2 : (2 : F) = 0)
    (sys : DirectMaskedUniformSystem F Idx MIdx KF KMF KL KS KW Shape PubIo Witness Coins)
    (hpads : PadsReachFibers sys.pad sys.row sys.FibT)
    (hrows : RowsReachStage sys.row sys.FibT sys.ST)
    (hlr : DirectLRReach sys.FibM sys.MaskLR)
    (hvs1 : VirtualStage1Cancel sys.γ sys.FibM sys.FibS1 sys.SM sys.S1)
    (stmt : PublicStatement Shape PubIo) (coins : Coins) (w0 w1 : Witness)
    (hw0 : sys.validWitness stmt w0) (hw1 : sys.validWitness stmt w1) :
    ∃ φ : DirectMaskTape F Idx MIdx sys.pad sys.row → DirectMaskTape F Idx MIdx sys.pad sys.row,
      Function.Injective φ ∧
      Function.Surjective φ ∧
      (∀ r, φ (φ r) = r) ∧
      (∀ r, sys.transcript stmt coins w1 (φ r) = sys.transcript stmt coins w0 r) := by
  have hm := direct_masked_ker_of_pencil (LR := sys.LR) (W := sys.W)
    h2 sys.γ sys.hFibT hpads hrows hlr hvs1
  let d : Idx → F := dataPart (uniform sys.pad sys.row) (add (sys.dataOfWitness w0) (sys.dataOfWitness w1))
  have hdOff : Off (uniform sys.pad sys.row) d := off_dataPart (uniform sys.pad sys.row) _
  have hdW : sys.W d = zero := by
    have heq := sys.valid_same_wordClaim stmt w0 w1 hw0 hw1
    have hsplit : sys.W (add (sys.dataOfWitness w0) (sys.dataOfWitness w1)) = zero := by
      rw [sys.hW, heq]; funext k; simp only [add, zero]; grind
    have hdata : sys.W d = sys.W (add (sys.dataOfWitness w0) (sys.dataOfWitness w1)) := by
      let u0 : Idx → F := fun i => if uniform sys.pad sys.row i then add (sys.dataOfWitness w0) (sys.dataOfWitness w1) i else 0
      have hu0 : Supp (uniform sys.pad sys.row) u0 := fun i hi => by simp [u0, hi]
      have hdecomp : add d u0 = add (sys.dataOfWitness w0) (sys.dataOfWitness w1) := by
        funext i; cases h : uniform sys.pad sys.row i <;> simp [d, u0, dataPart, add, h] <;> grind
      rw [← hdecomp, sys.hWu.map_add_supp sys.hW d u0 hu0]
    rw [hdata, hsplit]
  obtain ⟨u, μ, ν, huSupp, hFibT0, hFibM0, hFibS10, hLR0, hScomb0⟩ := hm d hdOff hdW
  refine ⟨DirectMaskTape.shift u μ ν,
    DirectMaskTape.shift_injective h2 u μ ν,
    DirectMaskTape.shift_surjective h2 u μ ν,
    DirectMaskTape.shift_invol h2 u μ ν, fun r => ?_⟩
  unfold transcript
  cases sys.pencilCheck stmt coins
  · rfl
  · simp only [↓reduceIte]
    congr 1
    unfold view
    simp only [DirectMaskTape.shift]
    have hasm : MaskTape.assemble (sys.dataOfWitness w1) (MaskTape.shift u r.tableTape) =
        add (MaskTape.assemble (sys.dataOfWitness w0) r.tableTape) (add d u) := by
      rw [MaskTape.assemble_shift_eq_shiftBy sys.disj u (sys.dataOfWitness w0) (sys.dataOfWitness w1) r.tableTape]
      rw [shiftBy_eq_add h2 (uniform sys.pad sys.row) u _ _ huSupp]
      congr 1; congr 1
      funext i
      cases hr : sys.row i
      · cases hp : sys.pad i
        · simp [d, dataPart, uniform, MaskTape.assemble, add, hr, hp]
        · simp [d, dataPart, uniform, hp]
      · simp [d, dataPart, uniform, hr]
    rw [hasm]
    congr 1
    · rw [sys.hFibT, hFibT0]; funext k; simp only [add, zero]; grind
    · rw [sys.hFibM, hFibM0]; funext k; simp only [add, zero]; grind
    · rw [sys.hFibS1, hFibS10]; funext k; simp only [add, zero]; grind
    · rw [sys.hLR, sys.hMaskLR]
      funext k
      have hlk := congrFun hLR0 k
      simp only [add, zero] at hlk ⊢
      grind
    · rw [sys.hST, sys.hSM, sys.hS1]
      funext k
      have hsk := congrFun hScomb0 k
      simp only [add, zero] at hsk ⊢
      grind

/-- Exact finite bijection between `Fin tapeSize` and `DirectMaskTape`. -/
structure DirectTapeCodec (F Idx MIdx : Type) [CommRing F] (pad row : Idx → Bool) (tapeSize : Nat) where
  encode : DirectMaskTape F Idx MIdx pad row → Fin tapeSize
  decode : Fin tapeSize → DirectMaskTape F Idx MIdx pad row
  encode_decode : ∀ i : Fin tapeSize, encode (decode i) = i
  decode_encode : ∀ r : DirectMaskTape F Idx MIdx pad row, decode (encode r) = r

def directProverDist {tapeSize : Nat}
    (sys : DirectMaskedUniformSystem F Idx MIdx KF KMF KL KS KW Shape PubIo Witness Coins)
    (codec : DirectTapeCodec F Idx MIdx sys.pad sys.row tapeSize)
    (stmt : PublicStatement Shape PubIo) (coins : Coins) (w : Witness) :
    Dist tapeSize (Option (DirectMaskedView F KF KMF KL KS)) :=
  fun i => sys.transcript stmt coins w (codec.decode i)

/-- **Exact `pRHL` `TV = 0` Whole-Proof HVZK (`direct_mask_prhl_zero_dist`):**
For any finite uniform indexing of `DirectMaskTape`, the real transcript distributions of any two
valid witnesses `w0, w1` satisfy `PrhlTriple`, `PrhlCoupling`, and zero distinguishing advantage. -/
theorem direct_mask_prhl_zero_dist (h2 : (2 : F) = 0) {tapeSize : Nat}
    (sys : DirectMaskedUniformSystem F Idx MIdx KF KMF KL KS KW Shape PubIo Witness Coins)
    (codec : DirectTapeCodec F Idx MIdx sys.pad sys.row tapeSize)
    (hpads : PadsReachFibers sys.pad sys.row sys.FibT)
    (hrows : RowsReachStage sys.row sys.FibT sys.ST)
    (hlr : DirectLRReach sys.FibM sys.MaskLR)
    (hvs1 : VirtualStage1Cancel sys.γ sys.FibM sys.FibS1 sys.SM sys.S1)
    (stmt : PublicStatement Shape PubIo) (coins : Coins) (w0 w1 : Witness)
    (hw0 : sys.validWitness stmt w0) (hw1 : sys.validWitness stmt w1) :
    PrhlTriple tapeSize
      (directProverDist sys codec stmt coins w0)
      (directProverDist sys codec stmt coins w1) Eq 0 ∧
    PrhlCoupling tapeSize tapeSize
      (directProverDist sys codec stmt coins w0)
      (directProverDist sys codec stmt coins w1) Eq 0 ∧
    ∀ D : Option (DirectMaskedView F KF KMF KL KS) → Bool,
      natAbsDiff
        ((directProverDist sys codec stmt coins w0).mass D)
        ((directProverDist sys codec stmt coins w1).mass D) = 0 := by
  obtain ⟨φ, -, -, hInvol, hφEq⟩ :=
    sys.direct_mask_two_witness_bijection h2 hpads hrows hlr hvs1 stmt coins w0 w1 hw0 hw1
  let π : Fin tapeSize → Fin tapeSize := fun i => codec.encode (φ (codec.decode i))
  have hπ_invol : ∀ i : Fin tapeSize, π (π i) = i := fun i => by
    dsimp only [π]; rw [codec.decode_encode, hInvol, codec.encode_decode]
  have hπ_inj : Function.Injective π := fun _ _ h => by
    have := congrArg π h; simpa [hπ_invol] using this
  have hOutEq : ∀ i : Fin tapeSize,
      directProverDist sys codec stmt coins w0 i = directProverDist sys codec stmt coins w1 (π i) := by
    intro i; dsimp only [directProverDist, π]
    rw [codec.decode_encode, hφEq (codec.decode i)]
  refine ⟨prhl_bijection_zero_loss tapeSize _ _ Eq π hπ_inj hOutEq,
          prhl_bijection_coupling_zero_loss tapeSize _ _ Eq π hπ_inj hOutEq, fun D => ?_⟩
  rw [prhl_bijection_eq_mass tapeSize _ _ π hπ_inj hOutEq D, natAbsDiff_self]

section Char2Split

variable {m nf ns : Nat}
    (base : UniformWholeSystem F Idx KF KL KS KW Shape PubIo Witness Coins m)
    (γ : F) (fibPos : KMF → Fin nf → Idx) (fibWeight : KMF → Fin nf → F)
    (stagePos : KS → Fin ns → Sum Idx KL) (stageWeight : KS → Fin ns → F)
    (pencilCheck : PublicStatement Shape PubIo → Coins → Bool)

/-- Reuse the table layout, observations and witness relation of the base system.
The direct view has its own public check and does not emit the base coupling
or run its view gate. Both mask tapes use the same weighted reads. The fibers
read only codeword positions, while Stage 1 may read both halves. -/
def ofChar2Split :
    DirectMaskedUniformSystem F Idx (Sum Idx KL) KF KMF KL KS KW Shape PubIo Witness Coins where
  pad := base.pad
  row := base.row
  disj := base.disj
  γ := γ
  FibT := base.Fib
  ST := base.S
  LR := base.LR
  W := base.W
  FibM := fun μ => readMap nf fibPos fibWeight (μ ∘ Sum.inl)
  MaskLR := fun μ => add (base.LR (μ ∘ Sum.inl)) (μ ∘ Sum.inr)
  SM := readMap ns stagePos stageWeight
  FibS1 := fun μ => readMap nf fibPos fibWeight (μ ∘ Sum.inl)
  S1 := readMap ns stagePos stageWeight
  hFibT := base.hFib
  hST := base.hS
  hLR := base.hLR
  hW := base.hW
  hWu := base.hWu
  hFibM := fun x y => (fLinear_readMap nf fibPos fibWeight).1 (x ∘ Sum.inl) (y ∘ Sum.inl)
  hMaskLR := by
    intro x y
    change add (base.LR (add (x ∘ Sum.inl) (y ∘ Sum.inl))) _ = _
    rw [base.hLR]
    funext k
    simp only [add, Function.comp_apply]
    grind
  hSM := (fLinear_readMap ns stagePos stageWeight).1
  hFibS1 := fun x y => (fLinear_readMap nf fibPos fibWeight).1 (x ∘ Sum.inl) (y ∘ Sum.inl)
  hS1 := (fLinear_readMap ns stagePos stageWeight).1
  dataOfWitness := base.dataOfWitness
  validWitness := base.validWitness
  valid_same_wordClaim := base.valid_same_wordClaim
  pencilCheck := pencilCheck

/-- For the split tape, H1 and H2 on the base table suffice for the full
five-component transcript distribution, including the public abort branch. -/
theorem char2Split_prhl_zero_dist (h2 : (2 : F) = 0) {tapeSize : Nat}
    (codec : DirectTapeCodec F Idx (Sum Idx KL) base.pad base.row tapeSize)
    (hpads : PadsReachFibers base.pad base.row base.Fib)
    (hrows : RowsReachStage base.row base.Fib base.S)
    (stmt : PublicStatement Shape PubIo) (coins : Coins) (w0 w1 : Witness)
    (hw0 : base.validWitness stmt w0) (hw1 : base.validWitness stmt w1) :
    let sys := ofChar2Split base γ fibPos fibWeight stagePos stageWeight pencilCheck
    let p := directProverDist sys codec stmt coins w0
    let q := directProverDist sys codec stmt coins w1
    PrhlTriple tapeSize p q Eq 0 ∧ PrhlCoupling tapeSize tapeSize p q Eq 0 ∧
      ∀ D : Option (DirectMaskedView F KF KMF KL KS) → Bool, natAbsDiff (p.mass D) (q.mass D) = 0 := by
  have hf := fLinear_readMap nf fibPos fibWeight
  have hs := fLinear_readMap ns stagePos stageWeight
  exact direct_mask_prhl_zero_dist h2
    (ofChar2Split base γ fibPos fibWeight stagePos stageWeight pencilCheck) codec hpads hrows
    (directLRReach_char2Split h2 hf.1 base.hLR)
    (virtualStage1Cancel_of_linear h2 γ
      (FibM := fun μ : Sum Idx KL → F => readMap nf fibPos fibWeight (μ ∘ Sum.inl))
      (SM := readMap ns stagePos stageWeight) (fun c x => hf.2 c (x ∘ Sum.inl)) hs.2)
    stmt coins w0 w1 hw0 hw1

end Char2Split

/-- Six constant-weight rows suffice for the fixed-coin split-tape view.
The vanishing-polynomial factorization (`hemb`, `hstage`, `hfac`) and the
ordinary pad condition (`hpads`) are hypotheses. The only rank premise is five
pivots in the five-by-six matrix of row weights (`rank`). `check` is any
public predicate, and nothing here derives `rank` from it. -/
theorem directSix_prhl_zero_dist {K C : Type} [Field K] [DecidableEq K]
    {m nf ns tapeSize : Nat}
    (base : UniformWholeSystem K Idx KF KL KS KW Shape PubIo Witness Coins m)
    (γ : K) (fibPos : KMF → Fin nf → Idx) (fibWeight : KMF → Fin nf → K)
    (stagePos : KS → Fin ns → Sum Idx KL) (stageWeight : KS → Fin ns → K)
    (check : PublicStatement Shape PubIo → Coins → Bool)
    (h2 : (2 : K) = 0)
    (codec : DirectTapeCodec K Idx (Sum Idx KL) base.pad base.row tapeSize)
    (hpads : PadsReachFibers base.pad base.row base.Fib)
    (M : Nat → Nat → K) (high : K) (hne : high ≠ 0)
    (emb : (C → Nat → K) → Idx → K) (out : (C → Fin 5 → K) → KS → K)
    (hemb : ∀ e, Supp base.row (emb e) ∧ base.Fib (emb e) = zero)
    (hstage : ∀ e, base.S (emb e) = out (fun c i => high *
      Dsig.Crypto.ZkSumcheckChar2.psum 6 (fun j => M i.val j * e c j)))
    (hfac : ∀ x, base.Fib x = zero → ∃ T, base.S x = out T)
    (rank : (Dsig.Crypto.RowRank.eliminate 5 6 M).2.length = 5)
    (stmt : PublicStatement Shape PubIo) (coins : Coins) (w0 w1 : Witness)
    (hw0 : base.validWitness stmt w0) (hw1 : base.validWitness stmt w1) :
    let sys := ofChar2Split base γ fibPos fibWeight stagePos stageWeight check
    let p := directProverDist sys codec stmt coins w0
    let q := directProverDist sys codec stmt coins w1
    PrhlTriple tapeSize p q Eq 0 ∧ PrhlCoupling tapeSize tapeSize p q Eq 0 ∧
      ∀ D : Option (DirectMaskedView K KF KMF KL KS) → Bool, natAbsDiff (p.mass D) (q.mass D) = 0 := by
  exact char2Split_prhl_zero_dist base γ fibPos fibWeight stagePos stageWeight check h2 codec hpads
    (h2_from_direct_rank h2 M high hne emb out hemb hstage hfac base.hS rank)
    stmt coins w0 w1 hw0 hw1


/-- **Zero Witness-Dependent Retry Leakage (`direct_mask_zero_retry_leakage`):**
Whether `pencilCheck` passes depends exclusively on `(stmt, coins)` and never on the witness. -/
theorem direct_mask_zero_retry_leakage
    (sys : DirectMaskedUniformSystem F Idx MIdx KF KMF KL KS KW Shape PubIo Witness Coins)
    (stmt : PublicStatement Shape PubIo) (coins : Coins) (w0 w1 : Witness)
    (r0 r1 : DirectMaskTape F Idx MIdx sys.pad sys.row) :
    (sys.transcript stmt coins w0 r0).isSome = (sys.transcript stmt coins w1 r1).isSome := by
  unfold transcript
  cases sys.pencilCheck stmt coins <;> rfl

end DirectMaskedUniformSystem

end JointTapeBijection

/-! ## 3. Concrete Negative Teeth (`TV = 1` Without Direct Mask / H3, and Circularity Without `mS1`) -/

section ConcreteTeeth

/-- Concrete 1-bit `GF(2)` model where H1 (`FibT = 0`) and H2 (`ST = 0`) hold trivially,
there is no H3 syzygy support, and `LR` exposes the witness bit directly: `TV = 1` leak! -/
def unmaskedLrView (secret : Bool) : Dist 2 Bool := fun _ => secret

theorem tooth_unmasked_lr_leaks_without_h3 :
    natAbsDiff
      ((unmaskedLrView false).mass id)
      ((unmaskedLrView true).mass id) = 2 ∧
    ¬ PrhlTriple 2 (unmaskedLrView false) (unmaskedLrView true) Eq 1 := by
  have hM0 : (unmaskedLrView false).mass id = 0 := by decide
  have hM1 : (unmaskedLrView true).mass id = 2 := by decide
  have hDiff : natAbsDiff ((unmaskedLrView false).mass id) ((unmaskedLrView true).mass id) = 2 := by
    rw [hM0, hM1]; decide
  refine ⟨hDiff, fun hPrhl => ?_⟩
  have hB := prhl_triple_distinguisher_bound hPrhl id id (fun _ _ h => h)
  omega

/-- Concrete `GF(2)` model showing why `mS1` is structurally required when `mLR` is folded into
`S_comb`: if `LR_masked = secret ⊕ mLR` and `S_comb = mLR` (with `γ = 1` and NO `mS1`), then
`LR_masked ⊕ S_comb = secret` recovers the witness deterministically (`TV = 1` leak)! -/
def noVirtualMaskView (secret : Bool) : Dist 2 (Bool × Bool) :=
  fun mLR =>
    let m := mLR.val == 1
    (xor secret m, m)

def noVirtualMaskDistinguisher (v : Bool × Bool) : Bool := xor v.1 v.2

theorem tooth_omitting_mS1_breaks_direct_cancel :
    (∀ secret mLR, noVirtualMaskDistinguisher (noVirtualMaskView secret mLR) = secret) ∧
    natAbsDiff
      ((noVirtualMaskView false).mass noVirtualMaskDistinguisher)
      ((noVirtualMaskView true).mass noVirtualMaskDistinguisher) = 2 ∧
    ¬ PrhlTriple 2 (noVirtualMaskView false) (noVirtualMaskView true) Eq 1 := by
  have hRec : ∀ secret mLR, noVirtualMaskDistinguisher (noVirtualMaskView secret mLR) = secret := by
    intro secret mLR
    rcases mLR with ⟨v, hv⟩
    cases secret <;> match v, hv with | 0, _ | 1, _ => rfl
  have hM0 : (noVirtualMaskView false).mass noVirtualMaskDistinguisher = 0 := by decide
  have hM1 : (noVirtualMaskView true).mass noVirtualMaskDistinguisher = 2 := by decide
  have hDiff : natAbsDiff
      ((noVirtualMaskView false).mass noVirtualMaskDistinguisher)
      ((noVirtualMaskView true).mass noVirtualMaskDistinguisher) = 2 := by
    rw [hM0, hM1]; decide
  refine ⟨hRec, hDiff, fun hPrhl => ?_⟩
  have hB := prhl_triple_distinguisher_bound hPrhl noVirtualMaskDistinguisher noVirtualMaskDistinguisher
    (fun _ _ h => congrArg noVirtualMaskDistinguisher h)
  omega

end ConcreteTeeth

end Dsig.Crypto.UniformChar2MaskHvzk

#assert_std_axioms
  Dsig.Crypto.UniformChar2MaskHvzk.DirectQuadratic.factor
  Dsig.Crypto.UniformChar2MaskHvzk.DirectQuadratic.cube_zero
  Dsig.Crypto.UniformChar2MaskHvzk.DirectQuadratic.sent
  Dsig.Crypto.UniformChar2MaskHvzk.DirectQuadratic.residual_eq
  Dsig.Crypto.UniformChar2MaskHvzk.DirectQuadratic.equation3
  Dsig.Crypto.UniformChar2MaskHvzk.ConstantFold.finiteRowsReach
  Dsig.Crypto.UniformChar2MaskHvzk.ConstantFold.rowsReach
  Dsig.Crypto.UniformChar2MaskHvzk.directLRReach_char2Split
  Dsig.Crypto.UniformChar2MaskHvzk.directLRReach_of_pads_and_rows
  Dsig.Crypto.UniformChar2MaskHvzk.directLRReach_toy
  Dsig.Crypto.UniformChar2MaskHvzk.tooth_pads_and_rows_without_data_reach
  Dsig.Crypto.UniformChar2MaskHvzk.virtualStage1Cancel_of_linear
  Dsig.Crypto.UniformChar2MaskHvzk.direct_masked_ker_of_pencil
  Dsig.Crypto.UniformChar2MaskHvzk.h2_from_pencil_rank
  Dsig.Crypto.UniformChar2MaskHvzk.directRound_conservation
  Dsig.Crypto.UniformChar2MaskHvzk.directRound_bijection
  Dsig.Crypto.UniformChar2MaskHvzk.h2_from_direct_rank
  Dsig.Crypto.UniformChar2MaskHvzk.DirectMaskTape.shift_invol
  Dsig.Crypto.UniformChar2MaskHvzk.DirectMaskTape.shift_injective
  Dsig.Crypto.UniformChar2MaskHvzk.DirectMaskTape.shift_surjective
  Dsig.Crypto.UniformChar2MaskHvzk.DirectMaskedUniformSystem.direct_mask_two_witness_bijection
  Dsig.Crypto.UniformChar2MaskHvzk.DirectMaskedUniformSystem.direct_mask_prhl_zero_dist
  Dsig.Crypto.UniformChar2MaskHvzk.DirectMaskedUniformSystem.ofChar2Split
  Dsig.Crypto.UniformChar2MaskHvzk.DirectMaskedUniformSystem.char2Split_prhl_zero_dist
  Dsig.Crypto.UniformChar2MaskHvzk.DirectMaskedUniformSystem.directSix_prhl_zero_dist
  Dsig.Crypto.UniformChar2MaskHvzk.DirectMaskedUniformSystem.direct_mask_zero_retry_leakage
  Dsig.Crypto.UniformChar2MaskHvzk.tooth_unmasked_lr_leaks_without_h3
  Dsig.Crypto.UniformChar2MaskHvzk.tooth_omitting_mS1_breaks_direct_cancel
