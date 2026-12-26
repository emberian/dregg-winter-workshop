import Dsig.Tactics.StdAxioms
import Dsig.Prelude.CountingGame
import Dsig.Prelude.ProbabilisticRelationalHoare
import Dsig.Crypto.OpeningMask
import Dsig.BinField.GF2_64
import Dsig.ConcreteSecurity.HidingRows
import Dsig.ConcreteSecurity.EverydayRows
import Dsig.ConcreteSecurity.CommonRows
import Dsig.ConcreteSecurity.SemTurnPlan
import Dsig.ConcreteSecurity.ShapedRows

/-!
# `Dsig.Crypto.UniformZkWholeProofHvzk` — Whole-Proof `UniformPlan` (`ZKU1`) `pRHL` Two-Witness HVZK & `pad_null < 5` Coupling Leak Tooth

Composes `Dsig.Prelude.ProbabilisticRelationalHoare` (`pRHL` bijection coupling over finite uniform
masking tapes) with `Dsig.Crypto.OpeningMask` (`ker W` rank & characteristic-2 affine shift
equivalence) to mechanize whole-proof statistical honest-verifier zero-knowledge for `UniformPlan`
(`crates/dsig-binfield/src/pcs_uniform.rs`, `crates/dsig-slab/src/zk.rs`).

The proof system here is a `UniformWholeSystem`: any additive maps for the opened fibers, the claim
coupling and the sum-checks, any Boolean tests, with the rank conditions H1 to H4 as hypotheses. No
theorem here or elsewhere says that the messages of the prover that runs are such a system's, or that
H1 to H3 hold of its layout: the prover checks the ranks at run time
(`UniformPlan::general_position`), and only H4's count is proved of the shipped rows (item 3). So
"whole proof" is the whole of this model's view.

1. **Joint Whole-Proof View & `pad_null ≥ 5` Coupling Masking (`WholeUniformView`,
   `pad_null_lifts_to_opening_kernel`, `padKernelReachesCoupling_of_rightInv`,
   `whole_masked_ker_of_four`):**
   Models `(openedStage0Pads, claimCouplingExt5, sumcheckRoundPolys, foldChallengeFibers)` and
   composes `OpeningMask.maskedKer_of_three` (H1 + H2 + `ker W`-H3) with H4 (`padNullDim ≥ 5`
   lifted pad-kernel shifts spanning all 5 `GF(2^64)` limbs of `BinExt = GF(2^64)^5`).
2. **Involutive Affine Bijection & Zero Retry Leakage (`uniform_whole_proof_two_witness_bijection`,
   `uniform_whole_proof_prhl_zero_dist`, `uniform_whole_proof_zero_retry_leakage`):**
   Constructs an involutive affine bijection `φ_{w0, w1}` on `(u_rows, pad_randomness)` preserving
   both `nonAbort` (zero witness-dependent retry/timing leakage) and `WholeUniformView` identically,
   yielding exact `0` `pRHL` total-variation distance.
3. **`pad_null ≥ 5` at every row a hiding plan may take (`shippedHidingRows_pad_null_ge_five`)**, read
   from the tables that the Rust plans are written from.
4. **General Rank-Nullity Obstruction & Cryptanalytic Negative Tooth
   (`exists_nonzero_left_kernel`, `pad_map_not_surjective_of_pad_null_lt_five`,
   `pad_null_lt_five_witness_leak_functional`, `tooth_pad_null_lt_five_leaks_claim_coupling`,
   `tooth_pad_null_lt_five_prhl_maximal_dist`):**
   Proves over any `LawfulField F` that `2^pad_bits - queries < 5` on a 1-data-row layout yields a
   nonzero pad-invariant functional `L` refuting surjectivity onto `F^5` on `ker(Q_mat)` and
   distinguishing explicit valid witnesses `w0 ≠ w1` over `GF2_64` (and `TV = 1` over `GF(2)`).
-/

namespace Dsig.Crypto.UniformZkWholeProofHvzk

set_option autoImplicit false

open Dsig.Prelude.CountingGame
open Dsig.Prelude.ProbabilisticRelationalHoare
open Dsig.Crypto.OpeningMask

/-! ## 1. Joint Whole-Proof View & 4-Step `ker W` Masking (`pad_null ≥ 5`) -/

section WholeViewAlgebra

open Lean.Grind

variable {F : Type} [CommRing F]

/-- Finite sum `∑_{k < n} f k` in a commutative ring `F`. -/
def rsum : (n : Nat) → (Fin n → F) → F
  | 0, _ => 0
  | n + 1, f => rsum n (fun i => f i.castSucc) + f (Fin.last n)

theorem rsum_congr {n : Nat} {f g : Fin n → F} (h : ∀ i, f i = g i) : rsum n f = rsum n g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [rsum, ih (fun i => h i.castSucc), h (Fin.last n)]

theorem rsum_zero (n : Nat) : rsum n (fun _ => (0 : F)) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [rsum, ih]; grind

theorem rsum_add (n : Nat) (f g : Fin n → F) :
    rsum n (fun i => f i + g i) = rsum n f + rsum n g := by
  induction n with
  | zero => simp only [rsum]; grind
  | succ n ih => simp only [rsum, ih (fun i => f i.castSucc) (fun i => g i.castSucc)]; grind

theorem rsum_mul_right (n : Nat) (c : F) (f : Fin n → F) :
    rsum n (fun i => f i * c) = rsum n f * c := by
  induction n with
  | zero => simp only [rsum]; grind
  | succ n ih => simp only [rsum, ih (fun i => f i.castSucc)]; grind

theorem rsum_comm (m n : Nat) (f : Fin m → Fin n → F) :
    rsum m (fun i => rsum n (fun j => f i j)) = rsum n (fun j => rsum m (fun i => f i j)) := by
  induction m with
  | zero => simp only [rsum]; exact (rsum_zero n).symm
  | succ m ih => simp only [rsum]; rw [ih (fun i j => f i.castSucc j), ← rsum_add]

theorem rsum_single {n : Nat} (k : Fin n) (x : F) :
    rsum n (fun i => if i = k then x else 0) = x := by
  induction n with
  | zero => exact nomatch k
  | succ m ih =>
    simp only [rsum]
    by_cases hk : k = Fin.last m
    · subst hk
      have hhead : rsum m (fun i : Fin m => if i.castSucc = Fin.last m then x else (0 : F)) = 0 := by
        rw [rsum_congr (g := fun _ => (0 : F)), rsum_zero]
        intro i
        have hne : i.castSucc ≠ Fin.last m := by
          intro h; have hv := congrArg Fin.val h; dsimp [Fin.last] at hv; have := i.isLt; omega
        simp [hne]
      simp [hhead]; grind
    · have hlt : k.val < m := by
        have := k.isLt
        by_cases h : k.val < m
        · exact h
        · exfalso; apply hk; exact Fin.ext (by dsimp [Fin.last]; omega)
      let k₀ : Fin m := ⟨k.val, hlt⟩
      have hk_eq : k₀.castSucc = k := Fin.ext rfl
      have hlast : Fin.last m ≠ k := fun h => hk h.symm
      have hhead : rsum m (fun i : Fin m => if i.castSucc = k then x else (0 : F)) =
          rsum m (fun i : Fin m => if i = k₀ then x else (0 : F)) := by
        apply rsum_congr; intro i
        by_cases hi : i = k₀
        · rw [hi, hk_eq]; simp
        · have hne : i.castSucc ≠ k := fun hc => by
            have hv : i.castSucc.val = k.val := congrArg Fin.val hc
            exact hi (Fin.ext hv)
          simp [hi, hne]
      rw [hhead, ih k₀]; simp [hlast]; grind

/-- Pointwise scalar multiple of a table or observation over `F`. -/
def smul {I : Type} (c : F) (x : I → F) : I → F := fun i => c * x i

/-- An `F`-linear map from tables to observations (additive and homogeneous). -/
def FLinear {I K : Type} (V : (I → F) → K → F) : Prop :=
  Additive V ∧ ∀ (c : F) (x : I → F), V (smul c x) = smul c (V x)

/-- An observation that reads `m` entries of the table, at positions `pos o`, with weights `M o`:
the form of each observation map of the whole proof. An opened fiber value, a limb of the claim
coupling and a coefficient of a sum-check round polynomial are each a fixed weighted sum of
committed entries, the weights being functions of the verifier's coins and the layout. -/
def readMap {I K : Type} (m : Nat) (pos : K → Fin m → I) (M : K → Fin m → F) :
    (I → F) → K → F :=
  fun t o => rsum m (fun k => M o k * t (pos o k))

/-- **A weighted read is `F`-linear**: every observation map of this form is linear by
construction. -/
theorem fLinear_readMap {I K : Type} (m : Nat) (pos : K → Fin m → I) (M : K → Fin m → F) :
    FLinear (readMap m pos M) := by
  refine ⟨fun a b => ?_, fun c x => ?_⟩
  · funext o
    simp only [readMap, add]
    rw [← rsum_add]
    exact rsum_congr fun k => by grind
  · funext o
    simp only [readMap, smul]
    rw [show c * rsum m (fun k => M o k * x (pos o k)) = rsum m (fun k => M o k * x (pos o k)) * c by grind,
      ← rsum_mul_right]
    exact rsum_congr fun k => by grind

/-- Finite linear combination `∑_{k < m} coeffs k • basis k` of tables. -/
def linComb {Idx : Type} (m : Nat) (coeffs : Fin m → F) (basis : Fin m → Idx → F) : Idx → F :=
  fun i => rsum m (fun k => coeffs k * basis k i)

theorem supp_linComb {Idx : Type} (p : Idx → Bool) (m : Nat)
    (coeffs : Fin m → F) (basis : Fin m → Idx → F) (hbasis : ∀ k, Supp p (basis k)) :
    Supp p (linComb m coeffs basis) := by
  intro i hi; unfold linComb
  rw [rsum_congr (g := fun _ => (0 : F)), rsum_zero]
  intro k; rw [hbasis k i hi]; grind

theorem fLinear_linComb {Idx K : Type} {V : (Idx → F) → K → F} (hV : FLinear V)
    (m : Nat) (coeffs : Fin m → F) (basis : Fin m → Idx → F) :
    V (linComb m coeffs basis) = fun o => rsum m (fun k => coeffs k * V (basis k) o) := by
  induction m with
  | zero =>
    have hz : linComb 0 coeffs basis = (zero : Idx → F) := by funext i; rfl
    rw [hz, hV.1.map_zero]; funext o; rfl
  | succ m ih =>
    have hsplit : linComb (m + 1) coeffs basis =
        add (linComb m (fun k => coeffs k.castSucc) (fun k => basis k.castSucc))
            (smul (coeffs (Fin.last m)) (basis (Fin.last m))) := by funext i; rfl
    rw [hsplit, hV.1, hV.2, ih (fun k => coeffs k.castSucc) (fun k => basis k.castSucc)]
    funext o; rfl

/-- Joint four-component whole-proof view emitted by `UniformPlan` (`ZKU1`) on non-abort:
`(openedStage0Pads, claimCouplingExt5, sumcheckRoundPolys, foldChallengeFibers)`. -/
structure WholeUniformView (F KF KL KS : Type) where
  openedStage0Pads : KF → F
  claimCouplingExt5 : Fin 5 → F
  sumcheckRoundPolys : KL → F
  foldChallengeFibers : KS → F

/-- Evaluate the four-component whole-proof view on a committed table `t : Idx → F`. -/
def wholeViewOfTable {Idx KF KL KS : Type}
    (Fib : (Idx → F) → KF → F) (Coup : (Idx → F) → Fin 5 → F)
    (LR : (Idx → F) → KL → F) (S : (Idx → F) → KS → F)
    (t : Idx → F) : WholeUniformView F KF KL KS :=
  ⟨Fib t, Coup t, LR t, S t⟩

/-- **H4 (`PadKernelReachesCoupling`):** uniform-supported shifts in `ker(Fib) ∩ ker(S) ∩ ker(LR)`
span all 5 `GF(2^64)` limbs of the `BinExt` claim-batch coupling. -/
def PadKernelReachesCoupling {Idx KF KS KL : Type} (unif : Idx → Bool)
    (Fib : (Idx → F) → KF → F) (S : (Idx → F) → KS → F) (LR : (Idx → F) → KL → F)
    (Coup : (Idx → F) → Fin 5 → F) : Prop :=
  ∀ target : Fin 5 → F,
    ∃ κ, Supp unif κ ∧ Fib κ = zero ∧ S κ = zero ∧ LR κ = zero ∧ Coup κ = target

/-- **Pad-block kernel lift (`pad_null_lifts_to_opening_kernel`):**
Every pad-supported vector `p ∈ ker(Fib|_pad)` lifts via H2 + `ker W`-H3 to a uniform-supported
shift `κ ∈ ker(Fib) ∩ ker(S) ∩ ker(LR) ∩ ker(W)`. -/
theorem pad_null_lifts_to_opening_kernel {Idx KF KS KL KW : Type}
    {pad row : Idx → Bool}
    {Fib : (Idx → F) → KF → F} {S : (Idx → F) → KS → F}
    {LR : (Idx → F) → KL → F} {W : (Idx → F) → KW → F}
    (hFib : Additive Fib) (hS : Additive S) (hW : Additive W)
    (hWu : VanishesOn (uniform pad row) W)
    (hrows : RowsReachStage row Fib S)
    (hearly : KernelReachesEarlyKer row Fib S LR W)
    (p : Idx → F) (hpSupp : Supp pad p) (hpFib : Fib p = zero) :
    ∃ κ, Supp (uniform pad row) κ ∧ Fib κ = zero ∧ S κ = zero ∧ LR κ = zero ∧ W κ = zero := by
  obtain ⟨e, heSupp, heFib, heS⟩ := hrows p hpFib
  have hpeF : Fib (add p e) = zero := by rw [hFib p e, hpFib, heFib, add_zero_zero]
  have hpW : W p = zero := hWu.of_pad p hpSupp
  have hpeW : W (add p e) = zero := by rw [hWu.of_row.map_add_supp hW p e heSupp, hpW]
  obtain ⟨z, hzSupp, hzFib, hzS, hzLR⟩ := hearly (add p e) hpeW hpeF heS
  refine ⟨add (add p e) z, ?_, ?_, ?_, hzLR, ?_⟩
  · intro i hi; simp only [uniform, Bool.or_eq_false_iff] at hi
    simp only [add, hpSupp i hi.1, heSupp i hi.2, hzSupp i hi.2]; grind
  · rw [hFib (add p e) z, hpeF, hzFib, add_zero_zero]
  · rw [hS (add p e) z, heS, hzS, add_zero_zero]
  · rw [hWu.of_row.map_add_supp hW (add p e) z hzSupp, hpeW]

/-- **Constructive Rank-5 Discharge of H4 (`padKernelReachesCoupling_of_rightInv`):**
When `padNullDim ≥ 5` lifted opening-kernel shifts `κ` have a `padNullDim × 5` right-inverse `R`
under `F`-linear `Coup` (`Coup(κ) * R = I_5`), `PadKernelReachesCoupling` holds on all of `F^5`. -/
theorem padKernelReachesCoupling_of_rightInv {Idx KF KS KL : Type}
    {unif : Idx → Bool}
    {Fib : (Idx → F) → KF → F} {S : (Idx → F) → KS → F}
    {LR : (Idx → F) → KL → F} {Coup : (Idx → F) → Fin 5 → F}
    (hFib : FLinear Fib) (hS : FLinear S) (hLR : FLinear LR) (hCoup : FLinear Coup)
    (padNullDim : Nat) (_hDim : 5 ≤ padNullDim)
    (κ : Fin padNullDim → Idx → F)
    (hκSupp : ∀ k, Supp unif (κ k)) (hκFib : ∀ k, Fib (κ k) = zero)
    (hκS : ∀ k, S (κ k) = zero) (hκLR : ∀ k, LR (κ k) = zero)
    (R : Fin padNullDim → Fin 5 → F)
    (hRightInv : ∀ l m : Fin 5,
      rsum padNullDim (fun k => Coup (κ k) l * R k m) = if l = m then 1 else 0) :
    PadKernelReachesCoupling unif Fib S LR Coup := by
  intro target
  let coeffs : Fin padNullDim → F := fun k => rsum 5 (fun m => R k m * target m)
  refine ⟨linComb padNullDim coeffs κ, supp_linComb unif padNullDim coeffs κ hκSupp, ?_, ?_, ?_, ?_⟩
  · rw [fLinear_linComb hFib]; funext o
    rw [rsum_congr (g := fun _ => (0 : F)), rsum_zero]; · rfl
    · intro k; rw [hκFib k]; simp only [zero]; grind
  · rw [fLinear_linComb hS]; funext o
    rw [rsum_congr (g := fun _ => (0 : F)), rsum_zero]; · rfl
    · intro k; rw [hκS k]; simp only [zero]; grind
  · rw [fLinear_linComb hLR]; funext o
    rw [rsum_congr (g := fun _ => (0 : F)), rsum_zero]; · rfl
    · intro k; rw [hκLR k]; simp only [zero]; grind
  · rw [fLinear_linComb hCoup]; funext l
    have h1 : rsum padNullDim (fun k => coeffs k * Coup (κ k) l) =
        rsum padNullDim (fun k => rsum 5 (fun m => (Coup (κ k) l * R k m) * target m)) := by
      apply rsum_congr; intro k; dsimp only [coeffs]; rw [← rsum_mul_right]
      apply rsum_congr; intro m; grind
    rw [h1, rsum_comm]
    have h2 : rsum 5 (fun m => rsum padNullDim (fun k => (Coup (κ k) l * R k m) * target m)) =
        rsum 5 (fun m => if m = l then target l else 0) := by
      apply rsum_congr; intro m; rw [rsum_mul_right, hRightInv l m]
      by_cases hml : m = l
      · subst hml; simp; grind
      · have hlm : l ≠ m := fun h => hml h.symm; simp [hml, hlm]; grind
    rw [h2, rsum_single l (target l)]

/-- Whole-proof `ker W` masking: every caller-data difference `d ∈ ker W` admits a uniform shift
`u` cancelling all four whole-proof observations `(Fib, Coup, LR, S)`. -/
def WholeMaskedKer {Idx KF KS KL KW : Type} (unif : Idx → Bool)
    (Fib : (Idx → F) → KF → F) (Coup : (Idx → F) → Fin 5 → F)
    (LR : (Idx → F) → KL → F) (S : (Idx → F) → KS → F)
    (W : (Idx → F) → KW → F) : Prop :=
  ∀ d, Off unif d → W d = zero →
    ∃ u, Supp unif u ∧
      Fib (add d u) = zero ∧ Coup (add d u) = zero ∧ LR (add d u) = zero ∧ S (add d u) = zero

/-- **Four-Stage Whole-Proof Masking Composition (`whole_masked_ker_of_four`):**
Composes `OpeningMask.maskedKer_of_three` (H1 + H2 + `ker W`-H3) with H4 (`PadKernelReachesCoupling`). -/
theorem whole_masked_ker_of_four (h2 : (2 : F) = 0) {Idx KF KS KL KW : Type}
    {pad row : Idx → Bool}
    {Fib : (Idx → F) → KF → F} {Coup : (Idx → F) → Fin 5 → F}
    {LR : (Idx → F) → KL → F} {S : (Idx → F) → KS → F} {W : (Idx → F) → KW → F}
    (hFib : Additive Fib) (hCoup : Additive Coup) (hLR : Additive LR) (hS : Additive S)
    (hW : Additive W) (hWu : VanishesOn (uniform pad row) W)
    (hpads : PadsReachFibers pad row Fib) (hrows : RowsReachStage row Fib S)
    (hearly : KernelReachesEarlyKer row Fib S LR W)
    (hcoup : PadKernelReachesCoupling (uniform pad row) Fib S LR Coup) :
    WholeMaskedKer (uniform pad row) Fib Coup LR S W := by
  have hm := maskedKer_of_three hFib hS hW hWu hpads hrows hearly
  intro d hd hdW
  obtain ⟨u₀, hu₀Supp, hu₀F, hu₀S, hu₀L⟩ := hm d hd hdW
  obtain ⟨κ, hκSupp, hκF, hκS, hκL, hκC⟩ := hcoup (Coup (add d u₀))
  have hsum : add d (add u₀ κ) = add (add d u₀) κ := by funext i; simp only [add]; grind
  refine ⟨add u₀ κ, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi; simp only [add, hu₀Supp i hi, hκSupp i hi]; grind
  · rw [hsum, hFib, hu₀F, hκF, add_zero_zero]
  · rw [hsum, hCoup, hκC]; funext l; simp only [add, zero]; grind
  · rw [hsum, hLR, hu₀L, hκL, add_zero_zero]
  · rw [hsum, hS, hu₀S, hκS, add_zero_zero]

/-! ## 2. Split Uniform Tape `(u_rows, pad_randomness)`, Non-Abort Equivariance & Bijection -/

def DisjointPadRow {Idx : Type} (pad row : Idx → Bool) : Prop :=
  ∀ i : Idx, ¬ (pad i = true ∧ row i = true)

/-- Prover's random masking tape split into `(uRows, padRand)` (`J = 16` uniform rows & per-row pads). -/
structure MaskTape (F Idx : Type) [CommRing F] (pad row : Idx → Bool) where
  uRows : Idx → F
  padRand : Idx → F
  uRows_supp : Supp row uRows
  padRand_supp : Supp pad padRand

namespace MaskTape

theorem ext {Idx : Type} {pad row : Idx → Bool} {r₁ r₂ : MaskTape F Idx pad row}
    (hu : r₁.uRows = r₂.uRows) (hp : r₁.padRand = r₂.padRand) : r₁ = r₂ := by
  cases r₁; cases r₂; simp only at hu hp; subst hu hp; rfl

def assemble {Idx : Type} {pad row : Idx → Bool}
    (D : Idx → F) (r : MaskTape F Idx pad row) : Idx → F :=
  fun i => if row i then r.uRows i else if pad i then r.padRand i else D i

def shift {Idx : Type} {pad row : Idx → Bool}
    (u : Idx → F) (r : MaskTape F Idx pad row) : MaskTape F Idx pad row where
  uRows := fun i => if row i then r.uRows i + u i else 0
  padRand := fun i => if pad i then r.padRand i + u i else 0
  uRows_supp := fun i hi => by simp [hi]
  padRand_supp := fun i hi => by simp [hi]

theorem shift_invol (h2 : (2 : F) = 0) {Idx : Type} {pad row : Idx → Bool}
    (u : Idx → F) (r : MaskTape F Idx pad row) : shift u (shift u r) = r := by
  apply ext
  · funext i; cases hr : row i
    · simp only [shift, hr, Bool.false_eq_true, ↓reduceIte]; exact (r.uRows_supp i hr).symm
    · simp only [shift, hr, ↓reduceIte]; grind
  · funext i; cases hp : pad i
    · simp only [shift, hp, Bool.false_eq_true, ↓reduceIte]; exact (r.padRand_supp i hp).symm
    · simp only [shift, hp, ↓reduceIte]; grind

theorem shift_injective (h2 : (2 : F) = 0) {Idx : Type} {pad row : Idx → Bool} (u : Idx → F) :
    Function.Injective (shift (F := F) (pad := pad) (row := row) u) := fun _ _ h => by
  have := congrArg (shift u) h; simpa [shift_invol h2] using this

theorem shift_surjective (h2 : (2 : F) = 0) {Idx : Type} {pad row : Idx → Bool} (u : Idx → F) :
    Function.Surjective (shift (F := F) (pad := pad) (row := row) u) :=
  fun r => ⟨shift u r, shift_invol h2 u r⟩

theorem assemble_shift_eq_shiftBy {Idx : Type} {pad row : Idx → Bool}
    (hDisj : DisjointPadRow pad row) (u D D' : Idx → F) (r : MaskTape F Idx pad row) :
    assemble D' (shift u r) = shiftBy (uniform pad row) u (assemble D r) D' := by
  funext i; cases hr : row i
  · cases hp : pad i
    · simp only [assemble, shiftBy, uniform, hr, hp, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
    · simp only [assemble, shift, shiftBy, uniform, hr, hp, Bool.true_or, Bool.false_eq_true, ↓reduceIte]
  · have hp : pad i = false := by
      cases h : pad i
      · rfl
      · exact absurd ⟨h, hr⟩ (hDisj i)
    simp only [assemble, shift, shiftBy, uniform, hr, hp, Bool.or_true, ↓reduceIte]

end MaskTape

/-- Public statement `(circuitShape, pubIo)` for a `UniformPlan` (`ZKU1`) proof. -/
structure PublicStatement (Shape PubIo : Type) where
  circuitShape : Shape
  pubIo : PubIo

/-- Whole-proof `UniformPlan` (`ZKU1`) system at fixed public verifier coins. -/
structure UniformWholeSystem (F Idx KF KL KS KW Shape PubIo Witness Coins : Type) [CommRing F] where
  pad : Idx → Bool
  row : Idx → Bool
  disj : DisjointPadRow pad row
  Fib : (Idx → F) → KF → F
  Coup : (Idx → F) → Fin 5 → F
  LR : (Idx → F) → KL → F
  S : (Idx → F) → KS → F
  W : (Idx → F) → KW → F
  hFib : Additive Fib
  hCoup : Additive Coup
  hLR : Additive LR
  hS : Additive S
  hW : Additive W
  hWu : VanishesOn (uniform pad row) W
  dataOfWitness : Witness → Idx → F
  validWitness : PublicStatement Shape PubIo → Witness → Prop
  valid_same_wordClaim :
    ∀ stmt w0 w1, validWitness stmt w0 → validWitness stmt w1 →
      W (dataOfWitness w0) = W (dataOfWitness w1)
  generalPositionCheck : PublicStatement Shape PubIo → Coins → Bool
  viewGate : WholeUniformView F KF KL KS → Bool

namespace UniformWholeSystem

variable {Idx KF KL KS KW Shape PubIo Witness Coins : Type}

def wholeView (sys : UniformWholeSystem F Idx KF KL KS KW Shape PubIo Witness Coins)
    (w : Witness) (r : MaskTape F Idx sys.pad sys.row) : WholeUniformView F KF KL KS :=
  wholeViewOfTable sys.Fib sys.Coup sys.LR sys.S (MaskTape.assemble (sys.dataOfWitness w) r)

def nonAbort (sys : UniformWholeSystem F Idx KF KL KS KW Shape PubIo Witness Coins)
    (stmt : PublicStatement Shape PubIo) (coins : Coins)
    (w : Witness) (r : MaskTape F Idx sys.pad sys.row) : Bool :=
  sys.generalPositionCheck stmt coins && sys.viewGate (sys.wholeView w r)

def proverOut (sys : UniformWholeSystem F Idx KF KL KS KW Shape PubIo Witness Coins)
    (stmt : PublicStatement Shape PubIo) (coins : Coins)
    (w : Witness) (r : MaskTape F Idx sys.pad sys.row) : Option (WholeUniformView F KF KL KS) :=
  if sys.nonAbort stmt coins w r then some (sys.wholeView w r) else none

end UniformWholeSystem

/-- **Whole-Proof Two-Witness Affine Bijection Equivariance
(`uniform_whole_proof_two_witness_bijection`):**
Under H1 + H2 (`J = 16` full rank) + `ker W`-H3 + H4 (`padNullDim ≥ 5` coupling span), for any
valid witnesses `w0, w1` satisfying `(circuitShape, pubIo)`, there exists an explicit involutive
affine bijection `φ` on `(u_rows, pad_randomness)` preserving both `nonAbort` (zero retry/timing
leakage) and `WholeUniformView` identically. -/
theorem uniform_whole_proof_two_witness_bijection (h2 : (2 : F) = 0)
    {Idx KF KL KS KW Shape PubIo Witness Coins : Type}
    (sys : UniformWholeSystem F Idx KF KL KS KW Shape PubIo Witness Coins)
    (hpads : PadsReachFibers sys.pad sys.row sys.Fib)
    (hrows : RowsReachStage sys.row sys.Fib sys.S)
    (hearly : KernelReachesEarlyKer sys.row sys.Fib sys.S sys.LR sys.W)
    (hcoup : PadKernelReachesCoupling (uniform sys.pad sys.row) sys.Fib sys.S sys.LR sys.Coup)
    (stmt : PublicStatement Shape PubIo) (coins : Coins)
    (w0 w1 : Witness) (hw0 : sys.validWitness stmt w0) (hw1 : sys.validWitness stmt w1) :
    ∃ φ : MaskTape F Idx sys.pad sys.row → MaskTape F Idx sys.pad sys.row,
      (∀ r, φ (φ r) = r) ∧
      Function.Injective φ ∧
      Function.Surjective φ ∧
      (∀ r, sys.nonAbort stmt coins w0 r = sys.nonAbort stmt coins w1 (φ r)) ∧
      (∀ r, sys.nonAbort stmt coins w0 r = true ↔ sys.nonAbort stmt coins w1 (φ r) = true) ∧
      (∀ r, sys.wholeView w0 r = sys.wholeView w1 (φ r)) := by
  have hwm := whole_masked_ker_of_four h2 sys.hFib sys.hCoup sys.hLR sys.hS sys.hW sys.hWu
    hpads hrows hearly hcoup
  let D0 := sys.dataOfWitness w0
  let D1 := sys.dataOfWitness w1
  have hWD : sys.W D0 = sys.W D1 := sys.valid_same_wordClaim stmt w0 w1 hw0 hw1
  have hdW : sys.W (dataPart (uniform sys.pad sys.row) (add D0 D1)) = zero := by
    rw [sys.hWu.map_dataPart sys.hW, sys.hW D0 D1]
    exact (eq_iff_add_eq_zero_char_two h2 (sys.W D0) (sys.W D1)).mp hWD
  obtain ⟨u, huSupp, huF, huC, huL, huS⟩ :=
    hwm (dataPart (uniform sys.pad sys.row) (add D0 D1)) (off_dataPart (uniform sys.pad sys.row) _) hdW
  let φ := MaskTape.shift (F := F) (pad := sys.pad) (row := sys.row) u
  have hView : ∀ r, sys.wholeView w0 r = sys.wholeView w1 (φ r) := by
    intro r
    have hshift := MaskTape.assemble_shift_eq_shiftBy sys.disj u D0 D1 r
    have hdp : dataPart (uniform sys.pad sys.row) (add (MaskTape.assemble D0 r) D1) =
        dataPart (uniform sys.pad sys.row) (add D0 D1) := by
      funext i; cases hr : sys.row i
      · cases hp : sys.pad i
        · simp only [dataPart, add, MaskTape.assemble, uniform, hr, hp, Bool.or_self,
            Bool.false_eq_true, ↓reduceIte]
        · simp only [dataPart, uniform, hr, hp, Bool.true_or, ↓reduceIte]
      · simp only [dataPart, uniform, hr, Bool.or_true, ↓reduceIte]
    have hFeq : sys.Fib (MaskTape.assemble D1 (φ r)) = sys.Fib (MaskTape.assemble D0 r) :=
      hshift ▸ shiftBy_view h2 sys.hFib _ u _ D1 huSupp (by rw [hdp]; exact huF)
    have hCeq : sys.Coup (MaskTape.assemble D1 (φ r)) = sys.Coup (MaskTape.assemble D0 r) :=
      hshift ▸ shiftBy_view h2 sys.hCoup _ u _ D1 huSupp (by rw [hdp]; exact huC)
    have hLeq : sys.LR (MaskTape.assemble D1 (φ r)) = sys.LR (MaskTape.assemble D0 r) :=
      hshift ▸ shiftBy_view h2 sys.hLR _ u _ D1 huSupp (by rw [hdp]; exact huL)
    have hSeq : sys.S (MaskTape.assemble D1 (φ r)) = sys.S (MaskTape.assemble D0 r) :=
      hshift ▸ shiftBy_view h2 sys.hS _ u _ D1 huSupp (by rw [hdp]; exact huS)
    unfold UniformWholeSystem.wholeView wholeViewOfTable
    change WholeUniformView.mk (sys.Fib (MaskTape.assemble D0 r)) (sys.Coup (MaskTape.assemble D0 r))
        (sys.LR (MaskTape.assemble D0 r)) (sys.S (MaskTape.assemble D0 r)) =
      WholeUniformView.mk (sys.Fib (MaskTape.assemble D1 (φ r))) (sys.Coup (MaskTape.assemble D1 (φ r)))
        (sys.LR (MaskTape.assemble D1 (φ r))) (sys.S (MaskTape.assemble D1 (φ r)))
    rw [hFeq, hCeq, hLeq, hSeq]
  have hNonAbort : ∀ r, sys.nonAbort stmt coins w0 r = sys.nonAbort stmt coins w1 (φ r) := fun r => by
    unfold UniformWholeSystem.nonAbort; rw [hView r]
  refine ⟨φ, MaskTape.shift_invol h2 u, MaskTape.shift_injective h2 u,
    MaskTape.shift_surjective h2 u, hNonAbort, fun r => by rw [hNonAbort r], hView⟩

/-! ## 3. Finite Uniform Tape `pRHL` Zero-Distance Theorem & Shipped Parameter Pins -/

/-- Exact finite bijection between `Fin tapeSize` and `MaskTape`. -/
structure TapeCodec (F Idx : Type) [CommRing F] (pad row : Idx → Bool) (tapeSize : Nat) where
  encode : MaskTape F Idx pad row → Fin tapeSize
  decode : Fin tapeSize → MaskTape F Idx pad row
  encode_decode : ∀ i : Fin tapeSize, encode (decode i) = i
  decode_encode : ∀ r : MaskTape F Idx pad row, decode (encode r) = r

def wholeProverDist {Idx KF KL KS KW Shape PubIo Witness Coins : Type} {tapeSize : Nat}
    (sys : UniformWholeSystem F Idx KF KL KS KW Shape PubIo Witness Coins)
    (codec : TapeCodec F Idx sys.pad sys.row tapeSize)
    (stmt : PublicStatement Shape PubIo) (coins : Coins) (w : Witness) :
    Dist tapeSize (Option (WholeUniformView F KF KL KS)) :=
  fun i => sys.proverOut stmt coins w (codec.decode i)

/-- **Whole-Proof `pRHL` Statistical Zero-Knowledge Theorem (`uniform_whole_proof_prhl_zero_dist`):**
Yields exact `0` `pRHL` total-variation distance across `(nonAbort, WholeUniformView)`. -/
theorem uniform_whole_proof_prhl_zero_dist (h2 : (2 : F) = 0)
    {Idx KF KL KS KW Shape PubIo Witness Coins : Type} {tapeSize : Nat}
    (sys : UniformWholeSystem F Idx KF KL KS KW Shape PubIo Witness Coins)
    (codec : TapeCodec F Idx sys.pad sys.row tapeSize)
    (hpads : PadsReachFibers sys.pad sys.row sys.Fib)
    (hrows : RowsReachStage sys.row sys.Fib sys.S)
    (hearly : KernelReachesEarlyKer sys.row sys.Fib sys.S sys.LR sys.W)
    (hcoup : PadKernelReachesCoupling (uniform sys.pad sys.row) sys.Fib sys.S sys.LR sys.Coup)
    (stmt : PublicStatement Shape PubIo) (coins : Coins)
    (w0 w1 : Witness) (hw0 : sys.validWitness stmt w0) (hw1 : sys.validWitness stmt w1) :
    PrhlTriple tapeSize
      (wholeProverDist sys codec stmt coins w0)
      (wholeProverDist sys codec stmt coins w1) Eq 0 ∧
    PrhlCoupling tapeSize tapeSize
      (wholeProverDist sys codec stmt coins w0)
      (wholeProverDist sys codec stmt coins w1) Eq 0 ∧
    ∀ D : Option (WholeUniformView F KF KL KS) → Bool,
      natAbsDiff
        ((wholeProverDist sys codec stmt coins w0).mass D)
        ((wholeProverDist sys codec stmt coins w1).mass D) = 0 := by
  obtain ⟨φ, hInvol, -, -, hNonAbort, -, hView⟩ :=
    uniform_whole_proof_two_witness_bijection h2 sys hpads hrows hearly hcoup stmt coins w0 w1 hw0 hw1
  let π : Fin tapeSize → Fin tapeSize := fun i => codec.encode (φ (codec.decode i))
  have hπ_invol : ∀ i : Fin tapeSize, π (π i) = i := fun i => by
    dsimp only [π]; rw [codec.decode_encode, hInvol, codec.encode_decode]
  have hπ_inj : Function.Injective π := fun _ _ h => by
    have := congrArg π h; simpa [hπ_invol] using this
  have hOutEq : ∀ i : Fin tapeSize,
      wholeProverDist sys codec stmt coins w0 i = wholeProverDist sys codec stmt coins w1 (π i) := by
    intro i; dsimp only [wholeProverDist, UniformWholeSystem.proverOut, π]
    rw [codec.decode_encode, hNonAbort (codec.decode i), hView (codec.decode i)]
  refine ⟨prhl_bijection_zero_loss tapeSize _ _ Eq π hπ_inj hOutEq,
          prhl_bijection_coupling_zero_loss tapeSize _ _ Eq π hπ_inj hOutEq, fun D => ?_⟩
  rw [prhl_bijection_eq_mass tapeSize _ _ π hπ_inj hOutEq D, natAbsDiff_self]

/-- **Zero Witness-Dependent Retry-Count / Timing Leakage Corollary.** -/
theorem uniform_whole_proof_zero_retry_leakage (h2 : (2 : F) = 0)
    {Idx KF KL KS KW Shape PubIo Witness Coins : Type} {tapeSize : Nat}
    (sys : UniformWholeSystem F Idx KF KL KS KW Shape PubIo Witness Coins)
    (codec : TapeCodec F Idx sys.pad sys.row tapeSize)
    (hpads : PadsReachFibers sys.pad sys.row sys.Fib)
    (hrows : RowsReachStage sys.row sys.Fib sys.S)
    (hearly : KernelReachesEarlyKer sys.row sys.Fib sys.S sys.LR sys.W)
    (hcoup : PadKernelReachesCoupling (uniform sys.pad sys.row) sys.Fib sys.S sys.LR sys.Coup)
    (stmt : PublicStatement Shape PubIo) (coins : Coins)
    (w0 w1 : Witness) (hw0 : sys.validWitness stmt w0) (hw1 : sys.validWitness stmt w1) :
    (wholeProverDist sys codec stmt coins w0).mass Option.isSome =
    (wholeProverDist sys codec stmt coins w1).mass Option.isSome :=
  (natAbsDiff_eq_zero_iff _ _).mp
    ((uniform_whole_proof_prhl_zero_dist h2 sys codec hpads hrows hearly hcoup
      stmt coins w0 w1 hw0 hw1).2.2 Option.isSome)

end WholeViewAlgebra

/-- Every row a hiding plan may take: the 128-bit tiers' (`HidingRows`), those of `Everyday80` and
`Common128` at both destinations, and those whose shape a protocol chose (`ShapedRows`): the SemVM's
small tables, the payments and the tables below `2^20` bits. -/
def shippedHidingRows : List Dsig.ConcreteSecurity.BinPcsPlan.Row :=
  open Dsig.ConcreteSecurity.BinPcsPlan in
  hidingRows ++ (everydayHidingChainRows ++ everydayHidingOffchainRows)
    ++ (commonHidingChainRows ++ commonHidingOffchainRows) ++ (smallTableRows ++ paymentRows ++ microRows)

/-- **`pad_null ≥ 5` at every hiding row.** At `q` queries a data row's pad block has
`2^(padBits q)` words, and at least five of them are beyond the opened fibers: the count that a claim
coupling in `GF(2^64)^5` asks for (`PadKernelReachesCoupling`). The rows are the tables that the
Rust plans are written from, so a row whose query count leaves fewer is refused here. -/
theorem shippedHidingRows_pad_null_ge_five :
    shippedHidingRows.all (fun r =>
      decide (5 ≤ 2 ^ Dsig.ConcreteSecurity.BinPcsPlan.padBits r.queries - r.queries)) = true := by
  decide +kernel

/-- It is no property of every query count: at `60` it fails. -/
theorem pad_null_lt_five_at_60 : ¬ 5 ≤ 2 ^ Dsig.ConcreteSecurity.BinPcsPlan.padBits 60 - 60 := by decide

/-! ## 4. General `pad_null < 5` Rank-Nullity Obstruction & Cryptanalytic Negative Tooth -/

section PadNullLtFiveObstruction

open Dsig.Piop Dsig.BinField

section FieldSums

variable {F : Type} [LawfulField F]

/-- Finite sum `∑_{i < n} f i` over a `LawfulField F`. -/
def fsum : (n : Nat) → (Fin n → F) → F
  | 0, _ => CommRingOps.zero
  | n + 1, f => CommRingOps.add (fsum n (fun i => f i.castSucc)) (f (Fin.last n))

theorem fsum_congr {n : Nat} {f g : Fin n → F} (h : ∀ i, f i = g i) : fsum n f = fsum n g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [fsum, ih (fun i => h i.castSucc), h (Fin.last n)]

theorem fsum_zero (n : Nat) : fsum n (fun _ => (CommRingOps.zero : F)) = CommRingOps.zero := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [fsum, ih, LawfulCommRing.add_zero]

theorem fsum_add (n : Nat) (f g : Fin n → F) :
    fsum n (fun i => CommRingOps.add (f i) (g i)) = CommRingOps.add (fsum n f) (fsum n g) := by
  induction n with
  | zero => simp only [fsum, LawfulCommRing.add_zero]
  | succ n ih =>
    simp only [fsum, ih (fun i => f i.castSucc) (fun i => g i.castSucc)]
    exact LawfulCommRing.add_add_add_comm _ _ _ _

theorem fsum_sub (n : Nat) (f g : Fin n → F) :
    fsum n (fun i => CommRingOps.sub (f i) (g i)) = CommRingOps.sub (fsum n f) (fsum n g) := by
  induction n with
  | zero => simp only [fsum, LawfulCommRing.sub_zero]
  | succ n ih =>
    simp only [fsum, ih (fun i => f i.castSucc) (fun i => g i.castSucc)]
    exact LawfulCommRing.add_sub_sub_comm _ _ _ _

theorem fsum_mul_left (c : F) (n : Nat) (f : Fin n → F) :
    fsum n (fun i => CommRingOps.mul c (f i)) = CommRingOps.mul c (fsum n f) := by
  induction n with
  | zero => simp only [fsum, LawfulCommRing.mul_zero]
  | succ n ih => simp only [fsum, ih (fun i => f i.castSucc), LawfulCommRing.left_distrib]

theorem fsum_mul_right (n : Nat) (c : F) (f : Fin n → F) :
    fsum n (fun i => CommRingOps.mul (f i) c) = CommRingOps.mul (fsum n f) c := by
  induction n with
  | zero => simp only [fsum, LawfulCommRing.zero_mul]
  | succ n ih => simp only [fsum, ih (fun i => f i.castSucc), LawfulCommRing.right_distrib]

theorem fsum_comm (m n : Nat) (f : Fin m → Fin n → F) :
    fsum m (fun i => fsum n (fun j => f i j)) = fsum n (fun j => fsum m (fun i => f i j)) := by
  induction m with
  | zero => simp only [fsum]; exact (fsum_zero n).symm
  | succ m ih => simp only [fsum]; rw [ih (fun i j => f i.castSucc j), ← fsum_add]

theorem fsum_single {n : Nat} (k : Fin n) (x : F) :
    fsum n (fun i => if i = k then x else CommRingOps.zero) = x := by
  induction n with
  | zero => exact nomatch k
  | succ m ih =>
    simp only [fsum]
    by_cases hk : k = Fin.last m
    · subst hk
      have hhead : fsum m (fun i : Fin m =>
          if i.castSucc = Fin.last m then x else (CommRingOps.zero : F)) = CommRingOps.zero := by
        rw [fsum_congr (g := fun _ => (CommRingOps.zero : F)), fsum_zero]
        intro i
        have hne : i.castSucc ≠ Fin.last m := by
          intro h; have hv := congrArg Fin.val h; dsimp [Fin.last] at hv; have := i.isLt; omega
        simp [hne]
      simp [hhead, LawfulCommRing.zero_add]
    · have hlt : k.val < m := by
        have := k.isLt
        by_cases h : k.val < m
        · exact h
        · exfalso; apply hk; exact Fin.ext (by dsimp [Fin.last]; omega)
      let k₀ : Fin m := ⟨k.val, hlt⟩
      have hk_eq : k₀.castSucc = k := Fin.ext rfl
      have hlast : Fin.last m ≠ k := fun h => hk h.symm
      have hhead : fsum m (fun i : Fin m => if i.castSucc = k then x else (CommRingOps.zero : F)) =
          fsum m (fun i : Fin m => if i = k₀ then x else (CommRingOps.zero : F)) := by
        apply fsum_congr; intro i
        by_cases hi : i = k₀
        · rw [hi, hk_eq]; simp
        · have hne : i.castSucc ≠ k := fun hc => by
            have hv : i.castSucc.val = k.val := congrArg Fin.val hc
            exact hi (Fin.ext hv)
          simp [hi, hne]
      rw [hhead, ih k₀]; simp [hlast, LawfulCommRing.add_zero]

def finSkip {m : Nat} (p : Fin (m + 1)) (r : Fin m) : Fin (m + 1) :=
  ⟨if r.val < p.val then r.val else r.val + 1, by have := r.isLt; split <;> omega⟩

theorem finSkip_ne {m : Nat} (p : Fin (m + 1)) (r : Fin m) : finSkip p r ≠ p := by
  intro h; have hv := congrArg Fin.val h; dsimp [finSkip] at hv; split at hv <;> omega

def finUnskip {m : Nat} (p i : Fin (m + 1)) (hne : i ≠ p) : Fin m :=
  ⟨if i.val < p.val then i.val else i.val - 1, by
    have := i.isLt; have := p.isLt
    have hvne : i.val ≠ p.val := fun h => hne (Fin.ext h); split <;> omega⟩

theorem finUnskip_skip {m : Nat} (p : Fin (m + 1)) (r : Fin m) :
    finUnskip p (finSkip p r) (finSkip_ne p r) = r := by
  apply Fin.ext; dsimp [finUnskip, finSkip]
  by_cases h : r.val < p.val
  · simp [h]
  · have h2 : ¬ (r.val + 1 < p.val) := by omega
    simp [h, h2]

theorem fsum_skip_split : ∀ (m : Nat) (p : Fin (m + 1)) (g : Fin (m + 1) → F),
    fsum (m + 1) g = CommRingOps.add (g p) (fsum m (fun r => g (finSkip p r)))
  | 0, p, g => by
    have hp : p = Fin.last 0 := Fin.ext (by have := p.isLt; dsimp [Fin.last]; omega)
    subst hp; simp only [fsum, LawfulCommRing.zero_add, LawfulCommRing.add_zero]
  | k + 1, p, g => by
    by_cases hp : p = Fin.last (k + 1)
    · subst hp
      change CommRingOps.add (fsum (k + 1) (fun i => g i.castSucc)) (g (Fin.last (k + 1))) =
        CommRingOps.add (g (Fin.last (k + 1))) (fsum (k + 1) (fun r => g (finSkip (Fin.last (k + 1)) r)))
      have hcongr : fsum (k + 1) (fun r => g (finSkip (Fin.last (k + 1)) r)) =
          fsum (k + 1) (fun r => g r.castSucc) := by
        apply fsum_congr; intro r; apply congrArg g; apply Fin.ext
        dsimp [finSkip, Fin.last, Fin.castSucc]; have := r.isLt; simp [this]
      rw [hcongr, LawfulCommRing.add_comm]
    · have hplt : p.val < k + 1 := by
        have := p.isLt
        by_cases h : p.val < k + 1
        · exact h
        · exfalso; apply hp; exact Fin.ext (by dsimp [Fin.last]; omega)
      let p₀ : Fin (k + 1) := ⟨p.val, hplt⟩
      have hp_eq : p₀.castSucc = p := Fin.ext rfl
      have hih := fsum_skip_split k p₀ (fun i => g i.castSucc)
      have hlast : finSkip p (Fin.last k) = Fin.last (k + 1) := by
        apply Fin.ext; dsimp [finSkip, Fin.last]
        have hnot : ¬ (k < p.val) := by omega
        simp [hnot]
      have hhead : fsum k (fun r => g (finSkip p r.castSucc)) =
          fsum k (fun r => g (finSkip p₀ r).castSucc) := by
        apply fsum_congr; intro r; apply congrArg g; apply Fin.ext; dsimp [finSkip, Fin.castSucc, p₀]
      change CommRingOps.add (fsum (k + 1) (fun i => g i.castSucc)) (g (Fin.last (k + 1))) =
        CommRingOps.add (g p) (CommRingOps.add (fsum k (fun r => g (finSkip p r.castSucc))) (g (finSkip p (Fin.last k))))
      rw [hih, hp_eq, hlast, hhead, LawfulCommRing.add_assoc]

theorem fsum_add_split (a b : Nat) (g : Fin (a + b) → F) :
    fsum (a + b) g =
      CommRingOps.add
        (fsum a (fun i => g ⟨i.val, by omega⟩))
        (fsum b (fun j => g ⟨a + j.val, by omega⟩)) := by
  induction b with
  | zero => simp only [fsum, LawfulCommRing.add_zero]; exact fsum_congr (fun _ => rfl)
  | succ m ih =>
    have hstep : fsum (a + (m + 1)) g =
        CommRingOps.add (fsum (a + m) (fun k => g ⟨k.val, by omega⟩)) (g ⟨a + m, by omega⟩) := rfl
    rw [hstep, ih (fun k => g ⟨k.val, by omega⟩)]; simp only [fsum, LawfulCommRing.add_assoc]; rfl

/-- Apply an `m × n` matrix `M : Fin m → Fin n → F` to a vector `x : Fin n → F`. -/
def matApply {m n : Nat} (M : Fin m → Fin n → F) (x : Fin n → F) : Fin m → F :=
  fun i => fsum n (fun j => CommRingOps.mul (M i j) (x j))

/-- Evaluate a linear functional `(λ_Q, λ_C)` on `(openedQueries, couplingExt5)`. -/
def evalPairFunctional {q : Nat} (lamQ : Fin q → F) (lamC : Fin 5 → F)
    (obsQ : Fin q → F) (obsC : Fin 5 → F) : F :=
  CommRingOps.add
    (fsum q (fun i => CommRingOps.mul (lamQ i) (obsQ i)))
    (fsum 5 (fun l => CommRingOps.mul (lamC l) (obsC l)))

/-- Full row rank of `Q_mat : Fin q → Fin p → F`. -/
def FullRowRank {q p : Nat} (Q_mat : Fin q → Fin p → F) : Prop :=
  ∀ mu : Fin q → F,
    (∀ j : Fin p, fsum q (fun i => CommRingOps.mul (mu i) (Q_mat i j)) = CommRingOps.zero) →
    ∀ i : Fin q, mu i = CommRingOps.zero

end FieldSums

section RankNullity

variable {F : Type} [LawfulField F] [DecidableEq F]

/-- **Constructive Rank-Nullity Obstruction (`exists_nonzero_left_kernel`):**
Over ANY `LawfulField F`, every `m × n` matrix `A : Fin m → Fin n → F` with `n < m` admits a
nonzero left-kernel covector `λ : Fin m → F` annihilating every column `j : Fin n`. -/
theorem exists_nonzero_left_kernel :
    ∀ (n m : Nat) (_hnm : n < m) (A : Fin m → Fin n → F),
      ∃ lam : Fin m → F,
        (∃ i : Fin m, lam i ≠ CommRingOps.zero) ∧
        (∀ j : Fin n, fsum m (fun i => CommRingOps.mul (lam i) (A i j)) = CommRingOps.zero)
  | 0, m, hnm, _ => by
    let i₀ : Fin m := ⟨0, hnm⟩
    refine ⟨fun i => if i = i₀ then CommRingOps.one else CommRingOps.zero,
      ⟨i₀, by simp [LawfulIntegralDomain.zero_ne_one.symm]⟩, fun j => nomatch j⟩
  | n + 1, 0, hnm, _ => by omega
  | n + 1, m' + 1, hnm, A => by
    by_cases hAllZero : ∀ i : Fin (m' + 1), A i (Fin.last n) = CommRingOps.zero
    · obtain ⟨lam, hnz, hker⟩ :=
        exists_nonzero_left_kernel n (m' + 1) (by omega) (fun i j => A i j.castSucc)
      refine ⟨lam, hnz, fun j => ?_⟩
      by_cases hj : j = Fin.last n
      · subst hj; rw [fsum_congr (g := fun _ => CommRingOps.zero), fsum_zero]
        intro i; rw [hAllZero i, LawfulCommRing.mul_zero]
      · have hjlt : j.val < n := by
          have := j.isLt
          by_cases h : j.val < n
          · exact h
          · exfalso; apply hj; exact Fin.ext (by dsimp [Fin.last]; omega)
        have hj_eq : (⟨j.val, hjlt⟩ : Fin n).castSucc = j := Fin.ext rfl
        rw [← hj_eq]; exact hker ⟨j.val, hjlt⟩
    · have hEx : ∃ p : Fin (m' + 1), A p (Fin.last n) ≠ CommRingOps.zero := by
        cases hfind : findFin? (m' + 1) (fun i => decide (A i (Fin.last n) ≠ CommRingOps.zero)) with
        | some p => exact ⟨p, of_decide_eq_true (findFin?_some hfind)⟩
        | none =>
          exfalso; apply hAllZero; intro i
          have hf := findFin?_none hfind i
          by_cases h : A i (Fin.last n) = CommRingOps.zero
          · exact h
          · exact absurd (decide_eq_true h) (by rw [hf]; decide)
      obtain ⟨p, hpNe⟩ := hEx
      let aInv : F := LawfulField.inv (A p (Fin.last n))
      have haInv : CommRingOps.mul (A p (Fin.last n)) aInv = CommRingOps.one :=
        LawfulField.mul_inv_cancel _ hpNe
      let mult : Fin m' → F := fun r => CommRingOps.mul (A (finSkip p r) (Fin.last n)) aInv
      let A' : Fin m' → Fin n → F := fun r j =>
        CommRingOps.sub (A (finSkip p r) j.castSucc) (CommRingOps.mul (mult r) (A p j.castSucc))
      obtain ⟨mu, ⟨r₀, hr₀Ne⟩, hmuKer⟩ := exists_nonzero_left_kernel n m' (by omega) A'
      let lamP : F := CommRingOps.neg (fsum m' (fun r => CommRingOps.mul (mu r) (mult r)))
      let lam : Fin (m' + 1) → F := fun i =>
        if h : i = p then lamP else mu (finUnskip p i h)
      have hlamSkip : ∀ r : Fin m', lam (finSkip p r) = mu r := fun r => by
        dsimp only [lam]; rw [dite_eq_right (finSkip_ne p r), finUnskip_skip]
      have hlamP : lam p = lamP := by dsimp only [lam]; rw [dite_eq_left rfl]
      refine ⟨lam, ⟨finSkip p r₀, by rw [hlamSkip]; exact hr₀Ne⟩, fun j => ?_⟩
      rw [fsum_skip_split m' p, hlamP]
      have htail : fsum m' (fun r => CommRingOps.mul (lam (finSkip p r)) (A (finSkip p r) j)) =
          fsum m' (fun r => CommRingOps.mul (mu r) (A (finSkip p r) j)) :=
        fsum_congr (fun r => by rw [hlamSkip])
      rw [htail]
      by_cases hj : j = Fin.last n
      · subst hj
        have h1 : CommRingOps.mul lamP (A p (Fin.last n)) =
            CommRingOps.neg (fsum m' (fun r => CommRingOps.mul (mu r) (A (finSkip p r) (Fin.last n)))) := by
          dsimp only [lamP]; rw [LawfulCommRing.neg_mul, ← fsum_mul_right]
          congr 1; apply fsum_congr; intro r; dsimp only [mult]
          rw [LawfulCommRing.mul_assoc, LawfulCommRing.mul_assoc,
              LawfulCommRing.mul_comm aInv (A p (Fin.last n)), haInv, LawfulCommRing.mul_one]
        rw [h1, LawfulCommRing.add_left_neg]
      · have hjlt : j.val < n := by
          have := j.isLt
          by_cases h : j.val < n
          · exact h
          · exfalso; apply hj; exact Fin.ext (by dsimp [Fin.last]; omega)
        let j₀ : Fin n := ⟨j.val, hjlt⟩
        have hj_eq : j₀.castSucc = j := Fin.ext rfl
        rw [← hj_eq]
        have hexp : fsum m' (fun r => CommRingOps.mul (mu r) (A' r j₀)) =
            CommRingOps.add
              (CommRingOps.mul lamP (A p j₀.castSucc))
              (fsum m' (fun r => CommRingOps.mul (mu r) (A (finSkip p r) j₀.castSucc))) := by
          have hA' : ∀ r, CommRingOps.mul (mu r) (A' r j₀) =
              CommRingOps.sub
                (CommRingOps.mul (mu r) (A (finSkip p r) j₀.castSucc))
                (CommRingOps.mul (CommRingOps.mul (mu r) (mult r)) (A p j₀.castSucc)) := fun r => by
            dsimp only [A']; rw [LawfulCommRing.mul_sub, ← LawfulCommRing.mul_assoc]
          rw [fsum_congr hA', fsum_sub, fsum_mul_right, LawfulCommRing.sub_eq_add_neg,
              ← LawfulCommRing.neg_mul, LawfulCommRing.add_comm]
        rw [← hexp, hmuKer j₀]

/-- **General Non-Surjectivity & Pad-Cancellation Functional when `2^pad_bits - queries < 5`
(`pad_map_not_surjective_of_pad_null_lt_five`).** -/
theorem pad_map_not_surjective_of_pad_null_lt_five
    (padBits queries : Nat) (hShort : 2 ^ padBits < queries + 5)
    (Q_mat : Fin queries → Fin (2 ^ padBits) → F)
    (C_mat : Fin 5 → Fin (2 ^ padBits) → F) :
    ∃ (lamQ : Fin queries → F) (lamC : Fin 5 → F),
      ((∃ i : Fin queries, lamQ i ≠ CommRingOps.zero) ∨
       (∃ l : Fin 5, lamC l ≠ CommRingOps.zero)) ∧
      (∀ p : Fin (2 ^ padBits) → F,
        evalPairFunctional lamQ lamC (matApply Q_mat p) (matApply C_mat p) = CommRingOps.zero) ∧
      (¬ ∀ (tq : Fin queries → F) (tc : Fin 5 → F),
        ∃ p : Fin (2 ^ padBits) → F, matApply Q_mat p = tq ∧ matApply C_mat p = tc) ∧
      (FullRowRank Q_mat →
        (∃ l : Fin 5, lamC l ≠ CommRingOps.zero) ∧
        ¬ ∀ tc : Fin 5 → F,
          ∃ p : Fin (2 ^ padBits) → F,
            (∀ i, matApply Q_mat p i = CommRingOps.zero) ∧ matApply C_mat p = tc) := by
  let A : Fin (queries + 5) → Fin (2 ^ padBits) → F := fun i j =>
    if h : i.val < queries then Q_mat ⟨i.val, h⟩ j else C_mat ⟨i.val - queries, by omega⟩ j
  obtain ⟨lam, ⟨i₀, hi₀Ne⟩, hker⟩ := exists_nonzero_left_kernel (2 ^ padBits) (queries + 5) hShort A
  let lamQ : Fin queries → F := fun i => lam ⟨i.val, by omega⟩
  let lamC : Fin 5 → F := fun l => lam ⟨queries + l.val, by omega⟩
  have hAnnCol : ∀ j : Fin (2 ^ padBits),
      CommRingOps.add
        (fsum queries (fun i => CommRingOps.mul (lamQ i) (Q_mat i j)))
        (fsum 5 (fun l => CommRingOps.mul (lamC l) (C_mat l j))) = CommRingOps.zero := by
    intro j
    have h := hker j
    rw [fsum_add_split queries 5] at h
    have h1 : fsum queries (fun i => CommRingOps.mul (lam ⟨i.val, by omega⟩) (A ⟨i.val, by omega⟩ j)) =
        fsum queries (fun i => CommRingOps.mul (lamQ i) (Q_mat i j)) := by
      apply fsum_congr; intro i; dsimp only [lamQ, A]; rw [dite_eq_left i.isLt]
    have h2 : fsum 5 (fun l => CommRingOps.mul (lam ⟨queries + l.val, by omega⟩) (A ⟨queries + l.val, by omega⟩ j)) =
        fsum 5 (fun l => CommRingOps.mul (lamC l) (C_mat l j)) := by
      apply fsum_congr; intro l; dsimp only [lamC, A]
      rw [dite_eq_right (by omega : ¬ (queries + l.val < queries))]
      congr 2; exact Fin.ext (by simp)
    rw [h1, h2] at h; exact h
  have hAnnPad : ∀ p : Fin (2 ^ padBits) → F,
      evalPairFunctional lamQ lamC (matApply Q_mat p) (matApply C_mat p) = CommRingOps.zero := by
    intro p; unfold evalPairFunctional matApply
    have hq : fsum queries (fun i => CommRingOps.mul (lamQ i) (fsum (2 ^ padBits) (fun j => CommRingOps.mul (Q_mat i j) (p j)))) =
        fsum (2 ^ padBits) (fun j => CommRingOps.mul (fsum queries (fun i => CommRingOps.mul (lamQ i) (Q_mat i j))) (p j)) := by
      have h1 : ∀ i, CommRingOps.mul (lamQ i) (fsum (2 ^ padBits) (fun j => CommRingOps.mul (Q_mat i j) (p j))) =
          fsum (2 ^ padBits) (fun j => CommRingOps.mul (CommRingOps.mul (lamQ i) (Q_mat i j)) (p j)) := fun i => by
        rw [← fsum_mul_left]; exact fsum_congr (fun j => (LawfulCommRing.mul_assoc _ _ _).symm)
      rw [fsum_congr h1, fsum_comm]
      exact fsum_congr (fun j => fsum_mul_right _ _ _)
    have hc : fsum 5 (fun l => CommRingOps.mul (lamC l) (fsum (2 ^ padBits) (fun j => CommRingOps.mul (C_mat l j) (p j)))) =
        fsum (2 ^ padBits) (fun j => CommRingOps.mul (fsum 5 (fun l => CommRingOps.mul (lamC l) (C_mat l j))) (p j)) := by
      have h1 : ∀ l, CommRingOps.mul (lamC l) (fsum (2 ^ padBits) (fun j => CommRingOps.mul (C_mat l j) (p j))) =
          fsum (2 ^ padBits) (fun j => CommRingOps.mul (CommRingOps.mul (lamC l) (C_mat l j)) (p j)) := fun l => by
        rw [← fsum_mul_left]; exact fsum_congr (fun j => (LawfulCommRing.mul_assoc _ _ _).symm)
      rw [fsum_congr h1, fsum_comm]
      exact fsum_congr (fun j => fsum_mul_right _ _ _)
    rw [hq, hc, ← fsum_add, fsum_congr (g := fun _ => CommRingOps.zero), fsum_zero]
    intro j; rw [← LawfulCommRing.right_distrib, hAnnCol j, LawfulCommRing.zero_mul]
  have hNonzero : (∃ i : Fin queries, lamQ i ≠ CommRingOps.zero) ∨
      (∃ l : Fin 5, lamC l ≠ CommRingOps.zero) := by
    by_cases h : i₀.val < queries
    · left; exact ⟨⟨i₀.val, h⟩, hi₀Ne⟩
    · right; refine ⟨⟨i₀.val - queries, by omega⟩, ?_⟩
      dsimp only [lamC]
      have heq : (⟨queries + (i₀.val - queries), by omega⟩ : Fin (queries + 5)) = i₀ :=
        Fin.ext (by simp; omega)
      rw [heq]; exact hi₀Ne
  refine ⟨lamQ, lamC, hNonzero, hAnnPad, ?_, ?_⟩
  · intro hSurj
    rcases hNonzero with ⟨i, hiNe⟩ | ⟨l, hlNe⟩
    · obtain ⟨p, hpQ, hpC⟩ :=
        hSurj (fun i' => if i' = i then CommRingOps.one else CommRingOps.zero) (fun _ => CommRingOps.zero)
      have h0 := hAnnPad p; rw [hpQ, hpC] at h0; unfold evalPairFunctional at h0
      have h1 : fsum queries (fun i' => CommRingOps.mul (lamQ i') (if i' = i then CommRingOps.one else CommRingOps.zero)) = lamQ i := by
        rw [fsum_congr (g := fun i' => if i' = i then lamQ i else CommRingOps.zero), fsum_single i (lamQ i)]
        intro i'; split
        · rename_i heq; subst heq; exact LawfulCommRing.mul_one _
        · exact LawfulCommRing.mul_zero _
      have h2 : fsum 5 (fun l' => CommRingOps.mul (lamC l') CommRingOps.zero) = CommRingOps.zero := by
        rw [fsum_congr (g := fun _ => CommRingOps.zero), fsum_zero]; intro _; exact LawfulCommRing.mul_zero _
      rw [h1, h2, LawfulCommRing.add_zero] at h0; exact hiNe h0
    · obtain ⟨p, hpQ, hpC⟩ :=
        hSurj (fun _ => CommRingOps.zero) (fun l' => if l' = l then CommRingOps.one else CommRingOps.zero)
      have h0 := hAnnPad p; rw [hpQ, hpC] at h0; unfold evalPairFunctional at h0
      have h1 : fsum queries (fun i' => CommRingOps.mul (lamQ i') CommRingOps.zero) = CommRingOps.zero := by
        rw [fsum_congr (g := fun _ => CommRingOps.zero), fsum_zero]; intro _; exact LawfulCommRing.mul_zero _
      have h2 : fsum 5 (fun l' => CommRingOps.mul (lamC l') (if l' = l then CommRingOps.one else CommRingOps.zero)) = lamC l := by
        rw [fsum_congr (g := fun l' => if l' = l then lamC l else CommRingOps.zero), fsum_single l (lamC l)]
        intro l'; split
        · rename_i heq; subst heq; exact LawfulCommRing.mul_one _
        · exact LawfulCommRing.mul_zero _
      rw [h1, h2, LawfulCommRing.zero_add] at h0; exact hlNe h0
  · intro hFullQ
    have hlamC_ne : ∃ l : Fin 5, lamC l ≠ CommRingOps.zero := by
      rcases hNonzero with ⟨i, hiNe⟩ | hC
      · by_cases hAllC : ∀ l : Fin 5, lamC l = CommRingOps.zero
        · exfalso
          have hQ0 : ∀ j : Fin (2 ^ padBits),
              fsum queries (fun k => CommRingOps.mul (lamQ k) (Q_mat k j)) = CommRingOps.zero := by
            intro j; have h := hAnnCol j
            have hc0 : fsum 5 (fun l => CommRingOps.mul (lamC l) (C_mat l j)) = CommRingOps.zero := by
              rw [fsum_congr (g := fun _ => CommRingOps.zero), fsum_zero]
              intro l; rw [hAllC l, LawfulCommRing.zero_mul]
            rw [hc0, LawfulCommRing.add_zero] at h; exact h
          exact hiNe (hFullQ lamQ hQ0 i)
        · cases hfind : findFin? 5 (fun l => decide (lamC l ≠ CommRingOps.zero)) with
          | some l => exact ⟨l, of_decide_eq_true (findFin?_some hfind)⟩
          | none =>
            exfalso; apply hAllC; intro l; have hf := findFin?_none hfind l
            by_cases h : lamC l = CommRingOps.zero
            · exact h
            · exact absurd (decide_eq_true h) (by rw [hf]; decide)
      · exact hC
    refine ⟨hlamC_ne, fun hKerSurj => ?_⟩
    obtain ⟨l, hlNe⟩ := hlamC_ne
    obtain ⟨p, hpQ0, hpC⟩ := hKerSurj (fun l' => if l' = l then CommRingOps.one else CommRingOps.zero)
    have h0 := hAnnPad p; rw [hpC] at h0; unfold evalPairFunctional at h0
    have h1 : fsum queries (fun i' => CommRingOps.mul (lamQ i') (matApply Q_mat p i')) = CommRingOps.zero := by
      rw [fsum_congr (g := fun _ => CommRingOps.zero), fsum_zero]
      intro i'; rw [hpQ0 i', LawfulCommRing.mul_zero]
    have h2 : fsum 5 (fun l' => CommRingOps.mul (lamC l') (if l' = l then CommRingOps.one else CommRingOps.zero)) = lamC l := by
      rw [fsum_congr (g := fun l' => if l' = l then lamC l else CommRingOps.zero), fsum_single l (lamC l)]
      intro l'; split
      · rename_i heq; subst heq; exact LawfulCommRing.mul_one _
      · exact LawfulCommRing.mul_zero _
    rw [h1, h2, LawfulCommRing.zero_add] at h0; exact hlNe h0

/-- **Pad-Invariance of the Obstruction Functional (`pad_null_lt_five_witness_leak_functional`).** -/
theorem pad_null_lt_five_witness_leak_functional {Witness : Type}
    (padBits queries : Nat) (hShort : 2 ^ padBits < queries + 5)
    (Q_mat : Fin queries → Fin (2 ^ padBits) → F)
    (C_mat : Fin 5 → Fin (2 ^ padBits) → F)
    (Q_data : Witness → Fin queries → F) (C_data : Witness → Fin 5 → F) :
    ∃ (lamQ : Fin queries → F) (lamC : Fin 5 → F),
      ((∃ i : Fin queries, lamQ i ≠ CommRingOps.zero) ∨
       (∃ l : Fin 5, lamC l ≠ CommRingOps.zero)) ∧
      ∀ (w : Witness) (p : Fin (2 ^ padBits) → F),
        evalPairFunctional lamQ lamC
          (fun i => CommRingOps.add (Q_data w i) (matApply Q_mat p i))
          (fun l => CommRingOps.add (C_data w l) (matApply C_mat p l)) =
        evalPairFunctional lamQ lamC (Q_data w) (C_data w) := by
  obtain ⟨lamQ, lamC, hnz, hAnn, -, -⟩ :=
    pad_map_not_surjective_of_pad_null_lt_five padBits queries hShort Q_mat C_mat
  refine ⟨lamQ, lamC, hnz, fun w p => ?_⟩
  unfold evalPairFunctional at hAnn ⊢
  rw [fsum_congr (fun i => LawfulCommRing.left_distrib _ _ _), fsum_add,
      fsum_congr (fun l => LawfulCommRing.left_distrib _ _ _), fsum_add,
      LawfulCommRing.add_add_add_comm, hAnn p, LawfulCommRing.add_zero]

end RankNullity

end PadNullLtFiveObstruction

/-! ### Concrete 1-Data-Row Cryptanalytic Negative Tooth (`pad_bits = 3, queries = 4`, `pad_null = 4 < 5`) -/

section ConcreteLeakTooth

open Dsig.Piop Dsig.BinField

private theorem gf2_64_add_self (a : GF2_64) : CommRingOps.add a a = CommRingOps.zero :=
  GF2_64.ext (Nat.xor_self a.val)

def leakQMat : Fin 4 → Fin 8 → GF2_64 := fun i j =>
  if j.val = i.val then CommRingOps.one else CommRingOps.zero

def leakCMat : Fin 5 → Fin 8 → GF2_64 := fun l j =>
  match l.val with
  | 0 => if j.val = 4 then CommRingOps.one else CommRingOps.zero
  | 1 => if j.val = 5 then CommRingOps.one else CommRingOps.zero
  | 2 => if j.val = 6 then CommRingOps.one else CommRingOps.zero
  | 3 => if j.val = 7 then CommRingOps.one else CommRingOps.zero
  | _ => if 4 ≤ j.val then CommRingOps.one else CommRingOps.zero

def leakValidWitness (w : GF2_64 × GF2_64) : Prop :=
  CommRingOps.add w.1 w.2 = CommRingOps.zero

def leakObsQ (p : Fin 8 → GF2_64) : Fin 4 → GF2_64 := fun i => p ⟨i.val, by omega⟩

def leakObsC (w : GF2_64 × GF2_64) (p : Fin 8 → GF2_64) : Fin 5 → GF2_64 := fun l =>
  match l.val with
  | 0 => p ⟨4, by decide⟩
  | 1 => p ⟨5, by decide⟩
  | 2 => p ⟨6, by decide⟩
  | 3 => p ⟨7, by decide⟩
  | _ => CommRingOps.add
           (CommRingOps.add (CommRingOps.add (p ⟨4, by decide⟩) (p ⟨5, by decide⟩))
                            (CommRingOps.add (p ⟨6, by decide⟩) (p ⟨7, by decide⟩))) w.1

/-- Explicit linear functional `L(q, c) := c 0 + c 1 + c 2 + c 3 + c 4` on `(openedQueries, coupling)`. -/
def leakFunctional (_q : Fin 4 → GF2_64) (c : Fin 5 → GF2_64) : GF2_64 :=
  CommRingOps.add
    (CommRingOps.add (CommRingOps.add (c ⟨0, by decide⟩) (c ⟨1, by decide⟩))
                     (CommRingOps.add (c ⟨2, by decide⟩) (c ⟨3, by decide⟩)))
    (c ⟨4, by decide⟩)

theorem leakFunctional_recovers_secret (w : GF2_64 × GF2_64) (p : Fin 8 → GF2_64) :
    leakFunctional (leakObsQ p) (leakObsC w p) = w.1 := by
  simp only [leakFunctional, leakObsC]
  rw [← LawfulCommRing.add_assoc, gf2_64_add_self, LawfulCommRing.zero_add]

theorem leakQMat_full_row_rank : FullRowRank leakQMat := by
  intro mu hzero i
  have hj := hzero ⟨i.val, by omega⟩
  have hterm : ∀ k : Fin 4,
      CommRingOps.mul (mu k) (leakQMat k ⟨i.val, by omega⟩) =
      if k = i then mu i else CommRingOps.zero := by
    intro k; unfold leakQMat
    by_cases hki : k = i
    · subst hki; simp [LawfulCommRing.mul_one]
    · have hv : i.val ≠ k.val := fun h => hki (Fin.ext h.symm)
      simp [hki, hv, LawfulCommRing.mul_zero]
  rw [fsum_congr hterm, fsum_single i (mu i)] at hj; exact hj

/-- **Substantive Cryptanalytic Negative Tooth (`tooth_pad_null_lt_five_leaks_claim_coupling`):**
At `2^pad_bits - queries = 4 < 5` on a 1-data-row layout over `GF2_64`, `leakCMat` on
`ker(leakQMat)` is not surjective onto `GF2_64^5`, and `leakFunctional` distinguishes explicit
valid witnesses `w0 = (0, 0) ≠ (1, 1) = w1` across ALL pad tapes `p0, p1 : Fin 8 → GF2_64`. -/
theorem tooth_pad_null_lt_five_leaks_claim_coupling :
    (¬ ∀ tc : Fin 5 → GF2_64,
      ∃ p : Fin 8 → GF2_64,
        (∀ i, matApply leakQMat p i = CommRingOps.zero) ∧ matApply leakCMat p = tc) ∧
    ∃ w0 w1 : GF2_64 × GF2_64,
      leakValidWitness w0 ∧ leakValidWitness w1 ∧ w0 ≠ w1 ∧
      ∀ p0 p1 : Fin 8 → GF2_64,
        leakFunctional (leakObsQ p0) (leakObsC w0 p0) ≠
        leakFunctional (leakObsQ p1) (leakObsC w1 p1) := by
  obtain ⟨_, _, _, _, _, hKer⟩ :=
    pad_map_not_surjective_of_pad_null_lt_five (F := GF2_64) 3 4 (by decide) leakQMat leakCMat
  refine ⟨(hKer leakQMat_full_row_rank).2,
    (CommRingOps.zero, CommRingOps.zero), (CommRingOps.one, CommRingOps.one),
    LawfulCommRing.add_zero _, gf2_64_add_self _,
    fun h => LawfulIntegralDomain.zero_ne_one (congrArg Prod.fst h), fun p0 p1 => ?_⟩
  rw [leakFunctional_recovers_secret, leakFunctional_recovers_secret]
  exact LawfulIntegralDomain.zero_ne_one

def leakyBoolView (secret : Bool) : Dist 256 ((Fin 4 → Bool) × (Fin 5 → Bool)) :=
  fun tape =>
    let bit (k : Nat) : Bool := (tape.val >>> k) % 2 == 1
    (fun i => bit i.val,
     fun l => match l.val with
       | 0 => bit 4
       | 1 => bit 5
       | 2 => bit 6
       | 3 => bit 7
       | _ => xor (xor (xor (bit 4) (bit 5)) (xor (bit 6) (bit 7))) secret)

def leakyBoolDistinguisher (v : (Fin 4 → Bool) × (Fin 5 → Bool)) : Bool :=
  xor (xor (xor (v.2 ⟨0, by decide⟩) (v.2 ⟨1, by decide⟩))
           (xor (v.2 ⟨2, by decide⟩) (v.2 ⟨3, by decide⟩)))
      (v.2 ⟨4, by decide⟩)

/-- Finite `GF(2)` (`256`-coin) `pRHL` maximal total-variation distance (`256 / 256 = 1`) tooth. -/
theorem tooth_pad_null_lt_five_prhl_maximal_dist :
    natAbsDiff
      ((leakyBoolView false).mass leakyBoolDistinguisher)
      ((leakyBoolView true).mass leakyBoolDistinguisher) = 256 ∧
    ¬ PrhlTriple 256 (leakyBoolView false) (leakyBoolView true) Eq 255 := by
  have hEval : ∀ (s : Bool) (t : Fin 256), leakyBoolDistinguisher (leakyBoolView s t) = s := by
    intro s t; simp only [leakyBoolDistinguisher, leakyBoolView]
    cases ((t.val >>> 4) % 2 == 1) <;> cases ((t.val >>> 5) % 2 == 1) <;>
      cases ((t.val >>> 6) % 2 == 1) <;> cases ((t.val >>> 7) % 2 == 1) <;> cases s <;> rfl
  have hM0 : (leakyBoolView false).mass leakyBoolDistinguisher = 0 := by
    unfold Dist.mass countFin count
    simp only [id_eq, hEval, Bool.false_eq_true, ↓reduceIte, qsum_const]
  have hM1 : (leakyBoolView true).mass leakyBoolDistinguisher = 256 := by
    unfold Dist.mass countFin count
    simp only [id_eq, hEval, ↓reduceIte, qsum_const]
  have hDiff : natAbsDiff
      ((leakyBoolView false).mass leakyBoolDistinguisher)
      ((leakyBoolView true).mass leakyBoolDistinguisher) = 256 := by rw [hM0, hM1]; decide
  refine ⟨hDiff, fun hPrhl => ?_⟩
  have hBound := prhl_triple_distinguisher_bound hPrhl leakyBoolDistinguisher leakyBoolDistinguisher
    (fun _ _ h => congrArg leakyBoolDistinguisher h)
  omega

end ConcreteLeakTooth

end Dsig.Crypto.UniformZkWholeProofHvzk

#assert_std_axioms
  Dsig.Crypto.UniformZkWholeProofHvzk.pad_null_lifts_to_opening_kernel
  Dsig.Crypto.UniformZkWholeProofHvzk.padKernelReachesCoupling_of_rightInv
  Dsig.Crypto.UniformZkWholeProofHvzk.fLinear_readMap
  Dsig.Crypto.UniformZkWholeProofHvzk.whole_masked_ker_of_four
  Dsig.Crypto.UniformZkWholeProofHvzk.MaskTape.shift_invol
  Dsig.Crypto.UniformZkWholeProofHvzk.MaskTape.shift_injective
  Dsig.Crypto.UniformZkWholeProofHvzk.MaskTape.shift_surjective
  Dsig.Crypto.UniformZkWholeProofHvzk.MaskTape.assemble_shift_eq_shiftBy
  Dsig.Crypto.UniformZkWholeProofHvzk.uniform_whole_proof_two_witness_bijection
  Dsig.Crypto.UniformZkWholeProofHvzk.uniform_whole_proof_prhl_zero_dist
  Dsig.Crypto.UniformZkWholeProofHvzk.uniform_whole_proof_zero_retry_leakage
  Dsig.Crypto.UniformZkWholeProofHvzk.shippedHidingRows_pad_null_ge_five
  Dsig.Crypto.UniformZkWholeProofHvzk.exists_nonzero_left_kernel
  Dsig.Crypto.UniformZkWholeProofHvzk.pad_map_not_surjective_of_pad_null_lt_five
  Dsig.Crypto.UniformZkWholeProofHvzk.pad_null_lt_five_witness_leak_functional
  Dsig.Crypto.UniformZkWholeProofHvzk.leakFunctional_recovers_secret
  Dsig.Crypto.UniformZkWholeProofHvzk.leakQMat_full_row_rank
  Dsig.Crypto.UniformZkWholeProofHvzk.tooth_pad_null_lt_five_leaks_claim_coupling
  Dsig.Crypto.UniformZkWholeProofHvzk.tooth_pad_null_lt_five_prhl_maximal_dist
