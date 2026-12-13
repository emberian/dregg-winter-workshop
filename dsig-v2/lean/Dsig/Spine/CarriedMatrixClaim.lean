/-
# `Dsig.Spine.CarriedMatrixClaim` — soundness of holographic public-matrix claim folding

`crates/dsig-slab/src/carried_public.rs` (`fold_public_matrix_claims`, `ePrint 2026/538` /
ZoltraaK Route C) defers evaluations of fixed public multilinear matrices `M : {0,1}^n → F`
(the `ClaimBatch` tiling transfer matrix `T_layout`, Keccak-GKR's fixed `theta-rho-pi` linear
wiring matrix `M_keccak`, and `RaggedSimdWordAndCo`'s public constraint wiring matrix `W_reg`)
as carried claims `M~(r_i) = v_i` (`i = 0 .. k - 1`) and folds `k` claims targeting the same
matrix into **one single** root claim `M~(r*) = v*` via a degree-2 random-linear-combination
sum-check:

    `Σ_{x ∈ {0,1}^n} M(x) · (Σ_{i < k} α^i · eq(r_i, x)) = Σ_{i < k} α^i · v_i`,

ending at `r*` where the verifier checks the final round against
`v* · Σ_{i < k} α^i · eq(r_i, r*)` in `O(k · n)` multiplications (independent of matrix sparsity)
and carries `(r*, v*)` upward to be decided once at the root.

* `foldSum_eq_rlc`: the hypercube sum is `Σ_i α^i · M~(r_i)`.
* `mle_foldWeight`: the verifier's final weight `Σ_i α^i · eq(r_i, r*)` is the multilinear
  extension of `x ↦ Σ_i α^i · eq(r_i, x)` at `r*`.
* `fold_public_matrix_claims_complete`: if every input claim holds (`M~(r_i) = v_i`), then the
  RLC target equals `foldSum` at every `α`.
* `fold_public_matrix_claims_sound_domain`: over any integral domain `R` and duplicate-free
  challenge set `S`, if any input claim `M~(r_i) ≠ v_i` is false, then the challenge pairs
  `(α, r*) ∈ S × S^n` on which the sum-check verifier accepts AND the single folded root claim
  `M~(r*) = v*` is true satisfy `bad.length * |S| ≤ (k - 1 + 2 n) * |S|^(n + 1)`.
* `fold_public_matrix_claims_sound`: specialized to `BinExt320` (`|S| = 2^320`), giving the exact
  probability bound `(k - 1 + 2 n) / 2^320`.
* Negative false-claim teeth (`tooth_honest_matrix_fold`, `tooth_false_matrix_claim_detected`,
  `tooth_unweighted_fold_forges`, `tooth_late_values_cancel_at_known_alpha`).
-/
import Dsig.Spine.ClaimBatch
import Dsig.BinField.BinExt
import Dsig.Tactics.StdAxioms

namespace Dsig.Spine.CarriedMatrixClaim

open Dsig.Piop Dsig.Piop.Twist Dsig.Category Dsig.Spine Dsig.Spine.ClaimBatch
open Dsig.BinField Dsig.Crypto.RingSwitchSubfield
open CommRingOps LawfulCommRing

set_option autoImplicit false

variable {R : Type}

/-! ## Public-matrix evaluation claims and RLC folding weight -/

/-- A deferred evaluation claim `M~(r) = v` on a fixed public multilinear matrix `M : {0,1}^n → R`. -/
abbrev PublicMatrixClaim (R : Type) := List R × R

/-- A public-matrix evaluation claim holds on `M` iff `M~(c.1) = c.2`. -/
def PublicMatrixClaim.Holds [CommRingOps R] (M : List Bool → R) (c : PublicMatrixClaim R) : Prop :=
  mle c.1 M = c.2

instance [CommRingOps R] [DecidableEq R] (M : List Bool → R) (c : PublicMatrixClaim R) :
    Decidable (c.Holds M) := by
  unfold PublicMatrixClaim.Holds; infer_instance

/-- The RLC folding weight on the hypercube: `W_α(x) = Σ_i α^i · eq(r_i, x)`. -/
def foldWeight [CommRingOps R] (α : R) (claims : List (PublicMatrixClaim R)) (bs : List Bool) : R :=
  batchWeight α (claims.map ofClaim) bs

/-- The verifier's final weight at `r*`: `W~_α(r*) = Σ_i α^i · eq(r_i, r*)`. -/
def foldWeightAt [CommRingOps R] (α : R) (claims : List (PublicMatrixClaim R)) (rStar : List R) : R :=
  rlc α (claims.map fun c => eqPt c.1 rStar)

/-- The hypercube sum `Σ_{y < 2^n} M(y) · W_α(y)` proved by the degree-2 folding sum-check. -/
def foldSum [LawfulIntegralDomain R] (n : Nat) (M : List Bool → R) (α : R)
    (claims : List (PublicMatrixClaim R)) : R :=
  batchSum n M α (claims.map ofClaim)

section Algebra

variable [LawfulIntegralDomain R]

theorem foldWeightAt_eq_weightAt (α : R) (claims : List (PublicMatrixClaim R)) (rStar : List R) :
    foldWeightAt α claims rStar = weightAt α (claims.map ofClaim) rStar := by
  unfold foldWeightAt weightAt
  congr 1
  rw [List.map_map]
  refine List.map_congr_left fun c _ => ?_
  show eqPt c.1 rStar = add (mul one (weightPt (eqPairs c.1) rStar)) zero
  rw [weightPt_eqPairs, LawfulCommRing.one_mul, add_zero]

/-- **The verifier's final weight is the multilinear extension of the folding weight.** -/
theorem mle_foldWeight (α : R) (claims : List (PublicMatrixClaim R)) (rStar : List R)
    (hlen : ∀ c ∈ claims, c.1.length = rStar.length) :
    mle rStar (foldWeight α claims) = foldWeightAt α claims rStar := by
  rw [foldWeightAt_eq_weightAt]
  unfold foldWeight
  refine mle_batchWeight α (claims.map ofClaim) rStar ?_
  intro lc hlc t ht
  rcases List.mem_map.mp hlc with ⟨c, hc, rfl⟩
  rw [ofClaim_length c t ht, hlen c hc]

/-- **The folding sum is the RLC of the true matrix evaluations `M~(r_i)`.** -/
theorem foldSum_eq_rlc (n : Nat) (M : List Bool → R) (α : R) (claims : List (PublicMatrixClaim R))
    (hlen : ∀ c ∈ claims, c.1.length = n) :
    foldSum n M α claims = rlc α (claims.map fun c => mle c.1 M) := by
  unfold foldSum
  rw [batchSum_eq_rlc n M α (claims.map ofClaim)]
  · congr 1
    rw [List.map_map]
    refine List.map_congr_left fun c _ => ?_
    show add (mul one (wval (eqPairs c.1) M)) zero = mle c.1 M
    rw [wval_eqPairs, LawfulCommRing.one_mul, add_zero]
  · intro lc hlc t ht
    rcases List.mem_map.mp hlc with ⟨c, hc, rfl⟩
    rw [ofClaim_length c t ht, hlen c hc]

/-- **Completeness.** If every deferred public-matrix claim holds on `M`, the honest sum-check
target `Σ_i α^i v_i` equals `foldSum n M α claims` at every challenge `α`. -/
theorem fold_public_matrix_claims_complete (n : Nat) (M : List Bool → R) (α : R)
    (claims : List (PublicMatrixClaim R)) (hlen : ∀ c ∈ claims, c.1.length = n)
    (hok : ∀ c ∈ claims, c.Holds M) :
    foldSum n M α claims = rlc α (claims.map Prod.snd) := by
  rw [foldSum_eq_rlc n M α claims hlen]
  congr 1
  exact List.map_congr_left fun c hc => hok c hc

end Algebra

/-! ## Soundness -/

section Sound

variable [LawfulIntegralDomain R] [DecidableEq R]

/-- The folding verifier at `(α, r*)`: runs the degree-2 sum-check from `Σ_i α^i v_i` (prover
strategy `P α`) and checks the final round against `foldWeightAt α claims r* · v*`. -/
def foldAccepts (claims : List (PublicMatrixClaim R)) (P : R → List R → UniPoly R)
    (vStar : R → List R → R) (α : R) (rStar : List R) : Bool :=
  match scRun (P α) (fun _ => 2) [] (rlc α (claims.map Prod.snd)) rStar with
  | some c => decide (c = mul (foldWeightAt α claims rStar) (vStar α rStar))
  | none => false

theorem foldAccepts_eq_batchAccepts (claims : List (PublicMatrixClaim R))
    (P : R → List R → UniPoly R) (vStar : R → List R → R) (α : R) (rStar : List R) :
    foldAccepts claims P vStar α rStar = batchAccepts (claims.map ofClaim) P vStar α rStar := by
  unfold foldAccepts batchAccepts
  have hv : (claims.map ofClaim).map (fun c => c.2) = claims.map Prod.snd := by
    rw [List.map_map]; rfl
  rw [hv, foldWeightAt_eq_weightAt]
  rfl

/-- **Generic soundness of public-matrix claim folding.** Over any integral domain `R` and
duplicate-free challenge set `S`, if any input claim `M~(r_i) ≠ v_i` is false, then the pairs
`(α, r*) ∈ S × S^n` on which the sum-check verifier accepts and the single folded root claim
`M~(r*) = v*` is true satisfy `bad.length * |S| ≤ (k - 1 + 2 n) * |S|^(n + 1)`. -/
theorem fold_public_matrix_claims_sound_domain (S : List R) (hS : S.Nodup) (n : Nat)
    (M : List Bool → R) (claims : List (PublicMatrixClaim R))
    (hlen : ∀ c ∈ claims, c.1.length = n)
    (hfalse : ∃ c ∈ claims, ¬ c.Holds M)
    (Tsum : R → List R → R) (G : R → List R → UniPoly R)
    (hinit : ∀ α, Tsum α [] = foldSum n M α claims)
    (hG : ∀ α pref x, pref.length < n → (G α pref).eval x = Tsum α (pref ++ [x]))
    (hdeg : ∀ α pref, pref.length < n → (G α pref).coeffs.length ≤ 3)
    (hsum : ∀ α pref, pref.length < n →
      Tsum α pref = add (Tsum α (pref ++ [zero])) (Tsum α (pref ++ [one])))
    (hfinal : ∀ α rStar, rStar.length = n →
      Tsum α rStar = mul (mle rStar (foldWeight α claims)) (mle rStar M))
    (P : R → List R → UniPoly R) (vStar : R → List R → R) :
    ((coinPairs S (tuples S n)).filter
        (fun p => foldAccepts claims P vStar p.1 p.2 && decide (mle p.2 M = vStar p.1 p.2))).length
        * S.length
      ≤ (claims.length - 1 + 2 * n) * S.length ^ (n + 1) := by
  have hlen' : ∀ lc ∈ claims.map ofClaim, ∀ t ∈ lc.1, t.2.length = n := by
    intro lc hlc t ht
    rcases List.mem_map.mp hlc with ⟨c, hc, rfl⟩
    rw [ofClaim_length c t ht, hlen c hc]
  have hfalse' : ∃ lc ∈ claims.map ofClaim, ¬ lc.Holds M := by
    rcases hfalse with ⟨c, hc, hbad⟩
    exact ⟨ofClaim c, List.mem_map.mpr ⟨c, hc, rfl⟩, fun h => hbad ((ofClaim_holds M c).mp h)⟩
  have hcb := claim_batch_sound S hS n M (claims.map ofClaim) hlen' hfalse' Tsum G hinit hG hdeg
    hsum hfinal P vStar
  have hfilt : (coinPairs S (tuples S n)).filter
        (fun p => foldAccepts claims P vStar p.1 p.2 && decide (mle p.2 M = vStar p.1 p.2))
      = (coinPairs S (tuples S n)).filter
        (fun p => batchAccepts (claims.map ofClaim) P vStar p.1 p.2
          && decide (mle p.2 M = vStar p.1 p.2)) := by
    apply List.filter_congr
    intro p _
    rw [foldAccepts_eq_batchAccepts]
  rw [hfilt]
  refine Nat.le_trans hcb ?_
  rw [List.length_map, Nat.pow_succ]
  have harith : ((claims.length - 1) * S.length + S.length * (n * 2)) * S.length ^ n
      = (claims.length - 1 + 2 * n) * (S.length ^ n * S.length) := by
    have h1 : S.length * (n * 2) = (2 * n) * S.length := by
      rw [Nat.mul_comm S.length, Nat.mul_comm n 2]
    rw [h1, ← Nat.add_mul, Nat.mul_assoc, Nat.mul_comm S.length (S.length ^ n)]
  exact Nat.le_of_eq harith

/-- Cancelled count form (when `0 < |S|`): at most `(k - 1 + 2 n) * |S|^n` pairs out of
`|S|^(n + 1)` survive with an accepting verifier and a true folded root claim. -/
theorem fold_public_matrix_claims_sound_count (S : List R) (hS : S.Nodup) (hpos : 0 < S.length)
    (n : Nat) (M : List Bool → R) (claims : List (PublicMatrixClaim R))
    (hlen : ∀ c ∈ claims, c.1.length = n)
    (hfalse : ∃ c ∈ claims, ¬ c.Holds M)
    (Tsum : R → List R → R) (G : R → List R → UniPoly R)
    (hinit : ∀ α, Tsum α [] = foldSum n M α claims)
    (hG : ∀ α pref x, pref.length < n → (G α pref).eval x = Tsum α (pref ++ [x]))
    (hdeg : ∀ α pref, pref.length < n → (G α pref).coeffs.length ≤ 3)
    (hsum : ∀ α pref, pref.length < n →
      Tsum α pref = add (Tsum α (pref ++ [zero])) (Tsum α (pref ++ [one])))
    (hfinal : ∀ α rStar, rStar.length = n →
      Tsum α rStar = mul (mle rStar (foldWeight α claims)) (mle rStar M))
    (P : R → List R → UniPoly R) (vStar : R → List R → R) :
    ((coinPairs S (tuples S n)).filter
        (fun p => foldAccepts claims P vStar p.1 p.2 && decide (mle p.2 M = vStar p.1 p.2))).length
      ≤ (claims.length - 1 + 2 * n) * S.length ^ n := by
  have h := fold_public_matrix_claims_sound_domain S hS n M claims hlen hfalse Tsum G hinit hG
    hdeg hsum hfinal P vStar
  rw [Nat.pow_succ, ← Nat.mul_assoc] at h
  exact Nat.le_of_mul_le_mul_right h hpos

end Sound

/-! ## `GF(2^320)` specialization (`BinExt320`, `|S| = 2^320`) -/

/-- **Soundness of `fold_public_matrix_claims` over `GF(2^320)` (`BinExt320`).**
If any input claim `M~(r_i) ≠ v_i` is false, then over all `(2^320)^(n + 1)` challenge pairs
`(α, r*) ∈ BinExt320 × BinExt320^n`, the fraction on which the folding sum-check verifier accepts
AND the single folded root claim `M~(r*) = v*` is true is at most `(k - 1 + 2 n) / 2^320`:
equivalently `bad.length * 2^320 ≤ (k - 1 + 2 n) * (2^320)^(n + 1)`. -/
theorem fold_public_matrix_claims_sound (n : Nat) (M : List Bool → BinExt320)
    (claims : List (PublicMatrixClaim BinExt320))
    (hlen : ∀ c ∈ claims, c.1.length = n)
    (hfalse : ∃ c ∈ claims, ¬ c.Holds M)
    (Tsum : BinExt320 → List BinExt320 → BinExt320)
    (G : BinExt320 → List BinExt320 → UniPoly BinExt320)
    (hinit : ∀ α, Tsum α [] = foldSum n M α claims)
    (hG : ∀ α pref x, pref.length < n → (G α pref).eval x = Tsum α (pref ++ [x]))
    (hdeg : ∀ α pref, pref.length < n → (G α pref).coeffs.length ≤ 3)
    (hsum : ∀ α pref, pref.length < n →
      Tsum α pref = add (Tsum α (pref ++ [zero])) (Tsum α (pref ++ [one])))
    (hfinal : ∀ α rStar, rStar.length = n →
      Tsum α rStar = mul (mle rStar (foldWeight α claims)) (mle rStar M))
    (P : BinExt320 → List BinExt320 → UniPoly BinExt320)
    (vStar : BinExt320 → List BinExt320 → BinExt320) :
    ((coinPairs BinExt320.elems (tuples BinExt320.elems n)).filter
        (fun p => foldAccepts claims P vStar p.1 p.2 && decide (mle p.2 M = vStar p.1 p.2))).length
        * 2 ^ 320
      ≤ (claims.length - 1 + 2 * n) * (2 ^ 320) ^ (n + 1) := by
  have h := fold_public_matrix_claims_sound_domain BinExt320.elems BinExt320.nodup_elems n M claims
    hlen hfalse Tsum G hinit hG hdeg hsum hfinal P vStar
  rwa [BinExt320.length_elems] at h

/-! ## Exact `k = 1` 0-round alignment with `crates/dsig-slab/src/carried_public.rs` -/

/-- Exact Rust verifier branch for `fold_public_matrix_claims` covering both `k = 1` (0 sum-check
rounds: checks `roundsEmpty = true ∧ foldedVal = c.2` and returns `c` directly) and `k ≥ 2`
(`n`-round degree-2 RLC sum-check via `foldAccepts`). -/
def foldAcceptsExact [LawfulIntegralDomain R] [DecidableEq R]
    (claims : List (PublicMatrixClaim R)) (roundsEmpty : Bool)
    (P : R → List R → UniPoly R) (vStar : R → List R → R)
    (α : R) (rStar : List R) : Bool :=
  match claims with
  | [c] => roundsEmpty && decide (vStar α rStar = c.2)
  | _ => !roundsEmpty && foldAccepts claims P vStar α rStar

/-- Output claim of `fold_public_matrix_claims` for all `k ≥ 1`: for `k = 1`, the single input
claim `c` itself (unchanged); for `k ≥ 2`, `(rStar, vStar α rStar)`. -/
def foldOutputClaim (claims : List (PublicMatrixClaim R))
    (vStar : R → List R → R) (α : R) (rStar : List R) : PublicMatrixClaim R :=
  match claims with
  | [c] => c
  | _ => (rStar, vStar α rStar)

/-- **Exact `k = 1` completeness and zero-error soundness**: when `claims = [c]`, the 0-round
verifier accepts iff `roundsEmpty = true` and `vStar α rStar = c.2`, and the output claim is `c`
itself (`c.Holds M ↔ (foldOutputClaim [c] ...).Holds M`), so a false input claim can NEVER produce
an accepting verifier together with a true output claim (0 bad coin pairs!). -/
theorem fold_public_matrix_claims_k1_exact [LawfulIntegralDomain R] [DecidableEq R]
    (M : List Bool → R) (c : PublicMatrixClaim R) (roundsEmpty : Bool)
    (P : R → List R → UniPoly R) (vStar : R → List R → R) (α : R) (rStar : List R) :
    (foldAcceptsExact [c] roundsEmpty P vStar α rStar = true ↔
      roundsEmpty = true ∧ vStar α rStar = c.2) ∧
    (¬ c.Holds M →
      (foldAcceptsExact [c] roundsEmpty P vStar α rStar &&
        decide ((foldOutputClaim [c] vStar α rStar).Holds M)) = false) := by
  constructor
  · simp [foldAcceptsExact]
  · intro hbad
    have hdec : decide ((foldOutputClaim [c] vStar α rStar).Holds M) = false := by
      simp [foldOutputClaim, hbad]
    simp [hdec]

/-- **Unified soundness over `GF(2^320)` for all `k ≥ 1`** (covering both the `k = 1` 0-round fast
path with `0` error and `k ≥ 2` `n`-round sum-check with `(k - 1 + 2 n) / 2^320` error). -/
theorem fold_public_matrix_claims_exact_sound (n : Nat) (M : List Bool → BinExt320)
    (claims : List (PublicMatrixClaim BinExt320)) (roundsEmpty : Bool)
    (hlen : ∀ c ∈ claims, c.1.length = n)
    (hfalse : ∃ c ∈ claims, ¬ c.Holds M)
    (Tsum : BinExt320 → List BinExt320 → BinExt320)
    (G : BinExt320 → List BinExt320 → UniPoly BinExt320)
    (hinit : ∀ α, Tsum α [] = foldSum n M α claims)
    (hG : ∀ α pref x, pref.length < n → (G α pref).eval x = Tsum α (pref ++ [x]))
    (hdeg : ∀ α pref, pref.length < n → (G α pref).coeffs.length ≤ 3)
    (hsum : ∀ α pref, pref.length < n →
      Tsum α pref = add (Tsum α (pref ++ [zero])) (Tsum α (pref ++ [one])))
    (hfinal : ∀ α rStar, rStar.length = n →
      Tsum α rStar = mul (mle rStar (foldWeight α claims)) (mle rStar M))
    (P : BinExt320 → List BinExt320 → UniPoly BinExt320)
    (vStar : BinExt320 → List BinExt320 → BinExt320) :
    ((coinPairs BinExt320.elems (tuples BinExt320.elems n)).filter
        (fun p => foldAcceptsExact claims roundsEmpty P vStar p.1 p.2 &&
          decide ((foldOutputClaim claims vStar p.1 p.2).Holds M))).length
        * 2 ^ 320
      ≤ (claims.length - 1 + 2 * n) * (2 ^ 320) ^ (n + 1) := by
  match claims with
  | [] =>
    rcases hfalse with ⟨_, hmem, _⟩
    cases hmem
  | [c] =>
    rcases hfalse with ⟨c', hmem, hbad⟩
    have hc : c' = c := by simpa using hmem
    subst c'
    have hf :
        (coinPairs BinExt320.elems (tuples BinExt320.elems n)).filter
          (fun p => foldAcceptsExact [c] roundsEmpty P vStar p.1 p.2 &&
            decide ((foldOutputClaim [c] vStar p.1 p.2).Holds M)) = [] := by
      rw [List.filter_eq_nil_iff]
      intro p _
      have hfalse_b := (fold_public_matrix_claims_k1_exact M c roundsEmpty P vStar p.1 p.2).2 hbad
      simp [hfalse_b]
    rw [hf, List.length_nil, Nat.zero_mul]
    exact Nat.zero_le _
  | c0 :: c1 :: cs =>
    cases roundsEmpty with
    | true =>
      have hf :
          (coinPairs BinExt320.elems (tuples BinExt320.elems n)).filter
            (fun p => foldAcceptsExact (c0 :: c1 :: cs) true P vStar p.1 p.2 &&
              decide ((foldOutputClaim (c0 :: c1 :: cs) vStar p.1 p.2).Holds M)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro p _
        simp [foldAcceptsExact]
      rw [hf, List.length_nil, Nat.zero_mul]
      exact Nat.zero_le _
    | false =>
      have hsub := fold_public_matrix_claims_sound n M (c0 :: c1 :: cs) hlen hfalse Tsum G hinit hG
        hdeg hsum hfinal P vStar
      have heq :
          (fun p : BinExt320 × List BinExt320 =>
            foldAcceptsExact (c0 :: c1 :: cs) false P vStar p.1 p.2 &&
              decide ((foldOutputClaim (c0 :: c1 :: cs) vStar p.1 p.2).Holds M))
          = (fun p : BinExt320 × List BinExt320 =>
            foldAccepts (c0 :: c1 :: cs) P vStar p.1 p.2 && decide (mle p.2 M = vStar p.1 p.2)) := by
        funext p
        by_cases h : mle p.2 M = vStar p.1 p.2 <;>
          simp [foldAcceptsExact, foldOutputClaim, PublicMatrixClaim.Holds, h]
      rw [heq]
      exact hsub

/-! ## Negative false-claim teeth (over `Int`)

On a concrete 2-variable public matrix `M(0,0) = 1, M(1,0) = 0, M(0,1) = 1, M(1,1) = 1`
(a `2 × 2` binary matrix). At `r_0 = [0, 0]`, `M~(r_0) = 1`; at `r_1 = [1, 1]`, `M~(r_1) = 1`;
at `r_2 = [2, 3]`, `M~(r_2) = (1 - 2)(1 - 3)·1 + 2(1 - 3)·0 + (1 - 2)·3·1 + 2·3·1 = 2 - 3 + 6 = 5`. -/

def toothMatrix : List Bool → Int
  | [false, false] => 1
  | [true, false] => 0
  | [false, true] => 1
  | [true, true] => 1
  | _ => 0

def toothHonestClaims : List (PublicMatrixClaim Int) :=
  [([0, 0], 1), ([2, 3], 5)]

/-- Second claim forged (`5 → 6`). -/
def toothFalseClaims : List (PublicMatrixClaim Int) :=
  [([0, 0], 1), ([2, 3], 6)]

/-- Delta `+4 / -4` shifted between two claims: cancels at unweighted `α = 1`, caught at `α = 5`. -/
def toothMovedClaims : List (PublicMatrixClaim Int) :=
  [([0, 0], 5), ([2, 3], 1)]

/-- Adaptive false claims `(1 + 7·2, 5 - 2)` chosen after seeing `α = 7`: cancels at `α = 7`,
caught when bound before `α` (witnessed at `α = 3`). -/
def toothLateClaims : List (PublicMatrixClaim Int) :=
  [([0, 0], 15), ([2, 3], 3)]

/-- **Honest tooth:** both claims hold on `toothMatrix` and the RLC target equals `foldSum`. -/
theorem tooth_honest_matrix_fold :
    (toothHonestClaims.all fun c => decide (mle c.1 toothMatrix = c.2)) = true ∧
      foldSum 2 toothMatrix 5 toothHonestClaims = rlc 5 (toothHonestClaims.map Prod.snd) := by
  decide

/-- **Negative false-claim tooth:** forging one public-matrix claim makes `c_1` false and breaks
the folding sum-check target at `α = 5`. -/
theorem tooth_false_matrix_claim_detected :
    (toothFalseClaims.all fun c => decide (mle c.1 toothMatrix = c.2)) = false ∧
      foldSum 2 toothMatrix 5 toothFalseClaims ≠ rlc 5 (toothFalseClaims.map Prod.snd) := by
  decide

/-- **Unweighted folding tooth:** without random `α` (`α = 1`), shifting delta between two false
claims satisfies `foldSum = rlc 1 vals`; random `α = 5` detects it. -/
theorem tooth_unweighted_fold_forges :
    (toothMovedClaims.all fun c => decide (mle c.1 toothMatrix = c.2)) = false ∧
      foldSum 2 toothMatrix 1 toothMovedClaims = rlc 1 (toothMovedClaims.map Prod.snd) ∧
      foldSum 2 toothMatrix 5 toothMovedClaims ≠ rlc 5 (toothMovedClaims.map Prod.snd) := by
  decide

/-- **Transcript-binding tooth:** false claims chosen after learning `α = 7` cancel at `α = 7`
but are caught at `α = 3`, showing why every claim must be absorbed before drawing `α`. -/
theorem tooth_late_values_cancel_at_known_alpha :
    (toothLateClaims.all fun c => decide (mle c.1 toothMatrix = c.2)) = false ∧
      foldSum 2 toothMatrix 7 toothLateClaims = rlc 7 (toothLateClaims.map Prod.snd) ∧
      foldSum 2 toothMatrix 3 toothLateClaims ≠ rlc 3 (toothLateClaims.map Prod.snd) := by
  decide

/-- **`k = 1` negative tooth:** on a single claim, a tampered `folded_val ≠ c.2` is rejected by
`foldAcceptsExact`, and a false claim stays false on `foldOutputClaim`. -/
theorem tooth_k1_zero_round_alignment :
    let c : PublicMatrixClaim Int := ([2, 3], 6)
    foldAcceptsExact [c] true (fun _ _ => ⟨[]⟩) (fun _ _ => 5) 7 [0, 0] = false ∧
    foldAcceptsExact [c] false (fun _ _ => ⟨[]⟩) (fun _ _ => 6) 7 [0, 0] = false ∧
    foldAcceptsExact [c] true (fun _ _ => ⟨[]⟩) (fun _ _ => 6) 7 [0, 0] = true ∧
    decide ((foldOutputClaim [c] (fun _ _ => 6) 7 [0, 0]).Holds toothMatrix) = false := by
  decide

#assert_std_axioms foldWeightAt_eq_weightAt
#assert_std_axioms mle_foldWeight
#assert_std_axioms foldSum_eq_rlc
#assert_std_axioms fold_public_matrix_claims_complete
#assert_std_axioms fold_public_matrix_claims_sound_domain
#assert_std_axioms fold_public_matrix_claims_sound_count
#assert_std_axioms fold_public_matrix_claims_sound
#assert_std_axioms fold_public_matrix_claims_k1_exact
#assert_std_axioms fold_public_matrix_claims_exact_sound
#assert_std_axioms tooth_honest_matrix_fold
#assert_std_axioms tooth_false_matrix_claim_detected
#assert_std_axioms tooth_unweighted_fold_forges
#assert_std_axioms tooth_late_values_cancel_at_known_alpha
#assert_std_axioms tooth_k1_zero_round_alignment

end Dsig.Spine.CarriedMatrixClaim
