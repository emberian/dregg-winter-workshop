/-
# `Dsig.Spine.ClaimBatch` — the slab's claims reduced to one before the opening

`crates/dsig-slab/src/claim_batch.rs` (used by `SlabProver::open` / `SlabVerifier::finish`
whenever there are two claims or more, and by `dsig-compress`'s Akita wrap) absorbs every claim
`m~(z_i) = v_i`, draws `η`, and runs a degree-2 sum-check of

    `Σ_{x ∈ {0,1}^n} m(x) W_η(x) = Σ_i η^i v_i`,   `W_η(x) = Σ_i η^i eq(z_i, x)`,

ending at a point `ρ` where the prover sends `e` (its claim `m~(ρ) = e`) and the verifier checks
the last round's value against `W~_η(ρ) · e`, computing `W~_η(ρ) = Σ_i η^i Π_t eq(z_{i,t}, ρ_t)`
itself. The one claim `(ρ, e)` goes to `BinPcs`.

* `batchSum_eq_rlc`: the batched sum over the cube is `Σ_i η^i m~(z_i)`, the combination of the
  true values.
* `mle_batchWeight`: the extension of `W_η` at `ρ` is the product formula the verifier computes
  (`weightAt`, the Rust's `eq_eval`).
* `claim_batch_sound`: if some claim is false, the pairs `(η, ρ)` on which the verifier accepts
  *and* the reduced claim is true number at most `((K - 1) |S| + |S| · 2n) · |S|^n / |S|` of the
  `|S| · |S|^n`: at most `K - 1` values of `η` hide the false claim (`batch_bad_challenges_le`),
  and for every other `η` the sum-check (`sumcheck_sound`) lets a false sum through to a true
  reduced claim on at most `2n` per `|S|` of its tuples. So an accepted batch carries a false
  claim into the opening except with probability `(K - 1 + 2n) / |S|`.
* Falsifiers: an unweighted sum (`η = 1`) accepts a value moved between two claims, and values
  chosen after `η` cancel (`v_0 + η d`, `v_1 - d`), which is why the Rust absorbs every claim
  before drawing `η`.

As in `sumcheck_sound` and `Dsig.Spine.WiringBlocks`, the true partial sums `Tsum` and their
round polynomials `G` are hypotheses; their endpoints are tied to the table here: `hinit` to
`batchSum` (so to the true values) and `hfinal` to `W~_η(ρ) · m~(ρ)`.
-/
import Dsig.Spine.Batch

namespace Dsig.Spine.ClaimBatch

open Dsig.Piop Dsig.Piop.Twist Dsig.Category Dsig.Spine Dsig.Crypto.RingSwitchSubfield
open CommRingOps LawfulCommRing

set_option autoImplicit false

variable {R : Type}

/-! ## The weight and the batched sum -/

/-- `eq(z, ρ) = Π_t ((1 - z_t)(1 - ρ_t) + z_t ρ_t)`, as the verifier computes it. -/
def eqPt [CommRingOps R] : List R → List R → R
  | z₀ :: z, r :: ρ => mul (add (mul (sub one z₀) (sub one r)) (mul z₀ r)) (eqPt z ρ)
  | _, _ => one

/-- The batched weight on the cube, `W_η(x) = Σ_i η^i eq(z_i, x)`. -/
def batchWeight [CommRingOps R] (η : R) (claims : List (Claim R)) (bs : List Bool) : R :=
  rlc η (claims.map fun c => eqCube c.1 bs)

/-- The verifier's `W~_η(ρ) = Σ_i η^i eq(z_i, ρ)`. -/
def weightAt [CommRingOps R] (η : R) (claims : List (Claim R)) (ρ : List R) : R :=
  rlc η (claims.map fun c => eqPt c.1 ρ)

/-- The batched sum `Σ_{y < 2^n} m(y) W_η(y)` the sum-check runs on. -/
def batchSum [LawfulIntegralDomain R] (n : Nat) (m : List Bool → R) (η : R) (claims : List (Claim R)) : R :=
  rsum (2 ^ n) (fun y => mul (m (lsbBits n y)) (batchWeight η claims (lsbBits n y)))

section Lawful

variable [LawfulIntegralDomain R]

theorem mle_zero_fn : ∀ (ρ : List R), mle ρ (fun _ => (zero : R)) = zero
  | [] => rfl
  | _ :: ρ => by
    simp only [mle, mle_zero_fn ρ]
    field_alg

theorem mle_add_fn : ∀ (ρ : List R) (f g : List Bool → R),
    mle ρ (fun bs => add (f bs) (g bs)) = add (mle ρ f) (mle ρ g)
  | [], _, _ => rfl
  | _ :: ρ, f, g => by
    simp only [mle, mle_add_fn ρ (fun bs => f (false :: bs)) (fun bs => g (false :: bs)),
      mle_add_fn ρ (fun bs => f (true :: bs)) (fun bs => g (true :: bs))]
    field_alg

theorem mle_mul_left_fn (c : R) : ∀ (ρ : List R) (f : List Bool → R),
    mle ρ (fun bs => mul c (f bs)) = mul c (mle ρ f)
  | [], _ => rfl
  | _ :: ρ, f => by
    simp only [mle, mle_mul_left_fn c ρ (fun bs => f (false :: bs)),
      mle_mul_left_fn c ρ (fun bs => f (true :: bs))]
    field_alg

/-- The extension of `eq(z, ·)` at `ρ` is the product formula. -/
theorem mle_eqCube : ∀ (z ρ : List R), z.length = ρ.length → mle ρ (eqCube z) = eqPt z ρ
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | z₀ :: z, r :: ρ, h => by
    have hl : z.length = ρ.length := by simpa using h
    have h0 : mle ρ (fun bs => eqCube (z₀ :: z) (false :: bs)) = mul (sub one z₀) (eqPt z ρ) := by
      show mle ρ (fun bs => mul (sub one z₀) (eqCube z bs)) = _
      rw [mle_mul_left_fn, mle_eqCube z ρ hl]
    have h1 : mle ρ (fun bs => eqCube (z₀ :: z) (true :: bs)) = mul z₀ (eqPt z ρ) := by
      show mle ρ (fun bs => mul z₀ (eqCube z bs)) = _
      rw [mle_mul_left_fn, mle_eqCube z ρ hl]
    simp only [mle, eqPt, h0, h1]
    field_alg

/-- `rlc` commutes with `mle`. -/
theorem mle_rlc (η : R) (ρ : List R) :
    ∀ (fs : List (List Bool → R)), mle ρ (fun bs => rlc η (fs.map fun f => f bs)) = rlc η (fs.map fun f => mle ρ f)
  | [] => mle_zero_fn ρ
  | f :: fs => by
    simp only [List.map_cons, rlc, UniPoly.evalCoeffs]
    have ih := mle_rlc η ρ fs
    unfold rlc at ih
    rw [mle_add_fn, mle_mul_left_fn, ih]

/-- **The verifier's weight is the weight's extension.** -/
theorem mle_batchWeight (η : R) (claims : List (Claim R)) (ρ : List R)
    (hlen : ∀ c ∈ claims, c.1.length = ρ.length) :
    mle ρ (batchWeight η claims) = weightAt η claims ρ := by
  have h := mle_rlc η ρ (claims.map fun c => eqCube c.1)
  simp only [List.map_map] at h
  unfold batchWeight weightAt
  have hw : (fun bs => rlc η (claims.map fun c => eqCube c.1 bs))
      = (fun bs => rlc η (List.map ((fun f => f bs) ∘ fun c => eqCube c.1) claims)) := rfl
  rw [hw, h]
  congr 1
  exact List.map_congr_left (fun c hc => mle_eqCube c.1 ρ (hlen c hc))

/-- **The batched sum is the combination of the true values.** -/
theorem batchSum_eq_rlc (n : Nat) (m : List Bool → R) (η : R) (claims : List (Claim R))
    (hlen : ∀ c ∈ claims, c.1.length = n) :
    batchSum n m η claims = rlc η (claims.map fun c => mle c.1 m) := by
  have h := rlc_rsum_scale η (2 ^ n) (fun y => m (lsbBits n y))
    (claims.map fun c y => eqCube c.1 (lsbBits n y))
  simp only [List.map_map] at h
  unfold batchSum batchWeight
  have hr : (fun y => mul (m (lsbBits n y)) (rlc η (claims.map fun c => eqCube c.1 (lsbBits n y))))
      = (fun y => mul (m (lsbBits n y))
          (rlc η (List.map ((fun w => w y) ∘ fun c y => eqCube c.1 (lsbBits n y)) claims))) := rfl
  rw [hr, ← h]
  congr 1
  refine List.map_congr_left (fun c hc => ?_)
  show rsum (2 ^ n) (fun y => mul (m (lsbBits n y)) (eqCube c.1 (lsbBits n y))) = mle c.1 m
  rw [mle_eq_rsum, hlen c hc]

end Lawful

/-! ## Soundness -/

section Sound

variable [LawfulIntegralDomain R] [DecidableEq R]

/-- The batch verifier at `(η, ρ)`: the sum-check run from `Σ_i η^i v_i` (prover strategy
`P η`) passes every round and ends at `W~_η(ρ) · e`, with `e η ρ` the reduced value the prover
sends. -/
def batchAccepts (claims : List (Claim R)) (P : R → List R → UniPoly R) (e : R → List R → R)
    (η : R) (ρ : List R) : Bool :=
  match scRun (P η) (fun _ => 2) [] (rlc η (claims.map fun c => c.2)) ρ with
  | some c => decide (c = mul (weightAt η claims ρ) (e η ρ))
  | none => false

/-- **Soundness of the claim batch.** If some claim is false, the challenge pairs `(η, ρ)` with
`ρ ∈ S^n` on which the verifier accepts and the reduced claim `m~(ρ) = e` is nevertheless true
are at most `((K - 1) |S| + |S| · 2n) · |S|^n / |S|`, `K` the number of claims. -/
theorem claim_batch_sound (S : List R) (hS : S.Nodup) (n : Nat) (m : List Bool → R)
    (claims : List (Claim R)) (hlen : ∀ c ∈ claims, c.1.length = n)
    (hfalse : ∃ c ∈ claims, ¬ c.Holds m)
    (Tsum : R → List R → R) (G : R → List R → UniPoly R)
    (hinit : ∀ η, Tsum η [] = batchSum n m η claims)
    (hG : ∀ η pref x, pref.length < n → (G η pref).eval x = Tsum η (pref ++ [x]))
    (hdeg : ∀ η pref, pref.length < n → (G η pref).coeffs.length ≤ 3)
    (hsum : ∀ η pref, pref.length < n →
      Tsum η pref = add (Tsum η (pref ++ [zero])) (Tsum η (pref ++ [one])))
    (hfinal : ∀ η ρ, ρ.length = n → Tsum η ρ = mul (mle ρ (batchWeight η claims)) (mle ρ m))
    (P : R → List R → UniPoly R) (e : R → List R → R) :
    ((coinPairs S (tuples S n)).filter
        (fun p => batchAccepts claims P e p.1 p.2 && decide (mle p.2 m = e p.1 p.2))).length * S.length
      ≤ ((claims.length - 1) * S.length + S.length * (n * 2)) * S.length ^ n := by
  have hne : (claims.map fun c => c.2) ≠ (claims.map fun c => mle c.1 m) := by
    intro heq
    obtain ⟨c, hc, hbad⟩ := hfalse
    exact hbad (List.map_inj_left.mp heq c hc).symm
  have h1 := batch_bad_challenges_le (claims.map fun c => c.2) (claims.map fun c => mle c.1 m)
    (by simp) hne S hS
  rw [List.length_map] at h1
  have h := two_stage_weighted_le S (tuples S n)
    (fun η => decide (rlc η (claims.map fun c => mle c.1 m) = rlc η (claims.map fun c => c.2)))
    (fun p => batchAccepts claims P e p.1 p.2 && decide (mle p.2 m = e p.1 p.2))
    (claims.length - 1) (n * 2) S.length h1 (fun η _ hgood => by
      have hclaim : rlc η (claims.map fun c => c.2) ≠ Tsum η [] := by
        rw [hinit, batchSum_eq_rlc n m η claims hlen]
        intro h
        rw [h] at hgood
        exact absurd hgood (by simp)
      have hsc := sumcheck_sound S hS n (fun _ => 2) (Tsum η) (G η) (hG η) (hdeg η) (hsum η) (P η)
        (rlc η (claims.map fun c => c.2)) hclaim
      rw [degSum_const _ 2 n 0 (fun _ _ => rfl)] at hsc
      refine Nat.le_trans (Nat.mul_le_mul_right S.length (length_filter_mono (tuples S n) _ _
        (fun ρ hρ hacc => ?_))) (by rw [length_tuples_eq]; exact hsc)
      have hρl := mem_tuples_length S n ρ hρ
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hacc
      obtain ⟨hacc, htrue⟩ := hacc
      unfold batchAccepts at hacc
      split at hacc
      · rename_i c hrun
        have hc := of_decide_eq_true hacc
        apply decide_eq_true
        rw [hrun, hc, hfinal η ρ hρl, mle_batchWeight η claims ρ
          (fun c hc => by rw [hlen c hc, hρl]), htrue]
      · exact absurd hacc (by decide))
  rw [length_tuples_eq] at h
  exact h

end Sound

/-! ## Falsifiers

Over `Int`, on the one-variable table `m = (3, 5)` with the claims `m~(0) = 3` and `m~(1) = 5`. -/

def falsifierTable : List Bool → Int := fun bs => if bs = [true] then 5 else 3

def falsifierClaims : List (Claim Int) := [([0], 3), ([1], 5)]

/-- `(3 + 4, 5 - 4)`: a value moved from one claim to the other. -/
def falsifierMoved : List (Claim Int) := [([0], 7), ([1], 1)]

/-- `(3 + 7 d, 5 - d)` with `d = 2`: values that cancel at `η = 7`. -/
def falsifierLate : List (Claim Int) := [([0], 3 + 7 * 2), ([1], 5 - 2)]

/-- The claims hold and the batched sum is their combination. -/
theorem falsifier_honest :
    (falsifierClaims.all fun c => decide (mle c.1 falsifierTable = c.2)) = true ∧
      batchSum 1 falsifierTable 7 falsifierClaims = rlc 7 (falsifierClaims.map fun c => c.2) := by
  decide

/-- **An unweighted sum accepts a value moved between two claims**: the moved values are false
and have the true sum at `η = 1`; at `η = 7` they do not. -/
theorem falsifier_moved_value :
    (falsifierMoved.all fun c => decide (mle c.1 falsifierTable = c.2)) = false ∧
      batchSum 1 falsifierTable 1 falsifierMoved = rlc 1 (falsifierMoved.map fun c => c.2) ∧
      batchSum 1 falsifierTable 7 falsifierMoved ≠ rlc 7 (falsifierMoved.map fun c => c.2) := by
  decide

/-- **Values chosen after `η` cancel**: at `η = 7` the late values are false and have the true
combination. Bound before `η`, they are caught at all but `K - 1 = 1` of its values (here at
`η = 3`). -/
theorem falsifier_values_after_eta :
    (falsifierLate.all fun c => decide (mle c.1 falsifierTable = c.2)) = false ∧
      batchSum 1 falsifierTable 7 falsifierLate = rlc 7 (falsifierLate.map fun c => c.2) ∧
      batchSum 1 falsifierTable 3 falsifierLate ≠ rlc 3 (falsifierLate.map fun c => c.2) := by
  decide

end Dsig.Spine.ClaimBatch
