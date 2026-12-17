/-
# `Dsig.Spine.ClaimBatch` — the slab's claims reduced to one before the opening

`crates/dsig-slab/src/claim_batch.rs` (used by `SlabProver::open` / `SlabVerifier::finish`
whenever there are two claims or more or the layout is tiled, and by `dsig-compress`'s OuterLab71
wrap) proves *linear claims* `Σ_k c_k ⟨m, w_k⟩ = v` on the committed table `m`, each weight
`w` in product form, one pair `(a_t, b_t)` per variable:

    `w(x) = Π_t (x_t ? b_t : a_t)`,   `⟨m, w⟩ = Σ_x m(x) w(x)`.

With the pairs `(1 - z_t, z_t)` the weight is `eq(z, ·)` and `⟨m, w⟩ = m~(z)` (`wval_eqPairs`), so a
plain claim `m~(z) = v` is a linear claim of one term (`ofClaim`, `ofClaim_holds`); a tiled
layout's logical claim is the linear claim of its pieces (`Dsig.Spine.Tiling`); and pairs
`(1, X^(2^t))` on the six bit-in-word variables weigh a word as a `GF(2^64)` element. The batch
absorbs every claim, draws `η`, and runs a degree-2 sum-check of

    `Σ_{x ∈ {0,1}^n} m(x) K_η(x) = Σ_i η^i v_i`,   `K_η(x) = Σ_i η^i Σ_k c_ik w_ik(x)`,

ending at a point `ρ` where the prover sends `e` (its claim `m~(ρ) = e`) and the verifier checks
the last round's value against `K~_η(ρ) · e`, computing
`K~_η(ρ) = Σ_i η^i Σ_k c_ik Π_t ((1 - ρ_t) a_ikt + ρ_t b_ikt)` itself (`Term::weight_at`). The one
claim `(ρ, e)` goes to `BinPcs`.

* `batchSum_eq_rlc`: the batched sum over the cube is `Σ_i η^i Σ_k c_ik ⟨m, w_ik⟩`, the
  combination of the true values.
* `mle_batchWeight`: the extension of `K_η` at `ρ` is the product formula the verifier computes.
* `claim_batch_sound`: if some claim is false, the pairs `(η, ρ)` on which the verifier accepts
  *and* the reduced claim is true number at most `((K - 1) |S| + |S| · 2n) · |S|^n / |S|` of the
  `|S| · |S|^n`: at most `K - 1` values of `η` hide the false claim (`batch_bad_challenges_le`),
  and for every other `η` the sum-check (`sumcheck_sound`) lets a false sum through to a true
  reduced claim on at most `2n` per `|S|` of its tuples. So an accepted batch carries a false
  claim into the opening except with probability `(K - 1 + 2n) / |S|`.
* Falsifiers: an unweighted sum (`η = 1`) accepts a value moved between two claims; values
  chosen after `η` cancel (`v_0 + η d`, `v_1 - d`), which is why the Rust absorbs every claim
  before drawing `η`; and a claim's coefficients are part of it (dropping them changes its true
  value).

The sum-check is the one of `Dsig.Spine.HonestRounds` (`honest_sumcheck_sound`) on the tables
`y ↦ K_η(lsbBits y)` and `y ↦ m(lsbBits y)`, whose extensions at `ρ` are `K~_η(ρ)` and `m~(ρ)`
(`mle_eq_twist`): the honest round polynomials are defined there, not assumed.
-/
import Dsig.Spine.Batch
import Dsig.Spine.HonestRounds

namespace Dsig.Spine.ClaimBatch

open Dsig.Piop Dsig.Category Dsig.Spine Dsig.Crypto.RingSwitchSubfield
open Dsig.Piop.Twist hiding mle
open CommRingOps LawfulCommRing

set_option autoImplicit false

variable {R : Type}

/-! ## Weights and linear claims -/

/-- A weight in product form: one pair `(a, b)` per variable, `w(x) = Π_t (x_t ? b_t : a_t)`. -/
abbrev Weight (R : Type) := List (R × R)

/-- A linear claim: its terms `(c_k, w_k)` and the claimed value of `Σ_k c_k ⟨m, w_k⟩`. -/
abbrev LinClaim (R : Type) := List (R × Weight R) × R

/-- The weight on the cube. -/
def weightCube [CommRingOps R] : Weight R → List Bool → R
  | [], _ => one
  | _ :: _, [] => zero
  | (a, _) :: w, false :: bs => mul a (weightCube w bs)
  | (_, b) :: w, true :: bs => mul b (weightCube w bs)

/-- `Π_t ((1 - ρ_t) a_t + ρ_t b_t)`, the weight's extension at `ρ` as the verifier computes it. -/
def weightPt [CommRingOps R] : Weight R → List R → R
  | (a, b) :: w, r :: ρ => mul (add (mul (sub one r) a) (mul r b)) (weightPt w ρ)
  | _, _ => one

/-- `⟨m, w⟩ = Σ_x m(x) w(x)`. -/
def wval [CommRingOps R] : Weight R → (List Bool → R) → R
  | [], t => t []
  | (a, b) :: w, t => add (mul a (wval w (fun bs => t (false :: bs)))) (mul b (wval w (fun bs => t (true :: bs))))

/-- The pairs of `eq(z, ·)`. -/
def eqPairs [CommRingOps R] (z : List R) : Weight R := z.map fun r => (sub one r, r)

/-- `Σ_k c_k ⟨m, w_k⟩`. -/
def termsVal [CommRingOps R] (m : List Bool → R) : List (R × Weight R) → R
  | [] => zero
  | (c, w) :: ts => add (mul c (wval w m)) (termsVal m ts)

/-- `Σ_k c_k w_k` on the cube. -/
def termsCube [CommRingOps R] : List (R × Weight R) → List Bool → R
  | [], _ => zero
  | (c, w) :: ts, bs => add (mul c (weightCube w bs)) (termsCube ts bs)

/-- `Σ_k c_k w~_k(ρ)`. -/
def termsPt [CommRingOps R] : List (R × Weight R) → List R → R
  | [], _ => zero
  | (c, w) :: ts, ρ => add (mul c (weightPt w ρ)) (termsPt ts ρ)

/-- A linear claim is true of the table `m`. -/
def LinClaim.Holds [CommRingOps R] (m : List Bool → R) (c : LinClaim R) : Prop := termsVal m c.1 = c.2

instance [CommRingOps R] [DecidableEq R] (m : List Bool → R) (c : LinClaim R) : Decidable (c.Holds m) := by
  unfold LinClaim.Holds; infer_instance

/-- A plain claim `m~(z) = v` as the linear claim of one term `1 · ⟨m, eq(z, ·)⟩`. -/
def ofClaim [CommRingOps R] (c : Claim R) : LinClaim R := ([(one, eqPairs c.1)], c.2)

/-- `eq(z, ρ) = Π_t ((1 - z_t)(1 - ρ_t) + z_t ρ_t)`, as the verifier of a plain claim computes it. -/
def eqPt [CommRingOps R] : List R → List R → R
  | z₀ :: z, r :: ρ => mul (add (mul (sub one z₀) (sub one r)) (mul z₀ r)) (eqPt z ρ)
  | _, _ => one

/-! ## The weight and the batched sum -/

/-- The batched weight on the cube, `K_η(x) = Σ_i η^i Σ_k c_ik w_ik(x)`. -/
def batchWeight [CommRingOps R] (η : R) (claims : List (LinClaim R)) (bs : List Bool) : R :=
  rlc η (claims.map fun c => termsCube c.1 bs)

/-- The verifier's `K~_η(ρ) = Σ_i η^i Σ_k c_ik w~_ik(ρ)`. -/
def weightAt [CommRingOps R] (η : R) (claims : List (LinClaim R)) (ρ : List R) : R :=
  rlc η (claims.map fun c => termsPt c.1 ρ)

/-- The batched sum `Σ_{y < 2^n} m(y) K_η(y)` the sum-check runs on. -/
def batchSum [LawfulIntegralDomain R] (n : Nat) (m : List Bool → R) (η : R) (claims : List (LinClaim R)) : R :=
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

theorem mle_sub_fn : ∀ (ρ : List R) (f g : List Bool → R),
    mle ρ (fun bs => sub (f bs) (g bs)) = sub (mle ρ f) (mle ρ g)
  | [], _, _ => rfl
  | _ :: ρ, f, g => by
    simp only [mle, mle_sub_fn ρ (fun bs => f (false :: bs)) (fun bs => g (false :: bs)),
      mle_sub_fn ρ (fun bs => f (true :: bs)) (fun bs => g (true :: bs))]
    field_alg

/-- **The extension of a table on bit strings is the extension of the table read at
little-endian indices** (`Dsig.Piop.Twist.mle`, which binds the low variable first). -/
theorem mle_eq_twist : ∀ (ρ : List R) (t : List Bool → R),
    mle ρ t = Twist.mle (fun y => t (lsbBits ρ.length y)) ρ
  | [], _ => rfl
  | r :: ρ, t => by
    have ih := mle_eq_twist ρ
      (fun bs => add (t (false :: bs)) (mul r (sub (t (true :: bs)) (t (false :: bs)))))
    have hfold : foldLow (fun y => t (lsbBits (ρ.length + 1) y)) r
        = fun y => add (t (false :: lsbBits ρ.length y))
            (mul r (sub (t (true :: lsbBits ρ.length y)) (t (false :: lsbBits ρ.length y)))) := by
      funext y
      simp only [foldLow, lsbBits_even, lsbBits_odd]
    show _ = Twist.mle (foldLow (fun y => t (lsbBits (ρ.length + 1) y)) r) ρ
    rw [hfold, ← ih, mle_add_fn ρ (fun bs => t (false :: bs)),
      mle_mul_left_fn r ρ (fun bs => sub (t (true :: bs)) (t (false :: bs))),
      mle_sub_fn ρ (fun bs => t (true :: bs)) (fun bs => t (false :: bs))]
    rfl

/-- The extension of a product weight at `ρ` is the product formula. -/
theorem mle_weightCube : ∀ (w : Weight R) (ρ : List R), w.length = ρ.length → mle ρ (weightCube w) = weightPt w ρ
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | (a, b) :: w, r :: ρ, h => by
    have hl : w.length = ρ.length := by simpa using h
    have h0 : mle ρ (fun bs => weightCube ((a, b) :: w) (false :: bs)) = mul a (weightPt w ρ) := by
      show mle ρ (fun bs => mul a (weightCube w bs)) = _
      rw [mle_mul_left_fn, mle_weightCube w ρ hl]
    have h1 : mle ρ (fun bs => weightCube ((a, b) :: w) (true :: bs)) = mul b (weightPt w ρ) := by
      show mle ρ (fun bs => mul b (weightCube w bs)) = _
      rw [mle_mul_left_fn, mle_weightCube w ρ hl]
    simp only [mle, weightPt, h0, h1]
    field_alg

theorem mle_termsCube (ρ : List R) : ∀ (ts : List (R × Weight R)), (∀ t ∈ ts, t.2.length = ρ.length) →
    mle ρ (termsCube ts) = termsPt ts ρ
  | [], _ => mle_zero_fn ρ
  | (c, w) :: ts, h => by
    have hw : w.length = ρ.length := h (c, w) (by simp)
    have hts : ∀ t ∈ ts, t.2.length = ρ.length := fun t ht => h t (by simp [ht])
    show mle ρ (fun bs => add (mul c (weightCube w bs)) (termsCube ts bs)) = _
    rw [mle_add_fn, mle_mul_left_fn, mle_weightCube w ρ hw, mle_termsCube ρ ts hts]
    rfl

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
theorem mle_batchWeight (η : R) (claims : List (LinClaim R)) (ρ : List R)
    (hlen : ∀ c ∈ claims, ∀ t ∈ c.1, t.2.length = ρ.length) :
    mle ρ (batchWeight η claims) = weightAt η claims ρ := by
  have h := mle_rlc η ρ (claims.map fun c => termsCube c.1)
  simp only [List.map_map] at h
  unfold batchWeight weightAt
  have hw : (fun bs => rlc η (claims.map fun c => termsCube c.1 bs))
      = (fun bs => rlc η (List.map ((fun f => f bs) ∘ fun c => termsCube c.1) claims)) := rfl
  rw [hw, h]
  congr 1
  exact List.map_congr_left (fun c hc => mle_termsCube ρ c.1 (hlen c hc))

/-- `⟨m, w⟩` as a sum over the cube. -/
theorem wval_eq_rsum : ∀ (w : Weight R) (m : List Bool → R),
    wval w m = rsum (2 ^ w.length) (fun y => mul (m (lsbBits w.length y)) (weightCube w (lsbBits w.length y)))
  | [], m => by
    show m [] = add zero (mul (m []) one)
    field_alg
  | (a, b) :: w, m => by
    rw [List.length_cons, wval,
      show 2 ^ (w.length + 1) = 2 * 2 ^ w.length by rw [Nat.pow_succ]; omega,
      rsum_even_odd, wval_eq_rsum w (fun bs => m (false :: bs)),
      wval_eq_rsum w (fun bs => m (true :: bs)), ← rsum_mul_left, ← rsum_mul_left]
    congr 1
    · refine rsum_congr (2 ^ w.length) _ _ fun y _ => ?_
      rw [lsbBits_even, weightCube]; field_alg
    · refine rsum_congr (2 ^ w.length) _ _ fun y _ => ?_
      rw [lsbBits_odd, weightCube]; field_alg

theorem rsum_zero_fn : ∀ (n : Nat), rsum n (fun _ => (zero : R)) = zero
  | 0 => rfl
  | n + 1 => by
    show add (rsum n _) zero = zero
    rw [rsum_zero_fn n, add_zero]

/-- A linear claim's true value as a sum over the cube of its weight. -/
theorem termsVal_eq_rsum (n : Nat) (m : List Bool → R) : ∀ (ts : List (R × Weight R)),
    (∀ t ∈ ts, t.2.length = n) →
    termsVal m ts = rsum (2 ^ n) (fun y => mul (m (lsbBits n y)) (termsCube ts (lsbBits n y)))
  | [], _ => by
    show zero = rsum (2 ^ n) (fun y => mul (m (lsbBits n y)) zero)
    rw [rsum_congr (2 ^ n) (fun y => mul (m (lsbBits n y)) zero) (fun _ => zero)
      (fun y _ => LawfulCommRing.mul_zero _), rsum_zero_fn]
  | (c, w) :: ts, h => by
    have hw : w.length = n := h (c, w) (by simp)
    have hts : ∀ t ∈ ts, t.2.length = n := fun t ht => h t (by simp [ht])
    show add (mul c (wval w m)) (termsVal m ts) = _
    rw [wval_eq_rsum, hw, termsVal_eq_rsum n m ts hts, ← rsum_mul_left, ← rsum_add_fn]
    refine rsum_congr (2 ^ n) _ _ fun y _ => ?_
    show _ = mul _ (add (mul c (weightCube w _)) (termsCube ts _))
    field_alg

/-- **The batched sum is the combination of the true values.** -/
theorem batchSum_eq_rlc (n : Nat) (m : List Bool → R) (η : R) (claims : List (LinClaim R))
    (hlen : ∀ c ∈ claims, ∀ t ∈ c.1, t.2.length = n) :
    batchSum n m η claims = rlc η (claims.map fun c => termsVal m c.1) := by
  have h := rlc_rsum_scale η (2 ^ n) (fun y => m (lsbBits n y))
    (claims.map fun c y => termsCube c.1 (lsbBits n y))
  simp only [List.map_map] at h
  unfold batchSum batchWeight
  have hr : (fun y => mul (m (lsbBits n y)) (rlc η (claims.map fun c => termsCube c.1 (lsbBits n y))))
      = (fun y => mul (m (lsbBits n y))
          (rlc η (List.map ((fun w => w y) ∘ fun c y => termsCube c.1 (lsbBits n y)) claims))) := rfl
  rw [hr, ← h]
  congr 1
  refine List.map_congr_left (fun c hc => ?_)
  show rsum (2 ^ n) (fun y => mul (m (lsbBits n y)) (termsCube c.1 (lsbBits n y))) = termsVal m c.1
  exact (termsVal_eq_rsum n m c.1 (hlen c hc)).symm

/-- The pairs of `eq(z, ·)` weigh the table to its extension at `z`. -/
theorem wval_eqPairs : ∀ (z : List R) (m : List Bool → R), wval (eqPairs z) m = mle z m
  | [], _ => rfl
  | r :: z, m => by
    show add (mul (sub one r) (wval (eqPairs z) _)) (mul r (wval (eqPairs z) _)) = _
    rw [wval_eqPairs z, wval_eqPairs z]
    simp only [mle]
    field_alg

/-- The product formula of `eq`'s pairs is the plain claim's `eq(z, ρ)`. -/
theorem weightPt_eqPairs : ∀ (z ρ : List R), weightPt (eqPairs z) ρ = eqPt z ρ
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | z₀ :: z, r :: ρ => by
    show mul (add (mul (sub one r) (sub one z₀)) (mul r z₀)) (weightPt (eqPairs z) ρ) = _
    rw [weightPt_eqPairs z ρ]
    simp only [eqPt]
    field_alg

/-- A plain claim holds exactly when its linear claim does. -/
theorem ofClaim_holds (m : List Bool → R) (c : Claim R) : (ofClaim c).Holds m ↔ c.Holds m := by
  unfold LinClaim.Holds Claim.Holds ofClaim
  show add (mul one (wval (eqPairs c.1) m)) zero = c.2 ↔ _
  rw [wval_eqPairs, LawfulCommRing.one_mul, add_zero]

theorem ofClaim_length (c : Claim R) : ∀ t ∈ (ofClaim c).1, t.2.length = c.1.length := by
  intro t ht
  simp only [ofClaim, List.mem_singleton] at ht
  subst ht
  simp [eqPairs]

theorem rsum_eq_sumTo (f : Nat → R) : ∀ k, rsum k f = sumTo f k
  | 0 => rfl
  | k + 1 => by
    show add (rsum k f) (f k) = add (sumTo f k) (f k)
    rw [rsum_eq_sumTo f k]

/-- The batched sum as the sum of the two tables the sum-check runs on. -/
theorem batchSum_eq_sumTo (n : Nat) (m : List Bool → R) (η : R) (claims : List (LinClaim R)) :
    batchSum n m η claims
      = sumTo (fun y => mul (batchWeight η claims (lsbBits n y)) (m (lsbBits n y))) (2 ^ n) := by
  unfold batchSum
  rw [rsum_eq_sumTo]
  exact sumTo_congr _ (fun y _ => mul_comm _ _)

end Lawful

/-! ## Soundness -/

section Sound

variable [LawfulIntegralDomain R] [DecidableEq R]

/-- The batch verifier at `(η, ρ)`: the sum-check run from `Σ_i η^i v_i` (prover strategy
`P η`) passes every round and ends at `K~_η(ρ) · e`, with `e η ρ` the reduced value the prover
sends. -/
def batchAccepts (claims : List (LinClaim R)) (P : R → List R → UniPoly R) (e : R → List R → R)
    (η : R) (ρ : List R) : Bool :=
  match scRun (P η) (fun _ => 2) [] (rlc η (claims.map fun c => c.2)) ρ with
  | some c => decide (c = mul (weightAt η claims ρ) (e η ρ))
  | none => false

/-- **Soundness of the claim batch.** If some linear claim is false, the challenge pairs
`(η, ρ)` with `ρ ∈ S^n` on which the verifier accepts and the reduced claim `m~(ρ) = e` is
nevertheless true are at most `((K - 1) |S| + |S| · 2n) · |S|^n / |S|`, `K` the number of claims.
Hypotheses: `hS` (the challenge set has no repeats), `hlen` (every weight has `n` pairs) and
`hfalse`; the prover strategy `P` and its reduced values `e` are arbitrary. -/
theorem claim_batch_sound (S : List R) (hS : S.Nodup) (n : Nat) (m : List Bool → R)
    (claims : List (LinClaim R)) (hlen : ∀ c ∈ claims, ∀ t ∈ c.1, t.2.length = n)
    (hfalse : ∃ c ∈ claims, ¬ c.Holds m)
    (P : R → List R → UniPoly R) (e : R → List R → R) :
    ((coinPairs S (tuples S n)).filter
        (fun p => batchAccepts claims P e p.1 p.2 && decide (mle p.2 m = e p.1 p.2))).length * S.length
      ≤ ((claims.length - 1) * S.length + S.length * (n * 2)) * S.length ^ n := by
  have hne : (claims.map fun c => c.2) ≠ (claims.map fun c => termsVal m c.1) := by
    intro heq
    obtain ⟨c, hc, hbad⟩ := hfalse
    exact hbad (List.map_inj_left.mp heq c hc).symm
  have h1 := batch_bad_challenges_le (claims.map fun c => c.2) (claims.map fun c => termsVal m c.1)
    (by simp) hne S hS
  rw [List.length_map] at h1
  have h := two_stage_weighted_le S (tuples S n)
    (fun η => decide (rlc η (claims.map fun c => termsVal m c.1) = rlc η (claims.map fun c => c.2)))
    (fun p => batchAccepts claims P e p.1 p.2 && decide (mle p.2 m = e p.1 p.2))
    (claims.length - 1) (n * 2) S.length h1 (fun η _ hgood => by
      have hclaim : rlc η (claims.map fun c => c.2)
          ≠ sumTo (fun y => mul (batchWeight η claims (lsbBits n y)) (m (lsbBits n y))) (2 ^ n) := by
        rw [← batchSum_eq_sumTo, batchSum_eq_rlc n m η claims hlen]
        intro h
        rw [h] at hgood
        exact absurd hgood (by simp)
      have hsc := HonestRounds.honest_sumcheck_sound S hS n
        (fun y => batchWeight η claims (lsbBits n y)) (fun y => m (lsbBits n y)) (P η)
        (rlc η (claims.map fun c => c.2)) hclaim
      rw [Nat.mul_comm 2 n] at hsc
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
        rw [hrun, hc, ← hρl, ← mle_eq_twist, ← mle_eq_twist, mle_batchWeight η claims ρ
          (fun c hc t ht => by rw [hlen c hc t ht, hρl]), htrue]
      · exact absurd hacc (by decide))
  rw [length_tuples_eq] at h
  exact h

end Sound

/-! ## Falsifiers

Over `Int`, on the one-variable table `m = (3, 5)` with the plain claims `m~(0) = 3` and
`m~(1) = 5` as linear claims. -/

def falsifierTable : List Bool → Int := fun bs => if bs = [true] then 5 else 3

def falsifierClaims : List (LinClaim Int) := [ofClaim ([0], 3), ofClaim ([1], 5)]

/-- `(3 + 4, 5 - 4)`: a value moved from one claim to the other. -/
def falsifierMoved : List (LinClaim Int) := [ofClaim ([0], 7), ofClaim ([1], 1)]

/-- `(3 + 7 d, 5 - d)` with `d = 2`: values that cancel at `η = 7`. -/
def falsifierLate : List (LinClaim Int) := [ofClaim ([0], 3 + 7 * 2), ofClaim ([1], 5 - 2)]

/-- The claims hold and the batched sum is their combination. -/
theorem falsifier_honest :
    (falsifierClaims.all fun c => decide (termsVal falsifierTable c.1 = c.2)) = true ∧
      batchSum 1 falsifierTable 7 falsifierClaims = rlc 7 (falsifierClaims.map fun c => c.2) := by
  decide

/-- **An unweighted sum accepts a value moved between two claims**: the moved values are false
and have the true sum at `η = 1`; at `η = 7` they do not. -/
theorem falsifier_moved_value :
    (falsifierMoved.all fun c => decide (termsVal falsifierTable c.1 = c.2)) = false ∧
      batchSum 1 falsifierTable 1 falsifierMoved = rlc 1 (falsifierMoved.map fun c => c.2) ∧
      batchSum 1 falsifierTable 7 falsifierMoved ≠ rlc 7 (falsifierMoved.map fun c => c.2) := by
  decide

/-- **Values chosen after `η` cancel**: at `η = 7` the late values are false and have the true
combination. Bound before `η`, they are caught at all but `K - 1 = 1` of its values (here at
`η = 3`). -/
theorem falsifier_values_after_eta :
    (falsifierLate.all fun c => decide (termsVal falsifierTable c.1 = c.2)) = false ∧
      batchSum 1 falsifierTable 7 falsifierLate = rlc 7 (falsifierLate.map fun c => c.2) ∧
      batchSum 1 falsifierTable 3 falsifierLate ≠ rlc 3 (falsifierLate.map fun c => c.2) := by
  decide

/-- `2 m~(0) + 3 m~(1) = 21`: a linear claim of two terms. -/
def falsifierLinear : LinClaim Int := ([(2, eqPairs [0]), (3, eqPairs [1])], 21)

/-- **A claim's coefficients are part of it**: the two-term claim holds, and with its
coefficients dropped the same value is false (the true value is `3 + 5 = 8`); so a view whose
terms lose their coefficients refuses the honest proof (Rust `Dropped`). A weight that is not
`eq`'s is a claim too: the pair `(1, 10)` weighs the table to `3 + 10 · 5`. -/
theorem falsifier_dropped_coefficients :
    falsifierLinear.Holds falsifierTable ∧
      termsVal falsifierTable (falsifierLinear.1.map fun t => (1, t.2)) = 8 ∧
      ¬ LinClaim.Holds falsifierTable ((falsifierLinear.1.map fun t => (1, t.2)), falsifierLinear.2) ∧
      wval [(1, 10)] falsifierTable = 53 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide

end Dsig.Spine.ClaimBatch
