import Dsig.Spine.Batch

/-!
# `Dsig.Spine.BinPcsBridge` — Tying `binPcsRbrError` to `binPcs_opening_sound`, and `[HKKTW26]` PoW

Closes `L7` for `BinPcs`: the uniform-shape concrete bounds of `Dsig.Spine.Batch`
were stated on `binPcsRbrError`, which nothing connected to the verifier theorem
`binPcs_opening_sound`.

1. **Bridge (`binPcsSoundnessError_le_rounds_mul_rbr`, any `BinPcsShape`).** The interactive error that
   `binPcs_opening_sound` proves for `binPcsVerifyAt`,
   `(K - 1 + 319 + 2 w + f 2^d0) / 2^320 + ((2^r + 1)/2^(r+1))^q`, is at most
   `(3 + w + f) · binPcsRbrError p K` (`w = wordVars`, `f = totalFolds`).
2. **Uniform-shape opening soundness (`uniform_binPcs_classical128_opening_sound`,
   `uniform_binPcs_qrom128_opening_sound`).** For every uniform parameter set and up to `1024`
   claims, the fraction of verifier coins on which `binPcsVerifyAt` accepts a false claim is
   `≤ 2^-184` (`classical_128`) and `≤ 2^-256` (`qrom_128`), under the same hypotheses as
   `binPcs_opening_sound`.
3. **`[HKKTW26]` pre-query PoW (`BinPcsPowSpec`).** `powBits` bits of grinding multiply the
   query-round term by `2^-powBits` classically (`pow_query_product_count`: the PoW word and the
   query coins are independent oracle outputs, and exactly a `2^-b` fraction of words pass,
   `pow_pass_count`) and by `2^-⌊powBits/2⌋` in the QROM (Grover). The
   `Classical128` rows `new_with_pow(24, 4, 4, _, powBits)` at `powBits = 20, 24, 32` need
   `queries = 189, 185, 176` (`uniform_binPcs_pow_classical128`), the `Qrom128` rows need
   `279, 277, 273` (`uniform_binPcs_pow_qrom128`), and one query fewer fails each target
   (`uniform_binPcs_pow_minimal`). `pow32_queries137_insufficient`: `137` queries at
   `powBits = 32` is far from `2^-128`. `grover_full_credit_unsound`: the query count a
   full-credit QROM accounting would select (`268` at `powBits = 20`) fails the Grover-halved
   envelope. `binPcs_pow_opening_sound` ties grinding to the verifier at any `BinPcsShape`: over
   the joint grinding words and coins, the accepting fraction is at most
   `binPcsSoundnessErrorPow p credit K` for any `credit ≤ powBits`.
4. **External "Prove-Your-Parent" PoW (`external_pow_zero_bits_replay`,
   `external_pow_fixed_rejects_zero_bits`, `external_pow_fixed_binds_header`).** If `ext` is
   absorbed only when `powBits > 0`, a `powBits = 0` proof's challenges do not depend on the
   header, so one proof verifies under every header; the deployed verifier rejects
   `external_pow.is_some() && powBits = 0` and otherwise binds the header injectively.
-/

namespace Dsig.Spine

set_option autoImplicit false

open Dsig.ConcreteSecurity

section Bridge

set_option exponentiation.threshold 2048
set_option maxRecDepth 200000

private theorem le_rbr_batch (p : BinPcsShape) (K : Nat) :
    (⟨K - 1, binPcsFieldSize, binPcsFieldSize_pos⟩ : Frac) ≤ binPcsRbrError p K := by
  exact Frac.le_trans (Whir.Frac.le_max_left _ _) (Whir.Frac.le_max_left _ _)

private theorem le_rbr_alpha (p : BinPcsShape) (K : Nat) :
    (⟨319, binPcsFieldSize, binPcsFieldSize_pos⟩ : Frac) ≤ binPcsRbrError p K := by
  exact Frac.le_trans (Whir.Frac.le_max_right _ _) (Whir.Frac.le_max_left _ _)

private theorem le_rbr_sc (p : BinPcsShape) (K : Nat) :
    (⟨2, binPcsFieldSize, binPcsFieldSize_pos⟩ : Frac) ≤ binPcsRbrError p K := by
  exact Frac.le_trans (Whir.Frac.le_max_left _ _) (Whir.Frac.le_max_right _ _)

private theorem le_rbr_query (p : BinPcsShape) (K : Nat) :
    (binPcsAgreement p.logInvRate) ^ p.queries ≤ binPcsRbrError p K := by
  exact Frac.le_trans (Dsig.Tactics.SoundnessBound.Frac.le_add_left _ _)
    (Frac.le_trans (Whir.Frac.le_max_right _ _) (Whir.Frac.le_max_right _ _))

/-- **Bridge (`binPcsSoundnessError_le_rounds_mul_rbr`).** The concrete interactive error of
`binPcs_opening_sound` is at most `3 + wordVars + totalFolds` times the per-round RBR error: one
batching round, one ring-switch round, `wordVars` sum-check rounds, `totalFolds`
correlated-agreement terms, and the query round. -/
theorem binPcsSoundnessError_le_rounds_mul_rbr (p : BinPcsShape) (K : Nat) :
    binPcsSoundnessError p K ≤
      (⟨3 + p.wordVars + p.totalFolds, 1, Nat.one_pos⟩ : Frac) * binPcsRbrError p K := by
  have h1 := le_rbr_batch p K
  have h2 := le_rbr_alpha p K
  have h3 := le_rbr_sc p K
  have h4 := le_binPcsRbrError_mca p K
  have h5 := le_rbr_query p K
  generalize binPcsRbrError p K = e at h1 h2 h3 h4 h5 ⊢
  have hdef : binPcsSoundnessError p K =
      (⟨K - 1 + 319 + 2 * p.wordVars + p.totalFolds * 2 ^ p.d0, 2 ^ 320, Nat.two_pow_pos 320⟩ : Frac) +
        (binPcsAgreement p.logInvRate) ^ p.queries := rfl
  rw [hdef]
  generalize (binPcsAgreement p.logInvRate) ^ p.queries = a at h5 ⊢
  obtain ⟨en, ed, hed⟩ := e
  obtain ⟨an, ad, had⟩ := a
  rw [Frac.le_def] at h1 h2 h3 h4 h5 ⊢
  simp only [binPcsFieldSize] at h1 h2 h3 h4 h5
  show ((K - 1 + 319 + 2 * p.wordVars + p.totalFolds * 2 ^ p.d0) * ad + an * 2 ^ 320) *
      (1 * ed) ≤ (3 + p.wordVars + p.totalFolds) * en * (2 ^ 320 * ad)
  generalize (2 : Nat) ^ 320 = F at h1 h2 h3 h4 h5 ⊢
  generalize 2 ^ p.d0 = D at h4 ⊢
  generalize p.wordVars = w
  generalize p.totalFolds = f
  have k1 := Nat.mul_le_mul_left w h3
  have k3 := Nat.mul_le_mul_left f h4
  have k4 : ((K - 1) * ed + 319 * ed + w * (2 * ed) + f * (D * ed)) * ad ≤
      ((2 + w + f) * (en * F)) * ad := by
    apply Nat.mul_le_mul_right; grind
  have k5 := Nat.mul_le_mul_left F h5
  grind

/-- `binPcsRbrError` is monotone in the number of batched claims. -/
theorem binPcsRbrError_mono_claims (p : BinPcsShape) {K₁ K₂ : Nat} (h : K₁ ≤ K₂) :
    binPcsRbrError p K₁ ≤ binPcsRbrError p K₂ := by
  refine Dsig.Tactics.SoundnessBound.Frac.max_le_iff.mpr ⟨Dsig.Tactics.SoundnessBound.Frac.max_le_iff.mpr ⟨?_, ?_⟩, ?_⟩
  · refine Frac.le_trans ?_ (Frac.le_trans (Whir.Frac.le_max_left _ _) (Whir.Frac.le_max_left _ _))
    rw [Frac.le_def]; exact Nat.mul_le_mul_right _ (Nat.sub_le_sub_right h 1)
  · exact Frac.le_trans (Whir.Frac.le_max_right _ _) (Whir.Frac.le_max_left _ _)
  · exact Whir.Frac.le_max_right _ _

/-- The number of challenge rounds of a uniform `BinPcs` shape is below `2^8`. -/
theorem rounds_lt_256 (bitVars r f q : Nat) (h : bitVars ≤ 64) :
    3 + (BinPcsSpec.mk bitVars r f q).wordVars + (BinPcsSpec.mk bitVars r f q).totalFolds ≤ 256 := by
  show 3 + (bitVars - 6) + (bitVars - 6 - 6) ≤ 256
  omega

/-- At most `256` rounds of error `≤ 2^-(k + 8)` each sum to at most `2^-k`. -/
theorem rounds_mul_twoNeg (c k : Nat) (hc : c ≤ 256) (e : Frac) (he : e ≤ Frac.twoNeg (k + 8)) :
    (⟨c, 1, Nat.one_pos⟩ : Frac) * e ≤ Frac.twoNeg k := by
  obtain ⟨en, ed, hed⟩ := e
  rw [Frac.le_def] at he ⊢
  simp only [Frac.twoNeg] at he ⊢
  show c * en * 2 ^ k ≤ 1 * (1 * ed)
  have : en * 2 ^ (k + 8) ≤ ed := by simpa using he
  rw [Nat.pow_add] at this
  have hc' : c * en * 2 ^ k ≤ 2 ^ 8 * en * 2 ^ k :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by simpa using hc))
  grind

end Bridge

section UniformOpening

open Dsig.BinField Dsig.Piop Dsig.Crypto.RingSwitchSubfield Dsig.Piop.Twist CommRingOps

/-- **Uniform-shape `Classical128` opening soundness, tied to the verifier.** Under the hypotheses of
`binPcs_opening_sound` at `p = uniformClassical128Spec bitVars` (`bitVars ≤ 64`) and with at most
`1024` claims, if any claim is false on the committed table then `binPcsVerifyAt` accepts on at
most a `2^-184` fraction of verifier coin tuples. -/
theorem uniform_binPcs_classical128_opening_sound (bitVars : Nat) (hhi : bitVars ≤ 64)
    (wTable : Nat → GF2_64) (claims : List (Claim BinExt320)) (hK : claims.length ≤ 1024)
    (hclLen : ∀ cl ∈ claims, cl.1.length = 6 + (uniformClassical128Spec bitVars).wordVars)
    (laneEvals : Nat → Nat → BinExt320)
    (ringP : BinExt320 → BinExt320 → List BinExt320 → UniPoly BinExt320)
    (finalOf : BinExt320 → BinExt320 → List BinExt320 → List BinExt320)
    (finalEval : List BinExt320 → List BinExt320 → BinExt320)
    (Tsum : BinExt320 → BinExt320 → List BinExt320 → BinExt320)
    (Gring : BinExt320 → BinExt320 → List BinExt320 → UniPoly BinExt320)
    (wEval : BinExt320 → BinExt320 → List BinExt320 → BinExt320)
    (trueP : List BinExt320 → BinExt320)
    (trueFinal : List BinExt320 → List BinExt320)
    (hT0 : ∀ η α, Tsum η α [] =
      query 320 (2 ^ (uniformClassical128Spec bitVars).wordVars)
        (fun k y => extBit (combinedHiWeight (uniformClassical128Spec bitVars).wordVars claims η y) k)
        (fun y => ofLimb0 (wTable y)) α)
    (hTfin : ∀ η α rPrime, rPrime.length = (uniformClassical128Spec bitVars).wordVars →
      Tsum η α rPrime = mul (trueP rPrime) (wEval η α rPrime))
    (hGring : ∀ η α pref r, pref.length < (uniformClassical128Spec bitVars).wordVars →
      (Gring η α pref).eval r = Tsum η α (pref ++ [r]))
    (hGdeg : ∀ η α pref, pref.length < (uniformClassical128Spec bitVars).wordVars →
      (Gring η α pref).coeffs.length ≤ 3)
    (hGsum : ∀ η α pref, pref.length < (uniformClassical128Spec bitVars).wordVars →
      Tsum η α pref = add (Tsum η α (pref ++ [zero])) (Tsum η α (pref ++ [one])))
    (hfinal : ∀ rPrime, rPrime.length = (uniformClassical128Spec bitVars).wordVars →
      finalEval (trueFinal (rPrime.take (uniformClassical128Spec bitVars).totalFolds)) (rPrime.drop (uniformClassical128Spec bitVars).totalFolds) = trueP rPrime)
    (baseFoldAccepts : BinExt320 → BinExt320 → List BinExt320 → List BinExt320 → List Nat → Bool)
    (merkleCollision : Prop)
    (hbf : ∀ η α, BCIKS20_UniqueDecodingBaseFoldSound (uniformClassical128Spec bitVars)
      (baseFoldAccepts η α) trueFinal merkleCollision)
    (hfalse : ∃ cl ∈ claims, ¬ cl.Holds (committedBitTable wTable))
    (hnocoll : ¬ merkleCollision) :
    let p := uniformClassical128Spec bitVars
    let S := BinExt320.elems
    let AllCoins := coinPairs (coinPairs S S)
      (coinPairs (tuples S p.wordVars) (words p.numFibers p.queries))
    let acc := AllCoins.filter fun c =>
      binPcsVerifyAt p claims laneEvals ringP finalOf finalEval wEval baseFoldAccepts
        c.1.1 c.1.2 c.2.1 c.2.2
    Frac.ofDiv acc.length AllCoins.length ≤ Frac.twoNeg 184 := by
  intro p S AllCoins acc
  have hsound := binPcs_opening_sound p wTable claims hclLen laneEvals ringP finalOf finalEval Tsum Gring
    wEval trueP trueFinal hT0 hTfin hGring hGdeg hGsum hfinal baseFoldAccepts merkleCollision hbf hfalse hnocoll
  have hbridge := binPcsSoundnessError_le_rounds_mul_rbr p claims.length
  have hrbr : binPcsRbrError p claims.length ≤ Frac.twoNeg 192 :=
    Frac.le_trans (binPcsRbrError_mono_claims p hK) (uniform_binPcs_classical128_sound bitVars hhi).1
  exact Frac.le_trans hsound (Frac.le_trans hbridge
    (rounds_mul_twoNeg _ 184 (rounds_lt_256 bitVars 2 3 284 hhi) _ hrbr))

/-- **Uniform-shape `Qrom128` opening soundness, tied to the verifier** (`bitVars ≤ 59`, `≤ 1024`
claims): the accepting fraction of verifier coin tuples is `≤ 2^-256`. -/
theorem uniform_binPcs_qrom128_opening_sound (bitVars : Nat) (hhi : bitVars ≤ 59)
    (wTable : Nat → GF2_64) (claims : List (Claim BinExt320)) (hK : claims.length ≤ 1024)
    (hclLen : ∀ cl ∈ claims, cl.1.length = 6 + (uniformQrom128Spec bitVars).wordVars)
    (laneEvals : Nat → Nat → BinExt320)
    (ringP : BinExt320 → BinExt320 → List BinExt320 → UniPoly BinExt320)
    (finalOf : BinExt320 → BinExt320 → List BinExt320 → List BinExt320)
    (finalEval : List BinExt320 → List BinExt320 → BinExt320)
    (Tsum : BinExt320 → BinExt320 → List BinExt320 → BinExt320)
    (Gring : BinExt320 → BinExt320 → List BinExt320 → UniPoly BinExt320)
    (wEval : BinExt320 → BinExt320 → List BinExt320 → BinExt320)
    (trueP : List BinExt320 → BinExt320)
    (trueFinal : List BinExt320 → List BinExt320)
    (hT0 : ∀ η α, Tsum η α [] =
      query 320 (2 ^ (uniformQrom128Spec bitVars).wordVars)
        (fun k y => extBit (combinedHiWeight (uniformQrom128Spec bitVars).wordVars claims η y) k)
        (fun y => ofLimb0 (wTable y)) α)
    (hTfin : ∀ η α rPrime, rPrime.length = (uniformQrom128Spec bitVars).wordVars →
      Tsum η α rPrime = mul (trueP rPrime) (wEval η α rPrime))
    (hGring : ∀ η α pref r, pref.length < (uniformQrom128Spec bitVars).wordVars →
      (Gring η α pref).eval r = Tsum η α (pref ++ [r]))
    (hGdeg : ∀ η α pref, pref.length < (uniformQrom128Spec bitVars).wordVars →
      (Gring η α pref).coeffs.length ≤ 3)
    (hGsum : ∀ η α pref, pref.length < (uniformQrom128Spec bitVars).wordVars →
      Tsum η α pref = add (Tsum η α (pref ++ [zero])) (Tsum η α (pref ++ [one])))
    (hfinal : ∀ rPrime, rPrime.length = (uniformQrom128Spec bitVars).wordVars →
      finalEval (trueFinal (rPrime.take (uniformQrom128Spec bitVars).totalFolds)) (rPrime.drop (uniformQrom128Spec bitVars).totalFolds) = trueP rPrime)
    (baseFoldAccepts : BinExt320 → BinExt320 → List BinExt320 → List BinExt320 → List Nat → Bool)
    (merkleCollision : Prop)
    (hbf : ∀ η α, BCIKS20_UniqueDecodingBaseFoldSound (uniformQrom128Spec bitVars)
      (baseFoldAccepts η α) trueFinal merkleCollision)
    (hfalse : ∃ cl ∈ claims, ¬ cl.Holds (committedBitTable wTable))
    (hnocoll : ¬ merkleCollision) :
    let p := uniformQrom128Spec bitVars
    let S := BinExt320.elems
    let AllCoins := coinPairs (coinPairs S S)
      (coinPairs (tuples S p.wordVars) (words p.numFibers p.queries))
    let acc := AllCoins.filter fun c =>
      binPcsVerifyAt p claims laneEvals ringP finalOf finalEval wEval baseFoldAccepts
        c.1.1 c.1.2 c.2.1 c.2.2
    Frac.ofDiv acc.length AllCoins.length ≤ Frac.twoNeg 256 := by
  intro p S AllCoins acc
  have hsound := binPcs_opening_sound p wTable claims hclLen laneEvals ringP finalOf finalEval Tsum Gring
    wEval trueP trueFinal hT0 hTfin hGring hGdeg hGsum hfinal baseFoldAccepts merkleCollision hbf hfalse hnocoll
  have hbridge := binPcsSoundnessError_le_rounds_mul_rbr p claims.length
  have hrbr : binPcsRbrError p claims.length ≤ Frac.twoNeg 264 :=
    Frac.le_trans (binPcsRbrError_mono_claims p hK) (uniform_binPcs_qrom128_sound bitVars hhi).1
  have hround : 3 + p.wordVars + p.totalFolds ≤ 256 := by
    show 3 + (bitVars - 6) + (bitVars - 6 - 6) ≤ 256
    omega
  exact Frac.le_trans hsound (Frac.le_trans hbridge (rounds_mul_twoNeg _ 256 hround _ hrbr))

end UniformOpening

/-! ## `[HKKTW26]` pre-query proof-of-work grinding -/

section Pow

set_option exponentiation.threshold 4096
set_option maxRecDepth 200000

/-- A `BinPcs` instance with `powBits` of pre-query grinding (`BinPcsParams::new_with_pow`). -/
structure BinPcsPowSpec where
  base : BinPcsSpec
  powBits : Nat
  deriving DecidableEq, Repr

namespace BinPcsPowSpec

/-- Challenge rounds, `+1` for the PoW round when `powBits > 0` (`pcs.rs` `challenge_rounds`). -/
def challengeRounds (p : BinPcsPowSpec) : Nat :=
  p.base.challengeRounds + (if 0 < p.powBits then 1 else 0)

end BinPcsPowSpec

/-- Per-round RBR error with the query round credited `credit` bits of PoW:
`max(batch, α, sumcheck, ((2^r + 1)/2^(r+1))^q · 2^-credit + 2^d0 / 2^320)`. -/
def binPcsRbrErrorPow (p : BinPcsShape) (credit numClaims : Nat) : Frac :=
  let tBatch : Frac := ⟨numClaims - 1, binPcsFieldSize, binPcsFieldSize_pos⟩
  let tAlpha : Frac := ⟨319, binPcsFieldSize, binPcsFieldSize_pos⟩
  let tSc : Frac := ⟨2, binPcsFieldSize, binPcsFieldSize_pos⟩
  let tQueryMca : Frac := (binPcsAgreement p.logInvRate) ^ p.queries * Frac.twoNeg credit +
    ⟨2 ^ p.d0, binPcsFieldSize, binPcsFieldSize_pos⟩
  Frac.max (Frac.max tBatch tAlpha) (Frac.max tSc tQueryMca)

/-- Interactive `BinPcs` error with `credit` bits of pre-query PoW grinding:
`(K - 1 + 319 + 2 w + f 2^d0) / 2^320 + ((2^r + 1)/2^(r+1))^q · 2^-credit`. -/
def binPcsSoundnessErrorPow (p : BinPcsShape) (credit numClaims : Nat) : Frac :=
  ⟨numClaims - 1 + 319 + 2 * p.wordVars + p.totalFolds * 2 ^ p.d0,
    binPcsFieldSize, binPcsFieldSize_pos⟩ +
  (binPcsAgreement p.logInvRate) ^ p.queries * Frac.twoNeg credit

private theorem le_rbrPow_batch (p : BinPcsShape) (credit K : Nat) :
    (⟨K - 1, binPcsFieldSize, binPcsFieldSize_pos⟩ : Frac) ≤ binPcsRbrErrorPow p credit K :=
  Frac.le_trans (Whir.Frac.le_max_left _ _) (Whir.Frac.le_max_left _ _)

private theorem le_rbrPow_alpha (p : BinPcsShape) (credit K : Nat) :
    (⟨319, binPcsFieldSize, binPcsFieldSize_pos⟩ : Frac) ≤ binPcsRbrErrorPow p credit K :=
  Frac.le_trans (Whir.Frac.le_max_right _ _) (Whir.Frac.le_max_left _ _)

private theorem le_rbrPow_sc (p : BinPcsShape) (credit K : Nat) :
    (⟨2, binPcsFieldSize, binPcsFieldSize_pos⟩ : Frac) ≤ binPcsRbrErrorPow p credit K :=
  Frac.le_trans (Whir.Frac.le_max_left _ _) (Whir.Frac.le_max_right _ _)

private theorem le_rbrPow_mca (p : BinPcsShape) (credit K : Nat) :
    (⟨2 ^ p.d0, binPcsFieldSize, binPcsFieldSize_pos⟩ : Frac) ≤ binPcsRbrErrorPow p credit K :=
  Frac.le_trans (Dsig.Tactics.SoundnessBound.Frac.le_add_right _ _)
    (Frac.le_trans (Whir.Frac.le_max_right _ _) (Whir.Frac.le_max_right _ _))

private theorem le_rbrPow_query (p : BinPcsShape) (credit K : Nat) :
    (binPcsAgreement p.logInvRate) ^ p.queries * Frac.twoNeg credit ≤ binPcsRbrErrorPow p credit K :=
  Frac.le_trans (Dsig.Tactics.SoundnessBound.Frac.le_add_left _ _)
    (Frac.le_trans (Whir.Frac.le_max_right _ _) (Whir.Frac.le_max_right _ _))

/-- `binPcsRbrErrorPow` is monotone in the number of batched claims `K`. -/
theorem binPcsRbrErrorPow_mono_claims (p : BinPcsShape) (credit : Nat) {K₁ K₂ : Nat} (h : K₁ ≤ K₂) :
    binPcsRbrErrorPow p credit K₁ ≤ binPcsRbrErrorPow p credit K₂ := by
  refine Dsig.Tactics.SoundnessBound.Frac.max_le_iff.mpr
    ⟨Dsig.Tactics.SoundnessBound.Frac.max_le_iff.mpr ⟨?_, ?_⟩, ?_⟩
  · refine Frac.le_trans ?_ (Frac.le_trans (Whir.Frac.le_max_left _ _) (Whir.Frac.le_max_left _ _))
    rw [Frac.le_def]; exact Nat.mul_le_mul_right _ (Nat.sub_le_sub_right h 1)
  · exact Frac.le_trans (Whir.Frac.le_max_right _ _) (Whir.Frac.le_max_left _ _)
  · exact Whir.Frac.le_max_right _ _

/-- **PoW Interactive-to-RBR Bridge (`binPcsSoundnessErrorPow_le_rounds_mul_rbr`)**:
`binPcsSoundnessErrorPow p credit K ≤ (3 + wordVars + totalFolds) · binPcsRbrErrorPow p credit K`. -/
theorem binPcsSoundnessErrorPow_le_rounds_mul_rbr (p : BinPcsShape) (credit K : Nat) :
    binPcsSoundnessErrorPow p credit K ≤
      (⟨3 + p.wordVars + p.totalFolds, 1, Nat.one_pos⟩ : Frac) * binPcsRbrErrorPow p credit K := by
  have h1 := le_rbrPow_batch p credit K
  have h2 := le_rbrPow_alpha p credit K
  have h3 := le_rbrPow_sc p credit K
  have h4 := le_rbrPow_mca p credit K
  have h5 := le_rbrPow_query p credit K
  generalize binPcsRbrErrorPow p credit K = e at h1 h2 h3 h4 h5 ⊢
  have hdef : binPcsSoundnessErrorPow p credit K =
      (⟨K - 1 + 319 + 2 * p.wordVars + p.totalFolds * 2 ^ p.d0, 2 ^ 320, Nat.two_pow_pos 320⟩ : Frac) +
        (binPcsAgreement p.logInvRate) ^ p.queries * Frac.twoNeg credit := rfl
  rw [hdef]
  generalize (binPcsAgreement p.logInvRate) ^ p.queries * Frac.twoNeg credit = a at h5 ⊢
  obtain ⟨en, ed, hed⟩ := e
  obtain ⟨an, ad, had⟩ := a
  rw [Frac.le_def] at h1 h2 h3 h4 h5 ⊢
  simp only [binPcsFieldSize] at h1 h2 h3 h4 h5
  show ((K - 1 + 319 + 2 * p.wordVars + p.totalFolds * 2 ^ p.d0) * ad + an * 2 ^ 320) *
      (1 * ed) ≤ (3 + p.wordVars + p.totalFolds) * en * (2 ^ 320 * ad)
  generalize (2 : Nat) ^ 320 = F at h1 h2 h3 h4 h5 ⊢
  generalize 2 ^ p.d0 = D at h4 ⊢
  generalize p.wordVars = w
  generalize p.totalFolds = f
  have k1 := Nat.mul_le_mul_left w h3
  have k3 := Nat.mul_le_mul_left f h4
  have k4 : ((K - 1) * ed + 319 * ed + w * (2 * ed) + f * (D * ed)) * ad ≤
      ((2 + w + f) * (en * F)) * ad := by
    apply Nat.mul_le_mul_right; grind
  have k5 := Nat.mul_le_mul_left F h5
  grind

/-- Classical ROM: the full `powBits` is credited. -/
def classicalPowEnvelope (p : BinPcsPowSpec) (K : Nat) : Frac :=
  classicalRomEnvelope (binPcsRbrErrorPow p.base p.powBits K)

/-- QROM: Grover search halves PoW security, so only `⌊powBits / 2⌋` is credited. -/
def qromPowEnvelope (p : BinPcsPowSpec) (K : Nat) : Frac :=
  qromEnvelope p.challengeRounds (binPcsRbrErrorPow p.base (p.powBits / 2) K)

/-- The QROM accounting a full-credit implementation would use (the pre-fix `pcs.rs`). -/
def qromPowEnvelopeFullCredit (p : BinPcsPowSpec) (K : Nat) : Frac :=
  qromEnvelope p.challengeRounds (binPcsRbrErrorPow p.base p.powBits K)

/-- `BinPcsParams::new_with_pow(24, 4, 4, target, powBits)` with `queries` queries. -/
def powRow (queries powBits : Nat) : BinPcsPowSpec := ⟨⟨24, 4, 4, queries⟩, powBits⟩

/-! ### Exact counting: a `2^-b` fraction of oracle words pass, independently of the queries -/

theorem range_mul_succ (N M : Nat) :
    List.range ((N + 1) * M) = List.range (N * M) ++ (List.range M).map (N * M + ·) := by
  rw [Nat.succ_mul, List.range_add]

theorem filter_offset_count (N M : Nat) (hM : 0 < M) :
    (((List.range M).map (N * M + ·)).filter fun w => w % M == 0).length = 1 := by
  rw [List.filter_map, List.length_map]
  have hp : ((fun w => w % M == 0) ∘ (N * M + ·)) = fun i => i % M == 0 := by
    funext i; simp [Function.comp, Nat.mul_comm N M, Nat.add_mul_mod_self_left]
  rw [hp]
  obtain ⟨M', rfl⟩ : ∃ M', M = M' + 1 := ⟨M - 1, by omega⟩
  rw [List.range_succ_eq_map, List.filter_cons]
  simp only [Nat.zero_mod, beq_self_eq_true, ↓reduceIte, List.length_cons, List.filter_map,
    List.length_map]
  have : ((List.range M').filter ((fun i => i % (M' + 1) == 0) ∘ Nat.succ)) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro i hi
    have hi' := List.mem_range.mp hi
    simp only [Function.comp, beq_iff_eq]
    rw [Nat.mod_eq_of_lt (by omega)]; omega
  rw [this]; rfl

/-- **`pow_pass_count`.** Among the `N · 2^b` words `w`, exactly `N` satisfy `w mod 2^b = 0`
(`(w & (2^b - 1)) == 0` in `pcs.rs`): a uniformly random oracle word passes with probability
exactly `2^-b`. -/
theorem pow_pass_count (N b : Nat) :
    ((List.range (N * 2 ^ b)).filter fun w => w % 2 ^ b == 0).length = N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [range_mul_succ, List.filter_append, List.length_append, ih,
      filter_offset_count N (2 ^ b) (Nat.two_pow_pos b)]

/-- **`pow_query_product_count`.** The PoW word and the query coins are independent oracle
outputs: the coin pairs on which BOTH the PoW check passes AND the query phase accepts number
exactly `#powPass · #queryAccept`, so the query-round error is multiplied by the PoW pass rate. -/
theorem pow_query_product_count {A B : Type} (Sw : List A) (Sq : List B) (powOk : A → Bool)
    (qAcc : B → Bool) :
    ((coinPairs Sw Sq).filter fun c => powOk c.1 && qAcc c.2).length =
      (Sw.filter powOk).length * (Sq.filter qAcc).length := by
  unfold coinPairs
  induction Sw with
  | nil => simp
  | cons a Sw ih =>
    rw [List.flatMap_cons, List.filter_append, List.length_append, ih, List.filter_cons]
    rw [List.filter_map, List.length_map]
    cases h : powOk a
    · have e : (Sq.filter ((fun c : A × B => powOk c.1 && qAcc c.2) ∘ fun b => (a, b))) = [] :=
        List.filter_eq_nil_iff.mpr fun b _ => by simp [Function.comp, h]
      rw [e]; simp [h]
    · have e : (Sq.filter ((fun c : A × B => powOk c.1 && qAcc c.2) ∘ fun b => (a, b))) =
          Sq.filter qAcc := List.filter_congr fun b _ => by simp [Function.comp, h]
      rw [e]; simp only [List.filter_cons, h, ↓reduceIte, List.length_cons, Nat.succ_mul]; omega

/-! ### The opening with grinding, tied to the verifier -/

section PowOpening

open Dsig.BinField Dsig.Piop Dsig.Crypto.RingSwitchSubfield Dsig.Piop.Twist CommRingOps

private theorem frac_ofDiv_pow_scale (N P m L : Nat) (hN : 0 < N) (hP : 0 < P) (hL : 0 < L) :
    Frac.ofDiv (N * m) ((N * P) * L) ≤ ⟨1, P, hP⟩ * Frac.ofDiv m L := by
  have hTotPos : 0 < (N * P) * L := Nat.mul_pos (Nat.mul_pos hN hP) hL
  have hdiv1 : Frac.ofDiv (N * m) ((N * P) * L) = ⟨N * m, (N * P) * L, hTotPos⟩ := by
    unfold Frac.ofDiv; split
    · rfl
    · next h => exact absurd hTotPos h
  have hdiv2 : Frac.ofDiv m L = ⟨m, L, hL⟩ := by
    unfold Frac.ofDiv; split
    · rfl
    · next h => exact absurd hL h
  rw [hdiv1, hdiv2, Frac.le_def]
  show (N * m) * (P * L) ≤ (1 * m) * ((N * P) * L)
  rw [Nat.one_mul]
  exact Nat.le_of_eq (by ac_rfl)

/-- Grinding of `b` bits scales the whole interactive error by `2^-b`; crediting only `c ≤ b` of
them to the query term is weaker. -/
private theorem twoNeg_mul_binPcsSoundnessError_le (p : BinPcsShape) {b c : Nat} (hcb : c ≤ b)
    (K : Nat) : Frac.twoNeg b * binPcsSoundnessError p K ≤ binPcsSoundnessErrorPow p c K := by
  unfold binPcsSoundnessError binPcsSoundnessErrorPow
  let poly : Frac := ⟨K - 1 + 319 + 2 * p.wordVars + p.totalFolds * 2 ^ p.d0,
    binPcsFieldSize, binPcsFieldSize_pos⟩
  let qterm : Frac := (binPcsAgreement p.logInvRate) ^ p.queries
  change Frac.twoNeg b * (poly + qterm) ≤ poly + qterm * Frac.twoNeg c
  obtain ⟨pn, pd, hpd⟩ := poly
  obtain ⟨qn, qd, hqd⟩ := qterm
  rw [Frac.le_def]
  simp only [Frac.twoNeg]
  change (1 * (pn * qd + qn * pd)) * (pd * (qd * 2 ^ c)) ≤
    (pn * (qd * 2 ^ c) + (qn * 1) * pd) * (2 ^ b * (pd * qd))
  have hCB : 2 ^ c ≤ 2 ^ b := Nat.pow_le_pow_right (by decide) hcb
  have hB : 1 ≤ 2 ^ b := Nat.one_le_two_pow
  generalize (2 : Nat) ^ b = B at hCB hB ⊢
  generalize (2 : Nat) ^ c = C at hCB ⊢
  have hC : C ≤ C * B := by simpa using Nat.mul_le_mul_left C hB
  calc (1 * (pn * qd + qn * pd)) * (pd * (qd * C))
      = (pn * qd * pd * qd) * C + (qn * pd * pd * qd) * C := by
        simp only [Nat.one_mul, Nat.add_mul]; ac_rfl
    _ ≤ (pn * qd * pd * qd) * (C * B) + (qn * pd * pd * qd) * B :=
        Nat.add_le_add (Nat.mul_le_mul_left _ hC) (Nat.mul_le_mul_left _ hCB)
    _ = (pn * (qd * C) + (qn * 1) * pd) * (B * (pd * qd)) := by
        simp only [Nat.mul_one, Nat.add_mul]; ac_rfl

/-- **`binPcs_pow_opening_sound`.** `binPcs_opening_sound` with `powBits` bits of pre-query
grinding, at any shape `p`: over the joint space of `N · 2^powBits` oracle words (`0 < N`) and
the verifier's coins, the words that pass the grinding check (`pow_pass_count`) and the coins on
which `binPcsVerifyAt` accepts are independent (`pow_query_product_count`), so the accepting
fraction is at most `binPcsSoundnessErrorPow p credit K` for any `credit ≤ powBits`. -/
theorem binPcs_pow_opening_sound (p : BinPcsShape) (powBits credit : Nat) (hcredit : credit ≤ powBits)
    (N : Nat) (hN : 0 < N)
    (wTable : Nat → GF2_64) (claims : List (Claim BinExt320))
    (hclLen : ∀ cl ∈ claims, cl.1.length = 6 + p.wordVars)
    (laneEvals : Nat → Nat → BinExt320)
    (ringP : BinExt320 → BinExt320 → List BinExt320 → UniPoly BinExt320)
    (finalOf : BinExt320 → BinExt320 → List BinExt320 → List BinExt320)
    (finalEval : List BinExt320 → List BinExt320 → BinExt320)
    (Tsum : BinExt320 → BinExt320 → List BinExt320 → BinExt320)
    (Gring : BinExt320 → BinExt320 → List BinExt320 → UniPoly BinExt320)
    (wEval : BinExt320 → BinExt320 → List BinExt320 → BinExt320)
    (trueP : List BinExt320 → BinExt320)
    (trueFinal : List BinExt320 → List BinExt320)
    (hT0 : ∀ η α, Tsum η α [] =
      query 320 (2 ^ p.wordVars) (fun k y => extBit (combinedHiWeight p.wordVars claims η y) k)
        (fun y => ofLimb0 (wTable y)) α)
    (hTfin : ∀ η α rPrime, rPrime.length = p.wordVars →
      Tsum η α rPrime = mul (trueP rPrime) (wEval η α rPrime))
    (hGring : ∀ η α pref r, pref.length < p.wordVars → (Gring η α pref).eval r = Tsum η α (pref ++ [r]))
    (hGdeg : ∀ η α pref, pref.length < p.wordVars → (Gring η α pref).coeffs.length ≤ 3)
    (hGsum : ∀ η α pref, pref.length < p.wordVars →
      Tsum η α pref = add (Tsum η α (pref ++ [zero])) (Tsum η α (pref ++ [one])))
    (hfinal : ∀ rPrime, rPrime.length = p.wordVars →
      finalEval (trueFinal (rPrime.take p.totalFolds)) (rPrime.drop p.totalFolds) = trueP rPrime)
    (baseFoldAccepts : BinExt320 → BinExt320 → List BinExt320 → List BinExt320 → List Nat → Bool)
    (merkleCollision : Prop)
    (hbf : ∀ η α, BCIKS20_UniqueDecodingBaseFoldSound p (baseFoldAccepts η α) trueFinal merkleCollision)
    (hfalse : ∃ cl ∈ claims, ¬ cl.Holds (committedBitTable wTable))
    (hnocoll : ¬ merkleCollision) :
    let S := BinExt320.elems
    let AllCoins := coinPairs (coinPairs S S)
      (coinPairs (tuples S p.wordVars) (words p.numFibers p.queries))
    let Sw := List.range (N * 2 ^ powBits)
    let AllCoinsPow := coinPairs Sw AllCoins
    let accPow := AllCoinsPow.filter fun c =>
      (c.1 % 2 ^ powBits == 0) &&
      binPcsVerifyAt p claims laneEvals ringP finalOf finalEval wEval baseFoldAccepts
        c.2.1.1 c.2.1.2 c.2.2.1 c.2.2.2
    Frac.ofDiv accPow.length AllCoinsPow.length ≤ binPcsSoundnessErrorPow p credit claims.length := by
  intro S AllCoins Sw AllCoinsPow accPow
  have hsound := binPcs_opening_sound p wTable claims hclLen laneEvals ringP finalOf finalEval Tsum Gring
    wEval trueP trueFinal hT0 hTfin hGring hGdeg hGsum hfinal baseFoldAccepts merkleCollision hbf hfalse hnocoll
  let qAcc := fun c : (BinExt320 × BinExt320) × (List BinExt320 × List Nat) =>
    binPcsVerifyAt p claims laneEvals ringP finalOf finalEval wEval baseFoldAccepts
      c.1.1 c.1.2 c.2.1 c.2.2
  have hprod : accPow.length = N * (AllCoins.filter qAcc).length := by
    have h1 := pow_query_product_count Sw AllCoins (fun w => w % 2 ^ powBits == 0) qAcc
    have h2 := pow_pass_count N powBits
    simpa [accPow, AllCoinsPow, Sw, h2] using h1
  have hlen : AllCoinsPow.length = (N * 2 ^ powBits) * AllCoins.length := by
    simp [AllCoinsPow, Sw, length_coinPairs]
  have hApos : 0 < AllCoins.length := by
    change 0 < (coinPairs (coinPairs S S)
      (coinPairs (tuples S p.wordVars) (words p.numFibers p.queries))).length
    rw [length_coinPairs, length_coinPairs, length_coinPairs, length_tuples_eq, length_words]
    have hSlen : S.length = 2 ^ 320 := BinExt320.length_elems
    rw [hSlen]
    have h2pos : 0 < 2 := Nat.zero_lt_succ 1
    have hQpos : 0 < 2 ^ 320 := Nat.pow_pos h2pos
    have hfib : 0 < p.numFibers ^ p.queries := Nat.pow_pos (Nat.pow_pos h2pos)
    exact Nat.mul_pos (Nat.mul_pos hQpos hQpos) (Nat.mul_pos (Nat.pow_pos hQpos) hfib)
  have hfrac : Frac.ofDiv accPow.length AllCoinsPow.length ≤
      Frac.twoNeg powBits * Frac.ofDiv (AllCoins.filter qAcc).length AllCoins.length := by
    rw [hprod, hlen]
    exact frac_ofDiv_pow_scale N (2 ^ powBits) (AllCoins.filter qAcc).length AllCoins.length
      hN (Nat.pow_pos (Nat.zero_lt_succ 1)) hApos
  have hstep1 : Frac.twoNeg powBits * Frac.ofDiv (AllCoins.filter qAcc).length AllCoins.length ≤
      Frac.twoNeg powBits * binPcsSoundnessError p claims.length :=
    frac_mul_le_mul (Frac.le_refl _) hsound
  exact Frac.le_trans hfrac (Frac.le_trans hstep1
    (twoNeg_mul_binPcsSoundnessError_le p hcredit claims.length))

end PowOpening

/-! ### Uniform shapes with grinding: `new_with_pow(24, 4, 4, _, powBits)` -/

/-- **`Classical128` with PoW (`pcs.rs` `new_with_pow(24, 4, 4, Classical128, b)`).** -/
theorem uniform_binPcs_pow_classical128 :
    classicalPowEnvelope (powRow 189 20) 1024 ≤ Frac.twoNeg 128 ∧
    classicalPowEnvelope (powRow 185 24) 1024 ≤ Frac.twoNeg 128 ∧
    classicalPowEnvelope (powRow 176 32) 1024 ≤ Frac.twoNeg 128 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel

/-- **`Qrom128` with Grover-halved PoW (`pcs.rs` `new_with_pow(24, 4, 4, Qrom128, b)`).** -/
theorem uniform_binPcs_pow_qrom128 :
    qromPowEnvelope (powRow 279 20) 1024 ≤ Frac.twoNeg 128 ∧
    qromPowEnvelope (powRow 277 24) 1024 ≤ Frac.twoNeg 128 ∧
    qromPowEnvelope (powRow 273 32) 1024 ≤ Frac.twoNeg 128 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel

/-- **Minimality.** One query fewer misses the target on every row (matching the `pcs.rs`
search, which returns the least passing `q`). -/
theorem uniform_binPcs_pow_minimal :
    ¬ classicalPowEnvelope (powRow 188 20) 1024 ≤ Frac.twoNeg 128 ∧
    ¬ classicalPowEnvelope (powRow 184 24) 1024 ≤ Frac.twoNeg 128 ∧
    ¬ classicalPowEnvelope (powRow 175 32) 1024 ≤ Frac.twoNeg 128 ∧
    ¬ qromPowEnvelope (powRow 278 20) 1024 ≤ Frac.twoNeg 128 ∧
    ¬ qromPowEnvelope (powRow 276 24) 1024 ≤ Frac.twoNeg 128 ∧
    ¬ qromPowEnvelope (powRow 272 32) 1024 ≤ Frac.twoNeg 128 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- **`137` queries at `powBits = 32` is insufficient** for `Classical128` (and for `Qrom128`):
the accounting's count is `176`. -/
theorem pow32_queries137_insufficient :
    ¬ classicalPowEnvelope (powRow 137 32) 1024 ≤ Frac.twoNeg 128 ∧
    ¬ qromPowEnvelope (powRow 137 32) 1024 ≤ Frac.twoNeg 128 := by
  constructor <;> decide +kernel

/-- **Grover separation (`grover_full_credit_unsound`).** Crediting the full `powBits = 20` under
the QROM certifies `268` queries; the Grover-halved envelope at `268` queries is above `2^-128`,
so full credit would ship parameters `11` queries short of `Qrom128`. -/
theorem grover_full_credit_unsound :
    qromPowEnvelopeFullCredit (powRow 268 20) 1024 ≤ Frac.twoNeg 128 ∧
    ¬ qromPowEnvelope (powRow 268 20) 1024 ≤ Frac.twoNeg 128 := by
  constructor <;> decide +kernel

/-! ### External ("Prove-Your-Parent") PoW header binding -/

/-- Transcript state after the PoW phase (`pcs.rs` `verify_inner`) for a transcript `st` and an
optional external PoW header `ext`. `fixed = true` is the deployed verifier
(`external_pow.is_some() && pow_bits == 0` is rejected, otherwise `ext` is absorbed);
`fixed = false` is the pre-fix verifier, which absorbed `ext` only when `pow_bits > 0`.
`none` means rejection. Query challenges are a function of this state. -/
def extPowState (fixed : Bool) (powBits : Nat) (st : List Nat) : Option (List Nat) → Option (List Nat)
  | none => some st
  | some e => if powBits = 0 then (if fixed then none else some st) else some (st ++ e)

/-- **Cross-header replay without the fix (`external_pow_zero_bits_replay`).** With
`powBits = 0`, the pre-fix verifier's state, hence every query challenge and the accept decision,
is identical for any two headers: a proof made for one parent header verifies under every other. -/
theorem external_pow_zero_bits_replay (st e₁ e₂ : List Nat) :
    extPowState false 0 st (some e₁) = extPowState false 0 st (some e₂) ∧
      (e₁ ≠ e₂ → ∃ s, extPowState false 0 st (some e₁) = some s ∧
        extPowState false 0 st (some e₂) = some s) := by
  refine ⟨rfl, fun _ => ⟨st, rfl, rfl⟩⟩

/-- The deployed verifier rejects an external header when `powBits = 0`. -/
theorem external_pow_fixed_rejects_zero_bits (st e : List Nat) :
    extPowState true 0 st (some e) = none := rfl

/-- **Header binding (`external_pow_fixed_binds_header`).** With `powBits > 0` the deployed
verifier's post-PoW state determines the header: two headers giving the same state are equal, so
(for an injective oracle) distinct headers get distinct challenges. -/
theorem external_pow_fixed_binds_header (powBits : Nat) (hb : 0 < powBits) (st e₁ e₂ : List Nat)
    (h : extPowState true powBits st (some e₁) = extPowState true powBits st (some e₂)) :
    e₁ = e₂ := by
  simp only [extPowState, Nat.pos_iff_ne_zero.mp hb, ↓reduceIte, Option.some.injEq] at h
  exact List.append_cancel_left h

end Pow

/--
info: [IACR-AUDIT PASS] Dsig.Spine.binPcsSoundnessError_le_rounds_mul_rbr | axioms: std | vacuity: clean | prop_hyps: 0 | pred_hyps: [none]
[IACR-AUDIT PASS] Dsig.Spine.uniform_binPcs_classical128_opening_sound | axioms: std | vacuity: clean | prop_hyps: 12 | pred_hyps: [Dsig.Crypto.RingSwitchSubfield.ofLimb0, Dsig.Crypto.RingSwitchSubfield.query, Dsig.Piop.UniPoly.eval, Dsig.Spine.BCIKS20_UniqueDecodingBaseFoldSound, Dsig.Spine.BinPcsSpec.toShape, Dsig.Spine.BinPcsSpec.totalFolds, Dsig.Spine.BinPcsSpec.wordVars, Dsig.Spine.Claim.Holds, Dsig.Spine.combinedHiWeight, Dsig.Spine.committedBitTable, Dsig.Spine.extBit, Dsig.Spine.uniformClassical128Spec, param:Gring, param:Tsum, param:baseFoldAccepts, param:finalEval, param:merkleCollision, param:trueFinal, param:trueP, param:wEval, param:wTable]
[IACR-AUDIT PASS] Dsig.Spine.uniform_binPcs_qrom128_opening_sound | axioms: std | vacuity: clean | prop_hyps: 12 | pred_hyps: [Dsig.Crypto.RingSwitchSubfield.ofLimb0, Dsig.Crypto.RingSwitchSubfield.query, Dsig.Piop.UniPoly.eval, Dsig.Spine.BCIKS20_UniqueDecodingBaseFoldSound, Dsig.Spine.BinPcsSpec.toShape, Dsig.Spine.BinPcsSpec.totalFolds, Dsig.Spine.BinPcsSpec.wordVars, Dsig.Spine.Claim.Holds, Dsig.Spine.combinedHiWeight, Dsig.Spine.committedBitTable, Dsig.Spine.extBit, Dsig.Spine.uniformQrom128Spec, param:Gring, param:Tsum, param:baseFoldAccepts, param:finalEval, param:merkleCollision, param:trueFinal, param:trueP, param:wEval, param:wTable]
[IACR-AUDIT PASS] Dsig.Spine.binPcs_pow_opening_sound | axioms: std | vacuity: clean | prop_hyps: 12 | pred_hyps: [Dsig.Crypto.RingSwitchSubfield.ofLimb0, Dsig.Crypto.RingSwitchSubfield.query, Dsig.Piop.UniPoly.eval, Dsig.Spine.BCIKS20_UniqueDecodingBaseFoldSound, Dsig.Spine.BinPcsShape.totalFolds, Dsig.Spine.BinPcsShape.wordVars, Dsig.Spine.Claim.Holds, Dsig.Spine.combinedHiWeight, Dsig.Spine.committedBitTable, Dsig.Spine.extBit, param:Gring, param:Tsum, param:baseFoldAccepts, param:finalEval, param:merkleCollision, param:trueFinal, param:trueP, param:wEval, param:wTable]
[IACR-AUDIT PASS] Dsig.Spine.pow_pass_count | axioms: std | vacuity: clean | prop_hyps: 0 | pred_hyps: [none]
[IACR-AUDIT PASS] Dsig.Spine.pow_query_product_count | axioms: std | vacuity: clean | prop_hyps: 0 | pred_hyps: [none]
[IACR-AUDIT PASS] Dsig.Spine.uniform_binPcs_pow_classical128 | axioms: std | vacuity: clean | prop_hyps: 0 | pred_hyps: [none]
[IACR-AUDIT PASS] Dsig.Spine.uniform_binPcs_pow_qrom128 | axioms: std | vacuity: clean | prop_hyps: 0 | pred_hyps: [none]
[IACR-AUDIT PASS] Dsig.Spine.uniform_binPcs_pow_minimal | axioms: std | vacuity: clean | prop_hyps: 0 | pred_hyps: [none]
[IACR-AUDIT PASS] Dsig.Spine.pow32_queries137_insufficient | axioms: std | vacuity: clean | prop_hyps: 0 | pred_hyps: [none]
[IACR-AUDIT PASS] Dsig.Spine.grover_full_credit_unsound | axioms: std | vacuity: clean | prop_hyps: 0 | pred_hyps: [none]
[IACR-AUDIT PASS] Dsig.Spine.external_pow_zero_bits_replay | axioms: std | vacuity: clean | prop_hyps: 0 | pred_hyps: [none]
[IACR-AUDIT PASS] Dsig.Spine.external_pow_fixed_binds_header | axioms: std | vacuity: clean | prop_hyps: 2 | pred_hyps: [Dsig.Spine.extPowState]
-/
#guard_msgs in
#audit_iacr_theorems [
  binPcsSoundnessError_le_rounds_mul_rbr,
  uniform_binPcs_classical128_opening_sound,
  uniform_binPcs_qrom128_opening_sound,
  binPcs_pow_opening_sound,
  pow_pass_count,
  pow_query_product_count,
  uniform_binPcs_pow_classical128,
  uniform_binPcs_pow_qrom128,
  uniform_binPcs_pow_minimal,
  pow32_queries137_insufficient,
  grover_full_credit_unsound,
  external_pow_zero_bits_replay,
  external_pow_fixed_binds_header
]

end Dsig.Spine
