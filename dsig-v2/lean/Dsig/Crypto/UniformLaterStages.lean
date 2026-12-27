-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Crypto.UniformShippedBridge
import Dsig.Crypto.FiberPads
import Dsig.Spine.UniformZkFoldedBank
import Dsig.Spine.BinPcsVerifyEval

/-!
# `Dsig.Crypto.UniformLaterStages` — Stage-0 Verifier Link & Stage-1-to-Later-Stages Determinism

Establishes two load-bearing pieces directly from `Dsig.Spine.BinPcsVerify`'s own definitions
and `Dsig.Crypto.OpeningShipped` / `Dsig.Crypto.FiberPads`:

1. **Stage-0 honest fold prover & verifier `claimGo` link (`stage0Run`, `stage0PfOf`, `stage0RoundW`,
   `stage0PfOf_hpfLanes`, `stage0PfOf_hpfSum`, `stage0PfOf_hpfTerms`, `stage0PfOf_hstageEnd`):**
   - Models the exact `f0` stage-0 affine fold rounds of `pcs.rs` (`fold_round`, `times_y_odd_ext`)
     on `p₀(c) = ofLimb0 (mobius (f0 + rb) (codeWord f0 rb x) c)` and the public ring-switch +
     folded-bank weight table `w₀` (whose Möbius transpose equals `sigmaOf + η * wordTrue`).
   - Proves the exact round-by-round `BinPcsVerify.claimGo` invariant (`affNext_foldRound_eq_dot`),
     the novel-basis `times_y` polynomial identity (`lchEvalFrom_timesY`), and the `f0`-round
     affine fold identity (`stage0Fold_limb_eq_stage`) tying the `2^rb + 1` folded stage-1
     coefficients to `OpeningShipped.stage`.
   - Applies `OpeningShipped.basis_coeffs_zero_of_roots` on `2^rb + 1 ≤ 2^(D - f0)` distinct
     folded coset points to discharge `ShippedZku1Context.{hpfLanes, hpfSum, hpfTerms, hstageEnd}`
     purely from Lean's definitions.

2. **Later stages (`LaterStagesOut`, `LaterStageCoins`, `laterStagesOf`,
   `honestLaterStages_eq_of_stage_eq`, `honestPowNonce_eq_of_stage_eq`):**
   - Shows from `Dsig.Spine.BinPcsVerify` and the prover order (`pcs.rs::open_pre_and_post`,
     `pcs_reduced.rs::reduce`) that `inner_roots`, `sumcheck[f0 .. wordVars)`,
     `fold_terms[f0 .. totalFolds)`, `final_coeffs`, `openings[1..]` (elided `ext` fibers and
     inner Merkle siblings), and single-stage `FiberWire::Reduced` pivot columns depend **only**
     on `(stage1Poly, publicWeights, laterCoins)` — never on witness data, mask banks, or stage-0
     unopened leaves.
   - Explicitly names what else the non-interactive Fiat–Shamir prover reads:
     * `pow_nonce` (`apply_pow(t, row.powBits)`): in the non-interactive prover, `t` absorbed
       `commitment.root` (stage-0 Merkle root); once the post-root transcript `tPostRoot` is fixed
       (fixed-coin HVZK), `pow_nonce` is also determined by `(stage1Poly, earlyMessages, coins,
       tPostRoot)` (`honestPowNonce_eq_of_stage_eq`).
     * `wStage1`: the stage-0 folded weight table, determined solely by public
       `(B.point, η, α, wcTerms, rsFold[0..f0])` (`runFoldRounds_wCur_eq`), never by the witness
       or `WordClaim.value`.
     * `commitment.root` and `openings[0].siblings`: outside `ShippedZku1View`, covered by the
       random-oracle / QROM Merkle assumption.
     * `canopies`: empty (`[]`) for `Everyday80` (`OpeningEncoding::Merged`).
-/

namespace Dsig.Crypto.UniformLaterStages

set_option autoImplicit false

open Dsig.BinField Dsig.Piop CommRingOps LawfulCommRing
open Dsig.Crypto.RingSwitchSubfield (ofLimb0 rsum phi query row sigma query_eq_sigma_row ind)
open Dsig.Crypto.CosetZkBaseFold (gf64StdBasis gf2_64_two_eq_zero mobius mobius_involution
  mobius_add mobius_succ_low mobius_succ_high normSubspacePoly normNovelBasis lchEval
  psum_split pprod_split subspacePoly_zero_eq subspacePoly_vanishes_on_subspace)
open Dsig.Crypto.CosetPads (Independent normKappa foldedBasis foldedBasis_independent
  codeBasis codeBasis_eq_foldedBasis gf64_independent basis_norm_ne_zero
  subspacePoly_succ_char_two subspacePoly_add
  folded_affinePt normCoord_folded)
open Dsig.Crypto.OpeningShipped (flat tableIndex tableIndex_eq codeIndex codeIndex_eq
  codeword codeword_rows lchEval_mobius stage rowRead twiddleBasis inv_ne_zero'
  basis_coeffs_zero_of_roots)
open Dsig.Crypto.PadsInterpolation (subspacePoly affinePt affinePt_ne_of_ne novelBasis
  novelBasis_eq_basis pprod_ne_zero mul_ne_zero' basis subspacePt subspacePt_eq_psum)
open Dsig.Crypto.ZkSumcheckChar2 (psum psum_congr psum_add psum_mul_left pprod pprod_congr)
open Dsig.Crypto.UniformShippedBridge (Table BatchInputs codeWord codePointList shippedLaneEval
  shippedLanes shippedLanes_eq_packedRow roundElemOf shippedRounds row_pool5_spend_everyday80
  row_flow_admit_everyday80)
open Dsig.Crypto.UniformZkWholeProofHvzk.PadRows (rows f0 gamma)
open Dsig.Crypto.UniformZkWholeProofHvzk.BankRow (rowBits)
open Dsig.ConcreteSecurity.BinPcsPlan (Row)
open Dsig.Spine.BinPcsVerify (E Bytes Proof Opening MerkleSuite Transcript Subspaces
  mulG twBases twiddle point bitRev fcLayer finalCodeword foldPair foldFiber
  hashLeafExt hashNode dedupSorted chunks fill wordVars totalFolds d0
  claimGo sigmaOf laneEvalsOf qOf eOf add_self)
open Dsig.Spine.BinPcsVerifyEval (rsum_congr' rsum_add' rsum_mul' rsum_zero' rsum_comm
  rsum_single ofLimb0_add ofLimb0_mul ofLimb0_one mulG_eq)
open Dsig.Emit.Duplex (Permutation)

/-! ## 1. Basic `BinExt320`, `GF2_64` & Bit Helpers -/

private theorem ext320_twice (a : E) : add a a = zero := add_self a

private theorem ofLimb0_zero : (ofLimb0 (0 : GF2_64) : E) = zero := by
  apply Dsig.Spine.extBit_inj
  intro k _
  rw [Dsig.Spine.extBit_ofLimb0, Dsig.Spine.extBit_zero]
  change (decide (k < 64) && (0 : Nat).testBit k) = false
  simp [Nat.zero_testBit]

private theorem ofLimb0_add' (a b : GF2_64) :
    (ofLimb0 (a + b) : E) = add (ofLimb0 a) (ofLimb0 b) := ofLimb0_add a b

private theorem ofLimb0_mul' (a b : GF2_64) :
    (ofLimb0 (a * b) : E) = mul (ofLimb0 a) (ofLimb0 b) := ofLimb0_mul a b

private theorem ofLimb0_one' : (ofLimb0 (1 : GF2_64) : E) = one := ofLimb0_one

private theorem ofLimb0_psum (f : Nat → GF2_64) :
    ∀ n, (ofLimb0 (psum n f) : E) = rsum n (fun i => ofLimb0 (f i))
  | 0 => ofLimb0_zero
  | n + 1 => by
    simp only [psum, rsum]
    rw [ofLimb0_add', ofLimb0_psum f n]

private theorem coeff_zero_ext (l : Nat) : coeff (zero : E).val l = 0 := by
  match l with
  | 0 | 1 | 2 | 3 | 4 => rfl
  | l + 5 => rfl

private theorem coeff_add_ext (a b : E) (l : Nat) :
    coeff (add a b).val l = coeff a.val l + coeff b.val l := by
  exact coeff_padd a.val b.val l

private theorem coeff_rsum (f : Nat → E) (l : Nat) :
    ∀ n, coeff (rsum n f).val l = psum n (fun i => coeff (f i).val l)
  | 0 => coeff_zero_ext l
  | n + 1 => by
    simp only [rsum, psum]
    rw [coeff_add_ext, coeff_rsum f l n]

private theorem coeff_mul_ofLimb0 (c : GF2_64) (a : E) (l : Nat) :
    coeff (mul (ofLimb0 c) a).val l = c * coeff a.val l := by
  rw [← mulG_eq]
  unfold mulG
  rcases a with ⟨xs, hlen⟩
  change xs.length = 5 at hlen
  rcases xs with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | ⟨x4, xs⟩⟩⟩⟩⟩ <;> simp at hlen
  subst hlen
  match l with
  | 0 | 1 | 2 | 3 | 4 => simp [coeff]; exact LawfulCommRing.mul_comm _ _
  | l + 5 => simp [coeff]; exact (LawfulCommRing.mul_zero c).symm

private theorem rsum_even_odd' (m : Nat) (f : Nat → E) :
    rsum (2 * m) f = rsum m (fun j => add (f (2 * j)) (f (2 * j + 1))) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by omega]
    simp only [rsum]
    rw [ih, add_assoc]

private theorem rsum_pow_succ_split (m : Nat) (f : Nat → E) :
    rsum (2 ^ (m + 1)) f = rsum (2 ^ m) (fun j => add (f (2 * j)) (f (2 * j + 1))) := by
  rw [Nat.pow_succ, Nat.mul_comm]
  exact rsum_even_odd' (2 ^ m) f

private theorem rsum_split' (a b : Nat) (f : Nat → E) :
    rsum (a + b) f = add (rsum a f) (rsum b (fun i => f (a + i))) := by
  induction b with
  | zero => simp [rsum, add_zero]
  | succ b ih =>
    rw [show a + (b + 1) = (a + b) + 1 from rfl, rsum, ih, rsum, add_assoc]

private theorem lowZeroBitsGo_two_pow : ∀ (fuel m : Nat), m < fuel →
    Dsig.Spine.UniformZkByteCodec.lowZeroBitsGo fuel (2 ^ m) = m
  | 0, _, h => by omega
  | fuel + 1, 0, _ => by simp [Dsig.Spine.UniformZkByteCodec.lowZeroBitsGo]
  | fuel + 1, m + 1, h => by
    unfold Dsig.Spine.UniformZkByteCodec.lowZeroBitsGo
    have hmod : 2 ^ (m + 1) % 2 = 0 := by rw [Nat.pow_succ]; omega
    have hdiv : 2 ^ (m + 1) / 2 = 2 ^ m := by rw [Nat.pow_succ]; exact Nat.mul_div_cancel _ (by decide)
    simp only [hmod, show ¬ (0 : Nat) = 1 by decide, ↓reduceIte, hdiv,
      lowZeroBitsGo_two_pow fuel m (by omega)]
    omega

private theorem trailingZerosNat_two_pow {m : Nat} (hm : m < 64) :
    Dsig.Spine.UniformZkByteCodec.trailingZerosNat (2 ^ m) = m := by
  unfold Dsig.Spine.UniformZkByteCodec.trailingZerosNat
  have hne : 2 ^ m ≠ 0 := Nat.ne_of_gt (Nat.two_pow_pos m)
  simp only [hne, ↓reduceIte]
  exact lowZeroBitsGo_two_pow 64 m hm

private theorem lowZeroBitsGo_two_pow_add : ∀ (fuel m k : Nat), m < fuel → 0 < k → k < 2 ^ m →
    Dsig.Spine.UniformZkByteCodec.lowZeroBitsGo fuel (2 ^ m + k) =
      Dsig.Spine.UniformZkByteCodec.lowZeroBitsGo fuel k
  | 0, _, _, h, _, _ => by omega
  | fuel + 1, 0, k, _, hk0, hk => by simp at hk; omega
  | fuel + 1, m + 1, k, h, hk0, hk => by
    unfold Dsig.Spine.UniformZkByteCodec.lowZeroBitsGo
    have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [Nat.pow_succ, Nat.mul_comm]
    have hmod : (2 ^ (m + 1) + k) % 2 = k % 2 := by rw [hpow, Nat.mul_add_mod]
    rw [hmod]
    by_cases hodd : k % 2 = 1
    · simp [hodd]
    · simp only [hodd, ↓reduceIte]
      have hdiv : (2 ^ (m + 1) + k) / 2 = 2 ^ m + k / 2 := by
        rw [hpow, Nat.mul_add_div (by decide)]
      rw [hdiv, lowZeroBitsGo_two_pow_add fuel m (k / 2) (by omega) (by omega) (by rw [hpow] at hk; omega)]

private theorem trailingZerosNat_two_pow_add {m k : Nat} (hm : m < 64) (hk0 : 0 < k) (hk : k < 2 ^ m) :
    Dsig.Spine.UniformZkByteCodec.trailingZerosNat (2 ^ m + k) =
      Dsig.Spine.UniformZkByteCodec.trailingZerosNat k := by
  unfold Dsig.Spine.UniformZkByteCodec.trailingZerosNat
  have h1 : 2 ^ m + k ≠ 0 := by omega
  have h2 : k ≠ 0 := by omega
  simp only [h1, h2, ↓reduceIte]
  exact lowZeroBitsGo_two_pow_add 64 m k hm hk0 hk

private theorem lowZeroBitsGo_lt : ∀ (fuel m k : Nat), m < fuel → 0 < k → k < 2 ^ m →
    Dsig.Spine.UniformZkByteCodec.lowZeroBitsGo fuel k < m
  | 0, _, _, h, _, _ => by omega
  | fuel + 1, 0, k, _, hk0, hk => by simp at hk; omega
  | fuel + 1, m + 1, k, h, hk0, hk => by
    unfold Dsig.Spine.UniformZkByteCodec.lowZeroBitsGo
    by_cases hodd : k % 2 = 1
    · simp only [hodd, ↓reduceIte]; omega
    · simp only [hodd, ↓reduceIte]
      have hk' : k / 2 < 2 ^ m := by rw [Nat.pow_succ] at hk; omega
      have ih := lowZeroBitsGo_lt fuel m (k / 2) (by omega) (by omega) hk'
      omega

private theorem trailingZerosNat_lt {m k : Nat} (hm : m < 64) (hk0 : 0 < k) (hk : k < 2 ^ m) :
    Dsig.Spine.UniformZkByteCodec.trailingZerosNat k < m := by
  unfold Dsig.Spine.UniformZkByteCodec.trailingZerosNat
  simp only [show k ≠ 0 by omega, ↓reduceIte]
  exact lowZeroBitsGo_lt 64 m k hm hk0 hk

private theorem lowZeroBitsGo_dvd : ∀ (fuel k : Nat), 0 < k →
    2 ^ Dsig.Spine.UniformZkByteCodec.lowZeroBitsGo fuel k ∣ k
  | 0, _, _ => by simp [Dsig.Spine.UniformZkByteCodec.lowZeroBitsGo]
  | fuel + 1, k, hk => by
    unfold Dsig.Spine.UniformZkByteCodec.lowZeroBitsGo
    by_cases hodd : k % 2 = 1
    · simp [hodd]
    · simp only [hodd, ↓reduceIte]
      have ih := lowZeroBitsGo_dvd fuel (k / 2) (by omega)
      generalize Dsig.Spine.UniformZkByteCodec.lowZeroBitsGo fuel (k / 2) = r at ih ⊢
      rw [Nat.add_comm 1, Nat.pow_succ]
      obtain ⟨q, hq⟩ := ih
      refine ⟨q, ?_⟩
      have hk2 : k = 2 * (k / 2) := by omega
      calc k = 2 * (k / 2) := hk2
        _ = 2 * (2 ^ r * q) := by rw [hq]
        _ = 2 ^ r * 2 * q := by
          rw [Nat.mul_comm 2, Nat.mul_assoc, Nat.mul_comm q 2, ← Nat.mul_assoc]

private theorem two_pow_trailingZeros_add_le {m k : Nat} (hm : m < 64) (hk0 : 0 < k) (hk : k < 2 ^ m) :
    k + 2 ^ Dsig.Spine.UniformZkByteCodec.trailingZerosNat k - 1 < 2 ^ m := by
  let r := Dsig.Spine.UniformZkByteCodec.trailingZerosNat k
  have hr : r < m := trailingZerosNat_lt hm hk0 hk
  have hdvd : 2 ^ r ∣ k := by
    dsimp only [r, Dsig.Spine.UniformZkByteCodec.trailingZerosNat]
    simp only [show k ≠ 0 by omega, ↓reduceIte]
    exact lowZeroBitsGo_dvd 64 k hk0
  obtain ⟨q, hq⟩ := hdvd
  have hq_lt : q < 2 ^ (m - r) := by
    have hpow : 2 ^ r * 2 ^ (m - r) = 2 ^ m := by rw [← Nat.pow_add, Nat.add_sub_cancel' (Nat.le_of_lt hr)]
    rw [hq, ← hpow] at hk
    exact Nat.lt_of_mul_lt_mul_left hk
  have hmul : (q + 1) * 2 ^ r ≤ 2 ^ m := by
    have h1 : q + 1 ≤ 2 ^ (m - r) := hq_lt
    have h2 := Nat.mul_le_mul_right (2 ^ r) h1
    rwa [Nat.mul_comm (2 ^ (m - r)), ← Nat.pow_add, Nat.add_sub_cancel' (Nat.le_of_lt hr)] at h2
  have hpos : 0 < 2 ^ r := Nat.two_pow_pos r
  rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm q, ← hq] at hmul
  change k + 2 ^ r - 1 < 2 ^ m
  omega

/-! ## 2. Möbius Transpose & Ring-Switching / Word-Claim Initial Inner Product -/

/-- Dual (transpose) Möbius transform over `{0, 1}^m`:
`mobiusTranspose m f y = ∑_{S < 2^m, (y &&& S) = y} f S`. -/
def mobiusTranspose (m : Nat) (f : Nat → E) (y : Nat) : E :=
  rsum (2 ^ m) fun S => if (y &&& S) == y then f S else zero

/-- Exact duality between `mobius` on `GF2_64` words and `mobiusTranspose` on `BinExt320` weights. -/
theorem rsum_mobius_transpose (m : Nat) (P : Nat → GF2_64) (f : Nat → E) :
    rsum (2 ^ m) (fun S => mul (ofLimb0 (mobius m P S)) (f S)) =
      rsum (2 ^ m) (fun y => mul (ofLimb0 (P y)) (mobiusTranspose m f y)) := by
  have hL : rsum (2 ^ m) (fun S => mul (ofLimb0 (mobius m P S)) (f S)) =
      rsum (2 ^ m) (fun S => rsum (2 ^ m) (fun y =>
        if (y &&& S) == y then mul (ofLimb0 (P y)) (f S) else zero)) := by
    apply rsum_congr' (2 ^ m)
    intro S _
    unfold mobius
    rw [ofLimb0_psum, mul_comm, ← rsum_mul' (f S)]
    apply rsum_congr' (2 ^ m)
    intro y _
    cases (y &&& S) == y
    · simp [ofLimb0_zero, mul_zero]
    · simp [mul_comm]
  rw [hL, rsum_comm]
  apply rsum_congr' (2 ^ m)
  intro y _
  unfold mobiusTranspose
  rw [← rsum_mul' (ofLimb0 (P y))]
  apply rsum_congr' (2 ^ m)
  intro S _
  cases (y &&& S) == y <;> simp [mul_zero]

/-- Applying `mobius` on the left and `mobiusTranspose` on the right cancels in characteristic 2. -/
theorem rsum_mobius_dot_transpose (m : Nat) (P : Nat → GF2_64) (g : Nat → E) :
    rsum (2 ^ m) (fun S => mul (ofLimb0 (mobius m P S)) (mobiusTranspose m g S)) =
      rsum (2 ^ m) (fun y => mul (ofLimb0 (P y)) (g y)) := by
  rw [← rsum_mobius_transpose m (mobius m P) g]
  apply rsum_congr' (2 ^ m)
  intro S hS
  rw [mobius_involution gf2_64_two_eq_zero m P S hS]

/-- Ring-switching `F_2`-linear map `φ_α(e) = ∑_{k < 320} bit_k(e) · α^k`. -/
def phiOf (α e : E) : E := phi 320 (Dsig.Spine.extBit e) α

/-- Pointwise word-claim weight at code index `y`. -/
def wordPointWeight (terms : List (Nat × E)) (y : Nat) : E :=
  terms.foldl (fun acc (pos, wt) => if pos = y then add acc wt else acc) zero

private theorem wordPointWeight_cons (pos : Nat) (wt : E) (terms : List (Nat × E)) (y : Nat) :
    wordPointWeight ((pos, wt) :: terms) y =
      add (if pos = y then wt else zero) (wordPointWeight terms y) := by
  have go : ∀ (ts : List (Nat × E)) (init : E),
      ts.foldl (fun acc (p, w) => if p = y then add acc w else acc) init =
        add init (ts.foldl (fun acc (p, w) => if p = y then add acc w else acc) zero) := by
    intro ts
    induction ts with
    | nil => intro init; simp [add_zero]
    | cons t ts ih =>
      intro init
      obtain ⟨p, w⟩ := t
      simp only [List.foldl_cons]
      rw [ih, ih (if p = y then add zero w else zero)]
      by_cases hp : p = y
      · simp only [hp, ↓reduceIte, zero_add, add_assoc]
      · simp only [hp, ↓reduceIte, zero_add]
  unfold wordPointWeight
  simp only [List.foldl_cons]
  rw [go terms]
  by_cases hp : pos = y <;> simp [hp, zero_add]

theorem rsum_wordPointWeight (m : Nat) (P : Nat → GF2_64) :
    ∀ (terms : List (Nat × E)),
      (∀ t ∈ terms, t.1 < 2 ^ m) →
      rsum (2 ^ m) (fun y => mul (ofLimb0 (P y)) (wordPointWeight terms y)) =
        Dsig.Spine.wordTrue P terms
  | [], _ => by
    unfold wordPointWeight Dsig.Spine.wordTrue
    simp only [List.foldl_nil]
    rw [rsum_congr' (2 ^ m) (fun _ _ => mul_zero _), rsum_zero']
  | (pos, wt) :: terms, hlt => by
    have hpos : pos < 2 ^ m := hlt (pos, wt) List.mem_cons_self
    have hrest : ∀ t ∈ terms, t.1 < 2 ^ m := fun t ht => hlt t (List.mem_cons_of_mem _ ht)
    have hsplit : rsum (2 ^ m) (fun y => mul (ofLimb0 (P y)) (wordPointWeight ((pos, wt) :: terms) y)) =
        add (rsum (2 ^ m) (fun y => mul (ofLimb0 (P y)) (if pos = y then wt else zero)))
            (rsum (2 ^ m) (fun y => mul (ofLimb0 (P y)) (wordPointWeight terms y))) := by
      rw [← rsum_add']
      apply rsum_congr' (2 ^ m)
      intro y _
      rw [wordPointWeight_cons, left_distrib]
    have hhead : rsum (2 ^ m) (fun y => mul (ofLimb0 (P y)) (if pos = y then wt else zero)) =
        mul wt (ofLimb0 (P pos)) := by
      rw [rsum_single (fun y => mul (ofLimb0 (P y)) (if pos = y then wt else zero)) pos
        (fun i hi => by simp [Ne.symm hi, mul_zero]) (2 ^ m), ite_eq_left hpos]
      simp [mul_comm]
    have hwt : Dsig.Spine.wordTrue P ((pos, wt) :: terms) =
        add (mul wt (ofLimb0 (P pos))) (Dsig.Spine.wordTrue P terms) := by
      have go : ∀ (ts : List (Nat × E)) (init : E),
          ts.foldl (fun acc (p, w) => add acc (mul w (ofLimb0 (P p)))) init =
            add init (ts.foldl (fun acc (p, w) => add acc (mul w (ofLimb0 (P p)))) zero) := by
        intro ts
        induction ts with
        | nil => intro init; simp [add_zero]
        | cons t ts ih =>
          intro init
          simp only [List.foldl_cons]
          rw [ih, ih (add zero _), zero_add, add_assoc]
      unfold Dsig.Spine.wordTrue
      simp only [List.foldl_cons, zero_add]
      exact go terms (mul wt (ofLimb0 (P pos)))
    rw [hsplit, hhead, rsum_wordPointWeight m P terms hrest, hwt]

/-- Combined point-domain ring-switch + folded-word-claim weight at code index `y`.
Depends **only** on public `(zHi, η, α, wcTerms)` — never on witness data or `WordClaim.value`. -/
def pointWeight (zHi : List E) (m : Nat) (η α : E) (wcTerms : List (Nat × E)) (y : Nat) : E :=
  add (phiOf α (Dsig.Spine.eqCube zHi (Dsig.Spine.lsbBits m y))) (mul η (wordPointWeight wcTerms y))

/-- Combined coefficient-domain weight `w₀(c)` (Möbius transpose of `pointWeight`).
Depends **only** on public `(zHi, η, α, wcTerms)`. -/
def coeffWeight (zHi : List E) (m : Nat) (η α : E) (wcTerms : List (Nat × E)) (c : Nat) : E :=
  mobiusTranspose m (pointWeight zHi m η α wcTerms) c

/-- **Initial inner product equals `BinPcsVerify.sigmaOf + η * wordTrue` (`initial_dot_eq_sigma_add_word`):**
For any table `x`, evaluating `⟨mobius (codeWord x), coeffWeight⟩` yields the verifier's exact
ring-switch initial claim `sigmaOf` plus `η * wordTrue (codeWord x) wcTerms`. -/
theorem initial_dot_eq_sigma_add_word (f0 rb : Nat) (z : List E) (hz : z.length = 6 + rb + f0)
    (η α : E) (wcTerms : List (Nat × E)) (hwc : ∀ t ∈ wcTerms, t.1 < 2 ^ (f0 + rb))
    (x : Table) (pf : Proof)
    (hlanes : ∀ u, u < 64 → laneEvalsOf pf 0 u = shippedLaneEval f0 rb z x u) :
    rsum (2 ^ (f0 + rb)) (fun c =>
      mul (ofLimb0 (mobius (f0 + rb) (codeWord f0 rb x) c))
          (coeffWeight ((codePointList rb f0 z).drop 6) (f0 + rb) η α wcTerms c))
      = add (sigmaOf pf 1 η α) (mul η (Dsig.Spine.wordTrue (codeWord f0 rb x) wcTerms)) := by
  unfold coeffWeight
  rw [rsum_mobius_dot_transpose]
  have hsplit : rsum (2 ^ (f0 + rb)) (fun y =>
        mul (ofLimb0 (codeWord f0 rb x y))
            (pointWeight ((codePointList rb f0 z).drop 6) (f0 + rb) η α wcTerms y)) =
      add (rsum (2 ^ (f0 + rb)) (fun y =>
            mul (ofLimb0 (codeWord f0 rb x y))
                (phiOf α (Dsig.Spine.eqCube ((codePointList rb f0 z).drop 6)
                  (Dsig.Spine.lsbBits (f0 + rb) y)))))
          (mul η (rsum (2 ^ (f0 + rb)) (fun y =>
            mul (ofLimb0 (codeWord f0 rb x y)) (wordPointWeight wcTerms y)))) := by
    rw [← rsum_mul', ← rsum_add']
    apply rsum_congr' (2 ^ (f0 + rb))
    intro y _
    unfold pointWeight
    field_alg
  rw [hsplit, rsum_wordPointWeight (f0 + rb) (codeWord f0 rb x) wcTerms hwc]
  congr 1
  let b : Nat → Nat → Bool := fun k y =>
    Dsig.Spine.extBit (Dsig.Spine.eqCube ((codePointList rb f0 z).drop 6)
      (Dsig.Spine.lsbBits (f0 + rb) y)) k
  have hq : rsum (2 ^ (f0 + rb)) (fun y =>
        mul (ofLimb0 (codeWord f0 rb x y))
            (phiOf α (Dsig.Spine.eqCube ((codePointList rb f0 z).drop 6)
              (Dsig.Spine.lsbBits (f0 + rb) y)))) =
      query 320 (2 ^ (f0 + rb)) b (fun y => ofLimb0 (codeWord f0 rb x y)) α := by
    rfl
  rw [hq, query_eq_sigma_row]
  unfold sigmaOf sigma
  congr 1
  apply Dsig.Crypto.RingSwitchSubfield.cl_congr
  intro k hk
  have hcomb : (fun u => ((List.range 64).map (Dsig.Spine.combinedProverLane 1
      (laneEvalsOf pf) η)).getD u zero) = fun u => if u < 64 then shippedLaneEval f0 rb z x u else zero := by
    funext u
    by_cases hu : u < 64
    · rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hu]
      simp only [Option.map_some, Option.getD_some, hu, ↓reduceIte, Dsig.Spine.combinedProverLane]
      change add (laneEvalsOf pf 0 u) (mul η zero) = shippedLaneEval f0 rb z x u
      rw [hlanes u hu, mul_zero, add_zero]
    · rw [List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_eq_none (by simp; omega)]
      simp [hu]
  have hpack : Dsig.Spine.packedRow (fun u => ((List.range 64).map (Dsig.Spine.combinedProverLane 1
      (laneEvalsOf pf) η)).getD u zero) k = Dsig.Spine.packedRow (shippedLaneEval f0 rb z x) k := by
    apply GF2_64.ext
    apply Nat.eq_of_testBit_eq
    intro u
    simp only [Dsig.Spine.packedRow, Dsig.Spine.packBits_testBit]
    by_cases hu : u < 64
    · rw [congrFun hcomb u]
      simp [hu]
    · simp [hu]
  rw [hpack, ← shippedLanes_eq_packedRow hz x ⟨k, hk⟩]
  unfold shippedLanes Dsig.Crypto.UniformShippedBridge.AtWidth.shippedLanes row b
  rw [ofLimb0_psum]
  apply rsum_congr' (2 ^ (f0 + rb))
  intro c _
  cases Dsig.Spine.extBit (Dsig.Spine.eqCube ((codePointList rb f0 z).drop 6)
    (Dsig.Spine.lsbBits (f0 + rb) c)) k
  · simp only [Bool.false_eq_true, ↓reduceIte, ind, zero_mul]
    have : (0 : GF2_64) * codeWord f0 rb x c = 0 := by grind
    rw [this, ofLimb0_zero]
  · simp only [↓reduceIte, ind, one_mul]
    have : (1 : GF2_64) * codeWord f0 rb x c = codeWord f0 rb x c := by grind
    rw [this]

/-! ## 3. Exact `BinPcs` Fold Rounds (`timesYOdd`, `foldPoly`, `claimGo` Invariant) -/

/-- Exact `pcs.rs::times_y_odd_ext`: odd-half multiplication by `Y` in the novel basis. -/
def timesYOdd (p : Nat → E) (scales : Nat → GF2_64) (x : Nat) : E :=
  if x = 0 then zero
  else
    let r := Dsig.Spine.UniformZkByteCodec.trailingZerosNat x
    let s := add (p (2 * x - 1)) (p (2 * (x + 2 ^ r - 1) + 1))
    if r = 0 then s else mulG s (scales r)

/-- Exact `pcs.rs::times_y_ext` on a `2^m`-coefficient vector `q`. -/
def timesY (q : Nat → E) (scales : Nat → GF2_64) (x : Nat) : E :=
  if x = 0 then zero
  else
    let r := Dsig.Spine.UniformZkByteCodec.trailingZerosNat x
    let s := add (q (x - 1)) (q (x + 2 ^ r - 1))
    if r = 0 then s else mulG s (scales r)

theorem timesYOdd_eq_timesY (p : Nat → E) (scales : Nat → GF2_64) (x : Nat) :
    timesYOdd p scales x = timesY (fun j => p (2 * j + 1)) scales x := by
  unfold timesYOdd timesY
  by_cases hx : x = 0
  · simp [hx]
  · simp only [hx, ↓reduceIte, show 2 * (x - 1) + 1 = 2 * x - 1 by omega]

/-- Exact `pcs.rs` round messages (`block_message` / `coeff_message_gf64`). -/
def roundC0 (m : Nat) (p w : Nat → E) : E :=
  rsum (2 ^ m) fun j => mul (p (2 * j)) (add (w (2 * j)) (w (2 * j + 1)))

def roundC2 (m : Nat) (p w : Nat → E) : E :=
  rsum (2 ^ m) fun j => mul (p (2 * j + 1)) (w (2 * j))

def roundE0 (m : Nat) (p w : Nat → E) (scales : Nat → GF2_64) : E :=
  rsum (2 ^ m) fun j => mul (timesYOdd p scales j) (add (w (2 * j)) (w (2 * j + 1)))

def roundE1 (m : Nat) (p w : Nat → E) (scales : Nat → GF2_64) : E :=
  rsum (2 ^ m) fun j => mul (timesYOdd p scales j) (w (2 * j))

/-- One fold step of polynomial coefficients (`pcs.rs::Coeffs::fold_at`). -/
def foldPoly (p : Nat → E) (scales : Nat → GF2_64) (a b : E) (j : Nat) : E :=
  add (add (p (2 * j)) (mul a (p (2 * j + 1)))) (mul b (timesYOdd p scales j))

/-- One fold step of dual weights (`pcs.rs::fold_round`: `(w_e + w_o) + α w_e`). -/
def foldWeight (w : Nat → E) (a : E) (j : Nat) : E :=
  add (add (w (2 * j)) (w (2 * j + 1))) (mul a (w (2 * j)))

/-- High-coefficient update (`pcs.rs:3608`: `high ^= beta * p[2^(m+1) - 1] * scales[m]`). -/
def foldHigh (m : Nat) (p : Nat → E) (scales : Nat → GF2_64) (b high : E) : E :=
  add high (mul b (mulG (p (2 * 2 ^ m - 1)) (scales m)))

/-- **Core fold-round verifier invariant (`affNext_foldRound_eq_dot`):**
`BinPcsVerify.affNext true` on the prover's `(c0, c2, e0, e1)` advances `⟨p, w⟩` to
`⟨foldPoly p scales a b, foldWeight w a⟩` identically for every `(p, w, scales, a, b)`. -/
theorem affNext_foldRound_eq_dot (m : Nat) (p w : Nat → E) (scales : Nat → GF2_64) (a b : E) :
    Dsig.Spine.affNext true
      (qOf (rsum (2 ^ (m + 1)) (fun k => mul (p k) (w k))) (roundC0 m p w, roundC2 m p w))
      (eOf (roundE0 m p w scales, roundE1 m p w scales)) a b =
    rsum (2 ^ m) (fun j => mul (foldPoly p scales a b j) (foldWeight w a j)) := by
  simp only [Dsig.Spine.affNext, ↓reduceIte, qOf, eOf, UniPoly.eval, UniPoly.evalCoeffs,
    mul_zero, add_zero]
  rw [rsum_pow_succ_split m]
  unfold roundC0 roundC2 roundE0 roundE1 foldPoly foldWeight
  rw [← rsum_mul' a, ← rsum_add', ← rsum_add', ← rsum_mul' a, ← rsum_mul' a, ← rsum_add',
    ← rsum_add', ← rsum_mul' b, ← rsum_add']
  apply rsum_congr' (2 ^ m)
  intro j _
  have hc : add (mul (p (2 * j + 1)) (w (2 * j))) (mul (p (2 * j + 1)) (w (2 * j))) = zero :=
    ext320_twice _
  field_alg

/-- **Tail-round verifier invariant (`affNext_tailRound_eq_dot`):**
In a tail round (`isFold = false`), `BinPcsVerify.affNext false` advances `⟨p, w⟩` to
`⟨p_e + r p_o, (w_e + w_o) + r w_e⟩`. -/
theorem affNext_tailRound_eq_dot (m : Nat) (p w : Nat → E) (r : E) :
    Dsig.Spine.affNext false
      (qOf (rsum (2 ^ (m + 1)) (fun k => mul (p k) (w k))) (roundC0 m p w, roundC2 m p w))
      (eOf (zero, zero)) r zero =
    rsum (2 ^ m) (fun j => mul (add (p (2 * j)) (mul r (p (2 * j + 1)))) (foldWeight w r j)) := by
  have h := affNext_foldRound_eq_dot m p w (fun _ => 0) r zero
  simp only [Dsig.Spine.affNext, ↓reduceIte, Bool.false_eq_true, eOf, UniPoly.eval, UniPoly.evalCoeffs,
    mul_zero, zero_mul, add_zero] at h ⊢
  rw [h]
  apply rsum_congr' (2 ^ m)
  intro j _
  unfold foldPoly
  rw [zero_mul, add_zero]

/-- Output of running `k` honest fold rounds from log-size `n` and fold step `step`. -/
structure FoldRunOut where
  pCur : Nat → E
  wCur : Nat → E
  high : E
  scMsgs : List (E × E)
  termMsgs : List (E × E)

/-- Run `rs.length` honest fold rounds using `scalesOf (step + t)` at round `t`. -/
def runFoldRounds (scalesOf : Nat → Nat → GF2_64) (n step : Nat)
    (p w : Nat → E) (hi : E) (rs : List (E × E)) : FoldRunOut :=
  match rs with
  | [] => ⟨p, w, hi, [], []⟩
  | (a, b) :: rs =>
    match n with
    | 0 => ⟨p, w, hi, [], []⟩
    | n + 1 =>
      let sc := scalesOf step
      let cMsg := (roundC0 n p w, roundC2 n p w)
      let eMsg := (roundE0 n p w sc, roundE1 n p w sc)
      let p' := foldPoly p sc a b
      let w' := foldWeight w a
      let hi' := foldHigh n p sc b hi
      let rest := runFoldRounds scalesOf n (step + 1) p' w' hi' rs
      ⟨rest.pCur, rest.wCur, rest.high, cMsg :: rest.scMsgs, eMsg :: rest.termMsgs⟩

theorem runFoldRounds_lengths (scalesOf : Nat → Nat → GF2_64) :
    ∀ (n step : Nat) (p w : Nat → E) (hi : E) (rs : List (E × E)),
      rs.length ≤ n →
      (runFoldRounds scalesOf n step p w hi rs).scMsgs.length = rs.length ∧
      (runFoldRounds scalesOf n step p w hi rs).termMsgs.length = rs.length
  | _, _, _, _, _, [], _ => by simp [runFoldRounds]
  | 0, _, _, _, _, _ :: _, h => by simp at h
  | n + 1, step, p, w, hi, (a, b) :: rs, h => by
    simp only [runFoldRounds, List.length_cons] at h ⊢
    have ih := runFoldRounds_lengths scalesOf n (step + 1)
      (foldPoly p (scalesOf step) a b) (foldWeight w a) (foldHigh n p (scalesOf step) b hi)
      rs (by omega)
    exact ⟨congrArg Nat.succ ih.1, congrArg Nat.succ ih.2⟩

/-- **Weight table independence (`runFoldRounds_wCur_eq`):**
The folded weight table `wCur` after `k` fold rounds depends **only** on `(n, w, rs)` —
never on `p`, `hi`, or `scalesOf`. -/
def foldWeightRounds (n : Nat) (w : Nat → E) (rs : List (E × E)) : Nat → E :=
  match rs with
  | [] => w
  | (a, _) :: rs =>
    match n with
    | 0 => w
    | n + 1 => foldWeightRounds n (foldWeight w a) rs

theorem runFoldRounds_wCur_eq (scalesOf : Nat → Nat → GF2_64) :
    ∀ (n step : Nat) (p w : Nat → E) (hi : E) (rs : List (E × E)),
      (runFoldRounds scalesOf n step p w hi rs).wCur = foldWeightRounds n w rs
  | _, _, _, _, _, [] => by simp [runFoldRounds, foldWeightRounds]
  | 0, _, _, _, _, _ :: _ => by simp [runFoldRounds, foldWeightRounds]
  | n + 1, step, p, w, hi, (a, b) :: rs => by
    simp only [runFoldRounds, foldWeightRounds]
    exact runFoldRounds_wCur_eq scalesOf n (step + 1) _ _ _ rs

/-- **Exact multi-round `BinPcsVerify.claimGo` telescoping (`claimGo_runFoldRounds`):**
Whenever a proof's `sumcheck` and `terms` entries at `i .. i + rs.length - 1` match `runFoldRounds`,
`BinPcsVerify.claimGo` advances `⟨p, w⟩` to `⟨out.pCur, out.wCur⟩`. -/
theorem claimGo_runFoldRounds (scalesOf : Nat → Nat → GF2_64) (pf : Proof) (tf : Nat) :
    ∀ (n step i : Nat) (p w : Nat → E) (hi : E) (rs : List (E × E)),
      rs.length ≤ n → i + rs.length ≤ tf →
      (∀ t, t < rs.length →
        pf.sumcheck.getD (i + t) (zero, zero) =
          (runFoldRounds scalesOf n step p w hi rs).scMsgs.getD t (zero, zero) ∧
        pf.terms.getD (i + t) (zero, zero) =
          (runFoldRounds scalesOf n step p w hi rs).termMsgs.getD t (zero, zero)) →
      claimGo pf tf i (rsum (2 ^ n) (fun k => mul (p k) (w k))) rs =
        rsum (2 ^ (n - rs.length)) (fun j =>
          mul ((runFoldRounds scalesOf n step p w hi rs).pCur j)
              ((runFoldRounds scalesOf n step p w hi rs).wCur j))
  | n, _, _, p, w, _, [], _, _, _ => by simp [claimGo, runFoldRounds]
  | 0, _, _, _, _, _, _ :: _, hn, _, _ => by simp at hn
  | n + 1, step, i, p, w, hi, (a, b) :: rs, hn, htf, hpf => by
    simp only [List.length_cons] at hn htf
    have hiLt : i < tf := by omega
    have h0 := hpf 0 (by simp)
    simp only [Nat.add_zero, runFoldRounds, List.getD_cons_zero] at h0
    simp only [claimGo, decide_eq_true hiLt, h0.1, h0.2, affNext_foldRound_eq_dot]
    have hrest := claimGo_runFoldRounds scalesOf pf tf n (step + 1) (i + 1)
      (foldPoly p (scalesOf step) a b) (foldWeight w a) (foldHigh n p (scalesOf step) b hi)
      rs (by omega) (by omega) (fun t ht => by
        have ht' := hpf (t + 1) (by simp; omega)
        simp only [runFoldRounds, List.getD_cons_succ, show i + (t + 1) = i + 1 + t by omega] at ht'
        exact ht')
    simpa only [runFoldRounds, List.length_cons,
      show n + 1 - (rs.length + 1) = n - rs.length by omega] using hrest

/-- Run `tailRs.length` honest tail sum-check rounds (`isFold = false`) on `(p, w)`. -/
def runTailRounds (n : Nat) (p w : Nat → E) (rs : List E) :
    (Nat → E) × (Nat → E) × List (E × E) :=
  match rs with
  | [] => (p, w, [])
  | r :: rs =>
    match n with
    | 0 => (p, w, [])
    | n + 1 =>
      let cMsg := (roundC0 n p w, roundC2 n p w)
      let p' := fun j => add (p (2 * j)) (mul r (p (2 * j + 1)))
      let w' := foldWeight w r
      let (pf', wf', rest) := runTailRounds n p' w' rs
      (pf', wf', cMsg :: rest)

theorem runTailRounds_length :
    ∀ (n : Nat) (p w : Nat → E) (rs : List E),
      rs.length ≤ n → (runTailRounds n p w rs).2.2.length = rs.length
  | _, _, _, [], _ => by simp [runTailRounds]
  | 0, _, _, _ :: _, h => by simp at h
  | n + 1, p, w, r :: rs, h => by
    simp only [runTailRounds, List.length_cons] at h ⊢
    exact congrArg Nat.succ (runTailRounds_length n _ _ rs (by omega))

/-! ## 4. `GF2_64`-Linearity of `runFoldRounds` → Concrete `stage0RoundW` & `hpfSum`/`hpfTerms` -/

private theorem mulG_add (a b : E) (s : GF2_64) : mulG (add a b) s = add (mulG a s) (mulG b s) := by
  rw [mulG_eq, mulG_eq, mulG_eq, left_distrib]

private theorem mulG_mul_ofLimb0 (s c : GF2_64) (a : E) :
    mulG (mul (ofLimb0 c) a) s = mul (ofLimb0 c) (mulG a s) := by
  rw [mulG_eq, mulG_eq, ← mul_assoc, mul_comm (ofLimb0 s), mul_assoc]

private theorem timesYOdd_add (p q : Nat → E) (sc : Nat → GF2_64) (x : Nat) :
    timesYOdd (fun k => add (p k) (q k)) sc x = add (timesYOdd p sc x) (timesYOdd q sc x) := by
  unfold timesYOdd
  by_cases hx : x = 0
  · simp [hx, add_zero]
  · simp only [hx, ↓reduceIte]
    have hsum : add (add (p (2 * x - 1)) (q (2 * x - 1)))
        (add (p (2 * (x + 2 ^ Dsig.Spine.UniformZkByteCodec.trailingZerosNat x - 1) + 1))
             (q (2 * (x + 2 ^ Dsig.Spine.UniformZkByteCodec.trailingZerosNat x - 1) + 1))) =
      add (add (p (2 * x - 1)) (p (2 * (x + 2 ^ Dsig.Spine.UniformZkByteCodec.trailingZerosNat x - 1) + 1)))
          (add (q (2 * x - 1)) (q (2 * (x + 2 ^ Dsig.Spine.UniformZkByteCodec.trailingZerosNat x - 1) + 1))) := by
      field_alg
    rw [hsum]
    split
    · rfl
    · exact mulG_add _ _ _

private theorem timesYOdd_smul (c : GF2_64) (p : Nat → E) (sc : Nat → GF2_64) (x : Nat) :
    timesYOdd (fun k => mul (ofLimb0 c) (p k)) sc x = mul (ofLimb0 c) (timesYOdd p sc x) := by
  unfold timesYOdd
  by_cases hx : x = 0
  · simp [hx, mul_zero]
  · simp only [hx, ↓reduceIte, ← left_distrib]
    split
    · rfl
    · exact mulG_mul_ofLimb0 _ _ _

private theorem roundC0_add (m : Nat) (p q w : Nat → E) :
    roundC0 m (fun k => add (p k) (q k)) w = add (roundC0 m p w) (roundC0 m q w) := by
  unfold roundC0; rw [← rsum_add']
  exact rsum_congr' (2 ^ m) fun j _ => right_distrib _ _ _

private theorem roundC0_smul (m : Nat) (c : GF2_64) (p w : Nat → E) :
    roundC0 m (fun k => mul (ofLimb0 c) (p k)) w = mul (ofLimb0 c) (roundC0 m p w) := by
  unfold roundC0; rw [← rsum_mul']
  exact rsum_congr' (2 ^ m) fun j _ => mul_assoc _ _ _

private theorem roundC2_add (m : Nat) (p q w : Nat → E) :
    roundC2 m (fun k => add (p k) (q k)) w = add (roundC2 m p w) (roundC2 m q w) := by
  unfold roundC2; rw [← rsum_add']
  exact rsum_congr' (2 ^ m) fun j _ => right_distrib _ _ _

private theorem roundC2_smul (m : Nat) (c : GF2_64) (p w : Nat → E) :
    roundC2 m (fun k => mul (ofLimb0 c) (p k)) w = mul (ofLimb0 c) (roundC2 m p w) := by
  unfold roundC2; rw [← rsum_mul']
  exact rsum_congr' (2 ^ m) fun j _ => mul_assoc _ _ _

private theorem roundE0_add (m : Nat) (p q w : Nat → E) (sc : Nat → GF2_64) :
    roundE0 m (fun k => add (p k) (q k)) w sc = add (roundE0 m p w sc) (roundE0 m q w sc) := by
  unfold roundE0; rw [← rsum_add']
  exact rsum_congr' (2 ^ m) fun j _ => by rw [timesYOdd_add, right_distrib]

private theorem roundE0_smul (m : Nat) (c : GF2_64) (p w : Nat → E) (sc : Nat → GF2_64) :
    roundE0 m (fun k => mul (ofLimb0 c) (p k)) w sc = mul (ofLimb0 c) (roundE0 m p w sc) := by
  unfold roundE0; rw [← rsum_mul']
  exact rsum_congr' (2 ^ m) fun j _ => by rw [timesYOdd_smul, mul_assoc]

private theorem roundE1_add (m : Nat) (p q w : Nat → E) (sc : Nat → GF2_64) :
    roundE1 m (fun k => add (p k) (q k)) w sc = add (roundE1 m p w sc) (roundE1 m q w sc) := by
  unfold roundE1; rw [← rsum_add']
  exact rsum_congr' (2 ^ m) fun j _ => by rw [timesYOdd_add, right_distrib]

private theorem roundE1_smul (m : Nat) (c : GF2_64) (p w : Nat → E) (sc : Nat → GF2_64) :
    roundE1 m (fun k => mul (ofLimb0 c) (p k)) w sc = mul (ofLimb0 c) (roundE1 m p w sc) := by
  unfold roundE1; rw [← rsum_mul']
  exact rsum_congr' (2 ^ m) fun j _ => by rw [timesYOdd_smul, mul_assoc]

private theorem foldPoly_add (p q : Nat → E) (sc : Nat → GF2_64) (a b : E) :
    foldPoly (fun k => add (p k) (q k)) sc a b =
      fun j => add (foldPoly p sc a b j) (foldPoly q sc a b j) := by
  funext j; unfold foldPoly; rw [timesYOdd_add]; dsimp only; field_alg

private theorem foldPoly_smul (c : GF2_64) (p : Nat → E) (sc : Nat → GF2_64) (a b : E) :
    foldPoly (fun k => mul (ofLimb0 c) (p k)) sc a b =
      fun j => mul (ofLimb0 c) (foldPoly p sc a b j) := by
  funext j; unfold foldPoly; rw [timesYOdd_smul]; dsimp only; field_alg

private theorem foldHigh_add (m : Nat) (p q : Nat → E) (sc : Nat → GF2_64) (b hi1 hi2 : E) :
    foldHigh m (fun k => add (p k) (q k)) sc b (add hi1 hi2) =
      add (foldHigh m p sc b hi1) (foldHigh m q sc b hi2) := by
  unfold foldHigh; rw [mulG_add]; field_alg

private theorem foldHigh_smul (m : Nat) (c : GF2_64) (p : Nat → E) (sc : Nat → GF2_64) (b hi : E) :
    foldHigh m (fun k => mul (ofLimb0 c) (p k)) sc b (mul (ofLimb0 c) hi) =
      mul (ofLimb0 c) (foldHigh m p sc b hi) := by
  unfold foldHigh; rw [mulG_mul_ofLimb0]; field_alg

/-- Extract the `r`-th round element (`4*t + slot`) from a `FoldRunOut`. -/
def foldRunMsg (out : FoldRunOut) (r : Nat) : E :=
  match r % 4 with
  | 0 => (out.scMsgs.getD (r / 4) (zero, zero)).1
  | 1 => (out.scMsgs.getD (r / 4) (zero, zero)).2
  | 2 => (out.termMsgs.getD (r / 4) (zero, zero)).1
  | _ => (out.termMsgs.getD (r / 4) (zero, zero)).2

theorem runFoldRounds_add (scalesOf : Nat → Nat → GF2_64) :
    ∀ (n step : Nat) (p q w : Nat → E) (hi1 hi2 : E) (rs : List (E × E)),
      let o1 := runFoldRounds scalesOf n step p w hi1 rs
      let o2 := runFoldRounds scalesOf n step q w hi2 rs
      let o12 := runFoldRounds scalesOf n step (fun k => add (p k) (q k)) w (add hi1 hi2) rs
      (∀ j, o12.pCur j = add (o1.pCur j) (o2.pCur j)) ∧
      o12.high = add o1.high o2.high ∧
      (∀ r, foldRunMsg o12 r = add (foldRunMsg o1 r) (foldRunMsg o2 r))
  | _, _, _, _, _, _, _, [] => ⟨fun _ => by simp [runFoldRounds], by simp [runFoldRounds], fun r => by
      unfold foldRunMsg runFoldRounds; split <;> simp [add_zero]⟩
  | 0, _, _, _, _, _, _, _ :: _ => ⟨fun _ => by simp [runFoldRounds], by simp [runFoldRounds], fun r => by
      unfold foldRunMsg runFoldRounds; split <;> simp [add_zero]⟩
  | n + 1, step, p, q, w, hi1, hi2, (a, b) :: rs => by
    have ih := runFoldRounds_add scalesOf n (step + 1)
      (foldPoly p (scalesOf step) a b) (foldPoly q (scalesOf step) a b)
      (foldWeight w a) (foldHigh n p (scalesOf step) b hi1) (foldHigh n q (scalesOf step) b hi2) rs
    refine ⟨?_, ?_, ?_⟩
    · intro j; simpa only [runFoldRounds, foldPoly_add, foldHigh_add] using ih.1 j
    · simpa only [runFoldRounds, foldPoly_add, foldHigh_add] using ih.2.1
    · intro r
      unfold foldRunMsg
      simp only [runFoldRounds, foldPoly_add, foldHigh_add]
      rcases hd : r / 4 with _ | k
      · simp only [List.getD_cons_zero]
        split
        · exact roundC0_add n p q w
        · exact roundC2_add n p q w
        · exact roundE0_add n p q w (scalesOf step)
        · exact roundE1_add n p q w (scalesOf step)
      · have hr' := ih.2.2 (4 * k + r % 4)
        have hdiv : (4 * k + r % 4) / 4 = k := by omega
        have hmod : (4 * k + r % 4) % 4 = r % 4 := by omega
        unfold foldRunMsg at hr'
        simp only [hdiv, hmod] at hr'
        simpa only [List.getD_cons_succ] using hr'

theorem runFoldRounds_smul (scalesOf : Nat → Nat → GF2_64) (c : GF2_64) :
    ∀ (n step : Nat) (p w : Nat → E) (hi : E) (rs : List (E × E)),
      let o1 := runFoldRounds scalesOf n step p w hi rs
      let oc := runFoldRounds scalesOf n step (fun k => mul (ofLimb0 c) (p k)) w (mul (ofLimb0 c) hi) rs
      (∀ j, oc.pCur j = mul (ofLimb0 c) (o1.pCur j)) ∧
      oc.high = mul (ofLimb0 c) o1.high ∧
      (∀ r, foldRunMsg oc r = mul (ofLimb0 c) (foldRunMsg o1 r))
  | _, _, _, _, _, [] => ⟨fun _ => by simp [runFoldRounds], by simp [runFoldRounds], fun r => by
      unfold foldRunMsg runFoldRounds; split <;> simp [mul_zero]⟩
  | 0, _, _, _, _, _ :: _ => ⟨fun _ => by simp [runFoldRounds], by simp [runFoldRounds], fun r => by
      unfold foldRunMsg runFoldRounds; split <;> simp [mul_zero]⟩
  | n + 1, step, p, w, hi, (a, b) :: rs => by
    have ih := runFoldRounds_smul scalesOf c n (step + 1)
      (foldPoly p (scalesOf step) a b) (foldWeight w a) (foldHigh n p (scalesOf step) b hi) rs
    refine ⟨?_, ?_, ?_⟩
    · intro j; simpa only [runFoldRounds, foldPoly_smul, foldHigh_smul] using ih.1 j
    · simpa only [runFoldRounds, foldPoly_smul, foldHigh_smul] using ih.2.1
    · intro r
      unfold foldRunMsg
      simp only [runFoldRounds, foldPoly_smul, foldHigh_smul]
      rcases hd : r / 4 with _ | k
      · simp only [List.getD_cons_zero]
        split
        · exact roundC0_smul n c p w
        · exact roundC2_smul n c p w
        · exact roundE0_smul n c p w (scalesOf step)
        · exact roundE1_smul n c p w (scalesOf step)
      · have hr' := ih.2.2 (4 * k + r % 4)
        have hdiv : (4 * k + r % 4) / 4 = k := by omega
        have hmod : (4 * k + r % 4) % 4 = r % 4 := by omega
        unfold foldRunMsg at hr'
        simp only [hdiv, hmod] at hr'
        simpa only [List.getD_cons_succ] using hr'

theorem runFoldRounds_zero (scalesOf : Nat → Nat → GF2_64) (n step : Nat) (w : Nat → E)
    (rs : List (E × E)) :
    let o := runFoldRounds scalesOf n step (fun _ => zero) w zero rs
    (∀ j, o.pCur j = zero) ∧ o.high = zero ∧ (∀ r, foldRunMsg o r = zero) := by
  have h := runFoldRounds_smul scalesOf (0 : GF2_64) n step (fun _ => zero) w zero rs
  have hp : (fun _ : Nat => mul (ofLimb0 (0 : GF2_64)) (zero : E)) = fun _ => zero := by
    funext _; rw [ofLimb0_zero, zero_mul]
  have hh : mul (ofLimb0 (0 : GF2_64)) (zero : E) = zero := by rw [ofLimb0_zero, zero_mul]
  rw [hp, hh] at h
  refine ⟨fun j => by rw [h.1 j, ofLimb0_zero, zero_mul],
          by rw [h.2.1, ofLimb0_zero, zero_mul],
          fun r => by rw [h.2.2 r, ofLimb0_zero, zero_mul]⟩

theorem runFoldRounds_rsum (scalesOf : Nat → Nat → GF2_64) (n step : Nat) (w : Nat → E)
    (rs : List (E × E)) (coeffF : Nat → GF2_64) (basisF : Nat → Nat → E) :
    ∀ k,
      let oSum := runFoldRounds scalesOf n step
        (fun S => rsum k (fun c => mul (ofLimb0 (coeffF c)) (basisF c S))) w zero rs
      ∀ r, foldRunMsg oSum r =
        rsum k (fun c => mul (ofLimb0 (coeffF c))
          (foldRunMsg (runFoldRounds scalesOf n step (basisF c) w zero rs) r))
  | 0 => fun r => by
    have hz : (fun _ : Nat => rsum 0 (fun c => mul (ofLimb0 (coeffF c)) (basisF c 0))) = fun _ => zero := rfl
    exact (runFoldRounds_zero scalesOf n step w rs).2.2 r
  | k + 1 => fun r => by
    have hsplit : (fun S => rsum (k + 1) (fun c => mul (ofLimb0 (coeffF c)) (basisF c S))) =
        fun S => add (rsum k (fun c => mul (ofLimb0 (coeffF c)) (basisF c S)))
                     (mul (ofLimb0 (coeffF k)) (basisF k S)) := rfl
    have hz0 : (zero : E) = add zero (mul (ofLimb0 (coeffF k)) zero) := by
      rw [mul_zero, add_zero]
    rw [hsplit]
    conv => lhs; rw [hz0]
    rw [(runFoldRounds_add scalesOf n step _ _ w zero (mul (ofLimb0 (coeffF k)) zero) rs).2.2 r,
        (runFoldRounds_smul scalesOf (coeffF k) n step (basisF k) w zero rs).2.2 r,
        runFoldRounds_rsum scalesOf n step w rs coeffF basisF k r]
    rfl

/-- Unit basis vector `e_c` in `code_order` (length `2^n`), after `mobius n`. -/
def unitMobius (n c S : Nat) : E :=
  ofLimb0 (mobius n (fun y => if y = c then (1 : GF2_64) else 0) S)

theorem ofLimb0_mobius_expand (n : Nat) (P : Nat → GF2_64) (S : Nat) :
    (ofLimb0 (mobius n P S) : E) =
      rsum (2 ^ n) (fun c => mul (ofLimb0 (P c)) (unitMobius n c S)) := by
  unfold mobius
  rw [ofLimb0_psum]
  apply rsum_congr' (2 ^ n)
  intro c hc
  unfold unitMobius mobius
  rw [psum_congr (2 ^ n) _ (fun y => if y = c then (if (c &&& S) == c then (1 : GF2_64) else 0) else 0)
    (fun y _ => by by_cases hy : y = c <;> simp [hy]),
    Dsig.Crypto.ZkSumcheckChar2.psum_single (2 ^ n) c (fun _ => if (c &&& S) == c then (1 : GF2_64) else 0),
    ite_eq_left hc]
  cases (c &&& S) == c
  · simp [ofLimb0_zero, mul_zero]
  · simp [ofLimb0_one', mul_one]

/-- Exact linear weight `roundW r c` of the `r`-th stage-0 round message at code index `c`
(obtained by running `runFoldRounds` on the unit vector `unitMobius (f0 + rb) c`). -/
def stage0RoundW (f0 rb : Nat) (scalesOf : Nat → Nat → GF2_64) (w0 : Nat → E)
    (rsFold : List (E × E)) (r : Fin (4 * f0)) (c : Nat) : E :=
  foldRunMsg (runFoldRounds scalesOf (f0 + rb) 0 (unitMobius (f0 + rb) c) w0 zero rsFold) r.val

/-- **Exact `roundElemOf` equality (`stage0_roundElemOf_eq_foldRunMsg`):**
`roundElemOf f0 rb (stage0RoundW ...)` computes the exact `BinExt320` round message produced by
`runFoldRounds` on `ofLimb0 ∘ mobius (f0 + rb) (codeWord f0 rb x)`. -/
theorem stage0_roundElemOf_eq_foldRunMsg (f0 rb : Nat) (scalesOf : Nat → Nat → GF2_64)
    (w0 : Nat → E) (rsFold : List (E × E)) (x : Table) (r : Fin (4 * f0)) :
    roundElemOf f0 rb (stage0RoundW f0 rb scalesOf w0 rsFold) x r =
      foldRunMsg (runFoldRounds scalesOf (f0 + rb) 0
        (fun S => ofLimb0 (mobius (f0 + rb) (codeWord f0 rb x) S)) w0 zero rsFold) r.val := by
  have hexp : (fun S => (ofLimb0 (mobius (f0 + rb) (codeWord f0 rb x) S) : E)) =
      fun S => rsum (2 ^ (f0 + rb)) (fun c =>
        mul (ofLimb0 (codeWord f0 rb x c)) (unitMobius (f0 + rb) c S)) :=
    funext fun S => ofLimb0_mobius_expand (f0 + rb) (codeWord f0 rb x) S
  rw [hexp, runFoldRounds_rsum scalesOf (f0 + rb) 0 w0 rsFold (codeWord f0 rb x)
    (unitMobius (f0 + rb)) (2 ^ (f0 + rb)) r.val]
  apply K.ext
  have hlimb : ∀ l : Fin 5,
      coeff (roundElemOf f0 rb (stage0RoundW f0 rb scalesOf w0 rsFold) x r).val l.val =
      coeff (rsum (2 ^ (f0 + rb)) (fun c =>
        mul (ofLimb0 (codeWord f0 rb x c)) (stage0RoundW f0 rb scalesOf w0 rsFold r c))).val l.val := by
    intro l
    rw [coeff_rsum]
    have hL : coeff (roundElemOf f0 rb (stage0RoundW f0 rb scalesOf w0 rsFold) x r).val l.val =
        shippedRounds f0 rb (stage0RoundW f0 rb scalesOf w0 rsFold) x ⟨5 * r.val + l.val, by omega⟩ := by
      rcases l with ⟨l, hl⟩
      match l, hl with
      | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ => rfl
    rw [hL]
    unfold shippedRounds Dsig.Crypto.UniformShippedBridge.AtWidth.shippedRounds
    apply psum_congr (2 ^ (f0 + rb))
    intro c _
    have hdiv : (5 * r.val + l.val) / 5 = r.val := by omega
    have hmod : (5 * r.val + l.val) % 5 = l.val := by omega
    change coeff (stage0RoundW f0 rb scalesOf w0 rsFold ⟨(5 * r.val + l.val) / 5, by omega⟩ c).val
        ((5 * r.val + l.val) % 5) * codeWord f0 rb x c = _
    rw [coeff_mul_ofLimb0, show (⟨(5 * r.val + l.val) / 5, by omega⟩ : Fin (4 * f0)) = r from Fin.ext hdiv,
      hmod]
    grind
  apply List.ext_getElem (by
    change (roundElemOf f0 rb (stage0RoundW f0 rb scalesOf w0 rsFold) x r).val.length =
      (rsum (2 ^ (f0 + rb)) fun c =>
        mul (ofLimb0 (codeWord f0 rb x c)) (stage0RoundW f0 rb scalesOf w0 rsFold r c)).val.length
    rw [(roundElemOf f0 rb (stage0RoundW f0 rb scalesOf w0 rsFold) x r).2,
        (rsum (2 ^ (f0 + rb)) fun c =>
          mul (ofLimb0 (codeWord f0 rb x c)) (stage0RoundW f0 rb scalesOf w0 rsFold r c)).2])
  intro i h1 h2
  have hi5 : i < 5 := by
    have hp := (roundElemOf f0 rb (stage0RoundW f0 rb scalesOf w0 rsFold) x r).2
    change (roundElemOf f0 rb (stage0RoundW f0 rb scalesOf w0 rsFold) x r).val.length = 5 at hp
    omega
  have h2' : i < (rsum (2 ^ (f0 + rb)) fun c =>
      mul (ofLimb0 (codeWord f0 rb x c)) (stage0RoundW f0 rb scalesOf w0 rsFold r c)).val.length := h2
  have hl := hlimb ⟨i, hi5⟩
  simp only [Dsig.BinField.GF64.coeff_eq_getD, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2', Option.getD_some] at hl
  exact hl

/-! ## 5. Artin–Schreier Novel-Basis `times_y` & `stage0` = `OpeningShipped.stage` -/

private theorem pprod_ones : ∀ m, pprod m (fun _ => (1 : GF2_64)) = 1
  | 0 => rfl
  | m + 1 => by rw [pprod, pprod_ones m]; exact LawfulCommRing.mul_one (1 : GF2_64)

/-- Step-`t` Artin–Schreier scale `a_t = W_{t+1}(β_{t+1}) / W_t(β_t)^2`. -/
def stepScale (β : Nat → GF2_64) (t : Nat) : GF2_64 :=
  subspacePoly β (t + 1) (β (t + 1)) * (subspacePoly β t (β t))⁻¹ * (subspacePoly β t (β t))⁻¹

/-- Product scale `A_r = ∏_{i < r} stepScale β (step + i)` (`Subspaces::times_y_scales`). -/
def scalesAt (β : Nat → GF2_64) (step r : Nat) : GF2_64 :=
  pprod r fun i => stepScale β (step + i)

theorem scalesAt_zero (β : Nat → GF2_64) (step : Nat) : scalesAt β step 0 = 1 := rfl

theorem scalesAt_succ (β : Nat → GF2_64) (step r : Nat) :
    scalesAt β step (r + 1) = scalesAt β step r * stepScale β (step + r) := rfl

/-- Artin–Schreier recurrence for normalized subspace polynomials:
`W_hat_t(X)^2 + W_hat_t(X) = stepScale β t * W_hat_{t+1}(X)`. -/
theorem normSubspacePoly_sq_add (β : Nat → GF2_64) (t : Nat) (X : GF2_64)
    (h0 : subspacePoly β t (β t) ≠ 0) (h1 : subspacePoly β (t + 1) (β (t + 1)) ≠ 0) :
    normSubspacePoly β t X * normSubspacePoly β t X + normSubspacePoly β t X =
      stepScale β t * normSubspacePoly β (t + 1) X := by
  unfold normSubspacePoly stepScale
  have hi0 := Lean.Grind.Field.mul_inv_cancel h0
  have hi1 := Lean.Grind.Field.mul_inv_cancel h1
  have hsucc := subspacePoly_succ_char_two gf2_64_two_eq_zero β t X
  have hL : subspacePoly β t X * (subspacePoly β t (β t))⁻¹ *
        (subspacePoly β t X * (subspacePoly β t (β t))⁻¹) +
      subspacePoly β t X * (subspacePoly β t (β t))⁻¹ =
      subspacePoly β (t + 1) X * (subspacePoly β t (β t))⁻¹ * (subspacePoly β t (β t))⁻¹ := by
    rw [hsucc]
    calc _ = (subspacePoly β t X * subspacePoly β t X +
              subspacePoly β t X * (subspacePoly β t (β t) * (subspacePoly β t (β t))⁻¹) *
                subspacePoly β t (β t)) * (subspacePoly β t (β t))⁻¹ * (subspacePoly β t (β t))⁻¹ := by
              rw [hi0]; grind
      _ = _ := by rw [hi0]; grind
  rw [hL]
  calc subspacePoly β (t + 1) X * (subspacePoly β t (β t))⁻¹ * (subspacePoly β t (β t))⁻¹
      = (subspacePoly β (t + 1) (β (t + 1)) * (subspacePoly β (t + 1) (β (t + 1)))⁻¹) *
        (subspacePoly β (t + 1) X * (subspacePoly β t (β t))⁻¹ * (subspacePoly β t (β t))⁻¹) := by
          rw [hi1]; grind
    _ = _ := by grind

/-- Normalized novel-basis evaluation over `BinExt320` starting at subspace step `step`. -/
def lchEvalFrom (β : Nat → GF2_64) (step m : Nat) (p : Nat → E) (X : GF2_64) : E :=
  rsum (2 ^ m) fun S =>
    mul (p S) (ofLimb0 (pprod m fun b => if S.testBit b then normSubspacePoly β (step + b) X else 1))

private theorem lchEvalFrom_succ_split (β : Nat → GF2_64) (step m : Nat) (p : Nat → E) (X : GF2_64) :
    lchEvalFrom β step (m + 1) p X =
      add (lchEvalFrom β step m p X)
          (mul (ofLimb0 (normSubspacePoly β (step + m) X))
               (lchEvalFrom β step m (fun k => p (2 ^ m + k)) X)) := by
  unfold lchEvalFrom
  rw [Nat.pow_succ, Nat.mul_two, rsum_split']
  congr 1
  · apply rsum_congr' (2 ^ m)
    intro S hS
    simp only [pprod, Nat.testBit_lt_two_pow hS, Bool.false_eq_true, ↓reduceIte]
    have h1 : (pprod m fun b => if S.testBit b then normSubspacePoly β (step + b) X else 1) * 1 =
        pprod m fun b => if S.testBit b then normSubspacePoly β (step + b) X else 1 := by grind
    rw [h1]
  · rw [← rsum_mul']
    apply rsum_congr' (2 ^ m)
    intro k hk
    simp only [pprod, Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hk,
      Bool.not_false, ↓reduceIte]
    have hlo : (pprod m fun b => if (2 ^ m + k).testBit b then normSubspacePoly β (step + b) X else 1) =
        pprod m fun b => if k.testBit b then normSubspacePoly β (step + b) X else 1 :=
      pprod_congr m _ _ fun b hb => by rw [Nat.testBit_two_pow_add_gt hb]
    rw [hlo, ofLimb0_mul']
    field_alg

/-- **Fundamental `timesY` polynomial identity (`lchEvalFrom_timesY`):**
Multiplying a `2^m`-coefficient step-`step` novel-basis polynomial by `W_hat_step(X)` equals
`lchEvalFrom` of `timesY q (scalesAt β step)` plus the single high carry
`(scalesAt β step m · q(2^m - 1)) · W_hat_{step + m}(X)`. -/
theorem lchEvalFrom_timesY (β : Nat → GF2_64) (step : Nat) :
    ∀ (m : Nat), m < 64 → ∀ (q : Nat → E) (X : GF2_64),
      (∀ t, t ≤ m → subspacePoly β (step + t) (β (step + t)) ≠ 0) →
      mul (ofLimb0 (normSubspacePoly β step X)) (lchEvalFrom β step m q X) =
        add (lchEvalFrom β step m (timesY q (scalesAt β step)) X)
            (mul (mulG (q (2 ^ m - 1)) (scalesAt β step m))
                 (ofLimb0 (normSubspacePoly β (step + m) X)))
  | 0, _, q, X, _ => by
    simp only [lchEvalFrom, Nat.pow_zero, rsum, pprod, scalesAt_zero, Nat.sub_self, Nat.add_zero,
      timesY, ↓reduceIte, zero_add, ofLimb0_one', mul_one, mulG_eq, one_mul, mul_comm]
  | m + 1, hm, q, X, hnz => by
    have ihLo := lchEvalFrom_timesY β step m (by omega) q X (fun t ht => hnz t (by omega))
    have ihHi := lchEvalFrom_timesY β step m (by omega) (fun k => q (2 ^ m + k)) X
      (fun t ht => hnz t (by omega))
    rw [lchEvalFrom_succ_split β step m q X, left_distrib, ihLo]
    have hcomm : mul (ofLimb0 (normSubspacePoly β step X))
        (mul (ofLimb0 (normSubspacePoly β (step + m) X))
             (lchEvalFrom β step m (fun k => q (2 ^ m + k)) X)) =
        mul (ofLimb0 (normSubspacePoly β (step + m) X))
            (mul (ofLimb0 (normSubspacePoly β step X))
                 (lchEvalFrom β step m (fun k => q (2 ^ m + k)) X)) := by
      field_alg
    rw [hcomm, ihHi, left_distrib]
    -- Use `normSubspacePoly_sq_add` on the `Y_{step + m}^2` term
    have hsq := normSubspacePoly_sq_add β (step + m) X (hnz m (by omega)) (hnz (m + 1) (by omega))
    have hsqE : mul (ofLimb0 (normSubspacePoly β (step + m) X))
        (mul (mulG (q (2 ^ m + (2 ^ m - 1))) (scalesAt β step m))
             (ofLimb0 (normSubspacePoly β (step + m) X))) =
        add (mul (ofLimb0 (normSubspacePoly β (step + m) X))
                 (mulG (q (2 ^ m + (2 ^ m - 1))) (scalesAt β step m)))
            (mul (mulG (q (2 ^ (m + 1) - 1)) (scalesAt β step (m + 1)))
                 (ofLimb0 (normSubspacePoly β (step + (m + 1)) X))) := by
      have hidx : 2 ^ m + (2 ^ m - 1) = 2 ^ (m + 1) - 1 := by
        have := Nat.two_pow_pos m; rw [Nat.pow_succ]; omega
      rw [hidx, mulG_eq, mulG_eq, scalesAt_succ, ofLimb0_mul']
      have hsq' : mul (ofLimb0 (m := mExt) (normSubspacePoly β (step + m) X))
          (ofLimb0 (m := mExt) (normSubspacePoly β (step + m) X)) =
          add (ofLimb0 (m := mExt) (normSubspacePoly β (step + m) X))
              (mul (ofLimb0 (m := mExt) (stepScale β (step + m)))
                   (ofLimb0 (m := mExt) (normSubspacePoly β (step + m + 1) X))) := by
        have := congrArg (ofLimb0 (m := mExt)) hsq
        rw [ofLimb0_add', ofLimb0_mul', ofLimb0_mul'] at this
        have h2 := ext320_twice (ofLimb0 (normSubspacePoly β (step + m) X))
        calc mul (ofLimb0 (normSubspacePoly β (step + m) X))
              (ofLimb0 (normSubspacePoly β (step + m) X))
            = add (add (mul (ofLimb0 (normSubspacePoly β (step + m) X))
                            (ofLimb0 (normSubspacePoly β (step + m) X)))
                       (ofLimb0 (normSubspacePoly β (step + m) X)))
                  (ofLimb0 (normSubspacePoly β (step + m) X)) := by
              rw [add_assoc, h2, add_zero]
          _ = _ := by rw [this, add_comm]
      have hLHS : mul (ofLimb0 (normSubspacePoly β (step + m) X))
            (mul (mul (ofLimb0 (scalesAt β step m)) (q (2 ^ (m + 1) - 1)))
                 (ofLimb0 (normSubspacePoly β (step + m) X))) =
          mul (mul (ofLimb0 (scalesAt β step m)) (q (2 ^ (m + 1) - 1)))
              (mul (ofLimb0 (normSubspacePoly β (step + m) X))
                   (ofLimb0 (normSubspacePoly β (step + m) X))) := by field_alg
      rw [hLHS, hsq', left_distrib]
      have hstep' : step + (m + 1) = step + m + 1 := by omega
      rw [hstep']
      field_alg
    rw [hsqE]
    -- Now compare with `lchEvalFrom_succ_split` of `timesY q (scalesAt β step)`
    rw [lchEvalFrom_succ_split β step m (timesY q (scalesAt β step)) X]
    -- Low half `x < 2^m` agrees identically
    have hLoEq : lchEvalFrom β step m (timesY q (scalesAt β step)) X =
        lchEvalFrom β step m (timesY q (scalesAt β step)) X := rfl
    -- High half `k < 2^m`: `k = 0` carries `(q(2^m - 1) + q(2^(m+1) - 1)) * scalesAt m`; `k > 0` matches `timesY q_hi k`
    have hHiEq : lchEvalFrom β step m (fun k => timesY q (scalesAt β step) (2 ^ m + k)) X =
        add (mulG (add (q (2 ^ m - 1)) (q (2 ^ m + (2 ^ m - 1)))) (scalesAt β step m))
            (lchEvalFrom β step m (timesY (fun k => q (2 ^ m + k)) (scalesAt β step)) X) := by
      unfold lchEvalFrom
      have h0term : mul (timesY q (scalesAt β step) (2 ^ m + 0))
            (ofLimb0 (pprod m fun b => if (0 : Nat).testBit b then normSubspacePoly β (step + b) X else 1)) =
          mulG (add (q (2 ^ m - 1)) (q (2 ^ m + (2 ^ m - 1)))) (scalesAt β step m) := by
        have hp1 : (pprod m fun b => if (0 : Nat).testBit b then normSubspacePoly β (step + b) X else 1) = 1 := by
          rw [pprod_congr m _ (fun _ => (1 : GF2_64)) (fun b _ => by simp [Nat.zero_testBit])]
          exact pprod_ones m
        rw [hp1, ofLimb0_one', mul_one, Nat.add_zero]
        unfold timesY
        have hne : 2 ^ m ≠ 0 := Nat.ne_of_gt (Nat.two_pow_pos m)
        simp only [hne, ↓reduceIte, trailingZerosNat_two_pow (by omega : m < 64)]
        have hidx2 : 2 ^ m + 2 ^ m - 1 = 2 ^ m + (2 ^ m - 1) := by have := Nat.two_pow_pos m; omega
        rw [hidx2]
        by_cases hm0 : m = 0
        · subst hm0; simp [scalesAt_zero, mulG_eq, ofLimb0_one', one_mul]
        · simp [hm0]
      have hpos_eq : ∀ k, 0 < k → k < 2 ^ m →
          timesY q (scalesAt β step) (2 ^ m + k) =
            timesY (fun j => q (2 ^ m + j)) (scalesAt β step) k := by
        intro k hk0 hk
        unfold timesY
        have h1 : 2 ^ m + k ≠ 0 := by omega
        have h2 : k ≠ 0 := by omega
        simp only [h1, h2, ↓reduceIte, trailingZerosNat_two_pow_add (by omega : m < 64) hk0 hk]
        have he1 : 2 ^ m + k - 1 = 2 ^ m + (k - 1) := by omega
        have he2 : 2 ^ m + k + 2 ^ Dsig.Spine.UniformZkByteCodec.trailingZerosNat k - 1 =
            2 ^ m + (k + 2 ^ Dsig.Spine.UniformZkByteCodec.trailingZerosNat k - 1) := by
          have := Nat.two_pow_pos (Dsig.Spine.UniformZkByteCodec.trailingZerosNat k); omega
        rw [he1, he2]
      have hsplit1 : ∀ f : Nat → E, rsum (2 ^ m) f = add (f 0) (rsum (2 ^ m - 1) (fun i => f (i + 1))) := by
        intro f
        have hpos : 2 ^ m = 1 + (2 ^ m - 1) := by have := Nat.two_pow_pos m; omega
        conv => lhs; rw [hpos]
        rw [rsum_split']
        simp only [rsum, zero_add]
        congr 1
        exact rsum_congr' (2 ^ m - 1) fun i _ => by rw [Nat.add_comm 1 i]
      rw [hsplit1, hsplit1 (fun S => mul (timesY (fun k => q (2 ^ m + k)) (scalesAt β step) S) _)]
      rw [h0term]
      have h0z : mul (timesY (fun k => q (2 ^ m + k)) (scalesAt β step) 0)
          (ofLimb0 (pprod m fun b => if (0 : Nat).testBit b then normSubspacePoly β (step + b) X else 1)) = zero := by
        simp [timesY, zero_mul]
      rw [h0z, zero_add]
      congr 1
      apply rsum_congr' (2 ^ m - 1)
      intro i hi
      have hlt : i + 1 < 2 ^ m := by have := Nat.two_pow_pos m; omega
      dsimp only
      rw [hpos_eq (i + 1) (by omega) hlt]
    rw [hHiEq, left_distrib, mulG_add, left_distrib]
    field_alg

/-- Even/odd decomposition of `lchEvalFrom β step (m + 1) p X` in the low variable `Y_step`. -/
theorem lchEvalFrom_even_odd (β : Nat → GF2_64) (step m : Nat) (p : Nat → E) (X : GF2_64) :
    lchEvalFrom β step (m + 1) p X =
      add (lchEvalFrom β (step + 1) m (fun j => p (2 * j)) X)
          (mul (ofLimb0 (normSubspacePoly β step X))
               (lchEvalFrom β (step + 1) m (fun j => p (2 * j + 1)) X)) := by
  unfold lchEvalFrom
  rw [rsum_pow_succ_split m, rsum_add', ← rsum_mul']
  have hp_even : ∀ j,
      (pprod (m + 1) fun b => if (2 * j).testBit b then normSubspacePoly β (step + b) X else 1) =
        pprod m fun b => if j.testBit b then normSubspacePoly β (step + 1 + b) X else 1 := by
    intro j
    rw [Nat.add_comm m 1, pprod_split 1 m]
    simp only [pprod, Nat.testBit_zero, Nat.mul_mod_right, show decide ((0 : Nat) = 1) = false by decide,
      Bool.false_eq_true, ↓reduceIte]
    have h1 : (1 : GF2_64) * 1 = 1 := by grind
    rw [h1]
    have htail : (pprod m fun i => if (2 * j).testBit (1 + i) then normSubspacePoly β (step + (1 + i)) X else 1) =
        pprod m fun b => if j.testBit b then normSubspacePoly β (step + 1 + b) X else 1 :=
      pprod_congr m _ _ fun i _ => by
        rw [Nat.add_comm 1 i, Nat.testBit_succ, Nat.mul_div_right j (by decide),
          show step + (i + 1) = step + 1 + i by omega]
    rw [htail]; grind
  have hp_odd : ∀ j,
      (pprod (m + 1) fun b => if (2 * j + 1).testBit b then normSubspacePoly β (step + b) X else 1) =
        normSubspacePoly β step X *
          pprod m fun b => if j.testBit b then normSubspacePoly β (step + 1 + b) X else 1 := by
    intro j
    rw [Nat.add_comm m 1, pprod_split 1 m]
    simp only [pprod, Nat.testBit_zero, show (2 * j + 1) % 2 = 1 by omega, decide_true, ↓reduceIte, Nat.add_zero]
    have htail : (pprod m fun i => if (2 * j + 1).testBit (1 + i) then normSubspacePoly β (step + (1 + i)) X else 1) =
        pprod m fun b => if j.testBit b then normSubspacePoly β (step + 1 + b) X else 1 :=
      pprod_congr m _ _ fun i _ => by
        rw [Nat.add_comm 1 i, Nat.testBit_succ, show (2 * j + 1) / 2 = j by omega,
          show step + (i + 1) = step + 1 + i by omega]
    rw [htail]; grind
  congr 1
  · exact rsum_congr' (2 ^ m) fun j _ => by rw [hp_even]
  · exact rsum_congr' (2 ^ m) fun j _ => by rw [hp_odd, ofLimb0_mul']; field_alg

/-- Evaluation of a folded stage polynomial `(p, hi)` (at step `step`, log-size `m`) at point `X`. -/
def evalStagePoly (β : Nat → GF2_64) (step m : Nat) (p : Nat → E) (hi : E) (X : GF2_64) : E :=
  add (lchEvalFrom β step m p X) (mul hi (ofLimb0 (normSubspacePoly β (step + m) X)))

private theorem normSubspacePoly_add_beta_eq (β : Nat → GF2_64) (t : Nat) (X : GF2_64)
    (ht : subspacePoly β t (β t) ≠ 0) :
    normSubspacePoly β t (X + β t) = normSubspacePoly β t X + 1 := by
  unfold normSubspacePoly
  rw [subspacePoly_add gf2_64_two_eq_zero]
  have hi := Lean.Grind.Field.mul_inv_cancel ht
  grind

private theorem normSubspacePoly_add_beta_gt (β : Nat → GF2_64) {t s : Nat} (hts : t < s) (X : GF2_64) :
    normSubspacePoly β s (X + β t) = normSubspacePoly β s X := by
  unfold normSubspacePoly
  have hvan : subspacePoly β s (β t) = 0 := by
    have hpt : β t = subspacePt β (2 ^ t) := by
      have hlt : 2 ^ t < 2 ^ (t + 1) := Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self t)
      rw [subspacePt_eq_psum β hlt]
      rw [psum_congr (t + 1) _ (fun b => if b = t then β t else 0) (fun b hb => by
        by_cases hbt : b = t
        · subst hbt; simp [Nat.testBit_two_pow_self]
        · simp [hbt, Ne.symm hbt]),
        Dsig.Crypto.ZkSumcheckChar2.psum_single (t + 1) t (fun _ => β t),
        ite_eq_left (Nat.lt_succ_self t)]
    rw [hpt]
    exact subspacePoly_vanishes_on_subspace β (Nat.pow_lt_pow_right (by decide) hts)
  rw [subspacePoly_add gf2_64_two_eq_zero, hvan]
  grind

private theorem lchEvalFrom_add_beta_lt (β : Nat → GF2_64) {t step : Nat} (ht : t < step)
    (m : Nat) (p : Nat → E) (X : GF2_64) :
    lchEvalFrom β step m p (X + β t) = lchEvalFrom β step m p X := by
  unfold lchEvalFrom
  apply rsum_congr' (2 ^ m)
  intro S _
  congr 2
  exact pprod_congr m _ _ fun b _ => by
    rw [normSubspacePoly_add_beta_gt β (by omega : t < step + b) X]

/-- **Pair-fold evaluation theorem (`evalStagePoly_foldStep`):**
One `foldPoly` + `foldHigh` step evaluates at EVERY `X` to `BinPcsVerify.foldPair` applied to the
pair `(eval(X), eval(X + β_step))` at coordinates `(Y_step(X), Y_{step + 1}(X))`. -/
theorem evalStagePoly_foldStep (β : Nat → GF2_64) (step m : Nat) (hm : m < 64)
    (p : Nat → E) (hi a b : E) (X : GF2_64)
    (hnz : ∀ t, t ≤ m + 1 → subspacePoly β (step + t) (β (step + t)) ≠ 0) :
    evalStagePoly β (step + 1) m (foldPoly p (scalesAt β (step + 1)) a b)
      (foldHigh m p (scalesAt β (step + 1)) b hi) X =
    foldPair (evalStagePoly β step (m + 1) p hi X)
      (evalStagePoly β step (m + 1) p hi (X + β step))
      (normSubspacePoly β step X) (normSubspacePoly β (step + 1) X) a b := by
  -- Expand LHS via `lchEvalFrom_timesY`
  have hL : evalStagePoly β (step + 1) m (foldPoly p (scalesAt β (step + 1)) a b)
        (foldHigh m p (scalesAt β (step + 1)) b hi) X =
      add (add (lchEvalFrom β (step + 1) m (fun j => p (2 * j)) X)
               (mul hi (ofLimb0 (normSubspacePoly β (step + 1 + m) X))))
          (mul (add a (mulG b (normSubspacePoly β (step + 1) X)))
               (lchEvalFrom β (step + 1) m (fun j => p (2 * j + 1)) X)) := by
    unfold evalStagePoly foldPoly foldHigh
    have hadd : lchEvalFrom β (step + 1) m
          (fun j => add (add (p (2 * j)) (mul a (p (2 * j + 1))))
                        (mul b (timesYOdd p (scalesAt β (step + 1)) j))) X =
        add (add (lchEvalFrom β (step + 1) m (fun j => p (2 * j)) X)
                 (mul a (lchEvalFrom β (step + 1) m (fun j => p (2 * j + 1)) X)))
            (mul b (lchEvalFrom β (step + 1) m (timesY (fun j => p (2 * j + 1)) (scalesAt β (step + 1))) X)) := by
      unfold lchEvalFrom
      rw [← rsum_mul', ← rsum_mul', ← rsum_add', ← rsum_add']
      apply rsum_congr' (2 ^ m)
      intro j _
      dsimp only
      rw [timesYOdd_eq_timesY]
      field_alg
    rw [hadd]
    have hty := lchEvalFrom_timesY β (step + 1) m hm (fun j => p (2 * j + 1)) X
      (fun t ht => by simpa only [show step + 1 + t = step + (t + 1) by omega] using hnz (t + 1) (by omega))
    have hhi_idx : 2 * 2 ^ m - 1 = 2 * (2 ^ m - 1) + 1 := by have := Nat.two_pow_pos m; omega
    rw [hhi_idx, mulG_eq, right_distrib, mul_assoc]
    have hty_b : mul b (add (lchEvalFrom β (step + 1) m
          (timesY (fun j => p (2 * j + 1)) (scalesAt β (step + 1))) X)
          (mul (mulG (p (2 * (2 ^ m - 1) + 1)) (scalesAt β (step + 1) m))
               (ofLimb0 (normSubspacePoly β (step + 1 + m) X)))) =
        mul b (mul (ofLimb0 (normSubspacePoly β (step + 1) X))
                   (lchEvalFrom β (step + 1) m (fun j => p (2 * j + 1)) X)) :=
      congrArg (mul b) hty.symm
    rw [left_distrib] at hty_b
    rw [mulG_eq] at hty_b
    calc add (add (add (lchEvalFrom β (step + 1) m (fun j => p (2 * j)) X)
                       (mul a (lchEvalFrom β (step + 1) m (fun j => p (2 * j + 1)) X)))
                  (mul b (lchEvalFrom β (step + 1) m
                    (timesY (fun j => p (2 * j + 1)) (scalesAt β (step + 1))) X)))
             (add (mul hi (ofLimb0 (normSubspacePoly β (step + 1 + m) X)))
                  (mul b (mul (mul (ofLimb0 (scalesAt β (step + 1) m)) (p (2 * (2 ^ m - 1) + 1)))
                              (ofLimb0 (normSubspacePoly β (step + 1 + m) X)))))
        = add (add (lchEvalFrom β (step + 1) m (fun j => p (2 * j)) X)
                   (mul hi (ofLimb0 (normSubspacePoly β (step + 1 + m) X))))
              (add (mul a (lchEvalFrom β (step + 1) m (fun j => p (2 * j + 1)) X))
                   (add (mul b (lchEvalFrom β (step + 1) m
                          (timesY (fun j => p (2 * j + 1)) (scalesAt β (step + 1))) X))
                        (mul b (mul (mul (ofLimb0 (scalesAt β (step + 1) m)) (p (2 * (2 ^ m - 1) + 1)))
                                    (ofLimb0 (normSubspacePoly β (step + 1 + m) X)))))) := by
            field_alg
      _ = _ := by rw [hty_b, mulG_eq]; field_alg
  rw [hL]
  -- Expand RHS via `lchEvalFrom_even_odd` at `X` and `X + β step`
  unfold evalStagePoly foldPair
  rw [lchEvalFrom_even_odd β step m p X, lchEvalFrom_even_odd β step m p (X + β step),
    lchEvalFrom_add_beta_lt β (Nat.lt_succ_self step) m (fun j => p (2 * j)) X,
    lchEvalFrom_add_beta_lt β (Nat.lt_succ_self step) m (fun j => p (2 * j + 1)) X,
    normSubspacePoly_add_beta_eq β step X (hnz 0 (Nat.zero_le _)),
    normSubspacePoly_add_beta_gt β (show step < step + (m + 1) by omega) X,
    ofLimb0_add', ofLimb0_one']
  have hidx_step : step + (m + 1) = step + 1 + m := by omega
  rw [hidx_step]
  generalize lchEvalFrom β (step + 1) m (fun j => p (2 * j)) X = Ev
  generalize lchEvalFrom β (step + 1) m (fun j => p (2 * j + 1)) X = Od
  generalize mul hi (ofLimb0 (normSubspacePoly β (step + 1 + m) X)) = Hi
  generalize ofLimb0 (normSubspacePoly β step X) = Y0
  generalize mulG b (normSubspacePoly β (step + 1) X) = bY1
  have h2E := ext320_twice Ev
  have h2H := ext320_twice Hi
  have h2Y := ext320_twice (mul Y0 Od)
  have hsum : add (add (add Ev (mul Y0 Od)) Hi) (add (add Ev (mul (add Y0 one) Od)) Hi) = Od := by
    calc _ = add (add (add Ev Ev) (add Hi Hi)) (add (mul Y0 Od) (mul (add Y0 one) Od)) := by field_alg
      _ = add (mul Y0 Od) (add (mul Y0 Od) Od) := by rw [h2E, h2H, add_zero, zero_add, right_distrib, one_mul]
      _ = Od := by rw [← add_assoc, h2Y, zero_add]
  rw [hsum]
  have h2Y' := ext320_twice (mul Y0 Od)
  calc add (add Ev Hi) (mul (add a bY1) Od)
      = add (add (add Ev Hi) (mul (add a bY1) Od)) (add (mul Y0 Od) (mul Y0 Od)) := by rw [h2Y', add_zero]
    _ = _ := by field_alg

/-- Recursive per-row affine fold weights `(c0 u, c1 u)` (exact `FiberPads.affine_fold_weights`
over `f0` rounds). -/
def stepRowWeight (aScale : GF2_64) (a b : E) (bit : Bool) (c0 c1 : E) : E × E :=
  if bit then
    (mul a (add c0 c1), add (mulG c1 aScale) (mul b (add c0 c1)))
  else
    (add c0 (mul a c0), add (mulG c1 aScale) (mul b c0))

def rowWeightsAt (β : Nat → GF2_64) : Nat → List (E × E) → Nat → E × E → E × E
  | _, [], _, cw => cw
  | t, (a, b) :: rs, u, (c0, c1) =>
    rowWeightsAt β (t + 1) rs (u / 2) (stepRowWeight (stepScale β t) a b (u % 2 = 1) c0 c1)

/-- The `BinExt320` weight pair `(c0_u, c1_u)` of row `u` after `rs.length` stage-0 fold rounds. -/
def rowFoldWeight (β : Nat → GF2_64) (rs : List (E × E)) (u : Nat) : E × E :=
  rowWeightsAt β 0 rs u (one, zero)

/-- Limb `r : Fin 5` of `c0_u` and `c1_u` for `OpeningShipped.stage`. -/
def stage0C0 (β : Nat → GF2_64) (rs : List (E × E)) (u : Nat) (r : Fin 5) : GF2_64 :=
  coeff (rowFoldWeight β rs u).1.val r.val

def stage0C1 (β : Nat → GF2_64) (rs : List (E × E)) (u : Nat) (r : Fin 5) : GF2_64 :=
  coeff (rowFoldWeight β rs u).2.val r.val

/-- Lagrange basis polynomial `L_v(Y_step .. Y_{step + k - 1})` for `v < 2^k`. -/
def rowLagrange (β : Nat → GF2_64) (step k v : Nat) (X : GF2_64) : GF2_64 :=
  pprod k fun b => if v.testBit b then normSubspacePoly β (step + b) X else 1 + normSubspacePoly β (step + b) X

private theorem mlRead_eq_psum_rowLagrange (β : Nat → GF2_64) (step : Nat) (X : GF2_64) :
    ∀ (k : Nat) (f : Nat → GF2_64),
      Dsig.Crypto.OpeningPads.mlRead k (fun b => normSubspacePoly β (step + b) X) f =
        psum (2 ^ k) (fun v => f v * rowLagrange β step k v X)
  | 0, f => by simp [Dsig.Crypto.OpeningPads.mlRead, psum, rowLagrange, pprod]; grind
  | k + 1, f => by
    simp only [Dsig.Crypto.OpeningPads.mlRead]
    rw [mlRead_eq_psum_rowLagrange β step X k f,
        mlRead_eq_psum_rowLagrange β step X k (fun y => f (2 ^ k + y)),
        Nat.pow_succ, Nat.mul_two, psum_split]
    have hlo : (1 - normSubspacePoly β (step + k) X) *
          psum (2 ^ k) (fun v => f v * rowLagrange β step k v X) =
        psum (2 ^ k) (fun v => f v * rowLagrange β step (k + 1) v X) := by
      rw [← psum_mul_left]
      apply psum_congr (2 ^ k)
      intro v hv
      unfold rowLagrange
      simp only [pprod, Nat.testBit_lt_two_pow hv, Bool.false_eq_true, ↓reduceIte]
      have hneg := Dsig.Crypto.CosetZkBaseFold.char2_neg_eq gf2_64_two_eq_zero (normSubspacePoly β (step + k) X)
      grind
    have hhi : normSubspacePoly β (step + k) X *
          psum (2 ^ k) (fun v => f (2 ^ k + v) * rowLagrange β step k v X) =
        psum (2 ^ k) (fun v => f (2 ^ k + v) * rowLagrange β step (k + 1) (2 ^ k + v) X) := by
      rw [← psum_mul_left]
      apply psum_congr (2 ^ k)
      intro v hv
      unfold rowLagrange
      simp only [pprod, Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hv,
        Bool.not_false, ↓reduceIte]
      have hpre : (pprod k fun b => if (2 ^ k + v).testBit b then normSubspacePoly β (step + b) X
            else 1 + normSubspacePoly β (step + b) X) =
          pprod k fun b => if v.testBit b then normSubspacePoly β (step + b) X
            else 1 + normSubspacePoly β (step + b) X :=
        pprod_congr k _ _ fun b hb => by rw [Nat.testBit_two_pow_add_gt hb]
      rw [hpre]; grind
    rw [hlo, hhi]

private theorem rowLagrange_succ_low (β : Nat → GF2_64) (step k v : Nat) (X : GF2_64) :
    rowLagrange β step (k + 1) v X =
      (if v % 2 = 1 then normSubspacePoly β step X else 1 + normSubspacePoly β step X) *
        rowLagrange β (step + 1) k (v / 2) X := by
  unfold rowLagrange
  rw [Nat.add_comm k 1, pprod_split 1 k]
  simp only [pprod, Nat.testBit_zero, Nat.add_zero]
  have h1 : (if decide (v % 2 = 1) = true then normSubspacePoly β step X else 1 + normSubspacePoly β step X) =
      if v % 2 = 1 then normSubspacePoly β step X else 1 + normSubspacePoly β step X := by
    by_cases h : v % 2 = 1 <;> simp [h]
  have htail : (pprod k fun i => if v.testBit (1 + i) then normSubspacePoly β (step + (1 + i)) X
        else 1 + normSubspacePoly β (step + (1 + i)) X) =
      pprod k fun b => if (v / 2).testBit b then normSubspacePoly β (step + 1 + b) X
        else 1 + normSubspacePoly β (step + 1 + b) X :=
    pprod_congr k _ _ fun i _ => by
      rw [Nat.add_comm 1 i, Nat.testBit_succ, show step + (i + 1) = step + 1 + i by omega]
  rw [htail, h1]; grind

private theorem rowLagrange_add_beta_lt (β : Nat → GF2_64) {t step : Nat} (ht : t < step)
    (k v : Nat) (X : GF2_64) :
    rowLagrange β step k v (X + β t) = rowLagrange β step k v X := by
  unfold rowLagrange
  exact pprod_congr k _ _ fun b _ => by
    rw [normSubspacePoly_add_beta_gt β (by omega : t < step + b) X]

private theorem stepRowWeight_foldPair (β : Nat → GF2_64) (t : Nat) (a b c0 c1 : E) (bit : Bool)
    (X : GF2_64) (h0 : subspacePoly β t (β t) ≠ 0) (h1 : subspacePoly β (t + 1) (β (t + 1)) ≠ 0) :
    let cw := stepRowWeight (stepScale β t) a b bit c0 c1
    let factor (x : GF2_64) : E :=
      mul (add c0 (mul c1 (ofLimb0 (normSubspacePoly β t x))))
          (ofLimb0 (if bit then normSubspacePoly β t x else 1 + normSubspacePoly β t x))
    add cw.1 (mul cw.2 (ofLimb0 (normSubspacePoly β (t + 1) X))) =
      foldPair (factor X) (factor (X + β t))
        (normSubspacePoly β t X) (normSubspacePoly β (t + 1) X) a b := by
  dsimp only
  unfold stepRowWeight foldPair
  rw [normSubspacePoly_add_beta_eq β t X h0]
  have hsq := normSubspacePoly_sq_add β t X h0 h1
  have hsqE : mul (ofLimb0 (m := mExt) (normSubspacePoly β t X))
      (ofLimb0 (m := mExt) (normSubspacePoly β t X)) =
      add (ofLimb0 (m := mExt) (normSubspacePoly β t X))
          (mul (ofLimb0 (m := mExt) (stepScale β t))
               (ofLimb0 (m := mExt) (normSubspacePoly β (t + 1) X))) := by
    have := congrArg (ofLimb0 (m := mExt)) hsq
    rw [ofLimb0_add', ofLimb0_mul', ofLimb0_mul'] at this
    have h2 := ext320_twice (ofLimb0 (normSubspacePoly β t X))
    calc mul (ofLimb0 (normSubspacePoly β t X)) (ofLimb0 (normSubspacePoly β t X))
        = add (add (mul (ofLimb0 (normSubspacePoly β t X)) (ofLimb0 (normSubspacePoly β t X)))
                   (ofLimb0 (normSubspacePoly β t X)))
              (ofLimb0 (normSubspacePoly β t X)) := by rw [add_assoc, h2, add_zero]
      _ = _ := by rw [this, add_comm]
  have h2_c0 := ext320_twice c0
  have h2_c1 := ext320_twice c1
  have h2g := gf2_64_two_eq_zero
  cases bit
  · simp only [Bool.false_eq_true, ↓reduceIte, mulG_eq]
    have h1p : (1 : GF2_64) + (normSubspacePoly β t X + 1) = normSubspacePoly β t X := by grind
    rw [h1p, ofLimb0_add', ofLimb0_add', ofLimb0_one']
    generalize ofLimb0 (normSubspacePoly β t X) = Y0 at hsqE ⊢
    generalize ofLimb0 (normSubspacePoly β (t + 1) X) = Y1 at hsqE ⊢
    generalize ofLimb0 (stepScale β t) = aS at hsqE ⊢
    have h2Y := ext320_twice Y0
    have h2c1Y := ext320_twice (mul c1 Y0)
    have h2c0Y := ext320_twice (mul c0 Y0)
    have h2c1Y2 := ext320_twice (mul c1 (mul Y0 Y0))
    have hdiff : add (mul (add c0 (mul c1 Y0)) (add one Y0)) (mul (add c0 (mul c1 (add Y0 one))) Y0) = c0 := by
      have h1' : mul (add c0 (mul c1 Y0)) (add one Y0) =
          add (add c0 (mul c0 Y0)) (add (mul c1 Y0) (mul c1 (mul Y0 Y0))) := by field_alg
      have h2' : mul (add c0 (mul c1 (add Y0 one))) Y0 =
          add (mul c0 Y0) (add (mul c1 (mul Y0 Y0)) (mul c1 Y0)) := by field_alg
      rw [h1', h2']
      calc _ = add c0 (add (add (mul c0 Y0) (mul c0 Y0))
                           (add (add (mul c1 Y0) (mul c1 Y0))
                                (add (mul c1 (mul Y0 Y0)) (mul c1 (mul Y0 Y0))))) := by field_alg
        _ = c0 := by rw [h2c0Y, h2c1Y, h2c1Y2, add_zero, add_zero, add_zero]
    rw [hdiff]
    have h1' : mul (add c0 (mul c1 Y0)) (add one Y0) =
        add (add c0 (mul c0 Y0)) (add (mul c1 Y0) (mul c1 (mul Y0 Y0))) := by field_alg
    rw [h1', hsqE, left_distrib]
    calc _ = add (add (add c0 (mul a c0)) (mul (mul aS c1) Y1)) (mul (mul b c0) Y1) := by field_alg
      _ = add (add (add c0 (mul a c0)) (mul (mul aS c1) Y1))
              (add (mul (mul b c0) Y1) (add (add (mul c0 Y0) (mul c0 Y0)) (add (mul c1 Y0) (mul c1 Y0)))) := by
            rw [h2c0Y, h2c1Y, add_zero, add_zero]
      _ = _ := by field_alg
  · simp only [↓reduceIte, mulG_eq]
    rw [ofLimb0_add', ofLimb0_one']
    generalize ofLimb0 (normSubspacePoly β t X) = Y0 at hsqE ⊢
    generalize ofLimb0 (normSubspacePoly β (t + 1) X) = Y1 at hsqE ⊢
    generalize ofLimb0 (stepScale β t) = aS at hsqE ⊢
    have h2c0Y := ext320_twice (mul c0 Y0)
    have h2c1Y := ext320_twice (mul c1 Y0)
    have h2c1Y2 := ext320_twice (mul c1 (mul Y0 Y0))
    have hdiff : add (mul (add c0 (mul c1 Y0)) Y0)
        (mul (add c0 (mul c1 (add Y0 one))) (add Y0 one)) = add c0 c1 := by
      have h1' : mul (add c0 (mul c1 Y0)) Y0 = add (mul c0 Y0) (mul c1 (mul Y0 Y0)) := by field_alg
      have h2' : mul (add c0 (mul c1 (add Y0 one))) (add Y0 one) =
          add (add c0 c1) (add (mul c0 Y0) (add (mul c1 (mul Y0 Y0)) (add (mul c1 Y0) (mul c1 Y0)))) := by
            field_alg
      rw [h1', h2', h2c1Y, add_zero]
      calc _ = add (add c0 c1) (add (add (mul c0 Y0) (mul c0 Y0))
                                    (add (mul c1 (mul Y0 Y0)) (mul c1 (mul Y0 Y0)))) := by field_alg
        _ = add c0 c1 := by rw [h2c0Y, h2c1Y2, add_zero, add_zero]
    rw [hdiff]
    have h1' : mul (add c0 (mul c1 Y0)) Y0 = add (mul c0 Y0) (mul c1 (mul Y0 Y0)) := by field_alg
    rw [h1', hsqE, left_distrib]
    calc _ = add (add (mul a (add c0 c1)) (mul (mul aS c1) Y1)) (mul (mul b (add c0 c1)) Y1) := by field_alg
      _ = add (add (mul a (add c0 c1)) (mul (mul aS c1) Y1))
              (add (mul (mul b (add c0 c1)) Y1)
                   (add (add (mul c0 Y0) (mul c0 Y0)) (add (mul c1 Y0) (mul c1 Y0)))) := by
            rw [h2c0Y, h2c1Y, add_zero, add_zero]
      _ = _ := by field_alg

/-- Row-wise folded polynomial evaluation after `t` rounds of `rs.take t`. -/
def rowFoldedEval (β : Nat → GF2_64) (f0 rb : Nat) (x : Table) (rs : List (E × E))
    (t : Nat) (X : GF2_64) : E :=
  rsum (2 ^ f0) fun u =>
    let cw := rowWeightsAt β 0 (rs.take t) u (one, zero)
    mul (add cw.1 (mul cw.2 (ofLimb0 (normSubspacePoly β t X))))
        (mul (ofLimb0 (rowLagrange β t (f0 - t) (u / 2 ^ t) X))
             (ofLimb0 (Dsig.Crypto.OpeningPads.mlRead rb
               (fun s => normSubspacePoly β (f0 + s) X) (fun y => x (u, y)))))

private theorem rowWeightsAt_append (β : Nat → GF2_64) :
    ∀ (t : Nat) (xs ys : List (E × E)) (u : Nat) (cw : E × E),
      rowWeightsAt β t (xs ++ ys) u cw =
        rowWeightsAt β (t + xs.length) ys (u / 2 ^ xs.length) (rowWeightsAt β t xs u cw)
  | t, [], ys, u, cw => by simp [rowWeightsAt]
  | t, (a, b) :: xs, ys, u, (c0, c1) => by
    simp only [List.cons_append, rowWeightsAt, List.length_cons]
    rw [rowWeightsAt_append β (t + 1) xs ys (u / 2),
      show t + 1 + xs.length = t + (xs.length + 1) by omega,
      Nat.div_div_eq_div_mul, Nat.mul_comm 2, Nat.pow_succ]

private theorem foldPair_rsum (n : Nat) (f g : Nat → E) (x y : GF2_64) (a b : E) :
    rsum n (fun i => foldPair (f i) (g i) x y a b) =
      foldPair (rsum n f) (rsum n g) x y a b := by
  unfold foldPair
  rw [rsum_add', rsum_mul', rsum_add']

private theorem foldPair_mul_const (lo hi c : E) (x y : GF2_64) (a b : E) :
    foldPair (mul lo c) (mul hi c) x y a b = mul (foldPair lo hi x y a b) c := by
  unfold foldPair; field_alg

/-- **Exact `f0`-round stage-0 fold identity (`stage0Fold_eval_eq_rowFolded`):**
For every `t ≤ f0` and every `X : GF2_64`, evaluating the output `(p_t, hi_t)` of `t` fold rounds
equals `rowFoldedEval β f0 rb x rs t X`. -/
theorem stage0Fold_eval_eq_rowFolded (β : Nat → GF2_64) (f0 rb : Nat) (hf0rb : f0 + rb < 64)
    (w0 : Nat → E) (rs : List (E × E)) (hrs : rs.length = f0) (x : Table)
    (hnz : ∀ t, t ≤ f0 + rb → subspacePoly β t (β t) ≠ 0) :
    ∀ t, t ≤ f0 → ∀ X : GF2_64,
      let out := runFoldRounds (fun s => scalesAt β (s + 1)) (f0 + rb) 0
        (fun S => ofLimb0 (mobius (f0 + rb) (codeWord f0 rb x) S)) w0 zero (rs.take t)
      evalStagePoly β t (f0 + rb - t) out.pCur out.high X = rowFoldedEval β f0 rb x rs t X := by
  -- Helper: running `rs1 ++ [pair]` is one `foldPoly`/`foldHigh` step past `rs1`
  have run_snoc : ∀ (n step : Nat) (p w : Nat → E) (hi : E) (xs : List (E × E)) (ab : E × E),
      xs.length + 1 ≤ n →
      let o1 := runFoldRounds (fun s => scalesAt β (s + 1)) n step p w hi xs
      let o2 := runFoldRounds (fun s => scalesAt β (s + 1)) n step p w hi (xs ++ [ab])
      o2.pCur = foldPoly o1.pCur (scalesAt β (step + xs.length + 1)) ab.1 ab.2 ∧
      o2.high = foldHigh (n - xs.length - 1) o1.pCur (scalesAt β (step + xs.length + 1)) ab.2 o1.high := by
    intro n step p w hi xs ab
    induction xs generalizing n step p w hi with
    | nil =>
      intro hn
      cases n with
      | zero => simp at hn
      | succ m =>
        simp only [List.nil_append, List.length_nil, Nat.add_zero, Nat.sub_zero, Nat.add_sub_cancel,
          runFoldRounds, and_self]
    | cons h xs ih =>
      intro hn
      cases n with
      | zero => simp at hn
      | succ m =>
        simp only [List.cons_append, List.length_cons, runFoldRounds] at hn ⊢
        have ih' := ih m (step + 1)
          (foldPoly p (scalesAt β (step + 1)) h.1 h.2)
          (foldWeight w h.1)
          (foldHigh m p (scalesAt β (step + 1)) h.2 hi) (by omega)
        simpa only [show step + 1 + xs.length + 1 = step + (xs.length + 1) + 1 by omega,
          show m - xs.length - 1 = m + 1 - (xs.length + 1) - 1 by omega] using ih'
  intro t
  induction t with
  | zero =>
    intro _ X
    simp only [List.take_zero, runFoldRounds, evalStagePoly, Nat.sub_zero, zero_mul, add_zero]
    -- At `t = 0`, `lchEvalFrom β 0 (f0 + rb) (ofLimb0 ∘ mobius (codeWord x)) X = ofLimb0 (codeword x X)`
    have hL : lchEvalFrom β 0 (f0 + rb)
          (fun S => ofLimb0 (mobius (f0 + rb) (codeWord f0 rb x) S)) X =
        ofLimb0 (codeword β f0 rb (flat rb x) X) := by
      unfold codeword lchEval lchEvalFrom codeWord
      rw [ofLimb0_psum]
      apply rsum_congr' (2 ^ (f0 + rb))
      intro S hS
      rw [← ofLimb0_mul', Dsig.Crypto.CosetZkBaseFold.normNovelBasis_eq_pprod β hS X]
      congr 2
      exact pprod_congr (f0 + rb) _ _ fun b _ => by simp
    rw [hL, codeword_rows gf2_64_two_eq_zero β f0 rb (flat rb x) X]
    have hrowsOf : ∀ u y, y < 2 ^ rb → Dsig.Crypto.OpeningShipped.rowsOf rb (flat rb x) (u, y) = x (u, y) := by
      intro u y hy
      unfold Dsig.Crypto.OpeningShipped.rowsOf flat
      rw [Nat.mul_comm u, Nat.mul_add_div (Nat.two_pow_pos rb), Nat.div_eq_of_lt hy, Nat.add_zero,
        Nat.mul_add_mod, Nat.mod_eq_of_lt hy]
    have hml : Dsig.Crypto.OpeningPads.mlRead f0 (fun i => normSubspacePoly β i X)
          (fun u => Dsig.Crypto.OpeningPads.mlRead rb (fun s => normSubspacePoly β (f0 + s) X)
            (fun y => Dsig.Crypto.OpeningShipped.rowsOf rb (flat rb x) (u, y))) =
        psum (2 ^ f0) (fun u =>
          Dsig.Crypto.OpeningPads.mlRead rb (fun s => normSubspacePoly β (f0 + s) X) (fun y => x (u, y)) *
            rowLagrange β 0 f0 u X) := by
      have h0b : (fun i => normSubspacePoly β i X) = fun b => normSubspacePoly β (0 + b) X :=
        funext fun b => by rw [Nat.zero_add]
      rw [h0b, mlRead_eq_psum_rowLagrange β 0 X f0]
      apply psum_congr (2 ^ f0)
      intro u _
      congr 1
      exact Dsig.Crypto.OpeningPads.mlRead_congr _ rb _ _ fun y hy => hrowsOf u y hy
    rw [hml, ofLimb0_psum]
    unfold rowFoldedEval
    apply rsum_congr' (2 ^ f0)
    intro u _
    simp only [List.take_zero, rowWeightsAt, zero_mul, add_zero, one_mul, Nat.sub_zero,
      Nat.pow_zero, Nat.div_one, ← ofLimb0_mul']
    congr 1; grind
  | succ t ih =>
    intro ht X
    have htLt : t < rs.length := by omega
    have htake : rs.take (t + 1) = rs.take t ++ [rs[t]'htLt] := List.take_succ_eq_append_getElem htLt
    have hlenTake : (rs.take t).length = t := by simp [Nat.min_eq_left (by omega : t ≤ rs.length)]
    obtain ⟨hpEq, hhEq⟩ := run_snoc (f0 + rb) 0
      (fun S => ofLimb0 (mobius (f0 + rb) (codeWord f0 rb x) S)) w0 zero (rs.take t) (rs[t]'htLt)
      (by rw [hlenTake]; omega)
    dsimp only at hpEq hhEq ⊢
    rw [htake, hpEq, hhEq, hlenTake, Nat.zero_add]
    have hsub : f0 + rb - t = (f0 + rb - (t + 1)) + 1 := by omega
    have hsub1 : f0 + rb - t - 1 = f0 + rb - (t + 1) := by omega
    rw [hsub1]
    have hstep := evalStagePoly_foldStep β t (f0 + rb - (t + 1)) (by omega)
      (runFoldRounds (fun s => scalesAt β (s + 1)) (f0 + rb) 0
        (fun S => ofLimb0 (mobius (f0 + rb) (codeWord f0 rb x) S)) w0 zero (rs.take t)).pCur
      (runFoldRounds (fun s => scalesAt β (s + 1)) (f0 + rb) 0
        (fun S => ofLimb0 (mobius (f0 + rb) (codeWord f0 rb x) S)) w0 zero (rs.take t)).high
      (rs[t]'htLt).1 (rs[t]'htLt).2 X
      (fun s hs => hnz (t + s) (by omega))
    rw [hstep, ← hsub, ih (by omega) X, ih (by omega) (X + β t)]
    -- Match `foldPair (rowFoldedEval t X) (rowFoldedEval t (X + β t))` with `rowFoldedEval (t + 1) X`
    unfold rowFoldedEval
    rw [← foldPair_rsum]
    apply rsum_congr' (2 ^ f0)
    intro u _
    have hft : f0 - t = (f0 - (t + 1)) + 1 := by omega
    have hml_inv : Dsig.Crypto.OpeningPads.mlRead rb (fun s => normSubspacePoly β (f0 + s) (X + β t))
          (fun y => x (u, y)) =
        Dsig.Crypto.OpeningPads.mlRead rb (fun s => normSubspacePoly β (f0 + s) X)
          (fun y => x (u, y)) :=
      Dsig.Crypto.CosetPads.mlRead_congr_coords rb _ _ _ fun s _ =>
        normSubspacePoly_add_beta_gt β (by omega : t < f0 + s) X
    rw [hft, rowLagrange_succ_low β t (f0 - (t + 1)) (u / 2 ^ t) X,
      rowLagrange_succ_low β t (f0 - (t + 1)) (u / 2 ^ t) (X + β t),
      rowLagrange_add_beta_lt β (Nat.lt_succ_self t) (f0 - (t + 1)) ((u / 2 ^ t) / 2) X,
      hml_inv, ofLimb0_mul', ofLimb0_mul']
    have hdiv2 : (u / 2 ^ t) / 2 = u / 2 ^ (t + 1) := by
      rw [Nat.div_div_eq_div_mul, Nat.pow_succ]
    rw [hdiv2]
    let tail : E := mul (ofLimb0 (rowLagrange β (t + 1) (f0 - (t + 1)) (u / 2 ^ (t + 1)) X))
      (ofLimb0 (Dsig.Crypto.OpeningPads.mlRead rb (fun s => normSubspacePoly β (f0 + s) X)
        (fun y => x (u, y))))
    have hL1 : mul (add (rowWeightsAt β 0 (rs.take t) u (one, zero)).1
          (mul (rowWeightsAt β 0 (rs.take t) u (one, zero)).2 (ofLimb0 (normSubspacePoly β t X))))
        (mul (mul (ofLimb0 (if (u / 2 ^ t) % 2 = 1 then normSubspacePoly β t X else 1 + normSubspacePoly β t X))
                  (ofLimb0 (rowLagrange β (t + 1) (f0 - (t + 1)) (u / 2 ^ (t + 1)) X)))
             (ofLimb0 (Dsig.Crypto.OpeningPads.mlRead rb (fun s => normSubspacePoly β (f0 + s) X)
               (fun y => x (u, y))))) =
      mul (mul (add (rowWeightsAt β 0 (rs.take t) u (one, zero)).1
                 (mul (rowWeightsAt β 0 (rs.take t) u (one, zero)).2 (ofLimb0 (normSubspacePoly β t X))))
               (ofLimb0 (if decide ((u / 2 ^ t) % 2 = 1) then normSubspacePoly β t X else 1 + normSubspacePoly β t X)))
          tail := by
      dsimp only [tail]; by_cases hb : (u / 2 ^ t) % 2 = 1 <;> simp [hb] <;> field_alg
    have hL2 : mul (add (rowWeightsAt β 0 (rs.take t) u (one, zero)).1
          (mul (rowWeightsAt β 0 (rs.take t) u (one, zero)).2 (ofLimb0 (normSubspacePoly β t (X + β t)))))
        (mul (mul (ofLimb0 (if (u / 2 ^ t) % 2 = 1 then normSubspacePoly β t (X + β t) else 1 + normSubspacePoly β t (X + β t)))
                  (ofLimb0 (rowLagrange β (t + 1) (f0 - (t + 1)) (u / 2 ^ (t + 1)) X)))
             (ofLimb0 (Dsig.Crypto.OpeningPads.mlRead rb (fun s => normSubspacePoly β (f0 + s) X)
               (fun y => x (u, y))))) =
      mul (mul (add (rowWeightsAt β 0 (rs.take t) u (one, zero)).1
                 (mul (rowWeightsAt β 0 (rs.take t) u (one, zero)).2 (ofLimb0 (normSubspacePoly β t (X + β t)))))
               (ofLimb0 (if decide ((u / 2 ^ t) % 2 = 1) then normSubspacePoly β t (X + β t) else 1 + normSubspacePoly β t (X + β t))))
          tail := by
      dsimp only [tail]; by_cases hb : (u / 2 ^ t) % 2 = 1 <;> simp [hb] <;> field_alg
    rw [hL1, hL2, foldPair_mul_const]
    have hsw := stepRowWeight_foldPair β t (rs[t]'htLt).1 (rs[t]'htLt).2
      (rowWeightsAt β 0 (rs.take t) u (one, zero)).1
      (rowWeightsAt β 0 (rs.take t) u (one, zero)).2
      (decide ((u / 2 ^ t) % 2 = 1)) X (hnz t (by omega)) (hnz (t + 1) (by omega))
    rw [← hsw]
    congr 1
    rw [htake, rowWeightsAt_append β 0 (rs.take t) [rs[t]'htLt] u (one, zero),
      hlenTake, Nat.zero_add]
    simp only [rowWeightsAt]

/-- At `t = f0` on `gf64StdBasis`, limb `l` of `evalStagePoly` equals `OpeningShipped.stage` at the
folded point `w = c_tw * W_{f0}(X)`! -/
theorem stage0Fold_limb_eq_stage (p : Row)
    (hD : p.bitVars - 6 + p.logInvRate < 64)
    (hfsn : f0 p + rowBits p ≤ p.bitVars - 6 + p.logInvRate)
    (w0 : Nat → E) (rsFold : List (E × E)) (hrs : rsFold.length = f0 p) (x : Table) :
    let f := f0 p
    let rb := rowBits p
    let out := runFoldRounds (fun s => scalesAt gf64StdBasis (s + 1)) (f + rb) 0
      (fun S => ofLimb0 (mobius (f + rb) (codeWord f rb x) S)) w0 zero rsFold
    ∃ c_tw : GF2_64, c_tw ≠ 0 ∧ gamma p = foldedBasis gf64StdBasis f c_tw ∧
      ∀ (X : GF2_64) (l : Fin 5),
        coeff (evalStagePoly gf64StdBasis f rb out.pCur out.high X).val l.val =
          stage (gamma p) (normKappa (gamma p)) rb (rows p)
            (stage0C0 gf64StdBasis rsFold) (stage0C1 gf64StdBasis rsFold) x
            (c_tw * subspacePoly gf64StdBasis f X, l) := by
  intro f rb out
  let D := p.bitVars - 6 + p.logInvRate
  have hind0 := gf64_independent hD
  have hfD : f ≤ D := by dsimp only [f, D]; omega
  obtain ⟨c_sc, hc_sc, hcb⟩ := codeBasis_eq_foldedBasis gf2_64_two_eq_zero hind0 f hfD
  have hb0 : foldedBasis gf64StdBasis f c_sc 0 ≠ 0 :=
    mul_ne_zero' hc_sc (basis_norm_ne_zero hind0 (show f + 0 ≤ D by omega))
  let c_tw := (foldedBasis gf64StdBasis f c_sc 0)⁻¹ * c_sc
  have hc_tw : c_tw ≠ 0 := mul_ne_zero' (inv_ne_zero' hb0) hc_sc
  have hγ_eq : gamma p = foldedBasis gf64StdBasis f c_tw := by
    unfold gamma
    rw [hcb]
    funext t
    simp only [twiddleBasis, c_tw, foldedBasis]
    grind
  refine ⟨c_tw, hc_tw, hγ_eq, fun X l => ?_⟩
  have hnz : ∀ t, t ≤ f + rb → subspacePoly gf64StdBasis t (gf64StdBasis t) ≠ 0 :=
    fun t ht => basis_norm_ne_zero hind0 (by omega)
  have hev := stage0Fold_eval_eq_rowFolded gf64StdBasis f rb (by omega) w0 rsFold hrs x hnz f (Nat.le_refl f) X
  simp only [show rsFold.take f = rsFold from List.take_of_length_le (by omega),
    show f + rb - f = rb by omega] at hev
  change coeff (evalStagePoly gf64StdBasis f rb out.pCur out.high X).val l.val = _
  rw [hev]
  unfold rowFoldedEval stage
  rw [coeff_rsum]
  show psum (2 ^ f) _ = psum (rows p) _
  unfold rows
  apply psum_congr (2 ^ f)
  intro u _
  simp only [Nat.sub_self, rowLagrange, pprod, ofLimb0_one', one_mul,
    show rsFold.take f = rsFold from List.take_of_length_le (by omega)]
  -- `normSubspacePoly gf64StdBasis f X = c_tw * subspacePoly gf64StdBasis f X`
  have hw_eq : normSubspacePoly gf64StdBasis f X = c_tw * subspacePoly gf64StdBasis f X := by
    have h0 := normCoord_folded gf2_64_two_eq_zero gf64StdBasis f hc_tw 0 X
    rw [Nat.add_zero] at h0
    have hγ0 : foldedBasis gf64StdBasis f c_tw 0 = 1 := by
      have : foldedBasis gf64StdBasis f c_tw 0 =
          (foldedBasis gf64StdBasis f c_sc 0)⁻¹ * foldedBasis gf64StdBasis f c_sc 0 := by
        simp only [foldedBasis, c_tw]; grind
      rw [this, show (foldedBasis gf64StdBasis f c_sc 0)⁻¹ * foldedBasis gf64StdBasis f c_sc 0 =
        foldedBasis gf64StdBasis f c_sc 0 * (foldedBasis gf64StdBasis f c_sc 0)⁻¹ by grind,
        Lean.Grind.Field.mul_inv_cancel hb0]
    have hsp0 : subspacePoly (foldedBasis gf64StdBasis f c_tw) 0 (c_tw * subspacePoly gf64StdBasis f X) =
        c_tw * subspacePoly gf64StdBasis f X := subspacePoly_zero_eq _ _
    have hk0 : normKappa (foldedBasis gf64StdBasis f c_tw) 0 = 1 := by
      unfold normKappa; rw [subspacePoly_zero_eq, hγ0, Lean.Grind.Field.inv_one]
    rw [hk0, hsp0] at h0
    unfold normKappa at h0
    unfold normSubspacePoly
    grind
  have hrow_eq : Dsig.Crypto.OpeningPads.mlRead rb (fun s => normSubspacePoly gf64StdBasis (f + s) X)
        (fun y => x (u, y)) =
      rowRead (gamma p) (normKappa (gamma p)) rb x u (c_tw * subspacePoly gf64StdBasis f X) := by
    unfold rowRead
    rw [hγ_eq]
    apply Dsig.Crypto.CosetPads.mlRead_congr_coords rb
    intro s _
    rw [normCoord_folded gf2_64_two_eq_zero gf64StdBasis f hc_tw s X]
    unfold normSubspacePoly normKappa; grind
  rw [hw_eq, hrow_eq, mul_comm _ (ofLimb0 (rowRead _ _ _ _ _ _)), coeff_mul_ofLimb0,
    coeff_add_ext, mul_comm _ (ofLimb0 (c_tw * subspacePoly gf64StdBasis f X)), coeff_mul_ofLimb0]
  unfold stage0C0 stage0C1 rowFoldWeight
  grind

/-- **Stage-0 coefficients vanish whenever `OpeningShipped.stage` vanishes (`stage0_coeffs_zero_of_stage_zero`):**
Uses `OpeningShipped.basis_coeffs_zero_of_roots` on `2^rb + 1 ≤ 2^(D - f0)` distinct folded
coset points (requiring only `1 ≤ p.logInvRate`). -/
theorem stage0_coeffs_zero_of_stage_zero (p : Row) (hbit : p.bitVars = 6 + rowBits p + f0 p)
    (hD : p.bitVars - 6 + p.logInvRate < 64)
    (hfsn : f0 p + rowBits p ≤ p.bitVars - 6 + p.logInvRate)
    (hrate : 1 ≤ p.logInvRate)
    (w0 : Nat → E) (rsFold : List (E × E)) (hrs : rsFold.length = f0 p) (x : Table)
    (hS : stage (gamma p) (normKappa (gamma p)) (rowBits p) (rows p)
      (stage0C0 gf64StdBasis rsFold) (stage0C1 gf64StdBasis rsFold) x = Dsig.Crypto.OpeningMask.zero) :
    let out := runFoldRounds (fun s => scalesAt gf64StdBasis (s + 1)) (f0 p + rowBits p) 0
      (fun S => ofLimb0 (mobius (f0 p + rowBits p) (codeWord (f0 p) (rowBits p) x) S)) w0 zero rsFold
    (∀ j, j < 2 ^ rowBits p → out.pCur j = zero) ∧ out.high = zero := by
  intro out
  let f := f0 p
  let rb := rowBits p
  let D := p.bitVars - 6 + p.logInvRate
  obtain ⟨c_tw, hc_tw, hγ_eq, hlimb⟩ :=
    stage0Fold_limb_eq_stage p hD hfsn w0 rsFold hrs x
  have hind0 := gf64_independent hD
  have hfD : f ≤ D := by dsimp only [f, D]; omega
  have hindγ : Independent (gamma p) (D - f) := by
    rw [hγ_eq]
    exact foldedBasis_independent gf2_64_two_eq_zero c_tw hc_tw hind0 hfD
  have hrbD : rb + 1 ≤ D - f := by dsimp only [rb, f, D]; omega
  have hpts_le : 2 ^ rb + 1 ≤ 2 ^ (D - f) := by
    have h1 : 2 ^ (rb + 1) ≤ 2 ^ (D - f) := Nat.pow_le_pow_right (by decide) hrbD
    rw [Nat.pow_succ] at h1
    have := Nat.two_pow_pos rb
    omega
  -- Prove every limb `l : Fin 5` of `(out.pCur j, out.high)` is `0` via `basis_coeffs_zero_of_roots`
  have hall_limb : ∀ l : Fin 5,
      (∀ j, j < 2 ^ rb → coeff (out.pCur j).val l.val = 0) ∧ coeff out.high.val l.val = 0 := by
    intro l
    let d : Nat → GF2_64 := fun j =>
      if j < 2 ^ rb then
        coeff (out.pCur j).val l.val *
          pprod rb (fun b => if j.testBit b then normKappa (gamma p) b else 1)
      else if j = 2 ^ rb then
        coeff out.high.val l.val * normKappa (gamma p) rb
      else 0
    obtain ⟨C, -, hlead, hC⟩ := novelBasis_eq_basis (gamma p)
    have hroots : ∀ k, k < 2 ^ rb + 1 →
        psum (2 ^ rb + 1) (fun j => d j * basis C j (affinePt (gamma p) (D - f) k)) = 0 := by
      intro k hk
      let Xk := affinePt gf64StdBasis D (k * 2 ^ f)
      have hw_k : affinePt (gamma p) (D - f) k = c_tw * subspacePoly gf64StdBasis f Xk := by
        rw [hγ_eq]
        have := folded_affinePt gf2_64_two_eq_zero gf64StdBasis c_tw hfD (Nat.two_pow_pos f) (idx := k)
        simpa only [Nat.add_zero] using this
      have hzero_k : coeff (evalStagePoly gf64StdBasis f rb out.pCur out.high Xk).val l.val = 0 := by
        rw [hlimb Xk l, hS]; rfl
      -- Rewrite `coeff (evalStagePoly ...) l` as `psum (2^rb + 1) (d j * novelBasis (gamma p) j w_k)`
      rw [psum_congr (2 ^ rb + 1) _ (fun j => d j * novelBasis (gamma p) j (affinePt (gamma p) (D - f) k))
        (fun j _ => by rw [hC])]
      rw [psum, ← hzero_k]
      unfold evalStagePoly lchEvalFrom
      rw [coeff_add_ext, coeff_rsum]
      congr 1
      · apply psum_congr (2 ^ rb)
        intro j hj
        dsimp only [d]
        simp only [hj, ↓reduceIte]
        rw [mul_comm (out.pCur j), coeff_mul_ofLimb0,
          Dsig.Crypto.PadsInterpolation.novelBasis_eq_pprod (gamma p) hj]
        have hprod : pprod rb (fun b => if j.testBit b then normSubspacePoly gf64StdBasis (f + b) Xk else 1) =
            pprod rb (fun b => if j.testBit b then normKappa (gamma p) b else 1) *
            pprod rb (fun b => if j.testBit b then subspacePoly (gamma p) b (affinePt (gamma p) (D - f) k) else 1) := by
          rw [← Dsig.Crypto.CosetZkBaseFold.pprod_mul]
          apply pprod_congr rb
          intro b _
          by_cases hjb : j.testBit b
          · simp only [hjb, ↓reduceIte]
            rw [hw_k, hγ_eq, normCoord_folded gf2_64_two_eq_zero gf64StdBasis f hc_tw b Xk]
            unfold normSubspacePoly normKappa; grind
          · simp [hjb]; grind
        rw [hprod]; grind
      · dsimp only [d]
        simp only [Nat.lt_irrefl, ↓reduceIte]
        rw [mul_comm out.high, coeff_mul_ofLimb0]
        have hnb : novelBasis (gamma p) (2 ^ rb) (affinePt (gamma p) (D - f) k) =
            subspacePoly (gamma p) rb (affinePt (gamma p) (D - f) k) := by
          rw [Dsig.Crypto.PadsInterpolation.novelBasis_eq_pprod (gamma p)
            (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self rb)),
            pprod, Nat.testBit_two_pow_self]
          simp only [↓reduceIte]
          have hlo : (pprod rb fun b => if (2 ^ rb).testBit b then
                subspacePoly (gamma p) b (affinePt (gamma p) (D - f) k) else 1) = 1 := by
            rw [pprod_congr rb _ (fun _ => (1 : GF2_64)) (fun b hb => by
              simp [Nat.ne_of_gt hb])]
            exact pprod_ones rb
          rw [hlo]; grind
        rw [hnb, hw_k, hγ_eq]
        have hnc := normCoord_folded gf2_64_two_eq_zero gf64StdBasis f hc_tw rb Xk
        unfold normKappa at hnc
        unfold normSubspacePoly normKappa
        grind
    have hd0 := basis_coeffs_zero_of_roots C hlead (2 ^ rb + 1) d
      (fun k => affinePt (gamma p) (D - f) k)
      (fun i k hi hk hik => affinePt_ne_of_ne (gamma p) hindγ (by omega) (by omega) hik)
      hroots
    have hκ : ∀ b, b ≤ rb → normKappa (gamma p) b ≠ 0 :=
      fun b hb => inv_ne_zero' (basis_norm_ne_zero hindγ (by omega))
    refine ⟨fun j hj => ?_, ?_⟩
    · have hdj := hd0 j (by omega)
      dsimp only [d] at hdj
      simp only [hj, ↓reduceIte] at hdj
      have hpnz : pprod rb (fun b => if j.testBit b then normKappa (gamma p) b else 1) ≠ 0 :=
        pprod_ne_zero _ rb fun b hb => by
          by_cases hjb : j.testBit b
          · simp only [hjb, ↓reduceIte]; exact hκ b (by omega)
          · simp only [hjb, Bool.false_eq_true, ↓reduceIte]; exact fun h => Lean.Grind.Field.zero_ne_one h.symm
      exact Classical.byContradiction fun hne => hpnz (by
        have hi := Lean.Grind.Field.mul_inv_cancel hne
        have := congrArg ((coeff (out.pCur j).val l.val)⁻¹ * ·) hdj
        grind)
    · have hdh := hd0 (2 ^ rb) (Nat.lt_succ_self _)
      dsimp only [d] at hdh
      simp only [Nat.lt_irrefl, ↓reduceIte] at hdh
      have hknz := hκ rb (Nat.le_refl rb)
      exact Classical.byContradiction fun hne => hknz (by
        have hi := Lean.Grind.Field.mul_inv_cancel hne
        have := congrArg ((coeff out.high.val l.val)⁻¹ * ·) hdh
        grind)
  have ext_zero_of_limbs : ∀ e : E, (∀ l : Fin 5, coeff e.val l.val = 0) → e = zero := by
    intro e hl
    apply K.ext
    rcases e with ⟨xs, hlen⟩
    change xs.length = 5 at hlen
    rcases xs with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, tl⟩⟩⟩⟩⟩ <;> simp at hlen
    subst hlen
    have c0 := hl ⟨0, by decide⟩; have c1 := hl ⟨1, by decide⟩; have c2 := hl ⟨2, by decide⟩
    have c3 := hl ⟨3, by decide⟩; have c4 := hl ⟨4, by decide⟩
    simp only [coeff] at c0 c1 c2 c3 c4
    change [a0, a1, a2, a3, a4] = [0, 0, 0, 0, 0]
    rw [c0, c1, c2, c3, c4]
  exact ⟨fun j hj => ext_zero_of_limbs (out.pCur j) (fun l => (hall_limb l).1 j hj),
         ext_zero_of_limbs out.high (fun l => (hall_limb l).2)⟩

/-! ## 6. Concrete Stage-0 `BinPcsVerify.Proof` Builder & All 4 Verifier Links Discharged -/

/-- Construct the concrete `BinPcsVerify.Proof` whose `lanes`, `sumcheck[..f0]`, and `terms[..f0]`
are computed by the exact stage-0 honest fold prover on table `x` at public coins `(z, η, α, wcTerms, rsFold)`. -/
def stage0PfOf (f0 rb : Nat) (z : List E) (η α : E) (wcTerms : List (Nat × E))
    (rsFold : List (E × E)) (x : Table) : Proof :=
  let w0 := coeffWeight ((codePointList rb f0 z).drop 6) (f0 + rb) η α wcTerms
  let out := runFoldRounds (fun s => scalesAt gf64StdBasis (s + 1)) (f0 + rb) 0
    (fun S => ofLimb0 (mobius (f0 + rb) (codeWord f0 rb x) S)) w0 zero rsFold
  { lanes := [(List.range 64).map (shippedLaneEval f0 rb z x)]
    sumcheck := out.scMsgs
    terms := out.termMsgs
    roots := []
    final := []
    openings := []
    nonce := 0
    canopies := [] }

theorem stage0PfOf_hpfLanes (f0 rb : Nat) (z : List E) (η α : E) (wcTerms : List (Nat × E))
    (rsFold : List (E × E)) (x : Table) (u : Nat) (hu : u < 64) :
    laneEvalsOf (stage0PfOf f0 rb z η α wcTerms rsFold x) 0 u = shippedLaneEval f0 rb z x u := by
  simp [laneEvalsOf, stage0PfOf, hu]

theorem stage0PfOf_hpfSum (f0 rb : Nat) (z : List E) (η α : E) (wcTerms : List (Nat × E))
    (rsFold : List (E × E)) (x : Table) (t : Nat) (ht : t < f0) :
    let w0 := coeffWeight ((codePointList rb f0 z).drop 6) (f0 + rb) η α wcTerms
    let rW := stage0RoundW f0 rb (fun s => scalesAt gf64StdBasis (s + 1)) w0 rsFold
    (stage0PfOf f0 rb z η α wcTerms rsFold x).sumcheck.getD t (zero, zero) =
      (roundElemOf f0 rb rW x ⟨4 * t + 0, by omega⟩,
       roundElemOf f0 rb rW x ⟨4 * t + 1, by omega⟩) := by
  intro w0 rW
  have h0 := stage0_roundElemOf_eq_foldRunMsg f0 rb (fun s => scalesAt gf64StdBasis (s + 1)) w0 rsFold x ⟨4 * t + 0, by omega⟩
  have h1 := stage0_roundElemOf_eq_foldRunMsg f0 rb (fun s => scalesAt gf64StdBasis (s + 1)) w0 rsFold x ⟨4 * t + 1, by omega⟩
  unfold foldRunMsg at h0 h1
  simp only [show (4 * t + 0) % 4 = 0 by omega, show (4 * t + 0) / 4 = t by omega,
    show (4 * t + 1) % 4 = 1 by omega, show (4 * t + 1) / 4 = t by omega] at h0 h1
  rw [h0, h1]
  exact Prod.ext rfl rfl

theorem stage0PfOf_hpfTerms (f0 rb : Nat) (z : List E) (η α : E) (wcTerms : List (Nat × E))
    (rsFold : List (E × E)) (x : Table) (t : Nat) (ht : t < f0) :
    let w0 := coeffWeight ((codePointList rb f0 z).drop 6) (f0 + rb) η α wcTerms
    let rW := stage0RoundW f0 rb (fun s => scalesAt gf64StdBasis (s + 1)) w0 rsFold
    (stage0PfOf f0 rb z η α wcTerms rsFold x).terms.getD t (zero, zero) =
      (roundElemOf f0 rb rW x ⟨4 * t + 2, by omega⟩,
       roundElemOf f0 rb rW x ⟨4 * t + 3, by omega⟩) := by
  intro w0 rW
  have h2 := stage0_roundElemOf_eq_foldRunMsg f0 rb (fun s => scalesAt gf64StdBasis (s + 1)) w0 rsFold x ⟨4 * t + 2, by omega⟩
  have h3 := stage0_roundElemOf_eq_foldRunMsg f0 rb (fun s => scalesAt gf64StdBasis (s + 1)) w0 rsFold x ⟨4 * t + 3, by omega⟩
  unfold foldRunMsg at h2 h3
  simp only [show (4 * t + 2) % 4 = 2 by omega, show (4 * t + 2) / 4 = t by omega,
    show (4 * t + 3) % 4 = 3 by omega, show (4 * t + 3) / 4 = t by omega] at h2 h3
  rw [h2, h3]
  exact Prod.ext rfl rfl

/-- **Discharged `hstageEnd` (`stage0PfOf_hstageEnd`):**
Whenever `wordTrue (codeWord f0 rb x) wcTerms = 0` and `OpeningShipped.stage ... x = 0`,
`BinPcsVerify.claimGo` on `stage0PfOf` evaluates to `zero` — proved directly from
`BinPcsVerify.claimGo`, `RingSwitchSubfield.query_eq_sigma_row`, `lchEvalFrom_timesY`, and
`OpeningShipped.basis_coeffs_zero_of_roots` with zero extra hypotheses. -/
theorem stage0PfOf_hstageEnd (p : Row) (hbit : p.bitVars = 6 + rowBits p + f0 p)
    (hD : p.bitVars - 6 + p.logInvRate < 64)
    (hfsn : f0 p + rowBits p ≤ p.bitVars - 6 + p.logInvRate)
    (hrate : 1 ≤ p.logInvRate)
    (tf : Nat) (htf : f0 p ≤ tf)
    (z : List E) (hz : z.length = p.bitVars)
    (η α : E) (wcTerms : List (Nat × E)) (hwc : ∀ t ∈ wcTerms, t.1 < 2 ^ (f0 p + rowBits p))
    (rsFold : List (E × E)) (hrs : rsFold.length = f0 p) (x : Table)
    (hW : Dsig.Spine.wordTrue (codeWord (f0 p) (rowBits p) x) wcTerms = zero)
    (hS : stage (gamma p) (normKappa (gamma p)) (rowBits p) (rows p)
      (stage0C0 gf64StdBasis rsFold) (stage0C1 gf64StdBasis rsFold) x = Dsig.Crypto.OpeningMask.zero) :
    let pf := stage0PfOf (f0 p) (rowBits p) z η α wcTerms rsFold x
    claimGo pf tf 0 (sigmaOf pf 1 η α) rsFold = zero := by
  intro pf
  let f := f0 p
  let rb := rowBits p
  let w0 := coeffWeight ((codePointList rb f z).drop 6) (f + rb) η α wcTerms
  have hinit := initial_dot_eq_sigma_add_word f rb z (hz.trans hbit) η α wcTerms hwc x pf
    (stage0PfOf_hpfLanes f rb z η α wcTerms rsFold x)
  rw [hW, mul_zero, add_zero] at hinit
  rw [← hinit]
  have hgo := claimGo_runFoldRounds (fun s => scalesAt gf64StdBasis (s + 1)) pf tf
    (f + rb) 0 0 (fun S => ofLimb0 (mobius (f + rb) (codeWord f rb x) S)) w0 zero rsFold
    (by omega) (by omega) (fun t _ => by simp only [Nat.zero_add]; exact ⟨rfl, rfl⟩)
  rw [hgo, hrs, show f + rb - f = rb by omega]
  obtain ⟨hp0, _⟩ := stage0_coeffs_zero_of_stage_zero p hbit hD hfsn hrate w0 rsFold hrs x hS
  rw [rsum_congr' (2 ^ rb) (fun j hj => by rw [hp0 j hj, zero_mul]), rsum_zero']

/-! ## 7. Deliverable #2: `laterStages` from `BinPcsVerify` & Exact Prover Order -/

/-- Exact stage-1 novel-basis encoding (`pcs.rs::encode_stage`, matching `BinPcsVerify.finalCodeword`
with `step = f0`, `m = rowBits`): evaluates `(low, high)` on the `2^(m + logInvRate)` coset domain
using `BinPcsVerify.fcLayer` and `BinPcsVerify.bitRev`. -/
def encodeStage (r : Row) (tws : Subspaces) (step : Nat) (low : List E) (high : E) : Array E :=
  let m := wordVars r - step
  let vars := m + 1
  let d := m + r.logInvRate
  let rep := 2 ^ (d - vars)
  let coeffs := (low.take (2 ^ m) ++ [high]).toArray
  let cur := (List.range (2 ^ d)).toArray.map fun i => coeffs.getD (bitRev (i / rep) vars) zero
  (List.range vars).reverse.foldl
    (fun cur s => fcLayer tws (step + s) (2 ^ (d - s - 1)) cur) cur

/-- Exact inner codeword folding (`pcs.rs::fold_code`, matching `BinPcsVerify.foldFiber`): folds
every `2^k`-symbol fiber of `code` using `BinPcsVerify.foldFiber`. -/
def foldCode (tws : Subspaces) (fc : Array (E × E)) (k step : Nat) (code : Array E) : Array E :=
  let numFibs := code.size / 2 ^ k
  (List.range numFibs).toArray.map fun q =>
    let fib := (List.range (2 ^ k)).map fun off => code.getD (q * 2 ^ k + off) zero
    foldFiber tws fc q k step fib

/-- Merkle tree over `E`-valued fibers (`BinMerkleHash::tree_of_ext_fibers`, using
`BinPcsVerify.hashLeafExt` and `BinPcsVerify.hashNode`). Returns all levels bottom-up
(level 0 = leaves, last level = `[root]`). -/
def buildExtTreeLevels [Permutation] (ms : MerkleSuite) (tree : Nat) :
    Nat → Nat → List Bytes → List (List Bytes)
  | 0, _, cur => [cur]
  | rem + 1, lvl, cur =>
    let pairs := chunks 2 cur
    let next := (pairs.zipIdx).map fun (pr, idx) =>
      hashNode ms tree lvl idx (pr.getD 0 []) (pr.getD 1 [])
    cur :: buildExtTreeLevels ms tree rem (lvl + 1) next

def buildExtTree [Permutation] (ms : MerkleSuite) (tree h k : Nat) (code : Array E) : List (List Bytes) :=
  let leaves := (List.range (2 ^ h)).map fun q =>
    let fib := (List.range (2 ^ k)).map fun off => code.getD (q * 2 ^ k + off) zero
    hashLeafExt ms tree q fib
  buildExtTreeLevels ms tree h 1 leaves

def treeRoot (levels : List (List Bytes)) : Bytes :=
  (levels.getLast?.bind List.head?).getD []

/-- Extract the exact multi-opening sibling list matching `BinPcsVerify.climb` / `rootFromOpening`. -/
def collectSibsLevel (lvlNodes : List Bytes) : List Nat → List Bytes
  | [] => []
  | [n] => [lvlNodes.getD (n ^^^ 1) []]
  | n :: tl@(m :: rest) =>
    if m == n ^^^ 1 then collectSibsLevel lvlNodes rest
    else lvlNodes.getD (n ^^^ 1) [] :: collectSibsLevel lvlNodes tl

def openTreeGo : List (List Bytes) → List Nat → List Bytes
  | [], _ => []
  | [_], _ => []
  | cur :: rest, qs =>
    let sibs := collectSibsLevel cur qs
    let parents := dedupSorted (qs.map (· / 2))
    sibs ++ openTreeGo rest parents

/-- Elided inner-stage symbols (`pcs.rs::for_each_inner_symbol`, inverse of `BinPcsVerify.fill`):
for each fiber `q ∈ nextQ` and offset `off < 2^k`, emit `code[q * 2^k + off]` iff `q * 2^k + off`
is NOT in `prevQ` (the positions the verifier folds itself from the previous stage). -/
def elidedExtFibers (code : Array E) (k : Nat) (prevQ nextQ : List Nat) : List E :=
  let allPos := nextQ.flatMap fun q => (List.range (2 ^ k)).map (q * 2 ^ k + ·)
  allPos.filterMap fun pos => if prevQ.contains pos then none else some (code.getD pos zero)

/-- Single-stage `FiberWire::Reduced` linear fold-combination weights (`pcs_reduced.rs::Equations::new`):
given `(tws, q, folds)`, computes the `2 ^ folds.length` field weights combining the symbols of
stage-0 fiber `q` into its folded stage-1 symbol (which solely determine the pivot columns and
linear equations in `Equations::new`). Depends **strictly** on `(tws, q, folds)` — independent of
both witness and `stage1Poly`. -/
def reducedWeights (tws : Subspaces) (q : Nat) (folds : List (E × E)) : List E :=
  (folds.zipIdx.reverse).foldl (fun (ws : List E) ((a, b), step) =>
    let base := q * ws.length
    (ws.zipIdx).flatMap fun (w, i) =>
      let j := base + i
      let hi := foldPair zero w (twiddle tws step j) (point tws (step + 1) j) a b
      [add w hi, hi]) [one]

private theorem list_sum_const_two {α : Type} :
    ∀ (xs : List α), (xs.map fun _ => 2).sum = xs.length * 2
  | [] => rfl
  | _ :: xs => by simp only [List.map_cons, List.sum_cons, List.length_cons, list_sum_const_two xs]; omega

private theorem reducedWeights_foldl_len (tws : Subspaces) (q : Nat) :
    ∀ (l : List ((E × E) × Nat)) (ws : List E),
      (l.foldl (fun (ws : List E) ((a, b), step) =>
        let base := q * ws.length
        (ws.zipIdx).flatMap fun (w, i) =>
          let j := base + i
          let hi := foldPair zero w (twiddle tws step j) (point tws (step + 1) j) a b
          [add w hi, hi]) ws).length = ws.length * 2 ^ l.length
  | [], ws => by simp
  | ((a, b), step) :: rest, ws => by
    simp only [List.foldl_cons, List.length_cons, Nat.pow_succ]
    rw [reducedWeights_foldl_len tws q rest]
    have hflat : ((ws.zipIdx).flatMap fun (w, i) =>
        let j := q * ws.length + i
        let hi := foldPair zero w (twiddle tws step j) (point tws (step + 1) j) a b
        [add w hi, hi]).length = ws.length * 2 := by
      rw [List.length_flatMap]
      have hmap : ((ws.zipIdx).map fun x =>
          (let j := q * ws.length + x.2
           let hi := foldPair zero x.1 (twiddle tws step j) (point tws (step + 1) j) a b
           [add x.1 hi, hi]).length) = (ws.zipIdx).map (fun _ => 2) :=
        List.map_congr_left fun _ _ => rfl
      rw [hmap, list_sum_const_two, List.length_zipIdx]
    rw [hflat, Nat.mul_assoc, Nat.mul_comm 2 (2 ^ rest.length)]

/-- Every stage-0 fiber's `reducedWeights` vector has exact length `2 ^ folds.length`. -/
theorem reducedWeights_length (tws : Subspaces) (q : Nat) (folds : List (E × E)) :
    (reducedWeights tws q folds).length = 2 ^ folds.length := by
  unfold reducedWeights
  rw [reducedWeights_foldl_len, List.length_singleton, Nat.one_mul, List.length_reverse, List.length_zipIdx]

/-- All public later-stage verifier coins after stage 0. -/
structure LaterStageCoins where
  suite : MerkleSuite
  foldsAfterStage0 : List (E × E)
  tailRs : List E
  qIdx : List Nat

/-- Structural well-formedness of later-stage coins for schedule `r`. -/
def LaterStageCoinsOk (r : Row) (c : LaterStageCoins) : Prop :=
  c.foldsAfterStage0.length = r.folds.tail.sum ∧ c.tailRs.length = r.finalVars

/-- All algebraic proof fields produced after stage 0 (`pcs.rs::open_pre_and_post` lines 3600–3715,
excluding `pow_nonce` which in the non-interactive FS prover reads `tPostRoot` containing
`commitment.root`; see `powNonce_of_postRoot`). -/
structure LaterStagesOut where
  sumcheckAfter : List (E × E)
  foldTermsAfter : List (E × E)
  innerRoots : List Bytes
  finalCoeffs : List E
  openingsAfter : List Opening
  reducedStage0Weights : List (List E)

/-- Run stages `1 .. folds.length - 1` from stage-1 `(pCur, wCur, high)` to produce inner roots,
inner trees, later fold rounds, and final polynomial `(pFinal, wFinal, highFinal)`. -/
def runInnerStages [Permutation] (r : Row) (tws : Subspaces) (ms : MerkleSuite)
    (allFolds : Array (E × E)) :
    List Nat → Nat → Nat → (Nat → E) → (Nat → E) → E → Option (Array E × Nat) → List (E × E) →
    (Nat → E) × (Nat → E) × E × List (E × E) × List (E × E) × List Bytes × List (Array E × List (List Bytes) × Nat)
  | [], _, _, p, w, hi, _, _ => (p, w, hi, [], [], [], [])
  | k :: ks, stageIdx, step, p, w, hi, prevCode, remFolds =>
    let m := wordVars r - step
    -- Fold the previous tree by its own width. The new width k only groups the resulting symbols.
    let code := match prevCode with
      | none => encodeStage r tws step ((List.range (2 ^ m)).map p) hi
      | some pc => foldCode tws allFolds pc.2 (step - pc.2) pc.1
    let h := d0 r - step - k
    let tree := buildExtTree ms stageIdx h k code
    let rt := treeRoot tree
    -- Run this stage's `k` fold rounds
    let stageRs := remFolds.take k
    let out := runFoldRounds (fun s => scalesAt gf64StdBasis (s + 1)) m step p w hi stageRs
    let (pF, wF, hiF, scRest, tmRest, rtsRest, treesRest) :=
      runInnerStages r tws ms allFolds ks (stageIdx + 1) (step + k)
        out.pCur out.wCur out.high (some (code, k)) (remFolds.drop k)
    (pF, wF, hiF, out.scMsgs ++ scRest, out.termMsgs ++ tmRest, rt :: rtsRest, (code, tree, k) :: treesRest)

/-- Extract later-stage openings `openings[1..]` from inner trees and sorted deduplicated queries. -/
def buildInnerOpenings : List (Array E × List (List Bytes) × Nat) → List Nat → List Opening
  | [], _ => []
  | (code, tree, k) :: rest, prevQ =>
    let nextQ := dedupSorted (prevQ.map (· >>> k))
    let ext := elidedExtFibers code k prevQ nextQ
    let sibs := openTreeGo tree nextQ
    ⟨[], ext, sibs⟩ :: buildInnerOpenings rest nextQ

/-- Stage-1 novel-basis representation predicate on the `2 ^ d` folded coset domain points
`affinePt γ d k` (`k < 2 ^ d`): holds for every honest stage-0 prover output
(`hasStage1Coeffs_stage0Run`). -/
def HasStage1Coeffs (γ : Nat → GF2_64) (d rb : Nat) (st : GF2_64 × Fin 5 → GF2_64)
    (p : Nat → E) (hi : E) : Prop :=
  ∀ (k : Nat), k < 2 ^ d → ∀ (l : Fin 5),
    st (affinePt γ d k, l) =
      psum (2 ^ rb) (fun j => coeff (p j).val l.val * normNovelBasis γ j (affinePt γ d k)) +
        coeff hi.val l.val * normSubspacePoly γ rb (affinePt γ d k)

/-- **Honest stage-0 representability (`hasStage1Coeffs_stage0Run`):**
For every table `x : Table`, the exact stage-0 honest fold prover output `(out.pCur, out.high)`
represents `OpeningShipped.stage ... x` in the folded novel basis across all `2 ^ (D - f0)`
folded coset points. -/
theorem hasStage1Coeffs_stage0Run (p : Row)
    (hD : p.bitVars - 6 + p.logInvRate < 64)
    (hfsn : f0 p + rowBits p ≤ p.bitVars - 6 + p.logInvRate)
    (w0 : Nat → E) (rsFold : List (E × E)) (hrs : rsFold.length = f0 p) (x : Table) :
    let f := f0 p
    let rb := rowBits p
    let D := p.bitVars - 6 + p.logInvRate
    let out := runFoldRounds (fun s => scalesAt gf64StdBasis (s + 1)) (f + rb) 0
      (fun S => ofLimb0 (mobius (f + rb) (codeWord f rb x) S)) w0 zero rsFold
    HasStage1Coeffs (gamma p) (D - f) rb
      (stage (gamma p) (normKappa (gamma p)) rb (rows p)
        (stage0C0 gf64StdBasis rsFold) (stage0C1 gf64StdBasis rsFold) x)
      out.pCur out.high := by
  intro f rb D out k _ l
  obtain ⟨c_tw, hc_tw, hγ_eq, hlimb⟩ := stage0Fold_limb_eq_stage p hD hfsn w0 rsFold hrs x
  have hfD : f ≤ D := by dsimp only [f, D]; omega
  let Xk := affinePt gf64StdBasis D (k * 2 ^ f)
  have hw_k : affinePt (gamma p) (D - f) k = c_tw * subspacePoly gf64StdBasis f Xk := by
    rw [hγ_eq]
    have := folded_affinePt gf2_64_two_eq_zero gf64StdBasis c_tw hfD (Nat.two_pow_pos f) (idx := k)
    simpa only [Nat.add_zero] using this
  have hcomm (a b : GF2_64) : a * b = b * a := by grind
  rw [hw_k, ← hlimb Xk l]
  unfold evalStagePoly lchEvalFrom
  rw [coeff_add_ext, coeff_rsum]
  congr 1
  · apply psum_congr (2 ^ rb)
    intro j hj
    rw [mul_comm (out.pCur j), coeff_mul_ofLimb0, hcomm,
      Dsig.Crypto.CosetZkBaseFold.normNovelBasis_eq_pprod (gamma p) hj]
    congr 1
    apply pprod_congr rb
    intro b _
    by_cases hjb : j.testBit b
    · simp only [hjb, ↓reduceIte]
      rw [hγ_eq]
      have hnc := normCoord_folded gf2_64_two_eq_zero gf64StdBasis f hc_tw b Xk
      unfold normSubspacePoly
      exact (hcomm _ _).trans (hnc.symm.trans (hcomm _ _))
    · simp [hjb]
  · rw [mul_comm out.high, coeff_mul_ofLimb0, hcomm]
    congr 1
    rw [hγ_eq]
    have hnc := normCoord_folded gf2_64_two_eq_zero gf64StdBasis f hc_tw rb Xk
    unfold normSubspacePoly
    exact (hcomm _ _).trans (hnc.symm.trans (hcomm _ _))

/-- **Uniqueness of stage-1 coefficients (`hasStage1Coeffs_unique`):**
On any independent domain with `rb < D - f0`, any two `(p, hi)` representing the same stage-1
function `st : GF2_64 × Fin 5 → GF2_64` agree on all `2^rb` low coefficients and `hi`. -/
theorem hasStage1Coeffs_unique (γ : Nat → GF2_64) {d rb : Nat}
    (hind : Independent γ d) (hrb : rb + 1 ≤ d)
    {st : GF2_64 × Fin 5 → GF2_64} {p₁ p₂ : Nat → E} {hi₁ hi₂ : E}
    (h₁ : HasStage1Coeffs γ d rb st p₁ hi₁) (h₂ : HasStage1Coeffs γ d rb st p₂ hi₂) :
    (∀ j, j < 2 ^ rb → p₁ j = p₂ j) ∧ hi₁ = hi₂ := by
  have hpts : 2 ^ rb + 1 ≤ 2 ^ d := by
    have h1 : 2 ^ (rb + 1) ≤ 2 ^ d := Nat.pow_le_pow_right (by decide) hrb
    rw [Nat.pow_succ] at h1
    have := Nat.two_pow_pos rb; omega
  have hκ : ∀ b, b ≤ rb → normKappa γ b ≠ 0 :=
    fun b hb => inv_ne_zero' (basis_norm_ne_zero hind (by omega))
  have hlimb : ∀ l : Fin 5,
      (∀ j, j < 2 ^ rb → coeff (p₁ j).val l.val = coeff (p₂ j).val l.val) ∧
      coeff hi₁.val l.val = coeff hi₂.val l.val := by
    intro l
    let diff : Nat → GF2_64 := fun j =>
      if j < 2 ^ rb then
        (coeff (p₁ j).val l.val + coeff (p₂ j).val l.val) *
          pprod rb (fun b => if j.testBit b then normKappa γ b else 1)
      else if j = 2 ^ rb then
        (coeff hi₁.val l.val + coeff hi₂.val l.val) * normKappa γ rb
      else 0
    obtain ⟨C, -, hlead, hC⟩ := novelBasis_eq_basis γ
    have hroots : ∀ k, k < 2 ^ rb + 1 →
        psum (2 ^ rb + 1) (fun j => diff j * basis C j (affinePt γ d k)) = 0 := by
      intro k hk
      let w := affinePt γ d k
      have heq := (h₁ k (by omega) l).symm.trans (h₂ k (by omega) l)
      rw [psum_congr (2 ^ rb + 1) _ (fun j => diff j * novelBasis γ j w) (fun j _ => by rw [hC])]
      rw [psum]
      have hlo : psum (2 ^ rb) (fun j => diff j * novelBasis γ j w) =
          psum (2 ^ rb) (fun j => coeff (p₁ j).val l.val * normNovelBasis γ j w) +
          psum (2 ^ rb) (fun j => coeff (p₂ j).val l.val * normNovelBasis γ j w) := by
        rw [← psum_add]
        apply psum_congr (2 ^ rb)
        intro j hj
        dsimp only [diff]
        simp only [hj, ↓reduceIte]
        rw [Dsig.Crypto.PadsInterpolation.novelBasis_eq_pprod γ hj,
          Dsig.Crypto.CosetZkBaseFold.normNovelBasis_eq_pprod γ hj]
        have hp : pprod rb (fun b => if j.testBit b then normSubspacePoly γ b w else 1) =
            pprod rb (fun b => if j.testBit b then normKappa γ b else 1) *
            pprod rb (fun b => if j.testBit b then subspacePoly γ b w else 1) := by
          rw [← Dsig.Crypto.CosetZkBaseFold.pprod_mul]
          apply pprod_congr rb
          intro b _
          by_cases hjb : j.testBit b
          · simp only [hjb, ↓reduceIte]; unfold normSubspacePoly normKappa; grind
          · simp [hjb]; grind
        rw [hp]; grind
      have hhi : diff (2 ^ rb) * novelBasis γ (2 ^ rb) w =
          coeff hi₁.val l.val * normSubspacePoly γ rb w +
          coeff hi₂.val l.val * normSubspacePoly γ rb w := by
        dsimp only [diff]
        simp only [Nat.lt_irrefl, ↓reduceIte]
        have hnb : novelBasis γ (2 ^ rb) w = subspacePoly γ rb w := by
          rw [Dsig.Crypto.PadsInterpolation.novelBasis_eq_pprod γ
            (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self rb)),
            pprod, Nat.testBit_two_pow_self]
          simp only [↓reduceIte]
          have h1 : (pprod rb fun b => if (2 ^ rb).testBit b then subspacePoly γ b w else 1) = 1 := by
            rw [pprod_congr rb _ (fun _ => (1 : GF2_64)) (fun b hb => by
              simp [Nat.ne_of_gt hb])]
            exact pprod_ones rb
          rw [h1]; grind
        rw [hnb]; unfold normSubspacePoly normKappa; grind
      rw [hlo, hhi]
      have h2g := gf2_64_two_eq_zero
      grind
    have hd0 := basis_coeffs_zero_of_roots C hlead (2 ^ rb + 1) diff
      (fun k => affinePt γ d k)
      (fun i k hi hk hik => affinePt_ne_of_ne γ hind (by omega) (by omega) hik)
      hroots
    have hchar2 : ∀ a b : GF2_64, a + b = 0 → a = b := fun a b h => by
      have h2 := gf2_64_two_eq_zero; grind
    refine ⟨fun j hj => hchar2 _ _ ?_, hchar2 _ _ ?_⟩
    · have hdj := hd0 j (by omega)
      dsimp only [diff] at hdj; simp only [hj, ↓reduceIte] at hdj
      have hpnz : pprod rb (fun b => if j.testBit b then normKappa γ b else 1) ≠ 0 :=
        pprod_ne_zero _ rb fun b hb => by
          by_cases hjb : j.testBit b
          · simp only [hjb, ↓reduceIte]; exact hκ b (by omega)
          · simp only [hjb, Bool.false_eq_true, ↓reduceIte]; exact fun h => Lean.Grind.Field.zero_ne_one h.symm
      exact Classical.byContradiction fun hne => hpnz (by
        have hi := Lean.Grind.Field.mul_inv_cancel hne
        have := congrArg ((coeff (p₁ j).val l.val + coeff (p₂ j).val l.val)⁻¹ * ·) hdj
        grind)
    · have hdh := hd0 (2 ^ rb) (Nat.lt_succ_self _)
      dsimp only [diff] at hdh; simp only [Nat.lt_irrefl, ↓reduceIte] at hdh
      have hknz := hκ rb (Nat.le_refl rb)
      exact Classical.byContradiction fun hne => hknz (by
        have hi := Lean.Grind.Field.mul_inv_cancel hne
        have := congrArg ((coeff hi₁.val l.val + coeff hi₂.val l.val)⁻¹ * ·) hdh
        grind)
  have ext_eq_of_limbs : ∀ a b : E, (∀ l : Fin 5, coeff a.val l.val = coeff b.val l.val) → a = b := by
    intro a b hl
    apply K.ext
    rcases a with ⟨xa, ha⟩; rcases b with ⟨xb, hb⟩
    change xa.length = 5 at ha; change xb.length = 5 at hb
    rcases xa with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, ta⟩⟩⟩⟩⟩ <;> simp at ha
    rcases xb with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, tb⟩⟩⟩⟩⟩ <;> simp at hb
    subst ha; subst hb
    have c0 := hl ⟨0, by decide⟩; have c1 := hl ⟨1, by decide⟩; have c2 := hl ⟨2, by decide⟩
    have c3 := hl ⟨3, by decide⟩; have c4 := hl ⟨4, by decide⟩
    simp only [coeff] at c0 c1 c2 c3 c4
    change [a0, a1, a2, a3, a4] = [b0, b1, b2, b3, b4]
    rw [c0, c1, c2, c3, c4]
  exact ⟨fun j hj => ext_eq_of_limbs (p₁ j) (p₂ j) (fun l => (hlimb l).1 j hj),
         ext_eq_of_limbs hi₁ hi₂ (fun l => (hlimb l).2)⟩

/-- Extract the canonical `(pStage1, hiStage1)` coefficients from `stage1Poly : GF2_64 × Fin 5 → GF2_64`. -/
noncomputable def stage1CoeffsOf (γ : Nat → GF2_64) (d rb : Nat)
    (st : GF2_64 × Fin 5 → GF2_64) : (Nat → E) × E := by
  classical
  exact if h : ∃ p hi, HasStage1Coeffs γ d rb st p hi then
    (Classical.choose h, Classical.choose (Classical.choose_spec h))
  else (fun _ => zero, zero)

/-- **Specification of `stage1CoeffsOf`:** on any independent domain with `rb < d`, whenever `st`
is represented by `(p, hi)` (`HasStage1Coeffs`), `stage1CoeffsOf` recovers `p` on `[0, 2^rb)` and `hi`. -/
theorem stage1CoeffsOf_spec (γ : Nat → GF2_64) {d rb : Nat}
    (hind : Independent γ d) (hrb : rb + 1 ≤ d)
    {st : GF2_64 × Fin 5 → GF2_64} {p : Nat → E} {hi : E}
    (h : HasStage1Coeffs γ d rb st p hi) :
    (∀ j, j < 2 ^ rb → (stage1CoeffsOf γ d rb st).1 j = p j) ∧
    (stage1CoeffsOf γ d rb st).2 = hi := by
  have hex : ∃ p' hi', HasStage1Coeffs γ d rb st p' hi' := ⟨p, hi, h⟩
  unfold stage1CoeffsOf
  simp only [hex, ↓reduceDIte]
  exact hasStage1Coeffs_unique γ hind hrb (Classical.choose_spec (Classical.choose_spec hex)) h

private theorem timesYOdd_congr_p {m : Nat} (hm : m < 64) {p₁ p₂ : Nat → E}
    (hp : ∀ j, j < 2 ^ (m + 1) → p₁ j = p₂ j) (scales : Nat → GF2_64) (x : Nat) (hx : x < 2 ^ m) :
    timesYOdd p₁ scales x = timesYOdd p₂ scales x := by
  unfold timesYOdd
  by_cases hx0 : x = 0
  · simp [hx0]
  · simp only [hx0, ↓reduceIte]
    have hlt1 : 2 * x - 1 < 2 ^ (m + 1) := by rw [Nat.pow_succ]; omega
    have hlt2 : 2 * (x + 2 ^ Dsig.Spine.UniformZkByteCodec.trailingZerosNat x - 1) + 1 < 2 ^ (m + 1) := by
      have := two_pow_trailingZeros_add_le hm (by omega) hx
      rw [Nat.pow_succ]; omega
    rw [hp _ hlt1, hp _ hlt2]

theorem runFoldRounds_congr_p (scalesOf : Nat → Nat → GF2_64) :
    ∀ (n step : Nat) (p₁ p₂ w : Nat → E) (hi : E) (rs : List (E × E)),
      n < 64 → rs.length ≤ n → (∀ j, j < 2 ^ n → p₁ j = p₂ j) →
      let o₁ := runFoldRounds scalesOf n step p₁ w hi rs
      let o₂ := runFoldRounds scalesOf n step p₂ w hi rs
      (∀ j, j < 2 ^ (n - rs.length) → o₁.pCur j = o₂.pCur j) ∧
      o₁.high = o₂.high ∧ o₁.scMsgs = o₂.scMsgs ∧ o₁.termMsgs = o₂.termMsgs
  | n, _, p₁, p₂, _, _, [], _, _, hp => by
    simpa only [runFoldRounds, List.length_nil, Nat.sub_zero, and_true] using hp
  | 0, _, _, _, _, _, _ :: _, _, hle, _ => by simp at hle
  | n + 1, step, p₁, p₂, w, hi, (a, b) :: rs, hn64, hle, hp => by
    simp only [List.length_cons] at hle ⊢
    have hrc0 : roundC0 n p₁ w = roundC0 n p₂ w :=
      rsum_congr' (2 ^ n) fun j hj => by
        rw [hp (2 * j) (by rw [Nat.pow_succ]; omega)]
    have hrc2 : roundC2 n p₁ w = roundC2 n p₂ w :=
      rsum_congr' (2 ^ n) fun j hj => by
        rw [hp (2 * j + 1) (by rw [Nat.pow_succ]; omega)]
    have hre0 : roundE0 n p₁ w (scalesOf step) = roundE0 n p₂ w (scalesOf step) :=
      rsum_congr' (2 ^ n) fun j hj => by
        rw [timesYOdd_congr_p (by omega) hp (scalesOf step) j hj]
    have hre1 : roundE1 n p₁ w (scalesOf step) = roundE1 n p₂ w (scalesOf step) :=
      rsum_congr' (2 ^ n) fun j hj => by
        rw [timesYOdd_congr_p (by omega) hp (scalesOf step) j hj]
    have hhi : foldHigh n p₁ (scalesOf step) b hi = foldHigh n p₂ (scalesOf step) b hi := by
      unfold foldHigh
      have hpos := Nat.two_pow_pos n
      rw [hp (2 * 2 ^ n - 1) (by rw [Nat.pow_succ]; omega)]
    have hfp : ∀ j, j < 2 ^ n →
        foldPoly p₁ (scalesOf step) a b j = foldPoly p₂ (scalesOf step) a b j := fun j hj => by
      unfold foldPoly
      rw [hp (2 * j) (by rw [Nat.pow_succ]; omega),
          hp (2 * j + 1) (by rw [Nat.pow_succ]; omega),
          timesYOdd_congr_p (by omega) hp (scalesOf step) j hj]
    have ih := runFoldRounds_congr_p scalesOf n (step + 1)
      (foldPoly p₁ (scalesOf step) a b) (foldPoly p₂ (scalesOf step) a b)
      (foldWeight w a) (foldHigh n p₁ (scalesOf step) b hi) rs (by omega) (by omega) hfp
    dsimp only [runFoldRounds]
    rw [hrc0, hrc2, hre0, hre1, ← hhi]
    rw [show n + 1 - (rs.length + 1) = n - rs.length by omega]
    exact ⟨ih.1, ih.2.1, congrArg _ ih.2.2.1, congrArg _ ih.2.2.2⟩

theorem runTailRounds_congr_p :
    ∀ (n : Nat) (p₁ p₂ w : Nat → E) (rs : List E),
      rs.length ≤ n → (∀ j, j < 2 ^ n → p₁ j = p₂ j) →
      (runTailRounds n p₁ w rs).2.2 = (runTailRounds n p₂ w rs).2.2
  | _, _, _, _, [], _, _ => by simp [runTailRounds]
  | 0, _, _, _, _ :: _, hle, _ => by simp at hle
  | n + 1, p₁, p₂, w, r :: rs, hle, hp => by
    simp only [List.length_cons] at hle
    have hrc0 : roundC0 n p₁ w = roundC0 n p₂ w :=
      rsum_congr' (2 ^ n) fun j hj => by rw [hp (2 * j) (by rw [Nat.pow_succ]; omega)]
    have hrc2 : roundC2 n p₁ w = roundC2 n p₂ w :=
      rsum_congr' (2 ^ n) fun j hj => by rw [hp (2 * j + 1) (by rw [Nat.pow_succ]; omega)]
    have hstep : ∀ j, j < 2 ^ n →
        add (p₁ (2 * j)) (mul r (p₁ (2 * j + 1))) = add (p₂ (2 * j)) (mul r (p₂ (2 * j + 1))) := fun j hj => by
      rw [hp (2 * j) (by rw [Nat.pow_succ]; omega), hp (2 * j + 1) (by rw [Nat.pow_succ]; omega)]
    have ih := runTailRounds_congr_p n _ _ (foldWeight w r) rs (by omega) hstep
    simp only [runTailRounds]
    rw [hrc0, hrc2]
    exact congrArg _ ih

theorem runInnerStages_congr_p [Permutation] (r : Row) (tws : Subspaces) (ms : MerkleSuite)
    (allFolds : Array (E × E)) :
    ∀ (ks : List Nat) (stageIdx step : Nat) (p₁ p₂ w : Nat → E) (hi : E)
      (prevCode : Option (Array E × Nat)) (remFolds : List (E × E)),
      wordVars r - step < 64 → ks.sum ≤ wordVars r - step →
      (∀ j, j < 2 ^ (wordVars r - step) → p₁ j = p₂ j) →
      let o₁ := runInnerStages r tws ms allFolds ks stageIdx step p₁ w hi prevCode remFolds
      let o₂ := runInnerStages r tws ms allFolds ks stageIdx step p₂ w hi prevCode remFolds
      (∀ j, j < 2 ^ (wordVars r - step - ks.sum) → o₁.1 j = o₂.1 j) ∧
      o₁.2.1 = o₂.2.1 ∧ o₁.2.2.1 = o₂.2.2.1 ∧ o₁.2.2.2.1 = o₂.2.2.2.1 ∧
      o₁.2.2.2.2.1 = o₂.2.2.2.2.1 ∧ o₁.2.2.2.2.2.1 = o₂.2.2.2.2.2.1 ∧ o₁.2.2.2.2.2.2 = o₂.2.2.2.2.2.2
  | [], _, _, p₁, p₂, _, _, _, _, _, _, hp => by
    simpa only [runInnerStages, List.sum_nil, Nat.sub_zero, and_true] using hp
  | k :: ks, stageIdx, step, p₁, p₂, w, hi, prevCode, remFolds, hm64, hsum, hp => by
    simp only [List.sum_cons] at hsum
    have hmap : (List.range (2 ^ (wordVars r - step))).map p₁ =
        (List.range (2 ^ (wordVars r - step))).map p₂ :=
      List.map_congr_left fun j hj => hp j (List.mem_range.mp hj)
    have htakeLe : (remFolds.take k).length ≤ wordVars r - step := by
      have : (remFolds.take k).length ≤ k := List.length_take_le k remFolds
      omega
    have hfr := runFoldRounds_congr_p (fun s => scalesAt gf64StdBasis (s + 1))
      (wordVars r - step) step p₁ p₂ w hi (remFolds.take k) hm64 htakeLe hp
    have hwEq : (runFoldRounds (fun s => scalesAt gf64StdBasis (s + 1)) (wordVars r - step) step p₁ w hi (remFolds.take k)).wCur =
        (runFoldRounds (fun s => scalesAt gf64StdBasis (s + 1)) (wordVars r - step) step p₂ w hi (remFolds.take k)).wCur := by
      rw [runFoldRounds_wCur_eq, runFoldRounds_wCur_eq]
    have hpNext : ∀ j, j < 2 ^ (wordVars r - (step + k)) →
        (runFoldRounds (fun s => scalesAt gf64StdBasis (s + 1)) (wordVars r - step) step p₁ w hi (remFolds.take k)).pCur j =
        (runFoldRounds (fun s => scalesAt gf64StdBasis (s + 1)) (wordVars r - step) step p₂ w hi (remFolds.take k)).pCur j := by
      intro j hj
      have hlen : (remFolds.take k).length ≤ k := List.length_take_le k remFolds
      have hpow : 2 ^ (wordVars r - (step + k)) ≤ 2 ^ (wordVars r - step - (remFolds.take k).length) :=
        Nat.pow_le_pow_right (by decide) (by omega)
      exact hfr.1 j (Nat.lt_of_lt_of_le hj hpow)
    let code₁ := match prevCode with
      | none => encodeStage r tws step ((List.range (2 ^ (wordVars r - step))).map p₁) hi
      | some pc => foldCode tws allFolds pc.2 (step - pc.2) pc.1
    let o1 := runFoldRounds (fun s => scalesAt gf64StdBasis (s + 1)) (wordVars r - step) step p₁ w hi (remFolds.take k)
    let o2 := runFoldRounds (fun s => scalesAt gf64StdBasis (s + 1)) (wordVars r - step) step p₂ w hi (remFolds.take k)
    have ih := runInnerStages_congr_p r tws ms allFolds ks (stageIdx + 1) (step + k)
      o1.pCur o2.pCur o1.wCur o1.high (some (code₁, k)) (remFolds.drop k)
      (by omega) (by omega) hpNext
    cases prevCode with
    | none =>
      simp only [runInnerStages]
      dsimp only [code₁] at ih
      rw [← hmap, ← hwEq, ← hfr.2.1]
      rw [List.sum_cons, show wordVars r - step - (k + ks.sum) = wordVars r - (step + k) - ks.sum by omega]
      exact ⟨ih.1, ih.2.1, ih.2.2.1, by rw [hfr.2.2.1, ih.2.2.2.1], by rw [hfr.2.2.2, ih.2.2.2.2.1],
             congrArg _ ih.2.2.2.2.2.1, congrArg _ ih.2.2.2.2.2.2⟩
    | some pc =>
      simp only [runInnerStages]
      dsimp only [code₁] at ih
      rw [← hwEq, ← hfr.2.1]
      rw [List.sum_cons, show wordVars r - step - (k + ks.sum) = wordVars r - (step + k) - ks.sum by omega]
      exact ⟨ih.1, ih.2.1, ih.2.2.1, by rw [hfr.2.2.1, ih.2.2.2.1], by rw [hfr.2.2.2, ih.2.2.2.2.1],
             congrArg _ ih.2.2.2.2.2.1, congrArg _ ih.2.2.2.2.2.2⟩

/-- **Deliverable #2 (`laterStagesOf`):**
Computes EVERY post-stage-0 algebraic field of `BinPcsProof` (`sumcheck[f0..]`, `terms[f0..]`,
`roots`, `final`, `openings[1..]`, and single-stage `FiberWire::Reduced` fiber weights) directly
from `BinPcsVerify`'s definitions as a pure function of `(stage1Poly, publicWStage1, rsStage0,
laterCoins)` — NEVER reading witness data, mask banks, or stage-0 unopened leaves. -/
noncomputable def laterStagesOf [Permutation] (r : Row)
    (wStage1 : Nat → E) (rsStage0 : List (E × E))
    (st : GF2_64 × Fin 5 → GF2_64) (c : LaterStageCoins) : LaterStagesOut :=
  let f := f0 r
  let rb := rowBits r
  let tws := twBases (d0 r) (wordVars r + 1)
  let (p1, hi1) := stage1CoeffsOf (gamma r) (d0 r - f) rb st
  let allFolds := (rsStage0 ++ c.foldsAfterStage0).toArray
  let (pFin, wFin, hiFin, scInner, tmInner, innerRts, innerTrees) :=
    runInnerStages r tws c.suite allFolds r.folds.tail 1 f p1 wStage1 hi1 none c.foldsAfterStage0
  let finalCoeffs := (List.range (2 ^ r.finalVars)).map pFin ++ [hiFin]
  let (_, _, scTail) := runTailRounds r.finalVars pFin wFin c.tailRs
  let qs := dedupSorted (c.qIdx.mergeSort (· ≤ ·))
  let openingsAfter := buildInnerOpenings innerTrees qs
  let redWts := if r.folds.length = 1 then qs.map (reducedWeights tws · rsStage0) else []
  { sumcheckAfter := scInner ++ scTail
    foldTermsAfter := tmInner
    innerRoots := innerRts
    finalCoeffs := finalCoeffs
    openingsAfter := openingsAfter
    reducedStage0Weights := redWts }

/-- The actual honest post-stage-0 prover run directly on the stage-0 fold prover's output
`(out.pCur, out.wCur, out.high)` for table `x : Table` (without going through `stage1CoeffsOf`). -/
def honestLaterStagesFromStage0 [Permutation] (r : Row)
    (z : List E) (η α : E) (wcTerms : List (Nat × E)) (rsStage0 : List (E × E))
    (x : Table) (c : LaterStageCoins) : LaterStagesOut :=
  let f := f0 r
  let rb := rowBits r
  let w0 := coeffWeight ((codePointList rb f z).drop 6) (f + rb) η α wcTerms
  let out := runFoldRounds (fun s => scalesAt gf64StdBasis (s + 1)) (f + rb) 0
    (fun S => ofLimb0 (mobius (f + rb) (codeWord f rb x) S)) w0 zero rsStage0
  let tws := twBases (d0 r) (wordVars r + 1)
  let allFolds := (rsStage0 ++ c.foldsAfterStage0).toArray
  let (pFin, wFin, hiFin, scInner, tmInner, innerRts, innerTrees) :=
    runInnerStages r tws c.suite allFolds r.folds.tail 1 f out.pCur out.wCur out.high none c.foldsAfterStage0
  let finalCoeffs := (List.range (2 ^ r.finalVars)).map pFin ++ [hiFin]
  let (_, _, scTail) := runTailRounds r.finalVars pFin wFin c.tailRs
  let qs := dedupSorted (c.qIdx.mergeSort (· ≤ ·))
  let openingsAfter := buildInnerOpenings innerTrees qs
  let redWts := if r.folds.length = 1 then qs.map (reducedWeights tws · rsStage0) else []
  { sumcheckAfter := scInner ++ scTail
    foldTermsAfter := tmInner
    innerRoots := innerRts
    finalCoeffs := finalCoeffs
    openingsAfter := openingsAfter
    reducedStage0Weights := redWts }

/-- **End-to-end stage-0-to-later-stages refinement (`honestLaterStagesFromStage0_eq_laterStagesOf`):**
Running the honest post-stage-0 prover directly on the stage-0 fold prover's `(out.pCur, out.wCur,
out.high)` for ANY table `x` equals `laterStagesOf` evaluated solely on `OpeningShipped.stage ... x`
and the public folded weight table `foldWeightRounds ...`. -/
theorem honestLaterStagesFromStage0_eq_laterStagesOf [Permutation] (r : Row)
    (hbit : r.bitVars = 6 + rowBits r + f0 r)
    (hD : r.bitVars - 6 + r.logInvRate < 64)
    (hfsn : f0 r + rowBits r ≤ r.bitVars - 6 + r.logInvRate)
    (hrate : 1 ≤ r.logInvRate)
    (hks : r.folds.tail.sum + r.finalVars = rowBits r)
    (z : List E) (η α : E) (wcTerms : List (Nat × E)) (rsStage0 : List (E × E))
    (hrs : rsStage0.length = f0 r) (x : Table) (c : LaterStageCoins)
    (htail : c.tailRs.length ≤ r.finalVars) :
    let w0 := coeffWeight ((codePointList (rowBits r) (f0 r) z).drop 6) (f0 r + rowBits r) η α wcTerms
    let w1 := foldWeightRounds (f0 r + rowBits r) w0 rsStage0
    honestLaterStagesFromStage0 r z η α wcTerms rsStage0 x c =
      laterStagesOf r w1 rsStage0
        (stage (gamma r) (normKappa (gamma r)) (rowBits r) (rows r)
          (stage0C0 gf64StdBasis rsStage0) (stage0C1 gf64StdBasis rsStage0) x) c := by
  intro w0 w1
  let f := f0 r
  let rb := rowBits r
  let D := r.bitVars - 6 + r.logInvRate
  have hd0Eq : d0 r - f = D - f := rfl
  have hwordEq : wordVars r - f = rb := rfl
  have hind0 := gf64_independent hD
  have hfD : f ≤ D := by dsimp only [f, D]; omega
  obtain ⟨c_tw, hc_tw, hγ_eq, _⟩ := stage0Fold_limb_eq_stage r hD hfsn w0 rsStage0 hrs x
  have hindγ : Independent (gamma r) (D - f) := by
    rw [hγ_eq]
    exact foldedBasis_independent gf2_64_two_eq_zero c_tw hc_tw hind0 hfD
  have hrbD : rb + 1 ≤ D - f := by dsimp only [rb, f, D]; omega
  have hHas := hasStage1Coeffs_stage0Run r hD hfsn w0 rsStage0 hrs x
  have hSpec := stage1CoeffsOf_spec (gamma r) hindγ hrbD hHas
  let out := runFoldRounds (fun s => scalesAt gf64StdBasis (s + 1)) (f + rb) 0
    (fun S => ofLimb0 (mobius (f + rb) (codeWord f rb x) S)) w0 zero rsStage0
  have hwCur : out.wCur = w1 := runFoldRounds_wCur_eq _ (f + rb) 0 _ w0 zero rsStage0
  let p1 := (stage1CoeffsOf (gamma r) (d0 r - f) rb
    (stage (gamma r) (normKappa (gamma r)) rb (rows r)
      (stage0C0 gf64StdBasis rsStage0) (stage0C1 gf64StdBasis rsStage0) x)).1
  let hi1 := (stage1CoeffsOf (gamma r) (d0 r - f) rb
    (stage (gamma r) (normKappa (gamma r)) rb (rows r)
      (stage0C0 gf64StdBasis rsStage0) (stage0C1 gf64StdBasis rsStage0) x)).2
  have hpEq : ∀ j, j < 2 ^ (wordVars r - f) → out.pCur j = p1 j := fun j hj => by
    rw [hwordEq] at hj
    exact (hSpec.1 j hj).symm
  have hhiEq : out.high = hi1 := hSpec.2.symm
  let tws := twBases (d0 r) (wordVars r + 1)
  let allFolds := (rsStage0 ++ c.foldsAfterStage0).toArray
  have hInner := runInnerStages_congr_p r tws c.suite allFolds r.folds.tail 1 f
    out.pCur p1 w1 hi1 none c.foldsAfterStage0 (by omega) (by omega) hpEq
  have hFinEq : wordVars r - f - r.folds.tail.sum = r.finalVars := by omega
  let resA := runInnerStages r tws c.suite allFolds r.folds.tail 1 f out.pCur w1 hi1 none c.foldsAfterStage0
  let resB := runInnerStages r tws c.suite allFolds r.folds.tail 1 f p1 w1 hi1 none c.foldsAfterStage0
  have hpFin : ∀ j, j < 2 ^ r.finalVars → resA.1 j = resB.1 j := fun j hj =>
    hInner.1 j (hFinEq ▸ hj)
  have hmapFin : (List.range (2 ^ r.finalVars)).map resA.1 = (List.range (2 ^ r.finalVars)).map resB.1 :=
    List.map_congr_left fun j hj => hpFin j (List.mem_range.mp hj)
  have hTail := runTailRounds_congr_p r.finalVars resA.1 resB.1 resA.2.1 c.tailRs htail hpFin
  unfold honestLaterStagesFromStage0 laterStagesOf
  dsimp only
  change (let resA0 := runInnerStages r tws c.suite allFolds r.folds.tail 1 f out.pCur out.wCur out.high none c.foldsAfterStage0;
          { sumcheckAfter := resA0.2.2.2.1 ++ (runTailRounds r.finalVars resA0.1 resA0.2.1 c.tailRs).2.2
            foldTermsAfter := resA0.2.2.2.2.1
            innerRoots := resA0.2.2.2.2.2.1
            finalCoeffs := (List.range (2 ^ r.finalVars)).map resA0.1 ++ [resA0.2.2.1]
            openingsAfter := buildInnerOpenings resA0.2.2.2.2.2.2 (dedupSorted (c.qIdx.mergeSort (· ≤ ·)))
            reducedStage0Weights := if r.folds.length = 1 then
              (dedupSorted (c.qIdx.mergeSort (· ≤ ·))).map (reducedWeights tws · rsStage0) else [] } : LaterStagesOut) =
         { sumcheckAfter := resB.2.2.2.1 ++ (runTailRounds r.finalVars resB.1 resB.2.1 c.tailRs).2.2
           foldTermsAfter := resB.2.2.2.2.1
           innerRoots := resB.2.2.2.2.2.1
           finalCoeffs := (List.range (2 ^ r.finalVars)).map resB.1 ++ [resB.2.2.1]
           openingsAfter := buildInnerOpenings resB.2.2.2.2.2.2 (dedupSorted (c.qIdx.mergeSort (· ≤ ·)))
           reducedStage0Weights := if r.folds.length = 1 then
             (dedupSorted (c.qIdx.mergeSort (· ≤ ·))).map (reducedWeights tws · rsStage0) else [] }
  rw [hwCur, hhiEq]
  dsimp only
  change ({ sumcheckAfter := resA.2.2.2.1 ++ (runTailRounds r.finalVars resA.1 resA.2.1 c.tailRs).2.2
            foldTermsAfter := resA.2.2.2.2.1
            innerRoots := resA.2.2.2.2.2.1
            finalCoeffs := (List.range (2 ^ r.finalVars)).map resA.1 ++ [resA.2.2.1]
            openingsAfter := buildInnerOpenings resA.2.2.2.2.2.2 (dedupSorted (c.qIdx.mergeSort (· ≤ ·)))
            reducedStage0Weights := if r.folds.length = 1 then
              (dedupSorted (c.qIdx.mergeSort (· ≤ ·))).map (reducedWeights tws · rsStage0) else [] } : LaterStagesOut) = _
  rw [hInner.2.2.2.1, hTail, hInner.2.1, hInner.2.2.2.2.1, hInner.2.2.2.2.2.1,
      hmapFin, hInner.2.2.1, hInner.2.2.2.2.2.2]

/-- **Honest two-table stage-1 determinism (`honestLaterStages_eq_of_stage_eq`):**
Any two tables `x₁, x₂ : Table` whose stage-1 polynomial `OpeningShipped.stage` agrees produce
identical honest post-stage-0 `BinPcsProof` algebraic fields at fixed verifier coins. -/
theorem honestLaterStages_eq_of_stage_eq [Permutation] (r : Row)
    (hbit : r.bitVars = 6 + rowBits r + f0 r)
    (hD : r.bitVars - 6 + r.logInvRate < 64)
    (hfsn : f0 r + rowBits r ≤ r.bitVars - 6 + r.logInvRate)
    (hrate : 1 ≤ r.logInvRate)
    (hks : r.folds.tail.sum + r.finalVars = rowBits r)
    (z : List E) (η α : E) (wcTerms : List (Nat × E)) (rsStage0 : List (E × E))
    (hrs : rsStage0.length = f0 r) (x₁ x₂ : Table) (c : LaterStageCoins)
    (htail : c.tailRs.length ≤ r.finalVars)
    (hSt : stage (gamma r) (normKappa (gamma r)) (rowBits r) (rows r)
            (stage0C0 gf64StdBasis rsStage0) (stage0C1 gf64StdBasis rsStage0) x₁ =
           stage (gamma r) (normKappa (gamma r)) (rowBits r) (rows r)
            (stage0C0 gf64StdBasis rsStage0) (stage0C1 gf64StdBasis rsStage0) x₂) :
    honestLaterStagesFromStage0 r z η α wcTerms rsStage0 x₁ c =
    honestLaterStagesFromStage0 r z η α wcTerms rsStage0 x₂ c := by
  rw [honestLaterStagesFromStage0_eq_laterStagesOf r hbit hD hfsn hrate hks z η α wcTerms rsStage0 hrs x₁ c htail,
      honestLaterStagesFromStage0_eq_laterStagesOf r hbit hD hfsn hrate hks z η α wcTerms rsStage0 hrs x₂ c htail,
      hSt]

/-- **Explicit `pow_nonce` transcript boundary (`powTranscriptBeforeNonce`):**
Exact pre-nonce transcript state of `Dsig.Spine.BinPcsVerify.coinsBound` (proved by
`coinsBound_powWord_eq`): absorbs `tPostRoot` (which in the non-interactive Fiat–Shamir prover
absorbed `commitment.root`, the stage-0 Merkle root depending on unopened stage-0 leaves),
`lanes`, stage-0 `sumcheck[..f0]` / `terms[..f0]`, and `LaterStagesOut`. -/
def powTranscriptBeforeNonce [Permutation] (r : Row) (ms : MerkleSuite)
    (tPostRoot : Transcript) (lanes : List E)
    (scStage0 tmStage0 : List (E × E)) (later : LaterStagesOut) : Transcript :=
  let pf : Proof :=
    { lanes := [lanes]
      sumcheck := scStage0 ++ later.sumcheckAfter
      terms := tmStage0 ++ later.foldTermsAfter
      roots := later.innerRoots
      final := later.finalCoeffs
      openings := []
      nonce := 0
      canopies := [] }
  let t := pf.lanes.foldl (fun tr s => tr.absorbExts s) (Dsig.Spine.BinPcsVerify.bindBound tPostRoot)
  let (_, t) := t.challengeExt
  let (_, t) := t.challengeExt
  let (_, t) := Dsig.Spine.BinPcsVerify.foldStages ms.db pf r.folds.length r.folds 0 0 t
  let t := t.absorbExts pf.final
  let (_, t) := Dsig.Spine.BinPcsVerify.runRounds (Dsig.Spine.BinPcsVerify.tailRound pf) (totalFolds r) r.finalVars t
  t

private theorem runRounds_congr [Permutation] (f₁ f₂ : Nat → Transcript → (E × E) × Transcript)
    (hf : ∀ i t, f₁ i t = f₂ i t) :
    ∀ (i n : Nat) (t : Transcript),
      Dsig.Spine.BinPcsVerify.runRounds f₁ i n t = Dsig.Spine.BinPcsVerify.runRounds f₂ i n t
  | _, 0, _ => rfl
  | i, n + 1, t => by
    simp only [Dsig.Spine.BinPcsVerify.runRounds, hf i t]
    have ih := runRounds_congr f₁ f₂ hf (i + 1) n (f₂ i t).2
    rw [ih]

private theorem foldStages_congr_body [Permutation] (db : Nat) (pf₁ pf₂ : Proof)
    (hsc : pf₁.sumcheck = pf₂.sumcheck) (htm : pf₁.terms = pf₂.terms) (hrt : pf₁.roots = pf₂.roots)
    (nStages : Nat) :
    ∀ (ks : List Nat) (s i : Nat) (t : Transcript),
      Dsig.Spine.BinPcsVerify.foldStages db pf₁ nStages ks s i t =
      Dsig.Spine.BinPcsVerify.foldStages db pf₂ nStages ks s i t
  | [], _, _, _ => rfl
  | k :: ks, s, i, t => by
    simp only [Dsig.Spine.BinPcsVerify.foldStages]
    have hfr : Dsig.Spine.BinPcsVerify.runRounds (Dsig.Spine.BinPcsVerify.foldRound pf₁) i k t =
        Dsig.Spine.BinPcsVerify.runRounds (Dsig.Spine.BinPcsVerify.foldRound pf₂) i k t :=
      runRounds_congr _ _ (fun j tr => by simp [Dsig.Spine.BinPcsVerify.foldRound, hsc, htm]) i k t
    rw [hfr, hrt]
    have ih := foldStages_congr_body db pf₁ pf₂ hsc htm hrt nStages ks (s + 1) (i + k)
      (if s + 1 < nStages then
        (Dsig.Spine.BinPcsVerify.runRounds (Dsig.Spine.BinPcsVerify.foldRound pf₂) i k t).2.absorbDigest db (pf₂.roots.getD s [])
       else (Dsig.Spine.BinPcsVerify.runRounds (Dsig.Spine.BinPcsVerify.foldRound pf₂) i k t).2)
    rw [ih]

/-- Exact equality between `Dsig.Spine.BinPcsVerify.coinsBound`'s `powWord` on ANY proof `pf`
matching `(lanes, sc0 ++ later.sumcheckAfter, tm0 ++ later.foldTermsAfter, later.innerRoots,
later.finalCoeffs)` (for arbitrary `openings`, `nonce`, `canopies`) and absorbing `pf.nonce` into
`powTranscriptBeforeNonce`. -/
theorem coinsBound_powWord_eq [Permutation] (r : Row) (ms : MerkleSuite)
    (tPostRoot : Transcript) (lanes : List E)
    (scStage0 tmStage0 : List (E × E)) (later : LaterStagesOut) (pf : Proof)
    (hL : pf.lanes = [lanes])
    (hSc : pf.sumcheck = scStage0 ++ later.sumcheckAfter)
    (hTm : pf.terms = tmStage0 ++ later.foldTermsAfter)
    (hRt : pf.roots = later.innerRoots)
    (hFin : pf.final = later.finalCoeffs) :
    (Dsig.Spine.BinPcsVerify.coinsBound ms r pf tPostRoot).powWord =
      ((powTranscriptBeforeNonce r ms tPostRoot lanes scStage0 tmStage0 later).absorbWord pf.nonce).drawWord.1 := by
  unfold Dsig.Spine.BinPcsVerify.coinsBound Dsig.Spine.BinPcsVerify.coinsFrom powTranscriptBeforeNonce
  dsimp only
  let pf0 : Proof :=
    { lanes := [lanes]
      sumcheck := scStage0 ++ later.sumcheckAfter
      terms := tmStage0 ++ later.foldTermsAfter
      roots := later.innerRoots
      final := later.finalCoeffs
      openings := []
      nonce := 0
      canopies := [] }
  have hfs := foldStages_congr_body ms.db pf pf0 hSc hTm hRt r.folds.length r.folds 0 0
  have htr : ∀ t, Dsig.Spine.BinPcsVerify.runRounds (Dsig.Spine.BinPcsVerify.tailRound pf) (totalFolds r) r.finalVars t =
      Dsig.Spine.BinPcsVerify.runRounds (Dsig.Spine.BinPcsVerify.tailRound pf0) (totalFolds r) r.finalVars t :=
    fun t => runRounds_congr _ _ (fun j tr => by simp [Dsig.Spine.BinPcsVerify.tailRound, pf0, hSc]) (totalFolds r) r.finalVars t
  rw [hL, hFin]
  change (((Dsig.Spine.BinPcsVerify.runRounds (Dsig.Spine.BinPcsVerify.tailRound pf) (totalFolds r) r.finalVars
    ((Dsig.Spine.BinPcsVerify.foldStages ms.db pf r.folds.length r.folds 0 0
      ((([lanes].foldl (fun tr s => tr.absorbExts s) (Dsig.Spine.BinPcsVerify.bindBound tPostRoot)).challengeExt).2.challengeExt).2).2.absorbExts later.finalCoeffs)).2).absorbWord pf.nonce).drawWord.1 = _
  rw [hfs, htr]

/-- Grinding search (`apply_pow` with bounded fuel) from the pre-nonce transcript `t`. -/
def grindNonceGo [Permutation] (powBits : Nat) (t : Transcript) : Nat → Nat → Option Nat
  | 0, _ => none
  | fuel + 1, nonce =>
    let (w, _) := (t.absorbWord nonce).drawWord
    if w % 2 ^ powBits = 0 then some nonce else grindNonceGo powBits t fuel (nonce + 1)

theorem grindNonceGo_spec [Permutation] (powBits : Nat) (t : Transcript) :
    ∀ (fuel start n : Nat),
      grindNonceGo powBits t fuel start = some n →
      ((t.absorbWord n).drawWord).1 % 2 ^ powBits = 0
  | 0, _, _, h => by cases h
  | fuel + 1, start, n, h => by
    unfold grindNonceGo at h
    dsimp only at h
    split at h
    · cases h; assumption
    · exact grindNonceGo_spec powBits t fuel (start + 1) n h

/-- Any nonce produced by `grindNonceGo` on `powTranscriptBeforeNonce` passes
`Dsig.Spine.BinPcsVerify.coinsBound`'s grinding check `powWord % 2 ^ r.powBits = 0`. -/
theorem grindNonceGo_passes_coinsBound [Permutation] (r : Row) (ms : MerkleSuite) (fuel n : Nat)
    (tPostRoot : Transcript) (lanes : List E)
    (scStage0 tmStage0 : List (E × E)) (later : LaterStagesOut) (pf : Proof)
    (hL : pf.lanes = [lanes])
    (hSc : pf.sumcheck = scStage0 ++ later.sumcheckAfter)
    (hTm : pf.terms = tmStage0 ++ later.foldTermsAfter)
    (hRt : pf.roots = later.innerRoots)
    (hFin : pf.final = later.finalCoeffs)
    (hN : pf.nonce = n)
    (hGrind : grindNonceGo r.powBits (powTranscriptBeforeNonce r ms tPostRoot lanes scStage0 tmStage0 later) fuel 0 = some n) :
    (Dsig.Spine.BinPcsVerify.coinsBound ms r pf tPostRoot).powWord % 2 ^ r.powBits = 0 := by
  rw [coinsBound_powWord_eq r ms tPostRoot lanes scStage0 tmStage0 later pf hL hSc hTm hRt hFin, hN]
  exact grindNonceGo_spec r.powBits _ fuel 0 n hGrind

/-- **Honest two-table `pow_nonce` boundary (`honestPowNonce_eq_of_stage_eq`):**
For any two tables `x₁, x₂` whose stage-0 `lanes`, `sumcheck`, `terms`, and `stage` polynomial
agree, fixing `tPostRoot` (the post-root transcript containing stage-0 `commitment.root`) fixes
the entire pre-nonce transcript and `grindNonceGo` nonce. In the non-interactive prover, `tPostRoot`
is the sole extra input `pow_nonce` reads beyond stage-0 messages, `stage`, and later coins. -/
theorem honestPowNonce_eq_of_stage_eq [Permutation] (r : Row) (ms : MerkleSuite) (fuel : Nat)
    (hbit : r.bitVars = 6 + rowBits r + f0 r)
    (hD : r.bitVars - 6 + r.logInvRate < 64)
    (hfsn : f0 r + rowBits r ≤ r.bitVars - 6 + r.logInvRate)
    (hrate : 1 ≤ r.logInvRate)
    (hks : r.folds.tail.sum + r.finalVars = rowBits r)
    (tPostRoot : Transcript) (z : List E) (η α : E) (wcTerms : List (Nat × E))
    (rsStage0 : List (E × E)) (hrs : rsStage0.length = f0 r)
    (x₁ x₂ : Table) (c : LaterStageCoins) (htail : c.tailRs.length ≤ r.finalVars)
    (hLanes : (List.range 64).map (shippedLaneEval (f0 r) (rowBits r) z x₁) =
              (List.range 64).map (shippedLaneEval (f0 r) (rowBits r) z x₂))
    (hSc0 : (stage0PfOf (f0 r) (rowBits r) z η α wcTerms rsStage0 x₁).sumcheck =
            (stage0PfOf (f0 r) (rowBits r) z η α wcTerms rsStage0 x₂).sumcheck)
    (hTm0 : (stage0PfOf (f0 r) (rowBits r) z η α wcTerms rsStage0 x₁).terms =
            (stage0PfOf (f0 r) (rowBits r) z η α wcTerms rsStage0 x₂).terms)
    (hSt : stage (gamma r) (normKappa (gamma r)) (rowBits r) (rows r)
            (stage0C0 gf64StdBasis rsStage0) (stage0C1 gf64StdBasis rsStage0) x₁ =
           stage (gamma r) (normKappa (gamma r)) (rowBits r) (rows r)
            (stage0C0 gf64StdBasis rsStage0) (stage0C1 gf64StdBasis rsStage0) x₂) :
    grindNonceGo r.powBits
      (powTranscriptBeforeNonce r ms tPostRoot
        ((List.range 64).map (shippedLaneEval (f0 r) (rowBits r) z x₁))
        (stage0PfOf (f0 r) (rowBits r) z η α wcTerms rsStage0 x₁).sumcheck
        (stage0PfOf (f0 r) (rowBits r) z η α wcTerms rsStage0 x₁).terms
        (honestLaterStagesFromStage0 r z η α wcTerms rsStage0 x₁ c)) fuel 0 =
    grindNonceGo r.powBits
      (powTranscriptBeforeNonce r ms tPostRoot
        ((List.range 64).map (shippedLaneEval (f0 r) (rowBits r) z x₂))
        (stage0PfOf (f0 r) (rowBits r) z η α wcTerms rsStage0 x₂).sumcheck
        (stage0PfOf (f0 r) (rowBits r) z η α wcTerms rsStage0 x₂).terms
        (honestLaterStagesFromStage0 r z η α wcTerms rsStage0 x₂ c)) fuel 0 := by
  rw [hLanes, hSc0, hTm0,
      honestLaterStages_eq_of_stage_eq r hbit hD hfsn hrate hks z η α wcTerms rsStage0 hrs x₁ x₂ c htail hSt]

/-! ## 8. Exact Shipped `laterStages` Shapes (`Pool5Spend` & `FlowAdmission` `Everyday80`) -/

/-- **`Pool5Spend Everyday80` (`folds = [6]`) later-stage shape:**
1-stage schedule (`folds.tail = []`), so `innerRoots = []`, `openingsAfter = []`,
`foldTermsAfter = []`, `finalCoeffs.length = 513`, `sumcheckAfter.length = 9` (9 tail rounds),
and every queried stage-0 fiber has a `reducedWeights` vector of exact length `2^6 = 64`. -/
theorem pool5Spend_everyday80_laterShape [Permutation]
    (w1 : Nat → E) (rs0 : List (E × E)) (hrs0 : rs0.length = 6)
    (st : GF2_64 × Fin 5 → GF2_64) (c : LaterStageCoins)
    (hcOk : LaterStageCoinsOk row_pool5_spend_everyday80 c) :
    let out := laterStagesOf row_pool5_spend_everyday80 w1 rs0 st c
    out.innerRoots = [] ∧
    out.openingsAfter = [] ∧
    out.foldTermsAfter = [] ∧
    out.finalCoeffs.length = 513 ∧
    out.sumcheckAfter.length = 9 ∧
    out.reducedStage0Weights.length = (dedupSorted (c.qIdx.mergeSort (· ≤ ·))).length ∧
    ∀ ws ∈ out.reducedStage0Weights, ws.length = 64 := by
  unfold laterStagesOf
  simp only [row_pool5_spend_everyday80, List.tail_cons, runInnerStages, buildInnerOpenings,
    List.nil_append, List.length_append, List.length_map, List.length_range,
    List.length_cons, List.length_nil, ↓reduceIte]
  refine ⟨trivial, trivial, trivial, by decide,
    (runTailRounds_length 9 _ _ c.tailRs (by have := hcOk.2; simp [row_pool5_spend_everyday80] at this; omega)).trans hcOk.2,
    trivial, fun ws hws => ?_⟩
  obtain ⟨q, _, rfl⟩ := List.mem_map.mp hws
  rw [reducedWeights_length, hrs0]

/-- **`FlowAdmission Everyday80` (`folds = [6, 3]`) later-stage shape:**
2-stage schedule (`folds.tail = [3]`), so `innerRoots.length = 1` (tree 1, height 13),
`openingsAfter.length = 1` (`openings[1]`), `foldTermsAfter.length = 3` (stage 1's 3 fold rounds),
`finalCoeffs.length = 513`, `sumcheckAfter.length = 12` (3 stage-1 fold rounds + 9 tail rounds),
and `reducedStage0Weights = []` (multi-stage uses `FiberWire::Full`). -/
theorem flowAdmission_everyday80_laterShape [Permutation]
    (w1 : Nat → E) (rs0 : List (E × E)) (st : GF2_64 × Fin 5 → GF2_64) (c : LaterStageCoins)
    (hcOk : LaterStageCoinsOk row_flow_admit_everyday80 c) :
    let out := laterStagesOf row_flow_admit_everyday80 w1 rs0 st c
    out.innerRoots.length = 1 ∧
    out.openingsAfter.length = 1 ∧
    out.foldTermsAfter.length = 3 ∧
    out.finalCoeffs.length = 513 ∧
    out.sumcheckAfter.length = 12 ∧
    out.reducedStage0Weights = [] := by
  have hf1 : c.foldsAfterStage0.length = 3 := by simpa [LaterStageCoinsOk, row_flow_admit_everyday80] using hcOk.1
  have htail : c.tailRs.length = 9 := by simpa [LaterStageCoinsOk, row_flow_admit_everyday80] using hcOk.2
  unfold laterStagesOf
  simp only [row_flow_admit_everyday80, List.tail_cons, runInnerStages, buildInnerOpenings,
    List.append_nil, List.length_cons, List.length_nil, List.length_append, List.length_map,
    List.length_range]
  have hTake3 : (c.foldsAfterStage0.take 3).length = 3 := by simp [hf1]
  have hDim : wordVars row_flow_admit_everyday80 - f0 row_flow_admit_everyday80 = 12 := by decide
  have hRun := runFoldRounds_lengths (fun s => scalesAt gf64StdBasis (s + 1))
    (wordVars row_flow_admit_everyday80 - f0 row_flow_admit_everyday80)
    (f0 row_flow_admit_everyday80)
    (stage1CoeffsOf (gamma row_flow_admit_everyday80)
      (d0 row_flow_admit_everyday80 - f0 row_flow_admit_everyday80)
      (rowBits row_flow_admit_everyday80) st).1
    w1
    (stage1CoeffsOf (gamma row_flow_admit_everyday80)
      (d0 row_flow_admit_everyday80 - f0 row_flow_admit_everyday80)
      (rowBits row_flow_admit_everyday80) st).2
    (c.foldsAfterStage0.take 3)
    (by rw [hTake3, hDim]; decide)
  have hTail := (runTailRounds_length 9
    (runFoldRounds (fun s => scalesAt gf64StdBasis (s + 1))
      (wordVars row_flow_admit_everyday80 - f0 row_flow_admit_everyday80)
      (f0 row_flow_admit_everyday80)
      (stage1CoeffsOf (gamma row_flow_admit_everyday80)
        (d0 row_flow_admit_everyday80 - f0 row_flow_admit_everyday80)
        (rowBits row_flow_admit_everyday80) st).1
      w1
      (stage1CoeffsOf (gamma row_flow_admit_everyday80)
        (d0 row_flow_admit_everyday80 - f0 row_flow_admit_everyday80)
        (rowBits row_flow_admit_everyday80) st).2
      (c.foldsAfterStage0.take 3)).pCur
    (runFoldRounds (fun s => scalesAt gf64StdBasis (s + 1))
      (wordVars row_flow_admit_everyday80 - f0 row_flow_admit_everyday80)
      (f0 row_flow_admit_everyday80)
      (stage1CoeffsOf (gamma row_flow_admit_everyday80)
        (d0 row_flow_admit_everyday80 - f0 row_flow_admit_everyday80)
        (rowBits row_flow_admit_everyday80) st).1
      w1
      (stage1CoeffsOf (gamma row_flow_admit_everyday80)
        (d0 row_flow_admit_everyday80 - f0 row_flow_admit_everyday80)
        (rowBits row_flow_admit_everyday80) st).2
      (c.foldsAfterStage0.take 3)).wCur
    c.tailRs (by omega)).trans htail
  refine ⟨trivial, trivial, ?_, by decide, ?_, by simp⟩
  · exact hRun.2.trans hTake3
  · exact congr (congrArg Nat.add (hRun.1.trans hTake3)) hTail

/-! ### Concrete inhabited examples meeting every hypothesis -/

theorem pool5Spend_everyday80_laterCoinsOk :
    LaterStageCoinsOk row_pool5_spend_everyday80
      ⟨.turboShake 32, [], List.replicate 9 zero, List.range 112⟩ := by
  exact ⟨by decide, by decide⟩

theorem flowAdmission_everyday80_laterCoinsOk :
    LaterStageCoinsOk row_flow_admit_everyday80
      ⟨.turboShake 32, List.replicate 3 (zero, zero), List.replicate 9 zero, List.range 81⟩ := by
  exact ⟨by decide, by decide⟩

example :
    letI := Permutation.keccak
    let c : LaterStageCoins := ⟨.turboShake 32, [], List.replicate 9 zero, List.range 112⟩
    let out := laterStagesOf row_pool5_spend_everyday80 (fun _ => zero) (List.replicate 6 (zero, zero))
      (fun _ => 0) c
    out.innerRoots = [] ∧ out.openingsAfter = [] ∧ out.foldTermsAfter = [] ∧
      out.finalCoeffs.length = 513 ∧ out.sumcheckAfter.length = 9 ∧
      out.reducedStage0Weights.length = (dedupSorted (c.qIdx.mergeSort (· ≤ ·))).length ∧
      ∀ ws ∈ out.reducedStage0Weights, ws.length = 64 :=
  pool5Spend_everyday80_laterShape (fun _ => zero) (List.replicate 6 (zero, zero)) (by decide)
    (fun _ => 0) ⟨.turboShake 32, [], List.replicate 9 zero, List.range 112⟩
    pool5Spend_everyday80_laterCoinsOk

example :
    letI := Permutation.keccak
    let c : LaterStageCoins := ⟨.turboShake 32, List.replicate 3 (zero, zero), List.replicate 9 zero, List.range 81⟩
    let out := laterStagesOf row_flow_admit_everyday80 (fun _ => zero) (List.replicate 6 (zero, zero))
      (fun _ => 0) c
    out.innerRoots.length = 1 ∧ out.openingsAfter.length = 1 ∧ out.foldTermsAfter.length = 3 ∧
      out.finalCoeffs.length = 513 ∧ out.sumcheckAfter.length = 12 ∧ out.reducedStage0Weights = [] :=
  flowAdmission_everyday80_laterShape (fun _ => zero) (List.replicate 6 (zero, zero)) (fun _ => 0)
    ⟨.turboShake 32, List.replicate 3 (zero, zero), List.replicate 9 zero, List.range 81⟩
    flowAdmission_everyday80_laterCoinsOk

end Dsig.Crypto.UniformLaterStages

#assert_std_axioms
  Dsig.Crypto.UniformLaterStages.rsum_mobius_transpose
  Dsig.Crypto.UniformLaterStages.rsum_mobius_dot_transpose
  Dsig.Crypto.UniformLaterStages.rsum_wordPointWeight
  Dsig.Crypto.UniformLaterStages.initial_dot_eq_sigma_add_word
  Dsig.Crypto.UniformLaterStages.timesYOdd_eq_timesY
  Dsig.Crypto.UniformLaterStages.affNext_foldRound_eq_dot
  Dsig.Crypto.UniformLaterStages.affNext_tailRound_eq_dot
  Dsig.Crypto.UniformLaterStages.runFoldRounds_lengths
  Dsig.Crypto.UniformLaterStages.runFoldRounds_wCur_eq
  Dsig.Crypto.UniformLaterStages.claimGo_runFoldRounds
  Dsig.Crypto.UniformLaterStages.runTailRounds_length
  Dsig.Crypto.UniformLaterStages.runFoldRounds_add
  Dsig.Crypto.UniformLaterStages.runFoldRounds_smul
  Dsig.Crypto.UniformLaterStages.runFoldRounds_zero
  Dsig.Crypto.UniformLaterStages.runFoldRounds_rsum
  Dsig.Crypto.UniformLaterStages.ofLimb0_mobius_expand
  Dsig.Crypto.UniformLaterStages.stage0_roundElemOf_eq_foldRunMsg
  Dsig.Crypto.UniformLaterStages.scalesAt_zero
  Dsig.Crypto.UniformLaterStages.scalesAt_succ
  Dsig.Crypto.UniformLaterStages.normSubspacePoly_sq_add
  Dsig.Crypto.UniformLaterStages.lchEvalFrom_timesY
  Dsig.Crypto.UniformLaterStages.lchEvalFrom_even_odd
  Dsig.Crypto.UniformLaterStages.evalStagePoly_foldStep
  Dsig.Crypto.UniformLaterStages.stage0Fold_eval_eq_rowFolded
  Dsig.Crypto.UniformLaterStages.stage0Fold_limb_eq_stage
  Dsig.Crypto.UniformLaterStages.stage0_coeffs_zero_of_stage_zero
  Dsig.Crypto.UniformLaterStages.stage0PfOf_hpfLanes
  Dsig.Crypto.UniformLaterStages.stage0PfOf_hpfSum
  Dsig.Crypto.UniformLaterStages.stage0PfOf_hpfTerms
  Dsig.Crypto.UniformLaterStages.stage0PfOf_hstageEnd
  Dsig.Crypto.UniformLaterStages.reducedWeights_length
  Dsig.Crypto.UniformLaterStages.hasStage1Coeffs_stage0Run
  Dsig.Crypto.UniformLaterStages.hasStage1Coeffs_unique
  Dsig.Crypto.UniformLaterStages.stage1CoeffsOf_spec
  Dsig.Crypto.UniformLaterStages.runFoldRounds_congr_p
  Dsig.Crypto.UniformLaterStages.runTailRounds_congr_p
  Dsig.Crypto.UniformLaterStages.runInnerStages_congr_p
  Dsig.Crypto.UniformLaterStages.honestLaterStagesFromStage0_eq_laterStagesOf
  Dsig.Crypto.UniformLaterStages.honestLaterStages_eq_of_stage_eq
  Dsig.Crypto.UniformLaterStages.coinsBound_powWord_eq
  Dsig.Crypto.UniformLaterStages.grindNonceGo_spec
  Dsig.Crypto.UniformLaterStages.grindNonceGo_passes_coinsBound
  Dsig.Crypto.UniformLaterStages.honestPowNonce_eq_of_stage_eq
  Dsig.Crypto.UniformLaterStages.pool5Spend_everyday80_laterShape
  Dsig.Crypto.UniformLaterStages.flowAdmission_everyday80_laterShape
  Dsig.Crypto.UniformLaterStages.pool5Spend_everyday80_laterCoinsOk
  Dsig.Crypto.UniformLaterStages.flowAdmission_everyday80_laterCoinsOk
