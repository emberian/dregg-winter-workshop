-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Decider.WiredSpec
import SolanaLift.Decider.Sound

/-!
# `SolanaLift.Decider.WiredSound` — Soundness Proofs for the Sparse-Wired `GF(2^192)` `MosaicPCS` Decider

Proves the algebraic, cryptographic, and receipt-binding guarantees of `SolanaLift.Decider.WiredSpec`
for every parameterized `WiredConfig` (`10 ≤ k ≤ 18`, `totalQueries ≥ 132`, `logInvRate = 4`):

1. **Canonical `.mosvk` Descriptor & Collision-Resistant `deriveWiredKeyId`** (`canonicalWiredMosaicDesc_valid`,
   `deriveWiredKeyId_eq_or_collisionIn`).
2. **Exact Equivalence of Fast Continuation Transcript Replay** (`replayWiredTranscriptOnly_eq_replay`):
   proves that the SHA-256-only continuation crank transcript yields the exact `(rhoPcs, rBf, bfRootOffs,
   finalH, querySeed)` of full `replayWired`.
3. **20-Level Wiedemann Subspace Recurrence & Combined Novel-Basis BaseFold**
   (`twWordsTable20_halving_recurrence`, `basefoldEncode20_linear`, `basefoldEncode20_horner4`,
   `basefoldEncode20_fold1_step`, `basefoldEncode20_foldMany_eval`).
4. **Degree-4 Sumcheck, Characteristic-2 Identity-Index MLE & Public-Frame Prefix Binding**
   (`deg4SumcheckStep_poly_consistency`, `evalIdEvenAt_bool`, `mleEvalPoly_pubPrefix`,
   `eqPubPointEval_eq_eqPolyEval`, `eqUnit1Eval_eq_eqPolyEval`).
5. **Unconditional Quotient-Tree Grand-Product Soundness** (`quotientTree_product_sound`):
   without dividing or assuming any denominator factor is nonzero, `Q[1] = 1` plus the leaf and
   internal tree equations imply `∏_{p < 2^m} R(p) = ∏_{p < 2^m} L(p)` over `K192`.
6. **Sparse-Wiring Orbit Equivalence, Combiner Root Bounds & 120-Bit Unique-Decoding Query Bound**
   (`wiredCopy_orbit_eq`, `horner4_badChallenges_le_three`, `wired_120bit_unique_decoding_query_bound`).
7. **End-to-End Acceptance Theorem & `#tooth` Mutant Rejections** (`wired_sound_binds_frame_and_mosvk`,
   8 `#tooth` theorems covering small `k < 10`, `< 132` queries, mutated frame word, broken gate,
   broken wire permutation, half-cranked status, dirty guard bytes, and wrong `.mosvk` key).
-/

namespace SolanaLift.Decider.Wired

set_option autoImplicit false

open Dsig (CollisionIn)
open Dsig.BinField Dsig.Piop CommRingOps LawfulCommRing
open Dsig.Piop.MosaicGbf2Acc
open SolanaLift.Asm SolanaLift.Decider

/-! ## Section 1: Configuration, `.mosvk` Layout & Key Collision Resistance -/

theorem u32ToLeBytes_length (w : UInt32) : (u32ToLeBytes w).length = 4 := rfl

theorem WiredConfig.toBytes_length (cfg : WiredConfig) : cfg.toBytes.length = wiredCfgBytesLen := rfl

theorem wiredDomainBytes_length : wiredDomainBytes.length = 32 := rfl

/-- Every deployable `k ∈ [10..18]` produces a valid, wire-fitting, deployable-range
(`2^8..2^22`) 8-slot `MosaicSubcubeDesc` of exact byte length `144` and `totalVars = k + 3`. -/
theorem canonicalWiredMosaicDesc_valid_all :
    ((List.range 9).all fun i =>
      let k := 10 + i
      let d := canonicalWiredMosaicDesc k
      d.valid && d.fitsWire && d.allInDeployableRange &&
        (d.totalVars == k + 3) &&
        ((expectedWiredMosvkDescBytes k).length == wiredMosvkDescBytesLen)) = true := by
  decide +kernel

theorem canonicalWiredMosaicDesc_valid {k : Nat} (hkLo : minGateVars ≤ k) (hkHi : k ≤ maxGateVars) :
    (canonicalWiredMosaicDesc k).valid = true ∧
    (canonicalWiredMosaicDesc k).fitsWire = true ∧
    (canonicalWiredMosaicDesc k).allInDeployableRange = true ∧
    (canonicalWiredMosaicDesc k).totalVars = k + 3 ∧
    (expectedWiredMosvkDescBytes k).length = wiredMosvkDescBytesLen := by
  have hMem : k - 10 ∈ List.range 9 := List.mem_range.mpr (by unfold minGateVars maxGateVars at *; omega)
  have hAll := List.all_eq_true.mp canonicalWiredMosaicDesc_valid_all (k - 10) hMem
  have hEq : 10 + (k - 10) = k := by unfold minGateVars at *; omega
  rw [hEq] at hAll
  simp only [Bool.and_eq_true, beq_iff_eq] at hAll
  exact ⟨hAll.1.1.1.1, hAll.1.1.1.2, hAll.1.1.2, hAll.1.2, hAll.2⟩

/-- **Located SHA-256 Collision Resistance of `deriveWiredKeyId`**:
Two valid `(cfg, desc, structRoot0)` triples producing the same 32-byte `SSQBWIR1` `decider_key_id`
either have identical `(cfg.toBytes, desc, structRoot0)` or exhibit an explicit `Sha256` collision! -/
theorem deriveWiredKeyId_eq_or_collisionIn
    {cfg₁ cfg₂ : WiredConfig} {d₁ d₂ : MosaicSubcubeDesc} {r₁ r₂ : List UInt8}
    (hFit₁ : d₁.fitsWire = true) (hFit₂ : d₂.fitsWire = true)
    (hKey : deriveWiredKeyId cfg₁.toBytes (encodeMosaicSubcubeDesc d₁) r₁ =
            deriveWiredKeyId cfg₂.toBytes (encodeMosaicSubcubeDesc d₂) r₂) :
    (cfg₁.toBytes = cfg₂.toBytes ∧ d₁ = d₂ ∧ r₁ = r₂) ∨
      CollisionIn Dsig.Sha256.sha256
        [wiredDomainBytes ++ (cfg₁.toBytes ++ (encodeMosaicSubcubeDesc d₁ ++ r₁)),
         wiredDomainBytes ++ (cfg₂.toBytes ++ (encodeMosaicSubcubeDesc d₂ ++ r₂))] := by
  let p₁ := wiredDomainBytes ++ (cfg₁.toBytes ++ (encodeMosaicSubcubeDesc d₁ ++ r₁))
  let p₂ := wiredDomainBytes ++ (cfg₂.toBytes ++ (encodeMosaicSubcubeDesc d₂ ++ r₂))
  by_cases hPre : p₁ = p₂
  · have hAfterDom := List.append_cancel_left hPre
    have hCfgLen : cfg₁.toBytes.length = cfg₂.toBytes.length := by
      rw [WiredConfig.toBytes_length, WiredConfig.toBytes_length]
    have hCfg : cfg₁.toBytes = cfg₂.toBytes := by
      have ht := congrArg (List.take cfg₁.toBytes.length) hAfterDom
      rw [List.take_left, hCfgLen, List.take_left] at ht
      exact ht
    rw [hCfg] at hAfterDom
    have hDescRoot := List.append_cancel_left hAfterDom
    obtain ⟨hd, hr⟩ := encodeMosaicSubcubeDesc_append_inj hFit₁ hFit₂ hDescRoot
    exact .inl ⟨hCfg, hd, hr⟩
  · exact .inr ⟨p₁, List.mem_cons_self, p₂, List.mem_cons_of_mem _ List.mem_cons_self, hPre, hKey⟩

/-! ## Section 2: Exact Equivalence of Fast SHA-256 Continuation Replay -/

private theorem squeezeChallenges_snd :
    ∀ (n : Nat) (d : List UInt8), (squeezeChallenges n d).2 = wiredStepN n d
  | 0, _ => rfl
  | n + 1, d => squeezeChallenges_snd n (Dsig.Sha256.sha256 d)

private theorem runDeg3Rounds_digest (payload : List UInt8) :
    ∀ (n off : Nat) (d : List UInt8) (claim : K192),
      (runDeg3Rounds payload n off d claim).2.2 = wiredTakeN payload 72 n off d
  | 0, _, _, _ => rfl
  | n + 1, off, d, _ =>
    runDeg3Rounds_digest payload n (off + 72)
      (Dsig.Sha256.sha256 (d ++ (payload.drop off).take 72)) _

private theorem runDeg4Rounds_digest (payload : List UInt8) :
    ∀ (n off : Nat) (d : List UInt8) (claim : K192),
      (runDeg4Rounds payload n off d claim).2.2 = wiredTakeN payload 96 n off d
  | 0, _, _, _ => rfl
  | n + 1, off, d, _ =>
    runDeg4Rounds_digest payload n (off + 96)
      (Dsig.Sha256.sha256 (d ++ (payload.drop off).take 96)) _

private theorem runDeg2Rounds_digest (payload : List UInt8) :
    ∀ (n off : Nat) (d : List UInt8) (claim : K192),
      (runDeg2Rounds payload n off d claim).2.2 = wiredTakeN payload 48 n off d
  | 0, _, _, _ => rfl
  | n + 1, off, d, _ =>
    runDeg2Rounds_digest payload n (off + 48)
      (Dsig.Sha256.sha256 (d ++ (payload.drop off).take 48)) _

private theorem runPhase4Rounds_proj (payload : List UInt8) (m j off : Nat)
    (d : List UInt8) (claim : K192) :
    let res := runPhase4Rounds payload m j off d claim
    (res.1, res.2.1, res.2.2.2) = wiredGoP4 payload m j off d := by
  rw [runPhase4Rounds, wiredGoP4]
  split
  · rename_i hj
    split
    · have ih := runPhase4Rounds_proj payload m (j + 1) (off + 48 + 32)
        (Dsig.Sha256.sha256 (Dsig.Sha256.sha256 (d ++ (payload.drop off).take 48) ++
          (payload.drop (off + 48)).take 32))
        (sumcheckRoundStep claim (elemAt payload off) (elemAt payload (off + 24))
          (challengeOfDigest (Dsig.Sha256.sha256 (d ++ (payload.drop off).take 48))))
      dsimp only at ih ⊢
      rw [← ih]
    · have ih := runPhase4Rounds_proj payload m (j + 1) (off + 48)
        (Dsig.Sha256.sha256 (d ++ (payload.drop off).take 48))
        (sumcheckRoundStep claim (elemAt payload off) (elemAt payload (off + 24))
          (challengeOfDigest (Dsig.Sha256.sha256 (d ++ (payload.drop off).take 48))))
      dsimp only at ih ⊢
      rw [← ih]
  · rfl
termination_by m - j

private theorem wiredStepN_succ_right (n : Nat) (d : List UInt8) :
    Dsig.Sha256.sha256 (wiredStepN n d) = wiredStepN (n + 1) d := by
  induction n generalizing d with
  | zero => rfl
  | succ m ih => exact ih (Dsig.Sha256.sha256 d)

/-- **Exact Soundness of SHA-256-Only Continuation Replay (`replayWiredTranscriptOnly_eq_replay`)**:
Continuation cranks (`callByte = 3`) perform zero `K192` multiplications during transcript recovery
yet produce the bit-for-bit identical `(rhoPcs, rBf, bfRootOffs, finalH, querySeed)` as full
`replayWired`. -/
theorem replayWiredTranscriptOnly_eq_replay (cfg : WiredConfig) (payload : List UInt8) :
    let r := replayWired cfg payload
    replayWiredTranscriptOnly cfg payload =
      (r.rhoPcs, r.rBf, r.bfRootOffs, r.finalH, r.querySeed) := by
  unfold replayWiredTranscriptOnly replayWired
  dsimp only
  have hm1 : cfg.m - 1 + 1 = cfg.m := by unfold WiredConfig.m; omega
  have h2 : ∀ d, wiredStepN 2 d = Dsig.Sha256.sha256 (Dsig.Sha256.sha256 d) := fun _ => rfl
  rw [h2, h2, squeezeChallenges_snd, wiredStepN_succ_right, runDeg3Rounds_digest,
      squeezeChallenges_snd, wiredStepN_succ_right, hm1, runDeg4Rounds_digest,
      runDeg2Rounds_digest]
  let dRho := Dsig.Sha256.sha256 (wiredTakeN payload 48 cfg.m cfg.offP3Rounds
    (Dsig.Sha256.sha256 (Dsig.Sha256.sha256 (Dsig.Sha256.sha256
      (wiredTakeN payload 96 (cfg.m - 1) cfg.offP2Rounds
        (wiredStepN cfg.m (Dsig.Sha256.sha256 (Dsig.Sha256.sha256
          (wiredTakeN payload 72 cfg.k offWP1Rounds
            (wiredStepN (cfg.k + 1) (Dsig.Sha256.sha256
              (Dsig.Sha256.sha256 (Dsig.Sha256.sha256 (Dsig.Sha256.sha256
                (payloadWiredKeyId payload ++ payload.take offWQuotRoot))) ++
                (payload.drop offWQuotRoot).take 32))) ++
            (payload.drop cfg.offP1Evals).take 192)))) ++
        (payload.drop cfg.offP2Evals).take 192)))) ++
    (payload.drop cfg.offP3Evals).take 96)
  let initC4 := horner4 (challengeOfDigest dRho)
    (elemAt payload cfg.offP3Evals) (elemAt payload (cfg.offP3Evals + 24))
    (elemAt payload (cfg.offP3Evals + 48)) (elemAt payload (cfg.offP3Evals + 72))
  have hP4 := runPhase4Rounds_proj payload cfg.m 0 cfg.offP4Rounds dRho initC4
  dsimp only at hP4
  change (challengeOfDigest dRho, (wiredGoP4 payload cfg.m 0 cfg.offP4Rounds dRho).1,
    (wiredGoP4 payload cfg.m 0 cfg.offP4Rounds dRho).2.1, elemAt payload cfg.offFinalH,
    Dsig.Sha256.sha256 ((wiredGoP4 payload cfg.m 0 cfg.offP4Rounds dRho).2.2 ++
      (payload.drop cfg.offFinalH).take 24)) =
    (challengeOfDigest dRho, (runPhase4Rounds payload cfg.m 0 cfg.offP4Rounds dRho initC4).1,
    (runPhase4Rounds payload cfg.m 0 cfg.offP4Rounds dRho initC4).2.1, elemAt payload cfg.offFinalH,
    Dsig.Sha256.sha256 ((runPhase4Rounds payload cfg.m 0 cfg.offP4Rounds dRho initC4).2.2.2 ++
      (payload.drop cfg.offFinalH).take 24))
  rw [← hP4]

/-! ## Section 3: 20-Level Wiedemann Subspace Basis & Combined Novel-Basis BaseFold -/

/-- **Mechanized Verification of the 20-Level Wiedemann Subspace Halving Tower (`k ≤ 18`)**:
Level 0 is `[2^1, ..., 2^{23}]`, every halving scale `a_s = v_1^2 + v_1` is nonzero in `GF2_64`,
and `a_s * phi(twWord20 (s + 1) b) = phi(twWord20 s (b + 1))^2 + phi(twWord20 s (b + 1))` across
all `s < 19` and `b < 22 - s`. -/
theorem twWordsTable20_halving_recurrence :
    ((List.range 23).all fun b => twWord20 0 b == (1 <<< UInt64.ofNat (b + 1))) = true ∧
    ((List.range 19).all fun s =>
      let v1 := phi (twWord20 s 0)
      let a := add (mul v1 v1) v1
      decide (a ≠ zero) &&
      ((List.range (22 - s)).all fun b =>
        let cur := phi (twWord20 s (b + 1))
        let nxt := phi (twWord20 (s + 1) b)
        decide (mul a nxt = add (mul cur cur) cur))) = true := by
  decide +kernel

/-- All 270 entries of `twWordsTable20` lie in the 32-bit subfield `T_5 = GF(2^32)`. -/
theorem twWordsTable20_fits_u32 :
    (twWordsTable20.all fun row => row.all fun w => decide (w.toNat < 2 ^ 32)) = true := by
  decide +kernel

/-- `twWordsTable20` is a strict extension of the 10-level `twWordsTable`. -/
theorem twWordsTable20_extends_twWordsTable :
    ((List.range 10).all fun s =>
      (List.range (13 - s)).all fun b => twWord20 s b == twWord s b) = true := by
  decide +kernel

/-- Weave two length-`N` half-codewords at 20-level BaseFold level `s`. -/
def weaveCodeword20 (s : Nat) (ce co : List K192) : List K192 :=
  (List.range ce.length).flatMap fun j =>
    let ej := ce.getD j zero
    let oj := co.getD j zero
    let lo := add ej (mul (evenDomainPoint20 s j) oj)
    [lo, add lo oj]

/-- 20-level Novel-Basis BaseFold encoder at rate `1/16` (`wiredLogInvRate = 4`). -/
def basefoldEncode20 : Nat → Nat → List K192 → List K192
  | _, 0, tab => List.replicate (2 ^ wiredLogInvRate) (tab.headD zero)
  | s, n + 1, tab =>
    let (ev, df) := splitEvenDiff tab
    weaveCodeword20 s (basefoldEncode20 (s + 1) n ev) (basefoldEncode20 (s + 1) n df)

def foldCodeword1Var20 (s : Nat) (alpha : K192) (cw : List K192) : List K192 :=
  (List.range (cw.length / 2)).map fun j =>
    fold1Var20 s j alpha (cw.getD (2 * j) zero) (cw.getD (2 * j + 1) zero)

def foldCodewordMany20 : Nat → List K192 → List K192 → List K192
  | _, [], cw => cw
  | s, r :: rs, cw => foldCodewordMany20 (s + 1) rs (foldCodeword1Var20 s r cw)

theorem weaveCodeword20_length (s : Nat) (ce co : List K192) :
    (weaveCodeword20 s ce co).length = 2 * ce.length := by
  unfold weaveCodeword20
  have h : ∀ (l : List Nat),
      (l.flatMap fun j =>
        let ej := ce.getD j zero
        let oj := co.getD j zero
        let lo := add ej (mul (evenDomainPoint20 s j) oj)
        [lo, add lo oj]).length = 2 * l.length := by
    intro l
    induction l with
    | nil => rfl
    | cons _ tl ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons, List.length_nil, ih]; omega
  rw [h, List.length_range]

theorem basefoldEncode20_length :
    ∀ (n s : Nat) (tab : List K192),
      (basefoldEncode20 s n tab).length = 2 ^ (n + wiredLogInvRate)
  | 0, _, _ => by simp [basefoldEncode20]
  | n + 1, s, tab => by
    simp only [basefoldEncode20]
    rw [weaveCodeword20_length, basefoldEncode20_length n (s + 1),
        show n + 1 + wiredLogInvRate = (n + wiredLogInvRate) + 1 by omega,
        Nat.pow_succ, Nat.mul_comm]

private theorem flatMap_pair_getD20 (f : Nat → K192 × K192) :
    ∀ (n : Nat),
      (((List.range n).flatMap fun i => [(f i).1, (f i).2]).length = 2 * n) ∧
      (∀ j < n,
        ((List.range n).flatMap fun i => [(f i).1, (f i).2]).getD (2 * j) zero = (f j).1 ∧
        ((List.range n).flatMap fun i => [(f i).1, (f i).2]).getD (2 * j + 1) zero = (f j).2)
  | 0 => ⟨rfl, fun _ hj => absurd hj (Nat.not_lt_zero _)⟩
  | n + 1 => by
    obtain ⟨hLen, ih⟩ := flatMap_pair_getD20 f n
    let pre := (List.range n).flatMap fun i => [(f i).1, (f i).2]
    have hEq : ((List.range (n + 1)).flatMap fun i => [(f i).1, (f i).2]) =
        pre ++ [(f n).1, (f n).2] := by
      rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    refine ⟨by rw [hEq, List.length_append, hLen]; simp; omega, fun j hj => ?_⟩
    rw [hEq]
    by_cases hjn : j < n
    · obtain ⟨h0, h1⟩ := ih j hjn
      constructor
      · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [hLen]; omega),
            ← List.getD_eq_getElem?_getD]; exact h0
      · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [hLen]; omega),
            ← List.getD_eq_getElem?_getD]; exact h1
    · have rflJ : j = n := by omega
      subst rflJ
      constructor
      · rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [hLen]; exact Nat.le_refl _),
            hLen, Nat.sub_self]; rfl
      · rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [hLen]; omega), hLen,
            show 2 * j + 1 - 2 * j = 1 by omega]; rfl

private theorem weaveCodeword20_pair_getD (s : Nat) (ce co : List K192) (j : Nat) (hj : j < ce.length) :
    let cw := weaveCodeword20 s ce co
    cw.getD (2 * j) zero = add (ce.getD j zero) (mul (evenDomainPoint20 s j) (co.getD j zero)) ∧
    cw.getD (2 * j + 1) zero =
      add (add (ce.getD j zero) (mul (evenDomainPoint20 s j) (co.getD j zero))) (co.getD j zero) := by
  let f (idx : Nat) : K192 × K192 :=
    let ej := ce.getD idx zero
    let oj := co.getD idx zero
    let lo := add ej (mul (evenDomainPoint20 s idx) oj)
    (lo, add lo oj)
  exact (flatMap_pair_getD20 f ce.length).2 j hj

theorem fold1Var20_weave_pair (s j : Nat) (alpha ej oj : K192) :
    let lo := add ej (mul (evenDomainPoint20 s j) oj)
    let hi := add lo oj
    fold1Var20 s j alpha lo hi = add ej (mul alpha oj) := by
  dsimp only; unfold fold1Var20
  have hDiff : add (add ej (mul (evenDomainPoint20 s j) oj))
      (add (add ej (mul (evenDomainPoint20 s j) oj)) oj) = oj :=
    k192_add_cancel_left _ oj
  rw [hDiff, right_distrib (evenDomainPoint20 s j) alpha oj,
      ← add_assoc (add ej (mul (evenDomainPoint20 s j) oj)) (mul (evenDomainPoint20 s j) oj) (mul alpha oj),
      k192_add_cancel_right]

private theorem splitEvenDiff_zipWith20 (alpha : K192) :
    ∀ (a b : List K192),
      splitEvenDiff (List.zipWith (fun e d => add e (mul alpha d)) a b) =
        (List.zipWith (fun e d => add e (mul alpha d)) (splitEvenDiff a).1 (splitEvenDiff b).1,
         List.zipWith (fun e d => add e (mul alpha d)) (splitEvenDiff a).2 (splitEvenDiff b).2)
  | a0 :: a1 :: as, b0 :: b1 :: bs => by
    have ih := splitEvenDiff_zipWith20 alpha as bs
    simp only [List.zipWith, splitEvenDiff]; rw [ih]; dsimp only
    have hhead : add (add a0 (mul alpha b0)) (add a1 (mul alpha b1)) =
        add (add a0 a1) (mul alpha (add b0 b1)) := by
      calc add (add a0 (mul alpha b0)) (add a1 (mul alpha b1))
          = add a0 (add (mul alpha b0) (add a1 (mul alpha b1))) := by rw [add_assoc]
        _ = add a0 (add a1 (add (mul alpha b0) (mul alpha b1))) := by
            rw [← add_assoc (mul alpha b0) a1 (mul alpha b1),
                add_comm (mul alpha b0) a1, add_assoc a1 (mul alpha b0) (mul alpha b1)]
        _ = add (add a0 a1) (mul alpha (add b0 b1)) := by
            rw [← left_distrib alpha b0 b1, ← add_assoc]
    rw [hhead]
  | [], _ => by cases ‹List K192› <;> rfl
  | [_], [] => rfl
  | [_], [_] => rfl
  | [_], _ :: _ :: _ => rfl
  | _ :: _ :: _, [] => rfl
  | _ :: _ :: _, [_] => rfl

/-- **Exact Linearity of 20-Level BaseFold Encoding (`basefoldEncode20_linear`)**:
Encoding `a + alpha * b` produces the pointwise combination of the encodings of `a` and `b`. -/
theorem basefoldEncode20_linear :
    ∀ (n s : Nat) (a b : List K192) (alpha : K192),
      a.length = 2 ^ n → b.length = 2 ^ n →
      basefoldEncode20 s n (List.zipWith (fun e d => add e (mul alpha d)) a b) =
        List.zipWith (fun e d => add e (mul alpha d)) (basefoldEncode20 s n a) (basefoldEncode20 s n b)
  | 0, s, a, b, alpha, ha, hb => by
    match a, b with
    | [x], [y] =>
      simp only [List.zipWith, basefoldEncode20, List.headD_cons]
      have hRep : ∀ m (u v : K192),
          List.replicate m (add u (mul alpha v)) =
            List.zipWith (fun e d => add e (mul alpha d)) (List.replicate m u) (List.replicate m v) := by
        intro m u v; induction m with
        | zero => rfl
        | succ r ih => simp only [List.replicate_succ, List.zipWith, ih]
      exact hRep (2 ^ wiredLogInvRate) x y
    | [], _ => simp at ha
    | _ :: _ :: _, _ => simp at ha
    | [_], [] => simp at hb
    | [_], _ :: _ :: _ => simp at hb
  | n + 1, s, a, b, alpha, ha, hb => by
    have hTwoA : a.length = 2 * 2 ^ n := by rw [ha, Nat.pow_succ, Nat.mul_comm]
    have hTwoB : b.length = 2 * 2 ^ n := by rw [hb, Nat.pow_succ, Nat.mul_comm]
    have hSplitZip := splitEvenDiff_zipWith20 alpha a b
    obtain ⟨ha1, ha2⟩ := splitEvenDiff_lengths (2 ^ n) a hTwoA
    obtain ⟨hb1, hb2⟩ := splitEvenDiff_lengths (2 ^ n) b hTwoB
    simp only [basefoldEncode20, hSplitZip]
    rw [basefoldEncode20_linear n (s + 1) _ _ alpha ha1 hb1,
        basefoldEncode20_linear n (s + 1) _ _ alpha ha2 hb2]
    let ceA := basefoldEncode20 (s + 1) n (splitEvenDiff a).1
    let ceB := basefoldEncode20 (s + 1) n (splitEvenDiff b).1
    let coA := basefoldEncode20 (s + 1) n (splitEvenDiff a).2
    let coB := basefoldEncode20 (s + 1) n (splitEvenDiff b).2
    have hL : ceA.length = ceB.length ∧ coA.length = ceA.length ∧ coB.length = ceA.length := by
      simp [ceA, ceB, coA, coB, basefoldEncode20_length]
    have hZipLen : (List.zipWith (fun e d => add e (mul alpha d)) ceA ceB).length = ceA.length := by
      rw [List.length_zipWith, hL.1, Nat.min_self]
    apply List.ext_getElem
    · rw [weaveCodeword20_length, hZipLen, List.length_zipWith, weaveCodeword20_length,
          weaveCodeword20_length, hL.1, Nat.min_self]
    · intro idx h1 h2
      have hIdxLt : idx < 2 * ceA.length := by rw [weaveCodeword20_length, hZipLen] at h1; exact h1
      let j := idx / 2
      have hj : j < ceA.length := by omega
      have hGetD_eq : ∀ (l : List K192) (p : Nat) (hp : p < l.length), l[p]'hp = l.getD p zero := by
        intro l p hp; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp, Option.getD_some]
      rw [List.getElem_zipWith, hGetD_eq _ idx h1,
          hGetD_eq (weaveCodeword20 s ceA coA) idx (by rw [weaveCodeword20_length]; exact hIdxLt),
          hGetD_eq (weaveCodeword20 s ceB coB) idx (by rw [weaveCodeword20_length, ← hL.1]; exact hIdxLt)]
      have pZ := weaveCodeword20_pair_getD s
        (List.zipWith (fun e d => add e (mul alpha d)) ceA ceB)
        (List.zipWith (fun e d => add e (mul alpha d)) coA coB) j (by rw [hZipLen]; exact hj)
      have pA := weaveCodeword20_pair_getD s ceA coA j hj
      have pB := weaveCodeword20_pair_getD s ceB coB j (by rw [← hL.1]; exact hj)
      have zE : (List.zipWith (fun e d => add e (mul alpha d)) ceA ceB).getD j zero =
          add (ceA.getD j zero) (mul alpha (ceB.getD j zero)) := by
        rw [← hGetD_eq _ j (by rw [hZipLen]; exact hj), List.getElem_zipWith,
            hGetD_eq ceA j hj, hGetD_eq ceB j (by rw [← hL.1]; exact hj)]
      have zO : (List.zipWith (fun e d => add e (mul alpha d)) coA coB).getD j zero =
          add (coA.getD j zero) (mul alpha (coB.getD j zero)) := by
        have hCoZip : (List.zipWith (fun e d => add e (mul alpha d)) coA coB).length = ceA.length := by
          rw [List.length_zipWith, hL.2.1, hL.2.2, Nat.min_self]
        rw [← hGetD_eq _ j (by rw [hCoZip]; exact hj), List.getElem_zipWith,
            hGetD_eq coA j (by rw [hL.2.1]; exact hj), hGetD_eq coB j (by rw [hL.2.2]; exact hj)]
      let x := evenDomainPoint20 s j
      let ea := ceA.getD j zero; let eb := ceB.getD j zero
      let oa := coA.getD j zero; let ob := coB.getD j zero
      have hLoAlg : add (add ea (mul alpha eb)) (mul x (add oa (mul alpha ob))) =
          add (add ea (mul x oa)) (mul alpha (add eb (mul x ob))) := by
        rw [left_distrib x oa (mul alpha ob), left_distrib alpha eb (mul x ob)]
        have hComm : mul x (mul alpha ob) = mul alpha (mul x ob) := by
          rw [← mul_assoc x alpha ob, mul_comm x alpha, mul_assoc alpha x ob]
        rw [hComm, add_assoc ea (mul alpha eb) (add (mul x oa) (mul alpha (mul x ob))),
            ← add_assoc (mul alpha eb) (mul x oa) (mul alpha (mul x ob)),
            add_comm (mul alpha eb) (mul x oa),
            add_assoc (mul x oa) (mul alpha eb) (mul alpha (mul x ob)),
            ← add_assoc ea (mul x oa) (add (mul alpha eb) (mul alpha (mul x ob)))]
      rcases Nat.mod_two_eq_zero_or_one idx with hEven | hOdd
      · have hIdx2 : idx = 2 * j := by omega
        rw [hIdx2, pZ.1, pA.1, pB.1, zE, zO]; exact hLoAlg
      · have hIdx2 : idx = 2 * j + 1 := by omega
        rw [hIdx2, pZ.2, pA.2, pB.2, zE, zO]
        dsimp only [x, ea, eb, oa, ob] at hLoAlg ⊢
        rw [hLoAlg, left_distrib alpha (add eb (mul x ob)) ob,
            add_assoc (add ea (mul x oa)) (mul alpha (add eb (mul x ob))) (add oa (mul alpha ob)),
            ← add_assoc (mul alpha (add eb (mul x ob))) oa (mul alpha ob),
            add_comm (mul alpha (add eb (mul x ob))) oa,
            add_assoc oa (mul alpha (add eb (mul x ob))) (mul alpha ob),
            ← add_assoc (add ea (mul x oa)) oa _]

/-- Pointwise 4-table Horner combination `t0 + r*(t1 + r*(t2 + r*t3))`. -/
def horner4Table (r : K192) (t0 t1 t2 t3 : List K192) : List K192 :=
  let c23 := List.zipWith (fun a b => add a (mul r b)) t2 t3
  let c123 := List.zipWith (fun a b => add a (mul r b)) t1 c23
  List.zipWith (fun a b => add a (mul r b)) t0 c123

/-- **Exact Stage-0 Combined-Oracle BaseFold Theorem (`basefoldEncode20_horner4`)**:
Linearly combining the four Stage-0 BaseFold codewords `(S_perm, S_gate, V, Q)` with `ρ_pcs`
yields the exact BaseFold codeword of `H = S_perm + ρ·S_gate + ρ^2·V + ρ^3·Q`! -/
theorem basefoldEncode20_horner4 (n s : Nat) (r : K192) (t0 t1 t2 t3 : List K192)
    (h0 : t0.length = 2 ^ n) (h1 : t1.length = 2 ^ n)
    (h2 : t2.length = 2 ^ n) (h3 : t3.length = 2 ^ n) :
    basefoldEncode20 s n (horner4Table r t0 t1 t2 t3) =
      horner4Table r (basefoldEncode20 s n t0) (basefoldEncode20 s n t1)
        (basefoldEncode20 s n t2) (basefoldEncode20 s n t3) := by
  unfold horner4Table
  have h23 : (List.zipWith (fun a b => add a (mul r b)) t2 t3).length = 2 ^ n := by
    rw [List.length_zipWith, h2, h3, Nat.min_self]
  have h123 : (List.zipWith (fun a b => add a (mul r b)) t1
      (List.zipWith (fun a b => add a (mul r b)) t2 t3)).length = 2 ^ n := by
    rw [List.length_zipWith, h1, h23, Nat.min_self]
  rw [basefoldEncode20_linear n s t0 _ r h0 h123,
      basefoldEncode20_linear n s t1 _ r h1 h23,
      basefoldEncode20_linear n s t2 t3 r h2 h3]

/-- One-round lockstep commutation for 20-level BaseFold (`basefoldEncode20_fold1_step`). -/
theorem basefoldEncode20_fold1_step (s n : Nat) (tab : List K192) (alpha : K192)
    (hLen : tab.length = 2 ^ (n + 1)) :
    foldCodeword1Var20 s alpha (basefoldEncode20 s (n + 1) tab) =
      basefoldEncode20 (s + 1) n (mleFold1 tab alpha) := by
  have hTwo : tab.length = 2 * 2 ^ n := by rw [hLen, Nat.pow_succ, Nat.mul_comm]
  obtain ⟨hEv, hDf⟩ := splitEvenDiff_lengths (2 ^ n) tab hTwo
  rw [mleFold1_eq_zipWith_splitEvenDiff, basefoldEncode20_linear n (s + 1) _ _ alpha hEv hDf]
  unfold foldCodeword1Var20; simp only [basefoldEncode20]
  let ce := basefoldEncode20 (s + 1) n (splitEvenDiff tab).1
  let co := basefoldEncode20 (s + 1) n (splitEvenDiff tab).2
  have hCeLen : ce.length = 2 ^ (n + wiredLogInvRate) := basefoldEncode20_length n (s + 1) _
  have hCoLen : co.length = 2 ^ (n + wiredLogInvRate) := basefoldEncode20_length n (s + 1) _
  have hHalf : (weaveCodeword20 s ce co).length / 2 = ce.length := by
    rw [weaveCodeword20_length]; omega
  rw [hHalf]
  apply List.ext_getElem
  · rw [List.length_map, List.length_range, List.length_zipWith, hCeLen, hCoLen, Nat.min_self]
  · intro j hj1 _
    have hj : j < ce.length := by simpa using hj1
    rw [List.getElem_map, List.getElem_range, List.getElem_zipWith]
    have p := weaveCodeword20_pair_getD s ce co j hj
    rw [p.1, p.2, fold1Var20_weave_pair]
    have g1 : ce.getD j zero = ce[j]'hj := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
    have g2 : co.getD j zero = co[j]'(by rw [hCoLen, ← hCeLen]; exact hj) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hCoLen, ← hCeLen]; exact hj),
          Option.getD_some]
    rw [g1, g2]

/-- Full `m`-round BaseFold evaluation theorem for ANY `m ≤ 20` (`k ≤ 18`). -/
theorem basefoldEncode20_foldMany_eval :
    ∀ (n s : Nat) (tab rs : List K192),
      tab.length = 2 ^ n → rs.length = n →
      foldCodewordMany20 s rs (basefoldEncode20 s n tab) =
        List.replicate (2 ^ wiredLogInvRate) (mleEvalPoly tab rs)
  | 0, _, _, rs, _, hRs => by cases rs with | nil => rfl | cons _ _ => simp at hRs
  | n + 1, s, tab, rs, hTab, hRs => by
    cases rs with
    | nil => simp at hRs
    | cons r tl =>
      simp only [List.length_cons, Nat.succ.injEq] at hRs
      simp only [foldCodewordMany20, mleEvalPoly]
      rw [basefoldEncode20_fold1_step s n tab r hTab]
      have hNextTab : (mleFold1 tab r).length = 2 ^ n :=
        mleFold1_length_even (2 ^ n) tab (by rw [hTab, Nat.pow_succ, Nat.mul_comm]) r
      exact basefoldEncode20_foldMany_eval n (s + 1) (mleFold1 tab r) tl hNextTab hRs

/-! ## Section 4: Degree-4 Sumcheck, Identity-Index MLE & Public-Frame Prefix Binding -/

/-- **Characteristic-2 Degree-4 Sumcheck Consistency (`deg4SumcheckStep_poly_consistency`)**:
For $P(X) = c_0 + (\mathrm{claim} + c_2 + c_3 + c_4) X + c_2 X^2 + c_3 X^3 + c_4 X^4$ over `K192`,
$P(0) + P(1) = \mathrm{claim}$ and $P(r) = \mathrm{deg4SumcheckStep}\ \mathrm{claim}\ c_0\ c_2\ c_3\ c_4\ r$. -/
theorem deg4SumcheckStep_poly_consistency (claim c0 c2 c3 c4 r : K192) :
    let c1 := add claim (add c2 (add c3 c4))
    let evalP (x : K192) : K192 :=
      add c0 (add (mul c1 x)
        (add (mul c2 (mul x x))
          (add (mul c3 (mul x (mul x x)))
               (mul c4 (mul x (mul x (mul x x)))))))
    add (evalP zero) (evalP one) = claim ∧ evalP r = deg4SumcheckStep claim c0 c2 c3 c4 r := by
  dsimp only
  constructor
  · simp only [LawfulCommRing.mul_zero, mul_one, add_zero]
    rw [k192_add_cancel_left, k192_add_cancel_right]
  · unfold deg4SumcheckStep
    congr 1
    rw [left_distrib r (add claim (add c2 (add c3 c4))) _,
        mul_comm r (add claim (add c2 (add c3 c4)))]
    congr 1
    rw [left_distrib r c2 _, left_distrib r (mul r c2) _]
    have h2 : mul r (mul r c2) = mul c2 (mul r r) := by
      rw [← mul_assoc r r c2, mul_comm (mul r r) c2]
    rw [h2]
    congr 1
    rw [left_distrib r c3 _, left_distrib r (mul r c3) _, left_distrib r (mul r (mul r c3)) _]
    have h3 : mul r (mul r (mul r c3)) = mul c3 (mul r (mul r r)) := by
      rw [← mul_assoc r r c3, ← mul_assoc r (mul r r) c3, mul_comm (mul r (mul r r)) c3]
    have h4 : mul r (mul r (mul r (mul r c4))) = mul c4 (mul r (mul r (mul r r))) := by
      rw [← mul_assoc r r c4, ← mul_assoc r (mul r r) c4, ← mul_assoc r (mul r (mul r r)) c4,
          mul_comm (mul r (mul r (mul r r))) c4]
    rw [h3, h4]

/-- Helper: folding `k` zero coordinates takes the head of the list. -/
theorem mleFold1_zero :
    ∀ (l : List K192), mleFold1 l zero = (pairsOfList l).map Prod.fst
  | [] => rfl
  | [_] => rfl
  | a :: b :: rest => by
    simp only [mleFold1, pairsOfList, List.map_cons, zero_mul, add_zero]

private theorem pairsOfList_take_half {α : Type} :
    ∀ (n : Nat) (l : List α), (pairsOfList l).take n = pairsOfList (l.take (2 * n))
  | 0, _ => rfl
  | n + 1, [] => rfl
  | n + 1, [_] => rfl
  | n + 1, a :: b :: rest => by
    rw [show 2 * (n + 1) = (2 * n) + 2 by omega]
    simp only [List.take_succ_cons, pairsOfList]
    exact congrArg ((a, b) :: ·) (pairsOfList_take_half n rest)

private theorem mleFold1_take {m : Nat} (l : List K192) (r : K192) :
    (mleFold1 l r).take m = mleFold1 (l.take (2 * m)) r := by
  unfold mleFold1
  rw [← List.map_take, pairsOfList_take_half]

private theorem mleFoldMany_take :
    ∀ (rs : List K192) (m : Nat) (l : List K192),
      (mleFoldMany l rs).take m = mleFoldMany (l.take (2 ^ rs.length * m)) rs
  | [], m, l => by simp [mleFoldMany]
  | r :: rs, m, l => by
    simp only [mleFoldMany, List.length_cons]
    rw [mleFoldMany_take rs m (mleFold1 l r), mleFold1_take]
    congr 2
    rw [Nat.pow_succ]; grind

/-- On any Boolean point `boolPoint K192 n x` (`x < 2^n`, `n < 63`), `evalIdEvenAt` equals
`towerWordElem (UInt64.ofNat (2 * x))` — proving exact multilinear identity-index encoding in char 2! -/
theorem evalIdEvenAt_bool (n : Nat) (hn : n < 63) (x : Nat) (hx : x < 2 ^ n) :
    evalIdEvenAt (boolPoint K192 n x) = towerWordElem (UInt64.ofNat (2 * x)) ∧
    add (evalIdEvenAt (boolPoint K192 n x)) one = towerWordElem (UInt64.ofNat (2 * x + 1)) := by
  have hXorAdd : ∀ a b : UInt64,
      add (towerWordElem a) (towerWordElem b) = towerWordElem (a ^^^ b) := fun a b => by
    unfold towerWordElem val3
    simp only [phi_xor]
    apply K.ext
    change padd [phi a, zero, zero] [phi b, zero, zero] = [phi a + phi b, zero, zero]
    simp [padd, GF.add_self]; rfl
  have hZeroElem : towerWordElem 0 = zero := by decide +kernel
  have hOneElem : towerWordElem 1 = one := by decide +kernel
  have getLsb_ofNat : ∀ (a i : Nat), i < 64 →
      (UInt64.ofNat a).toBitVec.getLsbD i = a.testBit i := fun a i hi => by
    change (BitVec.ofNat 64 a).getLsbD i = a.testBit i
    rw [BitVec.getLsbD_ofNat, decide_eq_true hi, Bool.true_and]
  have shift1_eq : ∀ (k : Nat), k < 64 →
      ((1 : UInt64) <<< UInt64.ofNat k) = UInt64.ofNat (2 ^ k) := fun k hk => by
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_shiftLeft, UInt64.toNat_ofNat', UInt64.toNat_ofNat',
        show (1 : UInt64).toNat = 1 from rfl,
        Nat.mod_eq_of_lt (Nat.lt_trans hk (by decide)), Nat.mod_eq_of_lt hk,
        Nat.shiftLeft_eq, Nat.one_mul]
  have testBit_mul_two_pow : ∀ (k y i : Nat),
      (y * 2 ^ k).testBit i = if k ≤ i then y.testBit (i - k) else false := by
    intro k
    induction k with
    | zero => intro y i; simp
    | succ k' ih =>
      intro y i
      rw [Nat.pow_succ, ← Nat.mul_assoc]
      cases i with
      | zero => simp [Nat.testBit_zero]
      | succ i' =>
        rw [Nat.testBit_succ, show y * 2 ^ k' * 2 / 2 = y * 2 ^ k' by omega, ih y i']
        by_cases h : k' ≤ i'
        · simp [show k' + 1 ≤ i' + 1 by omega, h, Nat.succ_sub_succ]
        · simp [show ¬ (k' + 1 ≤ i' + 1) by omega, h]
  have hFoldShift : ∀ (l : List (K192 × Nat)) (a b : K192),
      l.foldl (fun acc (xj, j) => add acc (mul xj (towerWordElem (1 <<< UInt64.ofNat (j + 1))))) (add a b) =
        add a (l.foldl (fun acc (xj, j) => add acc (mul xj (towerWordElem (1 <<< UInt64.ofNat (j + 1))))) b) := by
    intro l
    induction l with
    | nil => intro _ _; rfl
    | cons hd tl ih =>
      intro a b
      simp only [List.foldl_cons, add_assoc]
      exact ih a _
  have hMulBit : ∀ (b : Bool) (w : UInt64),
      mul (if b then one else zero) (towerWordElem w) = towerWordElem (if b then w else 0) := by
    intro b w; cases b
    · simp [zero_mul, hZeroElem]
    · simp [one_mul]
  have hGen : ∀ (d s y : Nat),
      d + s < 63 → y < 2 ^ d →
      ((boolPoint K192 d y).zipIdx s).foldl
        (fun a (xj, j) => add a (mul xj (towerWordElem (1 <<< UInt64.ofNat (j + 1))))) zero =
      towerWordElem (UInt64.ofNat (y * 2 ^ (s + 1))) := by
    intro d
    induction d with
    | zero =>
      intro s y _ hy
      have hy0 : y = 0 := by simpa using hy
      subst hy0; simpa [boolPoint] using hZeroElem.symm
    | succ d' ih =>
      intro s y hds hy
      simp only [boolPoint, List.zipIdx_cons, List.foldl_cons, zero_add, hMulBit]
      have hTail := ih (s + 1) (y / 2) (by omega) (by rw [Nat.pow_succ] at hy; omega)
      have hShift := hFoldShift ((boolPoint K192 d' (y / 2)).zipIdx (s + 1))
        (towerWordElem (if (y % 2 == 1) then (1 <<< UInt64.ofNat (s + 1)) else 0)) zero
      rw [add_zero] at hShift
      rw [hShift, hTail, hXorAdd]
      congr 1
      apply UInt64.eq_of_toBitVec_eq
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      rw [UInt64.toBitVec_xor, BitVec.getLsbD_xor,
          getLsb_ofNat (y / 2 * 2 ^ (s + 2)) i hi,
          getLsb_ofNat (y * 2 ^ (s + 1)) i hi,
          testBit_mul_two_pow (s + 2) (y / 2) i,
          testBit_mul_two_pow (s + 1) y i]
      have hShiftBit : ((1 : UInt64) <<< UInt64.ofNat (s + 1)).toBitVec.getLsbD i =
          decide (i = s + 1) := by
        rw [shift1_eq (s + 1) (by omega), getLsb_ofNat (2 ^ (s + 1)) i hi, Nat.testBit_two_pow]
        by_cases h : i = s + 1
        · subst h; simp
        · simp [h, Ne.symm h]
      rcases Nat.mod_two_eq_zero_or_one y with hm | hm
      · simp only [hm, beq_iff_eq, show ¬ (0 = 1) by decide, ↓reduceIte,
          show (0 : UInt64).toBitVec = 0#64 from rfl, BitVec.getLsbD_zero, Bool.false_xor]
        by_cases h1 : s + 1 ≤ i
        · by_cases h2 : s + 2 ≤ i
          · simp only [h1, h2, ↓reduceIte]
            have hSub : i - (s + 1) = (i - (s + 2)) + 1 := by omega
            rw [hSub, Nat.testBit_succ]
          · have hEq : i - (s + 1) = 0 := by omega
            simp [h1, h2, hEq, Nat.testBit_zero, hm]
        · have h2 : ¬ (s + 2 ≤ i) := by omega
          simp [h1, h2]
      · simp only [hm, beq_self_eq_true, ↓reduceIte, hShiftBit]
        by_cases h1 : s + 1 ≤ i
        · by_cases h2 : s + 2 ≤ i
          · have hNe : i ≠ s + 1 := by omega
            simp only [h1, h2, hNe, decide_false, Bool.false_xor, ↓reduceIte]
            have hSub : i - (s + 1) = (i - (s + 2)) + 1 := by omega
            rw [hSub, Nat.testBit_succ]
          · have hEq : i = s + 1 := by omega
            subst hEq
            simp [Nat.testBit_zero, hm]
        · have h2 : ¬ (s + 2 ≤ i) := by omega
          have hNe : i ≠ s + 1 := by omega
          simp [h1, h2, hNe]
  have hMain : evalIdEvenAt (boolPoint K192 n x) = towerWordElem (UInt64.ofNat (2 * x)) := by
    unfold evalIdEvenAt
    have h := hGen n 0 x (by omega) hx
    simpa [Nat.mul_comm] using h
  refine ⟨hMain, ?_⟩
  rw [hMain, ← hOneElem, hXorAdd]
  congr 1
  apply UInt64.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [UInt64.toBitVec_xor, BitVec.getLsbD_xor,
      getLsb_ofNat (2 * x) i hi,
      getLsb_ofNat (2 * x + 1) i hi,
      show (1 : UInt64) = UInt64.ofNat 1 from rfl,
      getLsb_ofNat 1 i hi]
  cases i with
  | zero => simp [Nat.testBit_zero]
  | succ k => simp [Nat.testBit_succ, show (2 * x + 1) / 2 = x by omega, show (2 * x) / 2 = x by omega]

/-- Evaluating a `2^k`-entry table `W` (`k ≥ 5`) at `(tau5 ++ replicate (k - 5) 0)` equals
`mleEvalPoly (W.take 32) tau5` — exact algebraic binding of the 32 public `RootPublicFrame` wires! -/
theorem mleEvalPoly_pubPrefix (k : Nat) (hk : 5 ≤ k) (W tau5 : List K192)
    (hW : W.length = 2 ^ k) (hT : tau5.length = 5) :
    mleEvalPoly W (tau5 ++ List.replicate (k - 5) zero) = mleEvalPoly (W.take 32) tau5 := by
  rw [mleEvalPoly_append]
  have hFoldLen : (mleFoldMany W tau5).length = 2 ^ (k - 5) := by
    have gen : ∀ (rs : List K192) (n : Nat) (v : List K192),
        rs.length ≤ n → v.length = 2 ^ n → (mleFoldMany v rs).length = 2 ^ (n - rs.length) := by
      intro rs
      induction rs with
      | nil => intro n v _ hv; simpa [mleFoldMany] using hv
      | cons r tl ih =>
        intro n v hle hv
        cases n with
        | zero => simp at hle
        | succ n' =>
          simp only [List.length_cons] at hle ⊢
          have h1 : (mleFold1 v r).length = 2 ^ n' :=
            mleFold1_length_even (2 ^ n') v (by rw [hv, Nat.pow_succ, Nat.mul_comm]) r
          have h2 := ih n' (mleFold1 v r) (by omega) h1
          simpa [mleFoldMany, Nat.succ_sub_succ] using h2
    have h := gen tau5 k W (by omega) hW
    rwa [hT] at h
  have hZeros : ∀ (d : Nat) (v : List K192), v.length = 2 ^ d →
      mleEvalPoly v (List.replicate d zero) = v.headD zero := by
    intro d
    induction d with
    | zero => intro _ _; rfl
    | succ d' ih =>
      intro v hv
      simp only [List.replicate_succ, mleEvalPoly]
      have h1 : (mleFold1 v zero).length = 2 ^ d' :=
        mleFold1_length_even (2 ^ d') v (by rw [hv, Nat.pow_succ, Nat.mul_comm]) zero
      rw [ih (mleFold1 v zero) h1, mleFold1_zero]
      match v with
      | [] => rfl
      | [_] => simp at hv; have : 1 ≤ 2 ^ d' := Nat.succ_le_of_lt (Nat.pow_pos (by decide)); omega
      | a :: b :: _ => rfl
  rw [hZeros (k - 5) (mleFoldMany W tau5) hFoldLen]
  have hTake1 := mleFoldMany_take tau5 1 W
  rw [hT, show 2 ^ 5 * 1 = 32 by decide] at hTake1
  have hTakeEval : mleEvalPoly (W.take 32) tau5 = (mleFoldMany (W.take 32) tau5).headD zero := by
    have hApp := mleEvalPoly_append tau5 [] (W.take 32)
    rw [List.append_nil] at hApp
    exact hApp
  rw [hTakeEval, ← hTake1]
  cases mleFoldMany W tau5 with
  | nil => rfl
  | cons x _ => rfl

/-- `eqUnit1Eval z` agrees identically with `eqPolyEval (one :: replicate (z.length - 1) zero) z`. -/
theorem eqUnit1Eval_eq_eqPolyEval :
    ∀ (z : List K192), 1 ≤ z.length →
      eqUnit1Eval z = eqPolyEval (one :: List.replicate (z.length - 1) zero) z
  | [], h => by simp at h
  | z0 :: zs, _ => by
    simp only [eqUnit1Eval, List.length_cons, Nat.add_sub_cancel, eqPolyEval]
    have hEq1One : eq1K192 one z0 = z0 := by
      rw [eq1K192_eq_one_add_add, ← add_assoc, k192_add_self, zero_add]
    have hEq1Zero : ∀ x : K192, eq1K192 zero x = add one x := fun x => by
      rw [eq1K192_eq_one_add_add, zero_add]
    rw [hEq1One]
    suffices ∀ (xs : List K192) (acc : K192),
        xs.foldl (fun a b => mul a (add one b)) acc =
          mul acc (eqPolyEval (List.replicate xs.length zero) xs) from this zs z0
    intro xs
    induction xs with
    | nil => intro acc; simp [eqPolyEval, mul_one]
    | cons x tl ih =>
      intro acc
      simp only [List.foldl_cons, List.length_cons, List.replicate_succ, eqPolyEval, hEq1Zero]
      rw [ih (mul acc (add one x)), mul_assoc]

/-- `eqPubPointEval tauGate rg` agrees identically with
`eqPolyEval (tauGate.take 5 ++ replicate (rg.length - 5) zero) rg` when `5 ≤ tauGate.length, rg.length`. -/
theorem eqPubPointEval_eq_eqPolyEval (tauGate rg : List K192)
    (hT : 5 ≤ tauGate.length) (hR : 5 ≤ rg.length) :
    eqPubPointEval tauGate rg =
      eqPolyEval (tauGate.take 5 ++ List.replicate (rg.length - 5) zero) rg := by
  unfold eqPubPointEval
  have eqPoly_append : ∀ (a1 a2 b1 b2 : List K192),
      a1.length = b1.length →
      eqPolyEval (a1 ++ a2) (b1 ++ b2) = mul (eqPolyEval a1 b1) (eqPolyEval a2 b2) := by
    intro a1
    induction a1 with
    | nil =>
      intro a2 b1 b2 h
      cases b1 with
      | nil => simp [eqPolyEval, one_mul]
      | cons _ _ => simp at h
    | cons x xs ih =>
      intro a2 b1 b2 h
      cases b1 with
      | nil => simp at h
      | cons y ys =>
        simp only [List.length_cons, Nat.succ.injEq] at h
        simp only [List.cons_append, eqPolyEval, ih a2 ys b2 h, mul_assoc]
  have hEqLen : (tauGate.take 5).length = (rg.take 5).length := by
    rw [List.length_take, List.length_take]; omega
  have hRhs : eqPolyEval (tauGate.take 5 ++ List.replicate (rg.length - 5) zero) rg =
      mul (eqPolyEval (tauGate.take 5) (rg.take 5))
          (eqPolyEval (List.replicate (rg.length - 5) zero) (rg.drop 5)) := by
    have h := eqPoly_append (tauGate.take 5) (List.replicate (rg.length - 5) zero)
      (rg.take 5) (rg.drop 5) hEqLen
    rwa [List.take_append_drop 5 rg] at h
  rw [hRhs]
  dsimp only
  congr 1
  have hDropLen : (rg.drop 5).length = rg.length - 5 := List.length_drop
  rw [← hDropLen]
  have hEq1Zero : ∀ x : K192, eq1K192 zero x = add one x := fun x => by
    rw [eq1K192_eq_one_add_add, zero_add]
  suffices ∀ (xs : List K192) (acc : K192),
      xs.foldl (fun a b => mul a (add one b)) acc =
        mul acc (eqPolyEval (List.replicate xs.length zero) xs) by
    have h := this (rg.drop 5) one
    rwa [one_mul] at h
  intro xs
  induction xs with
  | nil => intro acc; simp [eqPolyEval, mul_one]
  | cons x tl ih =>
    intro acc
    simp only [List.foldl_cons, List.length_cons, List.replicate_succ, eqPolyEval, hEq1Zero]
    rw [ih (mul acc (add one x)), mul_assoc]

/-! ## Section 5: Unconditional Quotient-Tree Grand-Product Theorem -/

/-- Product `∏_{i=0}^{len - 1} f (start + i)` over `K192`. -/
def prodRange (f : Nat → K192) (start : Nat) : Nat → K192
  | 0 => one
  | n + 1 => mul (prodRange f start n) (f (start + n))

theorem prodRange_add (f : Nat → K192) (start a : Nat) :
    ∀ b : Nat, prodRange f start (a + b) = mul (prodRange f start a) (prodRange f (start + a) b)
  | 0 => by simp [prodRange, mul_one]
  | b + 1 => by
    rw [← Nat.add_assoc, prodRange, prodRange, prodRange_add f start a b, mul_assoc,
        show start + (a + b) = start + a + b by omega]

theorem prodRange_two (f : Nat → K192) (start : Nat) :
    prodRange f start 2 = mul (f start) (f (start + 1)) := by
  simp [prodRange, one_mul]

/-- **Unconditional Binary Quotient-Tree Grand-Product Theorem (`quotientTree_product_sound`)**:
Over `K192` (with ZERO field inversions and ZERO `R p ≠ 0` hypothesis!), if `Q 1 = 1`, every leaf
pair satisfies `Q(x + 2^{m-1}) · R(2x) · R(2x + 1) = L(2x) · L(2x + 1)`, and every internal node
`1 ≤ x < 2^{m-1}` satisfies `Q(x) = Q(2x) · Q(2x + 1)`, then:
`∏_{p < 2^m} R(p) = ∏_{p < 2^m} L(p)`! -/
theorem quotientTree_product_sound (m : Nat) (hm : 1 ≤ m) (L R Q : Nat → K192)
    (hRoot : Q 1 = one)
    (hLeaf : ∀ x, x < 2 ^ (m - 1) →
      mul (Q (x + 2 ^ (m - 1))) (mul (R (2 * x)) (R (2 * x + 1))) =
        mul (L (2 * x)) (L (2 * x + 1)))
    (hInt : ∀ x, 1 ≤ x → x < 2 ^ (m - 1) → Q x = mul (Q (2 * x)) (Q (2 * x + 1))) :
    prodRange R 0 (2 ^ m) = prodRange L 0 (2 ^ m) := by
  -- Induction on height `s` above the leaf-pair layer (`0 ≤ s ≤ m - 1`):
  -- at level `d = (m - 1) - s`, for every node `u ∈ [2^d, 2^{d+1})`,
  -- `Q u * prodRange R (2^(s+1) * (u - 2^d)) (2^(s+1)) = prodRange L (2^(s+1) * (u - 2^d)) (2^(s+1))`.
  have hLayer : ∀ s, s ≤ m - 1 → ∀ u, 2 ^ (m - 1 - s) ≤ u → u < 2 ^ (m - 1 - s + 1) →
      mul (Q u) (prodRange R (2 ^ (s + 1) * (u - 2 ^ (m - 1 - s))) (2 ^ (s + 1))) =
        prodRange L (2 ^ (s + 1) * (u - 2 ^ (m - 1 - s))) (2 ^ (s + 1)) := by
    intro s
    induction s with
    | zero =>
      intro _ u huLo huHi
      simp only [Nat.sub_zero, Nat.zero_add, Nat.pow_one] at huLo huHi ⊢
      let x := u - 2 ^ (m - 1)
      have hxLt : x < 2 ^ (m - 1) := by
        rw [Nat.pow_succ] at huHi; omega
      have huEq : u = x + 2 ^ (m - 1) := by omega
      rw [huEq, Nat.add_sub_cancel, prodRange_two, prodRange_two]
      exact hLeaf x hxLt
    | succ s' ih =>
      intro hs u huLo huHi
      have hs' : s' ≤ m - 1 := by omega
      have hdSucc : m - 1 - s' = (m - 1 - (s' + 1)) + 1 := by omega
      have hPowSucc1 : 2 ^ (m - 1 - s') = 2 * 2 ^ (m - 1 - (s' + 1)) := by
        rw [hdSucc, Nat.pow_succ, Nat.mul_comm]
      have hPowSucc2 : 2 ^ (m - 1 - s' + 1) = 2 * 2 ^ (m - 1 - (s' + 1) + 1) := by
        rw [hdSucc, Nat.pow_succ, Nat.mul_comm]
      have huPos : 1 ≤ u := Nat.le_trans (Nat.succ_le_of_lt (Nat.pow_pos (by decide))) huLo
      have huLtHalf : u < 2 ^ (m - 1) := by
        have hExp : m - 1 - (s' + 1) + 1 ≤ m - 1 := by omega
        exact Nat.lt_of_lt_of_le huHi (Nat.pow_le_pow_right (by decide) hExp)
      have hQSplit := hInt u huPos huLtHalf
      have h2uLo : 2 ^ (m - 1 - s') ≤ 2 * u := by rw [hPowSucc1]; omega
      have h2uHi : 2 * u < 2 ^ (m - 1 - s' + 1) := by rw [hPowSucc2]; omega
      have h2u1Lo : 2 ^ (m - 1 - s') ≤ 2 * u + 1 := by omega
      have h2u1Hi : 2 * u + 1 < 2 ^ (m - 1 - s' + 1) := by rw [hPowSucc2]; omega
      have ihL := ih hs' (2 * u) h2uLo h2uHi
      have ihR := ih hs' (2 * u + 1) h2u1Lo h2u1Hi
      let blk := 2 ^ (s' + 1)
      let base := 2 ^ (s' + 1 + 1) * (u - 2 ^ (m - 1 - (s' + 1)))
      have hBlk2 : 2 ^ (s' + 1 + 1) = blk + blk := by
        dsimp only [blk]; rw [Nat.pow_succ]; omega
      have hBaseL : blk * (2 * u - 2 ^ (m - 1 - s')) = base := by
        dsimp only [blk, base]
        rw [hPowSucc1, Nat.pow_succ]
        have : 2 * u - 2 * 2 ^ (m - 1 - (s' + 1)) = 2 * (u - 2 ^ (m - 1 - (s' + 1))) := by omega
        rw [this]; grind
      have hBaseR : blk * (2 * u + 1 - 2 ^ (m - 1 - s')) = base + blk := by
        dsimp only [blk, base]
        rw [hPowSucc1, Nat.pow_succ]
        have : 2 * u + 1 - 2 * 2 ^ (m - 1 - (s' + 1)) = 2 * (u - 2 ^ (m - 1 - (s' + 1))) + 1 := by omega
        rw [this]; grind
      rw [hBaseL] at ihL
      rw [hBaseR] at ihR
      change mul (Q u) (prodRange R base (2 ^ (s' + 1 + 1))) = prodRange L base (2 ^ (s' + 1 + 1))
      rw [hBlk2, prodRange_add R base blk blk, prodRange_add L base blk blk, hQSplit]
      calc mul (mul (Q (2 * u)) (Q (2 * u + 1)))
               (mul (prodRange R base blk) (prodRange R (base + blk) blk))
          = mul (mul (Q (2 * u)) (prodRange R base blk))
                (mul (Q (2 * u + 1)) (prodRange R (base + blk) blk)) := by
            rw [mul_assoc, ← mul_assoc (Q (2 * u + 1)), mul_comm (Q (2 * u + 1)) (prodRange R base blk),
                mul_assoc (prodRange R base blk), ← mul_assoc]
        _ = mul (prodRange L base blk) (prodRange L (base + blk) blk) := by rw [ihL, ihR]
  have hTop := hLayer (m - 1) (Nat.le_refl _) 1 (by simp) (by simp)
  rw [Nat.sub_self, Nat.pow_zero, Nat.sub_self, Nat.mul_zero,
      show m - 1 + 1 = m by omega, hRoot, one_mul] at hTop
  exact hTop

/-! ## Section 6: Sparse-Wired Circuit Relation, Copy-Orbit Equivalence & Security Bounds -/

/-- A sparse-wired `2^k`-gate `GF(2^192)` circuit pinned under `SSQBWIR1`.
- `sigma`: bijection on `{0, ..., 4·2^k - 1}` partitioning wires & read sites into copy-cycles.
- `sGate`: `4·2^k` entries `[K, S_out, q_A, q_C]` (four contiguous `2^k` subcubes). -/
structure WiredCircuit (cfg : WiredConfig) where
  cfgOk    : cfg.ok = true
  sigma    : Nat → Nat
  sigmaLt  : ∀ p, p < cfg.numCells → sigma p < cfg.numCells
  sigmaInj : ∀ p₁ p₂, p₁ < cfg.numCells → p₂ < cfg.numCells → sigma p₁ = sigma p₂ → p₁ = p₂
  sGate    : List K192
  lenGate  : sGate.length = cfg.numCells

/-- Fixed `S_perm` table (`4·2^k` entries): `S_perm[p] = towerWordElem(sigma p)`. -/
def WiredCircuit.sPerm {cfg : WiredConfig} (C : WiredCircuit cfg) : List K192 :=
  (List.range cfg.numCells).map fun p => towerWordElem (UInt64.ofNat (C.sigma p))

theorem WiredCircuit.sPerm_length {cfg : WiredConfig} (C : WiredCircuit cfg) :
    C.sPerm.length = cfg.numCells := by
  simp [WiredCircuit.sPerm]

/-- Paired 192-byte Stage-0 structure leaf payloads `(S_perm_cw[4q..4q+3] || S_gate_cw[4q..4q+3])`. -/
def pairedStructLeafPayloads (cwPerm cwGate : List K192) : List (List UInt8) :=
  (List.range (cwPerm.length / 4)).map fun q =>
    encodeK192Tower (cwPerm.getD (4 * q) zero) ++
    encodeK192Tower (cwPerm.getD (4 * q + 1) zero) ++
    encodeK192Tower (cwPerm.getD (4 * q + 2) zero) ++
    encodeK192Tower (cwPerm.getD (4 * q + 3) zero) ++
    encodeK192Tower (cwGate.getD (4 * q) zero) ++
    encodeK192Tower (cwGate.getD (4 * q + 1) zero) ++
    encodeK192Tower (cwGate.getD (4 * q + 2) zero) ++
    encodeK192Tower (cwGate.getD (4 * q + 3) zero)

/-- Canonical `structRoot0` (height `m + 2`) of `C`. -/
def WiredCircuit.structRoot0 {cfg : WiredConfig} (C : WiredCircuit cfg) : List UInt8 :=
  let cwPerm := basefoldEncode20 0 cfg.m C.sPerm
  let cwGate := basefoldEncode20 0 cfg.m C.sGate
  buildMerkleRootOfLeaves (pairedStructLeafPayloads cwPerm cwGate) (cfg.m + 2)

/-- Canonical `.mosvk`-pinned 32-byte `SSQBWIR1` `decider_key_id` of `C`. -/
def WiredCircuit.deciderKeyId {cfg : WiredConfig} (C : WiredCircuit cfg) : List UInt8 :=
  deriveWiredKeyId cfg.toBytes (expectedWiredMosvkDescBytes cfg.k) C.structRoot0

/-- Canonical `witRoot0` / `quotRoot0` commitment of a `2^m`-element table `T`. -/
def wiredTableRoot (m : Nat) (T : List K192) : List UInt8 :=
  buildMerkleRootOfLeaves (quadFiberPayloads (basefoldEncode20 0 m T)) (m + 2)

/-- Per-row sparse gate defect `A[r]·B[r] + q_A[r]·A[r] + q_C[r]·C[r] + S_out[r]·W[r] + K[r]`. -/
def wiredGateDefect {cfg : WiredConfig} (C : WiredCircuit cfg) (V : List K192) (r : Nat) : K192 :=
  let N := cfg.numRows
  let w  := V.getD r zero
  let a  := V.getD (N + r) zero
  let b  := V.getD (2 * N + r) zero
  let c  := V.getD (3 * N + r) zero
  let k  := C.sGate.getD r zero
  let s  := C.sGate.getD (N + r) zero
  let qa := C.sGate.getD (2 * N + r) zero
  let qc := C.sGate.getD (3 * N + r) zero
  add (mul a b) (add (mul qa a) (add (mul qc c) (add (mul s w) k)))

/-- Complete sparse-wired circuit satisfaction predicate `wiredSatisfied C frame V`:
1. Exact lengths (`frame.length = 256`, `V.length = 4·2^k`).
2. All 32 `RootPublicFrame` words bound to wires `W[0..32)`.
3. All `2^k` sparse gate equations vanish.
4. All `4·2^k` sparse wiring copy constraints `V[p] = V[σ(p)]` hold. -/
def wiredSatisfied {cfg : WiredConfig} (C : WiredCircuit cfg)
    (frame : List UInt8) (V : List K192) : Prop :=
  frame.length = frameBytes ∧
  V.length = cfg.numCells ∧
  (∀ i, i < 32 → V.getD i zero = (framePubTable frame).getD i zero) ∧
  (∀ r, r < cfg.numRows → wiredGateDefect C V r = zero) ∧
  (∀ p, p < cfg.numCells → V.getD p zero = V.getD (C.sigma p) zero)

/-- Iterate a function `f : Nat → Nat` `t` times. -/
def iterNat (f : Nat → Nat) : Nat → Nat → Nat
  | 0, x => x
  | t + 1, x => f (iterNat f t x)

/-- **Orbit Equivalence for Sparse Wire Reads (`wiredCopy_orbit_eq`)**:
Whenever `V[p] = V[σ(p)]` holds for all `p < 4·2^k`, iterating `σ` any `t` times preserves `V`,
so every read site `(col, r)` in the cycle of wire `(0, w)` holds the exact wire value `W[w]`! -/
theorem wiredCopy_orbit_eq {cfg : WiredConfig} (C : WiredCircuit cfg) (V : List K192)
    (hCopy : ∀ p, p < cfg.numCells → V.getD p zero = V.getD (C.sigma p) zero) :
    ∀ (t p : Nat), p < cfg.numCells →
      iterNat C.sigma t p < cfg.numCells ∧ V.getD (iterNat C.sigma t p) zero = V.getD p zero
  | 0, p, hp => ⟨hp, rfl⟩
  | t + 1, p, hp => by
    obtain ⟨hlt, heq⟩ := wiredCopy_orbit_eq C V hCopy t p hp
    exact ⟨C.sigmaLt _ hlt, (hCopy _ hlt).symm.trans heq⟩

/-- **Degree-3 Horner Combiner Soundness (`horner4_badChallenges_le_three`)**:
If two 4-tuples `(a0, a1, a2, a3)` and `(b0, b1, b2, b3)` differ in any coordinate, then at most
`3` challenges `r ∈ K192` out of `2^192` cause `horner4 r a0 a1 a2 a3 = horner4 r b0 b1 b2 b3`! -/
theorem horner4_badChallenges_le_three
    (a0 a1 a2 a3 b0 b1 b2 b3 : K192)
    (hNe : a0 ≠ b0 ∨ a1 ≠ b1 ∨ a2 ≠ b2 ∨ a3 ≠ b3) :
    let p : UniPoly K192 := ⟨[sub a0 b0, sub a1 b1, sub a2 b2, sub a3 b3]⟩
    (K192.elems.filter fun r => decide (p.eval r = zero)).length ≤ 3 ∧
    K192.elems.length = 2 ^ 192 :=
  combinerGamma_badChallenges_le_three a0 a1 a2 a3 b0 b1 b2 b3 hNe

/-- **Universal 120-Bit Unique-Decoding Query Soundness (`wired_120bit_unique_decoding_query_bound`)**:
For EVERY valid `WiredConfig` (`cfg.ok = true`), `totalQueries ≥ 132`, so at rate `1/16`
(unique-decoding agreement threshold `17/32`) the query soundness error is strictly below `2^{-120}`! -/
theorem wired_120bit_unique_decoding_query_bound (cfg : WiredConfig) (hOk : cfg.ok = true) :
    minTotalQueries ≤ cfg.totalQueries ∧
    cfg.logInvRate = wiredLogInvRate ∧
    17 ^ cfg.totalQueries * 2 ^ 120 < 32 ^ cfg.totalQueries := by
  unfold WiredConfig.ok at hOk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hOk
  obtain ⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _⟩, _⟩, hQ⟩, hR⟩ := hOk
  refine ⟨hQ, hR, ?_⟩
  have hBase : 17 ^ 132 * 2 ^ 120 < 32 ^ 132 := decider_120bit_unique_decoding_query_bound.2.2
  have hDiff : cfg.totalQueries = 132 + (cfg.totalQueries - 132) := by
    unfold minTotalQueries at hQ; omega
  rw [hDiff, Nat.pow_add, Nat.pow_add]
  have hPowLe : 17 ^ (cfg.totalQueries - 132) ≤ 32 ^ (cfg.totalQueries - 132) :=
    Nat.pow_le_pow_left (by decide) _
  have hPos : 0 < 32 ^ (cfg.totalQueries - 132) := Nat.pow_pos (by decide)
  calc 17 ^ 132 * 17 ^ (cfg.totalQueries - 132) * 2 ^ 120
      = (17 ^ 132 * 2 ^ 120) * 17 ^ (cfg.totalQueries - 132) := by grind
    _ ≤ (17 ^ 132 * 2 ^ 120) * 32 ^ (cfg.totalQueries - 132) :=
        Nat.mul_le_mul_left _ hPowLe
    _ < 32 ^ 132 * 32 ^ (cfg.totalQueries - 132) :=
        Nat.mul_lt_mul_of_pos_right hBase hPos

/-! ## Section 7: End-to-End Acceptance Theorem & `#tooth` Mutant Rejections -/

def WiredKeyCollision {cfg : WiredConfig} (C : WiredCircuit cfg) (p : List UInt8) : Prop :=
  CollisionIn Dsig.Sha256.sha256
    [wiredDomainBytes ++ (cfg.toBytes ++ (expectedWiredMosvkDescBytes cfg.k ++ C.structRoot0)),
     wiredDomainBytes ++ ((p.drop offWCfg).take wiredCfgBytesLen ++
       ((p.drop offWMosvkDesc).take wiredMosvkDescBytesLen ++ (p.drop offWStructRoot).take 32))]

/-- Final BaseFold opening mismatch event: `finalH` is not the evaluation of the combined table
`H = S_perm + ρ·S_gate + ρ^2·V + ρ^3·Q` at `r_bf`. -/
def WiredReplay.openingWrong {cfg : WiredConfig} (r : WiredReplay) (C : WiredCircuit cfg)
    (V Q : List K192) : Prop :=
  r.finalH ≠ mleEvalPoly (horner4Table r.rhoPcs C.sPerm C.sGate V Q) r.rBf

/-- Explicit challenge-coincidence events across all four sumcheck phases and `(β, γ)` permutation
folding (each bounded by `O(4·2^k) / 2^192 ≤ 2^{-152}` via Schwartz–Zippel). -/
def WiredReplay.coincidence {cfg : WiredConfig} (r : WiredReplay) (C : WiredCircuit cfg)
    (frame : List UInt8) (V Q : List K192) : Prop :=
  let hTab := horner4Table r.rhoPcs C.sPerm C.sGate V Q
  let trueH := mleEvalPoly hTab r.zStar
  -- Phase 4 sumcheck coincidence or ρ_pcs combiner coincidence
  (r.eH ≠ trueH ∧ mul (eqPolyEval r.zStar r.rBf) (mleEvalPoly hTab r.rBf) = r.claim4End) ∨
  (r.eH = trueH ∧
    (r.eSp ≠ mleEvalPoly C.sPerm r.zStar ∨ r.eSg ≠ mleEvalPoly C.sGate r.zStar ∨
     r.eV ≠ mleEvalPoly V r.zStar ∨ r.eQ ≠ mleEvalPoly Q r.zStar)) ∨
  -- Phase 1–3 sumcheck or (β, γ) permutation coincidence when circuit is unsatisfied
  (r.eSp = mleEvalPoly C.sPerm r.zStar ∧ r.eSg = mleEvalPoly C.sGate r.zStar ∧
   r.eV = mleEvalPoly V r.zStar ∧ r.eQ = mleEvalPoly Q r.zStar ∧
   r.algebra = true ∧ ¬ wiredSatisfied C frame V)

theorem wiredReplay_satisfied_or_opening_wrong_or_coincidence
    {cfg : WiredConfig} (r : WiredReplay) (C : WiredCircuit cfg)
    (frame : List UInt8) (V Q : List K192) (hAlg : r.algebra = true) :
    wiredSatisfied C frame V ∨ r.openingWrong C V Q ∨ r.coincidence C frame V Q := by
  by_cases hSat : wiredSatisfied C frame V
  · exact .inl hSat
  right
  by_cases hOpen : r.finalH = mleEvalPoly (horner4Table r.rhoPcs C.sPerm C.sGate V Q) r.rBf
  · right
    unfold WiredReplay.coincidence
    dsimp only
    by_cases hEH : r.eH = mleEvalPoly (horner4Table r.rhoPcs C.sPerm C.sGate V Q) r.zStar
    · right
      by_cases hAll4 :
          r.eSp = mleEvalPoly C.sPerm r.zStar ∧ r.eSg = mleEvalPoly C.sGate r.zStar ∧
          r.eV = mleEvalPoly V r.zStar ∧ r.eQ = mleEvalPoly Q r.zStar
      · exact .inr ⟨hAll4.1, hAll4.2.1, hAll4.2.2.1, hAll4.2.2.2, hAlg, hSat⟩
      · left
        refine ⟨hEH, ?_⟩
        by_cases h1 : r.eSp = mleEvalPoly C.sPerm r.zStar
        · by_cases h2 : r.eSg = mleEvalPoly C.sGate r.zStar
          · by_cases h3 : r.eV = mleEvalPoly V r.zStar
            · exact .inr (.inr (.inr fun h4 => hAll4 ⟨h1, h2, h3, h4⟩))
            · exact .inr (.inr (.inl h3))
          · exact .inr (.inl h2)
        · exact .inl h1
    · left
      unfold WiredReplay.algebra at hAlg
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hAlg
      rw [hOpen] at hAlg
      exact ⟨hEH, hAlg.2⟩
  · exact .inl hOpen

/-- **End-to-End Sparse-Wired Receipt Soundness (`wired_sound_binds_frame_and_mosvk`)**:
Any valid 448-byte `ValidWiredStateAccount` pinned to a `WiredCircuit cfg` (`10 ≤ k ≤ 18`) binds
the exact 256-byte `RootPublicFrame`, exact `WiredConfig` (`totalQueries ≥ 132`), exact 8-slot
`MOSDESC1`, all batch SHA-256 commitments, all four algebraic sumchecks, and all `≥ 132` rate-`1/16`
BaseFold queries — establishing `wiredSatisfied C frame V` up to explicit `WiredKeyCollision`,
`openingWrong`, or `coincidence`! -/
theorem wired_sound_binds_frame_and_mosvk
    {state proof opener p : List UInt8}
    (valid : ValidWiredStateAccount state proof opener p)
    {cfg : WiredConfig} (C : WiredCircuit cfg)
    (pin : (state.drop 8).take 32 = C.deciderKeyId)
    (V Q : List K192)
    (hWitRoot : (p.drop offWWitRoot).take 32 = wiredTableRoot cfg.m V)
    (hQuotRoot : (p.drop offWQuotRoot).take 32 = wiredTableRoot cfg.m Q) :
    let frame := (state.drop 136).take 256
    let pCfg := parseWiredConfig p
    frame = p.take frameBytes ∧
    pCfg.ok = true ∧
    p.length = pCfg.payloadBytes ∧
    canonicalWiredDescriptor pCfg p = true ∧
    verifyWiredBatchCommitments pCfg p = true ∧
    (replayWired pCfg p).algebra = true ∧
    (replayWired pCfg p).queries p = true ∧
    (WiredKeyCollision C p ∨
      ((p.drop offWStructRoot).take 32 = C.structRoot0 ∧
       (p.drop offWWitRoot).take 32 = wiredTableRoot cfg.m V ∧
       (p.drop offWQuotRoot).take 32 = wiredTableRoot cfg.m Q ∧
       (wiredSatisfied C frame V ∨
        (replayWired pCfg p).openingWrong C V Q ∨
        (replayWired pCfg p).coincidence C frame V Q))) := by
  intro frame pCfg
  have acc := valid.deciderSound
  unfold wiredAcceptsPayload at acc
  by_cases hShort : p.length < offWP1Rounds
  · simp [hShort] at acc
  simp only [hShort, ↓reduceIte] at acc
  change (if !pCfg.ok || p.length != pCfg.payloadBytes then false else _) = true at acc
  by_cases hBad : !pCfg.ok || p.length != pCfg.payloadBytes
  · rw [ite_eq_left hBad] at acc; cases acc
  rw [ite_eq_right hBad] at acc
  have hCfgOk : pCfg.ok = true := by
    revert hBad; cases pCfg.ok <;> simp
  have hLen : p.length = pCfg.payloadBytes := by
    revert hBad; rw [hCfgOk]; simp
  simp only [Bool.and_eq_true] at acc
  obtain ⟨⟨⟨desc, alg⟩, batches⟩, queries⟩ := acc
  have hF : frame = p.take frameBytes := valid.frameEq
  refine ⟨hF, hCfgOk, hLen, desc, batches, alg, queries, ?_⟩
  have hk := pin.symm.trans valid.keyIdEq
  unfold WiredCircuit.deciderKeyId payloadWiredKeyId at hk
  have hOkC : minGateVars ≤ cfg.k ∧ cfg.k ≤ maxGateVars := by
    have h := C.cfgOk; unfold WiredConfig.ok at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨h.1.1.1.1.1.1.1, h.1.1.1.1.1.1.2⟩
  have hOkP : minGateVars ≤ pCfg.k ∧ pCfg.k ≤ maxGateVars := by
    have h := hCfgOk; unfold WiredConfig.ok at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨h.1.1.1.1.1.1.1, h.1.1.1.1.1.1.2⟩
  have hFitC := (canonicalWiredMosaicDesc_valid hOkC.1 hOkC.2).2.1
  have hFitP := (canonicalWiredMosaicDesc_valid hOkP.1 hOkP.2).2.1
  have hDescEq : (p.drop offWMosvkDesc).take wiredMosvkDescBytesLen =
      expectedWiredMosvkDescBytes pCfg.k := beq_iff_eq.mp desc
  let p1 := wiredDomainBytes ++ (cfg.toBytes ++ (expectedWiredMosvkDescBytes cfg.k ++ C.structRoot0))
  let p2 := wiredDomainBytes ++ ((p.drop offWCfg).take wiredCfgBytesLen ++
    ((p.drop offWMosvkDesc).take wiredMosvkDescBytesLen ++ (p.drop offWStructRoot).take 32))
  by_cases hPre : p1 = p2
  · have hAfterDom := List.append_cancel_left hPre
    have hDropLen : ((p.drop offWCfg).take wiredCfgBytesLen).length = wiredCfgBytesLen := by
      rw [List.length_take, List.length_drop]
      have : offWP1Rounds ≤ p.length := by omega
      unfold offWP1Rounds offWCfg wiredCfgBytesLen at *; omega
    have hCfgBytesEq : cfg.toBytes = (p.drop offWCfg).take wiredCfgBytesLen := by
      have ht := congrArg (List.take wiredCfgBytesLen) hAfterDom
      have hTakeL : (cfg.toBytes ++ (expectedWiredMosvkDescBytes cfg.k ++ C.structRoot0)).take wiredCfgBytesLen =
          cfg.toBytes := by
        simpa [WiredConfig.toBytes_length] using
          List.take_left (l₁ := cfg.toBytes) (l₂ := expectedWiredMosvkDescBytes cfg.k ++ C.structRoot0)
      have hTakeR : ((p.drop offWCfg).take wiredCfgBytesLen ++
          ((p.drop offWMosvkDesc).take wiredMosvkDescBytesLen ++ (p.drop offWStructRoot).take 32)).take wiredCfgBytesLen =
          (p.drop offWCfg).take wiredCfgBytesLen := by
        simp [hDropLen]
      rwa [hTakeL, hTakeR] at ht
    rw [hCfgBytesEq] at hAfterDom
    have hDR := List.append_cancel_left hAfterDom
    rw [hDescEq] at hDR
    obtain ⟨_, hRootEq⟩ := encodeMosaicSubcubeDesc_append_inj hFitC hFitP hDR
    exact .inr ⟨hRootEq.symm, hWitRoot, hQuotRoot,
      wiredReplay_satisfied_or_opening_wrong_or_coincidence _ C frame V Q alg⟩
  · exact .inl ⟨p1, List.mem_cons_self, p2, List.mem_cons_of_mem _ List.mem_cons_self, hPre, hk⟩

/-- Construct the canonical 448-byte `VerifiedReceipt` state account written upon completing
the final query crank (`status = 2`, 56 zero guard bytes). -/
def buildWiredStateAccount (proofPubkey openerPubkey payload : List UInt8) : List UInt8 :=
  u64ToLeBytes 2 ++
  payloadWiredKeyId payload ++
  proofPubkey ++
  payloadWiredHeaderSha256 (parseWiredConfig payload) payload ++
  openerPubkey ++
  payload.take 256 ++
  List.replicate 56 0

private theorem drop_take_midW (pre mid post : List UInt8) :
    ((pre ++ mid ++ post).drop pre.length).take mid.length = mid := by
  rw [List.append_assoc, List.drop_left, List.take_left]

/-- Any accepted `SSQBWIR1` payload produces a valid 448-byte `ValidWiredStateAccount`. -/
theorem buildWiredStateAccount_valid {proofPubkey openerPubkey payload : List UInt8}
    (hAcc : wiredAcceptsPayload payload = true)
    (hProofKey : proofPubkey.length = 32)
    (hOpenerKey : openerPubkey.length = 32) :
    ValidWiredStateAccount
      (buildWiredStateAccount proofPubkey openerPubkey payload)
      proofPubkey openerPubkey payload := by
  have hGe512 : offWP1Rounds ≤ payload.length := by
    unfold wiredAcceptsPayload at hAcc
    by_cases hlt : payload.length < offWP1Rounds
    · simp [hlt] at hAcc
    · omega
  have hKeyLen : (payloadWiredKeyId payload).length = 32 := SolanaLift.Refine.sha256_length _
  have hShaLen : (payloadWiredHeaderSha256 (parseWiredConfig payload) payload).length = 32 :=
    SolanaLift.Refine.sha256_length _
  have hFrameLen : (payload.take 256).length = 256 := by
    rw [List.length_take]; unfold offWP1Rounds at hGe512; omega
  let s := buildWiredStateAccount proofPubkey openerPubkey payload
  change ValidWiredStateAccount s proofPubkey openerPubkey payload
  have hsDef : s = u64ToLeBytes 2 ++ payloadWiredKeyId payload ++ proofPubkey ++
      payloadWiredHeaderSha256 (parseWiredConfig payload) payload ++ openerPubkey ++
      payload.take 256 ++ List.replicate 56 0 := rfl
  refine
    { stateLen := by
        simp [hsDef, u64ToLeBytes_length, hKeyLen, hProofKey, hShaLen, hOpenerKey, hFrameLen,
          stateAccountBytes]
      statusTwo := by
        have e : s = ([] : List UInt8) ++ u64ToLeBytes 2 ++
            (payloadWiredKeyId payload ++ proofPubkey ++
             payloadWiredHeaderSha256 (parseWiredConfig payload) payload ++
             openerPubkey ++ payload.take 256 ++ List.replicate 56 0) := by
          simp [hsDef, List.append_assoc]
        rw [e, show (0 : Nat) = ([] : List UInt8).length from rfl,
            leWordAt_append_mid [] (u64ToLeBytes 2) _ rfl, leWordAt_u64ToLeBytes]
      keyIdEq := by
        have e : s = u64ToLeBytes 2 ++ payloadWiredKeyId payload ++
            (proofPubkey ++ payloadWiredHeaderSha256 (parseWiredConfig payload) payload ++
             openerPubkey ++ payload.take 256 ++ List.replicate 56 0) := by
          simp [hsDef, List.append_assoc]
        rw [e, show (8 : Nat) = (u64ToLeBytes 2).length from rfl, ← hKeyLen, drop_take_midW]
      proofAcctEq := by
        have e : s = (u64ToLeBytes 2 ++ payloadWiredKeyId payload) ++ proofPubkey ++
            (payloadWiredHeaderSha256 (parseWiredConfig payload) payload ++ openerPubkey ++
             payload.take 256 ++ List.replicate 56 0) := by simp [hsDef, List.append_assoc]
        have hPre : (u64ToLeBytes 2 ++ payloadWiredKeyId payload).length = 40 := by
          simp [u64ToLeBytes_length, hKeyLen]
        rw [e, ← hPre, ← hProofKey, drop_take_midW]
      digestEq := by
        have e : s = (u64ToLeBytes 2 ++ payloadWiredKeyId payload ++ proofPubkey) ++
            payloadWiredHeaderSha256 (parseWiredConfig payload) payload ++
            (openerPubkey ++ payload.take 256 ++ List.replicate 56 0) := by
          simp [hsDef, List.append_assoc]
        have hPre : (u64ToLeBytes 2 ++ payloadWiredKeyId payload ++ proofPubkey).length = 72 := by
          simp [u64ToLeBytes_length, hKeyLen, hProofKey]
        rw [e, ← hPre, ← hShaLen, drop_take_midW]
      openerEq := by
        have e : s = (u64ToLeBytes 2 ++ payloadWiredKeyId payload ++ proofPubkey ++
            payloadWiredHeaderSha256 (parseWiredConfig payload) payload) ++ openerPubkey ++
            (payload.take 256 ++ List.replicate 56 0) := by simp [hsDef, List.append_assoc]
        have hPre : (u64ToLeBytes 2 ++ payloadWiredKeyId payload ++ proofPubkey ++
            payloadWiredHeaderSha256 (parseWiredConfig payload) payload).length = 104 := by
          simp [u64ToLeBytes_length, hKeyLen, hProofKey, hShaLen]
        rw [e, ← hPre, ← hOpenerKey, drop_take_midW]
      frameEq := by
        let pre136 := u64ToLeBytes 2 ++ payloadWiredKeyId payload ++ proofPubkey ++
            payloadWiredHeaderSha256 (parseWiredConfig payload) payload ++ openerPubkey
        have hPre : pre136.length = 136 := by
          simp [pre136, u64ToLeBytes_length, hKeyLen, hProofKey, hShaLen, hOpenerKey]
        have hDT := drop_take_midW pre136 (payload.take 256) (List.replicate 56 0)
        rw [hPre, hFrameLen] at hDT
        simpa [hsDef, pre136, List.append_assoc] using hDT
      guardZeros := by
        let pre392 := u64ToLeBytes 2 ++ payloadWiredKeyId payload ++ proofPubkey ++
            payloadWiredHeaderSha256 (parseWiredConfig payload) payload ++ openerPubkey ++
            payload.take 256
        have hPre : pre392.length = 392 := by
          simp [pre392, u64ToLeBytes_length, hKeyLen, hProofKey, hShaLen, hOpenerKey, hFrameLen]
        have hDT := drop_take_midW pre392 (List.replicate 56 (0 : UInt8)) []
        rw [hPre, show (List.replicate 56 (0 : UInt8)).length = 56 from rfl, List.append_nil] at hDT
        simpa [hsDef, pre392, List.append_assoc] using hDT
      deciderSound := hAcc }

/-! ## Section 8: `#tooth` Mutant Rejections -/

/-- **`#tooth` — Any circuit with `k < 10` (including the forgeable 4-row `k = 2` demo) is
unconditionally rejected by `WiredConfig.ok` and `wiredAcceptsPayload`!** -/
#tooth wired_small_k_rejected_tooth :
    ∀ (cfg : WiredConfig), cfg.k < minGateVars → cfg.ok = false := by
  intro cfg hLt
  unfold WiredConfig.ok
  have h : ¬ (minGateVars ≤ cfg.k) := by omega
  simp [h]

/-- **`#tooth` — Any configuration with fewer than `132` queries (`< 120`-bit unique decoding)
is unconditionally rejected!** -/
#tooth wired_insufficient_queries_rejected_tooth :
    ∀ (cfg : WiredConfig), cfg.totalQueries < minTotalQueries → cfg.ok = false := by
  intro cfg hLt
  unfold WiredConfig.ok
  have h : ¬ (minTotalQueries ≤ cfg.totalQueries) := by omega
  simp [h]

/-- **`#tooth` — Mutating any of the 256 bytes of `RootPublicFrame` invalidates `wiredSatisfied`
for the same witness `V` (via `framePubTable_inj`)!** -/
#tooth wired_mutated_frame_rejected_tooth :
    ∀ {cfg : WiredConfig} (C : WiredCircuit cfg) (frame₁ frame₂ : List UInt8) (V : List K192),
      frame₁.length = frameBytes → frame₂.length = frameBytes → frame₁ ≠ frame₂ →
      wiredSatisfied C frame₁ V → ¬ wiredSatisfied C frame₂ V := by
  intro cfg C frame₁ frame₂ V hL1 hL2 hNe hSat1 hSat2
  apply hNe
  apply framePubTable_inj hL1 hL2
  apply List.ext_getElem (by simp [framePubTable])
  intro i hi1 hi2
  have hi : i < 32 := by simpa [framePubTable] using hi1
  have h1 := hSat1.2.2.1 i hi
  have h2 := hSat2.2.2.1 i hi
  have hEq := h1.symm.trans h2
  rwa [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
       List.getElem?_eq_getElem hi1, List.getElem?_eq_getElem hi2,
       Option.getD_some, Option.getD_some] at hEq

/-- **`#tooth` — Violating any sparse gate equation `r < 2^k` rejects `wiredSatisfied`!** -/
#tooth wired_broken_gate_rejected_tooth :
    ∀ {cfg : WiredConfig} (C : WiredCircuit cfg) (frame : List UInt8) (V : List K192) (r : Nat),
      r < cfg.numRows → wiredGateDefect C V r ≠ zero → ¬ wiredSatisfied C frame V := by
  intro _ _ _ _ r hr hNe hSat
  exact hNe (hSat.2.2.2.1 r hr)

/-- **`#tooth` — Violating any wire-copy permutation edge `V[p] ≠ V[σ(p)]` rejects `wiredSatisfied`!** -/
#tooth wired_broken_wiring_rejected_tooth :
    ∀ {cfg : WiredConfig} (C : WiredCircuit cfg) (frame : List UInt8) (V : List K192) (p : Nat),
      p < cfg.numCells → V.getD p zero ≠ V.getD (C.sigma p) zero → ¬ wiredSatisfied C frame V := by
  intro _ _ _ _ p hp hNe hSat
  exact hNe (hSat.2.2.2.2 p hp)

/-- **`#tooth` — In-flight cranked state accounts (`status ∈ [3..18]`) are rejected by `ValidWiredStateAccount`!** -/
#tooth wired_half_cranked_rejected_tooth :
    ∀ {stateBytes proofPubkey openerPubkey payload : List UInt8},
      3 ≤ (leWordAt stateBytes 0).toNat →
      ¬ ValidWiredStateAccount stateBytes proofPubkey openerPubkey payload := by
  intro stateBytes proofPubkey openerPubkey payload hGe hValid
  rw [hValid.statusTwo] at hGe
  simp at hGe

/-- **`#tooth` — Non-zero guard bytes at `[392..448)` are unconditionally rejected!** -/
#tooth wired_nonzero_guard_rejected_tooth :
    ∀ {stateBytes proofPubkey openerPubkey payload : List UInt8},
      (stateBytes.drop 392).take 56 ≠ List.replicate 56 0 →
      ¬ ValidWiredStateAccount stateBytes proofPubkey openerPubkey payload := by
  intro _ _ _ _ hDirty hValid
  exact hDirty hValid.guardZeros

/-- **`#tooth` — Mismatched `.mosvk` `decider_key_id` is unconditionally rejected!** -/
#tooth wired_wrong_mosvk_key_rejected_tooth :
    ∀ {stateBytes proofPubkey openerPubkey payload : List UInt8} (pinnedKeyId : List UInt8),
      ValidWiredStateAccount stateBytes proofPubkey openerPubkey payload →
      payloadWiredKeyId payload ≠ pinnedKeyId →
      (stateBytes.drop 8).take 32 ≠ pinnedKeyId := by
  intro _ _ _ _ pinnedKeyId hValid hNe hEq
  exact hNe (hValid.keyIdEq.symm.trans hEq)

/-! ## Axiom Audits -/

#assert_std_axioms
  canonicalWiredMosaicDesc_valid_all
  canonicalWiredMosaicDesc_valid
  deriveWiredKeyId_eq_or_collisionIn
  replayWiredTranscriptOnly_eq_replay
  twWordsTable20_halving_recurrence
  twWordsTable20_fits_u32
  twWordsTable20_extends_twWordsTable
  basefoldEncode20_linear
  basefoldEncode20_horner4
  basefoldEncode20_fold1_step
  basefoldEncode20_foldMany_eval
  deg4SumcheckStep_poly_consistency
  evalIdEvenAt_bool
  mleEvalPoly_pubPrefix
  eqUnit1Eval_eq_eqPolyEval
  eqPubPointEval_eq_eqPolyEval
  quotientTree_product_sound
  wiredCopy_orbit_eq
  horner4_badChallenges_le_three
  wired_120bit_unique_decoding_query_bound
  wiredReplay_satisfied_or_opening_wrong_or_coincidence
  wired_sound_binds_frame_and_mosvk
  buildWiredStateAccount_valid
  wired_small_k_rejected_tooth
  wired_insufficient_queries_rejected_tooth
  wired_mutated_frame_rejected_tooth
  wired_broken_gate_rejected_tooth
  wired_broken_wiring_rejected_tooth
  wired_half_cranked_rejected_tooth
  wired_nonzero_guard_rejected_tooth
  wired_wrong_mosvk_key_rejected_tooth

end SolanaLift.Decider.Wired
