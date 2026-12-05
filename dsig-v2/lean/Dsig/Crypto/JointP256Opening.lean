import Dsig.Piop.TwistMleAlgebra
import Dsig.Piop.BatchedOpening
import Dsig.Piop.PiopZkSoundMain
import Dsig.Piop.Ext5Inv
import Dsig.Emit.P256.EcdsaLinkedSound
import Dsig.Ir.ValidateFast
import Dsig.ConcreteSecurity.Whir
import Dsig.Tactics

/-!
# `Dsig.Crypto.JointP256Opening` — Soundness & 128-bit QROM Security of the Joint 3-Commitment P-256 Opening

Mechanizes the `3752663` joint three-commitment linked P-256 opening (`21/19/14` layouts,
`K = 8` `psi` groups; `crates/dsig-piop/src/zk.rs`, `crates/dsig-whir/src/pair.rs`,
`crates/dsig-whir/src/schedule.rs`):

**Scope / HEAD Boundary**: The `HEAD` unified linked P-256 layout (`crates/dsig-piop/src/zk/unified.rs`,
`ZKU1` 12-round unified sumcheck + 1-bit column blinding + `EvalCollapse` on `(20, 17, 13)` layouts)
and the opt-in classical/heuristic-FS `Ring71Tail` (`crates/dsig-piop/src/zk/ring71_tail.rs`, `ZKU2`)
are **not yet mechanized** here; this module mechanizes the `3752663` staggered 3-commitment
`(21, 19, 14)` joint opening and its concrete QROM/ROM schedule checks.

1. **Staggered 3-Commitment Stacking Algebra & Schwartz–Zippel Soundness (`pair.rs::stack_pair`,
   `verify_pair_with_rem`)**:
   * `mle_stackPoly_zero`, `mle_stackPoly_one`, `mle_stackPoly`: proves that interleaving two
     equal-variable polynomials into `G(b, x) = (1 - b) A(x) + b B(x)` preserves both slices
     exactly on `b = 0` and `b = 1` (matching `verify_pair_with_rem` selector prepending).
   * `innerProd_stack`: proves the stacked inner product against `w_G(b, x) = (1 - b) w_A(x) + b ξ w_B(x)`
     equals `⟨A, w_A⟩ + ξ ⟨B, w_B⟩` (`pair.rs:348`).
   * `stack_batch_bad_le_one` & `three_commit_joint_stack_sound`: proves that if ANY of the three
     opened commitments `(batch, psi, phase2_late)` violates its running claim, at most `2 / |S|`
     of challenge pairs `(ξ, ξ_rem) ∈ S × S` satisfy the stacked 3-commitment claim.
   * `unconstrained_third_commit_forges_claim`: concrete falsifier showing that dropping the third
     commitment's `b = 1` shift constraints lets a forged Phase-2 claim pass for every `ξ_rem`.

2. **Concrete 3-Layout Packing, Instantiated `ThreeLayoutBinding` & End-to-End Extraction on `p256_ecdsa_a_linked`**:
   * `joint_three_layout_claims_sound`: lifts `BatchedOpening.batch_claim_sound` across all three
     block layouts `(L_batch, L_psi, L_late)` simultaneously.
   * `p256EcdsaDescriptorALinked_valid` & `p256EcdsaDescriptorALinked_evalChecks_valid`: kernel-checked
     discharge of `validateDescriptor` and `validateEvalChecks` on `p256EcdsaDescriptorALinked`.
   * `p256LinkedBatchLayout` (`vars = 21`), `p256LinkedPsiLayout` (`vars = 19`),
     `p256LinkedLateLayout` (`vars = 14`): exact concrete `BatchedOpening.Layout`s for
     `p256EcdsaDescriptorALinked` at `K = 8`, matching `p256LinkedJointSchedule`'s `(na, nb, nrem) = (21, 19, 14)`
     with kernel-proved alignment and fit, plus `mle_libraBank_kronecker` proving the `Ext5`
     Kronecker limb-bank opening (`crates/dsig-field/src/ext5.rs:405-415`) even for arbitrary
     untrusted cells in padded limbs `5..7`.
   * `verifyZk_claims_wf` & `p256Linked_threeLayoutBinding`: **constructively instantiates
     `ThreeLayoutBinding` for `p256EcdsaDescriptorALinked`** (zero uninstantiated `hBind`!).
   * `joint_p256_linked_end_to_end_sound`: takes only the three committed base-field polynomials
     `(B_batch, B_psi, B_late)` (no abstract `hBind`), instantiates `ThreeLayoutBinding`, composes
     `joint_three_layout_claims_sound`, `PiopZkSoundMain.piop_zk_extract_phase2_exists`, and
     `EcdsaLinkedSound.p256EcdsaALinked_sound`, extracting a Phase-2 challenge `c ∈ S` whose cut
     witness satisfies `SatEval`, FIPS 186-5 P-256 ECDSA verification, and all three `GF(2^128)`
     MAC equations on the identical committed `(qx, qy, e)` interface bits.

3. **Concrete 128-bit QROM Security of Deployed Staggered Schedules (`schedule.rs:1068-1428`) & Unified 3-Section Composition (`joint_p256_linked_composed_sound`)**:
   * Models `StaggeredPairSchedule` equation-for-equation against `PairSchedule::staggered` in
     `crates/dsig-whir/src/schedule.rs`, including the exact zero-coefficient-tail padding
     `abs(foldedLeftDim - foldedRightDim)` batched into both merge shift combination factors.
   * Proves conditional RBR (`≤ 2^-264`), `[CDHZ25]` 400-bit-Merkle QROM (`≤ 2^-128` at `2^64`
     quantum queries), and classical ROM (`≤ 2^-200`) security theorems (`p256LinkedJoint_rbr`,
     `p256LinkedJoint_qrom128`, `p256LinkedJoint_rom200`, `p256LinkedLegacy_rbr`,
     `p256LinkedLegacy_qrom128`) carrying explicit external literature hypotheses
     (`DKT26_Thm5_12_JohnsonLinear_Preprint`, `StaggeredProofOfWork_RbrTerms_AsAnalysed`,
     `StaggeredQromEnvelope`, `StaggeredRomEnvelope`), plus a toy lower-bound consistency check
     (`Unmodelled.consistencyWitness`) witnessing that those literature hypotheses do not entail
     `False`.
   * Pins `#guard_msgs` `whir-staggered` lines cross-checked against Rust's `PairParams::staggered`
     in `crates/dsig-whir/tests/lean_concrete_security.rs`, plus tightness falsifiers.
-/

namespace Dsig.Crypto.JointP256Opening

open Dsig.Ir Dsig.Piop Dsig.Piop.Twist Dsig.Piop.Batch Dsig.Piop.Verifier Dsig.Piop.ZkVerifier
  Dsig.Piop.ZkSound Dsig.Piop.ZkEvalChecks Dsig.Emit.P256 Dsig.ConcreteSecurity
  Dsig.ConcreteSecurity.Whir Dsig.Tactics.FieldAlg Dsig.Tactics.SoundnessBound
open CommRingOps LawfulCommRing

set_option autoImplicit false

/-! ## 1. Staggered 3-Commitment Stacking Algebra & Schwartz–Zippel Soundness -/

section StackingAlgebra

variable {R : Type} [LawfulCommRing R]

/-- Stacked oracle `G(b, x) = (1 - b) A(x) + b B(x)` (`crates/dsig-whir/src/pair.rs:343-344`):
    even indices `2x` hold `A(x)`, odd indices `2x + 1` hold `B(x)`. -/
def stackPoly (A B : Nat → R) : Nat → R :=
  fun i => if i % 2 = 0 then A (i / 2) else B (i / 2)

/-- Stacked linear-combination weight `w_G(b, x) = (1 - b) w_A(x) + b ξ w_B(x)`
    (`crates/dsig-whir/src/pair.rs:345-346`). -/
def stackWeight (wA wB : Nat → R) (xi : R) : Nat → R :=
  fun i => if i % 2 = 0 then wA (i / 2) else mul xi (wB (i / 2))

/-- Finite table sum `Σ_{i < N} f(i)` over any commutative ring. -/
def ipSum : Nat → (Nat → R) → R
  | 0, _ => zero
  | n + 1, f => add (ipSum n f) (f n)

omit [LawfulCommRing R] in
theorem stackPoly_even (A B : Nat → R) (x : Nat) : stackPoly A B (2 * x) = A x := by
  unfold stackPoly
  have hm : (2 * x) % 2 = 0 := Nat.mul_mod_right 2 x
  have hd : (2 * x) / 2 = x := Nat.mul_div_right x (by decide : 0 < 2)
  simp [hm, hd]

omit [LawfulCommRing R] in
theorem stackPoly_odd (A B : Nat → R) (x : Nat) : stackPoly A B (2 * x + 1) = B x := by
  unfold stackPoly
  have hm : (2 * x + 1) % 2 = 1 := by omega
  have hd : (2 * x + 1) / 2 = x := by omega
  simp [hm, hd]

theorem stackWeight_even (wA wB : Nat → R) (xi : R) (x : Nat) :
    stackWeight wA wB xi (2 * x) = wA x := by
  unfold stackWeight
  have hm : (2 * x) % 2 = 0 := Nat.mul_mod_right 2 x
  have hd : (2 * x) / 2 = x := Nat.mul_div_right x (by decide : 0 < 2)
  simp [hm, hd]

theorem stackWeight_odd (wA wB : Nat → R) (xi : R) (x : Nat) :
    stackWeight wA wB xi (2 * x + 1) = mul xi (wB x) := by
  unfold stackWeight
  have hm : (2 * x + 1) % 2 = 1 := by omega
  have hd : (2 * x + 1) / 2 = x := by omega
  simp [hm, hd]

/-- Low-variable fold of `stackPoly A B` at `b` is `(1 - b) A + b B`. -/
theorem foldLow_stackPoly (A B : Nat → R) (b : R) :
    foldLow (stackPoly A B) b = fun j => add (mul (sub one b) (A j)) (mul b (B j)) := by
  funext j
  unfold foldLow
  rw [stackPoly_even, stackPoly_odd]
  field_alg

/-- **Slice preservation (`b = 0`).** Evaluating `G` at `(0, xs)` recovers `A~(xs)` identically
    (justifying `point = [0] ++ ...` in `verify_pair_with_rem:897, 1016`). -/
theorem mle_stackPoly_zero (A B : Nat → R) (xs : List R) :
    mle (stackPoly A B) (zero :: xs) = mle A xs := by
  have hf : foldLow (stackPoly A B) zero = A := by
    rw [foldLow_stackPoly]
    funext j; field_alg
  show foldAll (foldLow (stackPoly A B) zero) xs 0 = foldAll A xs 0
  rw [hf]

/-- **Slice preservation (`b = 1`).** Evaluating `G` at `(1, xs)` recovers `B~(xs)` identically
    (justifying `point = [1] ++ ...` in `verify_pair_with_rem:907, 1026`). -/
theorem mle_stackPoly_one (A B : Nat → R) (xs : List R) :
    mle (stackPoly A B) (one :: xs) = mle B xs := by
  have hf : foldLow (stackPoly A B) one = B := by
    rw [foldLow_stackPoly]
    funext j; field_alg
  show foldAll (foldLow (stackPoly A B) one) xs 0 = foldAll B xs 0
  rw [hf]

/-- **General multilinear stacking identity:** `G~(b, xs) = (1 - b) A~(xs) + b B~(xs)`. -/
theorem mle_stackPoly (A B : Nat → R) (b : R) (xs : List R) :
    mle (stackPoly A B) (b :: xs) = add (mul (sub one b) (mle A xs)) (mul b (mle B xs)) := by
  change mle (foldLow (stackPoly A B) b) xs = _
  rw [foldLow_stackPoly, mle_add, mle_scale, mle_scale]

/-- **Stacked inner-product identity (`pair.rs:348`).** Combining `G = stackPoly A B` against
    `w_G = stackWeight wA wB xi` over `2 N` cells equals `⟨A, w_A⟩ + ξ ⟨B, w_B⟩`. -/
theorem innerProd_stack (A B wA wB : Nat → R) (xi : R) : ∀ N : Nat,
    ipSum (2 * N) (fun i => mul (stackPoly A B i) (stackWeight wA wB xi i)) =
      add (ipSum N (fun x => mul (A x) (wA x))) (mul xi (ipSum N (fun x => mul (B x) (wB x))))
  | 0 => by show zero = add zero (mul xi zero); field_alg
  | N + 1 => by
    have h2 : 2 * (N + 1) = (2 * N + 1) + 1 := by omega
    rw [h2]
    show add (add (ipSum (2 * N) _) (mul (stackPoly A B (2 * N)) (stackWeight wA wB xi (2 * N))))
           (mul (stackPoly A B (2 * N + 1)) (stackWeight wA wB xi (2 * N + 1))) =
      add (add (ipSum N _) (mul (A N) (wA N))) (mul xi (add (ipSum N _) (mul (B N) (wB N))))
    rw [innerProd_stack A B wA wB xi N, stackPoly_even, stackPoly_odd,
      stackWeight_even, stackWeight_odd]
    field_alg

end StackingAlgebra

section StackingSoundness

variable {F : Type} [LawfulIntegralDomain F] [DecidableEq F]

/-- **Single-merge Schwartz–Zippel batching bound.** If either constituent claim fails
    (`valA ≠ sigA ∨ valB ≠ sigB`), at most `1` challenge `ξ` in any `Nodup` domain `S` satisfies
    `valA + ξ · valB = sigA + ξ · sigB`. -/
theorem stack_batch_bad_le_one (valA sigA valB sigB : F)
    (hbad : valA ≠ sigA ∨ valB ≠ sigB) (S : List F) (hS : S.Nodup) :
    (S.filter fun xi => decide (add valA (mul xi valB) = add sigA (mul xi sigB))).length ≤ 1 := by
  let q : UniPoly F := ⟨[sub valA sigA, sub valB sigB]⟩
  have hfilt : (S.filter fun xi => decide (add valA (mul xi valB) = add sigA (mul xi sigB))) =
      S.filter fun xi => decide (q.eval xi = zero) := by
    apply List.filter_congr
    intro xi _
    apply decide_eq_decide.mpr
    have hq : q.eval xi = sub (add valA (mul xi valB)) (add sigA (mul xi sigB)) := by
      show add (sub valA sigA) (mul xi (add (sub valB sigB) (mul xi zero))) = _
      field_alg
    rw [hq, LawfulIntegralDomain.sub_eq_zero_iff]
  rw [hfilt]
  apply schwartzZippel_roots_le_deg 1 q S hS (by simp [q])
  rcases hbad with hA | hB
  · exact ⟨sub valA sigA, by simp [q], fun hz => hA (eq_of_sub_eq_zero hz)⟩
  · exact ⟨sub valB sigB, by simp [q], fun hz => hB (eq_of_sub_eq_zero hz)⟩

private def pairsOf {A B : Type} (xs : List A) (ys : List B) : List (A × B) :=
  xs.flatMap fun a => ys.map fun b => (a, b)

private theorem length_pairsOf {A B : Type} (xs : List A) (ys : List B) :
    (pairsOf xs ys).length = xs.length * ys.length := by
  induction xs with
  | nil => simp [pairsOf]
  | cons a xs ih =>
    unfold pairsOf at ih ⊢
    rw [List.flatMap_cons, List.length_append, List.length_map, ih, List.length_cons,
      Nat.succ_mul, Nat.add_comm]

/-- **Two-stage 3-commitment joint stacking soundness (`batch`, `psi`, `phase2_late`).**
    Across all `|S|^2` challenge pairs `(ξ, ξ_rem) ∈ S × S` (`S.Nodup`, `0 < |S|`), if ANY of the
    three constituent claims fails (`valA ≠ sigA ∨ valB ≠ sigB ∨ valC ≠ sigC`), the stacked
    running claim `(valA + ξ · valB) + ξ_rem · valC = (sigA + ξ · sigB) + ξ_rem · sigC` holds on
    at most fraction `2 / |S|` of pairs `(ξ, ξ_rem)`. -/
theorem three_commit_joint_stack_sound
    (valA sigA valB sigB valC sigC : F)
    (hbad : valA ≠ sigA ∨ valB ≠ sigB ∨ valC ≠ sigC)
    (S : List F) (hS : S.Nodup) (hSpos : 0 < S.length) :
    let bad := (pairsOf S S).filter fun p =>
      decide (add (add valA (mul p.1 valB)) (mul p.2 valC) =
        add (add sigA (mul p.1 sigB)) (mul p.2 sigC))
    Frac.ofDiv bad.length (pairsOf S S).length ≤ ⟨2, S.length, hSpos⟩ := by
  intro bad
  have htot : (pairsOf S S).length = S.length * S.length := length_pairsOf S S
  have htotPos : 0 < (pairsOf S S).length := htot ▸ Nat.mul_pos hSpos hSpos
  apply sz_frac_le htotPos hSpos
  rw [htot]
  -- Count bad pairs row-by-row over `ξ ∈ S`
  have hrow : ∀ (L : List F),
      ((L.flatMap fun xi => S.map fun xr => (xi, xr)).filter fun p =>
        decide (add (add valA (mul p.1 valB)) (mul p.2 valC) =
          add (add sigA (mul p.1 sigB)) (mul p.2 sigC))).length ≤
      (L.filter fun xi => decide (add valA (mul xi valB) = add sigA (mul xi sigB))).length * S.length +
        L.length := by
    intro L
    induction L with
    | nil => simp
    | cons xi L ih =>
      rw [List.flatMap_cons, List.filter_append, List.length_append, List.filter_map, List.length_map,
        List.filter_cons, List.length_cons]
      by_cases hxi : add valA (mul xi valB) = add sigA (mul xi sigB)
      · simp only [decide_eq_true hxi, ↓reduceIte, List.length_cons, Nat.succ_mul]
        have hle : (S.filter (((fun p : F × F =>
            decide (add (add valA (mul p.1 valB)) (mul p.2 valC) =
              add (add sigA (mul p.1 sigB)) (mul p.2 sigC))) ∘ fun xr => (xi, xr)))).length ≤ S.length :=
          List.length_filter_le _ S
        omega
      · simp only [decide_eq_false hxi, Bool.false_eq_true, ↓reduceIte]
        have h1 : (S.filter (((fun p : F × F =>
            decide (add (add valA (mul p.1 valB)) (mul p.2 valC) =
              add (add sigA (mul p.1 sigB)) (mul p.2 sigC))) ∘ fun xr => (xi, xr)))).length ≤ 1 :=
          stack_batch_bad_le_one (add valA (mul xi valB)) (add sigA (mul xi sigB)) valC sigC
            (Or.inl hxi) S hS
        omega
  by_cases hAB : valA ≠ sigA ∨ valB ≠ sigB
  · have h1 := stack_batch_bad_le_one valA sigA valB sigB hAB S hS
    have h2 : bad.length ≤
        (S.filter fun xi => decide (add valA (mul xi valB) = add sigA (mul xi sigB))).length * S.length +
          S.length := hrow S
    have hbadLe : bad.length ≤ 2 * S.length := by
      have : (S.filter fun xi => decide (add valA (mul xi valB) = add sigA (mul xi sigB))).length * S.length ≤
          1 * S.length := Nat.mul_le_mul_right S.length h1
      omega
    have hmul : bad.length * S.length ≤ (2 * S.length) * S.length := Nat.mul_le_mul_right S.length hbadLe
    simpa [Nat.mul_assoc] using hmul
  · have hC : valC ≠ sigC := by
      rcases hbad with hA | hB | hC
      · exact absurd (Or.inl hA) hAB
      · exact absurd (Or.inr hB) hAB
      · exact hC
    have hrowC : ∀ (L : List F),
        ((L.flatMap fun xi => S.map fun xr => (xi, xr)).filter fun p =>
          decide (add (add valA (mul p.1 valB)) (mul p.2 valC) =
            add (add sigA (mul p.1 sigB)) (mul p.2 sigC))).length ≤ L.length := by
      intro L
      induction L with
      | nil => simp
      | cons xi L ih =>
        rw [List.flatMap_cons, List.filter_append, List.length_append, List.filter_map, List.length_map,
          List.length_cons]
        have h1 : (S.filter (((fun p : F × F =>
            decide (add (add valA (mul p.1 valB)) (mul p.2 valC) =
              add (add sigA (mul p.1 sigB)) (mul p.2 sigC))) ∘ fun xr => (xi, xr)))).length ≤ 1 :=
          stack_batch_bad_le_one (add valA (mul xi valB)) (add sigA (mul xi sigB)) valC sigC
            (Or.inr hC) S hS
        omega
    have hbadLe : bad.length ≤ S.length := hrowC S
    have hmul : bad.length * S.length ≤ S.length * S.length := Nat.mul_le_mul_right S.length hbadLe
    have h2 : S.length * S.length ≤ 2 * (S.length * S.length) := by omega
    exact Nat.le_trans hmul h2

omit [DecidableEq F] in
/-- **Falsifier (why third-commitment shift checks are load-bearing):** if a weakened verifier
    omits the `b = 1` shift opening against the third commitment (`C = 0`), a cheating prover can
    substitute the constant-`1` polynomial on the `b = 1` half of `G_next = stackPoly A (fun _ => 1)`
    so `G_next~(0, x) = A~(x)` still passes `A`'s checks while `G_next~(1, x) = 1 ≠ 0 = C~(x)`
    forges the Phase-2 claim `1` for every challenge `ξ_rem`. -/
theorem unconstrained_third_commit_forges_claim (A : Nat → F) (xs : List F) :
    let C : Nat → F := fun _ => zero
    let G_forged : Nat → F := stackPoly A (fun _ => one)
    mle G_forged (zero :: xs) = mle A xs ∧
      mle G_forged (one :: xs) = one ∧
      mle C xs = zero ∧
      mle G_forged (one :: xs) ≠ mle C xs := by
  intro C G_forged
  have h0 : mle G_forged (zero :: xs) = mle A xs := mle_stackPoly_zero A (fun _ => one) xs
  have h1 : mle G_forged (one :: xs) = one := by
    rw [mle_stackPoly_one A (fun _ => one) xs]
    exact mle_const one xs
  have hC : mle C xs = zero := mle_const zero xs
  refine ⟨h0, h1, hC, ?_⟩
  rw [h1, hC]
  exact fun h => LawfulIntegralDomain.zero_ne_one h.symm

end StackingSoundness

/-! ## 2. Joint Phase-2 Verifier Mode Separation & Three-Layout Claim Extraction (`zk.rs`) -/

section ModeAndExtraction

/-- Opening layout modes accepted by `verify_zk_piop` (`crates/dsig-piop/src/zk.rs:2529-2534`). -/
inductive LinkedOpeningMode where
  | jointPhase2Late
  | legacySplitBatch
  deriving DecidableEq, Repr

/-- Exact mirror of `zk.rs:2529-2534`:
    `legacy_linked = is_p256_linked && has_batch_rem`;
    `joint_late = is_p256_linked && !legacy_linked`;
    rejects unless `has_phase2_no_standalone_proof == joint_late`. -/
def linkedModeCheck (isP256Linked hasBatchRem phase2ProofNone : Bool) : Option LinkedOpeningMode :=
  let legacyLinked := isP256Linked && hasBatchRem
  let jointLate := isP256Linked && !legacyLinked
  if phase2ProofNone != jointLate then none
  else if jointLate then some .jointPhase2Late
  else some .legacySplitBatch

/-- **Strict mode separation (`zk.rs:2529-2534`).** On `p256_ecdsa_a_linked`, a proof passes
    `linkedModeCheck` iff it is either purely joint-late (`hasBatchRem = false ∧ phase2ProofNone = true`,
    authenticated under `LABEL_OPEN_PAIR_PHASE2`) or purely legacy split-batch
    (`hasBatchRem = true ∧ phase2ProofNone = false`, authenticated under `open-pair` + standalone
    `LABEL_OPEN_PHASE2`). Mixed wire shapes are unconditionally rejected. -/
theorem joint_vs_legacy_mode_disjoint (hasBatchRem phase2ProofNone : Bool) :
    (linkedModeCheck true hasBatchRem phase2ProofNone = some .jointPhase2Late ↔
      hasBatchRem = false ∧ phase2ProofNone = true) ∧
    (linkedModeCheck true hasBatchRem phase2ProofNone = some .legacySplitBatch ↔
      hasBatchRem = true ∧ phase2ProofNone = false) ∧
    (hasBatchRem = phase2ProofNone → linkedModeCheck true hasBatchRem phase2ProofNone = none) := by
  cases hasBatchRem <;> cases phase2ProofNone <;> decide

/-- **Three-commitment batched claim extraction.** When the staggered 3-commitment WHIR opening
    binds tables `(B_batch, B_psi, B_late)` for layouts `(L_batch, L_psi, L_late)` (in `3752663`:
    `21`, `19`, and `14` variables) and every batched claim holds on its assigned commitment,
    every original column, Libra-mask, inverse-limb, and Phase-2 late claim holds on the
    corresponding cut sub-table. -/
theorem joint_three_layout_claims_sound {R : Type} [LawfulCommRing R]
    (L_batch L_psi L_late : Dsig.Piop.Batch.Layout)
    (B_batch B_psi B_late : Nat → R)
    (clBatch clPsi clLate : List (Dsig.Piop.Batch.Claim R))
    (hsB : ∀ c ∈ clBatch, c.point.length = L_batch.width c.table)
    (hsP : ∀ c ∈ clPsi, c.point.length = L_psi.width c.table)
    (hsL : ∀ c ∈ clLate, c.point.length = L_late.width c.table)
    (haB : ∀ c ∈ clBatch, mle B_batch (batchPoint L_batch c.table c.point) = c.value)
    (haP : ∀ c ∈ clPsi, mle B_psi (batchPoint L_psi c.table c.point) = c.value)
    (haL : ∀ c ∈ clLate, mle B_late (batchPoint L_late c.table c.point) = c.value) :
    (∀ c ∈ clBatch, mle (cut L_batch B_batch c.table) c.point = c.value) ∧
    (∀ c ∈ clPsi, mle (cut L_psi B_psi c.table) c.point = c.value) ∧
    (∀ c ∈ clLate, mle (cut L_late B_late c.table) c.point = c.value) :=
  ⟨batch_claim_sound L_batch B_batch clBatch hsB haB,
   batch_claim_sound L_psi B_psi clPsi hsP haP,
   batch_claim_sound L_late B_late clLate hsL haL⟩

private theorem except_eq_ok_of_isOk {ε : Type} : ∀ {x : Except ε Unit}, x.isOk = true → x = .ok ()
  | .ok (), _ => rfl
  | .error _, h => by simp [Except.isOk, Except.toBool] at h

/-- Kernel-checked schema validation of `p256EcdsaDescriptorALinked` (discharging `hval` via
    `ByteTrie` reflection in `Dsig.Ir.ValidateFast` under pure kernel reduction). -/
theorem p256EcdsaDescriptorALinked_valid :
    validateDescriptor p256EcdsaDescriptorALinked = .ok () :=
  Dsig.Ir.ValidateFast.validateDescriptor_of_fastValidate p256EcdsaDescriptorALinked
    (by decide +kernel)

/-- Kernel-checked `evalChecks` validation of `p256EcdsaDescriptorALinked` (discharging `hvalEv`). -/
theorem p256EcdsaDescriptorALinked_evalChecks_valid :
    validateEvalChecks p256EcdsaDescriptorALinked = .ok () :=
  except_eq_ok_of_isOk (by decide +kernel)

/-- Maximum `ell` of any Libra mask slot emitted by `verifyZk` on descriptor `d` with grouping `K`. -/
def maxLibraEll (d : CanonicalDescriptor) (K : Nat) : Nat :=
  let zcEll := ((zcTables d).map fun ti =>
    ellOf (((gatesOf d ti).map fun g => exprDegree g.expr).foldr max 0 + 2)).foldr max 0
  let invEll := ((gkrTables d).map fun ti => ellOf (3 + maxGroup d K ti)).foldr max 0
  let chEll := if (gkrTables d).isEmpty && (evalTables d).isEmpty then 0 else ellOf (chanDeg d K)
  max zcEll (max invEll chEll)

/-- Global inverse-group table lookup: which `(ti, mOf d ti)` owns global group `g`. -/
def psiGroupInfo (d : CanonicalDescriptor) (K : Nat) (g : Nat) : Option (Nat × Nat) :=
  ((groupOffsets d K (gkrTables d) 0).find? fun (ti, g0) =>
    decide (g0 ≤ g ∧ g < g0 + (groupsAt d K ti).length)).map fun (ti, _) => (ti, mOf d ti)

/-- Well-formedness invariant satisfied by every `ZClaims` returned by `verifyZk` on a validated
    descriptor `d` with grouping `K` (proved constructively in `verifyZk_claims_wf`). -/
def ZClaimsWF {F : Type} (d : CanonicalDescriptor) (K : Nat) (cls : ZClaims F) : Prop :=
  (∀ cl ∈ cls.cols,
    cl.table < d.tables.length ∧
    (∃ nm, (d.tables.getD cl.table ⟨"", 0, []⟩).columns[cl.column]? = some (.committed nm)) ∧
    cl.point.length = mOf d cl.table) ∧
  (∀ cl ∈ cls.libra,
    cl.slot < zcRounds d + invRounds d + (nMax d + 2) ∧
    cl.ell ≤ maxLibraEll d K) ∧
  (∀ cl ∈ cls.psi,
    cl.limb < 5 ∧
    ∃ ti, psiGroupInfo d K cl.group = some (ti, cl.point.length))

/-! ### Verifier claim well-formedness (`verifyZk_claims_wf`) -/

private theorem except_bind_ok {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {b : β}
    (h : (x >>= f) = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with
  | error e => cases h
  | ok a => exact ⟨a, rfl, h⟩

private theorem scZ_point_length {F : Type} [LawfulField F] [DecidableEq F]
    {ι : Fp61 → F} {σ : Type} {ch : ZChan F σ} {deg : Nat} :
    ∀ (n : Nat) (c : F) (pref : List F) (s : σ) (pt : List F) (red : F) (s' : σ),
      scZ ι ch deg n c pref s = .ok ((pt, red), s') → pt.length = pref.length + n
  | 0, _, pref, _, pt, _, _, h => by
    simp only [scZ, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨⟨rfl, _⟩, _⟩ := h; simp
  | n + 1, c, pref, s, pt, red, s', h => by
    unfold scZ at h
    obtain ⟨⟨msg, s1⟩, _, h⟩ := except_bind_ok h
    obtain ⟨⟨r, s2⟩, _, h⟩ := except_bind_ok h
    have ih := scZ_point_length n (nodeNextRust (node ι) c msg r) (pref ++ [r]) s2 pt red s' h
    simp only [List.length_append, List.length_singleton] at ih
    omega

private theorem maskedSc_wf {F : Type} [LawfulField F] [DecidableEq F]
    {ι : Fp61 → F} {σ : Type} {ch : ZChan F σ} {rounds rawDeg slot0 : Nat} {s s' : σ}
    {pt : List F} {f : F} {lc : List (LibraClaim F)}
    (h : maskedSc ι ch rounds rawDeg slot0 s = .ok (((pt, f), lc), s')) :
    pt.length = rounds ∧ ∀ cl ∈ lc, slot0 ≤ cl.slot ∧ cl.slot < slot0 + rounds ∧ cl.ell = ellOf rawDeg := by
  unfold maskedSc at h
  obtain ⟨s1, _, h⟩ := except_bind_ok h
  obtain ⟨⟨ms, s2⟩, _, h⟩ := except_bind_ok h
  obtain ⟨⟨rho, s3⟩, _, h⟩ := except_bind_ok h
  obtain ⟨⟨⟨pt0, red⟩, s4⟩, h4, h⟩ := except_bind_ok h
  obtain ⟨⟨ge, s5⟩, _, h⟩ := except_bind_ok h
  simp only [Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨⟨⟨rfl, _⟩, rfl⟩, _⟩ := h
  have hpt := scZ_point_length rounds _ [] s3 pt0 red s4 h4
  simp only [List.length_nil, Nat.zero_add] at hpt
  refine ⟨hpt, fun cl hcl => ?_⟩
  simp only [List.mem_map] at hcl
  obtain ⟨⟨⟨r, g⟩, i⟩, hmem, rfl⟩ := hcl
  have hi := List.mem_zipIdx hmem
  have hlt : i < (pt0.zip ge).length := by omega
  have hlt' : i < rounds := by
    rw [List.length_zip, hpt] at hlt
    exact Nat.lt_of_lt_of_le hlt (Nat.min_le_left _ _)
  dsimp only
  exact ⟨by omega, by omega, rfl⟩

private theorem readZ_wf {F : Type} [LawfulField F] [DecidableEq F]
    {ι : Fp61 → F} {σ : Type} {ch : ZChan F σ} {d : CanonicalDescriptor} {pub : TableAssignment}
    {ti : Nat} {refs : List Nat} {pt : List F} {label : List UInt8} {s s' : σ}
    {val : Nat → F} {cls : List (ColClaim F)}
    (h : readZ ι ch d pub ti refs pt label s = .ok ((val, cls), s')) :
    ∀ cl ∈ cls, cl.table = ti ∧ cl.point = pt ∧
      ∃ nm, (d.tables.getD ti ⟨"", 0, []⟩).columns[cl.column]? = some (.committed nm) := by
  unfold readZ at h
  obtain ⟨⟨vals, s1⟩, _, h⟩ := except_bind_ok h
  simp only [Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨⟨_, rfl⟩, _⟩ := h
  intro cl hcl
  simp only [List.mem_map, List.mem_filter] at hcl
  obtain ⟨c, ⟨_, hsent⟩, rfl⟩ := hcl
  refine ⟨rfl, rfl, ?_⟩
  unfold isSent at hsent
  cases hc : (d.tables.getD ti ⟨"", 0, []⟩).columns[c]? with
  | none => rw [hc] at hsent; cases hsent
  | some col =>
    rw [hc] at hsent
    cases col with
    | committed nm => exact ⟨nm, rfl⟩
    | pubCol _ => simp at hsent
    | preprocessedIndex _ => simp at hsent
    | preprocessedValues _ _ => simp at hsent

private theorem readPsi_wf {F : Type} [LawfulField F] [DecidableEq F]
    {limb : Nat → F} {σ : Type} {ch : ZChan F σ} {G group0 : Nat} {pt : List F}
    {label : List UInt8} {s s' : σ} {comb : List F} {cls : List (PsiClaim F)}
    (h : readPsi limb ch G group0 pt label s = .ok ((comb, cls), s')) :
    ∀ cl ∈ cls, group0 ≤ cl.group ∧ cl.group < group0 + G ∧ cl.limb < 5 ∧ cl.point = pt := by
  unfold readPsi at h
  obtain ⟨⟨pe, s1⟩, _, h⟩ := except_bind_ok h
  simp only [Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨⟨_, rfl⟩, _⟩ := h
  intro cl hcl
  simp only [List.mem_flatMap, List.mem_map, List.mem_range] at hcl
  obtain ⟨k, hk, ⟨l, hl, rfl⟩⟩ := hcl
  dsimp only
  exact ⟨by omega, by omega, hl, rfl⟩

private theorem drawN_ok {F : Type} {σ : Type} {ch : ZChan F σ} :
    ∀ (n : Nat) (s : σ) (xs : List F) (s' : σ), drawN ch n s = .ok (xs, s') → xs.length = n
  | 0, _, xs, _, h => by simp only [drawN, Except.ok.injEq, Prod.mk.injEq] at h; rw [← h.1]; rfl
  | n + 1, s, xs, s', h => by
    unfold drawN at h
    obtain ⟨⟨r, s1⟩, _, h⟩ := except_bind_ok h
    obtain ⟨⟨rs, s2⟩, h2, h⟩ := except_bind_ok h
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    rw [← h.1, List.length_cons, drawN_ok n s1 rs s2 h2]

private theorem mem_offsets_bound (d : CanonicalDescriptor) :
    ∀ (ts : List Nat) (o : Nat) (ti slot0 : Nat),
      (ti, slot0) ∈ offsets d ts o → ti ∈ ts ∧ o ≤ slot0 ∧ slot0 + mOf d ti ≤ o + (ts.map (mOf d)).sum
  | [], _, _, _, h => by cases h
  | t :: ts, o, ti, slot0, h => by
    simp only [offsets, List.mem_cons, Prod.mk.injEq, List.map_cons, List.sum_cons] at h ⊢
    rcases h with ⟨rfl, rfl⟩ | h
    · exact ⟨.inl rfl, Nat.le_refl _, by omega⟩
    · obtain ⟨hm, hlo, hhi⟩ := mem_offsets_bound d ts (o + mOf d t) ti slot0 h
      exact ⟨.inr hm, by omega, by omega⟩

private theorem mem_groupOffsets_in_gkr (d : CanonicalDescriptor) (K : Nat) :
    ∀ (ts : List Nat) (o : Nat) (ti g0 : Nat),
      (ti, g0) ∈ groupOffsets d K ts o → ti ∈ ts
  | [], _, _, _, h => by cases h
  | t :: ts, o, ti, g0, h => by
    simp only [groupOffsets, List.mem_cons, Prod.mk.injEq] at h ⊢
    rcases h with ⟨rfl, _⟩ | h
    · exact .inl rfl
    · exact .inr (mem_groupOffsets_in_gkr d K ts _ ti g0 h)

private theorem groupOffsets_find_unique (d : CanonicalDescriptor) (K : Nat) :
    ∀ (ts : List Nat) (o : Nat) (ti g0 g : Nat),
      (ti, g0) ∈ groupOffsets d K ts o → g0 ≤ g → g < g0 + (groupsAt d K ti).length →
      (groupOffsets d K ts o).find? (fun p => decide (p.2 ≤ g ∧ g < p.2 + (groupsAt d K p.1).length)) =
        some (ti, g0)
  | [], _, _, _, _, h, _, _ => by cases h
  | t :: ts, o, ti, g0, g, hmem, hlo, hhi => by
    have hrest : ∀ (p : Nat × Nat), p ∈ groupOffsets d K ts (o + (groupsAt d K t).length) →
        o + (groupsAt d K t).length ≤ p.2 := by
      have aux : ∀ (us : List Nat) (o' : Nat) (p : Nat × Nat), p ∈ groupOffsets d K us o' → o' ≤ p.2 := by
        intro us; induction us with
        | nil => intro _ _ hp; cases hp
        | cons u us ih =>
          intro o' p hp
          simp only [groupOffsets, List.mem_cons] at hp
          rcases hp with rfl | hp
          · exact Nat.le_refl _
          · exact Nat.le_trans (Nat.le_add_right _ _) (ih _ _ hp)
      exact aux ts (o + (groupsAt d K t).length)
    simp only [groupOffsets, List.mem_cons, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl⟩ | hmem
    · have htrue : decide (g0 ≤ g ∧ g < g0 + (groupsAt d K ti).length) = true :=
        decide_eq_true ⟨hlo, hhi⟩
      simp only [groupOffsets, List.find?_cons, htrue]
    · have hge := hrest (ti, g0) hmem
      have hfalse : decide (o ≤ g ∧ g < o + (groupsAt d K t).length) = false :=
        decide_eq_false (by omega)
      simp only [groupOffsets, List.find?_cons, hfalse]
      exact groupOffsets_find_unique d K ts (o + (groupsAt d K t).length) ti g0 g hmem hlo hhi

private theorem psiGroupInfo_of_mem (d : CanonicalDescriptor) (K : Nat) {ti g0 g : Nat}
    (hmem : (ti, g0) ∈ groupOffsets d K (gkrTables d) 0)
    (hlo : g0 ≤ g) (hhi : g < g0 + (groupsAt d K ti).length) :
    psiGroupInfo d K g = some (ti, mOf d ti) := by
  unfold psiGroupInfo
  rw [groupOffsets_find_unique d K (gkrTables d) 0 ti g0 g hmem hlo hhi]
  rfl

private theorem foldr_max_ge {α : Type} (f : α → Nat) :
    ∀ (l : List α) (a : α), a ∈ l → f a ≤ (l.map f).foldr max 0
  | [], _, h => by cases h
  | x :: xs, a, h => by
    simp only [List.mem_cons] at h
    simp only [List.map_cons, List.foldr_cons]
    rcases h with rfl | h
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (foldr_max_ge f xs a h) (Nat.le_max_right _ _)

private theorem logRows_le_nMax (d : CanonicalDescriptor) {ti : Nat} (hti : ti < d.tables.length) :
    (d.tables.getD ti ⟨"", 0, []⟩).logRows ≤ nMax d := by
  unfold nMax
  have hne : d.tables.isEmpty = false := by
    cases ht : d.tables with
    | nil => rw [ht] at hti; simp at hti
    | cons _ _ => rfl
  rw [hne]
  simp only [Bool.false_eq_true, ↓reduceIte]
  have hmem : d.tables.getD ti ⟨"", 0, []⟩ ∈ d.tables := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hti, Option.getD_some]
    exact List.getElem_mem hti
  exact Nat.le_trans (foldr_max_ge (·.logRows) d.tables _ hmem) (Nat.le_max_left _ _)

private theorem rOf_le_nMax (d : CanonicalDescriptor) {ti : Nat} (hti : ti < d.tables.length) :
    rOf d ti ≤ nMax d := by
  have h1 := logRows_le_nMax d hti
  have h2 : minBlindedRowVars ≤ nMax d := by unfold nMax; exact Nat.le_max_right _ _
  unfold rOf rowVars
  omega

private theorem zcTables_lt (d : CanonicalDescriptor) {ti : Nat} (h : ti ∈ zcTables d) :
    ti < d.tables.length := by
  unfold zcTables at h
  simp only [List.mem_filter, List.mem_range] at h
  exact h.1

private theorem gkrTables_lt (d : CanonicalDescriptor) {ti : Nat} (h : ti ∈ gkrTables d) :
    ti < d.tables.length := by
  unfold gkrTables at h
  simp only [List.mem_filter, List.mem_range] at h
  exact h.1

private theorem evalTables_lt (d : CanonicalDescriptor) {ti : Nat} (h : ti ∈ evalTables d) :
    ti < d.tables.length := by
  unfold evalTables at h
  simp only [List.mem_filter, List.mem_range] at h
  exact h.1

private theorem mapZ_wf {α F σ : Type} (P : ZClaims F → Prop)
    (hemp : P .empty) (happ : ∀ a b, P a → P b → P (a.app b))
    (f : α → σ → Except ZErr (ZClaims F × σ)) :
    ∀ (xs : List α) (s s' : σ) (cls : ZClaims F),
      (∀ x ∈ xs, ∀ s0 cls0 s1, f x s0 = .ok (cls0, s1) → P cls0) →
      mapZ f xs s = .ok (cls, s') → P cls
  | [], _, _, _, _, h => by
    simp only [mapZ, Except.ok.injEq, Prod.mk.injEq] at h
    rw [← h.1]; exact hemp
  | x :: xs, s, s', cls, hf, h => by
    unfold mapZ at h
    obtain ⟨⟨a, s1⟩, h1, h⟩ := except_bind_ok h
    obtain ⟨⟨b, s2⟩, h2, h⟩ := except_bind_ok h
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    rw [← h.1]
    exact happ a b (hf x List.mem_cons_self s a s1 h1)
      (mapZ_wf P hemp happ f xs s1 s2 b (fun y hy => hf y (List.mem_cons_of_mem _ hy)) h2)

private theorem ZClaimsWF_empty {F : Type} (d : CanonicalDescriptor) (K : Nat) :
    ZClaimsWF (F := F) d K .empty :=
  ⟨fun _ h => False.elim (List.not_mem_nil h),
   fun _ h => False.elim (List.not_mem_nil h),
   fun _ h => False.elim (List.not_mem_nil h)⟩

private theorem ZClaimsWF_app {F : Type} {d : CanonicalDescriptor} {K : Nat} {a b : ZClaims F}
    (ha : ZClaimsWF d K a) (hb : ZClaimsWF d K b) : ZClaimsWF d K (a.app b) := by
  refine ⟨fun cl hcl => ?_, fun cl hcl => ?_, fun cl hcl => ?_⟩
  · rcases List.mem_append.mp hcl with h | h; exact ha.1 cl h; exact hb.1 cl h
  · rcases List.mem_append.mp hcl with h | h; exact ha.2.1 cl h; exact hb.2.1 cl h
  · rcases List.mem_append.mp hcl with h | h; exact ha.2.2 cl h; exact hb.2.2 cl h

private theorem chanTables_wf {F σ : Type} [LawfulField F] [DecidableEq F]
    {ι : Fp61 → F} {limb : Nat → F} {ch : ZChan F σ}
    {d : CanonicalDescriptor} {pub : TableAssignment} {K : Nat} {lp : List F} {alpha : F}
    {bp ptb : List F} (hptb : ptb.length = nMax d + 2) :
    ∀ (tts : List (Nat × Nat)) (s s' : σ) (tot : F) (cls : ZClaims F),
      (∀ tt ∈ tts, tt ∈ groupOffsets d K (gkrTables d) 0) →
      chanTables ι limb ch d pub K lp alpha bp ptb tts s = .ok ((tot, cls), s') →
      ZClaimsWF d K cls
  | [], _, _, _, _, _, h => by
    simp only [chanTables, Except.ok.injEq, Prod.mk.injEq] at h
    rw [← h.1.2]; exact ZClaimsWF_empty d K
  | (ti, g0) :: tts, s, s', tot, cls, hmem, h => by
    unfold chanTables at h
    obtain ⟨⟨⟨a, ca⟩, s1⟩, h1, h⟩ := except_bind_ok h
    obtain ⟨⟨⟨b, cb⟩, s2⟩, h2, h⟩ := except_bind_ok h
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    rw [← h.1.2]
    refine ZClaimsWF_app ?_ (chanTables_wf hptb tts s1 s2 b cb
      (fun x hx => hmem x (List.mem_cons_of_mem _ hx)) h2)
    have htiMem : (ti, g0) ∈ groupOffsets d K (gkrTables d) 0 := hmem _ List.mem_cons_self
    have htiLt : ti < d.tables.length := gkrTables_lt d (mem_groupOffsets_in_gkr d K _ 0 ti g0 htiMem)
    have hrLe := rOf_le_nMax d htiLt
    unfold chanTable at h1
    obtain ⟨⟨⟨val, clsC⟩, s1'⟩, hr1, h1⟩ := except_bind_ok h1
    obtain ⟨⟨⟨psi, pcl⟩, s2'⟩, hr2, h1⟩ := except_bind_ok h1
    simp only [Except.ok.injEq, Prod.mk.injEq] at h1
    rw [← h1.1.2]
    have hsubLen : (ptb.take (rOf d ti) ++ (ptb.drop (nMax d)).take 2).length = mOf d ti := by
      simp only [List.length_append, List.length_take, List.length_drop, hptb, mOf]
      omega
    refine ⟨fun cl hcl => ?_, fun _ h => False.elim (List.not_mem_nil h), fun cl hcl => ?_⟩
    · obtain ⟨rfl, hpt, hcom⟩ := readZ_wf hr1 cl hcl
      exact ⟨htiLt, hcom, by rw [hpt]; exact hsubLen⟩
    · obtain ⟨hlo, hhi, hlimb, hpt⟩ := readPsi_wf hr2 cl hcl
      exact ⟨hlimb, ti, by rw [hpt, hsubLen]; exact psiGroupInfo_of_mem d K htiMem hlo hhi⟩

private theorem chanEvalTables_wf {F σ : Type} [LawfulField F] [DecidableEq F]
    {ι : Fp61 → F} {ch : ZChan F σ}
    {d : CanonicalDescriptor} {pub : TableAssignment} {K : Nat} {rho : F} {cw ptb : List F}
    (hptb : ptb.length = nMax d + 2) :
    ∀ (tis : List Nat) (s s' : σ) (tot : F) (cls : ZClaims F),
      (∀ ti ∈ tis, ti ∈ evalTables d) →
      chanEvalTables ι ch d pub rho cw ptb tis s = .ok ((tot, cls), s') →
      ZClaimsWF d K cls
  | [], _, _, _, _, _, h => by
    simp only [chanEvalTables, Except.ok.injEq, Prod.mk.injEq] at h
    rw [← h.1.2]; exact ZClaimsWF_empty d K
  | ti :: tis, s, s', tot, cls, hmem, h => by
    unfold chanEvalTables at h
    obtain ⟨⟨⟨a, ca⟩, s1⟩, h1, h⟩ := except_bind_ok h
    obtain ⟨⟨⟨b, cb⟩, s2⟩, h2, h⟩ := except_bind_ok h
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    rw [← h.1.2]
    refine ZClaimsWF_app ?_ (chanEvalTables_wf hptb tis s1 s2 b cb
      (fun x hx => hmem x (List.mem_cons_of_mem _ hx)) h2)
    have htiLt : ti < d.tables.length := evalTables_lt d (hmem _ List.mem_cons_self)
    have hrLe := rOf_le_nMax d htiLt
    unfold chanEvalTable at h1
    obtain ⟨⟨⟨val, clsC⟩, s1'⟩, hr1, h1⟩ := except_bind_ok h1
    obtain ⟨s2', _, h1⟩ := except_bind_ok h1
    simp only [Except.ok.injEq, Prod.mk.injEq] at h1
    rw [← h1.1.2]
    have hsubLen : (ptb.take (rOf d ti) ++ (ptb.drop (nMax d)).take 2).length = mOf d ti := by
      simp only [List.length_append, List.length_take, List.length_drop, hptb, mOf]
      omega
    refine ⟨fun cl hcl => ?_, fun _ h => False.elim (List.not_mem_nil h), fun _ h => False.elim (List.not_mem_nil h)⟩
    obtain ⟨rfl, hpt, hcom⟩ := readZ_wf hr1 cl hcl
    exact ⟨htiLt, hcom, by rw [hpt]; exact hsubLen⟩

/-- **Every accepted `verifyZk` transcript produces well-formed claims (`ZClaimsWF d K cls`)** whose
    column points match `mOf d cl.table`, whose Libra slots lie in `[0, zcRounds + invRounds + nMax + 2)`
    with `ell ≤ maxLibraEll d K`, and whose `psi` limb indices lie in `[0, 5)` with points matching
    their table's `mOf`. -/
theorem verifyZk_claims_wf {F σ : Type} [LawfulField F] [DecidableEq F]
    {ι : Fp61 → F} {limb : Nat → F} {ch : ZChan F σ}
    {d : CanonicalDescriptor} {pub : TableAssignment} {K : Nat} {pub2 : F → TableAssignment}
    {s : σ} {cls : ZClaims F}
    (h : verifyZk ι limb ch d pub K pub2 s = .ok cls) :
    ZClaimsWF d K cls := by
  unfold verifyZk at h
  obtain ⟨s1, _, h⟩ := except_bind_ok h
  obtain ⟨⟨pubC, s2⟩, _, h⟩ := except_bind_ok h
  obtain ⟨⟨alpha, s3⟩, _, h⟩ := except_bind_ok h
  obtain ⟨⟨beta, s4⟩, _, h⟩ := except_bind_ok h
  dsimp only at h
  have ⟨s5, h⟩ : ∃ s5,
      (do
        let (zc, s) ← mapZ (fun (x : Nat × Nat) s => zcZ ι ch d pubC x.1 x.2 s) (offsets d (zcTables d) 0) s5
        let (ic, s) ← mapZ (fun (x : (Nat × Nat) × (Nat × Nat)) s =>
          invZ ι limb ch d pubC K alpha (powers beta (maxArity d)) x.1.1 x.1.2 x.2.2 s)
          ((offsets d (gkrTables d) (zcRounds d)).zip (groupOffsets d K (gkrTables d) 0)) s
        if (gkrTables d).isEmpty && (evalTables d).isEmpty then .ok (zc.app ic)
        else do
          let (cc, _) ← channelZ ι limb ch d pubC K alpha (powers beta (maxArity d)) (zcRounds d + invRounds d) s
          .ok ((zc.app ic).app cc)) = .ok cls := by
    split at h
    · obtain ⟨s5, _, h'⟩ := except_bind_ok h; exact ⟨s5, h'⟩
    · obtain ⟨s5, _, h'⟩ := except_bind_ok h; exact ⟨s5, h'⟩
  obtain ⟨⟨zc, s6⟩, h6, h⟩ := except_bind_ok h
  dsimp only at h
  obtain ⟨⟨ic, s7⟩, h7, h⟩ := except_bind_ok h
  dsimp only at h
  have hzc : ZClaimsWF d K zc := by
    refine mapZ_wf (ZClaimsWF d K) (ZClaimsWF_empty d K) (fun _ _ => ZClaimsWF_app) _ _ s5 s6 zc ?_ h6
    intro ⟨ti, slot0⟩ hmem s0 cls0 s1' hzc1
    obtain ⟨htiMem, _, hslotHi⟩ := mem_offsets_bound d (zcTables d) 0 ti slot0 hmem
    have htiLt := zcTables_lt d htiMem
    unfold zcZ at hzc1
    dsimp only at hzc1
    obtain ⟨⟨g, q1⟩, _, hzc1⟩ := except_bind_ok hzc1
    dsimp only at hzc1
    obtain ⟨⟨tau, q2⟩, _, hzc1⟩ := except_bind_ok hzc1
    dsimp only at hzc1
    obtain ⟨⟨⟨⟨pt, f⟩, lc⟩, q3⟩, hd3, hzc1⟩ := except_bind_ok hzc1
    dsimp only at hzc1
    obtain ⟨⟨⟨val, clsC⟩, q4⟩, hd4, hzc1⟩ := except_bind_ok hzc1
    dsimp only at hzc1
    split at hzc1
    · simp only [Except.ok.injEq, Prod.mk.injEq] at hzc1
      rw [← hzc1.1]
      obtain ⟨hptLen, hlc⟩ := maskedSc_wf hd3
      refine ⟨fun cl hcl => ?_, fun cl hcl => ?_, fun _ h => False.elim (List.not_mem_nil h)⟩
      · obtain ⟨rfl, hpt, hcom⟩ := readZ_wf hd4 cl hcl
        exact ⟨htiLt, hcom, by rw [hpt]; exact hptLen⟩
      · obtain ⟨_, hlt, hell⟩ := hlc cl hcl
        have hzcR : slot0 + mOf d ti ≤ zcRounds d := by unfold zcRounds; omega
        have hellLe : ellOf (((gatesOf d ti).map fun g => exprDegree g.expr).foldr max 0 + 2) ≤ maxLibraEll d K := by
          unfold maxLibraEll
          exact Nat.le_trans
            (foldr_max_ge (fun t => ellOf (((gatesOf d t).map fun g => exprDegree g.expr).foldr max 0 + 2))
              (zcTables d) ti htiMem)
            (Nat.le_max_left _ _)
        exact ⟨by omega, by rw [hell]; exact hellLe⟩
    · cases hzc1
  have hic : ZClaimsWF d K ic := by
    refine mapZ_wf (ZClaimsWF d K) (ZClaimsWF_empty d K) (fun _ _ => ZClaimsWF_app) _ _ s6 s7 ic ?_ h7
    intro ⟨⟨ti, slot0⟩, ⟨ti', g0⟩⟩ hmem s0 cls0 s1' hinv1
    have htiEq : ti = ti' := by
      have aux : ∀ (ts : List Nat) (o1 o2 : Nat) (x : (Nat × Nat) × (Nat × Nat)),
          x ∈ (offsets d ts o1).zip (groupOffsets d K ts o2) → x.1.1 = x.2.1 := by
        intro ts; induction ts with
        | nil => intro _ _ _ hx; cases hx
        | cons t ts ih =>
          intro o1 o2 x hx
          simp only [offsets, groupOffsets, List.zip_cons_cons, List.mem_cons] at hx
          rcases hx with rfl | hx
          · rfl
          · exact ih _ _ _ hx
      exact aux (gkrTables d) (zcRounds d) 0 _ hmem
    subst htiEq
    have hmem1 : (ti, slot0) ∈ offsets d (gkrTables d) (zcRounds d) := (List.of_mem_zip hmem).1
    have hmem2 : (ti, g0) ∈ groupOffsets d K (gkrTables d) 0 := (List.of_mem_zip hmem).2
    obtain ⟨htiMem, _, hslotHi⟩ := mem_offsets_bound d (gkrTables d) (zcRounds d) ti slot0 hmem1
    have htiLt := gkrTables_lt d htiMem
    unfold invZ at hinv1
    dsimp only at hinv1
    obtain ⟨⟨io, q1⟩, _, hinv1⟩ := except_bind_ok hinv1
    dsimp only at hinv1
    obtain ⟨⟨tau, q2⟩, _, hinv1⟩ := except_bind_ok hinv1
    dsimp only at hinv1
    obtain ⟨⟨⟨⟨pt, f⟩, lc⟩, q3⟩, hd3, hinv1⟩ := except_bind_ok hinv1
    dsimp only at hinv1
    obtain ⟨⟨⟨val, clsC⟩, q4⟩, hd4, hinv1⟩ := except_bind_ok hinv1
    dsimp only at hinv1
    obtain ⟨⟨⟨psi, pcl⟩, q5⟩, hd5, hinv1⟩ := except_bind_ok hinv1
    dsimp only at hinv1
    split at hinv1
    · simp only [Except.ok.injEq, Prod.mk.injEq] at hinv1
      rw [← hinv1.1]
      obtain ⟨hptLen, hlc⟩ := maskedSc_wf hd3
      refine ⟨fun cl hcl => ?_, fun cl hcl => ?_, fun cl hcl => ?_⟩
      · obtain ⟨rfl, hpt, hcom⟩ := readZ_wf hd4 cl hcl
        exact ⟨htiLt, hcom, by rw [hpt]; exact hptLen⟩
      · obtain ⟨_, hlt, hell⟩ := hlc cl hcl
        have hinvR : slot0 + mOf d ti ≤ zcRounds d + invRounds d := by unfold invRounds; exact hslotHi
        have hellLe : ellOf (3 + maxGroup d K ti) ≤ maxLibraEll d K := by
          unfold maxLibraEll
          exact Nat.le_trans
            (foldr_max_ge (fun t => ellOf (3 + maxGroup d K t)) (gkrTables d) ti htiMem)
            (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))
        exact ⟨by omega, by rw [hell]; exact hellLe⟩
      · obtain ⟨hlo, hhi, hlimb, hpt⟩ := readPsi_wf hd5 cl hcl
        exact ⟨hlimb, ti, by rw [hpt, hptLen]; exact psiGroupInfo_of_mem d K hmem2 hlo hhi⟩
    · cases hinv1
  by_cases hem : ((gkrTables d).isEmpty && (evalTables d).isEmpty) = true
  · rw [ite_eq_left hem] at h
    simp only [Except.ok.injEq] at h
    rw [← h]
    exact ZClaimsWF_app hzc hic
  · rw [ite_eq_right hem] at h
    obtain ⟨⟨cc, s8⟩, h8, h⟩ := except_bind_ok h
    simp only [Except.ok.injEq] at h
    rw [← h]
    refine ZClaimsWF_app (ZClaimsWF_app hzc hic) ?_
    unfold channelZ at h8
    have hchBody : ∀ (lp : List F) (rho : F) (cw : List F) (q2 : σ),
        (do
          let s ← ch.count q2 ((gkrTables d).length + (evalTables d).length)
          let (((ptb, f), lc), s) ← maskedSc ι ch (nMax d + 2) (chanDeg d K) (zcRounds d + invRounds d) s
          let ((totB, clsB), s) ← chanTables ι limb ch d pubC K lp alpha (powers beta (maxArity d)) ptb
            (groupOffsets d K (gkrTables d) 0) s
          let ((totE, clsE), s) ← chanEvalTables ι ch d pubC rho cw ptb (evalTables d) s
          if f = add totB totE then
            Except.ok ((⟨clsB.cols ++ clsE.cols, lc, clsB.psi ++ clsE.psi⟩ : ZClaims F), s)
          else Except.error ZErr.channel) = Except.ok (cc, s8) →
        ZClaimsWF d K cc := by
      intro lp rho cw q2 hb
      obtain ⟨q3, _, hb⟩ := except_bind_ok hb
      dsimp only at hb
      obtain ⟨⟨⟨⟨ptb, f⟩, lc⟩, q4⟩, hc4, hb⟩ := except_bind_ok hb
      dsimp only at hb
      obtain ⟨⟨⟨totB, clsB⟩, q5⟩, hc5, hb⟩ := except_bind_ok hb
      dsimp only at hb
      obtain ⟨⟨⟨totE, clsE⟩, q6⟩, hc6, hb⟩ := except_bind_ok hb
      dsimp only at hb
      split at hb
      · simp only [Except.ok.injEq, Prod.mk.injEq] at hb
        rw [← hb.1]
        obtain ⟨hptb, hlc⟩ := maskedSc_wf hc4
        have hB := chanTables_wf hptb _ q4 q5 totB clsB (fun _ hx => hx) hc5
        have hE := chanEvalTables_wf (K := K) hptb _ q5 q6 totE clsE (fun _ hx => hx) hc6
        have hchEll : ellOf (chanDeg d K) ≤ maxLibraEll d K := by
          unfold maxLibraEll
          rw [ite_eq_right hem]
          exact Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)
        refine ⟨fun cl hcl => ?_, fun cl hcl => ?_, fun cl hcl => ?_⟩
        · rcases List.mem_append.mp hcl with h' | h'; exact hB.1 cl h'; exact hE.1 cl h'
        · obtain ⟨_, hlt, hell⟩ := hlc cl hcl
          exact ⟨hlt, by rw [hell]; exact hchEll⟩
        · rcases List.mem_append.mp hcl with h' | h'; exact hB.2.2 cl h'; exact hE.2.2 cl h'
      · cases hb
    have hchStep2 : ∀ (lp : List F) (q1 : σ),
        (do
          let ((rho, cw), s) ← if (evalTables d).isEmpty then Except.ok ((zero, []), q1) else do
            let (rho, s) ← ch.draw q1
            let (eps, s) ← ch.draw s
            Except.ok ((rho, (powers eps (d.evalChecks.length + 1)).drop 1), s)
          let s ← ch.count s ((gkrTables d).length + (evalTables d).length)
          let (((ptb, f), lc), s) ← maskedSc ι ch (nMax d + 2) (chanDeg d K) (zcRounds d + invRounds d) s
          let ((totB, clsB), s) ← chanTables ι limb ch d pubC K lp alpha (powers beta (maxArity d)) ptb
            (groupOffsets d K (gkrTables d) 0) s
          let ((totE, clsE), s) ← chanEvalTables ι ch d pubC rho cw ptb (evalTables d) s
          if f = add totB totE then
            Except.ok ((⟨clsB.cols ++ clsE.cols, lc, clsB.psi ++ clsE.psi⟩ : ZClaims F), s)
          else Except.error ZErr.channel) = Except.ok (cc, s8) →
        ZClaimsWF d K cc := by
      intro lp q1 hb
      dsimp only at hb
      split at hb
      · obtain ⟨⟨⟨rho, cw⟩, q2⟩, _, hb⟩ := except_bind_ok hb
        exact hchBody lp rho cw q2 hb
      · obtain ⟨⟨rho, s1'⟩, _, hb⟩ := except_bind_ok hb
        dsimp only at hb
        obtain ⟨⟨eps, s2'⟩, _, hb⟩ := except_bind_ok hb
        dsimp only at hb
        obtain ⟨⟨⟨rho', cw'⟩, q2⟩, _, hb⟩ := except_bind_ok hb
        exact hchBody lp rho' cw' q2 hb
    dsimp only at h8
    split at h8
    · obtain ⟨⟨lp, q1⟩, _, h8⟩ := except_bind_ok h8
      exact hchStep2 lp q1 h8
    · obtain ⟨⟨lam, s1'⟩, _, h8⟩ := except_bind_ok h8
      dsimp only at h8
      obtain ⟨⟨lp, q1⟩, _, h8⟩ := except_bind_ok h8
      exact hchStep2 lp q1 h8

/-- Three-layout WHIR-to-PIOP binding contract on well-formed verifier claim bundles
    (`ZClaimsWF d K cls`, discharged constructively by `verifyZk_claims_wf`): every routed claim
    matches its block width in `(L_batch, L_psi, L_late)`, and whenever every routed claim holds on
    its cut sub-table `(cut L_batch B_batch, cut L_psi B_psi, cut L_late (B_late c))`, the unbatched
    PIOP claim bundle `ZkClaimsOk` holds on `(phaseMerge pub (pub2 c), phaseMerge C1 (C2 c), Gc c, Psi c)`.
    Instantiated constructively for `p256EcdsaDescriptorALinked` in `p256Linked_threeLayoutBinding`! -/
def ThreeLayoutBinding {F : Type} [LawfulField F]
    (ι : Fp61 → F) (limb : Nat → F) (d : CanonicalDescriptor) (K : Nat)
    (pub C1 : TableAssignment) (pub2 C2 : F → TableAssignment)
    (Gc Psi : F → Nat → Nat → Nat → Fp61)
    (L_batch L_psi L_late : Dsig.Piop.Batch.Layout)
    (B_batch B_psi : Nat → F) (B_late : F → Nat → F)
    (clBatch clPsi clLate : F → ZClaims F → List (Dsig.Piop.Batch.Claim F)) : Prop :=
  (∀ c cls, ZClaimsWF d K cls → ∀ cl ∈ clBatch c cls, cl.point.length = L_batch.width cl.table) ∧
  (∀ c cls, ZClaimsWF d K cls → ∀ cl ∈ clPsi c cls, cl.point.length = L_psi.width cl.table) ∧
  (∀ c cls, ZClaimsWF d K cls → ∀ cl ∈ clLate c cls, cl.point.length = L_late.width cl.table) ∧
  (∀ c cls, ZClaimsWF d K cls →
    (∀ cl ∈ clBatch c cls, mle (cut L_batch B_batch cl.table) cl.point = cl.value) →
    (∀ cl ∈ clPsi c cls, mle (cut L_psi B_psi cl.table) cl.point = cl.value) →
    (∀ cl ∈ clLate c cls, mle (cut L_late (B_late c) cl.table) cl.point = cl.value) →
    ZkClaimsOk ι limb d (phaseMerge d pub (pub2 c)) (phaseMerge d C1 (C2 c)) (Gc c) (Psi c) cls)

/-- A two-phase hiding-mode run accepted on the three staggered WHIR commitments
    `(B_batch, B_psi, B_late c)` via `batchPoint` openings (before cut-block lifting). -/
def RunGoodZk2Staggered {F : Type} [LawfulField F] [DecidableEq F]
    (ι : Fp61 → F) (limb : Nat → F) (d : CanonicalDescriptor)
    (pub : TableAssignment) (pub2 : F → TableAssignment)
    (P : List F → Nat → List F) (K : Nat)
    (L_batch L_psi L_late : Dsig.Piop.Batch.Layout)
    (B_batch B_psi : Nat → F) (B_late : F → Nat → F)
    (clBatch clPsi clLate : F → ZClaims F → List (Dsig.Piop.Batch.Claim F)) : List F → Bool
  | [] => false
  | c :: u =>
    match verifyZk ι limb (zInteractive P) d pub K pub2 ⟨[], c :: u, 0⟩ with
    | .ok cls =>
      decide (∀ cl ∈ clBatch c cls, mle B_batch (batchPoint L_batch cl.table cl.point) = cl.value) &&
      decide (∀ cl ∈ clPsi c cls, mle B_psi (batchPoint L_psi cl.table cl.point) = cl.value) &&
      decide (∀ cl ∈ clLate c cls, mle (B_late c) (batchPoint L_late cl.table cl.point) = cl.value)
    | .error _ => false

private theorem length_filter_le_of_imp {α : Type} (p q : α → Bool)
    (himp : ∀ a, p a = true → q a = true) :
    ∀ xs : List α, (xs.filter p).length ≤ (xs.filter q).length
  | [] => Nat.le_refl 0
  | x :: xs => by
    have ih := length_filter_le_of_imp p q himp xs
    cases hp : p x
    · simp only [List.filter_cons, hp, Bool.false_eq_true, ↓reduceIte]
      cases hq : q x <;> simp <;> omega
    · have hq : q x = true := himp x hp
      simp only [List.filter_cons, hp, hq, ↓reduceIte, List.length_cons]
      omega

/-- Lifting a 3-commitment staggered batched run to an unbatched `RunGoodZk2` run via
    `verifyZk_claims_wf` and `joint_three_layout_claims_sound`. -/
theorem runGoodZk2Staggered_implies_runGoodZk2 {F : Type} [LawfulField F] [DecidableEq F]
    (ι : Fp61 → F) (limb : Nat → F) (d : CanonicalDescriptor)
    (pub C1 : TableAssignment) (pub2 C2 : F → TableAssignment)
    (Gc Psi : F → Nat → Nat → Nat → Fp61) (P : List F → Nat → List F) (K : Nat)
    (L_batch L_psi L_late : Dsig.Piop.Batch.Layout)
    (B_batch B_psi : Nat → F) (B_late : F → Nat → F)
    (clBatch clPsi clLate : F → ZClaims F → List (Dsig.Piop.Batch.Claim F))
    (hBind : ThreeLayoutBinding ι limb d K pub C1 pub2 C2 Gc Psi L_batch L_psi L_late
      B_batch B_psi B_late clBatch clPsi clLate)
    (v : List F)
    (hGood : RunGoodZk2Staggered ι limb d pub pub2 P K L_batch L_psi L_late
      B_batch B_psi B_late clBatch clPsi clLate v = true) :
    RunGoodZk2 ι limb d pub C1 pub2 C2 Gc Psi P K v = true := by
  cases v with
  | nil => simp [RunGoodZk2Staggered] at hGood
  | cons c u =>
    unfold RunGoodZk2Staggered at hGood
    unfold RunGoodZk2
    cases hv : verifyZk ι limb (zInteractive P) d pub K pub2 ⟨[], c :: u, 0⟩ with
    | error _ => simp [hv] at hGood
    | ok cls =>
      have hwf : ZClaimsWF d K cls := verifyZk_claims_wf hv
      simp only [hv, Bool.and_eq_true, decide_eq_true_eq] at hGood ⊢
      obtain ⟨⟨haB, haP⟩, haL⟩ := hGood
      obtain ⟨hCutB, hCutP, hCutL⟩ :=
        joint_three_layout_claims_sound L_batch L_psi L_late B_batch B_psi (B_late c)
          (clBatch c cls) (clPsi c cls) (clLate c cls)
          (hBind.1 c cls hwf) (hBind.2.1 c cls hwf) (hBind.2.2.1 c cls hwf) haB haP haL
      exact hBind.2.2.2 c cls hwf hCutB hCutP hCutL

/-! ### Concrete `Ext5` Kronecker Libra opening & instantiated `ThreeLayoutBinding` for `p256EcdsaDescriptorALinked` -/

/-- Canonical base-field embedding `Fp61 → Ext5` (`x ↦ (x, 0, 0, 0, 0)`). -/
def ext5OfFp (x : Fp61) : Ext5 :=
  ⟨x, CommRingOps.zero, CommRingOps.zero, CommRingOps.zero, CommRingOps.zero⟩

/-- Standard monomial basis `l ↦ X^l` of `Ext5 = Fp61[X] / (X^5 - X - 5)`. -/
def ext5Basis (l : Nat) : Ext5 := ringPow Ext5.genX l

theorem ext5OfFp_hom : FpHom ext5OfFp where
  map_zero := rfl
  map_one := rfl
  inj _ _ h := congrArg Ext5.c0 h
  map_zero' := rfl
  map_one' := rfl
  map_add a b := by
    apply Ext5.ext
    · rfl
    · exact (LawfulCommRing.add_zero CommRingOps.zero).symm
    · exact (LawfulCommRing.add_zero CommRingOps.zero).symm
    · exact (LawfulCommRing.add_zero CommRingOps.zero).symm
    · exact (LawfulCommRing.add_zero CommRingOps.zero).symm
  map_mul a b := by
    show ext5OfFp (CommRingOps.mul a b) = Ext5.mul (ext5OfFp a) (ext5OfFp b)
    apply Ext5.ext <;>
    · simp only [ext5OfFp, Ext5.mul, Ext5.actCoeffs, Ext5.toCoeffs, Ext5.scale, Ext5.shiftX, Ext5.add,
        Ext5.zero]
      field_alg
  map_neg a := by
    have hz : (CommRingOps.zero : Fp61) = CommRingOps.neg CommRingOps.zero := by field_alg
    apply Ext5.ext
    · rfl
    · exact hz
    · exact hz
    · exact hz
    · exact hz
  map_sub a b := by
    have hz : (CommRingOps.zero : Fp61) = CommRingOps.add CommRingOps.zero (CommRingOps.neg CommRingOps.zero) := by
      field_alg
    apply Ext5.ext
    · exact LawfulCommRing.sub_eq_add_neg a b
    · exact hz
    · exact hz
    · exact hz
    · exact hz

/-- Exact mirror of `crates/dsig-field/src/ext5.rs:405-415` (`limb_kronecker_point`):
    `d_0 = 1 + X`, `d_1 = 1 + X^2`, `d_2 = 1 + X^4`, `z_b = X^(2^b) · d_b⁻¹`, `c = (d_0 d_1 d_2)⁻¹`. -/
def ext5KronD0 : Ext5 := Ext5.add Ext5.one Ext5.genX
def ext5KronD1 : Ext5 := Ext5.add Ext5.one (Ext5.mul Ext5.genX Ext5.genX)
def ext5KronD2 : Ext5 := Ext5.add Ext5.one (Ext5.mul (Ext5.mul Ext5.genX Ext5.genX) (Ext5.mul Ext5.genX Ext5.genX))
def ext5KronZ0 : Ext5 := Ext5.mul Ext5.genX (LawfulField.inv ext5KronD0)
def ext5KronZ1 : Ext5 := Ext5.mul (Ext5.mul Ext5.genX Ext5.genX) (LawfulField.inv ext5KronD1)
def ext5KronZ2 : Ext5 := Ext5.mul (Ext5.mul (Ext5.mul Ext5.genX Ext5.genX) (Ext5.mul Ext5.genX Ext5.genX)) (LawfulField.inv ext5KronD2)
def ext5KronPoint : List Ext5 := [ext5KronZ0, ext5KronZ1, ext5KronZ2]
def ext5KronScale : Ext5 := LawfulField.inv (Ext5.mul (Ext5.mul ext5KronD0 ext5KronD1) ext5KronD2)

private theorem ext5KronD0_ne_zero : ext5KronD0 ≠ Ext5.zero := by decide
private theorem ext5KronD1_ne_zero : ext5KronD1 ≠ Ext5.zero := by decide
private theorem ext5KronD2_ne_zero : ext5KronD2 ≠ Ext5.zero := by decide

theorem ext5KronScale_ne_zero : ext5KronScale ≠ Ext5.zero := by
  have h01 : Ext5.mul ext5KronD0 ext5KronD1 ≠ Ext5.zero := fun h =>
    (LawfulIntegralDomain.mul_eq_zero ext5KronD0 ext5KronD1 h).elim ext5KronD0_ne_zero ext5KronD1_ne_zero
  have h012 : Ext5.mul (Ext5.mul ext5KronD0 ext5KronD1) ext5KronD2 ≠ Ext5.zero := fun h =>
    (LawfulIntegralDomain.mul_eq_zero _ ext5KronD2 h).elim h01 ext5KronD2_ne_zero
  intro hz
  have hc := LawfulField.mul_inv_cancel (Ext5.mul (Ext5.mul ext5KronD0 ext5KronD1) ext5KronD2) h012
  change Ext5.mul (Ext5.mul (Ext5.mul ext5KronD0 ext5KronD1) ext5KronD2) ext5KronScale = Ext5.one at hc
  rw [hz] at hc
  have h0 : Ext5.zero = Ext5.one := by
    have hm := LawfulCommRing.mul_zero (Ext5.mul (Ext5.mul ext5KronD0 ext5KronD1) ext5KronD2)
    exact hm.symm.trans hc
  exact LawfulIntegralDomain.zero_ne_one h0

/-- Fold all 8 base-field limb slices `l ∈ 0..7` of a Libra mask bank into 5 canonical `Ext5`
    limbs via `X^5 = 5 + X`, `X^6 = 5X + X^2`, `X^7 = 5X^2 + X^3` — sound even when an untrusted
    commitment places arbitrary nonzero values in padded limbs `5, 6, 7`. -/
def extractGcFromBank (bank : Nat → Fp61) (slot l u : Nat) : Fp61 :=
  let cell (k : Nat) : Fp61 := bank (u + 16 * slot + 2048 * k)
  match l with
  | 0 => CommRingOps.add (cell 0) (CommRingOps.mul (Fp61.ofNat 5) (cell 5))
  | 1 => CommRingOps.add (cell 1) (CommRingOps.add (cell 5) (CommRingOps.mul (Fp61.ofNat 5) (cell 6)))
  | 2 => CommRingOps.add (cell 2) (CommRingOps.add (cell 6) (CommRingOps.mul (Fp61.ofNat 5) (cell 7)))
  | 3 => CommRingOps.add (cell 3) (cell 7)
  | 4 => cell 4
  | _ => Fp61.zero

private theorem ext5_x5 : ringPow Ext5.genX 5 = Ext5.add (ext5OfFp (Fp61.ofNat 5)) (ext5Basis 1) := by decide
private theorem ext5_x6 : ringPow Ext5.genX 6 = Ext5.add (Ext5.mul (ext5OfFp (Fp61.ofNat 5)) (ext5Basis 1)) (ext5Basis 2) := by decide
private theorem ext5_x7 : ringPow Ext5.genX 7 = Ext5.add (Ext5.mul (ext5OfFp (Fp61.ofNat 5)) (ext5Basis 2)) (ext5Basis 3) := by decide

private theorem mle_three_expand {R : Type} [LawfulCommRing R] (f : Nat → R) (z0 z1 z2 : R) :
    mle f [z0, z1, z2] =
      add (mul (mul (sub one z0) (sub one z1)) (add (mul (sub one z2) (f 0)) (mul z2 (f 4))))
      (add (mul (mul z0 (sub one z1)) (add (mul (sub one z2) (f 1)) (mul z2 (f 5))))
      (add (mul (mul (sub one z0) z1) (add (mul (sub one z2) (f 2)) (mul z2 (f 6))))
           (mul (mul z0 z1) (add (mul (sub one z2) (f 3)) (mul z2 (f 7)))))) := by
  show foldLow (foldLow (foldLow f z0) z1) z2 0 = _
  simp only [foldLow]
  field_alg

private theorem ext5_one_sub_kronZ (x d : Ext5) (hd : d = add one x) (hne : d ≠ zero) :
    sub one (mul x (LawfulField.inv d)) = LawfulField.inv d := by
  have hmul : mul d (LawfulField.inv d) = one := LawfulField.mul_inv_cancel d hne
  have h1 : add (LawfulField.inv d) (mul x (LawfulField.inv d)) = one := by
    calc add (LawfulField.inv d) (mul x (LawfulField.inv d))
        = mul (add one x) (LawfulField.inv d) := by field_alg
      _ = mul d (LawfulField.inv d) := by rw [← hd]
      _ = one := hmul
  rw [← h1]; field_alg

private theorem ext5_inv_mul_inv {a b : Ext5} (ha : a ≠ zero) (hb : b ≠ zero) :
    mul (LawfulField.inv a) (LawfulField.inv b) = LawfulField.inv (mul a b) := by
  have hab : mul a b ≠ zero := fun h =>
    (LawfulIntegralDomain.mul_eq_zero a b h).elim ha hb
  apply LawfulIntegralDomain.mul_left_cancel hab
  rw [LawfulField.mul_inv_cancel _ hab]
  have h1 : mul (mul a b) (mul (LawfulField.inv a) (LawfulField.inv b)) =
      mul (mul a (LawfulField.inv a)) (mul b (LawfulField.inv b)) := by field_alg
  rw [h1, LawfulField.mul_inv_cancel a ha, LawfulField.mul_inv_cancel b hb]
  field_alg

private theorem kron_combine_alg {R : Type} [LawfulCommRing R]
    (i0 i1 i2 x1 x2 x4 c f0 f1 f2 f3 f4 f5 f6 f7 : R)
    (hc : mul (mul i0 i1) i2 = c) :
    add (mul (mul i0 i1) (add (mul i2 f0) (mul (mul x4 i2) f4)))
      (add (mul (mul (mul x1 i0) i1) (add (mul i2 f1) (mul (mul x4 i2) f5)))
      (add (mul (mul i0 (mul x2 i1)) (add (mul i2 f2) (mul (mul x4 i2) f6)))
           (mul (mul (mul x1 i0) (mul x2 i1)) (add (mul i2 f3) (mul (mul x4 i2) f7))))) =
    mul c
      (add (mul one f0)
      (add (mul x1 f1)
      (add (mul x2 f2)
      (add (mul (mul x1 x2) f3)
      (add (mul x4 f4)
      (add (mul (mul x1 x4) f5)
      (add (mul (mul x2 x4) f6)
           (mul (mul (mul x1 x2) x4) f7)))))))) := by
  subst hc
  field_alg

private theorem mle_ext5KronPoint (f : Nat → Ext5) :
    mle f ext5KronPoint =
      mul ext5KronScale
        (add (mul (ext5Basis 0) (f 0))
        (add (mul (ext5Basis 1) (f 1))
        (add (mul (ext5Basis 2) (f 2))
        (add (mul (ext5Basis 3) (f 3))
        (add (mul (ext5Basis 4) (f 4))
        (add (mul (ringPow Ext5.genX 5) (f 5))
        (add (mul (ringPow Ext5.genX 6) (f 6))
             (mul (ringPow Ext5.genX 7) (f 7))))))))) := by
  have h01 : mul ext5KronD0 ext5KronD1 ≠ zero := fun h =>
    (LawfulIntegralDomain.mul_eq_zero _ _ h).elim ext5KronD0_ne_zero ext5KronD1_ne_zero
  have hs0 : sub one ext5KronZ0 = LawfulField.inv ext5KronD0 :=
    ext5_one_sub_kronZ Ext5.genX ext5KronD0 rfl ext5KronD0_ne_zero
  have hs1 : sub one ext5KronZ1 = LawfulField.inv ext5KronD1 :=
    ext5_one_sub_kronZ (mul Ext5.genX Ext5.genX) ext5KronD1 rfl ext5KronD1_ne_zero
  have hs2 : sub one ext5KronZ2 = LawfulField.inv ext5KronD2 :=
    ext5_one_sub_kronZ (mul (mul Ext5.genX Ext5.genX) (mul Ext5.genX Ext5.genX)) ext5KronD2 rfl ext5KronD2_ne_zero
  have hc : mul (mul (LawfulField.inv ext5KronD0) (LawfulField.inv ext5KronD1)) (LawfulField.inv ext5KronD2) =
      ext5KronScale := by
    rw [ext5_inv_mul_inv ext5KronD0_ne_zero ext5KronD1_ne_zero, ext5_inv_mul_inv h01 ext5KronD2_ne_zero]
    rfl
  have hx0 : ext5Basis 0 = one := rfl
  have hx1 : ext5Basis 1 = Ext5.genX := by decide
  have hx2 : ext5Basis 2 = mul Ext5.genX Ext5.genX := by decide
  have hx3 : ext5Basis 3 = mul Ext5.genX (mul Ext5.genX Ext5.genX) := by decide
  have hx4 : ext5Basis 4 = mul (mul Ext5.genX Ext5.genX) (mul Ext5.genX Ext5.genX) := by decide
  have hx5 : ringPow Ext5.genX 5 = mul Ext5.genX (mul (mul Ext5.genX Ext5.genX) (mul Ext5.genX Ext5.genX)) := by decide
  have hx6 : ringPow Ext5.genX 6 = mul (mul Ext5.genX Ext5.genX) (mul (mul Ext5.genX Ext5.genX) (mul Ext5.genX Ext5.genX)) := by decide
  have hx7 : ringPow Ext5.genX 7 = mul (mul Ext5.genX (mul Ext5.genX Ext5.genX)) (mul (mul Ext5.genX Ext5.genX) (mul Ext5.genX Ext5.genX)) := by decide
  unfold ext5KronPoint
  rw [mle_three_expand, hs0, hs1, hs2, hx0, hx1, hx2, hx3, hx4, hx5, hx6, hx7]
  exact kron_combine_alg
    (LawfulField.inv ext5KronD0) (LawfulField.inv ext5KronD1) (LawfulField.inv ext5KronD2)
    Ext5.genX (mul Ext5.genX Ext5.genX) (mul (mul Ext5.genX Ext5.genX) (mul Ext5.genX Ext5.genX))
    ext5KronScale (f 0) (f 1) (f 2) (f 3) (f 4) (f 5) (f 6) (f 7) hc

private theorem powerPoint_len {F : Type} [LawfulField F] (y : F) :
    ∀ ell : Nat, (powerPoint y ell).length = ell
  | 0 => rfl
  | ell + 1 => by simp [powerPoint, powerPoint_len (mul y y) ell]

/-- **Kronecker Libra bank opening identity (`crates/dsig-field/src/ext5.rs:405-415`, `libra.rs:290-296`).**
    For ANY base-field bank `bank : Nat → Fp61` (even an untrusted commitment with arbitrary
    entries in padded limbs `5..7`), evaluating `ext5OfFp ∘ bank` at the 14-variable Kronecker
    opening point `(powerPoint r ell ++ zeros, toBits 7 slot, ext5KronPoint)` equals
    `ext5KronScale · libraEval ext5OfFp ext5Basis (extractGcFromBank bank) slot ell r`. -/
theorem mle_libraBank_kronecker (bank : Nat → Fp61) (slot ell : Nat) (hslot : slot < 128)
    (hell : ell ≤ 4) (r : Ext5) :
    mle (fun i => ext5OfFp (bank i))
      ((powerPoint r ell ++ List.replicate (4 - ell) Ext5.zero) ++
        (toBits 7 slot).map bitVal ++ ext5KronPoint) =
      Ext5.mul ext5KronScale
        (libraEval ext5OfFp ext5Basis (extractGcFromBank bank) slot ell r) := by
  let uPt := powerPoint r ell ++ List.replicate (4 - ell) Ext5.zero
  have huLen : uPt.length = 4 := by
    simp only [uPt, List.length_append, powerPoint_len, List.length_replicate]; omega
  let sBits := (toBits 7 slot).map (bitVal (R := Ext5))
  have hsLen : sBits.length = 7 := by simp [sBits, toBits_length]
  have h11 : (uPt ++ sBits).length = 11 := by simp [huLen, hsLen]
  rw [mle_append (uPt ++ sBits) ext5KronPoint]
  have hslice : (fun hi => mle (fun lo => ext5OfFp (bank (lo + 2 ^ (uPt ++ sBits).length * hi))) (uPt ++ sBits)) =
      fun k => mle (fun u => ext5OfFp (bank (u + 16 * slot + 2048 * k))) uPt := by
    funext k
    rw [h11]
    show mle (fun lo => ext5OfFp (bank (lo + 2 ^ 11 * k))) (uPt ++ (toBits 7 slot).map bitVal) = _
    rw [mle_block (fun lo => ext5OfFp (bank (lo + 2 ^ 11 * k))) uPt (toBits 7 slot),
      bitIndex_toBits 7 slot hslot, huLen]
    unfold block
    apply mle_congr
    intro u _
    dsimp only
    have hidx : 2 ^ 4 * slot + u + 2 ^ 11 * k = u + 16 * slot + 2048 * k := by omega
    rw [hidx]
  rw [hslice, mle_ext5KronPoint]
  congr 1
  let sv (k : Nat) : Ext5 := mle (fun u => ext5OfFp (bank (u + 16 * slot + 2048 * k))) uPt
  have h5 : ∀ k, mul (ext5OfFp (Fp61.ofNat 5)) (sv k) =
      mle (fun u => ext5OfFp (CommRingOps.mul (Fp61.ofNat 5) (bank (u + 16 * slot + 2048 * k)))) uPt := by
    intro k
    rw [← mle_scale (ext5OfFp (Fp61.ofNat 5)) _ uPt]
    apply mle_congr; intro u _; exact (ext5OfFp_hom.map_mul _ _).symm
  have hadd : ∀ (f g : Nat → Fp61),
      add (mle (fun u => ext5OfFp (f u)) uPt) (mle (fun u => ext5OfFp (g u)) uPt) =
        mle (fun u => ext5OfFp (CommRingOps.add (f u) (g u))) uPt := by
    intro f g
    rw [← mle_add uPt]
    apply mle_congr; intro u _; exact (ext5OfFp_hom.map_add _ _).symm
  have hc0 : mle (fun u => ext5OfFp (extractGcFromBank bank slot 0 u)) uPt =
      add (sv 0) (mul (ext5OfFp (Fp61.ofNat 5)) (sv 5)) := by
    rw [h5 5, hadd]; rfl
  have hc1 : mle (fun u => ext5OfFp (extractGcFromBank bank slot 1 u)) uPt =
      add (sv 1) (add (sv 5) (mul (ext5OfFp (Fp61.ofNat 5)) (sv 6))) := by
    rw [h5 6, hadd, hadd]; rfl
  have hc2 : mle (fun u => ext5OfFp (extractGcFromBank bank slot 2 u)) uPt =
      add (sv 2) (add (sv 6) (mul (ext5OfFp (Fp61.ofNat 5)) (sv 7))) := by
    rw [h5 7, hadd, hadd]; rfl
  have hc3 : mle (fun u => ext5OfFp (extractGcFromBank bank slot 3 u)) uPt =
      add (sv 3) (sv 7) := by
    rw [hadd]; rfl
  have hc4 : mle (fun u => ext5OfFp (extractGcFromBank bank slot 4 u)) uPt = sv 4 := rfl
  unfold libraEval Dsig.Piop.ZkVerifier.sumF
  simp only [show List.range 5 = [0, 1, 2, 3, 4] from rfl, List.map_cons, List.map_nil,
    List.foldr_cons, List.foldr_nil]
  change _ = add (mul (ext5Basis 0) (mle (fun u => ext5OfFp (extractGcFromBank bank slot 0 u)) uPt))
    (add (mul (ext5Basis 1) (mle (fun u => ext5OfFp (extractGcFromBank bank slot 1 u)) uPt))
    (add (mul (ext5Basis 2) (mle (fun u => ext5OfFp (extractGcFromBank bank slot 2 u)) uPt))
    (add (mul (ext5Basis 3) (mle (fun u => ext5OfFp (extractGcFromBank bank slot 3 u)) uPt))
    (add (mul (ext5Basis 4) (mle (fun u => ext5OfFp (extractGcFromBank bank slot 4 u)) uPt)) zero))))
  rw [hc0, hc1, hc2, hc3, hc4, ext5_x5, ext5_x6, ext5_x7]
  have hb0 : ext5Basis 0 = one := rfl
  rw [hb0]
  field_alg

/-- Concrete block layout `L_batch` (`vars = 21`) for `p256EcdsaDescriptorALinked`:
    - Block `0`: 14-var Libra mask bank (`[0, 16384)`),
    - Blocks `1..3`: `link` phase-1 committed columns `x, b, limb` (`w = 12`, `[16384, 28672)`),
    - Blocks `4..588`: `ec` columns (`w = 11`, `[28672, 1226752)`),
    - Block `589`: `rng.m` (`w = 10`, `[1226752, 1227776)`),
    - Blocks `590..4232`: `fin` columns (`w = 3`, `[1227776, 1256920)`),
    - Blocks `4233..7072`: `key` columns (`w = 3`, `[1256920, 1279640)`).
    Total packed cells `1,279,640 ≤ 2^21 = 2,097,152`, matching `p256LinkedJointSchedule.na = 21`. -/
def p256LinkedBatchLayout : Dsig.Piop.Batch.Layout where
  vars := 21
  width t :=
    if t = 0 then 14
    else if t < 4 then 12
    else if t < 589 then 11
    else if t = 589 then 10
    else if t < 7073 then 5
    else 0
  offset t :=
    if t = 0 then 0
    else if t < 4 then 16384 + 4096 * (t - 1)
    else if t < 589 then 28672 + 2048 * (t - 4)
    else if t = 589 then 1226752
    else if t < 7073 then 1227776 + 32 * (t - 590)
    else 0
  aligned t := by
    split
    · exact Nat.dvd_zero _
    · split
      · refine ⟨4 + (t - 1), ?_⟩; omega
      · split
        · refine ⟨14 + (t - 4), ?_⟩; omega
        · split
          · refine ⟨1198, ?_⟩; decide
          · split
            · refine ⟨38368 + (t - 590), ?_⟩; omega
            · exact Nat.dvd_zero _
  fits t := by
    split
    · decide
    · split
      · omega
      · split
        · omega
        · split
          · decide
          · split
            · omega
            · decide

/-- Concrete block layout `L_psi` (`vars = 19`) for `p256EcdsaDescriptorALinked` at `K = 8`
    (40 groups × 5 limbs = 200 blocks packed largest-first: 5 of `w = 12`, 180 of `w = 11`,
    5 of `w = 10`, 10 of `w = 5`; total `394,560 ≤ 2^19 = 524,288`, matching `nb = 19`). -/
def p256LinkedPsiLayout : Dsig.Piop.Batch.Layout where
  vars := 19
  width t :=
    if t < 5 then 12
    else if t < 185 then 11
    else if t < 190 then 10
    else if t < 200 then 5
    else 0
  offset t :=
    if t < 5 then 4096 * t
    else if t < 185 then 20480 + 2048 * (t - 5)
    else if t < 190 then 389120 + 1024 * (t - 185)
    else if t < 200 then 394240 + 32 * (t - 190)
    else 0
  aligned t := by
    split
    · refine ⟨t, ?_⟩; omega
    · split
      · refine ⟨10 + (t - 5), ?_⟩; omega
      · split
        · refine ⟨380 + (t - 185), ?_⟩; omega
        · split
          · refine ⟨12320 + (t - 190), ?_⟩; omega
          · exact Nat.dvd_zero _
  fits t := by
    split
    · omega
    · split
      · omega
      · split
        · omega
        · split
          · omega
          · decide

/-- Concrete block layout `L_late` (`vars = 14`) for `p256EcdsaDescriptorALinked`'s 3 second-phase
    committed columns (`link.t` `w = 12`, `link.q` `w = 12`, `link_rng.mult` `w = 11`; total
    `10,240 ≤ 2^14 = 16,384`, matching `p256LinkedJointSchedule.nrem = 14`). -/
def p256LinkedLateLayout : Dsig.Piop.Batch.Layout where
  vars := 14
  width t :=
    if t < 2 then 12
    else if t = 2 then 11
    else 0
  offset t :=
    if t = 0 then 0
    else if t = 1 then 4096
    else if t = 2 then 8192
    else 0
  aligned t := by
    rcases t with _ | _ | _ | t
    · exact Nat.dvd_zero _
    · exact ⟨1, by decide⟩
    · exact ⟨4, by decide⟩
    · exact Nat.dvd_zero _
  fits t := by
    rcases t with _ | _ | _ | t
    · decide
    · decide
    · decide
    · simp [show ¬ (t + 1 + 1 + 1 < 2) by omega]

/-- Route a phase-1 committed column `(ti, ci)` of `p256EcdsaDescriptorALinked` to its block in
    `p256LinkedBatchLayout`. -/
def p256BatchBlock (ti ci : Nat) : Nat :=
  match ti with
  | 0 => 4 + ci
  | 1 => 590 + ci
  | 2 => 4233 + ci
  | 3 => 589
  | 4 => 1 + ci
  | _ => 0

/-- Route a `(group, limb)` pair of `p256EcdsaDescriptorALinked` (`K = 8`) to its block in
    `p256LinkedPsiLayout`. -/
def p256PsiBlock (g l : Nat) : Nat :=
  if g = 38 then l
  else if g < 35 then 5 + 5 * g + l
  else if g = 39 then 180 + l
  else if g = 37 then 185 + l
  else if g = 35 then 190 + l
  else if g = 36 then 195 + l
  else 0

/-- Route a second-phase committed column `(ti, ci)` of `p256EcdsaDescriptorALinked` to its block
    in `p256LinkedLateLayout` (`none` for first-phase columns). -/
def p256LateBlock? (ti ci : Nat) : Option Nat :=
  if ti = 4 ∧ ci = 3 then some 0
  else if ti = 4 ∧ ci = 4 then some 1
  else if ti = 5 ∧ ci = 1 then some 2
  else none

/-- First-phase witness extracted directly by cutting `B_batch` through `p256LinkedBatchLayout`. -/
def extractP256C1 (B_batch : Nat → Fp61) : TableAssignment := fun tn cn j =>
  match columnPos p256EcdsaDescriptorALinked tn cn with
  | some (ti, ci) => cut p256LinkedBatchLayout B_batch (p256BatchBlock ti ci) j
  | none => Fp61.zero

/-- Second-phase witness extracted directly by cutting `B_late c` through `p256LinkedLateLayout`. -/
def extractP256C2 (B_late : Ext5 → Nat → Fp61) (c : Ext5) : TableAssignment := fun tn cn j =>
  if tn = "link" ∧ cn = "t" then cut p256LinkedLateLayout (B_late c) 0 j
  else if tn = "link" ∧ cn = "q" then cut p256LinkedLateLayout (B_late c) 1 j
  else if tn = "link_rng" ∧ cn = "mult" then cut p256LinkedLateLayout (B_late c) 2 j
  else Fp61.zero

/-- Libra mask bank extracted directly from block `0` of `B_batch` (folding limbs `5..7` mod `X^5 - X - 5`). -/
def extractP256Gc (B_batch : Nat → Fp61) : Nat → Nat → Nat → Fp61 :=
  extractGcFromBank (cut p256LinkedBatchLayout B_batch 0)

/-- Inverse-limb tables extracted directly by cutting `B_psi` through `p256LinkedPsiLayout`. -/
def extractP256Psi (B_psi : Nat → Fp61) (g l j : Nat) : Fp61 :=
  cut p256LinkedPsiLayout B_psi (p256PsiBlock g l) j

/-- Concrete batched claims routed to `B_batch` (phase-1 committed columns + Kronecker Libra claims). -/
def p256LinkedBatchClaims (cls : ZClaims Ext5) : List (Dsig.Piop.Batch.Claim Ext5) :=
  (cls.cols.filterMap fun cl =>
    if (p256LateBlock? cl.table cl.column).isSome then none
    else some ⟨p256BatchBlock cl.table cl.column, cl.point, cl.value⟩) ++
  cls.libra.map fun cl =>
    ⟨0,
     (powerPoint cl.r cl.ell ++ List.replicate (4 - cl.ell) Ext5.zero) ++
       (toBits 7 cl.slot).map bitVal ++ ext5KronPoint,
     Ext5.mul ext5KronScale cl.value⟩

/-- Concrete batched claims routed to `B_psi` (`K = 8`). -/
def p256LinkedPsiClaims (cls : ZClaims Ext5) : List (Dsig.Piop.Batch.Claim Ext5) :=
  cls.psi.map fun cl => ⟨p256PsiBlock cl.group cl.limb, cl.point, cl.value⟩

/-- Concrete batched claims routed to `B_late c`. -/
def p256LinkedLateClaims (cls : ZClaims Ext5) : List (Dsig.Piop.Batch.Claim Ext5) :=
  cls.cols.filterMap fun cl =>
    (p256LateBlock? cl.table cl.column).map fun b => ⟨b, cl.point, cl.value⟩

/-! ### Discharging concrete metadata of `p256EcdsaDescriptorALinked` -/

private theorem p256_tables_len : p256EcdsaDescriptorALinked.tables.length = 6 := by decide
private theorem p256_zcRounds : zcRounds p256EcdsaDescriptorALinked = 33 := by decide +kernel
private theorem p256_invRounds : invRounds p256EcdsaDescriptorALinked = 54 := by decide +kernel
private theorem p256_nMax : nMax p256EcdsaDescriptorALinked = 10 := by decide +kernel
private theorem p256_maxLibraEll : maxLibraEll p256EcdsaDescriptorALinked 8 = 4 := by decide +kernel

private theorem p256_table_meta :
    (p256EcdsaDescriptorALinked.tables.getD 0 ⟨"", 0, []⟩).name = "ec" ∧
    (p256EcdsaDescriptorALinked.tables.getD 0 ⟨"", 0, []⟩).logRows = 9 ∧
    (p256EcdsaDescriptorALinked.tables.getD 0 ⟨"", 0, []⟩).columns.length = 585 ∧
    (p256EcdsaDescriptorALinked.tables.getD 1 ⟨"", 0, []⟩).name = "fin" ∧
    (p256EcdsaDescriptorALinked.tables.getD 1 ⟨"", 0, []⟩).logRows = 1 ∧
    (p256EcdsaDescriptorALinked.tables.getD 1 ⟨"", 0, []⟩).columns.length = 3643 ∧
    (p256EcdsaDescriptorALinked.tables.getD 2 ⟨"", 0, []⟩).name = "key" ∧
    (p256EcdsaDescriptorALinked.tables.getD 2 ⟨"", 0, []⟩).logRows = 1 ∧
    (p256EcdsaDescriptorALinked.tables.getD 2 ⟨"", 0, []⟩).columns.length = 2840 ∧
    (p256EcdsaDescriptorALinked.tables.getD 3 ⟨"", 0, []⟩).name = "rng" ∧
    (p256EcdsaDescriptorALinked.tables.getD 3 ⟨"", 0, []⟩).logRows = 8 ∧
    (p256EcdsaDescriptorALinked.tables.getD 3 ⟨"", 0, []⟩).columns.length = 2 ∧
    (p256EcdsaDescriptorALinked.tables.getD 4 ⟨"", 0, []⟩).name = "link" ∧
    (p256EcdsaDescriptorALinked.tables.getD 4 ⟨"", 0, []⟩).logRows = 10 ∧
    (p256EcdsaDescriptorALinked.tables.getD 4 ⟨"", 0, []⟩).columns.length = 23 ∧
    (p256EcdsaDescriptorALinked.tables.getD 5 ⟨"", 0, []⟩).name = "link_rng" ∧
    (p256EcdsaDescriptorALinked.tables.getD 5 ⟨"", 0, []⟩).logRows = 9 ∧
    (p256EcdsaDescriptorALinked.tables.getD 5 ⟨"", 0, []⟩).columns.length = 2 := by
  decide +kernel

private theorem p256_psi_groups :
    groupOffsets p256EcdsaDescriptorALinked 8 (gkrTables p256EcdsaDescriptorALinked) 0 =
      [(0, 0), (1, 35), (2, 36), (3, 37), (4, 38), (5, 39)] ∧
    (groupsAt p256EcdsaDescriptorALinked 8 0).length = 35 ∧
    (groupsAt p256EcdsaDescriptorALinked 8 1).length = 1 ∧
    (groupsAt p256EcdsaDescriptorALinked 8 2).length = 1 ∧
    (groupsAt p256EcdsaDescriptorALinked 8 3).length = 1 ∧
    (groupsAt p256EcdsaDescriptorALinked 8 4).length = 1 ∧
    (groupsAt p256EcdsaDescriptorALinked 8 5).length = 1 := by
  decide +kernel

private theorem findIdx?_eq_some_of_nodup {α : Type} (f : α → String) :
    ∀ (l : List α), (l.map f).Nodup → ∀ (i : Nat) (x : α),
      l[i]? = some x → l.findIdx? (fun y => f y == f x) = some i
  | [], _, _, _, h => by cases h
  | a :: l, hnd, 0, x, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    simp [List.findIdx?_cons]
  | a :: l, hnd, i + 1, x, h => by
    rw [List.map_cons, List.nodup_cons] at hnd
    simp only [List.getElem?_cons_succ] at h
    have hmem : f x ∈ l.map f := List.mem_map_of_mem (List.mem_of_getElem? h)
    have hne : (f a == f x) = false := beq_eq_false_iff_ne.mpr fun he => hnd.1 (he ▸ hmem)
    rw [List.findIdx?_cons, hne]
    simp [findIdx?_eq_some_of_nodup f l hnd.2 i x h]

private theorem columnPos_of_validate {d : CanonicalDescriptor} (hval : validateDescriptor d = .ok ())
    {ti ci : Nat} {col : EmitColumn} (hti : ti < d.tables.length)
    (hcol : (d.tables.getD ti ⟨"", 0, []⟩).columns[ci]? = some col) :
    columnPos d (d.tables.getD ti ⟨"", 0, []⟩).name col.name = some (ti, ci) := by
  obtain ⟨hTNd, hCNd⟩ := names_of_validate d hval
  have htGet : d.tables[ti]? = some (d.tables.getD ti ⟨"", 0, []⟩) := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hti]; rfl
  have htMem : d.tables.getD ti ⟨"", 0, []⟩ ∈ d.tables := List.mem_of_getElem? htGet
  have hTiFind := findIdx?_eq_some_of_nodup EmitTable.name d.tables hTNd ti _ htGet
  have hCiFind := findIdx?_eq_some_of_nodup EmitColumn.name _ (hCNd _ htMem) ci col hcol
  unfold columnPos
  change (do
    let ti' ← d.tables.findIdx? (·.name == (d.tables.getD ti ⟨"", 0, []⟩).name)
    let t ← d.tables[ti']?
    let ci' ← t.columns.findIdx? (·.name == col.name)
    pure (ti', ci')) = some (ti, ci)
  simp only [bind, Option.bind, hTiFind, htGet, hCiFind, pure]

private theorem p256_link_cols :
    (p256EcdsaDescriptorALinked.tables.getD 4 ⟨"", 0, []⟩).columns[3]? = some (.committed "t") ∧
    (p256EcdsaDescriptorALinked.tables.getD 4 ⟨"", 0, []⟩).columns[4]? = some (.committed "q") ∧
    (p256EcdsaDescriptorALinked.tables.getD 5 ⟨"", 0, []⟩).columns[1]? = some (.committed "mult") ∧
    (∀ c, c < 23 → ∀ nm, (p256EcdsaDescriptorALinked.tables.getD 4 ⟨"", 0, []⟩).columns[c]? = some (.committed nm) →
      c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4) ∧
    (∀ c, c < 2 → ∀ nm, (p256EcdsaDescriptorALinked.tables.getD 3 ⟨"", 0, []⟩).columns[c]? = some (.committed nm) →
      c = 1) ∧
    (∀ c, c < 2 → ∀ nm, (p256EcdsaDescriptorALinked.tables.getD 5 ⟨"", 0, []⟩).columns[c]? = some (.committed nm) →
      c = 1) := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_⟩
  · intro c hc nm hcol
    have hchk : ((List.range 23).all fun i =>
        !(isCommittedCol ((p256EcdsaDescriptorALinked.tables.getD 4 ⟨"", 0, []⟩).columns.getD i (.pubCol ""))) ||
        i < 5) = true := by decide
    have h := List.all_eq_true.mp hchk c (List.mem_range.mpr hc)
    rw [List.getD_eq_getElem?_getD, hcol, Option.getD_some] at h
    simp only [isCommittedCol, Bool.not_true, Bool.false_or, decide_eq_true_eq] at h
    omega
  · intro c hc nm hcol
    have : c = 0 ∨ c = 1 := by omega
    rcases this with rfl | rfl
    · have h0 : (p256EcdsaDescriptorALinked.tables.getD 3 ⟨"", 0, []⟩).columns[0]? = some (.preprocessedIndex "v") := by decide
      rw [h0] at hcol; cases hcol
    · rfl
  · intro c hc nm hcol
    have : c = 0 ∨ c = 1 := by omega
    rcases this with rfl | rfl
    · have h0 : (p256EcdsaDescriptorALinked.tables.getD 5 ⟨"", 0, []⟩).columns[0]? = some (.preprocessedIndex "v") := by decide
      rw [h0] at hcol; cases hcol
    · rfl

private theorem p256_isSecondPhase_iff {ti ci : Nat} {nm : String}
    (hti : ti < 6)
    (hcol : (p256EcdsaDescriptorALinked.tables.getD ti ⟨"", 0, []⟩).columns[ci]? = some (.committed nm)) :
    isSecondPhase p256EcdsaDescriptorALinked
      (p256EcdsaDescriptorALinked.tables.getD ti ⟨"", 0, []⟩).name nm =
      (p256LateBlock? ti ci).isSome := by
  have hm := p256_table_meta
  have hlc := p256_link_cols
  have hciLt : ci < (p256EcdsaDescriptorALinked.tables.getD ti ⟨"", 0, []⟩).columns.length :=
    (List.getElem?_eq_some_iff.mp hcol).1
  have : ti = 0 ∨ ti = 1 ∨ ti = 2 ∨ ti = 3 ∨ ti = 4 ∨ ti = 5 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [hm.1]; rfl
  · rw [hm.2.2.2.1]; rfl
  · rw [hm.2.2.2.2.2.2.1]; rfl
  · rw [hm.2.2.2.2.2.2.2.2.2.1]; rfl
  · rw [hm.2.2.2.2.2.2.2.2.2.2.2.2.1]
    rcases hlc.2.2.2.1 ci (by omega) nm hcol with rfl | rfl | rfl | rfl | rfl
    · have hx : (p256EcdsaDescriptorALinked.tables.getD 4 ⟨"", 0, []⟩).columns[0]? = some (.committed "x") := by decide
      rw [hx] at hcol; injection hcol with hcol; injection hcol with hnm; subst hnm; decide
    · have hb : (p256EcdsaDescriptorALinked.tables.getD 4 ⟨"", 0, []⟩).columns[1]? = some (.committed "b") := by decide
      rw [hb] at hcol; injection hcol with hcol; injection hcol with hnm; subst hnm; decide
    · have hl : (p256EcdsaDescriptorALinked.tables.getD 4 ⟨"", 0, []⟩).columns[2]? = some (.committed "limb") := by decide
      rw [hl] at hcol; injection hcol with hcol; injection hcol with hnm; subst hnm; decide
    · rw [hlc.1] at hcol; injection hcol with hcol; injection hcol with hnm; subst hnm; decide
    · rw [hlc.2.1] at hcol; injection hcol with hcol; injection hcol with hnm; subst hnm; decide
  · rw [hm.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
    have hci1 : ci = 1 := hlc.2.2.2.2.2 ci (by omega) nm hcol
    subst hci1
    rw [hlc.2.2.1] at hcol; injection hcol with hcol; injection hcol with hnm; subst hnm; decide

/-- **Constructive instantiation of `ThreeLayoutBinding` for `p256EcdsaDescriptorALinked` (`K = 8`).**
    Discharges all three block-width invariants and the cut-to-`ZkClaimsOk` extraction across
    `p256LinkedBatchLayout` (`vars = 21`), `p256LinkedPsiLayout` (`vars = 19`), and
    `p256LinkedLateLayout` (`vars = 14`), with ZERO uninstantiated binding hypotheses. -/
theorem p256Linked_threeLayoutBinding
    (pub : TableAssignment) (pub2 : Ext5 → TableAssignment)
    (B_batch B_psi : Nat → Fp61) (B_late : Ext5 → Nat → Fp61) :
    ThreeLayoutBinding ext5OfFp ext5Basis p256EcdsaDescriptorALinked 8
      pub (extractP256C1 B_batch) pub2 (extractP256C2 B_late)
      (fun _ => extractP256Gc B_batch) (fun _ => extractP256Psi B_psi)
      p256LinkedBatchLayout p256LinkedPsiLayout p256LinkedLateLayout
      (fun i => ext5OfFp (B_batch i)) (fun i => ext5OfFp (B_psi i))
      (fun c i => ext5OfFp (B_late c i))
      (fun _ => p256LinkedBatchClaims) (fun _ => p256LinkedPsiClaims) (fun _ => p256LinkedLateClaims) := by
  have hm := p256_table_meta
  have hlc := p256_link_cols
  have hpg := p256_psi_groups
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- 1. `p256LinkedBatchClaims` point widths match `p256LinkedBatchLayout.width`
    intro _ cls hwf cl hcl
    simp only [p256LinkedBatchClaims, List.mem_append, List.mem_filterMap, List.mem_map] at hcl
    rcases hcl with ⟨c0, hc0, hmap⟩ | ⟨l0, hl0, rfl⟩
    · split at hmap
      · cases hmap
      · rename_i hnotLate
        simp only [Option.some.injEq] at hmap
        subst hmap
        obtain ⟨hti, ⟨nm, hcol⟩, hlen⟩ := hwf.1 c0 hc0
        rw [p256_tables_len] at hti
        have hciLt : c0.column < (p256EcdsaDescriptorALinked.tables.getD c0.table ⟨"", 0, []⟩).columns.length :=
          (List.getElem?_eq_some_iff.mp hcol).1
        rw [hlen]
        unfold mOf rOf rowVars minBlindedRowVars p256LinkedBatchLayout p256BatchBlock
        have : c0.table = 0 ∨ c0.table = 1 ∨ c0.table = 2 ∨ c0.table = 3 ∨ c0.table = 4 ∨ c0.table = 5 := by omega
        rcases this with h0 | h1 | h2 | h3 | h4 | h5
        · rw [h0] at hciLt ⊢; dsimp only; rw [hm.2.1]; simp [show ¬ (4 + c0.column < 4) by omega, show 4 + c0.column < 589 by omega]
        · rw [h1] at hciLt ⊢; dsimp only; rw [hm.2.2.2.2.1]; simp [show ¬ (590 + c0.column < 4) by omega,
            show ¬ (590 + c0.column < 589) by omega, show 590 + c0.column ≠ 589 by omega, show 590 + c0.column < 7073 by omega]
        · rw [h2] at hciLt ⊢; dsimp only; rw [hm.2.2.2.2.2.2.2.1]; simp [show ¬ (4233 + c0.column < 4) by omega,
            show ¬ (4233 + c0.column < 589) by omega, show 4233 + c0.column ≠ 589 by omega, show 4233 + c0.column < 7073 by omega]
        · rw [h3]; dsimp only; rw [hm.2.2.2.2.2.2.2.2.2.2.1]; simp
        · rw [h4] at hciLt hcol hnotLate ⊢
          dsimp only; rw [hm.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
          rcases hlc.2.2.2.1 c0.column (by omega) nm hcol with hc | hc | hc | hc | hc
          · rw [hc]; decide
          · rw [hc]; decide
          · rw [hc]; decide
          · rw [hc] at hnotLate; simp [p256LateBlock?] at hnotLate
          · rw [hc] at hnotLate; simp [p256LateBlock?] at hnotLate
        · rw [h5] at hciLt hcol hnotLate
          have hc1 := hlc.2.2.2.2.2 c0.column (by omega) nm hcol
          rw [hc1] at hnotLate; simp [p256LateBlock?] at hnotLate
    · obtain ⟨_, hell⟩ := hwf.2.1 l0 hl0
      rw [p256_maxLibraEll] at hell
      show ((powerPoint l0.r l0.ell ++ List.replicate (4 - l0.ell) Ext5.zero) ++
        (toBits 7 l0.slot).map bitVal ++ ext5KronPoint).length = 14
      simp only [List.length_append, powerPoint_len, List.length_replicate, List.length_map,
        toBits_length, ext5KronPoint, List.length_cons, List.length_nil]
      omega
  · -- 2. `p256LinkedPsiClaims` point widths match `p256LinkedPsiLayout.width`
    intro _ cls hwf cl hcl
    simp only [p256LinkedPsiClaims, List.mem_map] at hcl
    obtain ⟨p0, hp0, rfl⟩ := hcl
    obtain ⟨hlimb, ti, hinfo⟩ := hwf.2.2 p0 hp0
    unfold psiGroupInfo at hinfo
    rw [hpg.1] at hinfo
    simp only [List.find?_cons, hpg.2.1, hpg.2.2.1, hpg.2.2.2.1, hpg.2.2.2.2.1, hpg.2.2.2.2.2.1,
      hpg.2.2.2.2.2.2, List.find?_nil] at hinfo
    by_cases hg35 : p0.group < 35
    · have hcond : decide (0 ≤ p0.group ∧ p0.group < 0 + 35) = true := decide_eq_true (by omega)
      rw [hcond] at hinfo
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hinfo
      obtain ⟨_, hlen⟩ := hinfo
      rw [← hlen]
      show mOf p256EcdsaDescriptorALinked 0 = p256LinkedPsiLayout.width (p256PsiBlock p0.group p0.limb)
      unfold mOf rOf rowVars minBlindedRowVars p256LinkedPsiLayout p256PsiBlock
      rw [hm.2.1]
      simp [show p0.group ≠ 38 by omega, hg35, show ¬ (5 + 5 * p0.group + p0.limb < 5) by omega,
        show 5 + 5 * p0.group + p0.limb < 185 by omega]
    · have hcond0 : decide (0 ≤ p0.group ∧ p0.group < 0 + 35) = false := decide_eq_false (by omega)
      rw [hcond0] at hinfo
      by_cases hg35e : p0.group = 35
      · have hcond1 : decide (35 ≤ p0.group ∧ p0.group < 35 + 1) = true := decide_eq_true (by omega)
        rw [hcond1] at hinfo
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hinfo
        obtain ⟨_, hlen⟩ := hinfo; rw [← hlen, hg35e]
        unfold mOf rOf rowVars minBlindedRowVars p256LinkedPsiLayout p256PsiBlock; rw [hm.2.2.2.2.1]
        simp [show ¬ (190 + p0.limb < 5) by omega, show ¬ (190 + p0.limb < 185) by omega,
          show ¬ (190 + p0.limb < 190) by omega, show 190 + p0.limb < 200 by omega]
      · have hcond1 : decide (35 ≤ p0.group ∧ p0.group < 35 + 1) = false := decide_eq_false (by omega)
        rw [hcond1] at hinfo
        by_cases hg36 : p0.group = 36
        · have hcond2 : decide (36 ≤ p0.group ∧ p0.group < 36 + 1) = true := decide_eq_true (by omega)
          rw [hcond2] at hinfo
          simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hinfo
          obtain ⟨_, hlen⟩ := hinfo; rw [← hlen, hg36]
          unfold mOf rOf rowVars minBlindedRowVars p256LinkedPsiLayout p256PsiBlock; rw [hm.2.2.2.2.2.2.2.1]
          simp [show ¬ (195 + p0.limb < 5) by omega, show ¬ (195 + p0.limb < 185) by omega,
            show ¬ (195 + p0.limb < 190) by omega, show 195 + p0.limb < 200 by omega]
        · have hcond2 : decide (36 ≤ p0.group ∧ p0.group < 36 + 1) = false := decide_eq_false (by omega)
          rw [hcond2] at hinfo
          by_cases hg37 : p0.group = 37
          · have hcond3 : decide (37 ≤ p0.group ∧ p0.group < 37 + 1) = true := decide_eq_true (by omega)
            rw [hcond3] at hinfo
            simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hinfo
            obtain ⟨_, hlen⟩ := hinfo; rw [← hlen, hg37]
            unfold mOf rOf rowVars minBlindedRowVars p256LinkedPsiLayout p256PsiBlock; rw [hm.2.2.2.2.2.2.2.2.2.2.1]
            simp [show ¬ (185 + p0.limb < 5) by omega, show ¬ (185 + p0.limb < 185) by omega,
              show 185 + p0.limb < 190 by omega]
          · have hcond3 : decide (37 ≤ p0.group ∧ p0.group < 37 + 1) = false := decide_eq_false (by omega)
            rw [hcond3] at hinfo
            by_cases hg38 : p0.group = 38
            · have hcond4 : decide (38 ≤ p0.group ∧ p0.group < 38 + 1) = true := decide_eq_true (by omega)
              rw [hcond4] at hinfo
              simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hinfo
              obtain ⟨_, hlen⟩ := hinfo; rw [← hlen, hg38]
              unfold mOf rOf rowVars minBlindedRowVars p256LinkedPsiLayout p256PsiBlock; rw [hm.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
              simp [hlimb]
            · have hcond4 : decide (38 ≤ p0.group ∧ p0.group < 38 + 1) = false := decide_eq_false (by omega)
              rw [hcond4] at hinfo
              by_cases hg39 : p0.group = 39
              · have hcond5 : decide (39 ≤ p0.group ∧ p0.group < 39 + 1) = true := decide_eq_true (by omega)
                rw [hcond5] at hinfo
                simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hinfo
                obtain ⟨_, hlen⟩ := hinfo; rw [← hlen, hg39]
                unfold mOf rOf rowVars minBlindedRowVars p256LinkedPsiLayout p256PsiBlock; rw [hm.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
                simp [show ¬ (180 + p0.limb < 5) by omega, show 180 + p0.limb < 185 by omega]
              · have hcond5 : decide (39 ≤ p0.group ∧ p0.group < 39 + 1) = false := decide_eq_false (by omega)
                rw [hcond5] at hinfo
                cases hinfo
  · -- 3. `p256LinkedLateClaims` point widths match `p256LinkedLateLayout.width`
    intro _ cls hwf cl hcl
    simp only [p256LinkedLateClaims, List.mem_filterMap] at hcl
    obtain ⟨c0, hc0, hmap⟩ := hcl
    obtain ⟨_, _, hlen⟩ := hwf.1 c0 hc0
    unfold p256LateBlock? at hmap
    split at hmap
    · rename_i h43; simp only [Option.map_some, Option.some.injEq] at hmap; subst hmap
      rw [hlen, h43.1]; unfold mOf rOf rowVars minBlindedRowVars p256LinkedLateLayout; rw [hm.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; dsimp only; decide
    · split at hmap
      · rename_i h44; simp only [Option.map_some, Option.some.injEq] at hmap; subst hmap
        rw [hlen, h44.1]; unfold mOf rOf rowVars minBlindedRowVars p256LinkedLateLayout; rw [hm.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; dsimp only; decide
      · split at hmap
        · rename_i h51; simp only [Option.map_some, Option.some.injEq] at hmap; subst hmap
          rw [hlen, h51.1]; unfold mOf rOf rowVars minBlindedRowVars p256LinkedLateLayout; rw [hm.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; dsimp only; decide
        · cases hmap
  · -- 4. Cut-table openings imply `ZkClaimsOk` on extracted `(C1, C2 c, Gc, Psi)`
    intro c cls hwf hB hP hL
    refine ⟨?_, ?_, ?_⟩
    · -- Committed column claims (`cls.cols`)
      intro cl hcl
      obtain ⟨hti, ⟨nm, hcol⟩, _⟩ := hwf.1 cl hcl
      have hti6 : cl.table < 6 := by rwa [p256_tables_len] at hti
      have hsp := p256_isSecondPhase_iff hti6 hcol
      unfold hatTab
      dsimp only
      rw [hcol]
      dsimp only
      cases hlate : p256LateBlock? cl.table cl.column with
      | none =>
        have hmemB : ⟨p256BatchBlock cl.table cl.column, cl.point, cl.value⟩ ∈ p256LinkedBatchClaims cls := by
          apply List.mem_append_left
          exact List.mem_filterMap.mpr ⟨cl, hcl, by simp [hlate]⟩
        have hval := hB _ hmemB
        rw [hlate] at hsp
        have hfirst : phaseMerge p256EcdsaDescriptorALinked (extractP256C1 B_batch) (extractP256C2 B_late c)
            (p256EcdsaDescriptorALinked.tables.getD cl.table ⟨"", 0, []⟩).name nm =
            extractP256C1 B_batch (p256EcdsaDescriptorALinked.tables.getD cl.table ⟨"", 0, []⟩).name nm :=
          phaseMerge_first _ _ _ (by simpa using hsp)
        rw [hfirst]
        have hpos := columnPos_of_validate p256EcdsaDescriptorALinked_valid hti hcol
        have hfun : (fun j => ext5OfFp (extractP256C1 B_batch
            (p256EcdsaDescriptorALinked.tables.getD cl.table ⟨"", 0, []⟩).name nm j)) =
            cut p256LinkedBatchLayout (fun i => ext5OfFp (B_batch i)) (p256BatchBlock cl.table cl.column) := by
          funext j
          unfold extractP256C1
          change ext5OfFp (match columnPos p256EcdsaDescriptorALinked
            (p256EcdsaDescriptorALinked.tables.getD cl.table ⟨"", 0, []⟩).name (EmitColumn.committed nm).name with
            | some (ti, ci) => cut p256LinkedBatchLayout B_batch (p256BatchBlock ti ci) j
            | none => Fp61.zero) = _
          rw [hpos]
          rfl
        rw [hfun]
        exact hval.symm
      | some b =>
        have hmemL : ⟨b, cl.point, cl.value⟩ ∈ p256LinkedLateClaims cls :=
          List.mem_filterMap.mpr ⟨cl, hcl, by simp [hlate]⟩
        have hval := hL _ hmemL
        rw [hlate] at hsp
        have hsec : phaseMerge p256EcdsaDescriptorALinked (extractP256C1 B_batch) (extractP256C2 B_late c)
            (p256EcdsaDescriptorALinked.tables.getD cl.table ⟨"", 0, []⟩).name nm =
            extractP256C2 B_late c (p256EcdsaDescriptorALinked.tables.getD cl.table ⟨"", 0, []⟩).name nm :=
          phaseMerge_second _ _ _ (by simpa using hsp)
        rw [hsec]
        unfold p256LateBlock? at hlate
        split at hlate
        · rename_i h43
          obtain ⟨ht4, hc3⟩ := h43
          simp only [Option.some.injEq] at hlate; subst hlate
          rw [ht4, hc3] at hcol
          rw [hlc.1] at hcol; injection hcol with hcol; injection hcol with hnm; subst hnm
          rw [ht4, hm.2.2.2.2.2.2.2.2.2.2.2.2.1]
          exact hval.symm
        · split at hlate
          · rename_i h44
            obtain ⟨ht4, hc4⟩ := h44
            simp only [Option.some.injEq] at hlate; subst hlate
            rw [ht4, hc4] at hcol
            rw [hlc.2.1] at hcol; injection hcol with hcol; injection hcol with hnm; subst hnm
            rw [ht4, hm.2.2.2.2.2.2.2.2.2.2.2.2.1]
            exact hval.symm
          · split at hlate
            · rename_i h51
              obtain ⟨ht5, hc1⟩ := h51
              simp only [Option.some.injEq] at hlate; subst hlate
              rw [ht5, hc1] at hcol
              rw [hlc.2.2.1] at hcol; injection hcol with hcol; injection hcol with hnm; subst hnm
              rw [ht5, hm.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
              exact hval.symm
            · cases hlate
    · -- Libra mask claims (`cls.libra`) via Kronecker limb-bank opening
      intro cl hcl
      obtain ⟨hslot, hell⟩ := hwf.2.1 cl hcl
      rw [p256_zcRounds, p256_invRounds, p256_nMax] at hslot
      rw [p256_maxLibraEll] at hell
      have hmemB : ⟨0,
          (powerPoint cl.r cl.ell ++ List.replicate (4 - cl.ell) Ext5.zero) ++
            (toBits 7 cl.slot).map bitVal ++ ext5KronPoint,
          Ext5.mul ext5KronScale cl.value⟩ ∈ p256LinkedBatchClaims cls := by
        apply List.mem_append_right
        exact List.mem_map.mpr ⟨cl, hcl, rfl⟩
      have hval := hB _ hmemB
      have hcut : cut p256LinkedBatchLayout (fun i => ext5OfFp (B_batch i)) 0 =
          fun i => ext5OfFp (cut p256LinkedBatchLayout B_batch 0 i) := rfl
      rw [hcut, mle_libraBank_kronecker (cut p256LinkedBatchLayout B_batch 0) cl.slot cl.ell
        (by omega) hell cl.r] at hval
      exact (LawfulIntegralDomain.mul_left_cancel ext5KronScale_ne_zero hval).symm
    · -- Inverse limb claims (`cls.psi`)
      intro cl hcl
      have hmemP : ⟨p256PsiBlock cl.group cl.limb, cl.point, cl.value⟩ ∈ p256LinkedPsiClaims cls :=
        List.mem_map.mpr ⟨cl, hcl, rfl⟩
      exact (hP _ hmemP).symm

/-- **True end-to-end composed soundness of hiding-mode Phase-2 `p256_ecdsa_a_linked` (including all
    5 `evalChecks`, with concretely instantiated `ThreeLayoutBinding` and ZERO uninstantiated `hBind`).**
    Genuinely composes:
    1. `p256Linked_threeLayoutBinding` + `joint_three_layout_claims_sound` (via
       `runGoodZk2Staggered_implies_runGoodZk2`, lifting batched 3-commitment openings on
       `(B_batch, B_psi, B_late c)` through concrete `(21, 19, 14)`-variable layouts to `ZkClaimsOk`),
    2. `PiopZkSoundMain.piop_zk_extract_phase2_exists` with **kernel-discharged**
       `p256EcdsaDescriptorALinked_valid` and `p256EcdsaDescriptorALinked_evalChecks_valid`, and
    3. `EcdsaLinkedSound.p256EcdsaALinked_sound`,
    extracting a Phase-2 challenge `c ∈ S` whose cut witness
    `w := phaseMerge _ (extractP256C1 B_batch) (extractP256C2 B_late c)` satisfies `SatEval`,
    FIPS 186-5 P-256 ECDSA verification, and all three `GF(2^128)` MAC equations on the identical
    hidden `(qx, qy, e)` interface bits. -/
theorem joint_p256_linked_end_to_end_sound
    (pub : TableAssignment) (pub2 : Ext5 → TableAssignment)
    (P : List Ext5 → Nat → List Ext5)
    (B_batch B_psi : Nat → Fp61) (B_late : Ext5 → Nat → Fp61)
    (S : List Ext5) (hS : S.Nodup)
    (hmany : zkErr p256EcdsaDescriptorALinked 8 * S.length ^ (numChallengesZk p256EcdsaDescriptorALinked + 1)
      < ((tuples S (numChallengesZk p256EcdsaDescriptorALinked + 1)).filter
          (RunGoodZk2Staggered ext5OfFp ext5Basis p256EcdsaDescriptorALinked pub pub2 P 8
            p256LinkedBatchLayout p256LinkedPsiLayout p256LinkedLateLayout
            (fun i => ext5OfFp (B_batch i)) (fun i => ext5OfFp (B_psi i))
            (fun c i => ext5OfFp (B_late c i))
            (fun _ => p256LinkedBatchClaims) (fun _ => p256LinkedPsiClaims)
            (fun _ => p256LinkedLateClaims))).length * S.length)
    (A : Ext5 → Nat → Nat → Nat) (M : Ext5 → Nat → Nat)
    (hA : ∀ c ∈ S, ∀ r, r < 3 → ∀ j, j < 6 → A c r j < 2 ^ 128 ∧
      ∀ i, i < 128 → phaseMerge p256EcdsaDescriptorALinked pub (pub2 c) "link" (Link.aCol r) (128 * j + i) =
        Fp61.ofNat ((A c r j).testBit i).toNat)
    (hM : ∀ c ∈ S, ∀ r, r < 3 → M c r < 2 ^ 128 ∧
      ∀ i, i < 128 → phaseMerge p256EcdsaDescriptorALinked pub (pub2 c) "link" "m" (128 * r + i) =
        Fp61.ofNat ((M c r).testBit i).toNat) :
    ∃ c ∈ S,
      let pubC := phaseMerge p256EcdsaDescriptorALinked pub (pub2 c)
      let w := phaseMerge p256EcdsaDescriptorALinked (extractP256C1 B_batch) (extractP256C2 B_late c)
      SatEval p256EcdsaDescriptorALinked pubC w ∧
      linkedQx w < 2 ^ 256 ∧
      linkedQy w < 2 ^ 256 ∧
      linkedE w < 2 ^ 256 ∧
      ecdsaP256Verify (linkedQx w, linkedQy w) (linkedE w)
        (p256EcdsaCfgAShared.sigR (linkedPubOf pubC w) w)
        (p256EcdsaCfgAShared.sigS (linkedPubOf pubC w) w) = true ∧
      (∀ r, r < 3 → ∀ i, i < 128 → (w "link" "b" (128 * r + i)).val ≤ 1) ∧
      (∀ r, r < 3 → M c r = Link.mac (A c r) (Link.limbBlock w) (Link.maskOf w r)) ∧
      Link.limbBlock w 0 + 2 ^ 128 * Link.limbBlock w 1 = linkedQx w ∧
      Link.limbBlock w 2 + 2 ^ 128 * Link.limbBlock w 3 = linkedQy w ∧
      Link.limbBlock w 4 + 2 ^ 128 * Link.limbBlock w 5 = linkedE w := by
  have hBind := p256Linked_threeLayoutBinding pub pub2 B_batch B_psi B_late
  have hleRuns :
      ((tuples S (numChallengesZk p256EcdsaDescriptorALinked + 1)).filter
        (RunGoodZk2Staggered ext5OfFp ext5Basis p256EcdsaDescriptorALinked pub pub2 P 8
          p256LinkedBatchLayout p256LinkedPsiLayout p256LinkedLateLayout
          (fun i => ext5OfFp (B_batch i)) (fun i => ext5OfFp (B_psi i))
          (fun c i => ext5OfFp (B_late c i))
          (fun _ => p256LinkedBatchClaims) (fun _ => p256LinkedPsiClaims)
          (fun _ => p256LinkedLateClaims))).length ≤
      ((tuples S (numChallengesZk p256EcdsaDescriptorALinked + 1)).filter
        (RunGoodZk2 ext5OfFp ext5Basis p256EcdsaDescriptorALinked pub
          (extractP256C1 B_batch) pub2 (extractP256C2 B_late)
          (fun _ => extractP256Gc B_batch) (fun _ => extractP256Psi B_psi) P 8)).length :=
    length_filter_le_of_imp _ _
      (runGoodZk2Staggered_implies_runGoodZk2 ext5OfFp ext5Basis p256EcdsaDescriptorALinked pub
        (extractP256C1 B_batch) pub2 (extractP256C2 B_late)
        (fun _ => extractP256Gc B_batch) (fun _ => extractP256Psi B_psi) P 8
        p256LinkedBatchLayout p256LinkedPsiLayout p256LinkedLateLayout
        (fun i => ext5OfFp (B_batch i)) (fun i => ext5OfFp (B_psi i))
        (fun c i => ext5OfFp (B_late c i))
        (fun _ => p256LinkedBatchClaims) (fun _ => p256LinkedPsiClaims)
        (fun _ => p256LinkedLateClaims) hBind) _
  have hmanyUnbatched :
      zkErr p256EcdsaDescriptorALinked 8 * S.length ^ (numChallengesZk p256EcdsaDescriptorALinked + 1)
      < ((tuples S (numChallengesZk p256EcdsaDescriptorALinked + 1)).filter
          (RunGoodZk2 ext5OfFp ext5Basis p256EcdsaDescriptorALinked pub
            (extractP256C1 B_batch) pub2 (extractP256C2 B_late)
            (fun _ => extractP256Gc B_batch) (fun _ => extractP256Psi B_psi) P 8)).length * S.length :=
    Nat.lt_of_lt_of_le hmany (Nat.mul_le_mul_right S.length hleRuns)
  have hsp : p256EcdsaDescriptorALinked.secondPhase = some (ecdsaLinkedSecondPhase 3) := rfl
  have hK : dzkOf (3 + max 8 1) + 1 ≤ p61 := by unfold dzkOf ellOf p61; decide +kernel
  obtain ⟨c, hcS, hsatEval⟩ :=
    piop_zk_extract_phase2_exists ext5OfFp ext5Basis p256EcdsaDescriptorALinked pub
      (extractP256C1 B_batch) pub2 (extractP256C2 B_late)
      (fun _ => extractP256Gc B_batch) (fun _ => extractP256Psi B_psi) P 8
      ext5OfFp_hom p256EcdsaDescriptorALinked_valid p256EcdsaDescriptorALinked_evalChecks_valid
      (ecdsaLinkedSecondPhase 3) hsp hK S hS hmanyUnbatched
  exact ⟨c, hcS, hsatEval,
    p256EcdsaALinked_sound (phaseMerge p256EcdsaDescriptorALinked pub (pub2 c))
      (phaseMerge p256EcdsaDescriptorALinked (extractP256C1 B_batch) (extractP256C2 B_late c))
      hsatEval (A c) (M c) (hA c hcS) (hM c hcS)⟩

end ModeAndExtraction

/-! ## 3. Staggered 3-Commitment WHIR Concrete Security (`schedule.rs:1068-1428`, Commit `3752663`) -/

section StaggeredWhir

/-- Three-commitment staggered WHIR schedule (`PairSchedule::staggered` with `prefix_rounds = 1`
    and `rem = Some(mergeGRound, rem0)` in `crates/dsig-whir/src/schedule.rs:1068-1428`). -/
structure StaggeredPairSchedule where
  regime : Regime
  na : Nat
  nb : Nat
  nrem : Nat
  zk : Bool
  oodA : Nat
  oodB : Nat
  oodRem : Nat
  a0 : Round
  b0 : Round
  rem0 : Round
  mergeGRound : Nat
  gOod : Nat
  g : List Round
  grind : Nat
  deriving DecidableEq, Repr

/-- The shared rounds of `G` as a single schedule (no zero knowledge; `gOod` initial samples). -/
def StaggeredPairSchedule.gSchedule (p : StaggeredPairSchedule) : Schedule :=
  ⟨p.regime, p.na, false, p.gOod, p.g, p.grind⟩

/-- Round-0 terms of a single commitment before merging (out-of-domain, claim combination, fold
    sumcheck variables, and optional ZK mask line; Shift/Final are replaced by the merge Shift). -/
def commitRound0Terms (zk : Bool) (ood0 : Nat) (r : Round) (x : Rad) : List Frac :=
  [oodTerm x.list r.dim ood0, combineTerm x.list ood0] ++
    List.replicate r.fold (foldTerm x) ++
    (if zk then [maskTerm x] else [])

/-- Rounds of `G` with round `skipIdx`'s plain Shift term omitted (replaced by the merged
    `(G_{mr-1}, rem)` Shift term, matching `schedule.rs:1348`). -/
def gRoundsTermsSkipShift (grind : Nat) (skipIdx : Nat) : Nat → List (Round × Rad) → List Frac
  | _, [] => []
  | _, [p] =>
    List.replicate p.1.fold (foldTerm p.2) ++ [finalTerm p.2 p.1 grind]
  | idx, p :: q :: rest =>
    List.replicate p.1.fold (foldTerm p.2) ++
      [oodTerm q.2.list q.1.dim p.1.oodNext] ++
      (if idx == skipIdx then [] else [shiftTerm p.2 p.1 q.2.list grind]) ++
      gRoundsTermsSkipShift grind skipIdx (idx + 1) (q :: rest)

def gTermsWithMerge (s : Schedule) (rads : List Rad) (mergeGRound : Nat) : List Frac :=
  match s.rounds.zip rads with
  | [] => []
  | p :: rest =>
    [oodTerm p.2.list p.1.dim s.ood0, combineTerm p.2.list s.ood0] ++
      gRoundsTermsSkipShift s.grind (mergeGRound - 1) 0 (p :: rest)

/-- Absolute difference `|a - b|` on `Nat` (for smaller-half zero-tail padding charges). -/
def natAbsDiff (a b : Nat) : Nat :=
  if a ≤ b then b - a else a - b

/-- Every round-by-round error term of a staggered 3-commitment WHIR schedule, mirroring
    `crates/dsig-whir/src/schedule.rs:1304-1363` equation-for-equation (including the exact
    `abs(foldedLeftDim - foldedRightDim)` zero-tail coefficient claims batched under `gamma`
    in both `abShift` and `rShift`). -/
def staggeredTermsWith (p : StaggeredPairSchedule) (xA xB xR : Rad) (gs : List Rad) : List Frac :=
  let gPairs := p.g.zip gs
  let lG0 := (gs.head?.map (·.list)).getD 0
  let abBatch := overE (xA.list * xB.list)
  let abPad := natAbsDiff (ceilDivPow2 p.a0.dim p.a0.fold) (ceilDivPow2 p.b0.dim p.b0.fold)
  let abShift :=
    (xA.theta ^ p.a0.queries + xB.theta ^ p.b0.queries) * Frac.twoNeg p.grind +
      overE (lG0 * (p.a0.queries + p.b0.queries + p.gOod + 1 + abPad))
  let mr := p.mergeGRound
  let remMergeTerms : List Frac :=
    match (gPairs.drop (mr - 1)).head?, (gPairs.drop mr).head? with
    | some (gPrev, xPrev), some (_, xNext) =>
      let rBatch := overE (xPrev.list * xR.list)
      let remPad := natAbsDiff (ceilDivPow2 gPrev.dim gPrev.fold) (ceilDivPow2 p.rem0.dim p.rem0.fold)
      let rShift :=
        (xPrev.theta ^ gPrev.queries + xR.theta ^ p.rem0.queries) * Frac.twoNeg p.grind +
          overE (xNext.list * (gPrev.queries + p.rem0.queries + gPrev.oodNext + 1 + remPad))
      [rBatch, rShift]
    | _, _ => [1]
  commitRound0Terms p.zk p.oodA p.a0 xA ++
    commitRound0Terms p.zk p.oodB p.b0 xB ++
    [abBatch, abShift] ++
    commitRound0Terms p.zk p.oodRem p.rem0 xR ++
    remMergeTerms ++
    gTermsWithMerge p.gSchedule gs mr

def staggeredTerms (p : StaggeredPairSchedule) : List Frac :=
  staggeredTermsWith p (radOf p.regime p.a0) (radOf p.regime p.b0) (radOf p.regime p.rem0)
    (rads p.gSchedule)

/-- Challenge-round upper bound `k_bound` (`crates/dsig-whir/src/schedule.rs:1244-1252`). -/
def staggeredKBound (p : StaggeredPairSchedule) : Nat :=
  p.a0.fold + 3 + p.b0.fold + 6 + (p.rem0.fold + 4) + 1 + 3 +
    (p.g.map (·.fold)).sum + 3 * p.g.length

/-- Exact challenge rounds `challenge_rounds` (`crates/dsig-whir/src/schedule.rs:1358-1372`). -/
def staggeredChallengeRounds (p : StaggeredPairSchedule) : Nat :=
  ((if 0 < p.oodA then 1 else 0) + 1 + p.zk.toNat + p.a0.fold) +
  ((if 0 < p.oodB then 1 else 0) + 1 + p.zk.toNat + p.b0.fold) +
  ((if 0 < p.oodRem then 1 else 0) + 1 + p.zk.toNat + p.rem0.fold + 1) +
  1 + challengeRounds p.gSchedule

/-- Domain subgroup inclusion for `A → G_0`, `B → G_0`, `rem → G_{mr}`, and across `G`. -/
def staggeredDomainsOk (p : StaggeredPairSchedule) : Bool :=
  match p.g.head?, (p.g.drop p.mergeGRound).head? with
  | some g0, some gMr =>
    decide (p.a0.fold < p.a0.logDomain) &&
    decide (p.b0.fold < p.b0.logDomain) &&
    decide (p.rem0.fold < p.rem0.logDomain) &&
    decide (p.a0.logDomain - p.a0.fold ≤ g0.logDomain) &&
    decide (p.b0.logDomain - p.b0.fold ≤ g0.logDomain) &&
    decide (p.rem0.logDomain - p.rem0.fold ≤ gMr.logDomain) &&
    domainsOk p.g
  | _, _ => false

/-- QROM envelope shape & depth side conditions (`crates/dsig-whir/src/schedule.rs:1373-1390`). -/
def staggeredSideOk (p : StaggeredPairSchedule) : Bool :=
  let vq := p.a0.queries + p.b0.queries + p.rem0.queries + verifierQueries p.gSchedule
  let md := Nat.max (Nat.max (p.a0.logDomain - p.a0.fold) (p.b0.logDomain - p.b0.fold))
    (Nat.max (p.rem0.logDomain - p.rem0.fold) (maxDepth p.gSchedule))
  decide (1 ≤ p.mergeGRound) && decide (p.mergeGRound < p.g.length) &&
    decide (staggeredChallengeRounds p ≤ staggeredKBound p) &&
    decide (staggeredChallengeRounds p < 2 ^ 9) &&
    decide (vq + staggeredChallengeRounds p ≤ 2 ^ 15) &&
    decide (md ≤ 28) &&
    staggeredDomainsOk p

/-- Full decidable certificate check of a staggered 3-commitment WHIR schedule. -/
def staggeredCheck (p : StaggeredPairSchedule) : Bool :=
  !p.g.isEmpty &&
    roundCert p.regime p.a0 && roundCert p.regime p.b0 && roundCert p.regime p.rem0 &&
    p.g.all (roundCert p.regime) &&
    (staggeredTerms p).all (fun t => decide (t ≤ budget (staggeredKBound p))) &&
    staggeredSideOk p &&
    decide (budget (staggeredKBound p) ≤ Frac.twoNeg 264) &&
    decide (qromEnvelope logQueryBudget (staggeredChallengeRounds p) (budget (staggeredKBound p)) ≤
      Frac.twoNeg targetBits)

/-- **Named hypothesis (not proved here).** Round-by-round soundness of the staggered 3-commitment
    WHIR opening (`crates/dsig-whir/src/pair.rs::verify_pair_with_rem`, `schedule.rs::staggered`)
    with `grind` bits of proof of work: if the round-0 codes of `A`, `B`, `rem` and every round of
    `G` satisfy their `RadOk` list/MCA bounds, the staggered opening's RBR soundness error is at
    most the largest term in `staggeredTermsWith`. -/
def StaggeredProofOfWork_RbrTerms_AsAnalysed (U : Unmodelled)
    (rbrStag : StaggeredPairSchedule → Frac) : Prop :=
  ∀ (p : StaggeredPairSchedule) (xA xB xR : Rad) (gs : List Rad) (eps : Frac),
    0 < p.grind → p.g ≠ [] → gs.length = p.g.length →
    RadOk U p.a0 xA → RadOk U p.b0 xB → RadOk U p.rem0 xR →
    (∀ q ∈ p.g.zip gs, RadOk U q.1 q.2) →
    (∀ t ∈ staggeredTermsWith p xA xB xR gs, t ≤ eps) →
    rbrStag p ≤ eps

/-- **Named hypothesis (not proved here).** `[CDHZ25]` QROM soundness envelope for the compiled
    3-commitment staggered WHIR opening. -/
def StaggeredQromEnvelope (rbrStag : StaggeredPairSchedule → Frac)
    (qromStag : StaggeredPairSchedule → Nat → Frac) : Prop :=
  ∀ (p : StaggeredPairSchedule) (eps : Frac) (logT : Nat),
    24 ≤ logT → rbrStag p ≤ eps → staggeredSideOk p = true →
    qromStag p logT ≤ qromEnvelope logT (staggeredChallengeRounds p) eps

/-- **Named hypothesis (not proved here).** Classical random-oracle soundness envelope
    (`t · eps_RBR + 4 t^2 / 2^400`) for the compiled 3-commitment staggered WHIR opening. -/
def StaggeredRomEnvelope (rbrStag : StaggeredPairSchedule → Frac)
    (romStag : StaggeredPairSchedule → Nat → Frac) : Prop :=
  ∀ (p : StaggeredPairSchedule) (eps : Frac) (logT : Nat),
    rbrStag p ≤ eps → romStag p logT ≤ romEnvelope logT eps

/-- Toy lower-bound RBR floor `(maxClaims + oodA) / |E|` used solely inside
    `staggered_hypotheses_consistent` (matching `Unmodelled.consistencyWitness` — NOT a proof of
    WHIR security). -/
def toyStaggeredFloorRbr (p : StaggeredPairSchedule) : Frac :=
  if p.g.isEmpty then 0 else overE (maxClaims + p.oodA)

/-- Toy `[CDHZ25]` QROM envelope evaluated at `toyStaggeredFloorRbr p` (consistency witness only). -/
def toyStaggeredFloorQrom (p : StaggeredPairSchedule) (logT : Nat) : Frac :=
  qromEnvelope logT (staggeredChallengeRounds p) (toyStaggeredFloorRbr p)

/-- Toy classical ROM envelope evaluated at `toyStaggeredFloorRbr p` (consistency witness only). -/
def toyStaggeredFloorRom (p : StaggeredPairSchedule) (logT : Nat) : Frac :=
  romEnvelope logT (toyStaggeredFloorRbr p)

/-- Closed-form calculator formula for the maximum round-by-round fraction in `staggeredTerms p`
    (pure rational arithmetic — cryptographic RBR security requires `DKT26` +
    `StaggeredProofOfWork_RbrTerms_AsAnalysed`). -/
def staggeredRbrFormula (p : StaggeredPairSchedule) : Frac :=
  maxList (staggeredTerms p)

/-- Closed-form calculator formula for the `[CDHZ25]` QROM envelope evaluated at
    `staggeredRbrFormula p` (pure rational arithmetic — cryptographic QROM security requires
    `DKT26` + `StaggeredProofOfWork_RbrTerms_AsAnalysed` + `StaggeredQromEnvelope`). -/
def staggeredQromFormula (p : StaggeredPairSchedule) (logT : Nat) : Frac :=
  qromEnvelope logT (staggeredChallengeRounds p) (staggeredRbrFormula p)

/-- Closed-form calculator formula for the classical ROM envelope evaluated at
    `staggeredRbrFormula p` (pure rational arithmetic — cryptographic ROM security requires
    `DKT26` + `StaggeredProofOfWork_RbrTerms_AsAnalysed` + `StaggeredRomEnvelope`). -/
def staggeredRomFormula (p : StaggeredPairSchedule) (logT : Nat) : Frac :=
  romEnvelope logT (staggeredRbrFormula p)

/-- Consistency check ONLY (NOT a security proof): the staggered external literature hypotheses
    are jointly satisfiable (do not entail `False`), witnessed by the toy lower-bound model
    (`Unmodelled.consistencyWitness`, `toyStaggeredFloorRbr`, `toyStaggeredFloorQrom`,
    `toyStaggeredFloorRom`). -/
theorem staggered_hypotheses_consistent :
    StaggeredProofOfWork_RbrTerms_AsAnalysed .consistencyWitness toyStaggeredFloorRbr ∧
      StaggeredQromEnvelope toyStaggeredFloorRbr toyStaggeredFloorQrom ∧
      StaggeredRomEnvelope toyStaggeredFloorRbr toyStaggeredFloorRom := by
  refine ⟨?_,
    fun p _ logT _ hrbr _ => qromEnvelope_mono logT (staggeredChallengeRounds p) hrbr,
    fun _ _ logT hrbr => romEnvelope_mono logT hrbr⟩
  intro p xA xB xR gs eps _ hne _ hrA _ _ _ hterms
  cases hg : p.g with
  | nil => exact absurd hg hne
  | cons _ _ =>
    have hlist : 1 ≤ xA.list := hrA.1
    have hcomb_mem : combineTerm xA.list p.oodA ∈ staggeredTermsWith p xA xB xR gs := by
      unfold staggeredTermsWith commitRound0Terms
      simp
    have hle_comb : overE (maxClaims + p.oodA) ≤ combineTerm xA.list p.oodA := by
      unfold combineTerm
      apply overE_mono
      calc maxClaims + p.oodA = 1 * (maxClaims + p.oodA) := (Nat.one_mul _).symm
        _ ≤ xA.list * (maxClaims + p.oodA) := Nat.mul_le_mul_right _ hlist
    unfold toyStaggeredFloorRbr
    rw [hg]
    simp only [List.isEmpty_cons, Bool.false_eq_true, ite_false]
    exact Frac.le_trans hle_comb (hterms _ hcomb_mem)

theorem staggered_rbr_le_budget (U : Unmodelled) (rbrStag : StaggeredPairSchedule → Frac)
    (hG : StaggeredProofOfWork_RbrTerms_AsAnalysed U rbrStag)
    (p : StaggeredPairSchedule) (hgrind : 0 < p.grind)
    (hP : ProximityFor U p.regime) (h : staggeredCheck p = true) :
    rbrStag p ≤ budget (staggeredKBound p) := by
  simp only [staggeredCheck, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
    List.isEmpty_eq_false_iff, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hne, hca⟩, hcb⟩, hcr⟩, hcg⟩, hterms⟩, _⟩, _⟩, _⟩ := h
  have hradG : ∀ q ∈ p.g.zip (rads p.gSchedule), RadOk U q.1 q.2 := by
    intro q hq
    obtain ⟨hmem, heq⟩ := mem_zip_map (radOf p.regime) p.g q hq
    rw [heq]
    exact hP q.1 (hcg q.1 hmem)
  exact hG p _ _ _ (rads p.gSchedule) _ hgrind hne (by simp [rads, StaggeredPairSchedule.gSchedule])
    (hP p.a0 hca) (hP p.b0 hcb) (hP p.rem0 hcr) hradG hterms

theorem staggered_rbr_le_264 (U : Unmodelled) (rbrStag : StaggeredPairSchedule → Frac)
    (hG : StaggeredProofOfWork_RbrTerms_AsAnalysed U rbrStag)
    (p : StaggeredPairSchedule) (hgrind : 0 < p.grind)
    (hP : ProximityFor U p.regime) (h : staggeredCheck p = true) :
    rbrStag p ≤ Frac.twoNeg 264 := by
  have hb := staggered_rbr_le_budget U rbrStag hG p hgrind hP h
  simp only [staggeredCheck, Bool.and_eq_true, decide_eq_true_eq] at h
  exact Frac.le_trans hb h.1.2

theorem staggered_qrom_le_128 (U : Unmodelled) (rbrStag : StaggeredPairSchedule → Frac)
    (qromStag : StaggeredPairSchedule → Nat → Frac)
    (hG : StaggeredProofOfWork_RbrTerms_AsAnalysed U rbrStag)
    (hQ : StaggeredQromEnvelope rbrStag qromStag)
    (p : StaggeredPairSchedule) (hgrind : 0 < p.grind)
    (hP : ProximityFor U p.regime) (h : staggeredCheck p = true) :
    qromStag p logQueryBudget ≤ Frac.twoNeg targetBits := by
  have hb := staggered_rbr_le_budget U rbrStag hG p hgrind hP h
  simp only [staggeredCheck, Bool.and_eq_true, decide_eq_true_eq] at h
  exact Frac.le_trans (hQ p _ logQueryBudget (by decide) hb h.1.1.2) h.2

/-! ## 4. Actual Deployed `3752663` Linked P-256 Schedules & Kernel-Checked `≥ 128b` QROM Theorems -/

/-- Build `G` rounds with an extra `2 * max(dim, remMergeDim)` dimension doubling at `mergeGRound`,
    matching `crates/dsig-whir/src/schedule.rs:1259-1293`. -/
def buildStaggeredGRounds (mr remMergeDim : Nat) :
    Nat → Nat → List (Nat × Nat × Nat × Nat × Nat) → List Round
  | _, _, [] => []
  | idx, dim, (k, d, t, o, j) :: rest =>
    let dim' := if idx == mr then 2 * Nat.max dim remMergeDim else dim
    ⟨k, d, dim', t, o, j⟩ :: buildStaggeredGRounds mr remMergeDim (idx + 1) (ceilDivPow2 dim' k) rest

/-- Build a 3-commitment staggered schedule directly from its compact `(fold, logDomain, queries, eta)`
    plan; dimensions and ZK blinding cells are derived identically to `schedule.rs:1068-1294`. -/
def buildStaggered (regime : Regime) (na nb nrem : Nat) (zk : Bool) (oodA oodB oodRem : Nat)
    (aPlan bPlan remPlan : Nat × Nat × Nat × Nat) (mr gOod : Nat)
    (gPlan : List (Nat × Nat × Nat × Nat × Nat)) (grind : Nat) : StaggeredPairSchedule :=
  let (ka, da, ta, ja) := aPlan
  let (kb, db, tb, jb) := bPlan
  let (kr, dr, tr, jr) := remPlan
  let dimA := 2 ^ na + blindCells zk da [(ka, ta, 0, ja)]
  let dimB := 2 ^ nb + blindCells zk db [(kb, tb, 0, jb)]
  let dimR := 2 ^ nrem + blindCells zk dr [(kr, tr, 0, jr)]
  let gDim0 := 2 * Nat.max (ceilDivPow2 dimA ka) (ceilDivPow2 dimB kb)
  let remMergeDim := ceilDivPow2 dimR kr
  { regime, na, nb, nrem, zk, oodA, oodB, oodRem,
    a0 := ⟨ka, da, dimA, ta, 0, ja⟩,
    b0 := ⟨kb, db, dimB, tb, 0, jb⟩,
    rem0 := ⟨kr, dr, dimR, tr, 0, jr⟩,
    mergeGRound := mr,
    gOod,
    g := buildStaggeredGRounds mr remMergeDim 0 gDim0 gPlan,
    grind }

/-- **Deployed `3752663` Joint Linked P-256 Schedule (`352 KB`):**
    `PairParams::staggered(21, 19, Some(14))` with `grind = 16`, opening `batch` (`n_a = 21`),
    `psi` (`n_b = 19`, group size `k = 8`), and Phase-2 late MAC columns (`n_rem = 14`, merged at
    `G` round `2`) in a single 3-commitment WHIR tree. -/
def p256LinkedJointSchedule : StaggeredPairSchedule :=
  buildStaggered .johnsonLinear 21 19 14 true 2 2 2
    (5, 25, 132, 74) (3, 25, 89, 128) (3, 21, 74, 52) 2 1
    [(3, 24, 74, 1, 86), (3, 23, 59, 1, 171), (3, 22, 52, 1, 128), (2, 19, 51, 0, 48)] 16

/-- **Deployed `3752663` Legacy Split-Batch Linked P-256 Schedule:**
    `PairParams::staggered(20, 20, Some(18))` with `grind = 16`, retained by `verify_zk_piop`
    for backward-compatible verification of split-batch linked proofs. -/
def p256LinkedLegacySchedule : StaggeredPairSchedule :=
  buildStaggered .johnsonLinear 20 20 18 true 2 2 2
    (4, 24, 130, 52) (4, 24, 130, 52) (4, 21, 171, 20) 1 1
    [(3, 23, 87, 1, 74), (3, 22, 73, 1, 52), (3, 21, 57, 1, 73), (2, 20, 47, 0, 83)] 16

/-- Kernel-checked certificate of the deployed `352 KB` joint linked P-256 schedule. -/
theorem p256LinkedJoint_checked : staggeredCheck p256LinkedJointSchedule = true := by rbr_bound

/-- Kernel-checked certificate of the deployed legacy split-batch linked P-256 schedule. -/
theorem p256LinkedLegacy_checked : staggeredCheck p256LinkedLegacySchedule = true := by rbr_bound

/-- Unconditional arithmetic theorem: every round-by-round error term of the deployed `352 KB`
    joint P-256 schedule is at most `budget (staggeredKBound _) ≤ 2^-264`. -/
theorem p256LinkedJoint_terms_le :
    (∀ t ∈ staggeredTerms p256LinkedJointSchedule, t ≤ budget (staggeredKBound p256LinkedJointSchedule)) ∧
      budget (staggeredKBound p256LinkedJointSchedule) ≤ Frac.twoNeg 264 := by
  constructor
  · rbr_bound
  · rbr_bound

/-- Pure rational-arithmetic evaluation of the closed-form RBR calculator formula
    `0 < staggeredRbrFormula ≤ 2^-264` for the deployed `352 KB` joint P-256 schedule.
    **Not a standalone cryptographic soundness proof**: cryptographic RBR security is established
    conditionally by `p256LinkedJoint_rbr` under explicit `[DKT26]` + `StaggeredProofOfWork`
    literature hypotheses. -/
theorem p256LinkedJoint_rbrFormula_arith :
    (0 : Frac) < staggeredRbrFormula p256LinkedJointSchedule ∧
      staggeredRbrFormula p256LinkedJointSchedule ≤ Frac.twoNeg 264 := by
  constructor
  · rbr_bound
  · rbr_bound

/-- Pure rational-arithmetic evaluation of the closed-form `[CDHZ25]` QROM calculator formula
    `0 < staggeredQromFormula ≤ 2^-128` at `2^64` queries. **Not a standalone cryptographic proof**:
    QROM security is established conditionally by `p256LinkedJoint_qrom128` under explicit
    `DKT26_Thm5_12_JohnsonLinear_Preprint`, `StaggeredProofOfWork_RbrTerms_AsAnalysed`, and
    `StaggeredQromEnvelope`. -/
theorem p256LinkedJoint_qromFormula_arith :
    (0 : Frac) < staggeredQromFormula p256LinkedJointSchedule logQueryBudget ∧
      staggeredQromFormula p256LinkedJointSchedule logQueryBudget ≤ Frac.twoNeg targetBits := by
  constructor
  · rbr_bound
  · rbr_bound

/-- Pure rational-arithmetic evaluation of the closed-form classical ROM calculator formula
    `0 < staggeredRomFormula ≤ 2^-200` at `2^64` queries (conditional security is proved in
    `p256LinkedJoint_rom200` under explicit `[DKT26]` + `StaggeredRomEnvelope`). -/
theorem p256LinkedJoint_romFormula_arith :
    (0 : Frac) < staggeredRomFormula p256LinkedJointSchedule logQueryBudget ∧
      staggeredRomFormula p256LinkedJointSchedule logQueryBudget ≤ Frac.twoNeg 200 := by
  constructor
  · rbr_bound
  · rbr_bound

/-- Pure rational-arithmetic evaluation of the closed-form `[CDHZ25]` QROM calculator formula for
    the legacy split-batch linked P-256 schedule (conditional security is in `p256LinkedLegacy_qrom128`). -/
theorem p256LinkedLegacy_qromFormula_arith :
    (0 : Frac) < staggeredQromFormula p256LinkedLegacySchedule logQueryBudget ∧
      staggeredQromFormula p256LinkedLegacySchedule logQueryBudget ≤ Frac.twoNeg targetBits := by
  constructor
  · rbr_bound
  · rbr_bound

/-- **Round-by-round soundness (`≤ 2^-264`) of the deployed `352 KB` joint P-256 opening**
    (conditional on explicit external literature hypotheses `DKT26_Thm5_12_JohnsonLinear_Preprint`
    and `StaggeredProofOfWork_RbrTerms_AsAnalysed`). -/
theorem p256LinkedJoint_rbr (U : Unmodelled) (rbrStag : StaggeredPairSchedule → Frac)
    (hP : DKT26_Thm5_12_JohnsonLinear_Preprint U)
    (hG : StaggeredProofOfWork_RbrTerms_AsAnalysed U rbrStag) :
    rbrStag p256LinkedJointSchedule ≤ Frac.twoNeg 264 :=
  staggered_rbr_le_264 U rbrStag hG p256LinkedJointSchedule (by decide)
    (radOk_johnsonLinear hP) p256LinkedJoint_checked

/-- **128-bit QROM soundness (`≤ 2^-128` at `2^64` quantum queries) of the deployed `352 KB`
    joint P-256 opening** (conditional on explicit external literature hypotheses
    `DKT26_Thm5_12_JohnsonLinear_Preprint`, `StaggeredProofOfWork_RbrTerms_AsAnalysed`, and
    `StaggeredQromEnvelope`). -/
theorem p256LinkedJoint_qrom128 (U : Unmodelled) (rbrStag : StaggeredPairSchedule → Frac)
    (qromStag : StaggeredPairSchedule → Nat → Frac)
    (hP : DKT26_Thm5_12_JohnsonLinear_Preprint U)
    (hG : StaggeredProofOfWork_RbrTerms_AsAnalysed U rbrStag)
    (hQ : StaggeredQromEnvelope rbrStag qromStag) :
    qromStag p256LinkedJointSchedule logQueryBudget ≤ Frac.twoNeg targetBits :=
  staggered_qrom_le_128 U rbrStag qromStag hG hQ p256LinkedJointSchedule (by decide)
    (radOk_johnsonLinear hP) p256LinkedJoint_checked

private theorem p256LinkedJoint_romEnvelope_budget_le_200 :
    romEnvelope logQueryBudget (budget (staggeredKBound p256LinkedJointSchedule)) ≤ Frac.twoNeg 200 := by
  rbr_bound

/-- **200-bit classical ROM soundness (`≤ 2^-200` at `2^64` classical queries) of the deployed
    `352 KB` joint P-256 opening** (conditional on explicit external literature hypotheses
    `DKT26_Thm5_12_JohnsonLinear_Preprint`, `StaggeredProofOfWork_RbrTerms_AsAnalysed`, and
    `StaggeredRomEnvelope`). -/
theorem p256LinkedJoint_rom200 (U : Unmodelled) (rbrStag : StaggeredPairSchedule → Frac)
    (romStag : StaggeredPairSchedule → Nat → Frac)
    (hP : DKT26_Thm5_12_JohnsonLinear_Preprint U)
    (hG : StaggeredProofOfWork_RbrTerms_AsAnalysed U rbrStag)
    (hR : StaggeredRomEnvelope rbrStag romStag) :
    romStag p256LinkedJointSchedule logQueryBudget ≤ Frac.twoNeg 200 :=
  Frac.le_trans
    (hR _ _ logQueryBudget
      (staggered_rbr_le_budget U rbrStag hG p256LinkedJointSchedule (by decide)
        (radOk_johnsonLinear hP) p256LinkedJoint_checked))
    p256LinkedJoint_romEnvelope_budget_le_200

/-- **Round-by-round soundness (`≤ 2^-264`) of the legacy split-batch linked P-256 opening.** -/
theorem p256LinkedLegacy_rbr (U : Unmodelled) (rbrStag : StaggeredPairSchedule → Frac)
    (hP : DKT26_Thm5_12_JohnsonLinear_Preprint U)
    (hG : StaggeredProofOfWork_RbrTerms_AsAnalysed U rbrStag) :
    rbrStag p256LinkedLegacySchedule ≤ Frac.twoNeg 264 :=
  staggered_rbr_le_264 U rbrStag hG p256LinkedLegacySchedule (by decide)
    (radOk_johnsonLinear hP) p256LinkedLegacy_checked

/-- **128-bit QROM soundness (`≤ 2^-128` at `2^64` quantum queries) of the legacy split-batch
    linked P-256 opening.** -/
theorem p256LinkedLegacy_qrom128 (U : Unmodelled) (rbrStag : StaggeredPairSchedule → Frac)
    (qromStag : StaggeredPairSchedule → Nat → Frac)
    (hP : DKT26_Thm5_12_JohnsonLinear_Preprint U)
    (hG : StaggeredProofOfWork_RbrTerms_AsAnalysed U rbrStag)
    (hQ : StaggeredQromEnvelope rbrStag qromStag) :
    qromStag p256LinkedLegacySchedule logQueryBudget ≤ Frac.twoNeg targetBits :=
  staggered_qrom_le_128 U rbrStag qromStag hG hQ p256LinkedLegacySchedule (by decide)
    (radOk_johnsonLinear hP) p256LinkedLegacy_checked

/-! ## 5. Tightness Falsifiers & Pinned Rust-Calculator Cross-Check Lines -/

/-- Drop one query from round `0` (`A`), `1` (`B`), `2` (`rem`), or `3 + i` (`G_i`). -/
def StaggeredPairSchedule.fewerQueries (p : StaggeredPairSchedule) : Nat → StaggeredPairSchedule
  | 0 => { p with a0 := { p.a0 with queries := p.a0.queries - 1 } }
  | 1 => { p with b0 := { p.b0 with queries := p.b0.queries - 1 } }
  | 2 => { p with rem0 := { p.rem0 with queries := p.rem0.queries - 1 } }
  | i + 3 => { p with g := mapNth (fun r => { r with queries := r.queries - 1 }) i p.g }

/-- Dropping even a single query in the Phase-2 late commitment round (`i = 2`, `rem0`) or ANY
    shared round of `G` (`i = 3..6`, `G_0..G_3`) breaks `staggeredCheck` on the deployed `352 KB`
    joint P-256 schedule. Rounds `0` (`A0`) and `1` (`B0`) intentionally carry `1` bit of union-bound
    headroom from `build_commit_sched` (`schedule.rs:1106`), so they remain valid at `-1` query. -/
theorem p256LinkedJoint_rem_and_G_queries_tight :
    ([2, 3, 4, 5, 6] : List Nat).all
      (fun i => !staggeredCheck (p256LinkedJointSchedule.fewerQueries i)) = true := by
  rbr_bound

/-- The deployed `352 KB` joint P-256 budget is tight at 128 bits and fails 129-bit QROM. -/
theorem p256LinkedJoint_fails_at_129_bits :
    ¬ (qromEnvelope logQueryBudget (staggeredChallengeRounds p256LinkedJointSchedule)
        (budget (staggeredKBound p256LinkedJointSchedule)) ≤ Frac.twoNeg (targetBits + 1)) := by
  rbr_bound

/-- The deployed `352 KB` joint P-256 schedule fails under unique-decoding proximity analysis
    (explicitly requiring `DKT26_Thm5_12_JohnsonLinear_Preprint`). -/
theorem p256LinkedJoint_fails_as_uniqueDecoding :
    staggeredCheck { p256LinkedJointSchedule with regime := .uniqueDecoding } = false := by
  rbr_bound

/-- Format a staggered 3-commitment schedule for cross-checking against
    `crates/dsig-whir/tests/lean_concrete_security.rs`. -/
def staggeredLine (name : String) (p : StaggeredPairSchedule) : String :=
  let varsA := Nat.max (clog2 p.a0.dim) (p.na + p.zk.toNat)
  let finalVars := varsA - p.a0.fold + 2 - (p.g.map (·.fold)).sum
  let finalDim := (p.g.getLast?.map fun r => ceilDivPow2 r.dim r.fold).getD 0
  let fmtR0 (r : Round) := s!"{r.fold}:{r.logDomain}:{r.dim}:{r.queries}:{r.eta}"
  let rs := p.g.map fun r => s!"{r.fold}:{r.logDomain}:{r.dim}:{r.queries}:{r.oodNext}:{r.eta}"
  let pow := if p.grind = 0 then "" else s!" grind={p.grind}"
  s!"whir-staggered name={name} regime={p.regime.name} na={p.na} nb={p.nb} nrem={p.nrem} zk={p.zk.toNat} ooda={p.oodA} oodb={p.oodB} oodr={p.oodRem} g_ood={p.gOod} mr={p.mergeGRound} final={finalVars}/{finalDim} k={staggeredChallengeRounds p} rbr_sixteenths={sixteenthsOf (staggeredTerms p)} a0={fmtR0 p.a0} b0={fmtR0 p.b0} rem0={fmtR0 p.rem0} rounds={",".intercalate rs}{pow}"

/--
info: whir-staggered name=p256_linked_joint regime=JL na=21 nb=19 nrem=14 zk=1 ooda=2 oodb=2 oodr=2 g_ood=1 mr=2 final=8/134 k=46 rbr_sixteenths=4230 a0=5:25:2101696:132:74 b0=3:25:525080:89:128 rem0=3:21:17056:74:52 rounds=3:24:131356:74:1:86,3:23:16420:59:1:171,3:22:4264:52:1:128,2:19:533:51:0:48 grind=16
whir-staggered name=p256_linked_legacy regime=JL na=20 nb=20 nrem=18 zk=1 ooda=2 oodb=2 oodr=2 g_ood=1 mr=1 final=8/130 k=47 rbr_sixteenths=4229 a0=4:24:1050816:130:52 b0=4:24:1050816:130:52 rem0=4:21:265040:171:20 rounds=3:23:131352:87:1:74,3:22:33130:73:1:52,3:21:4142:57:1:73,2:20:518:47:0:83 grind=16
-/
#guard_msgs in
#eval do
  IO.println (staggeredLine "p256_linked_joint" p256LinkedJointSchedule)
  IO.println (staggeredLine "p256_linked_legacy" p256LinkedLegacySchedule)

end StaggeredWhir

/-! ## 6. Unified 3-Section Composition (`p256_ecdsa_a_linked` Joint 3-Commitment Opening) -/

section FullComposition

/-- The three concrete packed layouts for `p256EcdsaDescriptorALinked` (`K = 8`) match the deployed
    staggered 3-commitment WHIR schedule dimensions `(na, nb, nrem) = (21, 19, 14)` identically,
    and select the pure joint-late opening mode (`linkedModeCheck true false true = some .jointPhase2Late`). -/
theorem p256Linked_layouts_match_schedule :
    p256LinkedBatchLayout.vars = p256LinkedJointSchedule.na ∧
    p256LinkedPsiLayout.vars = p256LinkedJointSchedule.nb ∧
    p256LinkedLateLayout.vars = p256LinkedJointSchedule.nrem ∧
    linkedModeCheck true false true = some .jointPhase2Late :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Per-commitment random linear combination of true (`mle B (batchPoint L ...)`) vs claimed
    values under claim-batching challenge `η`. -/
def claimRlcPair {F : Type} [LawfulCommRing F]
    (η : F) (B : Nat → F) (L : Dsig.Piop.Batch.Layout)
    (cls : List (Dsig.Piop.Batch.Claim F)) : F × F :=
  (UniPoly.evalCoeffs (cls.map fun cl => mle B (batchPoint L cl.table cl.point)) η,
   UniPoly.evalCoeffs (cls.map fun cl => cl.value) η)

/-- Single combined stacked 3-commitment acceptance check on transcript `v = c :: u`,
    claim-batching challenge `η`, and 2-stage stacking challenges `(ξ, ξ_rem)`:
    checks `verifyZk ... v = .ok cls` and the SINGLE combined equation
    `valA + ξ * valB + ξ_rem * valC = sigA + ξ * sigB + ξ_rem * sigC`. -/
def RunGoodZk2Stacked {F : Type} [LawfulField F] [DecidableEq F]
    (ι : Fp61 → F) (limb : Nat → F) (d : CanonicalDescriptor)
    (pub : TableAssignment) (pub2 : F → TableAssignment)
    (P : List F → Nat → List F) (K : Nat)
    (L_batch L_psi L_late : Dsig.Piop.Batch.Layout)
    (B_batch B_psi : Nat → F) (B_late : F → Nat → F)
    (clBatch clPsi clLate : F → ZClaims F → List (Dsig.Piop.Batch.Claim F))
    (v : List F) (η ξ ξ_rem : F) : Bool :=
  match v with
  | [] => false
  | c :: u =>
    match verifyZk ι limb (zInteractive P) d pub K pub2 ⟨[], c :: u, 0⟩ with
    | .ok cls =>
      let (valA, sigA) := claimRlcPair η B_batch L_batch (clBatch c cls)
      let (valB, sigB) := claimRlcPair η B_psi L_psi (clPsi c cls)
      let (valC, sigC) := claimRlcPair η (B_late c) L_late (clLate c cls)
      decide (add (add valA (mul ξ valB)) (mul ξ_rem valC) =
        add (add sigA (mul ξ sigB)) (mul ξ_rem sigC))
    | .error _ => false

private theorem rlc_bad_le {F : Type} [LawfulField F] [DecidableEq F]
    (B : Nat → F) (L : Dsig.Piop.Batch.Layout) (cls : List (Dsig.Piop.Batch.Claim F))
    (hfail : ¬ (∀ cl ∈ cls, mle B (batchPoint L cl.table cl.point) = cl.value))
    (S : List F) (hS : S.Nodup) :
    (S.filter fun η => decide ((claimRlcPair η B L cls).1 = (claimRlcPair η B L cls).2)).length ≤ cls.length := by
  let ps := cls.map fun cl => mle B (batchPoint L cl.table cl.point)
  let qs := cls.map fun cl => cl.value
  have hne : ps ≠ qs := by
    intro heq
    apply hfail
    intro cl hcl
    have hzip : ∀ (l : List (Dsig.Piop.Batch.Claim F)),
        l.map (fun cl => mle B (batchPoint L cl.table cl.point)) = l.map (fun cl => cl.value) →
        ∀ c ∈ l, mle B (batchPoint L c.table c.point) = c.value := by
      intro l
      induction l with
      | nil => intro _ _ hc; simp at hc
      | cons x xs ih =>
        intro hl c hc
        simp only [List.map_cons, List.cons.injEq] at hl
        rcases List.mem_cons.mp hc with rfl | htail
        · exact hl.1
        · exact ih hl.2 c htail
    exact hzip cls heq cl hcl
  let diff := List.zipWith sub ps qs
  have hlen_pq : ps.length = qs.length := by simp [ps, qs]
  have hlen_d : diff.length = cls.length := by
    simp [diff, ps, qs]
  have hnz : ∃ c ∈ diff, c ≠ zero := by
    have hall0 : ∀ (xs ys : List F), xs.length = ys.length →
        ¬ (∃ c ∈ List.zipWith sub xs ys, c ≠ zero) → xs = ys := by
      intro xs
      induction xs with
      | nil => intro ys hl _; cases ys with | nil => rfl | cons _ _ => simp at hl
      | cons x xs ih =>
        intro ys hl hna
        cases ys with
        | nil => simp at hl
        | cons y ys =>
          have hxy : x = y := by
            have h0 : sub x y = zero := Decidable.byContradiction fun hne0 =>
              hna ⟨sub x y, List.mem_cons_self, hne0⟩
            exact eq_of_sub_eq_zero h0
          have htail : xs = ys := ih ys (by simp at hl; omega) fun ⟨c, hc, hcnz⟩ =>
            hna ⟨c, List.mem_cons_of_mem _ hc, hcnz⟩
          rw [hxy, htail]
    exact Decidable.byContradiction fun hna => hne (hall0 ps qs hlen_pq hna)
  have hroots : (S.filter fun η => decide (UniPoly.evalCoeffs diff η = zero)).length ≤ cls.length :=
    Dsig.Piop.schwartzZippel_roots_le_deg cls.length ⟨diff⟩ S hS (by rw [hlen_d]; omega) hnz
  have heq_f : (S.filter fun η => decide ((claimRlcPair η B L cls).1 = (claimRlcPair η B L cls).2)) =
      (S.filter fun η => decide (UniPoly.evalCoeffs diff η = zero)) := by
    have hpred : (fun η => decide ((claimRlcPair η B L cls).1 = (claimRlcPair η B L cls).2))
        = (fun η => decide (UniPoly.evalCoeffs diff η = zero)) := by
      funext η
      have heval : UniPoly.evalCoeffs diff η = sub (UniPoly.evalCoeffs ps η) (UniPoly.evalCoeffs qs η) := by
        have haux : ∀ (xs ys : List F), xs.length = ys.length →
            UniPoly.evalCoeffs (List.zipWith sub xs ys) η =
              sub (UniPoly.evalCoeffs xs η) (UniPoly.evalCoeffs ys η) := by
          intro xs
          induction xs with
          | nil => intro ys hl; cases ys with | nil => simp [UniPoly.evalCoeffs]; rw [sub_self] | cons _ _ => simp at hl
          | cons x xs ih =>
            intro ys hl
            cases ys with
            | nil => simp at hl
            | cons y ys =>
              simp only [List.zipWith_cons_cons, UniPoly.evalCoeffs, ih ys (by simp at hl; omega)]
              field_alg
        exact haux ps qs hlen_pq
      show decide (UniPoly.evalCoeffs ps η = UniPoly.evalCoeffs qs η) =
        decide (UniPoly.evalCoeffs diff η = zero)
      rw [heval]
      exact decide_eq_decide.mpr ⟨fun h => by rw [h, sub_self], fun h => eq_of_sub_eq_zero h⟩
    rw [hpred]
  rw [heq_f]
  exact hroots

private theorem length_filter_le_length {α : Type} (p : α → Bool) :
    ∀ xs : List α, (xs.filter p).length ≤ xs.length
  | [] => Nat.le_refl 0
  | x :: xs => by
      have ih := length_filter_le_length p xs
      cases h : p x <;> simp [h] <;> omega

private theorem filter_flatMap_length {α β : Type} (xs : List α) (f : α → List β) (p : β → Bool) :
    ((xs.flatMap f).filter p).length = (xs.map fun a => ((f a).filter p).length).sum := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
      simp only [List.flatMap_cons, List.filter_append, List.length_append, List.map_cons,
        List.sum_cons, ih]

private theorem sum_map_le_const {α : Type} (xs : List α) (f : α → Nat) (C : Nat)
    (h : ∀ a ∈ xs, f a ≤ C) : (xs.map f).sum ≤ xs.length * C := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
      have h1 := h a List.mem_cons_self
      have h2 := ih (fun b hb => h b (List.mem_cons_of_mem a hb))
      omega

private theorem sum_map_split_bool {α : Type} (xs : List α) (g : α → Bool) (f : α → Nat)
    (C1 C2 : Nat)
    (h1 : ∀ a ∈ xs, g a = true → f a ≤ C1)
    (h2 : ∀ a ∈ xs, g a = false → f a ≤ C2) :
    (xs.map f).sum ≤ (xs.filter g).length * C1 + xs.length * C2 := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
      simp only [List.map_cons, List.sum_cons, List.filter_cons, List.length_cons]
      have iht := ih (fun b hb => h1 b (List.mem_cons_of_mem a hb))
        (fun b hb => h2 b (List.mem_cons_of_mem a hb))
      cases hg : g a
      · simp only [Bool.false_eq_true, ↓reduceIte, Nat.succ_mul]
        have ha := h2 a List.mem_cons_self hg
        omega
      · simp only [↓reduceIte, List.length_cons, Nat.succ_mul]
        have ha := h1 a List.mem_cons_self hg
        omega

/-- **True compositional soundness of the stacked 3-commitment linked P-256 opening.**
Actually composes per-commitment claim-batching (`rlc_bad_le`) AND 2-stage 3-commitment stacking
(`three_commit_joint_stack_sound`) directly into `RunGoodZk2Staggered` ->
`joint_p256_linked_end_to_end_sound`:
For any claim-length cap `maxClaims` bounding `p256Linked{Batch,Psi,Late}Claims`, if the stacked
3-commitment verifier accepts strictly more than `(zkErr + maxClaims + 2) / |S|` fraction of
challenge tuples `(v, η, (ξ, ξ_rem)) ∈ S^{m+1} × S × (S × S)` (adding `(maxClaims + 2) / |S|` to
`zkErr / |S|`), then `RunGoodZk2Staggered` exceeds `zkErr / |S|` and yields a Phase-2 challenge
`c ∈ S` whose cut witness satisfies `SatEval`, FIPS 186-5 P-256 ECDSA, and all three `GF(2^128)`
MAC equations on the identical hidden `(qx, qy, e)` interface bits.

Note: concrete WHIR QROM/ROM schedule bounds (`p256LinkedJoint_{rbr, qrom128, rom200}`) and layout
checks (`p256Linked_layouts_match_schedule`) are proved separately above rather than artificially
tupled onto this ideal-oracle extraction theorem. -/
theorem joint_p256_linked_stacked_sound
    (pub : TableAssignment) (pub2 : Ext5 → TableAssignment)
    (P : List Ext5 → Nat → List Ext5)
    (B_batch B_psi : Nat → Fp61) (B_late : Ext5 → Nat → Fp61)
    (S : List Ext5) (hS : S.Nodup) (hSpos : 0 < S.length)
    (maxClaims : Nat)
    (hMax : ∀ c u cls,
      verifyZk ext5OfFp ext5Basis (zInteractive P) p256EcdsaDescriptorALinked pub 8 pub2 ⟨[], c :: u, 0⟩ = .ok cls →
        (p256LinkedBatchClaims cls).length ≤ maxClaims ∧
        (p256LinkedPsiClaims cls).length ≤ maxClaims ∧
        (p256LinkedLateClaims cls).length ≤ maxClaims)
    (hmany :
      (zkErr p256EcdsaDescriptorALinked 8 + maxClaims + 2)
        * S.length ^ (numChallengesZk p256EcdsaDescriptorALinked + 1) * S.length ^ 3
      < (((tuples S (numChallengesZk p256EcdsaDescriptorALinked + 1)).flatMap fun v =>
            S.flatMap fun η =>
              (pairsOf S S).map fun pq => (v, η, pq)).filter fun t =>
            RunGoodZk2Stacked ext5OfFp ext5Basis p256EcdsaDescriptorALinked pub pub2 P 8
              p256LinkedBatchLayout p256LinkedPsiLayout p256LinkedLateLayout
              (fun i => ext5OfFp (B_batch i)) (fun i => ext5OfFp (B_psi i))
              (fun c i => ext5OfFp (B_late c i))
              (fun _ => p256LinkedBatchClaims) (fun _ => p256LinkedPsiClaims)
              (fun _ => p256LinkedLateClaims) t.1 t.2.1 t.2.2.1 t.2.2.2).length * S.length)
    (A : Ext5 → Nat → Nat → Nat) (M : Ext5 → Nat → Nat)
    (hA : ∀ c ∈ S, ∀ r, r < 3 → ∀ j, j < 6 → A c r j < 2 ^ 128 ∧
      ∀ i, i < 128 → phaseMerge p256EcdsaDescriptorALinked pub (pub2 c) "link" (Link.aCol r) (128 * j + i) =
        Fp61.ofNat ((A c r j).testBit i).toNat)
    (hM : ∀ c ∈ S, ∀ r, r < 3 → M c r < 2 ^ 128 ∧
      ∀ i, i < 128 → phaseMerge p256EcdsaDescriptorALinked pub (pub2 c) "link" "m" (128 * r + i) =
        Fp61.ofNat ((M c r).testBit i).toNat) :
    ∃ c ∈ S,
      let pubC := phaseMerge p256EcdsaDescriptorALinked pub (pub2 c)
      let w := phaseMerge p256EcdsaDescriptorALinked (extractP256C1 B_batch) (extractP256C2 B_late c)
      SatEval p256EcdsaDescriptorALinked pubC w ∧
      linkedQx w < 2 ^ 256 ∧
      linkedQy w < 2 ^ 256 ∧
      linkedE w < 2 ^ 256 ∧
      ecdsaP256Verify (linkedQx w, linkedQy w) (linkedE w)
        (p256EcdsaCfgAShared.sigR (linkedPubOf pubC w) w)
        (p256EcdsaCfgAShared.sigS (linkedPubOf pubC w) w) = true ∧
      (∀ r, r < 3 → ∀ i, i < 128 → (w "link" "b" (128 * r + i)).val ≤ 1) ∧
      (∀ r, r < 3 → M c r = Link.mac (A c r) (Link.limbBlock w) (Link.maskOf w r)) ∧
      Link.limbBlock w 0 + 2 ^ 128 * Link.limbBlock w 1 = linkedQx w ∧
      Link.limbBlock w 2 + 2 ^ 128 * Link.limbBlock w 3 = linkedQy w ∧
      Link.limbBlock w 4 + 2 ^ 128 * Link.limbBlock w 5 = linkedE w := by
  let m1 := numChallengesZk p256EcdsaDescriptorALinked + 1
  let runStag := RunGoodZk2Staggered ext5OfFp ext5Basis p256EcdsaDescriptorALinked pub pub2 P 8
    p256LinkedBatchLayout p256LinkedPsiLayout p256LinkedLateLayout
    (fun i => ext5OfFp (B_batch i)) (fun i => ext5OfFp (B_psi i))
    (fun c i => ext5OfFp (B_late c i))
    (fun _ => p256LinkedBatchClaims) (fun _ => p256LinkedPsiClaims)
    (fun _ => p256LinkedLateClaims)
  let runStk := RunGoodZk2Stacked ext5OfFp ext5Basis p256EcdsaDescriptorALinked pub pub2 P 8
    p256LinkedBatchLayout p256LinkedPsiLayout p256LinkedLateLayout
    (fun i => ext5OfFp (B_batch i)) (fun i => ext5OfFp (B_psi i))
    (fun c i => ext5OfFp (B_late c i))
    (fun _ => p256LinkedBatchClaims) (fun _ => p256LinkedPsiClaims)
    (fun _ => p256LinkedLateClaims)
  have hpairs_len : (pairsOf S S).length = S.length * S.length := by
    have haux : ∀ (xs ys : List Ext5), (pairsOf xs ys).length = xs.length * ys.length := by
      intro xs ys
      induction xs with
      | nil => simp [pairsOf]
      | cons _ xs ih =>
        simp only [pairsOf, List.flatMap_cons, List.length_append, List.length_map,
          List.length_cons, Nat.succ_mul] at ih ⊢
        omega
    exact haux S S
  have htuples_len : ∀ k, (tuples S k).length = S.length ^ k := by
    intro k
    induction k with
    | zero => simp [tuples]
    | succ k ih =>
      have hfm : ∀ (xs : List Ext5) (ys : List (List Ext5)),
          (xs.flatMap fun a => ys.map (a :: ·)).length = xs.length * ys.length := by
        intro xs ys
        induction xs with
        | nil => simp
        | cons _ xs ihx =>
          simp only [List.flatMap_cons, List.length_append, List.length_map, List.length_cons,
            Nat.succ_mul, ihx]; omega
      show (S.flatMap fun a => (tuples S k).map (a :: ·)).length = S.length ^ (k + 1)
      rw [hfm S (tuples S k), ih, Nat.pow_succ, Nat.mul_comm]
  have hcount :
      (((tuples S m1).flatMap fun v =>
          S.flatMap fun η =>
            (pairsOf S S).map fun pq => (v, η, pq)).filter fun t =>
          runStk t.1 t.2.1 t.2.2.1 t.2.2.2).length
      ≤ ((tuples S m1).filter runStag).length * S.length ^ 3
        + S.length ^ m1 * ((maxClaims + 2) * S.length * S.length) := by
    rw [filter_flatMap_length]
    have hsplit := sum_map_split_bool (tuples S m1) runStag
      (fun v => ((S.flatMap fun η => (pairsOf S S).map fun pq => (v, η, pq)).filter fun t =>
          runStk t.1 t.2.1 t.2.2.1 t.2.2.2).length)
      (S.length ^ 3) ((maxClaims + 2) * S.length * S.length) ?_ ?_
    · have hlen_t : (tuples S m1).length = S.length ^ m1 := htuples_len m1
      rwa [hlen_t] at hsplit
    · -- Good `v`: at most `|S|^3` triples `(η, ξ, ξ_rem)`.
      intro v _ _
      rw [filter_flatMap_length]
      have hle := sum_map_le_const S
        (fun η => (((pairsOf S S).map fun pq => (v, η, pq)).filter fun t =>
            runStk t.1 t.2.1 t.2.2.1 t.2.2.2).length)
        (S.length * S.length)
        (fun η _ => by
          have h1 := length_filter_le_length (fun t : List Ext5 × Ext5 × Ext5 × Ext5 => runStk t.1 t.2.1 t.2.2.1 t.2.2.2)
            ((pairsOf S S).map fun pq => (v, η, pq))
          simpa [List.length_map, hpairs_len] using h1)
      have hpow : S.length * (S.length * S.length) = S.length ^ 3 := by
        rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_one]; ac_rfl
      omega
    · -- Bad `v` (`runStag v = false`): at most `maxClaims` bad `η`s (`* |S|^2`) + `2 * |S|` bad `(ξ, ξ_rem)` per good `η` (`* |S|`).
      intro v _ hbadV
      rw [filter_flatMap_length]
      cases v with
      | nil =>
        have hzero : ∀ η ∈ S, (((pairsOf S S).map fun pq => ([], η, pq)).filter fun t =>
            runStk t.1 t.2.1 t.2.2.1 t.2.2.2).length = 0 := by
          intro η _
          have : (((pairsOf S S).map fun pq => ([], η, pq)).filter fun t =>
              runStk t.1 t.2.1 t.2.2.1 t.2.2.2) = [] := by
            rw [List.filter_eq_nil_iff]
            intro t ht
            obtain ⟨pq, _, rfl⟩ := List.mem_map.mp ht
            simp [runStk, RunGoodZk2Stacked]
          rw [this]; rfl
        have hsum0 := sum_map_le_const S _ 0 (fun η hη => Nat.le_of_eq (hzero η hη))
        omega
      | cons c u =>
        cases hv : verifyZk ext5OfFp ext5Basis (zInteractive P) p256EcdsaDescriptorALinked pub 8 pub2 ⟨[], c :: u, 0⟩ with
        | error e =>
          have hzero : ∀ η ∈ S, (((pairsOf S S).map fun pq => (c :: u, η, pq)).filter fun t =>
              runStk t.1 t.2.1 t.2.2.1 t.2.2.2).length = 0 := by
            intro η _
            have : (((pairsOf S S).map fun pq => (c :: u, η, pq)).filter fun t =>
                runStk t.1 t.2.1 t.2.2.1 t.2.2.2) = [] := by
              rw [List.filter_eq_nil_iff]
              intro t ht
              obtain ⟨pq, _, rfl⟩ := List.mem_map.mp ht
              simp [runStk, RunGoodZk2Stacked, hv]
            rw [this]; rfl
          have hsum0 := sum_map_le_const S _ 0 (fun η hη => Nat.le_of_eq (hzero η hη))
          omega
        | ok cls =>
          have hmc := hMax c u cls hv
          have hfail :
              ¬ (∀ cl ∈ p256LinkedBatchClaims cls, mle (fun i => ext5OfFp (B_batch i)) (batchPoint p256LinkedBatchLayout cl.table cl.point) = cl.value) ∨
              ¬ (∀ cl ∈ p256LinkedPsiClaims cls, mle (fun i => ext5OfFp (B_psi i)) (batchPoint p256LinkedPsiLayout cl.table cl.point) = cl.value) ∨
              ¬ (∀ cl ∈ p256LinkedLateClaims cls, mle (fun i => ext5OfFp (B_late c i)) (batchPoint p256LinkedLateLayout cl.table cl.point) = cl.value) := by
            simp only [runStag, RunGoodZk2Staggered, hv, Bool.and_eq_false_iff, decide_eq_false_iff_not] at hbadV
            rcases hbadV with (h1 | h2) | h3
            · exact Or.inl h1
            · exact Or.inr (Or.inl h2)
            · exact Or.inr (Or.inr h3)
          let rlcAllEq : Ext5 → Bool := fun η =>
            let pA := claimRlcPair η (fun i => ext5OfFp (B_batch i)) p256LinkedBatchLayout (p256LinkedBatchClaims cls)
            let pB := claimRlcPair η (fun i => ext5OfFp (B_psi i)) p256LinkedPsiLayout (p256LinkedPsiClaims cls)
            let pC := claimRlcPair η (fun i => ext5OfFp (B_late c i)) p256LinkedLateLayout (p256LinkedLateClaims cls)
            decide (pA.1 = pA.2) && decide (pB.1 = pB.2) && decide (pC.1 = pC.2)
          have hbadEta : (S.filter rlcAllEq).length ≤ maxClaims := by
            rcases hfail with hfA | hfB | hfC
            · have hsub := length_filter_le_of_imp rlcAllEq
                (fun η => decide ((claimRlcPair η (fun i => ext5OfFp (B_batch i)) p256LinkedBatchLayout (p256LinkedBatchClaims cls)).1 =
                  (claimRlcPair η (fun i => ext5OfFp (B_batch i)) p256LinkedBatchLayout (p256LinkedBatchClaims cls)).2))
                (fun η h => by simp only [rlcAllEq, Bool.and_eq_true] at h; exact h.1.1) S
              exact Nat.le_trans hsub (Nat.le_trans (rlc_bad_le _ _ _ hfA S hS) hmc.1)
            · have hsub := length_filter_le_of_imp rlcAllEq
                (fun η => decide ((claimRlcPair η (fun i => ext5OfFp (B_psi i)) p256LinkedPsiLayout (p256LinkedPsiClaims cls)).1 =
                  (claimRlcPair η (fun i => ext5OfFp (B_psi i)) p256LinkedPsiLayout (p256LinkedPsiClaims cls)).2))
                (fun η h => by simp only [rlcAllEq, Bool.and_eq_true] at h; exact h.1.2) S
              exact Nat.le_trans hsub (Nat.le_trans (rlc_bad_le _ _ _ hfB S hS) hmc.2.1)
            · have hsub := length_filter_le_of_imp rlcAllEq
                (fun η => decide ((claimRlcPair η (fun i => ext5OfFp (B_late c i)) p256LinkedLateLayout (p256LinkedLateClaims cls)).1 =
                  (claimRlcPair η (fun i => ext5OfFp (B_late c i)) p256LinkedLateLayout (p256LinkedLateClaims cls)).2))
                (fun η h => by simp only [rlcAllEq, Bool.and_eq_true] at h; exact h.2) S
              exact Nat.le_trans hsub (Nat.le_trans (rlc_bad_le _ _ _ hfC S hS) hmc.2.2)
          have hsplitEta := sum_map_split_bool S rlcAllEq
            (fun η => (((pairsOf S S).map fun pq => (c :: u, η, pq)).filter fun t =>
                runStk t.1 t.2.1 t.2.2.1 t.2.2.2).length)
            (S.length * S.length) (2 * S.length) ?_ ?_
          · have hm1 : (S.filter rlcAllEq).length * (S.length * S.length) ≤ maxClaims * (S.length * S.length) :=
              Nat.mul_le_mul_right _ hbadEta
            have hrearr : maxClaims * (S.length * S.length) + S.length * (2 * S.length) = (maxClaims + 2) * S.length * S.length := by
              rw [Nat.add_mul, Nat.add_mul]; ac_rfl
            omega
          · intro η _ _
            have h1 := length_filter_le_length (fun t : List Ext5 × Ext5 × Ext5 × Ext5 => runStk t.1 t.2.1 t.2.2.1 t.2.2.2)
              ((pairsOf S S).map fun pq => (c :: u, η, pq))
            simpa [List.length_map, hpairs_len] using h1
          · intro η _ hneq
            let pA := claimRlcPair η (fun i => ext5OfFp (B_batch i)) p256LinkedBatchLayout (p256LinkedBatchClaims cls)
            let pB := claimRlcPair η (fun i => ext5OfFp (B_psi i)) p256LinkedPsiLayout (p256LinkedPsiClaims cls)
            let pC := claimRlcPair η (fun i => ext5OfFp (B_late c i)) p256LinkedLateLayout (p256LinkedLateClaims cls)
            have hdisj : pA.1 ≠ pA.2 ∨ pB.1 ≠ pB.2 ∨ pC.1 ≠ pC.2 := by
              simp only [rlcAllEq, Bool.and_eq_false_iff, decide_eq_false_iff_not] at hneq
              rcases hneq with (h1 | h2) | h3
              · exact Or.inl h1
              · exact Or.inr (Or.inl h2)
              · exact Or.inr (Or.inr h3)
            have hstk := three_commit_joint_stack_sound pA.1 pA.2 pB.1 pB.2 pC.1 pC.2 hdisj S hS hSpos
            have hstk_nat :
                ((pairsOf S S).filter fun pq =>
                  decide (add (add pA.1 (mul pq.1 pB.1)) (mul pq.2 pC.1) =
                    add (add pA.2 (mul pq.1 pB.2)) (mul pq.2 pC.2))).length ≤ 2 * S.length := by
              rw [Frac.le_def] at hstk
              have hSSpos : 0 < S.length * S.length := Nat.mul_pos hSpos hSpos
              simp only [Frac.ofDiv, hpairs_len, hSSpos, ↓reduceDIte] at hstk
              have hle : ((pairsOf S S).filter fun pq =>
                  decide (add (add pA.1 (mul pq.1 pB.1)) (mul pq.2 pC.1) =
                    add (add pA.2 (mul pq.1 pB.2)) (mul pq.2 pC.2))).length * S.length
                ≤ (2 * S.length) * S.length := by
                have e : 2 * (S.length * S.length) = (2 * S.length) * S.length := by ac_rfl
                omega
              exact Nat.le_of_mul_le_mul_right hle hSpos
            have hmap_f : (((pairsOf S S).map fun pq => (c :: u, η, pq)).filter fun t =>
                runStk t.1 t.2.1 t.2.2.1 t.2.2.2).length
                = ((pairsOf S S).filter fun pq =>
                    decide (add (add pA.1 (mul pq.1 pB.1)) (mul pq.2 pC.1) =
                      add (add pA.2 (mul pq.1 pB.2)) (mul pq.2 pC.2))).length := by
              rw [List.filter_map, List.length_map]
              congr 1
              apply List.filter_congr
              intro pq _
              simp [Function.comp, runStk, RunGoodZk2Stacked, hv, pA, pB, pC]
            rw [hmap_f]
            exact hstk_nat
  have hmany_stag : zkErr p256EcdsaDescriptorALinked 8 * S.length ^ m1
      < ((tuples S m1).filter runStag).length * S.length := by
    have hmul := Nat.mul_le_mul_right S.length hcount
    have hlt := Nat.lt_of_lt_of_le hmany hmul
    have hpow3 : S.length ^ 3 = S.length * S.length * S.length := by
      rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_one]
    have hpos3 : 0 < S.length ^ 3 := Nat.pow_pos hSpos
    generalize zkErr p256EcdsaDescriptorALinked 8 = E at hlt ⊢
    generalize ((tuples S m1).filter runStag).length = N at hlt ⊢
    generalize S.length ^ m1 = Pm at hlt ⊢
    have hL : (E + maxClaims + 2) * Pm * S.length ^ 3
        = (E * Pm) * S.length ^ 3 + Pm * ((maxClaims + 2) * S.length * S.length) * S.length := by
      rw [hpow3, Nat.add_assoc E, Nat.add_mul, Nat.add_mul]
      congr 1
      ac_rfl
    have hR : (N * S.length ^ 3 + Pm * ((maxClaims + 2) * S.length * S.length)) * S.length
        = (N * S.length) * S.length ^ 3 + Pm * ((maxClaims + 2) * S.length * S.length) * S.length := by
      rw [Nat.add_mul]
      congr 1
      ac_rfl
    rw [hL, hR] at hlt
    have hlt' : (E * Pm) * S.length ^ 3 < (N * S.length) * S.length ^ 3 := by omega
    exact Nat.lt_of_mul_lt_mul_right hlt'
  exact joint_p256_linked_end_to_end_sound pub pub2 P B_batch B_psi B_late S hS hmany_stag A M hA hM

end FullComposition

/-! ## 7. Compile-Time IACR Axiom & Vacuity Audit -/

/--
info: [IACR-AUDIT PASS] Dsig.Crypto.JointP256Opening.mle_stackPoly | axioms: [Classical.choice, Quot.sound, propext] | vacuity: clean | prop_hyps: 0 | pred_hyps: [none]
[IACR-AUDIT PASS] Dsig.Crypto.JointP256Opening.innerProd_stack | axioms: [Classical.choice, Quot.sound, propext] | vacuity: clean | prop_hyps: 0 | pred_hyps: [none]
[IACR-AUDIT PASS] Dsig.Crypto.JointP256Opening.stack_batch_bad_le_one | axioms: [Classical.choice, Quot.sound, propext] | vacuity: clean | prop_hyps: 2 | pred_hyps: [none]
[IACR-AUDIT PASS] Dsig.Crypto.JointP256Opening.three_commit_joint_stack_sound | axioms: [Classical.choice, Quot.sound, propext] | vacuity: clean | prop_hyps: 3 | pred_hyps: [none]
[IACR-AUDIT PASS] Dsig.Crypto.JointP256Opening.joint_three_layout_claims_sound | axioms: [Classical.choice, Quot.sound, propext] | vacuity: clean | prop_hyps: 6 | pred_hyps: [Dsig.Piop.Batch.batchPoint, Dsig.Piop.Twist.mle, struct:Dsig.Piop.Batch.Layout]
[IACR-AUDIT PASS] Dsig.Crypto.JointP256Opening.p256EcdsaDescriptorALinked_valid | axioms: [Classical.choice, Quot.sound, propext] | vacuity: clean | prop_hyps: 0 | pred_hyps: [none]
[IACR-AUDIT PASS] Dsig.Crypto.JointP256Opening.p256EcdsaDescriptorALinked_evalChecks_valid | axioms: [Classical.choice, Quot.sound, propext] | vacuity: clean | prop_hyps: 0 | pred_hyps: [none]
[IACR-AUDIT PASS] Dsig.Crypto.JointP256Opening.verifyZk_claims_wf | axioms: [Classical.choice, Quot.sound, propext] | vacuity: clean | prop_hyps: 1 | pred_hyps: [Dsig.Piop.ZkVerifier.verifyZk, struct:Dsig.Piop.ZkVerifier.ZChan]
[IACR-AUDIT PASS] Dsig.Crypto.JointP256Opening.mle_libraBank_kronecker | axioms: [Classical.choice, Quot.sound, propext] | vacuity: clean | prop_hyps: 2 | pred_hyps: [none]
[IACR-AUDIT PASS] Dsig.Crypto.JointP256Opening.p256Linked_threeLayoutBinding | axioms: [Classical.choice, Quot.sound, propext] | vacuity: clean | prop_hyps: 0 | pred_hyps: [none]
[IACR-AUDIT PASS] Dsig.Crypto.JointP256Opening.runGoodZk2Staggered_implies_runGoodZk2 | axioms: [Classical.choice, Quot.sound, propext] | vacuity: clean | prop_hyps: 2 | pred_hyps: [Dsig.Crypto.JointP256Opening.RunGoodZk2Staggered, Dsig.Crypto.JointP256Opening.ThreeLayoutBinding, struct:Dsig.Piop.Batch.Layout]
[IACR-AUDIT PASS] Dsig.Crypto.JointP256Opening.joint_p256_linked_end_to_end_sound | axioms: [Classical.choice, Quot.sound, propext] | vacuity: clean | prop_hyps: 4 | pred_hyps: [Dsig.Crypto.JointP256Opening.RunGoodZk2Staggered, Dsig.Crypto.JointP256Opening.ext5OfFp, Dsig.Emit.P256.Link.aCol, Dsig.Ir.phaseMerge, Dsig.Piop.Twist.tuples, Dsig.Piop.ZkSound.numChallengesZk, Dsig.Piop.ZkSound.zkErr, param:A, param:B_batch, param:B_late, param:B_psi, param:M, param:pub2]
[IACR-AUDIT PASS] Dsig.Crypto.JointP256Opening.p256Linked_layouts_match_schedule | axioms: [Classical.choice, Quot.sound, propext] | vacuity: clean | prop_hyps: 0 | pred_hyps: [none]
[IACR-AUDIT PASS] Dsig.Crypto.JointP256Opening.joint_p256_linked_stacked_sound | axioms: [Classical.choice, Quot.sound, propext] | vacuity: clean | prop_hyps: 6 | pred_hyps: [Dsig.Crypto.JointP256Opening.RunGoodZk2Stacked, Dsig.Crypto.JointP256Opening.ext5OfFp, Dsig.Crypto.JointP256Opening.p256LinkedBatchClaims, Dsig.Crypto.JointP256Opening.p256LinkedLateClaims, Dsig.Crypto.JointP256Opening.p256LinkedPsiClaims, Dsig.Crypto.JointP256Opening.pairsOf, Dsig.Emit.P256.Link.aCol, Dsig.Ir.phaseMerge, Dsig.Piop.Twist.tuples, Dsig.Piop.ZkSound.numChallengesZk, Dsig.Piop.ZkSound.zkErr, Dsig.Piop.ZkVerifier.verifyZk, Dsig.Piop.ZkVerifier.zInteractive, param:A, param:B_batch, param:B_late, param:B_psi, param:M, param:pub2]
[IACR-AUDIT PASS] Dsig.Crypto.JointP256Opening.staggered_hypotheses_consistent | axioms: [propext] | vacuity: clean | prop_hyps: 0 | pred_hyps: [none]
[IACR-AUDIT PASS] Dsig.Crypto.JointP256Opening.p256LinkedJoint_checked | axioms: [propext] | vacuity: clean | prop_hyps: 0 | pred_hyps: [none]
[IACR-AUDIT PASS] Dsig.Crypto.JointP256Opening.p256LinkedJoint_rbr | axioms: [Quot.sound, propext] | vacuity: clean | prop_hyps: 2 | pred_hyps: [Dsig.ConcreteSecurity.Whir.DKT26_Thm5_12_JohnsonLinear_Preprint, Dsig.Crypto.JointP256Opening.StaggeredProofOfWork_RbrTerms_AsAnalysed, struct:Dsig.ConcreteSecurity.Whir.Unmodelled]
[IACR-AUDIT PASS] Dsig.Crypto.JointP256Opening.p256LinkedJoint_qrom128 | axioms: [Quot.sound, propext] | vacuity: clean | prop_hyps: 3 | pred_hyps: [Dsig.ConcreteSecurity.Whir.DKT26_Thm5_12_JohnsonLinear_Preprint, Dsig.Crypto.JointP256Opening.StaggeredProofOfWork_RbrTerms_AsAnalysed, Dsig.Crypto.JointP256Opening.StaggeredQromEnvelope, struct:Dsig.ConcreteSecurity.Whir.Unmodelled]
[IACR-AUDIT PASS] Dsig.Crypto.JointP256Opening.p256LinkedJoint_rom200 | axioms: [Quot.sound, propext] | vacuity: clean | prop_hyps: 3 | pred_hyps: [Dsig.ConcreteSecurity.Whir.DKT26_Thm5_12_JohnsonLinear_Preprint, Dsig.Crypto.JointP256Opening.StaggeredProofOfWork_RbrTerms_AsAnalysed, Dsig.Crypto.JointP256Opening.StaggeredRomEnvelope, struct:Dsig.ConcreteSecurity.Whir.Unmodelled]
[IACR-AUDIT PASS] Dsig.Crypto.JointP256Opening.p256LinkedLegacy_rbr | axioms: [Quot.sound, propext] | vacuity: clean | prop_hyps: 2 | pred_hyps: [Dsig.ConcreteSecurity.Whir.DKT26_Thm5_12_JohnsonLinear_Preprint, Dsig.Crypto.JointP256Opening.StaggeredProofOfWork_RbrTerms_AsAnalysed, struct:Dsig.ConcreteSecurity.Whir.Unmodelled]
[IACR-AUDIT PASS] Dsig.Crypto.JointP256Opening.p256LinkedLegacy_qrom128 | axioms: [Quot.sound, propext] | vacuity: clean | prop_hyps: 3 | pred_hyps: [Dsig.ConcreteSecurity.Whir.DKT26_Thm5_12_JohnsonLinear_Preprint, Dsig.Crypto.JointP256Opening.StaggeredProofOfWork_RbrTerms_AsAnalysed, Dsig.Crypto.JointP256Opening.StaggeredQromEnvelope, struct:Dsig.ConcreteSecurity.Whir.Unmodelled]
[IACR-AUDIT PASS] Dsig.Crypto.JointP256Opening.p256LinkedJoint_rem_and_G_queries_tight | axioms: [propext] | vacuity: clean | prop_hyps: 0 | pred_hyps: [none]
-/
#guard_msgs in
#audit_iacr_theorems [
  mle_stackPoly,
  innerProd_stack,
  stack_batch_bad_le_one,
  three_commit_joint_stack_sound,
  joint_three_layout_claims_sound,
  p256EcdsaDescriptorALinked_valid,
  p256EcdsaDescriptorALinked_evalChecks_valid,
  verifyZk_claims_wf,
  mle_libraBank_kronecker,
  p256Linked_threeLayoutBinding,
  runGoodZk2Staggered_implies_runGoodZk2,
  joint_p256_linked_end_to_end_sound,
  p256Linked_layouts_match_schedule,
  joint_p256_linked_stacked_sound,
  staggered_hypotheses_consistent,
  p256LinkedJoint_checked,
  p256LinkedJoint_rbr,
  p256LinkedJoint_qrom128,
  p256LinkedJoint_rom200,
  p256LinkedLegacy_rbr,
  p256LinkedLegacy_qrom128,
  p256LinkedJoint_rem_and_G_queries_tight
]

end Dsig.Crypto.JointP256Opening
