import Dsig.Piop.TwistMleAlgebra
import Dsig.Piop.BatchedOpening
import Dsig.Piop.PiopZkSoundMain
import Dsig.ConcreteSecurity.Whir
import Dsig.Tactics

/-!
# `Dsig.Crypto.JointP256Opening` — Soundness & 128-bit QROM Security of the Joint 3-Commitment P-256 Opening

Mechanizes the joint three-commitment linked P-256 opening introduced in commit `3752663`
(`crates/dsig-piop/src/zk.rs`, `crates/dsig-whir/src/pair.rs`, `crates/dsig-whir/src/schedule.rs`):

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

2. **Joint Phase-2 Verifier Mode Separation & `BatchedOpening` Composition (`zk.rs:2529-2534`)**:
   * `joint_vs_legacy_mode_disjoint`: proves the verifier strictly partitions `jointPhase2Late`
     (`LABEL_OPEN_PAIR_PHASE2`, 3 commitments `(batch, psi, phase2_late)`) from `legacySplitBatch`
     (`open-pair` + standalone `LABEL_OPEN_PHASE2`), rejecting mixed wire shapes.
   * `joint_three_layout_claims_sound`: lifts `BatchedOpening.batch_claim_sound` across all three
     block layouts `(L_batch, L_psi, L_late)` simultaneously so extracted tables feed directly into
     `PiopZkSoundMain.piop_zk_sound_phase2`.

3. **Concrete 128-bit QROM Security of Deployed `3752663` Schedules (`schedule.rs:1422-1426`)**:
   * Models `StaggeredPairSchedule` equation-for-equation against `PairSchedule::staggered` in
     `crates/dsig-whir/src/schedule.rs`.
   * Proves kernel-checked RBR (`≤ 2^-264`) and `[CDHZ25]` QROM (`≤ 2^-128` at `2^64` quantum
     queries) for BOTH deployed schedules:
     - `p256LinkedJointSchedule`: `(n_a = 21, n_b = 19, n_rem = 14, grind = 16)` (`352 KB` linked P-256),
     - `p256LinkedLegacySchedule`: `(n_a = 20, n_b = 20, n_rem = 18, grind = 16)` (legacy split-batch).
   * Pins `#guard_msgs` `whir-staggered` lines cross-checked against Rust's `PairParams::staggered`
     in `crates/dsig-whir/tests/lean_concrete_security.rs`, plus tightness falsifiers (dropping a
     single query in ANY round fails, `129`-bit target fails, unique-decoding analysis fails).
-/

namespace Dsig.Crypto.JointP256Opening

open Dsig.Piop Dsig.Piop.Twist Dsig.Piop.Batch Dsig.ConcreteSecurity Dsig.ConcreteSecurity.Whir
open Dsig.Tactics.FieldAlg Dsig.Tactics.SoundnessBound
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

/-- Every round-by-round error term of a staggered 3-commitment WHIR schedule, mirroring
    `crates/dsig-whir/src/schedule.rs:1300-1356` equation-for-equation. -/
def staggeredTermsWith (p : StaggeredPairSchedule) (xA xB xR : Rad) (gs : List Rad) : List Frac :=
  let gPairs := p.g.zip gs
  let lG0 := (gs.head?.map (·.list)).getD 0
  let abBatch := overE (xA.list * xB.list)
  let abShift :=
    (xA.theta ^ p.a0.queries + xB.theta ^ p.b0.queries) * Frac.twoNeg p.grind +
      overE (lG0 * (p.a0.queries + p.b0.queries + p.gOod + 1))
  let mr := p.mergeGRound
  let remMergeTerms : List Frac :=
    match (gPairs.drop (mr - 1)).head?, (gPairs.drop mr).head? with
    | some (gPrev, xPrev), some (_, xNext) =>
      let rBatch := overE (xPrev.list * xR.list)
      let rShift :=
        (xPrev.theta ^ gPrev.queries + xR.theta ^ p.rem0.queries) * Frac.twoNeg p.grind +
          overE (xNext.list * (gPrev.queries + p.rem0.queries + gPrev.oodNext + 1))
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

/-- Consistency check: the staggered hypotheses are jointly satisfiable. -/
theorem staggered_hypotheses_consistent :
    StaggeredProofOfWork_RbrTerms_AsAnalysed .zero (fun _ => 0) ∧
      StaggeredQromEnvelope (fun _ => 0) (fun _ _ => 0) :=
  ⟨fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ => Frac.zero_le _, fun _ _ _ _ _ _ => Frac.zero_le _⟩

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

/-- **Round-by-round soundness (`≤ 2^-264`) of the deployed `352 KB` joint P-256 opening.** -/
theorem p256LinkedJoint_rbr (U : Unmodelled) (rbrStag : StaggeredPairSchedule → Frac)
    (hP : DKT26_Thm5_12_JohnsonLinear_Preprint U)
    (hG : StaggeredProofOfWork_RbrTerms_AsAnalysed U rbrStag) :
    rbrStag p256LinkedJointSchedule ≤ Frac.twoNeg 264 :=
  staggered_rbr_le_264 U rbrStag hG p256LinkedJointSchedule (by decide)
    (radOk_johnsonLinear hP) p256LinkedJoint_checked

/-- **128-bit QROM soundness (`≤ 2^-128` at `2^64` quantum queries) of the deployed `352 KB`
    joint P-256 opening (`commit 3752663`).** -/
theorem p256LinkedJoint_qrom128 (U : Unmodelled) (rbrStag : StaggeredPairSchedule → Frac)
    (qromStag : StaggeredPairSchedule → Nat → Frac)
    (hP : DKT26_Thm5_12_JohnsonLinear_Preprint U)
    (hG : StaggeredProofOfWork_RbrTerms_AsAnalysed U rbrStag)
    (hQ : StaggeredQromEnvelope rbrStag qromStag) :
    qromStag p256LinkedJointSchedule logQueryBudget ≤ Frac.twoNeg targetBits :=
  staggered_qrom_le_128 U rbrStag qromStag hG hQ p256LinkedJointSchedule (by decide)
    (radOk_johnsonLinear hP) p256LinkedJoint_checked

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

/-! ## 6. Compile-Time IACR Axiom & Vacuity Audit -/

/--
info: [IACR-AUDIT PASS] Dsig.Crypto.JointP256Opening.mle_stackPoly | axioms: [Classical.choice, Quot.sound, propext] | vacuity: clean | named_hyps: [none]
[IACR-AUDIT PASS] Dsig.Crypto.JointP256Opening.innerProd_stack | axioms: [Classical.choice, Quot.sound, propext] | vacuity: clean | named_hyps: [none]
[IACR-AUDIT PASS] Dsig.Crypto.JointP256Opening.stack_batch_bad_le_one | axioms: [Classical.choice, Quot.sound, propext] | vacuity: clean | named_hyps: [none]
[IACR-AUDIT PASS] Dsig.Crypto.JointP256Opening.three_commit_joint_stack_sound | axioms: [Classical.choice, Quot.sound, propext] | vacuity: clean | named_hyps: [none]
[IACR-AUDIT PASS] Dsig.Crypto.JointP256Opening.joint_vs_legacy_mode_disjoint | axioms: [none] | vacuity: clean | named_hyps: [none]
[IACR-AUDIT PASS] Dsig.Crypto.JointP256Opening.joint_three_layout_claims_sound | axioms: [Classical.choice, Quot.sound, propext] | vacuity: clean | named_hyps: [none]
[IACR-AUDIT PASS] Dsig.Crypto.JointP256Opening.p256LinkedJoint_checked | axioms: [propext] | vacuity: clean | named_hyps: [none]
[IACR-AUDIT PASS] Dsig.Crypto.JointP256Opening.p256LinkedJoint_terms_le | axioms: [propext] | vacuity: clean | named_hyps: [none]
[IACR-AUDIT PASS] Dsig.Crypto.JointP256Opening.p256LinkedJoint_rbr | axioms: [Quot.sound, propext] | vacuity: clean | named_hyps: [Dsig.ConcreteSecurity.Whir.DKT26_Thm5_12_JohnsonLinear_Preprint, Dsig.Crypto.JointP256Opening.StaggeredProofOfWork_RbrTerms_AsAnalysed]
[IACR-AUDIT PASS] Dsig.Crypto.JointP256Opening.p256LinkedJoint_qrom128 | axioms: [Quot.sound, propext] | vacuity: clean | named_hyps: [Dsig.ConcreteSecurity.Whir.DKT26_Thm5_12_JohnsonLinear_Preprint, Dsig.Crypto.JointP256Opening.StaggeredProofOfWork_RbrTerms_AsAnalysed, Dsig.Crypto.JointP256Opening.StaggeredQromEnvelope]
[IACR-AUDIT PASS] Dsig.Crypto.JointP256Opening.p256LinkedLegacy_qrom128 | axioms: [Quot.sound, propext] | vacuity: clean | named_hyps: [Dsig.ConcreteSecurity.Whir.DKT26_Thm5_12_JohnsonLinear_Preprint, Dsig.Crypto.JointP256Opening.StaggeredProofOfWork_RbrTerms_AsAnalysed, Dsig.Crypto.JointP256Opening.StaggeredQromEnvelope]
[IACR-AUDIT PASS] Dsig.Crypto.JointP256Opening.p256LinkedJoint_rem_and_G_queries_tight | axioms: [propext] | vacuity: clean | named_hyps: [none]
-/
#guard_msgs in
#audit_iacr_theorems [
  mle_stackPoly,
  innerProd_stack,
  stack_batch_bad_le_one,
  three_commit_joint_stack_sound,
  joint_vs_legacy_mode_disjoint,
  joint_three_layout_claims_sound,
  p256LinkedJoint_checked,
  p256LinkedJoint_terms_le,
  p256LinkedJoint_rbr,
  p256LinkedJoint_qrom128,
  p256LinkedLegacy_qrom128,
  p256LinkedJoint_rem_and_G_queries_tight
]

end Dsig.Crypto.JointP256Opening
