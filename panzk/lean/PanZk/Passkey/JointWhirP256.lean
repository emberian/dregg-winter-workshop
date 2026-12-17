import Dsig.Piop.TwistMleAlgebra
import Dsig.Piop.BatchedOpening
import Dsig.Piop.PiopZkSoundMain
import Dsig.ConcreteSecurity.Whir
import Dsig.Tactics.StdAxioms

/-!
# Joint 3-Commitment Staggered P-256 WHIR Opening, `EvalCollapse` & 1-Bit Blinding HVZK

Mechanizes the joint 3-commitment staggered WHIR opening for the linked P-256 + `GF(2^128)` MAC
circuit together with the compressed `EvalCollapse` sparse subcube reduction and 1-bit column
blinding HVZK upgrade. The schedule pins of section 3 concern the retired `F_p` linked P-256
opening (its descriptor was deleted in 1a51e1381); the passkey's P-256 half is now
`dsig-sidecar`'s linked proof (`PanZk.Passkey.SidecarPasskeySound`). The rest is general.

1. **Staggered 3-Commitment WHIR Stacking Algebra & Schwartz–Zippel Soundness:**
   * `stackPoly`, `mle_stackPoly_zero`, `mle_stackPoly_one`, `mle_stackPoly`, and
     `mle_stackPoly_two_stage` over `Dsig.Piop.Twist.mle` and any `LawfulCommRing`.
   * `three_commit_staggered_stack_adaptive_sound` and `three_commit_staggered_stack_sound`:
     across any `Nodup` challenge domain `S` (`0 < S.length`) over `[LawfulIntegralDomain F]`, if
     any of the three phase-ordered commitments (`batch` from Phase 1, `psi` from Phase 3,
     `phase2_late` from Phase 2) disagrees with its claimed evaluation, at most `2 * S.length` of
     the `S.length * S.length` merge challenge pairs `(ξ_1, ξ_2) ∈ S × S` satisfy the two-stage
     stacked claim `(valA + ξ_1 * valB) + ξ_2 * valRem = (sigA + ξ_1 * sigB) + ξ_2 * sigRem`.
   * `unweighted_late_merge_allows_forgery`: concrete falsifier proving that omitting `ξ_2` or
     omitting the `b = 1` slice check lets a forged Phase-2 claim cancel Phase-1/Phase-3 errors.

2. **Adaptive 3-Phase Batch Claim Extraction (`JointPhaseLayouts`, `joint_three_phase_claims_sound`):**
   * Formalizes three-phase block layouts `(L_batch, L_late, L_psi)` over `Dsig.Piop.Batch.Layout`
     for commitments bound at three distinct adaptive phases (`B_batch` before MAC challenge `ch`,
     `B_late ch` after `ch` and before `(α, β)`, `B_psi ch α β` after `(α, β)` and before
     sumchecks), proving exact multilinear extraction onto
     `phaseMerge d (cutPhase1 J B_batch) (cutPhase2 J (B_late ch))` with zero adaptive cross-phase
     contamination (`ZkClaimsOk`).

3. **Kernel-Checked Concrete QROM-128 Staggered Schedule Verification (`StaggeredTripleSchedule`,
   `staggeredTripleCheck`):**
   * Verifies variable alignment across both merges (`varsA - r0A.fold = varsB - r0B.fold` and
     `gVarsAfterPre = varsRem - r0Rem.fold`), dimension propagation, `roundCert` on every round,
     per-round RBR `≤ 2^-264`, and `[CDHZ25]` QROM security `≥ 128` bits at `2^64` quantum queries.
   * Kernel `decide` proofs for `p256LinkedJointSchedule_3752663_ok` (`(21, 19, 14, grind=16)`),
     `p256LinkedCompressedSchedule_ok` (`(20, 18, 13, grind=16)` 3-round `G`), and tightness
     refutation `dropped_query_schedule_rejected`.

4. **`EvalCollapse` Sparse-Weight Subcube Soundness & 1-Bit Blinding HVZK:**
   * `sparse_subcube_weight_ignores_neighbors`: proves that a sparse subcube weight table `W`
     supported strictly on active block indices `I ⊆ {0, …, 2^ℓ - 1}` collapses the `2^ℓ`-block
     sum to `I` and is invariant to arbitrary mutations on neighboring blocks `j ∉ I` or out-of-slice
     padding cells.
   * `one_bit_blinding_hvzk_bijection`: proves `mle_oneBitBlindTab` and proves that for every
     nonzero blinding coordinate `ζ ≠ 0` in `[LawfulField F]`, `r ↦ (1 - ζ) w + ζ r` is a
     bijection on `F` with explicit witness-switching inverse `reprogOneBitBlind`.
-/

namespace PanZk.Passkey.JointWhirP256

open Dsig.Piop Dsig.Piop.Twist Dsig.Piop.Batch Dsig.Ir
open Dsig.Piop.ZkVerifier Dsig.Piop.ZkSound
open Dsig.ConcreteSecurity Dsig.ConcreteSecurity.Whir
open CommRingOps LawfulCommRing

set_option autoImplicit false
set_option exponentiation.threshold 512

/-! ## 1. Staggered 3-Commitment WHIR Stacking Algebra & Schwartz–Zippel Soundness -/

section StackingAlgebra

/-- Interleaved stacked oracle `G(b, x) = (1 - b) A(x) + b B(x)` (`pair.rs::stack_pair`):
even indices `2x` hold `A(x)` and odd indices `2x + 1` hold `B(x)`, matching low-bit-first
multilinear folding in `Dsig.Piop.Twist.mle`. -/
def stackPoly {R : Type} (A B : Nat → R) : Nat → R :=
  fun idx => if idx % 2 = 0 then A (idx / 2) else B (idx / 2)

theorem stackPoly_even {R : Type} (A B : Nat → R) (x : Nat) :
    stackPoly A B (2 * x) = A x := by
  unfold stackPoly
  have hm : (2 * x) % 2 = 0 := Nat.mul_mod_right 2 x
  have hd : (2 * x) / 2 = x := Nat.mul_div_right x (by decide : 0 < 2)
  simp [hm, hd]

theorem stackPoly_odd {R : Type} (A B : Nat → R) (x : Nat) :
    stackPoly A B (2 * x + 1) = B x := by
  unfold stackPoly
  have hm : (2 * x + 1) % 2 = 1 := by omega
  have hd : (2 * x + 1) / 2 = x := by omega
  simp [hm, hd]

private theorem affine_blend {R : Type} [LawfulCommRing R] (a b r : R) :
    add a (mul r (sub b a)) = add (mul (sub one r) a) (mul r b) := by
  rw [sub_mul, one_mul, mul_sub, sub_eq_add_neg a (mul r a),
      sub_eq_add_neg (mul r b) (mul r a), add_assoc a (neg (mul r a)) (mul r b),
      add_comm (neg (mul r a)) (mul r b)]

/-- Folding the selector bit `b` of `stackPoly A B` gives `j ↦ (1 - b) A(j) + b B(j)`. -/
theorem foldLow_stackPoly {R : Type} [LawfulCommRing R] (A B : Nat → R) (b : R) :
    foldLow (stackPoly A B) b = fun j => add (mul (sub one b) (A j)) (mul b (B j)) := by
  funext j
  unfold foldLow
  rw [stackPoly_even, stackPoly_odd, affine_blend]

/-- **Slice preservation at `b = 0`.** Evaluating `stackPoly A B` at `0 :: xs` recovers `mle A xs`. -/
theorem mle_stackPoly_zero {R : Type} [LawfulCommRing R] (A B : Nat → R) (xs : List R) :
    mle (stackPoly A B) (zero :: xs) = mle A xs := by
  have hf : foldLow (stackPoly A B) zero = A := by
    funext j
    unfold foldLow
    rw [stackPoly_even, stackPoly_odd, LawfulCommRing.zero_mul, add_zero]
  show foldAll (foldLow (stackPoly A B) zero) xs 0 = foldAll A xs 0
  rw [hf]

/-- **Slice preservation at `b = 1`.** Evaluating `stackPoly A B` at `1 :: xs` recovers `mle B xs`. -/
theorem mle_stackPoly_one {R : Type} [LawfulCommRing R] (A B : Nat → R) (xs : List R) :
    mle (stackPoly A B) (one :: xs) = mle B xs := by
  have hf : foldLow (stackPoly A B) one = B := by
    funext j
    unfold foldLow
    rw [stackPoly_even, stackPoly_odd, one_mul, add_sub_cancel_left]
  show foldAll (foldLow (stackPoly A B) one) xs 0 = foldAll B xs 0
  rw [hf]

/-- **Multilinear stacking identity:** `mle (stackPoly A B) (b :: xs) = (1 - b) mle A xs + b mle B xs`. -/
theorem mle_stackPoly {R : Type} [LawfulCommRing R] (A B : Nat → R) (b : R) (xs : List R) :
    mle (stackPoly A B) (b :: xs) = add (mul (sub one b) (mle A xs)) (mul b (mle B xs)) := by
  show mle (foldLow (stackPoly A B) b) xs = _
  rw [foldLow_stackPoly, mle_add, mle_scale, mle_scale]

/-- **Two-stage staggered stacking identity:** folding `G_1 = stackPoly A B` along `(b_1 :: xs_1)`
and then stacking the Phase-2 remainder `Rem` into `G_2 = stackPoly (foldAll G_1 (b_1 :: xs_1)) Rem`
evaluates at `(b_2 :: xs_2)` to `(1 - b_2)((1 - b_1) A~(xs_1 ++ xs_2) + b_1 B~(xs_1 ++ xs_2)) + b_2 Rem~(xs_2)`. -/
theorem mle_stackPoly_two_stage {R : Type} [LawfulCommRing R]
    (A B Rem : Nat → R) (b1 b2 : R) (xs1 xs2 : List R) :
    mle (stackPoly (foldAll (stackPoly A B) (b1 :: xs1)) Rem) (b2 :: xs2) =
      add (mul (sub one b2) (add (mul (sub one b1) (mle A (xs1 ++ xs2))) (mul b1 (mle B (xs1 ++ xs2)))))
          (mul b2 (mle Rem xs2)) := by
  rw [mle_stackPoly]
  have hmid : mle (foldAll (stackPoly A B) (b1 :: xs1)) xs2 =
      mle (stackPoly A B) ((b1 :: xs1) ++ xs2) := by
    unfold mle
    rw [foldAll_append]
  rw [hmid, List.cons_append, mle_stackPoly]

end StackingAlgebra

section StackingSoundness

/-- Cartesian product `S × S` of merge challenge pairs `(ξ_1, ξ_2)`. -/
def challengePairs {α : Type} (S : List α) : List (α × α) :=
  S.flatMap fun xi1 => S.map fun xi2 => (xi1, xi2)

theorem length_challengePairs {α : Type} (S : List α) :
    (challengePairs S).length = S.length * S.length := by
  unfold challengePairs
  let rec go : ∀ L : List α, (L.flatMap fun xi1 => S.map fun xi2 => (xi1, xi2)).length = L.length * S.length
    | [] => by simp
    | _ :: L => by
      rw [List.flatMap_cons, List.length_append, List.length_map, go L, List.length_cons,
          Nat.succ_mul, Nat.add_comm]
  exact go S

private theorem filter_nodup_le_one {α : Type} (S : List α) (hS : S.Nodup) (P : α → Bool)
    (huniq : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → P x = true → P y = true → False) :
    (S.filter P).length ≤ 1 := by
  generalize hm : S.filter P = m
  have hnd : m.Nodup := hm ▸ hS.filter P
  have hmem : ∀ z ∈ m, z ∈ S ∧ P z = true := fun z hz => List.mem_filter.mp (hm ▸ hz)
  match m, hnd, hmem with
  | [], _, _ => simp
  | [_], _, _ => simp
  | x :: y :: _, hnd, hmem =>
    exfalso
    simp only [List.nodup_cons, List.mem_cons, not_or] at hnd
    have hx := hmem x (by simp)
    have hy := hmem y (by simp)
    exact huniq x hx.1 y hy.1 hnd.1.1 hx.2 hy.2

private theorem sub_linear_pair {R : Type} [LawfulCommRing R] (a1 a2 b1 b2 x : R) :
    sub (add a1 (mul x b1)) (add a2 (mul x b2)) = add (sub a1 a2) (mul x (sub b1 b2)) := by
  rw [← add_sub_sub_comm, ← mul_sub]

/-- **Single-merge Schwartz–Zippel bound:** if `valA ≠ sigA ∨ valB ≠ sigB` over an integral domain,
at most `1` challenge `ξ ∈ S` (`S.Nodup`) satisfies `valA + ξ * valB = sigA + ξ * sigB`. -/
theorem single_merge_bad_le_one {F : Type} [LawfulIntegralDomain F] [DecidableEq F]
    (S : List F) (hS : S.Nodup) (valA sigA valB sigB : F)
    (hbad : valA ≠ sigA ∨ valB ≠ sigB) :
    (S.filter fun xi => decide (add valA (mul xi valB) = add sigA (mul xi sigB))).length ≤ 1 := by
  apply filter_nodup_le_one S hS
  intro x _ y _ hxy hx hy
  simp only [decide_eq_true_eq] at hx hy
  have hx0 : add (sub valA sigA) (mul x (sub valB sigB)) = zero := by
    rw [← sub_linear_pair, hx, LawfulCommRing.sub_self]
  have hy0 : add (sub valA sigA) (mul y (sub valB sigB)) = zero := by
    rw [← sub_linear_pair, hy, LawfulCommRing.sub_self]
  have hdiff : mul (sub x y) (sub valB sigB) = zero := by
    have hsub : sub (add (sub valA sigA) (mul x (sub valB sigB)))
                    (add (sub valA sigA) (mul y (sub valB sigB))) = zero := by
      rw [hx0, hy0, LawfulCommRing.sub_self]
    rw [← add_sub_sub_comm, LawfulCommRing.sub_self, zero_add, ← sub_mul] at hsub
    exact hsub
  have hxny : sub x y ≠ zero := fun hz => hxy (eq_of_sub_eq_zero hz)
  have hdB : sub valB sigB = zero :=
    (LawfulIntegralDomain.mul_eq_zero _ _ hdiff).elim (fun h => absurd h hxny) id
  have hdA : sub valA sigA = zero := by
    rw [hdB, LawfulCommRing.mul_zero, add_zero] at hx0
    exact hx0
  rcases hbad with hA | hB
  · exact hA (eq_of_sub_eq_zero hdA)
  · exact hB (eq_of_sub_eq_zero hdB)

/-- **Adaptive two-stage 3-commitment staggered stacking soundness.**
Even when the second-stage claim pair `(valRem ξ_1, sigRem ξ_1)` is chosen adaptively after seeing
the first merge challenge `ξ_1` (`pair.rs:590`), if either Stage 1 has an error
(`valA ≠ sigA ∨ valB ≠ sigB`) or Stage 2 has an error whenever Stage 1 agrees, at most
`2 * S.length` pairs `(ξ_1, ξ_2) ∈ S × S` satisfy the stacked equation. -/
theorem three_commit_staggered_stack_adaptive_sound {F : Type} [LawfulIntegralDomain F] [DecidableEq F]
    (S : List F) (hS : S.Nodup)
    (valA sigA valB sigB : F) (valRem sigRem : F → F)
    (hbad : (valA ≠ sigA ∨ valB ≠ sigB) ∨
      (∀ xi1 ∈ S, add valA (mul xi1 valB) = add sigA (mul xi1 sigB) → valRem xi1 ≠ sigRem xi1)) :
    ((challengePairs S).filter fun p =>
      decide (add (add valA (mul p.1 valB)) (mul p.2 (valRem p.1)) =
        add (add sigA (mul p.1 sigB)) (mul p.2 (sigRem p.1)))).length ≤ 2 * S.length := by
  unfold challengePairs
  by_cases hAB : valA ≠ sigA ∨ valB ≠ sigB
  · have hrow : ∀ L : List F,
        ((L.flatMap fun xi1 => S.map fun xi2 => (xi1, xi2)).filter fun p =>
          decide (add (add valA (mul p.1 valB)) (mul p.2 (valRem p.1)) =
            add (add sigA (mul p.1 sigB)) (mul p.2 (sigRem p.1)))).length ≤
        (L.filter fun xi1 => decide (add valA (mul xi1 valB) = add sigA (mul xi1 sigB))).length * S.length +
          L.length := by
      intro L
      induction L with
      | nil => simp
      | cons xi1 L ih =>
        rw [List.flatMap_cons, List.filter_append, List.length_append, List.filter_map,
            List.length_map, List.filter_cons, List.length_cons]
        by_cases h1 : add valA (mul xi1 valB) = add sigA (mul xi1 sigB)
        · simp only [decide_eq_true h1, ↓reduceIte, List.length_cons, Nat.succ_mul]
          have hle := List.length_filter_le (fun xi2 =>
            decide (add (add valA (mul xi1 valB)) (mul xi2 (valRem xi1)) =
              add (add sigA (mul xi1 sigB)) (mul xi2 (sigRem xi1)))) S
          exact Nat.le_trans (Nat.add_le_add hle ih) (by omega)
        · simp only [decide_eq_false h1, Bool.false_eq_true, ↓reduceIte]
          have hle : (S.filter ((fun p : F × F =>
              decide (add (add valA (mul p.1 valB)) (mul p.2 (valRem p.1)) =
                add (add sigA (mul p.1 sigB)) (mul p.2 (sigRem p.1)))) ∘ fun xi2 => (xi1, xi2))).length ≤ 1 :=
            single_merge_bad_le_one S hS (add valA (mul xi1 valB)) (add sigA (mul xi1 sigB))
              (valRem xi1) (sigRem xi1) (Or.inl h1)
          exact Nat.le_trans (Nat.add_le_add hle ih) (by omega)
    have h1 := single_merge_bad_le_one S hS valA sigA valB sigB hAB
    have htot := hrow S
    have hmul : (S.filter fun xi1 => decide (add valA (mul xi1 valB) = add sigA (mul xi1 sigB))).length * S.length ≤
        1 * S.length := Nat.mul_le_mul_right S.length h1
    omega
  · have hRem : ∀ xi1 ∈ S, add valA (mul xi1 valB) = add sigA (mul xi1 sigB) → valRem xi1 ≠ sigRem xi1 :=
      hbad.resolve_left hAB
    have hrow2 : ∀ L : List F, (∀ x ∈ L, x ∈ S) →
        ((L.flatMap fun xi1 => S.map fun xi2 => (xi1, xi2)).filter fun p =>
          decide (add (add valA (mul p.1 valB)) (mul p.2 (valRem p.1)) =
            add (add sigA (mul p.1 sigB)) (mul p.2 (sigRem p.1)))).length ≤ L.length := by
      intro L hsub
      induction L with
      | nil => simp
      | cons xi1 L ih =>
        rw [List.flatMap_cons, List.filter_append, List.length_append, List.filter_map,
            List.length_map, List.length_cons]
        have hxiS : xi1 ∈ S := hsub xi1 List.mem_cons_self
        have hdisj : add valA (mul xi1 valB) ≠ add sigA (mul xi1 sigB) ∨ valRem xi1 ≠ sigRem xi1 := by
          by_cases heq : add valA (mul xi1 valB) = add sigA (mul xi1 sigB)
          · exact Or.inr (hRem xi1 hxiS heq)
          · exact Or.inl heq
        have hle : (S.filter ((fun p : F × F =>
            decide (add (add valA (mul p.1 valB)) (mul p.2 (valRem p.1)) =
              add (add sigA (mul p.1 sigB)) (mul p.2 (sigRem p.1)))) ∘ fun xi2 => (xi1, xi2))).length ≤ 1 :=
          single_merge_bad_le_one S hS (add valA (mul xi1 valB)) (add sigA (mul xi1 sigB))
            (valRem xi1) (sigRem xi1) hdisj
        have hrest := ih (fun x hx => hsub x (List.mem_cons_of_mem _ hx))
        omega
    have hle := hrow2 S (fun _ hx => hx)
    omega

/-- **Staggered 3-commitment WHIR stacking soundness (`three_commit_staggered_stack_sound`).**
Across any `Nodup` challenge domain `S : List F` (`0 < S.length`) over `[LawfulIntegralDomain F]`,
if ANY of the three phase-ordered commitments (`batch` from Phase 1, `psi` from Phase 3,
`phase2_late` from Phase 2) disagrees with its claimed evaluation
(`valA ≠ sigA ∨ valB ≠ sigB ∨ valRem ≠ sigRem`), at most `2 * S.length` of the
`S.length * S.length` merge challenge pairs `(ξ_1, ξ_2) ∈ S × S` satisfy the two-stage stacked
claim `(valA + ξ_1 * valB) + ξ_2 * valRem = (sigA + ξ_1 * sigB) + ξ_2 * sigRem` (accepting fraction
`≤ 2 / |S|`). -/
theorem three_commit_staggered_stack_sound {F : Type} [LawfulIntegralDomain F] [DecidableEq F]
    (S : List F) (hS : S.Nodup) (hSpos : 0 < S.length)
    (valA sigA valB sigB valRem sigRem : F)
    (hbad : valA ≠ sigA ∨ valB ≠ sigB ∨ valRem ≠ sigRem) :
    (challengePairs S).length = S.length * S.length ∧
    ((challengePairs S).filter fun p =>
      decide (add (add valA (mul p.1 valB)) (mul p.2 valRem) =
        add (add sigA (mul p.1 sigB)) (mul p.2 sigRem))).length ≤ 2 * S.length ∧
    Frac.ofDiv
      ((challengePairs S).filter fun p =>
        decide (add (add valA (mul p.1 valB)) (mul p.2 valRem) =
          add (add sigA (mul p.1 sigB)) (mul p.2 sigRem))).length
      (challengePairs S).length ≤ ⟨2, S.length, hSpos⟩ := by
  have htot := length_challengePairs S
  have hadapt : (valA ≠ sigA ∨ valB ≠ sigB) ∨
      (∀ xi1 ∈ S, add valA (mul xi1 valB) = add sigA (mul xi1 sigB) → valRem ≠ sigRem) := by
    rcases hbad with hA | hB | hR
    · exact Or.inl (Or.inl hA)
    · exact Or.inl (Or.inr hB)
    · exact Or.inr (fun _ _ _ => hR)
  have hcnt := three_commit_staggered_stack_adaptive_sound S hS valA sigA valB sigB
    (fun _ => valRem) (fun _ => sigRem) hadapt
  refine ⟨htot, hcnt, ?_⟩
  have hpos2 : 0 < (challengePairs S).length := htot ▸ Nat.mul_pos hSpos hSpos
  unfold Frac.ofDiv
  rw [dite_eq_left hpos2, Frac.le_def]
  dsimp only
  rw [htot]
  have hmul : ((challengePairs S).filter fun p =>
        decide (add (add valA (mul p.1 valB)) (mul p.2 valRem) =
          add (add sigA (mul p.1 sigB)) (mul p.2 sigRem))).length * S.length ≤
      (2 * S.length) * S.length := Nat.mul_le_mul_right S.length hcnt
  simpa [Nat.mul_assoc] using hmul

/-- **Concrete falsifier (`unweighted_late_merge_allows_forgery`):**
1. *(Omitting `ξ_2`)*: if the Phase-2 commitment is merged without a fresh random weight `ξ_2`,
   a forged Phase-2 claim `sigRemForged` cancels arbitrary Phase-1/Phase-3 claim errors
   (`mle fA xs ≠ sigA`) identically for every `ξ_1`.
2. *(Omitting the `b = 1` slice check)*: if the verifier omits the `b = 1` shift opening against
   the Phase-2 commitment, a forged stacked half `fRemForged` preserves the entire `b = 0` slice
   while forcing `(mle G_2 (0 :: xs)) + ξ_2 * (mle G_2 (1 :: xs)) = sigA + ξ_1 * sigB` for every
   `ξ_2 ≠ 0` even when `mle fA xs ≠ sigA`. -/
theorem unweighted_late_merge_allows_forgery {F : Type} [LawfulField F]
    (fA fB : Nat → F) (xs : List F) (sigA sigB xi1 xi2 valRem : F)
    (hneA : mle fA xs ≠ sigA) (hxi2 : xi2 ≠ zero) :
    (let sigRemForged := add valRem
        (sub (add (mle fA xs) (mul xi1 (mle fB xs))) (add sigA (mul xi1 sigB)))
     mle fA xs ≠ sigA ∧
     add (add (mle fA xs) (mul xi1 (mle fB xs))) valRem =
       add (add sigA (mul xi1 sigB)) sigRemForged) ∧
    (let fRemForged : Nat → F := fun _ =>
        mul (LawfulField.inv xi2)
          (sub (add sigA (mul xi1 sigB)) (add (mle fA xs) (mul xi1 (mle fB xs))))
     let G2 := stackPoly (fun i => add (fA i) (mul xi1 (fB i))) fRemForged
     mle fA xs ≠ sigA ∧
     mle G2 (zero :: xs) = add (mle fA xs) (mul xi1 (mle fB xs)) ∧
     add (mle G2 (zero :: xs)) (mul xi2 (mle G2 (one :: xs))) = add sigA (mul xi1 sigB)) := by
  refine ⟨⟨hneA, ?_⟩, ?_⟩
  · change add (add (mle fA xs) (mul xi1 (mle fB xs))) valRem =
      add (add sigA (mul xi1 sigB))
        (add valRem (sub (add (mle fA xs) (mul xi1 (mle fB xs))) (add sigA (mul xi1 sigB))))
    rw [← add_assoc (add sigA (mul xi1 sigB)) valRem,
        add_comm (add sigA (mul xi1 sigB)) valRem,
        add_assoc valRem (add sigA (mul xi1 sigB)),
        add_sub_cancel_left,
        add_comm valRem]
  · have h0 : mle (stackPoly (fun i => add (fA i) (mul xi1 (fB i)))
        (fun _ => mul (LawfulField.inv xi2)
          (sub (add sigA (mul xi1 sigB)) (add (mle fA xs) (mul xi1 (mle fB xs)))))) (zero :: xs) =
        add (mle fA xs) (mul xi1 (mle fB xs)) := by
      rw [mle_stackPoly_zero, mle_add, mle_scale]
    have h1 : mle (stackPoly (fun i => add (fA i) (mul xi1 (fB i)))
        (fun _ => mul (LawfulField.inv xi2)
          (sub (add sigA (mul xi1 sigB)) (add (mle fA xs) (mul xi1 (mle fB xs)))))) (one :: xs) =
        mul (LawfulField.inv xi2)
          (sub (add sigA (mul xi1 sigB)) (add (mle fA xs) (mul xi1 (mle fB xs)))) := by
      rw [mle_stackPoly_one, mle_const]
    refine ⟨hneA, h0, ?_⟩
    rw [h0, h1, ← mul_assoc xi2 (LawfulField.inv xi2), LawfulField.mul_inv_cancel xi2 hxi2,
        one_mul, add_sub_cancel_left]

end StackingSoundness

/-! ## 2. Adaptive 3-Phase Batch Claim Extraction (`JointPhaseLayouts`, `joint_three_phase_claims_sound`) -/

section AdaptiveThreePhaseExtraction

/-- Block layouts `(L_batch, L_late, L_psi)` for the three commitments bound across the three
adaptive phases of hiding-mode two-phase PIOP (`zk.rs`):
- `L_batch`: Phase-1 committed columns and the Libra mask bank (bound before `ch`),
- `L_late`: Phase-2 committed columns (bound after `ch` and before `(α, β)`),
- `L_psi`: Phase-3 blinded inverse limb columns (bound after `(α, β)` and before sumchecks). -/
structure JointPhaseLayouts (d : CanonicalDescriptor) where
  L_batch : Dsig.Piop.Batch.Layout
  L_late : Dsig.Piop.Batch.Layout
  L_psi : Dsig.Piop.Batch.Layout
  batchColBlock : String → String → Nat
  lateColBlock : String → String → Nat
  libraBlock : Nat → Nat → Nat
  psiBlock : Nat → Nat → Nat
  hBatchWidth : ∀ (ti : Nat) (nm : String),
    (d.tables.getD ti ⟨"", 0, []⟩).columns.contains (.committed nm) = true →
    isSecondPhase d (d.tables.getD ti ⟨"", 0, []⟩).name nm = false →
    L_batch.width (batchColBlock (d.tables.getD ti ⟨"", 0, []⟩).name nm) =
      (d.tables.getD ti ⟨"", 0, []⟩).logRows + 2
  hLateWidth : ∀ (ti : Nat) (nm : String),
    (d.tables.getD ti ⟨"", 0, []⟩).columns.contains (.committed nm) = true →
    isSecondPhase d (d.tables.getD ti ⟨"", 0, []⟩).name nm = true →
    L_late.width (lateColBlock (d.tables.getD ti ⟨"", 0, []⟩).name nm) =
      (d.tables.getD ti ⟨"", 0, []⟩).logRows + 2
  hLibraWidth : ∀ slot limb : Nat, limb < 5 → L_batch.width (libraBlock slot limb) = 4

/-- Cut Phase-1 committed columns from `B_batch` (fixed before `ch`). -/
def cutPhase1 {d : CanonicalDescriptor} (J : JointPhaseLayouts d) (B_batch : Nat → Fp61) :
    TableAssignment :=
  fun tn cn j => Dsig.Piop.Batch.cut J.L_batch B_batch (J.batchColBlock tn cn) j

/-- Cut Phase-2 committed columns from `B_late` (fixed after `ch` and before `(α, β)`). -/
def cutPhase2 {d : CanonicalDescriptor} (J : JointPhaseLayouts d) (B_late : Nat → Fp61) :
    TableAssignment :=
  fun tn cn j => Dsig.Piop.Batch.cut J.L_late B_late (J.lateColBlock tn cn) j

/-- Cut Libra mask bank cells `(slot, limb, u)` from `B_batch` (fixed before `ch`). -/
def cutLibra {d : CanonicalDescriptor} (J : JointPhaseLayouts d) (B_batch : Nat → Fp61) :
    Nat → Nat → Nat → Fp61 :=
  fun slot limb u => Dsig.Piop.Batch.cut J.L_batch B_batch (J.libraBlock slot limb) u

/-- Cut blinded inverse cells `(group, limb, j)` from `B_psi` (fixed after `(ch, α, β)`). -/
def cutPsi {d : CanonicalDescriptor} (J : JointPhaseLayouts d) (B_psi : Nat → Fp61) :
    Nat → Nat → Nat → Fp61 :=
  fun grp limb j => Dsig.Piop.Batch.cut J.L_psi B_psi (J.psiBlock grp limb) j

theorem length_powerPoint {F : Type} [LawfulField F] : ∀ (ell : Nat) (y : F),
    (powerPoint y ell).length = ell
  | 0, _ => rfl
  | ell + 1, y => by simp [powerPoint, length_powerPoint ell]

/-- Well-formedness and batched opening acceptance of `cls : ZClaims F` across the three
phase-separated commitments `(B_batch, B_late ch, B_psi ch α β)`. -/
structure ThreePhaseBatchClaimsHold {F : Type} [LawfulField F] [DecidableEq F]
    (ι : Fp61 → F) (limb : Nat → F) (d : CanonicalDescriptor) (J : JointPhaseLayouts d)
    (B_batch B_late_ch B_psi_cab : Nat → Fp61) (cls : ZClaims F) : Prop where
  colWellTyped : ∀ cl ∈ cls.cols,
    ∃ nm : String,
      (d.tables.getD cl.table ⟨"", 0, []⟩).columns[cl.column]? = some (.committed nm) ∧
      cl.point.length = (d.tables.getD cl.table ⟨"", 0, []⟩).logRows + 2 ∧
      (if isSecondPhase d (d.tables.getD cl.table ⟨"", 0, []⟩).name nm then
        mle (fun i => ι (B_late_ch i))
          (batchPoint J.L_late (J.lateColBlock (d.tables.getD cl.table ⟨"", 0, []⟩).name nm) cl.point) = cl.value
      else
        mle (fun i => ι (B_batch i))
          (batchPoint J.L_batch (J.batchColBlock (d.tables.getD cl.table ⟨"", 0, []⟩).name nm) cl.point) = cl.value)
  libraWellTyped : ∀ cl ∈ cls.libra,
    cl.ell ≤ 4 ∧
    cl.value = Dsig.Piop.ZkVerifier.sumF ((List.range 5).map fun l =>
      mul (limb l) (mle (fun i => ι (B_batch i))
        (batchPoint J.L_batch (J.libraBlock cl.slot l)
          (powerPoint cl.r cl.ell ++ List.replicate (4 - cl.ell) zero))))
  psiWellTyped : ∀ cl ∈ cls.psi,
    cl.point.length = J.L_psi.width (J.psiBlock cl.group cl.limb) ∧
    mle (fun i => ι (B_psi_cab i))
      (batchPoint J.L_psi (J.psiBlock cl.group cl.limb) cl.point) = cl.value

/-- **Adaptive 3-phase batch claim extraction (`joint_three_phase_claims_sound`).**
For commitments fixed at three distinct adaptive phases (`B_batch` before `ch`; `B_late ch` after
`ch` and before `(α, β)`; `B_psi ch α β` after `(α, β)` and before sumchecks):
1. Phase-1 columns of `phaseMerge d (cutPhase1 J B_batch) (cutPhase2 J (B_late ch))` equal
   `cutPhase1 J B_batch` identically for every `ch`, preventing adaptive Phase-2/Phase-3
   contamination of the Phase-1 witness;
2. Phase-2 columns equal `cutPhase2 J (B_late ch)`, independent of `(α, β)` and `B_psi`;
3. Valid multilinear batched claims on `(B_batch, B_late ch, B_psi ch α β)` satisfy
   `ZkClaimsOk` on `(phaseMerge d (cutPhase1 J B_batch) (cutPhase2 J (B_late ch)),
   cutLibra J B_batch, cutPsi J (B_psi ch α β))`, feeding directly into `piop_zk_sound_phase2`. -/
theorem joint_three_phase_claims_sound {F Ch : Type} [LawfulField F] [DecidableEq F]
    (ι : Fp61 → F) (limb : Nat → F) (d : CanonicalDescriptor) (J : JointPhaseLayouts d)
    (pub : TableAssignment) (pub2 : Ch → TableAssignment)
    (B_batch : Nat → Fp61)
    (B_late : Ch → Nat → Fp61)
    (B_psi : Ch → F → F → Nat → Fp61)
    (ch : Ch) (alpha beta : F) (cls : ZClaims F)
    (hclaims : ThreePhaseBatchClaimsHold ι limb d J B_batch (B_late ch) (B_psi ch alpha beta) cls) :
    (∀ tn cn, isSecondPhase d tn cn = false →
      phaseMerge d (cutPhase1 J B_batch) (cutPhase2 J (B_late ch)) tn cn = cutPhase1 J B_batch tn cn) ∧
    (∀ tn cn, isSecondPhase d tn cn = true →
      phaseMerge d (cutPhase1 J B_batch) (cutPhase2 J (B_late ch)) tn cn = cutPhase2 J (B_late ch) tn cn) ∧
    ZkClaimsOk ι limb d (phaseMerge d pub (pub2 ch))
      (phaseMerge d (cutPhase1 J B_batch) (cutPhase2 J (B_late ch)))
      (cutLibra J B_batch) (cutPsi J (B_psi ch alpha beta)) cls := by
  refine ⟨fun tn cn h1 => phaseMerge_first d _ _ h1,
          fun tn cn h2 => phaseMerge_second d _ _ h2, ?_⟩
  refine ⟨?_, ?_, ?_⟩
  · intro cl hcl
    obtain ⟨nm, hcol, hlen, heval⟩ := hclaims.colWellTyped cl hcl
    let t := d.tables.getD cl.table ⟨"", 0, []⟩
    have hmem : t.columns.contains (.committed nm) = true :=
      List.contains_iff_mem.mpr (List.mem_of_getElem? hcol)
    unfold hatTab
    dsimp only
    have hcol' : (d.tables.getD cl.table ⟨"", 0, []⟩).columns[cl.column]? = some (.committed nm) := hcol
    rw [hcol']
    cases hsp : isSecondPhase d (d.tables.getD cl.table ⟨"", 0, []⟩).name nm
    · rw [hsp] at heval
      simp only [Bool.false_eq_true, ↓reduceIte] at heval
      have hw : cl.point.length = J.L_batch.width (J.batchColBlock (d.tables.getD cl.table ⟨"", 0, []⟩).name nm) :=
        hlen.trans (J.hBatchWidth cl.table nm hmem hsp).symm
      rw [← heval, mle_batchPoint J.L_batch (fun i => ι (B_batch i)) _ cl.point hw]
      congr 1
      funext j
      dsimp only
      rw [phaseMerge_first d _ _ hsp]
      rfl
    · rw [hsp] at heval
      simp only [↓reduceIte] at heval
      have hw : cl.point.length = J.L_late.width (J.lateColBlock (d.tables.getD cl.table ⟨"", 0, []⟩).name nm) :=
        hlen.trans (J.hLateWidth cl.table nm hmem hsp).symm
      rw [← heval, mle_batchPoint J.L_late (fun i => ι (B_late ch i)) _ cl.point hw]
      congr 1
      funext j
      dsimp only
      rw [phaseMerge_second d _ _ hsp]
      rfl
  · intro cl hcl
    obtain ⟨hell, hval⟩ := hclaims.libraWellTyped cl hcl
    rw [hval]
    unfold libraEval
    congr 1
    apply List.map_congr_left
    intro l hl
    have hlt : l < 5 := List.mem_range.mp hl
    let pt := powerPoint cl.r cl.ell ++ List.replicate (4 - cl.ell) (zero : F)
    have hptLen : pt.length = J.L_batch.width (J.libraBlock cl.slot l) := by
      rw [J.hLibraWidth cl.slot l hlt]
      simp [pt, length_powerPoint]
      omega
    congr 1
    exact mle_batchPoint J.L_batch (fun i => ι (B_batch i)) (J.libraBlock cl.slot l) pt hptLen
  · intro cl hcl
    obtain ⟨hw, hval⟩ := hclaims.psiWellTyped cl hcl
    rw [← hval, mle_batchPoint J.L_psi (fun i => ι (B_psi ch alpha beta i))
      (J.psiBlock cl.group cl.limb) cl.point hw]
    rfl

end AdaptiveThreePhaseExtraction

/-! ## 3. Kernel-Checked Concrete QROM-128 Staggered Schedule Verification -/

section StaggeredSchedule

/-- Staggered 3-commitment WHIR schedule (`PairSchedule::staggered` with commitments `A`, `B`,
and `Rem` merged into shared oracle `G` at `mergeGRound`). -/
structure StaggeredTripleSchedule where
  regime : Regime
  na : Nat
  nb : Nat
  nrem : Nat
  zk : Bool
  oodA : Nat
  oodB : Nat
  oodRem : Nat
  r0A : Round
  r0B : Round
  r0Rem : Round
  mergeGRound : Nat
  gOod : Nat
  g : List Round
  grind : Nat
  deriving DecidableEq, Repr

/-- Padded variable count of commitment `A`. -/
def StaggeredTripleSchedule.varsA (p : StaggeredTripleSchedule) : Nat :=
  Nat.max (clog2 p.r0A.dim) (p.na + p.zk.toNat)

/-- Padded variable count of commitment `B`. -/
def StaggeredTripleSchedule.varsB (p : StaggeredTripleSchedule) : Nat :=
  Nat.max (clog2 p.r0B.dim) (p.nb + p.zk.toNat)

/-- Padded variable count of third commitment `Rem`. -/
def StaggeredTripleSchedule.varsRem (p : StaggeredTripleSchedule) : Nat :=
  Nat.max (clog2 p.r0Rem.dim) (p.nrem + p.zk.toNat)

/-- Variables of `G` remaining right before merging `Rem` at `mergeGRound`. -/
def StaggeredTripleSchedule.gVarsAfterPre (p : StaggeredTripleSchedule) : Nat :=
  (p.varsA - p.r0A.fold + 1) - ((p.g.take p.mergeGRound).map (·.fold)).sum

/-- Final polynomial variable count after all `G` rounds (`schedule.rs:1238`). -/
def StaggeredTripleSchedule.finalVars (p : StaggeredTripleSchedule) : Nat :=
  (p.gVarsAfterPre + 1) - ((p.g.drop p.mergeGRound).map (·.fold)).sum

/-- Shared rounds of `G` packaged as a `Whir.Schedule` (no zero knowledge; `gOod` initial samples). -/
def StaggeredTripleSchedule.gSchedule (p : StaggeredTripleSchedule) : Schedule :=
  ⟨p.regime, p.na, false, p.gOod, p.g, p.grind⟩

/-- Round-0 RBR terms of a single commitment prior to merging (out-of-domain, claim combination,
fold sumcheck variables, and ZK mask line; Shift/Final are replaced by the merge Shift). -/
def tripleCommitRound0Terms (zk : Bool) (ood0 : Nat) (r : Round) (x : Rad) : List Frac :=
  [oodTerm x.list r.dim ood0, combineTerm x.list ood0] ++
    List.replicate r.fold (foldTerm x) ++
    (if zk then [maskTerm x] else [])

/-- Rounds of `G` with round `skipIdx`'s plain Shift term replaced by the merged `(G_{mr-1}, Rem)`
Shift term (`schedule.rs:1348`). -/
def gRoundsSkipShift (grind skipIdx : Nat) : Nat → List (Round × Rad) → List Frac
  | _, [] => []
  | _, [p] =>
    List.replicate p.1.fold (foldTerm p.2) ++ [finalTerm p.2 p.1 grind]
  | idx, p :: q :: rest =>
    List.replicate p.1.fold (foldTerm p.2) ++
      [oodTerm q.2.list q.1.dim p.1.oodNext] ++
      (if idx == skipIdx then [] else [shiftTerm p.2 p.1 q.2.list grind]) ++
      gRoundsSkipShift grind skipIdx (idx + 1) (q :: rest)

/-- RBR terms of `G` with `Rem` merged at `mergeGRound`. -/
def gScheduleTermsWithMerge (s : Schedule) (rs : List Rad) (mergeGRound : Nat) : List Frac :=
  match s.rounds.zip rs with
  | [] => []
  | p :: rest =>
    [oodTerm p.2.list p.1.dim s.ood0, combineTerm p.2.list s.ood0] ++
      gRoundsSkipShift s.grind (mergeGRound - 1) 0 (p :: rest)

/-- Exact list of RBR error fractions of a 3-commitment staggered WHIR schedule
(`crates/dsig-whir/src/schedule.rs:1300-1356`). -/
def staggeredTripleTermsWith (p : StaggeredTripleSchedule) (xA xB xR : Rad) (gs : List Rad) :
    List Frac :=
  let gPairs := p.g.zip gs
  let lG0 := (gs.head?.map (·.list)).getD 0
  let abBatch := overE (xA.list * xB.list)
  let abShift :=
    (xA.theta ^ p.r0A.queries + xB.theta ^ p.r0B.queries) * Frac.twoNeg p.grind +
      overE (lG0 * (p.r0A.queries + p.r0B.queries + p.gOod + 1))
  let mr := p.mergeGRound
  let remMergeTerms : List Frac :=
    match (gPairs.drop (mr - 1)).head?, (gPairs.drop mr).head? with
    | some (gPrev, xPrev), some (_, xNext) =>
      let rBatch := overE (xPrev.list * xR.list)
      let rShift :=
        (xPrev.theta ^ gPrev.queries + xR.theta ^ p.r0Rem.queries) * Frac.twoNeg p.grind +
          overE (xNext.list * (gPrev.queries + p.r0Rem.queries + gPrev.oodNext + 1))
      [rBatch, rShift]
    | _, _ => [1]
  tripleCommitRound0Terms p.zk p.oodA p.r0A xA ++
    tripleCommitRound0Terms p.zk p.oodB p.r0B xB ++
    [abBatch, abShift] ++
    tripleCommitRound0Terms p.zk p.oodRem p.r0Rem xR ++
    remMergeTerms ++
    gScheduleTermsWithMerge p.gSchedule gs mr

def staggeredTripleTerms (p : StaggeredTripleSchedule) : List Frac :=
  staggeredTripleTermsWith p (radOf p.regime p.r0A) (radOf p.regime p.r0B) (radOf p.regime p.r0Rem)
    (rads p.gSchedule)

/-- Challenge-round upper bound `k_bound` (`schedule.rs:1244-1252`). -/
def staggeredTripleKBound (p : StaggeredTripleSchedule) : Nat :=
  p.r0A.fold + 3 + p.r0B.fold + 6 + (p.r0Rem.fold + 4) + 1 + 3 +
    (p.g.map (·.fold)).sum + 3 * p.g.length

/-- Exact interactive challenge round count (`schedule.rs:1358-1372`). -/
def staggeredTripleChallengeRounds (p : StaggeredTripleSchedule) : Nat :=
  ((if 0 < p.oodA then 1 else 0) + 1 + p.zk.toNat + p.r0A.fold) +
  ((if 0 < p.oodB then 1 else 0) + 1 + p.zk.toNat + p.r0B.fold) +
  ((if 0 < p.oodRem then 1 else 0) + 1 + p.zk.toNat + p.r0Rem.fold + 1) +
  1 + challengeRounds p.gSchedule

/-- Check exact dimension propagation across `G` rounds including both stacked merges. -/
def gDimsAlignedAux (mr remMergeDim : Nat) : Nat → Nat → List Round → Bool
  | _, _, [] => true
  | idx, expectedDim, r :: rest =>
    let targetDim := if idx == mr then 2 * Nat.max expectedDim remMergeDim else expectedDim
    decide (r.dim = targetDim) && gDimsAlignedAux mr remMergeDim (idx + 1) (ceilDivPow2 targetDim r.fold) rest

/-- Variable alignment, dimension propagation, and ZK blinding check across all three commitments
and both merges (`schedule.rs:1194-1241, 1255-1265`). -/
def staggeredTripleAlignmentOk (p : StaggeredTripleSchedule) : Bool :=
  let expDimA := 2 ^ p.na + blindCells p.zk p.r0A.logDomain [(p.r0A.fold, p.r0A.queries, 0, p.r0A.eta)]
  let expDimB := 2 ^ p.nb + blindCells p.zk p.r0B.logDomain [(p.r0B.fold, p.r0B.queries, 0, p.r0B.eta)]
  let expDimRem := 2 ^ p.nrem + blindCells p.zk p.r0Rem.logDomain [(p.r0Rem.fold, p.r0Rem.queries, 0, p.r0Rem.eta)]
  let gDim0 := 2 * Nat.max (ceilDivPow2 p.r0A.dim p.r0A.fold) (ceilDivPow2 p.r0B.dim p.r0B.fold)
  let remMergeDim := ceilDivPow2 p.r0Rem.dim p.r0Rem.fold
  let preSum := ((p.g.take p.mergeGRound).map (·.fold)).sum
  let postSum := ((p.g.drop p.mergeGRound).map (·.fold)).sum
  decide (p.r0A.dim = expDimA) &&
  decide (p.r0B.dim = expDimB) &&
  decide (p.r0Rem.dim = expDimRem) &&
  decide (p.r0A.fold < p.varsA) &&
  decide (p.r0B.fold < p.varsB) &&
  decide (p.r0Rem.fold < p.varsRem) &&
  decide (p.varsA - p.r0A.fold = p.varsB - p.r0B.fold) &&
  decide (preSum < p.varsA - p.r0A.fold + 1) &&
  decide (p.gVarsAfterPre = p.varsRem - p.r0Rem.fold) &&
  decide (postSum < p.gVarsAfterPre + 1) &&
  decide (2 ≤ p.finalVars) &&
  decide (p.finalVars ≤ 8) &&
  gDimsAlignedAux p.mergeGRound remMergeDim 0 gDim0 p.g

/-- Subgroup domain inclusion across `A → G_0`, `B → G_0`, `Rem → G_{mr}`, and consecutive `G` rounds. -/
def staggeredTripleDomainsOk (p : StaggeredTripleSchedule) : Bool :=
  match p.g.head?, (p.g.drop p.mergeGRound).head? with
  | some g0, some gMr =>
    decide (p.r0A.fold < p.r0A.logDomain) &&
    decide (p.r0B.fold < p.r0B.logDomain) &&
    decide (p.r0Rem.fold < p.r0Rem.logDomain) &&
    decide (p.r0A.logDomain - p.r0A.fold ≤ g0.logDomain) &&
    decide (p.r0B.logDomain - p.r0B.fold ≤ g0.logDomain) &&
    decide (p.r0Rem.logDomain - p.r0Rem.fold ≤ gMr.logDomain) &&
    domainsOk p.g
  | _, _ => false

/-- `[CDHZ25]` QROM envelope shape and tree-depth side conditions (`schedule.rs:1373-1390`). -/
def staggeredTripleSideOk (p : StaggeredTripleSchedule) : Bool :=
  let vq := p.r0A.queries + p.r0B.queries + p.r0Rem.queries + verifierQueries p.gSchedule
  let md := Nat.max (Nat.max (p.r0A.logDomain - p.r0A.fold) (p.r0B.logDomain - p.r0B.fold))
    (Nat.max (p.r0Rem.logDomain - p.r0Rem.fold) (maxDepth p.gSchedule))
  decide (1 ≤ p.mergeGRound) &&
  decide (p.mergeGRound < p.g.length) &&
  decide (staggeredTripleChallengeRounds p ≤ staggeredTripleKBound p) &&
  decide (staggeredTripleChallengeRounds p < 2 ^ 9) &&
  decide (vq + staggeredTripleChallengeRounds p ≤ 2 ^ 15) &&
  decide (md ≤ 28) &&
  staggeredTripleDomainsOk p

/-- **Executable kernel-decidable verifier (`staggeredTripleCheck`)** checking:
- variable alignment across both merges (`varsA - r0A.fold = varsB - r0B.fold` and
  `gVarsAfterPre = varsRem - r0Rem.fold`) + exact code dimension propagation,
- `roundCert` on `r0A`, `r0B`, `r0Rem`, and every round of `G`,
- every round-by-round error term `≤ budget (staggeredTripleKBound p) ≤ 2^-264`, and
- `[CDHZ25]` QROM security envelope `≤ 2^-128` at `2^64` quantum random-oracle queries. -/
def staggeredTripleCheck (p : StaggeredTripleSchedule) : Bool :=
  !p.g.isEmpty &&
  staggeredTripleAlignmentOk p &&
  roundCert p.regime p.r0A &&
  roundCert p.regime p.r0B &&
  roundCert p.regime p.r0Rem &&
  p.g.all (roundCert p.regime) &&
  (staggeredTripleTerms p).all (fun t => decide (t ≤ budget (staggeredTripleKBound p))) &&
  staggeredTripleSideOk p &&
  decide (budget (staggeredTripleKBound p) ≤ Frac.twoNeg 264) &&
  decide (qromEnvelope logQueryBudget (staggeredTripleChallengeRounds p)
    (budget (staggeredTripleKBound p)) ≤ Frac.twoNeg targetBits)

/-- Helper constructing `G` rounds with exact stacked-merge dimension doubling at `mergeGRound`. -/
def buildTripleGRounds (mr remMergeDim : Nat) :
    Nat → Nat → List (Nat × Nat × Nat × Nat × Nat) → List Round
  | _, _, [] => []
  | idx, dim, (k, d, t, o, j) :: rest =>
    let dim' := if idx == mr then 2 * Nat.max dim remMergeDim else dim
    ⟨k, d, dim', t, o, j⟩ :: buildTripleGRounds mr remMergeDim (idx + 1) (ceilDivPow2 dim' k) rest

/-- Construct a `StaggeredTripleSchedule` from compact per-commitment `(fold, logDomain, queries, eta)`
and per-`G`-round `(fold, logDomain, queries, oodNext, eta)` plans. -/
def buildStaggeredTriple (regime : Regime) (na nb nrem : Nat) (zk : Bool)
    (oodA oodB oodRem : Nat) (aPlan bPlan remPlan : Nat × Nat × Nat × Nat)
    (mr gOod : Nat) (gPlan : List (Nat × Nat × Nat × Nat × Nat)) (grind : Nat) :
    StaggeredTripleSchedule :=
  let (ka, da, ta, ja) := aPlan
  let (kb, db, tb, jb) := bPlan
  let (kr, dr, tr, jr) := remPlan
  let dimA := 2 ^ na + blindCells zk da [(ka, ta, 0, ja)]
  let dimB := 2 ^ nb + blindCells zk db [(kb, tb, 0, jb)]
  let dimR := 2 ^ nrem + blindCells zk dr [(kr, tr, 0, jr)]
  let gDim0 := 2 * Nat.max (ceilDivPow2 dimA ka) (ceilDivPow2 dimB kb)
  let remMergeDim := ceilDivPow2 dimR kr
  { regime, na, nb, nrem, zk, oodA, oodB, oodRem
    r0A := ⟨ka, da, dimA, ta, 0, ja⟩
    r0B := ⟨kb, db, dimB, tb, 0, jb⟩
    r0Rem := ⟨kr, dr, dimR, tr, 0, jr⟩
    mergeGRound := mr
    gOod
    g := buildTripleGRounds mr remMergeDim 0 gDim0 gPlan
    grind }

/-- **`3752663` Joint Linked P-256 Schedule (`(21, 19, 14, grind=16)`):**
Concerns the retired `F_p` linked P-256 opening (its descriptor was deleted in 1a51e1381); the
passkey's P-256 half is now `dsig-sidecar`'s linked proof (`PanZk.Passkey.SidecarPasskeySound`).

`da = 25, ka = 5, db = 25, kb = 3, rem = (14, 21, 3, merge = 2), gd = [24, 23, 22, 19], gf = [3, 3, 3, 2]`. -/
def p256LinkedJointSchedule_3752663 : StaggeredTripleSchedule :=
  buildStaggeredTriple .johnsonLinear 21 19 14 true 2 2 2
    (5, 25, 132, 74) (3, 25, 89, 128) (3, 21, 74, 52) 2 1
    [(3, 24, 74, 1, 86), (3, 23, 59, 1, 171), (3, 22, 52, 1, 128), (2, 19, 51, 0, 48)] 16

/-- **Compressed `EvalCollapse` + 1-Bit Blinding Joint Linked P-256 Schedule (`(20, 18, 13, grind=16)`):**
Concerns the retired `F_p` linked P-256 opening (its descriptor was deleted in 1a51e1381); the
passkey's P-256 half is now `dsig-sidecar`'s linked proof (`PanZk.Passkey.SidecarPasskeySound`).

3-round `G` schedule (`da = 24, ka = 5, db = 24, kb = 3, rem = (13, 20, 3, merge = 2),
gd = [23, 22, 19], gf = [3, 3, 4]`) achieving `≥ 128` QROM bits! -/
def p256LinkedCompressedSchedule : StaggeredTripleSchedule :=
  buildStaggeredTriple .johnsonLinear 20 18 13 true 2 2 2
    (5, 24, 130, 52) (3, 24, 87, 86) (3, 20, 74, 40) 2 1
    [(3, 23, 74, 1, 74), (3, 22, 58, 1, 128), (4, 19, 64, 0, 30)] 16

/-- Drop one query from round `0` (`r0A`), `1` (`r0B`), `2` (`r0Rem`), or `3 + i` (`G_i`). -/
def StaggeredTripleSchedule.fewerQueries (p : StaggeredTripleSchedule) : Nat → StaggeredTripleSchedule
  | 0 => { p with r0A := { p.r0A with queries := p.r0A.queries - 1 } }
  | 1 => { p with r0B := { p.r0B with queries := p.r0B.queries - 1 } }
  | 2 => { p with r0Rem := { p.r0Rem with queries := p.r0Rem.queries - 1 } }
  | i + 3 => { p with g := mapNth (fun r => { r with queries := r.queries - 1 }) i p.g }

/-- **Kernel-checked certificate for `p256LinkedJointSchedule_3752663`.** Concerns the retired `F_p` linked P-256 opening (its descriptor was deleted in 1a51e1381); the
passkey's P-256 half is now `dsig-sidecar`'s linked proof (`PanZk.Passkey.SidecarPasskeySound`). -/
theorem p256LinkedJointSchedule_3752663_ok :
    staggeredTripleCheck p256LinkedJointSchedule_3752663 = true := by decide +kernel

/-- **Kernel-checked certificate for `p256LinkedCompressedSchedule` (`(20, 18, 13, grind=16)`).**
Concerns the retired `F_p` linked P-256 opening (its descriptor was deleted in 1a51e1381); the
passkey's P-256 half is now `dsig-sidecar`'s linked proof (`PanZk.Passkey.SidecarPasskeySound`). -/
theorem p256LinkedCompressedSchedule_ok :
    staggeredTripleCheck p256LinkedCompressedSchedule = true := by decide +kernel

/-- **Negative tightness check:** dropping a query from any shared round of `G` causes
`staggeredTripleCheck` to reject. Concerns the retired `F_p` linked P-256 opening (its descriptor was deleted in 1a51e1381); the
passkey's P-256 half is now `dsig-sidecar`'s linked proof (`PanZk.Passkey.SidecarPasskeySound`). -/
theorem dropped_query_schedule_rejected :
    staggeredTripleCheck (p256LinkedJointSchedule_3752663.fewerQueries 3) = false := by decide +kernel

/-- Tightness across all rounds of `G` on the compressed 3-round schedule. Concerns the retired `F_p` linked P-256 opening (its descriptor was deleted in 1a51e1381); the
passkey's P-256 half is now `dsig-sidecar`'s linked proof (`PanZk.Passkey.SidecarPasskeySound`). -/
theorem compressed_schedule_all_G_queries_tight :
    ([3, 4, 5] : List Nat).all
      (fun i => !staggeredTripleCheck (p256LinkedCompressedSchedule.fewerQueries i)) = true := by
  decide +kernel

/-- Soundness extraction from `staggeredTripleCheck p = true`: variable alignment holds across
both merges, every RBR term is bounded by `budget (staggeredTripleKBound p) ≤ 2^-264`, and the
`[CDHZ25]` QROM envelope at `2^64` quantum queries is at most `2^-128`. -/
theorem staggeredTripleCheck_sound {p : StaggeredTripleSchedule}
    (h : staggeredTripleCheck p = true) :
    p.varsA - p.r0A.fold = p.varsB - p.r0B.fold ∧
    p.gVarsAfterPre = p.varsRem - p.r0Rem.fold ∧
    (∀ t ∈ staggeredTripleTerms p, t ≤ budget (staggeredTripleKBound p)) ∧
    budget (staggeredTripleKBound p) ≤ Frac.twoNeg 264 ∧
    qromEnvelope logQueryBudget (staggeredTripleChallengeRounds p)
      (budget (staggeredTripleKBound p)) ≤ Frac.twoNeg targetBits := by
  simp only [staggeredTripleCheck, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨_, hal⟩, _⟩, _⟩, _⟩, _⟩, hterms⟩, _⟩, hb264⟩, hqrom⟩ := h
  simp only [staggeredTripleAlignmentOk, Bool.and_eq_true, decide_eq_true_eq] at hal
  obtain ⟨⟨⟨⟨⟨⟨⟨_, hvAB⟩, _⟩, hvRem⟩, _⟩, _⟩, _⟩, _⟩ := hal
  exact ⟨hvAB, hvRem, hterms, hb264, hqrom⟩

/-- Named RBR hypothesis for 3-commitment staggered WHIR with PoW query grinding. -/
def StaggeredTripleProofOfWork_RbrTerms (U : Unmodelled)
    (rbrTriple : StaggeredTripleSchedule → Frac) : Prop :=
  ∀ (p : StaggeredTripleSchedule) (xA xB xR : Rad) (gs : List Rad) (eps : Frac),
    0 < p.grind → p.g ≠ [] → gs.length = p.g.length →
    RadOk U p.r0A xA → RadOk U p.r0B xB → RadOk U p.r0Rem xR →
    (∀ q ∈ p.g.zip gs, RadOk U q.1 q.2) →
    (∀ t ∈ staggeredTripleTermsWith p xA xB xR gs, t ≤ eps) →
    rbrTriple p ≤ eps

/-- Named `[CDHZ25]` QROM envelope hypothesis for 3-commitment staggered WHIR. -/
def StaggeredTripleQromEnvelope (rbrTriple : StaggeredTripleSchedule → Frac)
    (qromTriple : StaggeredTripleSchedule → Nat → Frac) : Prop :=
  ∀ (p : StaggeredTripleSchedule) (eps : Frac) (logT : Nat),
    24 ≤ logT → rbrTriple p ≤ eps → staggeredTripleSideOk p = true →
    qromTriple p logT ≤ qromEnvelope logT (staggeredTripleChallengeRounds p) eps

/-- Under `[DKT26]` Johnson-linear proximity and the `[CDHZ25]` QROM envelope, any schedule
passing `staggeredTripleCheck` with `0 < p.grind` has RBR error `≤ 2^-264` and QROM error
`≤ 2^-128` against `2^64` quantum random-oracle queries. -/
theorem staggeredTriple_qrom_le_128 (U : Unmodelled)
    (rbrTriple : StaggeredTripleSchedule → Frac)
    (qromTriple : StaggeredTripleSchedule → Nat → Frac)
    {p : StaggeredTripleSchedule}
    (hP : ProximityFor U p.regime)
    (hG : StaggeredTripleProofOfWork_RbrTerms U rbrTriple)
    (hQ : StaggeredTripleQromEnvelope rbrTriple qromTriple)
    (hgrind : 0 < p.grind)
    (h : staggeredTripleCheck p = true) :
    rbrTriple p ≤ Frac.twoNeg 264 ∧
    qromTriple p logQueryBudget ≤ Frac.twoNeg targetBits := by
  simp only [staggeredTripleCheck, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
    List.isEmpty_eq_false_iff, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hne, _⟩, hcA⟩, hcB⟩, hcR⟩, hcG⟩, hterms⟩, hside⟩, hb264⟩, hqrom⟩ := h
  have hradG : ∀ q ∈ p.g.zip (rads p.gSchedule), RadOk U q.1 q.2 := by
    intro q hq
    obtain ⟨hmem, heq⟩ := mem_zip_map (radOf p.regime) p.g q hq
    rw [heq]
    exact hP q.1 (hcG q.1 hmem)
  have hrbr : rbrTriple p ≤ budget (staggeredTripleKBound p) :=
    hG p _ _ _ (rads p.gSchedule) _ hgrind hne (by simp [rads, StaggeredTripleSchedule.gSchedule])
      (hP p.r0A hcA) (hP p.r0B hcB) (hP p.r0Rem hcR) hradG hterms
  exact ⟨Frac.le_trans hrbr hb264,
         Frac.le_trans (hQ p _ logQueryBudget (by decide) hrbr hside) hqrom⟩

/-! ### 3b. Hybrid WHIR Round-0 (400-bit Merkle) + `Ring71`/OuterLab Tail Schedule -/

/-- Hybrid 3-commitment hiding WHIR Round-0 + `Ring71` tail schedule (`dsig-piop/src/zk/ring71_tail.rs`):
three 400-bit-Merkle hiding Round-0 WHIR commitments (`A = batch`, `B = psi`, `Rem = late`)
sharing one PoW-ground shift query round, whose `5 * (D_A + D_B + D_R)` folded `Fp61` limbs pack
into one `2^tailVars` `Ring71` + Outer-Committed `LaBRADOR` tail (`delta_0 <= 1.0045`). -/
structure WhirR0Ring71TailSchedule where
  regime : Regime
  na : Nat
  nb : Nat
  nrem : Nat
  oodA : Nat
  oodB : Nat
  oodRem : Nat
  r0A : Round
  r0B : Round
  r0Rem : Round
  grind : Nat
  tailVars : Nat
  challengeRounds : Nat
  deriving DecidableEq, Repr

/-- Exact `Fp61` limb capacity consumed by `(g_A, g_B, g_R)` in the `Ring71` tail. -/
def WhirR0Ring71TailSchedule.tailFpCells (p : WhirR0Ring71TailSchedule) : Nat :=
  5 * (ceilDivPow2 p.r0A.dim p.r0A.fold + ceilDivPow2 p.r0B.dim p.r0B.fold +
       ceilDivPow2 p.r0Rem.dim p.r0Rem.fold)

/-- Exact RBR error fractions of the 3 hiding Round-0 commitments plus their 3-way union-bounded
shift query round (list size 1 for the extracted `Ring71` tail polynomials). -/
def whirR0Ring71TailTerms (p : WhirR0Ring71TailSchedule) : List Frac :=
  let xA := radOf p.regime p.r0A
  let xB := radOf p.regime p.r0B
  let xR := radOf p.regime p.r0Rem
  let shift3 :=
    (xA.theta ^ p.r0A.queries + xB.theta ^ p.r0B.queries + xR.theta ^ p.r0Rem.queries) *
      Frac.twoNeg p.grind +
      overE (3 + p.r0A.queries + p.r0B.queries + p.r0Rem.queries)
  tripleCommitRound0Terms true p.oodA p.r0A xA ++
    tripleCommitRound0Terms true p.oodB p.r0B xB ++
    tripleCommitRound0Terms true p.oodRem p.r0Rem xR ++
    [shift3]

/-- Alignment, ZK blinding dimension, `Ring71` tail capacity, and `[CDHZ25]` side-condition check. -/
def whirR0Ring71TailSideOk (p : WhirR0Ring71TailSchedule) : Bool :=
  let expDimA := 2 ^ p.na + blindCells true p.r0A.logDomain [(p.r0A.fold, p.r0A.queries, 0, p.r0A.eta)]
  let expDimB := 2 ^ p.nb + blindCells true p.r0B.logDomain [(p.r0B.fold, p.r0B.queries, 0, p.r0B.eta)]
  let expDimR := 2 ^ p.nrem + blindCells true p.r0Rem.logDomain [(p.r0Rem.fold, p.r0Rem.queries, 0, p.r0Rem.eta)]
  let vq := p.r0A.queries + p.r0B.queries + p.r0Rem.queries
  let md := Nat.max (p.r0A.logDomain - p.r0A.fold)
    (Nat.max (p.r0B.logDomain - p.r0B.fold) (p.r0Rem.logDomain - p.r0Rem.fold))
  decide (p.r0A.dim = expDimA) &&
  decide (p.r0B.dim = expDimB) &&
  decide (p.r0Rem.dim = expDimR) &&
  decide (p.tailFpCells ≤ 2 ^ p.tailVars) &&
  decide (p.r0A.fold < p.r0A.logDomain) &&
  decide (p.r0B.fold < p.r0B.logDomain) &&
  decide (p.r0Rem.fold < p.r0Rem.logDomain) &&
  decide (p.challengeRounds < 2 ^ 9) &&
  decide (vq + p.challengeRounds ≤ 2 ^ 15) &&
  decide (md ≤ 28)

/-- Executable kernel-decidable verifier for [`WhirR0Ring71TailSchedule`] against 400-bit Merkle
`[CDHZ25]` QROM `≤ 2^-128` at `2^64` quantum queries. -/
def whirR0Ring71TailCheck (p : WhirR0Ring71TailSchedule) : Bool :=
  whirR0Ring71TailSideOk p &&
  roundCert p.regime p.r0A &&
  roundCert p.regime p.r0B &&
  roundCert p.regime p.r0Rem &&
  (whirR0Ring71TailTerms p).all (fun t => decide (t ≤ budget p.challengeRounds)) &&
  decide (budget p.challengeRounds ≤ Frac.twoNeg 264) &&
  decide (qromEnvelope logQueryBudget p.challengeRounds (budget p.challengeRounds) ≤ Frac.twoNeg targetBits)

def buildWhirR0Ring71Tail (regime : Regime) (na nb nrem : Nat)
    (aPlan bPlan remPlan : Nat × Nat × Nat × Nat) (grind tailVars challengeRounds : Nat) :
    WhirR0Ring71TailSchedule :=
  let (ka, da, ta, ja) := aPlan
  let (kb, db, tb, jb) := bPlan
  let (kr, dr, tr, jr) := remPlan
  let dimA := 2 ^ na + blindCells true da [(ka, ta, 0, ja)]
  let dimB := 2 ^ nb + blindCells true db [(kb, tb, 0, jb)]
  let dimR := 2 ^ nrem + blindCells true dr [(kr, tr, 0, jr)]
  { regime, na, nb, nrem, oodA := 2, oodB := 2, oodRem := 2
    r0A := ⟨ka, da, dimA, ta, 0, ja⟩
    r0B := ⟨kb, db, dimB, tb, 0, jb⟩
    r0Rem := ⟨kr, dr, dimR, tr, 0, jr⟩
    grind, tailVars, challengeRounds }

/-- **Sub-500 KB linked P-256 schedule (`dsig-piop/src/zk/ring71_tail.rs`):**
Concerns the retired `F_p` linked P-256 opening (its descriptor was deleted in 1a51e1381); the
passkey's P-256 half is now `dsig-sidecar`'s linked proof (`PanZk.Passkey.SidecarPasskeySound`).

`A: (20, d=26, k=5, q=85, eta=128)`, `B: (17, d=25, k=3, q=64, eta=181)`,
`Rem: (13, d=23, k=3, q=51, eta=183)`, single `grind=26`, `Ring71` tail `2^18` (`252,030 ≤ 262,144`
`Fp61` cells), 400-bit (`50 B`) Merkle digests, `[CDHZ25]` QROM `≥ 128` bits. -/
def p256LinkedRing71TailSchedule : WhirR0Ring71TailSchedule :=
  buildWhirR0Ring71Tail .johnsonLinear 20 17 13
    (5, 26, 85, 128) (3, 25, 64, 181) (3, 23, 51, 183) 26 18 64

/-- **Kernel-checked 400-bit Merkle QROM-128 certificate for `p256LinkedRing71TailSchedule`.**
Concerns the retired `F_p` linked P-256 opening (its descriptor was deleted in 1a51e1381); the
passkey's P-256 half is now `dsig-sidecar`'s linked proof (`PanZk.Passkey.SidecarPasskeySound`). -/
theorem p256LinkedRing71TailSchedule_ok :
    whirR0Ring71TailCheck p256LinkedRing71TailSchedule = true := by decide +kernel

/-- Negative tightness check: shrinking the `Ring71` tail capacity from `2^18` to `2^17` or
dropping 2 queries from `A0` causes `whirR0Ring71TailCheck` to reject. Concerns the retired `F_p` linked P-256 opening (its descriptor was deleted in 1a51e1381); the
passkey's P-256 half is now `dsig-sidecar`'s linked proof (`PanZk.Passkey.SidecarPasskeySound`). -/
theorem p256LinkedRing71Tail_tight_rejected :
    whirR0Ring71TailCheck { p256LinkedRing71TailSchedule with tailVars := 17 } = false ∧
    whirR0Ring71TailCheck { p256LinkedRing71TailSchedule with
      r0A := { p256LinkedRing71TailSchedule.r0A with queries := 83 } } = false := by
  decide +kernel

/-- Soundness extraction from `whirR0Ring71TailCheck p = true`: `tailFpCells ≤ 2^tailVars`,
every Round-0 and 3-way union-bounded Shift RBR term is `≤ budget p.challengeRounds ≤ 2^-264`,
and the 400-bit-Merkle `[CDHZ25]` QROM envelope at `2^64` quantum queries is `≤ 2^-128`. -/
theorem whirR0Ring71TailCheck_sound {p : WhirR0Ring71TailSchedule}
    (h : whirR0Ring71TailCheck p = true) :
    p.tailFpCells ≤ 2 ^ p.tailVars ∧
    (∀ t ∈ whirR0Ring71TailTerms p, t ≤ budget p.challengeRounds) ∧
    budget p.challengeRounds ≤ Frac.twoNeg 264 ∧
    qromEnvelope logQueryBudget p.challengeRounds (budget p.challengeRounds) ≤ Frac.twoNeg targetBits := by
  simp only [whirR0Ring71TailCheck, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨hside, _⟩, _⟩, _⟩, hterms⟩, hb264⟩, hqrom⟩ := h
  simp only [whirR0Ring71TailSideOk, Bool.and_eq_true, decide_eq_true_eq] at hside
  exact ⟨hside.1.1.1.1.1.1.2, hterms, hb264, hqrom⟩

end StaggeredSchedule

/-! ## 4. `EvalCollapse` Sparse-Weight Subcube Soundness & 1-Bit Blinding HVZK -/

section EvalCollapseAndOneBitBlinding

/-- Sum `f j` over an explicit index list `I : List Nat`. -/
def sumIndices {R : Type} [CommRingOps R] (I : List Nat) (f : Nat → R) : R :=
  (I.map f).foldr add zero

private theorem sumIndices_extract {R : Type} [LawfulCommRing R] (f : Nat → R) :
    ∀ (I : List Nat) (a : Nat), I.Nodup → a ∈ I →
      sumIndices I f = add (f a) (sumIndices (I.filter (· != a)) f)
  | [], _, _, ha => by cases ha
  | x :: xs, a, hnd, ha => by
    simp only [List.nodup_cons] at hnd
    obtain ⟨hx_not_mem, hnd_xs⟩ := hnd
    by_cases hxa : x = a
    · subst hxa
      have hfilt : (x :: xs).filter (· != x) = xs := by
        simp only [List.filter_cons, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
        exact List.filter_eq_self.mpr fun y hy => bne_iff_ne.mpr fun hyx => hx_not_mem (hyx ▸ hy)
      rw [hfilt]
      rfl
    · have ha_xs : a ∈ xs := (List.mem_cons.mp ha).resolve_left (Ne.symm hxa)
      have hne : (x != a) = true := bne_iff_ne.mpr hxa
      simp only [sumIndices, List.map_cons, List.foldr_cons, List.filter_cons, hne, ↓reduceIte]
      have ih := sumIndices_extract f xs a hnd_xs ha_xs
      unfold sumIndices at ih
      rw [ih, ← add_assoc, add_comm (f x) (f a), add_assoc]

private theorem sumTo_eq_sumIndices_of_support {R : Type} [LawfulCommRing R] (f : Nat → R) :
    ∀ (N : Nat) (I : List Nat), I.Nodup → (∀ j ∈ I, j < N) →
      (∀ j, j < N → j ∉ I → f j = zero) →
      sumTo f N = sumIndices I f
  | 0, I, _, hlt, _ => by
    cases I with
    | nil => rfl
    | cons x _ => exact absurd (hlt x List.mem_cons_self) (Nat.not_lt_zero _)
  | N + 1, I, hnd, hlt, hzero => by
    show add (sumTo f N) (f N) = sumIndices I f
    by_cases hN : N ∈ I
    · rw [sumIndices_extract f I N hnd hN]
      let I' := I.filter (· != N)
      have hnd' : I'.Nodup := hnd.filter _
      have hlt' : ∀ j ∈ I', j < N := by
        intro j hj
        obtain ⟨hjI, hjNe⟩ := List.mem_filter.mp hj
        have h1 := hlt j hjI
        have h2 : j ≠ N := bne_iff_ne.mp hjNe
        omega
      have hzero' : ∀ j, j < N → j ∉ I' → f j = zero := by
        intro j hjN hjNot
        apply hzero j (Nat.lt_succ_of_lt hjN)
        intro hjI
        exact hjNot (List.mem_filter.mpr ⟨hjI, bne_iff_ne.mpr (by omega)⟩)
      rw [sumTo_eq_sumIndices_of_support f N I' hnd' hlt' hzero', add_comm]
    · have hltN : ∀ j ∈ I, j < N := by
        intro j hjI
        have h1 := hlt j hjI
        have h2 : j ≠ N := fun heq => hN (heq ▸ hjI)
        omega
      have hzeroN : ∀ j, j < N → j ∉ I → f j = zero :=
        fun j hj => hzero j (Nat.lt_succ_of_lt hj)
      rw [sumTo_eq_sumIndices_of_support f N I hnd hltN hzeroN,
          hzero N (Nat.lt_succ_self N) hN, add_zero]

/-- Sub-table for block `j < 2^ell` inside outer region `topIdx` when each block has `2^w` cells. -/
def subcubeBlock {R : Type} (B : Nat → R) (w ell topIdx j : Nat) : Nat → R :=
  fun i => B (2 ^ w * (j + 2 ^ ell * topIdx) + i)

theorem mle_subcubePoint {R : Type} [LawfulCommRing R]
    (B : Nat → R) (rq : List R) (ell j : Nat) (top : List Bool) (hj : j < 2 ^ ell) :
    mle B (rq ++ (toBits ell j).map bitVal ++ top.map bitVal) =
      mle (subcubeBlock B rq.length ell (bitIndex top) j) rq := by
  rw [List.append_assoc, ← List.map_append, mle_block]
  have hbit : bitIndex (toBits ell j ++ top) = j + 2 ^ ell * bitIndex top := by
    have happ : ∀ (bs cs : List Bool), bitIndex (bs ++ cs) = bitIndex bs + 2 ^ bs.length * bitIndex cs := by
      intro bs cs
      induction bs with
      | nil => simp [bitIndex]
      | cons b bs ih =>
        simp only [List.cons_append, bitIndex, List.length_cons, ih]
        rw [Nat.mul_add, Nat.pow_succ, ← Nat.add_assoc,
            ← Nat.mul_assoc 2 (2 ^ bs.length) (bitIndex cs), Nat.mul_comm 2 (2 ^ bs.length)]
    rw [happ, toBits_length ell j, bitIndex_toBits ell j hj]
  rw [hbit]
  rfl

/-- **`EvalCollapse` sparse-weight subcube soundness (`sparse_subcube_weight_ignores_neighbors`).**
For any committed batch polynomial `B` and verifier weight table `W : Nat → R` supported strictly
on table `t`'s block indices `I ⊆ {0, …, 2^ℓ - 1}` (`W j = 0` for `j ∉ I`):
1. The full `2^ℓ`-subcube weighted sum `Σ_{j < 2^ℓ} W(j) · B~(r_q, bits_ℓ(j), top)` collapses
   identically to the active block sum `Σ_{j ∈ I} W(j) · B~(r_q, bits_ℓ(j), top)`;
2. Each active term `j ∈ I` equals `W(j) · (subcubeBlock B |r_q| ℓ (bitIndex top) j)~(r_q)`;
3. Replacing `B` by ANY polynomial `B'` that agrees with `B` on the active blocks `j ∈ I` inside
   `top` (while differing arbitrarily on neighboring blocks `j ∉ I` or other `top'` regions)
   leaves the `2^ℓ`-subcube evaluation identically unchanged! -/
theorem sparse_subcube_weight_ignores_neighbors {R : Type} [LawfulCommRing R]
    (B B' : Nat → R) (W : Nat → R) (rq : List R) (ell : Nat) (top : List Bool)
    (I : List Nat) (hnd : I.Nodup) (hsub : ∀ j ∈ I, j < 2 ^ ell)
    (hsupp : ∀ j, j < 2 ^ ell → j ∉ I → W j = zero)
    (hagree : ∀ j ∈ I, ∀ i < 2 ^ rq.length,
      subcubeBlock B rq.length ell (bitIndex top) j i =
        subcubeBlock B' rq.length ell (bitIndex top) j i) :
    let evalAt (P : Nat → R) (j : Nat) : R :=
      mul (W j) (mle P (rq ++ (toBits ell j).map bitVal ++ top.map bitVal))
    sumTo (evalAt B) (2 ^ ell) = sumIndices I (evalAt B) ∧
    sumIndices I (evalAt B) =
      sumIndices I (fun j => mul (W j) (mle (subcubeBlock B rq.length ell (bitIndex top) j) rq)) ∧
    sumTo (evalAt B) (2 ^ ell) = sumTo (evalAt B') (2 ^ ell) := by
  intro evalAt
  have hzero : ∀ (P : Nat → R) (j : Nat), j < 2 ^ ell → j ∉ I → evalAt P j = zero := by
    intro P j hj hnot
    show mul (W j) _ = zero
    rw [hsupp j hj hnot, LawfulCommRing.zero_mul]
  have hcollapseB := sumTo_eq_sumIndices_of_support (evalAt B) (2 ^ ell) I hnd hsub (hzero B)
  have hcollapseB' := sumTo_eq_sumIndices_of_support (evalAt B') (2 ^ ell) I hnd hsub (hzero B')
  have hcutB : sumIndices I (evalAt B) =
      sumIndices I (fun j => mul (W j) (mle (subcubeBlock B rq.length ell (bitIndex top) j) rq)) := by
    unfold sumIndices
    congr 1
    apply List.map_congr_left
    intro j hj
    show mul (W j) (mle B _) = mul (W j) _
    rw [mle_subcubePoint B rq ell j top (hsub j hj)]
  have hsame : sumIndices I (evalAt B) = sumIndices I (evalAt B') := by
    unfold sumIndices
    congr 1
    apply List.map_congr_left
    intro j hj
    have hjlt := hsub j hj
    show mul (W j) (mle B _) = mul (W j) (mle B' _)
    rw [mle_subcubePoint B rq ell j top hjlt, mle_subcubePoint B' rq ell j top hjlt]
    congr 1
    exact mle_congr rq (hagree j hj)
  exact ⟨hcollapseB, hcutB, hcollapseB.trans (hsame.trans hcollapseB'.symm)⟩

/-- 1-bit blinded column table on `n + 1` variables: `col` on the `z = 0` slice `[0, 2^n)` and
independent random blinding table `mask` on the `z = 1` slice `[2^n, 2^{n+1})`. -/
def oneBitBlindTab {R : Type} (n : Nat) (col mask : Nat → R) : Nat → R :=
  fun idx => if idx < 2 ^ n then col idx else mask (idx - 2 ^ n)

/-- Multilinear evaluation of `oneBitBlindTab n col mask` at `xs ++ [zeta]` (`|xs| = n`) equals
`(1 - ζ) col~(xs) + ζ mask~(xs)`. -/
theorem mle_oneBitBlindTab {R : Type} [LawfulCommRing R]
    (n : Nat) (col mask : Nat → R) (xs : List R) (zeta : R) (hxs : xs.length = n) :
    mle (oneBitBlindTab n col mask) (xs ++ [zeta]) =
      add (mul (sub one zeta) (mle col xs)) (mul zeta (mle mask xs)) := by
  rw [mle_append, hxs]
  have h0 : mle (fun lo => oneBitBlindTab n col mask (lo + 2 ^ n * 0)) xs = mle col xs := by
    apply mle_congr xs
    intro lo hlo
    rw [hxs] at hlo
    simp [oneBitBlindTab, hlo]
  have h1 : mle (fun lo => oneBitBlindTab n col mask (lo + 2 ^ n * 1)) xs = mle mask xs := by
    apply mle_congr xs
    intro lo _
    have hnot : ¬ (lo + 2 ^ n < 2 ^ n) := by omega
    simp [oneBitBlindTab, Nat.mul_one, hnot]
  show add (mle (fun lo => oneBitBlindTab n col mask (lo + 2 ^ n * 0)) xs)
      (mul zeta (sub (mle (fun lo => oneBitBlindTab n col mask (lo + 2 ^ n * 1)) xs)
        (mle (fun lo => oneBitBlindTab n col mask (lo + 2 ^ n * 0)) xs))) = _
  rw [h0, h1, affine_blend]

/-- Revealed evaluation `(1 - ζ) w + ζ r` of a 1-bit blinded column at blinding coordinate `ζ`. -/
def oneBitBlindEval {F : Type} [CommRingOps F] (zeta w r : F) : F :=
  add (mul (sub one zeta) w) (mul zeta r)

/-- Explicit witness-switching bijection `r'(w_1, w_2, r) = r + ζ⁻¹ (1 - ζ) (w_1 - w_2)` mapping a
mask evaluation `r` for witness `w_1` to the unique mask evaluation for witness `w_2` that produces
the exact same revealed value. -/
def reprogOneBitBlind {F : Type} [LawfulField F] (zeta w1 w2 r : F) : F :=
  add r (mul (mul (LawfulField.inv zeta) (sub one zeta)) (sub w1 w2))

/-- **1-bit blinding HVZK bijection (`one_bit_blinding_hvzk_bijection`).**
For any nonzero blinding coordinate `ζ ≠ 0` in `[LawfulField F]`:
1. *(Surjectivity with explicit preimage)*: for every witness value `w` and target evaluation
   `y ∈ F`, `r = ζ⁻¹ (y - (1 - ζ) w)` satisfies `oneBitBlindEval ζ w r = y`;
2. *(Injectivity)*: `oneBitBlindEval ζ w r_1 = oneBitBlindEval ζ w r_2 ↔ r_1 = r_2`;
3. *(Witness-switching involution)*: `reprogOneBitBlind ζ w_1 w_2` preserves the revealed
   evaluation (`oneBitBlindEval ζ w_2 (reprogOneBitBlind ζ w_1 w_2 r) = oneBitBlindEval ζ w_1 r`)
   and has exact two-sided inverse `reprogOneBitBlind ζ w_2 w_1`, proving uniform `r ∈ F` induces
   the uniform distribution on `F` independent of `w`. -/
theorem one_bit_blinding_hvzk_bijection {F : Type} [LawfulField F]
    (zeta : F) (hzeta : zeta ≠ zero) :
    (∀ w y : F,
      oneBitBlindEval zeta w (mul (LawfulField.inv zeta) (sub y (mul (sub one zeta) w))) = y) ∧
    (∀ w r1 r2 : F, oneBitBlindEval zeta w r1 = oneBitBlindEval zeta w r2 ↔ r1 = r2) ∧
    (∀ w1 w2 r : F,
      oneBitBlindEval zeta w2 (reprogOneBitBlind zeta w1 w2 r) = oneBitBlindEval zeta w1 r ∧
      reprogOneBitBlind zeta w2 w1 (reprogOneBitBlind zeta w1 w2 r) = r) := by
  refine ⟨?_, ?_, ?_⟩
  · intro w y
    unfold oneBitBlindEval
    rw [← mul_assoc zeta (LawfulField.inv zeta), LawfulField.mul_inv_cancel zeta hzeta,
        one_mul, add_sub_cancel_left]
  · intro w r1 r2
    unfold oneBitBlindEval
    constructor
    · intro h
      exact LawfulIntegralDomain.mul_left_cancel hzeta (add_left_cancel h)
    · intro h
      rw [h]
  · intro w1 w2 r
    refine ⟨?_, ?_⟩
    · unfold oneBitBlindEval reprogOneBitBlind
      rw [left_distrib, ← mul_assoc zeta, ← mul_assoc zeta (LawfulField.inv zeta),
          LawfulField.mul_inv_cancel zeta hzeta, one_mul,
          add_comm (mul zeta r), ← add_assoc, ← left_distrib (sub one zeta), add_sub_cancel_left]
    · unfold reprogOneBitBlind
      rw [add_assoc, ← left_distrib, add_sub_sub_comm w1 w2 w2 w1, add_comm w1 w2,
          LawfulCommRing.sub_self, LawfulCommRing.mul_zero, add_zero]

/-- **Necessity of `ζ ≠ 0`:** at `ζ = 0` (`z_0 = 0`, on the unblinded witness slice), the revealed
evaluation equals `w` regardless of `r`, distinguishing any `w_1 ≠ w_2`. -/
theorem zero_blinding_coord_leaks_witness {F : Type} [LawfulCommRing F]
    (w1 w2 r1 r2 : F) (hne : w1 ≠ w2) :
    oneBitBlindEval zero w1 r1 ≠ oneBitBlindEval zero w2 r2 := by
  simp only [oneBitBlindEval, LawfulCommRing.sub_zero, one_mul, LawfulCommRing.zero_mul, add_zero]
  exact hne

end EvalCollapseAndOneBitBlinding

/-! ## 5. Axiom Verification Pins -/

#assert_std_axioms mle_stackPoly

#assert_std_axioms three_commit_staggered_stack_sound

#assert_std_axioms unweighted_late_merge_allows_forgery

#assert_std_axioms joint_three_phase_claims_sound

#assert_std_axioms p256LinkedJointSchedule_3752663_ok

#assert_std_axioms p256LinkedCompressedSchedule_ok

#assert_std_axioms p256LinkedRing71TailSchedule_ok

#assert_std_axioms p256LinkedRing71Tail_tight_rejected

#assert_std_axioms dropped_query_schedule_rejected

#assert_std_axioms sparse_subcube_weight_ignores_neighbors

#assert_std_axioms one_bit_blinding_hvzk_bijection

end PanZk.Passkey.JointWhirP256
