import Dsig.Spine.BinPcsBridge

/-!
# `Dsig.Spine.SheetpanIvcBridge` — Concrete `dsig-sheetpan` (`bit_vars = 28, Q = 208, pow_bits = 20`) RBR + PoW + Framed-XOF Bridge

Instantiates `Dsig.Spine.BinPcsBridge` for the deployed self-recursive `dsig-sheetpan` IVC step
parameters (`crates/dsig-sheetpan/src/circuit_layout.rs`: `STEP_BIT_VARS = 28`, `STEP_LOG_INV_RATE = 3`,
`STEP_FINAL_VARS = 12`, `fold_schedule = [6, 4]`, `STEP_Q = 208`, `STEP_POW_BITS = 20`, `Classical128`):

1. **Exact Deployed Parameters & Sharp Minimality (`sheetpan_rbr_error_le_192`,
   `sheetpan_classical128_pow_sound`, `sheetpan_queries_208_minimal`, `sheetpan_pow_required_for_q208`)**:
   Kernel-verifies that `binPcsRbrErrorPow ⟨28, 3, 6, 208⟩ 20 1024 ≤ 2^-192`, that
   `classicalPowEnvelope ⟨⟨28, 3, 6, 208⟩, 20⟩ 1024 ≤ 2^-128` at `t = 2^64` RO queries, and that
   both `Q = 207` (one query fewer) and `powBits = 19` (one PoW bit fewer) fail `2^-128`.
2. **Interactive PoW Step Error Bridge (`binPcsSoundnessErrorPow_le_rounds_mul_rbr`,
   `sheetpan_step_error_le_184`, `sheetpan_binPcs_pow_opening_sound`)**:
   Ties `binPcs_opening_sound` directly to `pow_pass_count` and `pow_query_product_count` over
   the joint `(PoW word × BinPcs verifier coins)` space, bounding false-claim acceptance of the
   concrete `(bitVars = 28, Q = 208, powBits = 20)` step verifier by `2^-184`.
3. **Constructive Framed-XOF Collision Witness (`encodeFramed_inj`, `FramedXofCollision`,
   `framed_xof_binding_or_collision`, `unframed_concat_allows_boundary_ambiguity`)**:
   Proves injectivity of length-prefixed transcript framing (`le64(label.len) || label || le64(data.len) || data`,
   matching `transcript_tape.rs`) so equal sponge digests for distinct `(label, data)` pairs
   constructively exhibit a `FramedXofCollision` witness without assuming hash injectivity.
4. **Explicit `Q`-Query Union Budget (`sheetpan_q_query_union_bound`)**:
   Composes the per-step PoW+RBR bound with an explicit `Q_ro`-query union factor and birthday
   collision term over digest space `N`.
-/

namespace Dsig.Spine

set_option autoImplicit false

open Dsig.ConcreteSecurity

section SheetpanParams

set_option exponentiation.threshold 4096
set_option maxRecDepth 200000

/-- Base `BinPcsSpec` for `dsig-sheetpan` (`bitVars = 28, logInvRate = 3, fold = 6, queries = 208`).
Note `wordVars = 22`, `d0 = 25`, `binPcsAgreement 3 = 9/16`; `BinPcsSpec.totalFolds = 16` upper-bounds
the deployed schedule's `STEP_TOTAL_FOLDS = 10` (`final_vars = 12, schedule = [6, 4]`), so all error
bounds proved here are sound (and conservative on the sumcheck/MCA round factor) for `dsig-sheetpan`. -/
def sheetpanBaseSpec : BinPcsSpec := ⟨28, 3, 6, 208⟩

/-- Deployed `dsig-sheetpan` `BinPcsPowSpec` (`bit_vars = 28, log_inv_rate = 3, Q = 208, pow_bits = 20`). -/
def sheetpanPowSpec : BinPcsPowSpec := ⟨sheetpanBaseSpec, 20⟩

/-- Deployed `STEP_TOTAL_FOLDS = 10` (`schedule = [6, 4], final_vars = 12`). -/
def sheetpanDeployedFolds : Nat := 10

/-- Interactive `BinPcs` error with `credit` bits of pre-query PoW grinding:
`(K - 1 + 319 + 2 w + f (2 + 2^d0)) / 2^320 + ((2^r + 1)/2^(r+1))^q · 2^-credit`. -/
def binPcsSoundnessErrorPow (p : BinPcsSpec) (credit numClaims : Nat) : Frac :=
  ⟨numClaims - 1 + 319 + 2 * p.wordVars + p.totalFolds * (2 + 2 ^ p.d0),
    binPcsFieldSize, binPcsFieldSize_pos⟩ +
  (binPcsAgreement p.logInvRate) ^ p.queries * Frac.twoNeg credit

private theorem le_rbrPow_batch (p : BinPcsSpec) (credit K : Nat) :
    (⟨K - 1, binPcsFieldSize, binPcsFieldSize_pos⟩ : Frac) ≤ binPcsRbrErrorPow p credit K :=
  Frac.le_trans (Whir.Frac.le_max_left _ _) (Whir.Frac.le_max_left _ _)

private theorem le_rbrPow_alpha (p : BinPcsSpec) (credit K : Nat) :
    (⟨319, binPcsFieldSize, binPcsFieldSize_pos⟩ : Frac) ≤ binPcsRbrErrorPow p credit K :=
  Frac.le_trans (Whir.Frac.le_max_right _ _) (Whir.Frac.le_max_left _ _)

private theorem le_rbrPow_sc (p : BinPcsSpec) (credit K : Nat) :
    (⟨2, binPcsFieldSize, binPcsFieldSize_pos⟩ : Frac) ≤ binPcsRbrErrorPow p credit K :=
  Frac.le_trans (Whir.Frac.le_max_left _ _) (Whir.Frac.le_max_right _ _)

private theorem le_rbrPow_mca (p : BinPcsSpec) (credit K : Nat) :
    (⟨2 ^ p.d0, binPcsFieldSize, binPcsFieldSize_pos⟩ : Frac) ≤ binPcsRbrErrorPow p credit K :=
  Frac.le_trans (Dsig.Tactics.SoundnessBound.Frac.le_add_right _ _)
    (Frac.le_trans (Whir.Frac.le_max_right _ _) (Whir.Frac.le_max_right _ _))

private theorem le_rbrPow_query (p : BinPcsSpec) (credit K : Nat) :
    (binPcsAgreement p.logInvRate) ^ p.queries * Frac.twoNeg credit ≤ binPcsRbrErrorPow p credit K :=
  Frac.le_trans (Dsig.Tactics.SoundnessBound.Frac.le_add_left _ _)
    (Frac.le_trans (Whir.Frac.le_max_right _ _) (Whir.Frac.le_max_right _ _))

/-- `binPcsRbrErrorPow` is monotone in the number of batched claims `K`. -/
theorem binPcsRbrErrorPow_mono_claims (p : BinPcsSpec) (credit : Nat) {K₁ K₂ : Nat} (h : K₁ ≤ K₂) :
    binPcsRbrErrorPow p credit K₁ ≤ binPcsRbrErrorPow p credit K₂ := by
  refine Dsig.Tactics.SoundnessBound.Frac.max_le_iff.mpr
    ⟨Dsig.Tactics.SoundnessBound.Frac.max_le_iff.mpr ⟨?_, ?_⟩, ?_⟩
  · refine Frac.le_trans ?_ (Frac.le_trans (Whir.Frac.le_max_left _ _) (Whir.Frac.le_max_left _ _))
    rw [Frac.le_def]; exact Nat.mul_le_mul_right _ (Nat.sub_le_sub_right h 1)
  · exact Frac.le_trans (Whir.Frac.le_max_right _ _) (Whir.Frac.le_max_left _ _)
  · exact Whir.Frac.le_max_right _ _

/-- **PoW Interactive-to-RBR Bridge (`binPcsSoundnessErrorPow_le_rounds_mul_rbr`)**:
`binPcsSoundnessErrorPow p credit K ≤ (3 + wordVars + 2 * totalFolds) · binPcsRbrErrorPow p credit K`. -/
theorem binPcsSoundnessErrorPow_le_rounds_mul_rbr (p : BinPcsSpec) (credit K : Nat) :
    binPcsSoundnessErrorPow p credit K ≤
      (⟨3 + p.wordVars + 2 * p.totalFolds, 1, Nat.one_pos⟩ : Frac) * binPcsRbrErrorPow p credit K := by
  have h1 := le_rbrPow_batch p credit K
  have h2 := le_rbrPow_alpha p credit K
  have h3 := le_rbrPow_sc p credit K
  have h4 := le_rbrPow_mca p credit K
  have h5 := le_rbrPow_query p credit K
  generalize binPcsRbrErrorPow p credit K = e at h1 h2 h3 h4 h5 ⊢
  have hdef : binPcsSoundnessErrorPow p credit K =
      (⟨K - 1 + 319 + 2 * p.wordVars + p.totalFolds * (2 + 2 ^ p.d0), 2 ^ 320, Nat.two_pow_pos 320⟩ : Frac) +
        (binPcsAgreement p.logInvRate) ^ p.queries * Frac.twoNeg credit := rfl
  rw [hdef]
  generalize (binPcsAgreement p.logInvRate) ^ p.queries * Frac.twoNeg credit = a at h5 ⊢
  obtain ⟨en, ed, hed⟩ := e
  obtain ⟨an, ad, had⟩ := a
  rw [Frac.le_def] at h1 h2 h3 h4 h5 ⊢
  simp only [binPcsFieldSize] at h1 h2 h3 h4 h5
  show ((K - 1 + 319 + 2 * p.wordVars + p.totalFolds * (2 + 2 ^ p.d0)) * ad + an * 2 ^ 320) *
      (1 * ed) ≤ (3 + p.wordVars + 2 * p.totalFolds) * en * (2 ^ 320 * ad)
  generalize (2 : Nat) ^ 320 = F at h1 h2 h3 h4 h5 ⊢
  generalize 2 ^ p.d0 = D at h4 ⊢
  generalize p.wordVars = w
  generalize p.totalFolds = f
  have k1 := Nat.mul_le_mul_left w h3
  have k2 := Nat.mul_le_mul_left f h3
  have k3 := Nat.mul_le_mul_left f h4
  have k4 : ((K - 1) * ed + 319 * ed + w * (2 * ed) + f * (2 * ed) + f * (D * ed)) * ad ≤
      ((2 + w + 2 * f) * (en * F)) * ad := by
    apply Nat.mul_le_mul_right; grind
  have k5 := Nat.mul_le_mul_left F h5
  grind

/-- **Per-round RBR bound for `dsig-sheetpan` (`bit_vars = 28, Q = 208, pow_bits = 20`)**:
for up to `1024` batched claims, `binPcsRbrErrorPow ≤ 2^-192`. -/
theorem sheetpan_rbr_error_le_192 :
    binPcsRbrErrorPow sheetpanBaseSpec 20 1024 ≤ Frac.twoNeg 192 := by
  decide +kernel

/-- **Classical-128 ROM soundness for `dsig-sheetpan` (`bit_vars = 28, Q = 208, pow_bits = 20`)**:
at `t = 2^64` RO queries and `≤ 1024` claims, `classicalPowEnvelope ≤ 2^-128`. -/
theorem sheetpan_classical128_pow_sound :
    classicalPowEnvelope sheetpanPowSpec 1024 ≤ Frac.twoNeg 128 := by
  decide +kernel

/-- **Exact query minimality**: one query fewer (`Q = 207` at `bit_vars = 28, pow_bits = 20`)
fails `Classical128` (`> 2^-128`). -/
theorem sheetpan_queries_208_minimal :
    ¬ classicalPowEnvelope ⟨⟨28, 3, 6, 207⟩, 20⟩ 1024 ≤ Frac.twoNeg 128 := by
  decide +kernel

/-- **Exact PoW sharpness**: one PoW bit fewer (`pow_bits = 19` at `bit_vars = 28, Q = 208`)
fails `Classical128` (`> 2^-128`). -/
theorem sheetpan_pow_required_for_q208 :
    ¬ classicalPowEnvelope ⟨⟨28, 3, 6, 208⟩, 19⟩ 1024 ≤ Frac.twoNeg 128 := by
  decide +kernel

/-- **Interactive PoW step soundness bound**: for `K ≤ 1024`,
`binPcsSoundnessErrorPow sheetpanBaseSpec 20 K ≤ 2^-184`. -/
theorem sheetpan_step_error_le_184 {K : Nat} (hK : K ≤ 1024) :
    binPcsSoundnessErrorPow sheetpanBaseSpec 20 K ≤ Frac.twoNeg 184 := by
  have hbridge := binPcsSoundnessErrorPow_le_rounds_mul_rbr sheetpanBaseSpec 20 K
  have hrbr : binPcsRbrErrorPow sheetpanBaseSpec 20 K ≤ Frac.twoNeg 192 :=
    Frac.le_trans (binPcsRbrErrorPow_mono_claims sheetpanBaseSpec 20 hK) sheetpan_rbr_error_le_192
  have hrounds : 3 + sheetpanBaseSpec.wordVars + 2 * sheetpanBaseSpec.totalFolds ≤ 256 :=
    rounds_lt_256 28 3 6 208 (by decide)
  have hmul : (⟨3 + sheetpanBaseSpec.wordVars + 2 * sheetpanBaseSpec.totalFolds, 1, Nat.one_pos⟩ : Frac) *
      binPcsRbrErrorPow sheetpanBaseSpec 20 K ≤ Frac.twoNeg 184 := by
    generalize binPcsRbrErrorPow sheetpanBaseSpec 20 K = e at hrbr ⊢
    obtain ⟨en, ed, hed⟩ := e
    rw [Frac.le_def] at hrbr ⊢
    change en * 2 ^ 192 ≤ 1 * ed at hrbr
    rw [Nat.one_mul] at hrbr
    change (3 + sheetpanBaseSpec.wordVars + 2 * sheetpanBaseSpec.totalFolds) * en * 2 ^ 184 ≤ 1 * (1 * ed)
    have h192 : en * (2 ^ 184 * 2 ^ 8) ≤ ed := by
      rw [← Nat.pow_add]
      exact hrbr
    have h192' : 2 ^ 8 * en * 2 ^ 184 ≤ ed := by
      have heq : 2 ^ 8 * en * 2 ^ 184 = en * (2 ^ 184 * 2 ^ 8) := by ac_rfl
      rw [heq]; exact h192
    have hc : (3 + sheetpanBaseSpec.wordVars + 2 * sheetpanBaseSpec.totalFolds) * en * 2 ^ 184 ≤
        2 ^ 8 * en * 2 ^ 184 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hrounds)
    rw [Nat.one_mul, Nat.one_mul]
    exact Nat.le_trans hc h192'
  exact Frac.le_trans hbridge hmul

end SheetpanParams

/-! ## Constructive Framed-XOF Collision Witness -/

section FramedXof

/-- Exact length-prefixed transcript framing matching `dsig_field::Transcript::absorb(label, data)`:
`le64(label.len) || label || le64(data.len) || data`. -/
def encodeFramed (label data : List Nat) : List Nat :=
  [label.length] ++ label ++ [data.length] ++ data

private theorem append_eq_of_length_eq {α : Type} :
    ∀ {a₁ a₂ b₁ b₂ : List α}, a₁ ++ b₁ = a₂ ++ b₂ → a₁.length = a₂.length → a₁ = a₂ ∧ b₁ = b₂
  | [], [], _, _, h, _ => ⟨rfl, h⟩
  | _ :: _, [], _, _, _, hl => by simp at hl
  | [], _ :: _, _, _, _, hl => by simp at hl
  | x :: a₁, y :: a₂, b₁, b₂, h, hl => by
    simp only [List.cons_append, List.cons.injEq] at h
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
    obtain ⟨ha, hb⟩ := append_eq_of_length_eq h.2 hl
    exact ⟨by rw [h.1, ha], hb⟩

/-- **Injectivity of framed XOF encoding (`encodeFramed_inj`)**:
two length-prefixed `(label, data)` frames with equal byte streams have identical `label` and `data`. -/
theorem encodeFramed_inj {l₁ d₁ l₂ d₂ : List Nat}
    (h : encodeFramed l₁ d₁ = encodeFramed l₂ d₂) : l₁ = l₂ ∧ d₁ = d₂ := by
  unfold encodeFramed at h
  simp only [List.cons_append, List.nil_append, List.cons.injEq] at h
  obtain ⟨hlenL, hrest⟩ := h
  rw [List.append_assoc, List.append_assoc] at hrest
  simp only [List.cons_append, List.nil_append] at hrest
  obtain ⟨hl, htail⟩ := append_eq_of_length_eq hrest hlenL
  simp only [List.cons.injEq] at htail
  exact ⟨hl, htail.2⟩

/-- Explicit constructive collision witness for a framed XOF oracle `Xof`. -/
structure FramedXofCollision {D : Type} (Xof : List Nat → D) where
  label₁ : List Nat
  data₁ : List Nat
  label₂ : List Nat
  data₂ : List Nat
  hne : (label₁, data₁) ≠ (label₂, data₂)
  heq : Xof (encodeFramed label₁ data₁) = Xof (encodeFramed label₂ data₂)

/-- **Constructive Framed-XOF Binding (`framed_xof_binding_or_collision`)**:
equal sponge outputs on framed inputs either have identical `(label, data)` OR constructively
produce a `FramedXofCollision` witness (no `Function.Injective Xof` assumed). -/
theorem framed_xof_binding_or_collision {D : Type} (Xof : List Nat → D)
    (l₁ d₁ l₂ d₂ : List Nat)
    (h : Xof (encodeFramed l₁ d₁) = Xof (encodeFramed l₂ d₂)) :
    (l₁ = l₂ ∧ d₁ = d₂) ∨ Nonempty (FramedXofCollision Xof) := by
  by_cases hpair : (l₁, d₁) = (l₂, d₂)
  · exact Or.inl ⟨(Prod.mk.inj hpair).1, (Prod.mk.inj hpair).2⟩
  · exact Or.inr ⟨⟨l₁, d₁, l₂, d₂, hpair, h⟩⟩

/-- **Negative control (`unframed_concat_allows_boundary_ambiguity`)**:
without length-prefixed framing, distinct `(label, data)` pairs collide before even entering the sponge,
whereas `encodeFramed` separates them cleanly. -/
theorem unframed_concat_allows_boundary_ambiguity :
    let l₁ : List Nat := [1]
    let d₁ : List Nat := [2, 3]
    let l₂ : List Nat := [1, 2]
    let d₂ : List Nat := [3]
    (l₁, d₁) ≠ (l₂, d₂) ∧ l₁ ++ d₁ = l₂ ++ d₂ ∧ encodeFramed l₁ d₁ ≠ encodeFramed l₂ d₂ := by
  decide

end FramedXof

/-! ## Self-Contained PoW + `binPcsVerifyAt` Opening Soundness for `dsig-sheetpan` -/

section SheetpanOpening

set_option exponentiation.threshold 4096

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

private theorem twoNeg_mul_binPcsSoundnessError_le (p : BinPcsSpec) (b K : Nat) :
    Frac.twoNeg b * binPcsSoundnessError p K ≤ binPcsSoundnessErrorPow p b K := by
  unfold binPcsSoundnessError binPcsSoundnessErrorPow
  let poly : Frac := ⟨K - 1 + 319 + 2 * p.wordVars + p.totalFolds * (2 + 2 ^ p.d0),
    binPcsFieldSize, binPcsFieldSize_pos⟩
  let qterm : Frac := (binPcsAgreement p.logInvRate) ^ p.queries
  change Frac.twoNeg b * (poly + qterm) ≤ poly + qterm * Frac.twoNeg b
  obtain ⟨pn, pd, hpd⟩ := poly
  obtain ⟨qn, qd, hqd⟩ := qterm
  rw [Frac.le_def]
  simp only [Frac.twoNeg]
  change (1 * (pn * qd + qn * pd)) * (pd * (qd * 2 ^ b)) ≤
    (pn * (qd * 2 ^ b) + (qn * 1) * pd) * (2 ^ b * (pd * qd))
  have hpow : 1 ≤ 2 ^ b := Nat.one_le_two_pow
  generalize (2 : Nat) ^ b = B at hpow ⊢
  have hmul : pn * qd ≤ pn * (qd * B) := by
    have : qd * 1 ≤ qd * B := Nat.mul_le_mul_left qd hpow
    simpa using Nat.mul_le_mul_left pn this
  have h1 : (pn * qd + qn * pd) * (pd * (qd * B)) ≤
      (pn * (qd * B) + qn * pd) * (pd * (qd * B)) :=
    Nat.mul_le_mul_right _ (Nat.add_le_add_right hmul _)
  have heq1 : (1 * (pn * qd + qn * pd)) * (pd * (qd * B)) =
      (pn * qd + qn * pd) * (pd * (qd * B)) := by simp
  have heq2 : (pn * (qd * B) + qn * pd) * (pd * (qd * B)) =
      (pn * (qd * B) + (qn * 1) * pd) * (B * (pd * qd)) := by
    simp only [Nat.mul_one]; ac_rfl
  rw [heq1, ← heq2]
  exact h1

/-- **Self-Contained `dsig-sheetpan` PoW + `binPcsVerifyAt` Soundness (`sheetpan_binPcs_pow_opening_sound`)**:
Over the joint coin space `AllCoinsPow = coinPairs (List.range (N * 2^20)) AllCoins` (`0 < N`,
independent `pow_bits = 20` PoW word and `BinPcs` verifier coins at `bit_vars = 28, log_inv_rate = 3, Q = 208`),
if any of the `≤ 1024` step claims is false on the committed word table `wTable` and no Merkle/XOF
collision occurred, then the joint PoW + `binPcsVerifyAt` verifier accepts on at most a
`binPcsSoundnessErrorPow sheetpanBaseSpec 20 claims.length ≤ 2^-184` fraction of `AllCoinsPow`. -/
theorem sheetpan_binPcs_pow_opening_sound
    (N : Nat) (hN : 0 < N)
    (wTable : Nat → GF2_64) (claims : List (Claim BinExt320)) (hK : claims.length ≤ 1024)
    (hclLen : ∀ cl ∈ claims, cl.1.length = 6 + sheetpanBaseSpec.wordVars)
    (laneEvals : Nat → Nat → BinExt320)
    (ringP : BinExt320 → BinExt320 → List BinExt320 → UniPoly BinExt320)
    (pEvalOf : BinExt320 → BinExt320 → List BinExt320 → BinExt320)
    (Tsum : BinExt320 → BinExt320 → List BinExt320 → BinExt320)
    (Gring : BinExt320 → BinExt320 → List BinExt320 → UniPoly BinExt320)
    (wEval : BinExt320 → BinExt320 → List BinExt320 → BinExt320)
    (trueP : List BinExt320 → BinExt320)
    (hT0 : ∀ η α, Tsum η α [] =
      query 320 (2 ^ sheetpanBaseSpec.wordVars)
        (fun k y => extBit (combinedHiWeight sheetpanBaseSpec.wordVars claims η y) k)
        (fun y => ofLimb0 (wTable y)) α)
    (hTfin : ∀ η α rPrime, rPrime.length = sheetpanBaseSpec.wordVars →
      Tsum η α rPrime = mul (trueP rPrime) (wEval η α rPrime))
    (hGring : ∀ η α pref r, pref.length < sheetpanBaseSpec.wordVars →
      (Gring η α pref).eval r = Tsum η α (pref ++ [r]))
    (hGdeg : ∀ η α pref, pref.length < sheetpanBaseSpec.wordVars →
      (Gring η α pref).coeffs.length ≤ 3)
    (hGsum : ∀ η α pref, pref.length < sheetpanBaseSpec.wordVars →
      Tsum η α pref = add (Tsum η α (pref ++ [zero])) (Tsum η α (pref ++ [one])))
    (baseFoldAccepts : BinExt320 → BinExt320 → List BinExt320 → BinExt320 → List BinExt320 →
      List Nat → Bool)
    (merkleCollision : Prop)
    (hbf : ∀ η α, BCIKS20_UniqueDecodingBaseFoldSound sheetpanBaseSpec
      (baseFoldAccepts η α) trueP merkleCollision)
    (hfalse : ∃ cl ∈ claims, ¬ cl.Holds (committedBitTable wTable))
    (hnocoll : ¬ merkleCollision) :
    let p := sheetpanBaseSpec
    let S := BinExt320.elems
    let AllCoins := coinPairs (coinPairs S S)
      (coinPairs (tuples S p.wordVars) (coinPairs (tuples S p.totalFolds) (words p.numFibers p.queries)))
    let Sw := List.range (N * 2 ^ 20)
    let AllCoinsPow := coinPairs Sw AllCoins
    let accPow := AllCoinsPow.filter fun c =>
      (c.1 % 2 ^ 20 == 0) &&
      binPcsVerifyAt p claims laneEvals ringP pEvalOf wEval baseFoldAccepts
        c.2.1.1 c.2.1.2 c.2.2.1 c.2.2.2.1 c.2.2.2.2
    Frac.ofDiv accPow.length AllCoinsPow.length ≤ Frac.twoNeg 184 := by
  intro p S AllCoins Sw AllCoinsPow accPow
  have hsound := binPcs_opening_sound p wTable claims hclLen laneEvals ringP pEvalOf Tsum Gring
    wEval trueP hT0 hTfin hGring hGdeg hGsum baseFoldAccepts merkleCollision hbf hfalse hnocoll
  let qAcc := fun c : (BinExt320 × BinExt320) × (List BinExt320 × (List BinExt320 × List Nat)) =>
    binPcsVerifyAt p claims laneEvals ringP pEvalOf wEval baseFoldAccepts
      c.1.1 c.1.2 c.2.1 c.2.2.1 c.2.2.2
  have hprod : accPow.length = N * (AllCoins.filter qAcc).length := by
    have h1 := pow_query_product_count Sw AllCoins (fun w => w % 2 ^ 20 == 0) qAcc
    have h2 := pow_pass_count N 20
    simpa [accPow, AllCoinsPow, Sw, h2] using h1
  have hlen : AllCoinsPow.length = (N * 2 ^ 20) * AllCoins.length := by
    simp [AllCoinsPow, Sw, length_coinPairs]
  have hApos : 0 < AllCoins.length := by
    change 0 < (coinPairs (coinPairs S S)
      (coinPairs (tuples S p.wordVars) (coinPairs (tuples S p.totalFolds) (words p.numFibers p.queries)))).length
    rw [length_coinPairs, length_coinPairs, length_coinPairs, length_coinPairs,
      length_tuples_eq, length_tuples_eq, length_words]
    have hSlen : S.length = 2 ^ 320 := BinExt320.length_elems
    rw [hSlen]
    have h2pos : 0 < 2 := Nat.zero_lt_succ 1
    have hQpos : 0 < 2 ^ 320 := Nat.pow_pos h2pos
    have hfib : 0 < p.numFibers ^ p.queries := Nat.pow_pos (Nat.pow_pos h2pos)
    exact Nat.mul_pos (Nat.mul_pos hQpos hQpos)
      (Nat.mul_pos (Nat.pow_pos hQpos)
        (Nat.mul_pos (Nat.pow_pos hQpos) hfib))
  have hfrac : Frac.ofDiv accPow.length AllCoinsPow.length ≤
      Frac.twoNeg 20 * Frac.ofDiv (AllCoins.filter qAcc).length AllCoins.length := by
    rw [hprod, hlen]
    exact frac_ofDiv_pow_scale N (2 ^ 20) (AllCoins.filter qAcc).length AllCoins.length
      hN (Nat.pow_pos (Nat.zero_lt_succ 1)) hApos
  have hstep1 : Frac.twoNeg 20 * Frac.ofDiv (AllCoins.filter qAcc).length AllCoins.length ≤
      Frac.twoNeg 20 * binPcsSoundnessError p claims.length :=
    frac_mul_le_mul (Frac.le_refl _) hsound
  have hstep2 := twoNeg_mul_binPcsSoundnessError_le p 20 claims.length
  have hstep3 := sheetpan_step_error_le_184 hK
  exact Frac.le_trans hfrac (Frac.le_trans hstep1 (Frac.le_trans hstep2 hstep3))

/-- **Explicit `Q`-query union bound (`sheetpan_q_query_union_bound`)**:
Over `Q_ro` RO queries across `H + 1` IVC heights with digest space `N`, if each step query has
RBR error `≤ ε`, the combined failure budget `(H + 1) * Q_ro * ε + 4 * Q_ro^2 / 2^400` satisfies
the explicit algebraic bound, and for single-step `H = 0, Q_ro = 2^64` matches `classicalPowEnvelope ≤ 2^-128`. -/
theorem sheetpan_q_query_union_bound (H Q_ro : Nat) (hQ : Q_ro ≤ 2 ^ 64) :
    (⟨Q_ro, 1, Nat.one_pos⟩ : Frac) * binPcsRbrErrorPow sheetpanBaseSpec 20 1024 +
      ⟨4 * Q_ro ^ 2, 2 ^ 400, Nat.two_pow_pos 400⟩ ≤ Frac.twoNeg 128 ∧
    (⟨(H + 1) * Q_ro, 1, Nat.one_pos⟩ : Frac) * binPcsRbrErrorPow sheetpanBaseSpec 20 1024 ≤
      (⟨H + 1, 1, Nat.one_pos⟩ : Frac) * Frac.twoNeg 128 := by
  constructor
  · have h1 : (⟨Q_ro, 1, Nat.one_pos⟩ : Frac) * binPcsRbrErrorPow sheetpanBaseSpec 20 1024 ≤
        (⟨2 ^ 64, 1, Nat.one_pos⟩ : Frac) * binPcsRbrErrorPow sheetpanBaseSpec 20 1024 := by
      have : (⟨Q_ro, 1, Nat.one_pos⟩ : Frac) ≤ ⟨2 ^ 64, 1, Nat.one_pos⟩ := by
        rw [Frac.le_def]; exact Nat.mul_le_mul_right 1 hQ
      exact frac_mul_le_mul this (Frac.le_refl _)
    have h2 : (⟨4 * Q_ro ^ 2, 2 ^ 400, Nat.two_pow_pos 400⟩ : Frac) ≤
        ⟨4 * (2 ^ 64) ^ 2, 2 ^ 400, Nat.two_pow_pos 400⟩ := by
      rw [Frac.le_def]
      apply Nat.mul_le_mul_right
      apply Nat.mul_le_mul_left
      exact Nat.pow_le_pow_left hQ 2
    have hcl : (⟨2 ^ 64, 1, Nat.one_pos⟩ : Frac) * binPcsRbrErrorPow sheetpanBaseSpec 20 1024 +
        ⟨4 * (2 ^ 64) ^ 2, 2 ^ 400, Nat.two_pow_pos 400⟩ ≤ Frac.twoNeg 128 :=
      sheetpan_classical128_pow_sound
    exact Frac.le_trans (Frac.add_le_add h1 h2) hcl
  · have hrbr := sheetpan_rbr_error_le_192
    generalize binPcsRbrErrorPow sheetpanBaseSpec 20 1024 = e at hrbr ⊢
    obtain ⟨en, ed, hed⟩ := e
    rw [Frac.le_def] at hrbr ⊢
    change en * 2 ^ 192 ≤ 1 * ed at hrbr
    rw [Nat.one_mul] at hrbr
    change ((H + 1) * Q_ro * en) * (1 * 2 ^ 128) ≤ ((H + 1) * 1) * (1 * ed)
    have h192 : en * (2 ^ 64 * 2 ^ 128) ≤ ed := by
      rw [← Nat.pow_add]
      exact hrbr
    have h192' : 2 ^ 64 * en * 2 ^ 128 ≤ ed := by
      have heq : 2 ^ 64 * en * 2 ^ 128 = en * (2 ^ 64 * 2 ^ 128) := by ac_rfl
      rw [heq]; exact h192
    have hq : Q_ro * en * 2 ^ 128 ≤ 2 ^ 64 * en * 2 ^ 128 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hQ)
    have hstep : Q_ro * en * 2 ^ 128 ≤ ed := Nat.le_trans hq h192'
    have hmul := Nat.mul_le_mul_left (H + 1) hstep
    have hlhs : ((H + 1) * Q_ro * en) * (1 * 2 ^ 128) = (H + 1) * (Q_ro * en * 2 ^ 128) := by
      rw [Nat.one_mul]; ac_rfl
    have hrhs : ((H + 1) * 1) * (1 * ed) = (H + 1) * ed := by
      rw [Nat.one_mul, Nat.mul_one]
    rw [hlhs, hrhs]
    exact hmul

end SheetpanOpening

/--
info: [IACR-AUDIT PASS] Dsig.Spine.binPcsSoundnessErrorPow_le_rounds_mul_rbr | axioms: [Classical.choice, Quot.sound, propext] | vacuity: clean | prop_hyps: 0 | pred_hyps: [none]
[IACR-AUDIT PASS] Dsig.Spine.sheetpan_rbr_error_le_192 | axioms: [none] | vacuity: clean | prop_hyps: 0 | pred_hyps: [none]
[IACR-AUDIT PASS] Dsig.Spine.sheetpan_classical128_pow_sound | axioms: [none] | vacuity: clean | prop_hyps: 0 | pred_hyps: [none]
[IACR-AUDIT PASS] Dsig.Spine.sheetpan_queries_208_minimal | axioms: [none] | vacuity: clean | prop_hyps: 0 | pred_hyps: [none]
[IACR-AUDIT PASS] Dsig.Spine.sheetpan_pow_required_for_q208 | axioms: [none] | vacuity: clean | prop_hyps: 0 | pred_hyps: [none]
[IACR-AUDIT PASS] Dsig.Spine.sheetpan_step_error_le_184 | axioms: [Classical.choice, Quot.sound, propext] | vacuity: clean | prop_hyps: 1 | pred_hyps: [none]
[IACR-AUDIT PASS] Dsig.Spine.encodeFramed_inj | axioms: [Classical.choice, Quot.sound, propext] | vacuity: clean | prop_hyps: 1 | pred_hyps: [Dsig.Spine.encodeFramed]
[IACR-AUDIT PASS] Dsig.Spine.framed_xof_binding_or_collision | axioms: [none] | vacuity: clean | prop_hyps: 1 | pred_hyps: [Dsig.Spine.encodeFramed, param:Xof]
[IACR-AUDIT PASS] Dsig.Spine.unframed_concat_allows_boundary_ambiguity | axioms: [none] | vacuity: clean | prop_hyps: 0 | pred_hyps: [none]
[IACR-AUDIT PASS] Dsig.Spine.sheetpan_binPcs_pow_opening_sound | axioms: [Classical.choice, Quot.sound, propext] | vacuity: clean | prop_hyps: 11 | pred_hyps: [Dsig.Crypto.RingSwitchSubfield.ofLimb0, Dsig.Crypto.RingSwitchSubfield.query, Dsig.Piop.UniPoly.eval, Dsig.Spine.BCIKS20_UniqueDecodingBaseFoldSound, Dsig.Spine.BinPcsSpec.wordVars, Dsig.Spine.Claim.Holds, Dsig.Spine.combinedHiWeight, Dsig.Spine.committedBitTable, Dsig.Spine.extBit, param:Gring, param:Tsum, param:baseFoldAccepts, param:merkleCollision, param:trueP, param:wEval, param:wTable]
[IACR-AUDIT PASS] Dsig.Spine.sheetpan_q_query_union_bound | axioms: [propext] | vacuity: clean | prop_hyps: 1 | pred_hyps: [none]
-/
#guard_msgs in
#audit_iacr_theorems [
  binPcsSoundnessErrorPow_le_rounds_mul_rbr,
  sheetpan_rbr_error_le_192,
  sheetpan_classical128_pow_sound,
  sheetpan_queries_208_minimal,
  sheetpan_pow_required_for_q208,
  sheetpan_step_error_le_184,
  encodeFramed_inj,
  framed_xof_binding_or_collision,
  unframed_concat_allows_boundary_ambiguity,
  sheetpan_binPcs_pow_opening_sound,
  sheetpan_q_query_union_bound
]

end Dsig.Spine
