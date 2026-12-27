import Dsig.Verifier.IntMulCBitRun

/-! # The compiled receiver's `Ω~(ρ_w)`

`IntMulC.omegaAt` pushes, run by run and group by group, a running sum whose last entry the
receiver checks against the segment gather's last claim. This module proves that, at the model
instance, that sum is the multilinear extension at `ρ_w` of `Runs.omega` of `Plan.segRuns`: the
value `Plan.bitPhase`'s `segFinal` reads.

* `omega_mle`: for any words and runs, `Ω~(ρ_w)` is the sum over runs, words and rows of
  `w~_(ρ,u)(θ) eq(pt_ρ, y) eq(ρ_w, rd ρ y u)` (the reads below `2^m`).
* `segOmega_mle`: for a plan, the same sum taken group by group, run by run (`runVal`).
* `decode_OK`: the statement's plan satisfies `Plan.OK` when its words pass `planOk`.
-/

namespace Dsig.Verifier.IntMulCOmegaRun

open Dsig.Spine.IntMulSound Dsig.Piop CommRingOps LawfulCommRing
open Dsig.Verifier.IntMulCSound Dsig.Verifier.IntMulCRun Dsig.Verifier.IntMulCTreeRun
open Dsig.Verifier.IntMulCBatchRun Dsig.Verifier.IntMulCWords Dsig.Verifier.IntMulCDyn
open Dsig.Verifier.IntMulCRootRun Dsig.Verifier.IntMulCColRun Dsig.Verifier.IntMulCColPhase
open Dsig.Verifier.IntMulCBitRun
open Dsig.BinField (sqIter npow)
open Dsig.Piop.Twist

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! ## `Ω~(ρ_w)` as a sum over the runs -/

section Spec

variable {R : Type} [LawfulIntegralDomain R] [DecidableEq R]

theorem sum_mul_sum (v : Nat → R) (φ : Nat → Nat → R) (N K : Nat) :
    sumTo (fun w => mul (v w) (sumTo (fun i => φ i w) K)) N
      = sumTo (fun i => sumTo (fun w => mul (v w) (φ i w)) N) K := by
  have h : ∀ w, mul (v w) (sumTo (fun i => φ i w) K) = sumTo (fun i => mul (v w) (φ i w)) K :=
    fun w => (sumTo_mul_left' _ _ _).symm
  simp only [h]
  exact sumTo_comm (fun w i => mul (v w) (φ i w)) N K

theorem sum_ind (v : Nat → R) (a : Nat) (c : R) (N : Nat) (ha : a < N) :
    sumTo (fun w => mul (v w) (if a = w then c else zero)) N = mul (v a) c := by
  rw [← sumTo_ite_eq (fun w => mul (v w) c) a N ha]
  apply sumTo_congr
  intro w _
  by_cases h : a = w
  · subst h; rw [ite_eq_left rfl, ite_eq_left rfl]
  · rw [ite_eq_right h, ite_eq_right (Ne.symm h), LawfulCommRing.mul_zero]

/-- **`Ω~(ρ_w)` is a sum over the runs**: with every read below `2^m`, the extension of
`Runs.omega` at `ρ_w` is `Σ_ρ Σ_u w~_(ρ,u)(θ) Σ_y eq(pt_ρ, y) eq(ρ_w, rd ρ y u)`. -/
theorem omega_mle {X : Type} (G : Words) (A : Runs X R) (x : X) (η : R) (θ ρw : List R)
    (hρ : ρw.length = G.m)
    (hok : ∀ ρ, ρ < G.M → ∀ y, y < G.count ρ → ∀ u, u < G.W ρ → G.rd ρ y u < 2 ^ G.m) :
    mle (A.omega G x η θ) ρw = sumTo (fun ρ => sumTo (fun u => mul (mle (A.wTab x η ρ u) θ)
      (sumTo (fun y => mul (eqTab (A.pts x ρ) y) (eqTab ρw (G.rd ρ y u))) (G.count ρ))) (G.W ρ)) G.M := by
  rw [← sum_eq_mul_eq_mle, hρ]
  unfold Runs.omega
  rw [sum_mul_sum]
  apply sumTo_congr
  intro ρ hρM
  rw [sum_mul_sum]
  apply sumTo_congr
  intro u hu
  rw [sum_mul_sum, ← sumTo_mul_left']
  apply sumTo_congr
  intro y hy
  rw [sum_ind _ _ _ _ (hok ρ hρM y hy u hu), mul_comm (eqTab ρw _), mul_assoc]

variable (P : Plan) (gen : R)

/-- Run `r` of group `g`'s part of `Ω~(ρ_w)`: `Σ_u w~_u(θ) Σ_x eq(pt, x) eq(ρ_w, rd r x u)`, the
word weights those of `Plan.segRuns` (`η` to the run's claim, its coefficients), the rows those of
the group. -/
def runVal (y : LeafC R) (η : R) (θ ρw : List R) (g r : Nat) : R :=
  sumTo (fun u => mul (mle (fun j => mul (npow η (P.segGrp g r)) (P.segCoef gen y g r (j + 64 * u))) θ)
    (sumTo (fun x => mul (eqTab (P.segPts y g r) x) (eqTab ρw ((P.grp g).rd r x u))) (P.grp g).count))
    ((P.grp g).W r)

/-- **`Ω~(ρ_w)` of the plan's segment, group by group and run by run.** -/
theorem segOmega_mle (hP : P.OK) (seg : Nat → BitVec 64) (y : LeafC R) (η : R) (θ ρw : List R)
    (hρ : ρw.length = P.m) :
    mle ((P.segRuns gen).omega (P.words seg) y η θ) ρw
      = sumTo (fun g => sumTo (fun r => runVal P gen y η θ ρw g r) (P.Mg g)) P.G := by
  rw [omega_mle _ _ _ _ _ _ hρ fun ρ hρ' y hy u hu => ((P.words_ok hP seg) ρ hρ').2 y u hy hu]
  show sumTo _ (blockOff P.Mg P.G) = _
  rw [sumTo_blocks]
  apply sumTo_congr
  intro g hg
  apply sumTo_congr
  intro r hr
  have hb : P.runOf (blockOff P.Mg g + r) = (g, r) := blockOf_off _ _ _ _ hg hr
  unfold Runs.wTab
  simp only [Plan.words, Plan.segRuns, hb]
  rfl

end Spec

/-! ## The statement's plan is `Plan.OK` -/

section Ok

variable (w : UInt64 → UInt64) (o : Nat)

theorem runOff_succ (ρ : Nat) : runOff w o (ρ + 1) = runOff w o ρ + IntMulCDyn.wordsOf (runBits w o ρ) := by
  rw [runOff_eq_blockOff, runOff_eq_blockOff]; rfl

/-- A run's words lie in its row: `runOff ρ + W ρ ≤ rowW` for every run of the group. -/
theorem runOff_le (ρ : Nat) (hρ : ρ < 2 * wd w (o + 1) + wd w (o + 2)) :
    runOff w o ρ + IntMulCDyn.wordsOf (runBits w o ρ) ≤ rowW w o := by
  rw [← runOff_succ, runOff_eq_blockOff, rowW, runOff_eq_blockOff]
  exact blockOff_mono _ hρ

/-- `hi 2^(s+i) + a 2^s + b < 2^m` for `hi < 2^(m-s-i)`, `a < 2^i`, `b < 2^s`, `s + i ≤ m`. -/
theorem strided_lt (hi a b s i m : Nat) (hhi : hi < 2 ^ (m - s - i)) (ha : a < 2 ^ i) (hb : b < 2 ^ s)
    (hm : s + i ≤ m) : hi * 2 ^ (s + i) + a * 2 ^ s + b < 2 ^ m := by
  have h1 : a * 2 ^ s + b < 2 ^ (s + i) := by
    have := Nat.mul_le_mul_right (2 ^ s) (show a + 1 ≤ 2 ^ i from ha)
    rw [Nat.add_mul, Nat.one_mul, ← Nat.pow_add, Nat.add_comm i s] at this; omega
  have h2 := Nat.mul_le_mul_right (2 ^ (s + i)) (show hi + 1 ≤ 2 ^ (m - s - i) from hhi)
  rw [Nat.add_mul, Nat.one_mul, ← Nat.pow_add, show m - s - i + (s + i) = m by omega] at h2
  omega

theorem shape_ok (n m : Nat) (h : GrpOk w n m o) : (shapeAt w o).OK n m := by
  have hM : ∀ ρ, ρ < (shapeAt w o).M → ρ < 2 * wd w (o + 1) + wd w (o + 2) := by
    intro ρ hρ; unfold Shape.M at hρ; rw [shape_K, shape_J] at hρ; exact hρ
  have hW : ∀ ρ, (shapeAt w o).W ρ = IntMulCDyn.wordsOf (runBits w o ρ) := fun ρ => by
    unfold Shape.W; rw [shape_bits]; rfl
  rcases h.rows with ⟨hk, hc, _, hrd⟩ | ⟨hk, hs, hin, hsi, hP, hcnt, hhi, _, _, hrd⟩
  · refine ⟨hc, fun ρ hρ x hx u hu => ?_⟩
    rw [hW] at hu
    have hle := runOff_le w o ρ (hM ρ hρ)
    rw [shape_count] at hx
    rw [shape_rd]
    unfold rdAt
    rw [ite_eq_left hk]
    have := Nat.mul_le_mul_right (rowW w o) (show x + 1 ≤ wd w o from hx)
    rw [Nat.add_mul, Nat.one_mul] at this
    have h' := hrd (x * rowW w o + (runOff w o ρ + u)) (by omega)
    rwa [← Nat.add_assoc] at h'
  · refine ⟨?_, fun ρ hρ x hx u hu => ?_⟩
    · rw [shape_count, hcnt]
      have := Nat.mul_le_mul_right (2 ^ wd w (o + 6)) hP
      rw [← Nat.pow_add, Nat.sub_add_cancel hin] at this; exact this
    rw [hW] at hu
    have hle := runOff_le w o ρ (hM ρ hρ)
    rw [shape_count, hcnt] at hx
    rw [shape_rd]
    unfold rdAt
    rw [ite_eq_right (by omega)]
    dsimp only
    have hp : x / 2 ^ wd w (o + 6) < wd w (o + 8) := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hx)
    have := Nat.mul_le_mul_right (rowW w o) (show x / 2 ^ wd w (o + 6) + 1 ≤ wd w (o + 8) from hp)
    rw [Nat.add_mul, Nat.one_mul] at this
    have h' := hrd (x / 2 ^ wd w (o + 6) * rowW w o + (runOff w o ρ + u)) (by omega)
    rw [← Nat.add_assoc] at h'
    exact strided_lt _ _ _ _ _ _ hhi (Nat.mod_lt _ (Nat.two_pow_pos _)) h' hsi

/-- **The statement's plan is `Plan.OK`**: every group's rows fit `2^n` and every read is a word
of the segment, when the words pass `planOk` (`planOk_words`). -/
theorem decode_OK (hW : WordsOk w) : (decode w).OK := by
  intro g hg
  rw [decode_G] at hg
  rw [decode_grp w g hg]
  exact shape_ok w _ _ _ (hW.grp g hg)

end Ok

/-! ## The compiled run accessors -/

section Bridges

variable {F : Type} [LawfulIntegralDomain F] [DecidableEq F] {env : Env F}

theorem u_mod2 (a : Nat) (ha : a < 2 ^ 64) : (UInt64.ofNat a % 2 == 0) = decide (a % 2 = 0) := by
  have : UInt64.ofNat a % 2 = UInt64.ofNat (a % 2) := by
    apply UInt64.toNat_inj.1; rw [UInt64.toNat_mod, u_ofNat ha, u_ofNat (by omega)]; rfl
  rw [this, u_beq0 _ (by omega)]

theorem u_div2 (a : Nat) (ha : a < 2 ^ 64) : UInt64.ofNat a / 2 = UInt64.ofNat (a / 2) := by
  apply UInt64.toNat_inj.1; rw [UInt64.toNat_div, u_ofNat ha, u_ofNat (by omega)]; rfl

theorem u_two (b : Nat) : (2 : UInt64) * UInt64.ofNat b = UInt64.ofNat (2 * b) := by
  rw [UInt64.ofNat_mul]; rfl

theorem u_lt2 (a b : Nat) (ha : a < 2 ^ 64) (hb : 2 * b < 2 ^ 64) :
    (UInt64.ofNat a < 2 * UInt64.ofNat b) = (a < 2 * b) := by
  rw [u_two, ofNat_lt _ _ ha hb]

theorem u_sub2 (a b : Nat) (h : 2 * b ≤ a) : UInt64.ofNat a - 2 * UInt64.ofNat b = UInt64.ofNat (a - 2 * b) := by
  rw [u_two, UInt64.ofNat_sub h]

/-- The three kinds of run: `a_k` at `2 k`, `b_k` at `2 k + 1`, `c_j` at `2 K + j`. -/
theorem run_cases (K J r : Nat) (hr : r < 2 * K + J) :
    (∃ k, k < K ∧ r = 2 * k) ∨ (∃ k, k < K ∧ r = 2 * k + 1) ∨ (∃ j, j < J ∧ r = 2 * K + j) := by
  by_cases h : r < 2 * K
  · by_cases h2 : r % 2 = 0
    · exact Or.inl ⟨r / 2, by omega, by omega⟩
    · exact Or.inr (Or.inl ⟨r / 2, by omega, by omega⟩)
  · exact Or.inr (Or.inr ⟨r - 2 * K, by omega, by omega⟩)

variable (o : Nat) (hR : RecOk env.w o)
include hR

theorem runBits_at (r : Nat) (hr : r < 2 * wd env.w (o + 1) + wd env.w (o + 2)) :
    IntMulC.runBits (Model env) (UInt64.ofNat o) (UInt64.ofNat r) = UInt64.ofNat (runBits env.w o r) := by
  have hK := hR.K_lt; have hJ := hR.J_lt
  unfold IntMulC.runBits
  rw [kOf_at]
  rcases run_cases _ _ r hr with ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩ | ⟨j, hj, rfl⟩
  · rw [ite_eq_left (by rw [u_lt2 _ _ (by omega) (by omega)]; omega),
      ite_eq_left (by rw [u_mod2 _ (by omega)]; simp), u_div2 _ (by omega), show 2 * k / 2 = k by omega,
      prodAt_at, laOf_at, runBits_a env.w o k hk]; rfl
  · rw [ite_eq_left (by rw [u_lt2 _ _ (by omega) (by omega)]; omega),
      ite_eq_right (by rw [u_mod2 _ (by omega)]; simp), u_div2 _ (by omega),
      show (2 * k + 1) / 2 = k by omega, prodAt_at, lbOf_at, runBits_b env.w o k hk]; rfl
  · rw [ite_eq_right (by rw [u_lt2 _ _ (by omega) (by omega)]; omega), u_sub2 _ _ (by omega),
      show 2 * wd env.w (o + 1) + j - 2 * wd env.w (o + 1) = j by omega, linAt_at, lcOf_at, runBits_c env.w o j hj]; rfl

theorem runOff_at (r : Nat) (hr : r < 2 * wd env.w (o + 1) + wd env.w (o + 2)) :
    IntMulC.runOff (Model env) (UInt64.ofNat o) (UInt64.ofNat r) = UInt64.ofNat (runOff env.w o r) := by
  have hK := hR.K_lt; have hJ := hR.J_lt
  unfold IntMulC.runOff IntMulC.cOffIn
  rw [kOf_at]
  rcases run_cases _ _ r hr with ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩ | ⟨j, hj, rfl⟩
  · rw [ite_eq_left (by rw [u_lt2 _ _ (by omega) (by omega)]; omega),
      ite_eq_left (by rw [u_mod2 _ (by omega)]; simp), u_div2 _ (by omega), show 2 * k / 2 = k by omega,
      abWords_at o k hR (by omega), runOff_ab env.w o k (by omega), UInt64.add_zero]
  · have h1 := hR.la k hk
    unfold laN at h1
    rw [ite_eq_left (by rw [u_lt2 _ _ (by omega) (by omega)]; omega),
      ite_eq_right (by rw [u_mod2 _ (by omega)]; simp), u_div2 _ (by omega),
      show (2 * k + 1) / 2 = k by omega, abWords_at o k hR (by omega), prodAt_at, laOf_at,
      wordsOf_eq _ (by omega), ← UInt64.ofNat_add, runOff_succ, runOff_ab env.w o k (by omega),
      runBits_a env.w o k hk]; rfl
  · rw [ite_eq_right (by rw [u_lt2 _ _ (by omega) (by omega)]; omega), u_sub2 _ _ (by omega),
      show 2 * wd env.w (o + 1) + j - 2 * wd env.w (o + 1) = j by omega,
      abWords_at o _ hR (Nat.le_refl _), lcSum_at o j hR (by omega), ← UInt64.ofNat_add,
      runOff_c env.w o j (by omega)]

end Bridges

/-! ## One run's word weights -/

section Weights

variable {F : Type} [LawfulIntegralDomain F] [DecidableEq F] {env : Env F}

variable (env) in
/-- What a run's weights and its gather read from the scratch list `s`, at the positions the
receiver computes: `θ`, the powers of `η`, `ρ_w`, `r2`, both batches' leaf points (`lp0`, `lp1`)
and the column weights `W_c(r2)`. -/
structure Reads (y : LeafC F) (η : F) (θ ρw : List F) (thN epN rwN r2N wcN : Nat) (lp0 lp1 : Nat → Nat)
    (s : List F) : Prop where
  th : thN + 6 ≤ s.length ∧ vec s thN 6 = θ
  ep : epN + (2 * (decode env.w).K + 2 * (decode env.w).G + 1) ≤ s.length ∧
    ∀ q, q < 2 * (decode env.w).K + 2 * (decode env.w).G + 1 → s.getD (epN + q) zero = npow η q
  rw : rwN + (decode env.w).m ≤ s.length ∧ vec s rwN (decode env.w).m = ρw
  r2 : r2N + (decode env.w).n ≤ s.length ∧ vec s r2N (decode env.w).n = lcR2 y
  l1 : ∀ k, k < (decode env.w).K → lp1 k + ((decode env.w).n + (decode env.w).d1 k) ≤ s.length ∧
    vec s (lp1 k) ((decode env.w).n + (decode env.w).d1 k) = (y.1.2.2 k).1
  l0 : ∀ t, t < 2 * (decode env.w).G → lp0 t + ((decode env.w).n + (decode env.w).d0 t) ≤ s.length ∧
    vec s (lp0 t) ((decode env.w).n + (decode env.w).d0 t) = ((lcBt0 y).2.2 t).1
  wc : wcN + (decode env.w).LB ≤ s.length ∧
    ∀ c, c < (decode env.w).LB → s.getD (wcN + c) zero = (decode env.w).wB y c

theorem Reads.mono {y : LeafC F} {η : F} {θ ρw : List F} {thN epN rwN r2N wcN : Nat} {lp0 lp1 : Nat → Nat}
    {s s' : List F} (h : Reads env y η θ ρw thN epN rwN r2N wcN lp0 lp1 s) (hp : s <+: s') :
    Reads env y η θ ρw thN epN rwN r2N wcN lp0 lp1 s' := by
  have hl := hp.length_le
  refine ⟨⟨by have := h.th.1; omega, by rw [vec_pre hp h.th.1, h.th.2]⟩,
    ⟨by have := h.ep.1; omega, fun q hq => by rw [getD_pre hp (by have := h.ep.1; omega), h.ep.2 q hq]⟩,
    ⟨by have := h.rw.1; omega, by rw [vec_pre hp h.rw.1, h.rw.2]⟩,
    ⟨by have := h.r2.1; omega, by rw [vec_pre hp h.r2.1, h.r2.2]⟩,
    fun k hk => ⟨by have := (h.l1 k hk).1; omega, by rw [vec_pre hp (h.l1 k hk).1, (h.l1 k hk).2]⟩,
    fun t ht => ⟨by have := (h.l0 t ht).1; omega, by rw [vec_pre hp (h.l0 t ht).1, (h.l0 t ht).2]⟩,
    ⟨by have := h.wc.1; omega, fun c hc => by rw [getD_pre hp (by have := h.wc.1; omega), h.wc.2 c hc]⟩⟩

variable (env) in
/-- Word `u`'s weight of run `r` of group `g`: `w~_u(θ)` of `Plan.segRuns`. -/
noncomputable def wts (y : LeafC F) (η : F) (θ : List F) (g r u : Nat) : F :=
  mle (fun j => mul (npow η ((decode env.w).segGrp g r)) ((decode env.w).segCoef env.g y g r (j + 64 * u))) θ

variable (hW : WordsOk env.w)
include hW

theorem runBits_g (g : Nat) (hg : g < (decode env.w).G) (r : Nat) (hr : r < ((decode env.w).grp g).M) :
    IntMulC.runBits (Model env) (IntMulC.grp (Model env) (UInt64.ofNat g)) (UInt64.ofNat r)
      = UInt64.ofNat (((decode env.w).grp g).bits r) := by
  have hG := hg; rw [decode_G] at hG
  unfold Shape.M at hr; rw [K_g (env := env) g hg, J_g (env := env) g hg] at hr
  rw [grp_at, runBits_at _ (recOk hW g hg) r hr, decode_grp _ g hG, shape_bits]

theorem runOff_g (g : Nat) (hg : g < (decode env.w).G) (r : Nat) (hr : r < ((decode env.w).grp g).M) :
    IntMulC.runOff (Model env) (IntMulC.grp (Model env) (UInt64.ofNat g)) (UInt64.ofNat r)
      = UInt64.ofNat (runOff env.w (grpAt env.w g) r) := by
  unfold Shape.M at hr; rw [K_g (env := env) g hg, J_g (env := env) g hg] at hr
  rw [grp_at, runOff_at _ (recOk hW g hg) r hr]

omit hW in
theorem prodOf_kOff (g k : Nat) (hg : g < (decode env.w).G) (hk : k < ((decode env.w).grp g).K) :
    (decode env.w).prodOf ((decode env.w).kOff g + k) = (g, k) :=
  blockOf_off _ _ _ _ hg hk

variable {y : LeafC F} {η : F} {θ ρw : List F} {thN epN rwN r2N wcN : Nat} {lp0 lp1 : Nat → Nat}
  (sb0 sb1 : UInt64)
  (hs0 : ∀ t, t < 2 * (decode env.w).G → IntMulC.leafPt sb0 (IntMulC.nOf (Model env)) (2 * IntMulC.gOf (Model env))
    (IntMulC.dMax (Model env) false) (UInt64.ofNat t) = UInt64.ofNat (lp0 t))
  (hs1 : ∀ k, k < (decode env.w).K → IntMulC.leafPt sb1 (IntMulC.nOf (Model env)) (IntMulC.kTot (Model env))
    (IntMulC.dMax (Model env) true) (UInt64.ofNat k) = UInt64.ofNat (lp1 k))
  (t : Tok env) (hR : Reads env y η θ ρw thN epN rwN r2N wcN lp0 lp1 t.s) (hL : t.s.length < 2 ^ 41)

include hs1 hR hL in
/-- **An `a_k`'s weights**: `runA` pushes `la` powers, then `w~_u(θ)` of `Plan.segRuns` for each of
the run's words. -/
theorem weightsA (g k : Nat) (hg : g < (decode env.w).G) (hk : k < ((decode env.w).grp g).K) :
    ∃ pre : List F, IntMulC.runWeights (H := Model env) t sb0 sb1 (UInt64.ofNat wcN) (UInt64.ofNat thN)
        (UInt64.ofNat epN) (UInt64.ofNat g) (UInt64.ofNat (2 * k))
      = St.mk (t.s ++ pre ++ (List.range (((decode env.w).grp g).W (2 * k))).map (wts env y η θ g (2 * k))) t.d t.ok
      ∧ pre.length = ((decode env.w).grp g).la k := by
  have hK := K_lt hW g hg; have hla := la_bd hW g hg k hk; have hlb := lb_bd hW g hg k hk
  have hG := G_lt hW; have hn := n_le hW; have hKK := K_le hW
  have hkg : (decode env.w).kOff g + k < (decode env.w).K := blockOff_lt _ hg hk
  have hd1 : (decode env.w).d1 ((decode env.w).kOff g + k) = depth (((decode env.w).grp g).la k) := by
    unfold Plan.d1; rw [prodOf_kOff (env := env) g k hg hk]; rfl
  have hl1 := hR.l1 _ hkg
  rw [hd1] at hl1
  have hep := hR.ep.1
  have hth := hR.th.1
  have hdl : depth (((decode env.w).grp g).la k) ≤ 9 := depth_le _ _ (by omega) (by omega)
  unfold IntMulC.runWeights
  dsimp only
  rw [kOf_eq (env := env) g hg, ite_eq_left (by rw [u_lt2 _ _ (by omega) (by omega)]; omega),
    ite_eq_left (by rw [u_mod2 _ (by omega)]; simp), u_div2 _ (by omega), show 2 * k / 2 = k by omega,
    kOff_eq hW g (by omega), ← UInt64.ofNat_add, hs1 _ hkg, nOf_eq, ← UInt64.ofNat_add, laOf_eq (env := env) g hg k hk,
    lbOf_eq (env := env) g hg k hk, depth_eq _ (by omega), runBits_g hW g hg _ (by unfold Shape.M; omega),
    Shape.bits_a _ k hk, wordsOf_eq _ (by omega), ← UInt64.ofNat_add]
  rw [runA_eq t _ _ _ _ _ _ _ _ (by rw [u_ofNat (by omega)]; omega) (by rw [u_ofNat (by omega)]; omega)
    (by rw [u_ofNat (by omega)]; omega) (by rw [u_ofNat (by omega), u_ofNat (by omega)]; omega)
    (by rw [u_ofNat (by omega)]; omega) (by rw [u_ofNat (by unfold IntMulCDyn.wordsOf; omega)]; unfold IntMulCDyn.wordsOf; omega)]
  refine ⟨?pre, ?heq, ?hlen⟩
  case heq =>
    have hwk : IntMulCDyn.wordsOf (((decode env.w).grp g).la k) ≤ 65 := wordsOf_le _ (by omega)
    have hWk : ((decode env.w).grp g).W (2 * k) = IntMulCDyn.wordsOf (((decode env.w).grp g).la k) := by
      unfold Shape.W; rw [Shape.bits_a _ k hk]; rfl
    have hl1b := hl1.1
    simp (disch := omega) only [u_ofNat]
    rw [hWk]
    congr 2
    · rfl
    apply List.map_congr_left
    intro u _
    rw [sum64_mle _ (vec_length _ _ _), hR.th.2, hR.ep.2 _ (by omega)]
    unfold wts
    congr 1
    funext j
    unfold Plan.segGrp Plan.segCoef Shape.coefA IntMulCSound.coefA
    have c1 : 2 * k < 2 * ((decode env.w).grp g).K := by omega
    have c2 : 2 * k % 2 = 0 := by omega
    simp only [if_pos c1, if_pos c2]
    rw [show 2 * k / 2 = k by omega, weightA_eq (env := env) g hg k hk, ← hl1.2, vec_add, List.drop_left' (vec_length _ _ _)]
  case hlen => rw [List.length_map, List.length_range]

include hR hL in
/-- **A `b_k`'s weights**: `runB` pushes `w~_u(θ)` of `Plan.segRuns`, the coefficients the column
weights `W_c(r2)`. -/
theorem weightsB (g k : Nat) (hg : g < (decode env.w).G) (hk : k < ((decode env.w).grp g).K) :
    IntMulC.runWeights (H := Model env) t sb0 sb1 (UInt64.ofNat wcN) (UInt64.ofNat thN)
        (UInt64.ofNat epN) (UInt64.ofNat g) (UInt64.ofNat (2 * k + 1))
      = St.mk (t.s ++ [] ++ (List.range (((decode env.w).grp g).W (2 * k + 1))).map (wts env y η θ g (2 * k + 1)))
        t.d t.ok := by
  have hK := K_lt hW g hg; have hlb := lb_bd hW g hg k hk
  have hG := G_lt hW; have hKK := K_le hW; have hLB := LB_le hW
  have hkg : (decode env.w).kOff g + k < (decode env.w).K := blockOff_lt _ hg hk
  have hcol : (decode env.w).cOff g + blockOff ((decode env.w).grp g).lb k + ((decode env.w).grp g).lb k
      ≤ (decode env.w).LB := by
    have h1 : blockOff ((decode env.w).grp g).lb k + ((decode env.w).grp g).lb k ≤ (decode env.w).LBg g :=
      blockOff_mono _ (show k + 1 ≤ ((decode env.w).grp g).K by omega)
    have h2 : (decode env.w).cOff g + (decode env.w).LBg g ≤ (decode env.w).LB :=
      blockOff_mono (decode env.w).LBg (show g + 1 ≤ (decode env.w).G by omega)
    omega
  have hep := hR.ep.1
  have hth := hR.th.1
  have hwc := hR.wc.1
  unfold IntMulC.runWeights
  dsimp only
  rw [kOf_eq (env := env) g hg, ite_eq_left (by rw [u_lt2 _ _ (by omega) (by omega)]; omega),
    ite_eq_right (by rw [u_mod2 _ (by omega)]; simp), u_div2 _ (by omega), show (2 * k + 1) / 2 = k by omega,
    colOf_eq hW g hg k (by omega), kOff_eq hW g (by omega), kTot_eq hW, gOf_eq (env := env),
    lbOf_eq (env := env) g hg k hk, runBits_g hW g hg _ (by unfold Shape.M; omega), Shape.bits_b _ k hk,
    wordsOf_eq _ (by omega)]
  simp only [← UInt64.ofNat_add]
  have hwk : IntMulCDyn.wordsOf (((decode env.w).grp g).lb k) ≤ 65 := wordsOf_le _ (by omega)
  rw [runB_eq t _ _ _ _ _ (by rw [u_ofNat (by omega)]; omega) (by rw [u_ofNat (by omega)]; omega)
    (by rw [u_ofNat (by omega), u_ofNat (by omega)]; omega) (by omega)
    (by rw [u_ofNat (by omega)]; omega)]
  have hWk : ((decode env.w).grp g).W (2 * k + 1) = IntMulCDyn.wordsOf (((decode env.w).grp g).lb k) := by
    unfold Shape.W; rw [Shape.bits_b _ k hk]; rfl
  simp (disch := omega) only [u_ofNat]
  rw [hWk, List.append_nil]
  congr 2
  apply List.map_congr_left
  intro u _
  rw [sum64_mle _ (vec_length _ _ _), hR.th.2,
    show epN + (decode env.w).K + (decode env.w).G + ((decode env.w).kOff g + k)
      = epN + ((decode env.w).K + (decode env.w).G + (decode env.w).kOff g + k) by omega, hR.ep.2 _ (by omega)]
  unfold wts
  congr 1
  funext j
  have c1 : 2 * k + 1 < 2 * ((decode env.w).grp g).K := by omega
  have c2 : ¬ (2 * k + 1) % 2 = 0 := by omega
  unfold Plan.segGrp Plan.segCoef Plan.coefB
  simp only [if_pos c1, if_neg c2, show (2 * k + 1) / 2 = k by omega]
  congr 1
  by_cases hj : j + 64 * u < ((decode env.w).grp g).lb k
  · rw [if_pos hj, if_pos hj, show wcN + ((decode env.w).cOff g + blockOff ((decode env.w).grp g).lb k) + (j + 64 * u)
      = wcN + ((decode env.w).cOff g + blockOff ((decode env.w).grp g).lb k + (j + 64 * u)) by omega,
      hR.wc.2 _ (by omega)]
  · rw [ite_eq_right hj, ite_eq_right hj]

include hs0 hR hL in
/-- **A `c_j`'s weights**: `runC` pushes `lc` powers, then `w~_u(θ)` of `Plan.segRuns`. -/
theorem weightsC (g j : Nat) (hg : g < (decode env.w).G) (hj : j < ((decode env.w).grp g).J) :
    ∃ pre : List F, IntMulC.runWeights (H := Model env) t sb0 sb1 (UInt64.ofNat wcN) (UInt64.ofNat thN)
        (UInt64.ofNat epN) (UInt64.ofNat g) (UInt64.ofNat (2 * ((decode env.w).grp g).K + j))
      = St.mk (t.s ++ pre ++ (List.range (((decode env.w).grp g).W (2 * ((decode env.w).grp g).K + j))).map
          (wts env y η θ g (2 * ((decode env.w).grp g).K + j))) t.d t.ok
      ∧ pre.length = ((decode env.w).grp g).lc j := by
  have hK := K_lt hW g hg; have hJ := J_lt hW g hg; have hlc := lc_bd hW g hg j hj
  have hG := G_lt hW; have hn := n_le hW; have hKK := K_le hW
  have hLC := LC_g_le hW g hg
  have hlb : blockOff ((decode env.w).grp g).lc j + ((decode env.w).grp g).lc j ≤ ((decode env.w).grp g).LC :=
    blockOff_mono _ (show j + 1 ≤ ((decode env.w).grp g).J by omega)
  have hd0 : (decode env.w).d0 (2 * g + 1) = ((decode env.w).grp g).kc := by
    unfold Plan.d0; rw [ite_eq_right (by omega), show (2 * g + 1) / 2 = g by omega]
  have hl0 := hR.l0 (2 * g + 1) (by omega)
  rw [hd0] at hl0
  have hkc := kc_le hW g hg
  have hep := hR.ep.1
  have hth := hR.th.1
  have e1 : (2 : UInt64) * UInt64.ofNat g + 1 = UInt64.ofNat (2 * g + 1) := by
    rw [u_two, show (1 : UInt64) = UInt64.ofNat 1 from rfl, ← UInt64.ofNat_add]
  have hsum : IntMulC.sumW (UInt64.ofNat j) (fun j' => IntMulC.lcOf (Model env)
      (IntMulC.linAt (Model env) (IntMulC.grp (Model env) (UInt64.ofNat g)) j'))
      = UInt64.ofNat (blockOff ((decode env.w).grp g).lc j) :=
    sumW_eq _ _ _ (by omega) fun i hi => by
      rw [lcOf_eq (env := env) g hg i (by omega), u_ofNat (by have := (lc_bd hW g hg i (by omega)).2; omega)]
  unfold IntMulC.runWeights
  dsimp only
  rw [kOf_eq (env := env) g hg, ite_eq_right (by rw [u_lt2 _ _ (by omega) (by omega)]; omega), u_sub2 _ _ (by omega),
    show 2 * ((decode env.w).grp g).K + j - 2 * ((decode env.w).grp g).K = j by omega, e1, hs0 _ (by omega),
    nOf_eq, kTot_eq hW, kcG_eq hW g hg, hsum, lcOf_eq (env := env) g hg j hj, runBits_g hW g hg _ (by unfold Shape.M; omega),
    Shape.bits_c, wordsOf_eq _ (by omega)]
  simp only [← UInt64.ofNat_add]
  have hwk : IntMulCDyn.wordsOf (((decode env.w).grp g).lc j) ≤ 65 := wordsOf_le _ (by omega)
  have hl0b := hl0.1
  rw [runC_eq t _ _ _ _ _ _ _ _ (by rw [u_ofNat (by omega)]; omega) (by rw [u_ofNat (by omega)]; omega)
    (by rw [u_ofNat (by omega), u_ofNat (by omega)]; omega) (by rw [u_ofNat (by omega)]; omega)
    (by rw [u_ofNat (by omega), u_ofNat (by omega)]; omega)
    (by rw [u_ofNat (by omega)]; omega)]
  refine ⟨?pre, ?heq, ?hlen⟩
  case heq =>
    have hWk : ((decode env.w).grp g).W (2 * ((decode env.w).grp g).K + j)
        = IntMulCDyn.wordsOf (((decode env.w).grp g).lc j) := by
      unfold Shape.W; rw [Shape.bits_c]; rfl
    simp (disch := omega) only [u_ofNat]
    rw [hWk]
    congr 2
    · rfl
    apply List.map_congr_left
    intro u _
    rw [sum64_mle _ (vec_length _ _ _), hR.th.2, Nat.add_assoc, hR.ep.2 _ (by omega)]
    unfold wts
    congr 1
    funext s
    have c1 : ¬ 2 * ((decode env.w).grp g).K + j < 2 * ((decode env.w).grp g).K := by omega
    unfold Plan.segGrp Plan.segCoef Shape.coefC IntMulCSound.coefC
    simp only [ite_eq_right c1, show 2 * ((decode env.w).grp g).K + j - 2 * ((decode env.w).grp g).K = j by omega,
      weightC_eq (env := env) g hg j hj]
    have e : vec t.s (lp0 (2 * g + 1) + (decode env.w).n) ((decode env.w).grp g).kc
        = ((lcBt0 y).2.2 (2 * g + 1)).1.drop (decode env.w).n := by
      rw [← hl0.2, vec_add, List.drop_left' (vec_length _ _ _)]
    rw [e]
  case hlen => rw [List.length_map, List.length_range]

end Weights

/-! ## One run's gather -/

section Gather

variable {F : Type} [LawfulIntegralDomain F] [DecidableEq F] {env : Env F} (hW : WordsOk env.w)
  {y : LeafC F} {η : F} {θ ρw : List F} {thN epN rwN r2N wcN : Nat} {lp0 lp1 : Nat → Nat}
  (t : Tok env) (hR : Reads env y η θ ρw thN epN rwN r2N wcN lp0 lp1 t.s) (hL : t.s.length < 2 ^ 41)
include hW hR hL

/-- **One run's gather**: with the run's weights pushed after `pre`, `gatherListed` or
`gatherStrided` (by the group's kind) pushes run `r` of group `g`'s part of `Ω~(ρ_w)`, `runVal`,
the row point read at `xN`. -/
theorem gather_eq (g r : Nat) (hg : g < (decode env.w).G) (hr : r < ((decode env.w).grp g).M)
    (pre : List F) (hpre : pre.length ≤ 2 ^ 13) (xN wbN : Nat) (hwb : wbN = t.s.length + pre.length)
    (hx : xN + (decode env.w).n ≤ t.s.length) (hxv : vec t.s xN (decode env.w).n = (decode env.w).segPts y g r) :
    (if IntMulC.kindOf (Model env) (IntMulC.grp (Model env) (UInt64.ofNat g)) == 0 then
      IntMulC.gatherListed (H := Model env)
        (St.mk (t.s ++ pre ++ (List.range (((decode env.w).grp g).W r)).map (wts env y η θ g r)) t.d t.ok)
        (UInt64.ofNat rwN) (IntMulC.mOf (Model env)) (UInt64.ofNat xN) (IntMulC.nOf (Model env))
        (IntMulC.cntOf (Model env) (IntMulC.grp (Model env) (UInt64.ofNat g)))
        (IntMulC.atOf (Model env) (IntMulC.grp (Model env) (UInt64.ofNat g)))
        (IntMulC.rowW (Model env) (IntMulC.grp (Model env) (UInt64.ofNat g)))
        (UInt64.ofNat (runOff env.w (grpAt env.w g) r)) (UInt64.ofNat (((decode env.w).grp g).W r)) (UInt64.ofNat wbN)
    else
      IntMulC.gatherStrided (H := Model env)
        (St.mk (t.s ++ pre ++ (List.range (((decode env.w).grp g).W r)).map (wts env y η θ g r)) t.d t.ok)
        (UInt64.ofNat rwN) (IntMulC.mOf (Model env))
        (IntMulC.sOf (Model env) (IntMulC.grp (Model env) (UInt64.ofNat g)))
        (IntMulC.iOf (Model env) (IntMulC.grp (Model env) (UInt64.ofNat g)))
        (IntMulC.hiOf (Model env) (IntMulC.grp (Model env) (UInt64.ofNat g)))
        (UInt64.ofNat xN) (IntMulC.nOf (Model env))
        (IntMulC.pOf (Model env) (IntMulC.grp (Model env) (UInt64.ofNat g)))
        (IntMulC.atOf (Model env) (IntMulC.grp (Model env) (UInt64.ofNat g)))
        (IntMulC.rowW (Model env) (IntMulC.grp (Model env) (UInt64.ofNat g)))
        (UInt64.ofNat (runOff env.w (grpAt env.w g) r)) (UInt64.ofNat (((decode env.w).grp g).W r)) (UInt64.ofNat wbN))
    = St.mk (t.s ++ pre ++ (List.range (((decode env.w).grp g).W r)).map (wts env y η θ g r)
        ++ [runVal (decode env.w) env.g y η θ ρw g r]) t.d t.ok := by
  have hG := hg; rw [decode_G] at hG
  have hO := grpOk hW g hg
  have hRec := recOk hW g hg
  have hrow := rowW_lt env.w _ hRec
  have hMr : r < 2 * wd env.w (grpAt env.w g + 1) + wd env.w (grpAt env.w g + 2) := by
    unfold Shape.M at hr; rwa [K_g (env := env) g hg, J_g (env := env) g hg] at hr
  have hle := runOff_le env.w _ r hMr
  have hWr : ((decode env.w).grp g).W r = IntMulCDyn.wordsOf (runBits env.w (grpAt env.w g) r) := by
    unfold Shape.W; rw [decode_grp _ g hG, shape_bits]; rfl
  have hWb : ((decode env.w).grp g).W r ≤ 65 := by
    rw [hWr]; exact wordsOf_le _ (by
      rcases run_cases _ _ r hMr with ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩ | ⟨j, hj, rfl⟩
      · rw [runBits_a _ _ k hk]; have := hRec.la k hk; omega
      · rw [runBits_b _ _ k hk]; have := hRec.lb k hk; omega
      · rw [runBits_c _ _ j hj]; exact hRec.lc j hj)
  have hn := n_le hW; have hm := m_le hW
  have hrw := hR.rw
  have hcnt : ((decode env.w).grp g).count = wd env.w (grpAt env.w g) := by rw [decode_grp _ g hG]; rfl
  have hrd : ((decode env.w).grp g).rd r = rdAt env.w (grpAt env.w g) r := by rw [decode_grp _ g hG]; rfl
  -- the weights, read at `wbN + u`
  have hwts : ∀ u, u < ((decode env.w).grp g).W r →
      (t.s ++ pre ++ (List.range (((decode env.w).grp g).W r)).map (wts env y η θ g r)).getD (wbN + u) zero
        = wts env y η θ g r u := fun u hu => by
    rw [hwb, show t.s.length + pre.length + u = (t.s ++ pre).length + u by simp, getD_mid,
      IntMulCSound.getD_range_map _ _ _ hu]
  have hvx : vec (t.s ++ pre ++ (List.range (((decode env.w).grp g).W r)).map (wts env y η θ g r)) xN (decode env.w).n
      = (decode env.w).segPts y g r := by rw [List.append_assoc, vec_left _ _ _ _ hx, hxv]
  have hvr : vec (t.s ++ pre ++ (List.range (((decode env.w).grp g).W r)).map (wts env y η θ g r)) rwN (decode env.w).m
      = ρw := by rw [List.append_assoc, vec_left _ _ _ _ hrw.1, hrw.2]
  have hwl := wd_lt env.w (grpAt env.w g)
  rw [grp_at, kindOf_at, cntOf_at, atOf_at, rowW_at _ hRec, mOf_eq, nOf_eq]
  rcases hO.rows with ⟨hk, hc, ha0, hrd'⟩ | ⟨hk, hs, hin, hsi, hP, hc, hhi, ha0, hP20, hrd'⟩
  · rw [hk, if_pos (by rfl), gatherListed_eq _ _ _ _ _ _ _ _ _ _ _ (by rw [u_ofNat (by omega), u_ofNat (by omega)]; omega)]
    simp (disch := omega) only [u_ofNat]
    congr 3
    unfold runVal
    rw [hcnt]
    apply sumTo_congr
    intro u hu
    rw [hwts u hu, hvx, hvr]
    congr 1
    apply sumTo_congr
    intro x hx'
    have := Nat.mul_le_mul_right (rowW env.w (grpAt env.w g)) (show x + 1 ≤ wd env.w (grpAt env.w g) from hx')
    rw [Nat.add_mul, Nat.one_mul] at this
    rw [← UInt64.ofNat_mul, ← UInt64.ofNat_add, ← UInt64.ofNat_add, ← UInt64.ofNat_add, hrd]
    unfold rdAt
    rw [if_pos hk, ← Nat.add_assoc]
    rfl
  · have hn0 : wd env.w 0 ≤ 40 := hn
    have hm0 : wd env.w 1 ≤ 40 := hm
    have hmm : (decode env.w).m = wd env.w 1 := rfl
    have hnn : (decode env.w).n = wd env.w 0 := rfl
    have w4 := wd_lt env.w (grpAt env.w g + 4); have w5 := wd_lt env.w (grpAt env.w g + 5)
    have w6 := wd_lt env.w (grpAt env.w g + 6); have w7 := wd_lt env.w (grpAt env.w g + 7)
    have w8 := wd_lt env.w (grpAt env.w g + 8)
    have hP' : wd env.w (grpAt env.w g + 8) ≤ 2 ^ 20 := by omega
    have hi2 : 2 ^ wd env.w (grpAt env.w g + 6) ≤ 2 ^ 40 := Nat.pow_le_pow_right (by omega) (by omega)
    have hPi := Nat.mul_le_mul hP' hi2
    have hrw' := Nat.mul_le_mul_right (rowW env.w (grpAt env.w g)) hP'
    have htm : ∀ p, p < wd env.w (grpAt env.w g + 8) → ∀ u, u < ((decode env.w).grp g).W r →
        tmpl env (UInt64.ofNat (wd env.w (grpAt env.w g + 4))) (UInt64.ofNat (rowW env.w (grpAt env.w g)))
          (UInt64.ofNat (runOff env.w (grpAt env.w g) r)) p u
          = wd env.w (wd env.w (grpAt env.w g + 4) + (p * rowW env.w (grpAt env.w g) + (runOff env.w (grpAt env.w g) r + u))) := by
      intro p hp u hu
      have := Nat.mul_le_mul_right (rowW env.w (grpAt env.w g)) (show p + 1 ≤ wd env.w (grpAt env.w g + 8) from hp)
      rw [Nat.add_mul, Nat.one_mul] at this
      unfold tmpl
      rw [← UInt64.ofNat_mul, ← UInt64.ofNat_add, ← UInt64.ofNat_add, ← UInt64.ofNat_add,
        show wd env.w (grpAt env.w g + 4) + p * rowW env.w (grpAt env.w g) + runOff env.w (grpAt env.w g) r + u
          = wd env.w (grpAt env.w g + 4) + (p * rowW env.w (grpAt env.w g) + (runOff env.w (grpAt env.w g) r + u)) by omega]
      rfl
    rw [hk, if_neg (by decide), sOf_at, iOf_at, hiOf_at, pOf_at,
      gatherStrided_rows _ _ _ _ _ _ _ _ _ _ _ _ _ _
        (by rw [u_ofNat (by omega), u_ofNat (by omega), u_ofNat (by omega)]; omega)
        (by rw [u_ofNat (by omega), u_ofNat (by omega)]; omega)
        (by rw [u_ofNat (by omega), u_ofNat (by omega)]; omega)
        (by rw [u_ofNat (by omega), u_ofNat (by omega)]; omega)
        (by rw [u_ofNat (by omega), u_ofNat (by omega)]; omega)
        (by
          intro p hp u hu
          rw [u_ofNat (by omega)] at hp; rw [u_ofNat (by omega)] at hu
          rw [htm p hp u hu, u_ofNat (by omega)]
          have := Nat.mul_le_mul_right (rowW env.w (grpAt env.w g)) (show p + 1 ≤ wd env.w (grpAt env.w g + 8) from hp)
          rw [Nat.add_mul, Nat.one_mul] at this
          exact hrd' _ (by omega))]
    simp (disch := omega) only [u_ofNat]
    congr 3
    unfold runVal
    rw [hcnt, hc, Nat.mul_comm (wd env.w (grpAt env.w g + 8)), hvx, hvr]
    simp only [sumTo_split, ← sumTo_mul_left']
    conv => rhs; rw [sumTo_comm]
    apply sumTo_congr
    intro p hp
    conv => rhs; rw [sumTo_comm]
    apply sumTo_congr
    intro x hx'
    apply sumTo_congr
    intro u hu
    rw [hwts u hu, htm p hp u hu, hrd]
    unfold rdAt
    rw [if_neg (by omega)]
    dsimp only
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx', Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),
      Nat.div_eq_of_lt hx', Nat.zero_add, Nat.mul_comm p, Nat.add_comm (2 ^ _ * p) x,
      ← mul_assoc, mul_comm (eqTab _ _) (wts env y η θ g r u), mul_assoc, ← Nat.add_assoc]
    rfl

variable (sb0 sb1 : UInt64)
  (hs0 : ∀ t, t < 2 * (decode env.w).G → IntMulC.leafPt sb0 (IntMulC.nOf (Model env)) (2 * IntMulC.gOf (Model env))
    (IntMulC.dMax (Model env) false) (UInt64.ofNat t) = UInt64.ofNat (lp0 t))
  (hs1 : ∀ k, k < (decode env.w).K → IntMulC.leafPt sb1 (IntMulC.nOf (Model env)) (IntMulC.kTot (Model env))
    (IntMulC.dMax (Model env) true) (UInt64.ofNat k) = UInt64.ofNat (lp1 k))

include hs0 hs1 in
/-- **One run of `omegaAt`**: `gatherRun` pushes the run's powers and word weights, its gather
`runVal`, then the running sum plus `runVal`. -/
theorem gatherRun_eq (g r : Nat) (hg : g < (decode env.w).G) (hr : r < ((decode env.w).grp g).M) :
    ∃ L : List F, IntMulC.gatherRun (H := Model env) sb0 sb1 (UInt64.ofNat r2N) (UInt64.ofNat wcN) (UInt64.ofNat thN)
        (UInt64.ofNat epN) (UInt64.ofNat rwN) t (UInt64.ofNat g) (UInt64.ofNat r)
      = St.mk (t.s ++ L ++ [add (IntMulC.top (H := Model env) t : F) (runVal (decode env.w) env.g y η θ ρw g r)]) t.d t.ok
      ∧ L.length ≤ 2 ^ 14 := by
  have hK := K_lt hW g hg; have hJ := J_lt hW g hg; have hG := G_lt hW; have hKK := K_le hW
  have hn := n_le hW
  have hMr : r < 2 * ((decode env.w).grp g).K + ((decode env.w).grp g).J := hr
  have hWb : ((decode env.w).grp g).W r ≤ 65 := by
    unfold Shape.W
    rcases run_cases _ _ r hMr with ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩ | ⟨j, hj, rfl⟩
    · rw [Shape.bits_a _ k hk]; have := (la_bd hW g hg k hk).2; omega
    · rw [Shape.bits_b _ k hk]; have := (lb_bd hW g hg k hk).2; omega
    · rw [Shape.bits_c]; have := (lc_bd hW g hg j hj).2; omega
  have hbits : ((decode env.w).grp g).bits r + 63 < 2 ^ 64 := by unfold Shape.W at hWb; omega
  have tail : ∀ (pre : List F) (xN wbN : Nat), pre.length ≤ 2 ^ 13 → wbN = t.s.length + pre.length →
      xN + (decode env.w).n ≤ t.s.length → vec t.s xN (decode env.w).n = (decode env.w).segPts y g r →
      ∃ L : List F, IntMulC.Ops.push
        (if IntMulC.kindOf (Model env) (IntMulC.grp (Model env) (UInt64.ofNat g)) == 0 then
          IntMulC.gatherListed (H := Model env)
            (St.mk (t.s ++ pre ++ (List.range (((decode env.w).grp g).W r)).map (wts env y η θ g r)) t.d t.ok)
            (UInt64.ofNat rwN) (IntMulC.mOf (Model env)) (UInt64.ofNat xN) (IntMulC.nOf (Model env))
            (IntMulC.cntOf (Model env) (IntMulC.grp (Model env) (UInt64.ofNat g)))
            (IntMulC.atOf (Model env) (IntMulC.grp (Model env) (UInt64.ofNat g)))
            (IntMulC.rowW (Model env) (IntMulC.grp (Model env) (UInt64.ofNat g)))
            (UInt64.ofNat (runOff env.w (grpAt env.w g) r)) (UInt64.ofNat (((decode env.w).grp g).W r)) (UInt64.ofNat wbN)
        else
          IntMulC.gatherStrided (H := Model env)
            (St.mk (t.s ++ pre ++ (List.range (((decode env.w).grp g).W r)).map (wts env y η θ g r)) t.d t.ok)
            (UInt64.ofNat rwN) (IntMulC.mOf (Model env))
            (IntMulC.sOf (Model env) (IntMulC.grp (Model env) (UInt64.ofNat g)))
            (IntMulC.iOf (Model env) (IntMulC.grp (Model env) (UInt64.ofNat g)))
            (IntMulC.hiOf (Model env) (IntMulC.grp (Model env) (UInt64.ofNat g)))
            (UInt64.ofNat xN) (IntMulC.nOf (Model env))
            (IntMulC.pOf (Model env) (IntMulC.grp (Model env) (UInt64.ofNat g)))
            (IntMulC.atOf (Model env) (IntMulC.grp (Model env) (UInt64.ofNat g)))
            (IntMulC.rowW (Model env) (IntMulC.grp (Model env) (UInt64.ofNat g)))
            (UInt64.ofNat (runOff env.w (grpAt env.w g) r)) (UInt64.ofNat (((decode env.w).grp g).W r)) (UInt64.ofNat wbN))
        (IntMulC.Ops.add (IntMulC.top (H := Model env) t) (IntMulC.top (H := Model env)
          (if IntMulC.kindOf (Model env) (IntMulC.grp (Model env) (UInt64.ofNat g)) == 0 then
          IntMulC.gatherListed (H := Model env)
            (St.mk (t.s ++ pre ++ (List.range (((decode env.w).grp g).W r)).map (wts env y η θ g r)) t.d t.ok)
            (UInt64.ofNat rwN) (IntMulC.mOf (Model env)) (UInt64.ofNat xN) (IntMulC.nOf (Model env))
            (IntMulC.cntOf (Model env) (IntMulC.grp (Model env) (UInt64.ofNat g)))
            (IntMulC.atOf (Model env) (IntMulC.grp (Model env) (UInt64.ofNat g)))
            (IntMulC.rowW (Model env) (IntMulC.grp (Model env) (UInt64.ofNat g)))
            (UInt64.ofNat (runOff env.w (grpAt env.w g) r)) (UInt64.ofNat (((decode env.w).grp g).W r)) (UInt64.ofNat wbN)
        else
          IntMulC.gatherStrided (H := Model env)
            (St.mk (t.s ++ pre ++ (List.range (((decode env.w).grp g).W r)).map (wts env y η θ g r)) t.d t.ok)
            (UInt64.ofNat rwN) (IntMulC.mOf (Model env))
            (IntMulC.sOf (Model env) (IntMulC.grp (Model env) (UInt64.ofNat g)))
            (IntMulC.iOf (Model env) (IntMulC.grp (Model env) (UInt64.ofNat g)))
            (IntMulC.hiOf (Model env) (IntMulC.grp (Model env) (UInt64.ofNat g)))
            (UInt64.ofNat xN) (IntMulC.nOf (Model env))
            (IntMulC.pOf (Model env) (IntMulC.grp (Model env) (UInt64.ofNat g)))
            (IntMulC.atOf (Model env) (IntMulC.grp (Model env) (UInt64.ofNat g)))
            (IntMulC.rowW (Model env) (IntMulC.grp (Model env) (UInt64.ofNat g)))
            (UInt64.ofNat (runOff env.w (grpAt env.w g) r)) (UInt64.ofNat (((decode env.w).grp g).W r)) (UInt64.ofNat wbN))))
      = St.mk (t.s ++ L ++ [add (IntMulC.top (H := Model env) t : F) (runVal (decode env.w) env.g y η θ ρw g r)]) t.d t.ok
      ∧ L.length ≤ 2 ^ 14 := by
    intro pre xN wbN hpre hwb hx hxv
    rw [gather_eq hW t hR hL g r hg hr pre hpre xN wbN hwb hx hxv, push_def]
    dsimp only
    rw [top_eq (St.mk (t.s ++ pre ++ (List.range (((decode env.w).grp g).W r)).map (wts env y η θ g r)) t.d t.ok)
      _ (by simp; omega), add_def]
    refine ⟨pre ++ (List.range (((decode env.w).grp g).W r)).map (wts env y η θ g r)
      ++ [runVal (decode env.w) env.g y η θ ρw g r], ?_, by simp; omega⟩
    simp only [List.append_assoc]
  unfold IntMulC.gatherRun
  dsimp only
  rw [runBits_g hW g hg r hr, wordsOf_eq _ hbits, show IntMulCDyn.wordsOf (((decode env.w).grp g).bits r)
    = ((decode env.w).grp g).W r from rfl, runOff_g hW g hg r hr, kOf_eq (env := env) g hg, len_def]
  have hLB := hR.l1
  rcases run_cases _ _ r hMr with ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩ | ⟨j, hj, rfl⟩
  · obtain ⟨pre, hpre, hlen⟩ := weightsA hW sb0 sb1 hs1 t hR hL g k hg hk
    have hkg : (decode env.w).kOff g + k < (decode env.w).K := blockOff_lt _ hg hk
    have hla := la_bd hW g hg k hk
    have c1 : UInt64.ofNat (2 * k) < 2 * UInt64.ofNat ((decode env.w).grp g).K := by
      rw [u_lt2 _ _ (by omega) (by omega)]; omega
    have c2 : (UInt64.ofNat (2 * k) % 2 == 0) = true := by rw [u_mod2 _ (by omega)]; simp
    rw [hpre]
    simp only [c1, c2, decide_true, Bool.true_and, ite_true, u_div2 (2 * k) (by omega), show 2 * k / 2 = k by omega]
    rw [laOf_eq (env := env) g hg k hk, kOff_eq hW g (by omega), ← UInt64.ofNat_add, hs1 _ hkg, ← UInt64.ofNat_add]
    have hl := hR.l1 _ hkg
    refine tail pre _ _ (by omega) (by rw [hlen]) (by omega) ?_
    unfold Plan.segPts
    rw [if_pos (by omega), if_pos (by omega), show 2 * k / 2 = k by omega, ← hl.2, vec_add, List.take_left' (vec_length _ _ _)]
  · have c1 : UInt64.ofNat (2 * k + 1) < 2 * UInt64.ofNat ((decode env.w).grp g).K := by
      rw [u_lt2 _ _ (by omega) (by omega)]; omega
    have c2 : (UInt64.ofNat (2 * k + 1) % 2 == 0) = false := by rw [u_mod2 _ (by omega)]; simp
    rw [weightsB hW sb0 sb1 t hR hL g k hg hk]
    simp only [c1, c2, decide_true, Bool.true_and, Bool.false_eq_true, ite_true, ite_false, UInt64.add_zero]
    refine tail [] _ _ (by simp) (by simp) (by have := hR.r2.1; omega) ?_
    unfold Plan.segPts
    rw [if_pos (by omega), if_neg (by omega), hR.r2.2]
  · obtain ⟨pre, hpre, hlen⟩ := weightsC hW sb0 sb1 hs0 t hR hL g j hg hj
    have hlc := lc_bd hW g hg j hj
    have c1 : ¬ UInt64.ofNat (2 * ((decode env.w).grp g).K + j) < 2 * UInt64.ofNat ((decode env.w).grp g).K := by
      rw [u_lt2 _ _ (by omega) (by omega)]; omega
    have e1 : (2 : UInt64) * UInt64.ofNat g + 1 = UInt64.ofNat (2 * g + 1) := by
      rw [u_two, show (1 : UInt64) = UInt64.ofNat 1 from rfl, ← UInt64.ofNat_add]
    rw [hpre]
    simp only [c1, decide_false, Bool.false_and, Bool.false_eq_true, ite_false]
    rw [u_sub2 _ _ (by omega), show 2 * ((decode env.w).grp g).K + j - 2 * ((decode env.w).grp g).K = j by omega,
      lcOf_eq (env := env) g hg j hj, e1, hs0 _ (by omega), ← UInt64.ofNat_add]
    have hl := hR.l0 (2 * g + 1) (by omega)
    refine tail pre _ _ (by omega) (by rw [hlen]) (by omega) ?_
    unfold Plan.segPts
    rw [if_neg (by omega)]
    have e : vec t.s (lp0 (2 * g + 1)) (decode env.w).n = (((lcBt0 y).2.2 (2 * g + 1)).1).take (decode env.w).n := by
      rw [← hl.2, vec_add, List.take_left' (vec_length _ _ _)]
    exact e

include hs0 hs1 in
/-- **`omegaAt` pushes `Ω~(ρ_w)` group by group and run by run**: some entries, then
`Σ_g Σ_r runVal g r` (by `segOmega_mle`, the extension of `segRuns.omega` at `ρ_w`). -/
theorem omegaAt_eq (hL40 : t.s.length < 2 ^ 40) :
    ∃ L : List F, IntMulC.omegaAt (H := Model env) t sb0 sb1 (UInt64.ofNat r2N) (UInt64.ofNat wcN) (UInt64.ofNat thN)
        (UInt64.ofNat epN) (UInt64.ofNat rwN)
      = St.mk (t.s ++ L ++ [sumTo (fun g => sumTo (fun r => runVal (decode env.w) env.g y η θ ρw g r)
          ((decode env.w).Mg g)) (decode env.w).G]) t.d t.ok ∧ L.length ≤ 2 ^ 38 := by
  have hG := G_lt hW
  let S : Nat → F := fun j => sumTo (fun g => sumTo (fun r => runVal (decode env.w) env.g y η θ ρw g r)
    ((decode env.w).Mg g)) j
  unfold IntMulC.omegaAt
  rw [gOf_eq, push_def]
  have h := loop_pred (decode env.w).G (fun (t' : Tok env) (g : UInt64) =>
      IntMulC.loop (2 * IntMulC.kOf (Model env) (IntMulC.grp (Model env) g) + IntMulC.jOf (Model env) (IntMulC.grp (Model env) g))
        (fun (t'' : Tok env) r => IntMulC.gatherRun (H := Model env) sb0 sb1 (UInt64.ofNat r2N) (UInt64.ofNat wcN)
          (UInt64.ofNat thN) (UInt64.ofNat epN) (UInt64.ofNat rwN) t'' g r) 0 t') (fun j (t' : Tok env) => ∃ L : List F,
      t' = St.mk (t.s ++ L ++ [S j]) t.d t.ok ∧ L.length ≤ j * 2 ^ 28) (by omega)
    ({ t with s := t.s ++ [((zero : Model env) : F)] } : St F) ⟨[], by simp only [List.append_nil]; rfl, by simp⟩ ?step
  · obtain ⟨L, hL', hl⟩ := h
    refine ⟨L, hL', Nat.le_trans hl ?_⟩
    have := Nat.mul_le_mul_right (2 ^ 28) (show (decode env.w).G ≤ 2 ^ 10 by omega)
    exact Nat.le_trans this (by decide)
  intro j b hj ⟨L, hb, hlen⟩
  have hK := K_lt hW j hj; have hJ := J_lt hW j hj
  rw [kOf_eq (env := env) j hj, jOf_eq (env := env) j hj, u_two, ← UInt64.ofNat_add]
  have hjL : j * 2 ^ 28 ≤ 2 ^ 38 := by
    have := Nat.mul_le_mul_right (2 ^ 28) (show j ≤ 2 ^ 10 by omega); omega
  have hi := loop_pred (2 * ((decode env.w).grp j).K + ((decode env.w).grp j).J)
    (fun (t'' : Tok env) r => IntMulC.gatherRun (H := Model env) sb0 sb1 (UInt64.ofNat r2N) (UInt64.ofNat wcN)
          (UInt64.ofNat thN) (UInt64.ofNat epN) (UInt64.ofNat rwN) t'' (UInt64.ofNat j) r) (fun i (t'' : Tok env) =>
      ∃ L' : List F, t'' = St.mk (t.s ++ L' ++ [add (S j) (sumTo (fun r => runVal (decode env.w) env.g y η θ ρw j r) i)])
        t.d t.ok ∧ L'.length ≤ j * 2 ^ 28 + i * 2 ^ 15) (by omega) b
    ⟨L, by rw [hb]; show _ = St.mk _ _ _; rw [show sumTo (fun r => runVal (decode env.w) env.g y η θ ρw j r) 0 = zero from rfl,
      add_zero], by rw [Nat.zero_mul, Nat.add_zero]; exact hlen⟩ ?inner
  · obtain ⟨L', hb', hlen'⟩ := hi
    refine ⟨L', hb', ?_⟩
    have h1 : 2 * ((decode env.w).grp j).K + ((decode env.w).grp j).J ≤ 3 * 2 ^ 10 := by omega
    have h2 := Nat.mul_le_mul_right (2 ^ 15) h1
    have h3 : 3 * 2 ^ 10 * 2 ^ 15 ≤ 2 ^ 28 := by decide
    rw [Nat.add_mul, Nat.one_mul]
    exact Nat.le_trans hlen' (Nat.add_le_add_left (Nat.le_trans h2 h3) _)
  intro i c hi' ⟨L', hc, hlen'⟩
  have hiB : i * 2 ^ 15 ≤ 3 * 2 ^ 25 := by
    have := Nat.mul_le_mul_right (2 ^ 15) (show i ≤ 3 * 2 ^ 10 by omega); omega
  have hpre : t.s <+: c.s := by rw [hc, List.append_assoc]; exact List.prefix_append _ _
  have hcl : c.s.length < 2 ^ 41 := by rw [hc]; simp; omega
  obtain ⟨L'', he, hl''⟩ := gatherRun_eq hW c (hR.mono hpre) hcl sb0 sb1 hs0 hs1 j i hj hi'
  refine ⟨L' ++ [add (S j) (sumTo (fun r => runVal (decode env.w) env.g y η θ ρw j r) i)] ++ L'', ?_, by simp; omega⟩
  rw [he, hc, top_eq (St.mk (t.s ++ L') t.d t.ok) _ (by simp; omega)]
  show St.mk _ _ _ = St.mk _ _ _
  simp only [List.append_assoc, add_assoc]
  rfl

end Gather

end Dsig.Verifier.IntMulCOmegaRun

#assert_std_axioms Dsig.Verifier.IntMulCOmegaRun.omega_mle Dsig.Verifier.IntMulCOmegaRun.segOmega_mle
  Dsig.Verifier.IntMulCOmegaRun.decode_OK Dsig.Verifier.IntMulCOmegaRun.gatherRun_eq
  Dsig.Verifier.IntMulCOmegaRun.omegaAt_eq
