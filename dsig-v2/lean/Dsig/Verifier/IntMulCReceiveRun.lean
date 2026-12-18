import Dsig.Verifier.IntMulCBitPhaseRun

/-! # The compiled multiplier receiver runs `Plan.chain`

`IntMulC.receive`, the one Lean definition `IntMulCo::verify_in` runs compiled
(`dsig_slab::intmul_lean::receive`), evaluated at the model (`IntMulCSound.model`: the
strategy's messages, the challenges, a verdict) on a statement that passes `planOk`:

* `receive_eq`: it is `resFn (phase1Fn t)`, the phases the files `IntMulCRootRun` …
  `IntMulCBitPhaseRun` prove, written as `receive` writes them.
* `chain_runs`: those phases run `Plan.chain` of the decoded plan at the model's generator and
  basis, for every committed segment `seg` and mask `mbit`.
* `receive_chain`: from the empty token on exactly `chain.N` challenges, `receive` accepts
  exactly when `Plan.chain` accepts on the strategy's messages and those challenges, and then
  its last `2 + 12 + m + mm` entries are the segment value, the mask value, `θ ++ ρ_w` and
  `θ ++ ρ_m` of the evaluation claims `Plan.chain` hands over.
* `planOk_OK`: `planOk` gives the plan's `OK`, the hypothesis of `Plan.chain_sound`.
-/

namespace Dsig.Verifier.IntMulCReceiveRun

open Dsig.Spine.IntMulSound Dsig.Piop CommRingOps LawfulCommRing
open Dsig.Verifier.IntMulCSound Dsig.Verifier.IntMulCRun Dsig.Verifier.IntMulCTreeRun
open Dsig.Verifier.IntMulCBatchRun Dsig.Verifier.IntMulCWords Dsig.Verifier.IntMulCDyn
open Dsig.Verifier.IntMulCRootRun Dsig.Verifier.IntMulCColRun Dsig.Verifier.IntMulCColPhase
open Dsig.Verifier.IntMulCBitRun Dsig.Verifier.IntMulCOmegaRun Dsig.Verifier.IntMulCBitPhase
open Dsig.Verifier.IntMulCMaskRun Dsig.Verifier.IntMulCBitPhaseRun

set_option autoImplicit false
set_option linter.unusedSectionVars false

variable {F : Type} [LawfulIntegralDomain F] [DecidableEq F] {env : Env F}

open Lean Elab Tactic Meta in
/-- Close `a = b` with `Eq.refl a` and leave the definitional check to the kernel, which decides
`receive_eq` in milliseconds where the elaborator's unifier takes half a minute. -/
elab "kernel_rfl" : tactic => do
  let g ← getMainGoal
  let t ← whnfR (← g.getType)
  let some (_, a, _) := t.eq? | throwError "kernel_rfl: the goal is not an equality"
  g.assign (← mkEqRefl a)
  replaceMainGoal []

/-- **`receive` is its phases.** -/
theorem receive_eq (hP : IntMulC.planOk (Model env) = true) (t : Tok env) :
    IntMulC.receive (H := Model env) t = resFn env (phase1Fn t) := by
  unfold IntMulC.receive
  rw [hP, ite_eq_right (by decide)]
  kernel_rfl

/-! ## Runs: weakening, the same run, regrouping -/

section Runs

theorem RunsAt.weaken {A B : Type} {ρ : Red F A B} {t t' : Tok env} {a : A} {e e' : Tok env → B → Prop}
    (h : RunsAt ρ t a t' e) (hw : ∀ b, t'.d = t.d + ρ.N → e t' b → e' t' b) : RunsAt ρ t a t' e' where
  mono := h.mono
  run hN := ⟨(h.run hN).1, fun b hb => ⟨((h.run hN).2 b hb).1, hw b ((h.run hN).2 b hb).1 ((h.run hN).2 b hb).2⟩⟩

theorem RunsAt.of_sameRun {A B : Type} {ρ ρ' : Red F A B} {t t' : Tok env} {a : A} {e : Tok env → B → Prop}
    (h : RunsAt ρ t a t' e) (hs : ρ.SameRun ρ') : RunsAt ρ' t a t' e := by
  obtain ⟨hN, hr⟩ := hs
  exact ⟨h.mono, fun hN' => by rw [← hN, ← hr]; exact h.run (by rw [hN]; exact hN')⟩

/-- Composition regroups without changing the run. -/
theorem comp_assoc_sameRun {A B C D : Type} (ρ₁ : Red F A B) (ρ₂ : Red F B C) (ρ₃ : Red F C D) :
    (ρ₁.comp (ρ₂.comp ρ₃)).SameRun ((ρ₁.comp ρ₂).comp ρ₃) := by
  refine ⟨by simp only [Red.comp_N]; omega, ?_⟩
  funext P x rs
  show (match ρ₁.run P x (rs.take ρ₁.N) with
    | none => none
    | some b => (ρ₂.comp ρ₃).run (fun p => P (rs.take ρ₁.N ++ p)) b (rs.drop ρ₁.N)) =
    (match (ρ₁.comp ρ₂).run P x (rs.take (ρ₁.N + ρ₂.N)) with
    | none => none
    | some c => ρ₃.run (fun p => P (rs.take (ρ₁.N + ρ₂.N) ++ p)) c (rs.drop (ρ₁.N + ρ₂.N)))
  show _ = (match (match ρ₁.run P x ((rs.take (ρ₁.N + ρ₂.N)).take ρ₁.N) with
      | none => none
      | some b => ρ₂.run (fun p => P ((rs.take (ρ₁.N + ρ₂.N)).take ρ₁.N ++ p)) b ((rs.take (ρ₁.N + ρ₂.N)).drop ρ₁.N)) with
    | none => none
    | some c => ρ₃.run (fun p => P (rs.take (ρ₁.N + ρ₂.N) ++ p)) c (rs.drop (ρ₁.N + ρ₂.N)))
  rw [List.take_take, Nat.min_eq_left (Nat.le_add_right _ _)]
  cases ρ₁.run P x (rs.take ρ₁.N) with
  | none => rfl
  | some b =>
    show (match ρ₂.run (fun p => P (rs.take ρ₁.N ++ p)) b ((rs.drop ρ₁.N).take ρ₂.N) with
      | none => none
      | some c => ρ₃.run (fun p => P (rs.take ρ₁.N ++ ((rs.drop ρ₁.N).take ρ₂.N ++ p))) c ((rs.drop ρ₁.N).drop ρ₂.N)) = _
    rw [List.drop_take, List.drop_drop, Nat.add_sub_cancel_left]
    simp only []
    have e : rs.take (ρ₁.N + ρ₂.N) = rs.take ρ₁.N ++ (rs.drop ρ₁.N).take ρ₂.N := List.take_add ..
    cases ρ₂.run (fun p => P (rs.take ρ₁.N ++ p)) b ((rs.drop ρ₁.N).take ρ₂.N) with
    | none => rfl
    | some c => simp only [e, List.append_assoc]

end Runs

/-! ## The verdict on any challenges -/

section Mono

theorem cT8_ok' (t3 : Tok env) : (cT8 env t3).ok = (cT7 env t3).ok := by
  unfold cT8 IntMulC.twistPublic
  refine (loop_ok_eq _ _ St.ok ?_ 0 _).trans rfl
  intro a g
  refine loop_ok_eq _ _ St.ok ?_ 0 a
  intro b k; rfl

theorem cT5_ok' (t3 : Tok env) : (cT5 env t3).ok = t3.ok := by
  unfold cT5
  refine (loop_ok_eq _ _ St.ok ?_ 0 _).trans rfl
  intro a g; rfl

/-- The column phase holds only if `t3` does, on any challenges. -/
theorem colFn_mono' (hW : WordsOk env.w) (t3 : Tok env) : (colFn env t3).ok = true → t3.ok = true := by
  intro hc
  unfold colFn at hc
  dsimp only at hc
  rw [assertZero_ok, Bool.and_eq_true] at hc
  have h12 := hc.1
  unfold cT12 at h12
  rw [wAll_ok] at h12
  unfold cT11 at h12
  rw [recv_def] at h12
  dsimp only at h12
  unfold cT10 at h12
  rw [pointOf_ok] at h12
  unfold cT9 at h12
  rw [cubicRounds_ok, cT8_ok', cT7_ok, cT6_ok hW, cT5_ok'] at h12
  exact h12

theorem layer_mono (t : Tok env) (second : Bool) (n nt D l : UInt64) :
    (IntMulC.layer (H := Model env) t second n nt D l).ok = true → t.ok = true := by
  intro h
  unfold IntMulC.layer at h
  dsimp only at h
  rw [loop_ok_eq _ _ St.ok (fun a i => pushAll_ok _ _ _)] at h
  simp only [pushAll_ok, draw_def, assertZero_ok, recv_def, IntMulC.pointOf, cubicRounds_ok, Bool.and_eq_true] at h
  exact h.1

theorem layers_mono (second : Bool) (n nt D : UInt64) :
    ∀ l (t : Tok env), (IntMulC.layers (H := Model env) second n nt D l t).ok = true → t.ok = true := by
  intro l t
  induction l, t using IntMulC.layers.induct (H := Model env) second n nt D with
  | case1 l t h ih =>
    rw [IntMulC.layers, dite_eq_left_of_eq_true (eq_true h)]; exact fun hok => layer_mono _ _ _ _ _ _ (ih hok)
  | case2 l t h => rw [IntMulC.layers, dite_eq_right_of_eq_false (eq_false h)]; exact id

theorem batch_mono (t : Tok env) (second : Bool) (pb yb div : UInt64) :
    (IntMulC.batch (H := Model env) t second pb yb div).ok = true → t.ok = true := by
  intro h
  unfold IntMulC.batch at h
  dsimp only at h
  have := layers_mono _ _ _ _ _ _ h
  rwa [pushAll_ok, pushAll_ok, pushAll_ok] at this

theorem resFn_ok (t3 : Tok env) : (resFn env t3).ok = (bT29 env t3).ok := by
  unfold resFn
  dsimp only
  rw [pushAll_ok, pushAll_ok]
  rfl

end Mono

theorem encBT_mono {cap cap' : Nat} (hc : cap ≤ cap') {dep : Nat → Nat} {n nt D l : Nat} {t : Tok env} {x : BT F}
    (h : encBT cap dep n nt D l t x) : encBT cap' dep n nt D l t x :=
  ⟨h.1, by have := h.2.1; omega, h.2.2⟩

/-! ## The whole receiver -/

variable (env) in
/-- The empty token: no entries, no challenges drawn, nothing failed. -/
abbrev t0 : Tok env := St.mk [] 0 true

section Enc

variable (env)

/-- After the column phase: its output claim at a first-batch state `bt` in the list. -/
def encCol (_ : Tok env) (co : ColC F) : Prop :=
  ∃ bt, encBT (2 ^ 30) (decode env.w).d0 (decode env.w).n (2 * (decode env.w).G) (decode env.w).D0 (decode env.w).D0
    (phase1Fn (t0 env)) bt ∧ co = colOutAt env (phase1Fn (t0 env)) bt

/-- After the second batch: both batches' states in the list. -/
def encB2 (_ : Tok env) (y : LeafC F) : Prop :=
  ∃ bt, encBT (2 ^ 30) (decode env.w).d0 (decode env.w).n (2 * (decode env.w).G) (decode env.w).D0 (decode env.w).D0
    (phase1Fn (t0 env)) bt
    ∧ encBT (2 ^ 39) (decode env.w).d1 (decode env.w).n (decode env.w).K (decode env.w).D1 (decode env.w).D1
      (b2Fn env (phase1Fn (t0 env))) y.1
    ∧ y.2 = colOutAt env (phase1Fn (t0 env)) bt

/-- After the bit phase: its output claim, both batches' states and the challenges drawn. -/
def encBit (t : Tok env) (o : BitC F) : Prop :=
  ∃ bt bt1, o = bitOutAt env (phase1Fn (t0 env)) bt bt1
    ∧ encBT (2 ^ 30) (decode env.w).d0 (decode env.w).n (2 * (decode env.w).G) (decode env.w).D0 (decode env.w).D0
      (phase1Fn (t0 env)) bt
    ∧ encBT (2 ^ 39) (decode env.w).d1 (decode env.w).n (decode env.w).K (decode env.w).D1 (decode env.w).D1
      (b2Fn env (phase1Fn (t0 env))) bt1
    ∧ t.d = (b2Fn env (phase1Fn (t0 env))).d + (7 + (decode env.w).m + (decode env.w).mm)

/-- After the last step: the evaluation claims, both batches' states and the challenges drawn. -/
def encFin (t : Tok env) (f : Final F) : Prop :=
  ∃ bt bt1, f = finalAt env (phase1Fn (t0 env))
    ∧ encBT (2 ^ 30) (decode env.w).d0 (decode env.w).n (2 * (decode env.w).G) (decode env.w).D0 (decode env.w).D0
      (phase1Fn (t0 env)) bt
    ∧ encBT (2 ^ 39) (decode env.w).d1 (decode env.w).n (decode env.w).K (decode env.w).D1 (decode env.w).D1
      (b2Fn env (phase1Fn (t0 env))) bt1
    ∧ t.d = (b2Fn env (phase1Fn (t0 env))).d + (7 + (decode env.w).m + (decode env.w).mm)

end Enc

section Chain

variable (hW : WordsOk env.w)
include hW

theorem cap0_bound :
    ([] : List F).length + (decode env.w).n + (decode env.w).G + (decode env.w).n + 2 * (decode env.w).G
      + 2 * (decode env.w).G * ((decode env.w).n + (decode env.w).D0)
      + (decode env.w).D0 * growth (decode env.w).n (2 * (decode env.w).G) (decode env.w).D0 < 2 ^ 30 := by
  have hn := n_le hW; have hG := G_lt hW; have hD := D0_le hW
  have h1 : 2 * (decode env.w).G * ((decode env.w).n + (decode env.w).D0) ≤ 2 ^ 11 * 62 :=
    Nat.mul_le_mul (by omega) (by omega)
  have h2 : growth (decode env.w).n (2 * (decode env.w).G) (decode env.w).D0 ≤ 4 + 4 * 2 ^ 11 + 7 * 62 + 2 ^ 11 * 62 := by
    unfold growth; omega
  have h3 : (decode env.w).D0 * growth (decode env.w).n (2 * (decode env.w).G) (decode env.w).D0
      ≤ 22 * (4 + 4 * 2 ^ 11 + 7 * 62 + 2 ^ 11 * 62) := Nat.mul_le_mul hD h2
  simp only [List.length_nil]
  omega

theorem cap1_bound (t3 : Tok env) (hL : t3.s.length < 2 ^ 30) :
    t3.s.length + colGrow env + (decode env.w).n + (decode env.w).K
      + (decode env.w).K * ((decode env.w).n + (decode env.w).D1)
      + (decode env.w).D1 * growth (decode env.w).n (decode env.w).K (decode env.w).D1 < 2 ^ 39 := by
  have hn := n_le hW; have hG := G_lt hW; have hD := D1_le hW; have hK := K_le hW; have hLB := LB_le hW
  have hkb := kb_le' hW; have hTW := twLen_le hW _ (Nat.le_refl _)
  have h1 : (decode env.w).K * ((decode env.w).n + (decode env.w).D1) ≤ 2 ^ 20 * 49 :=
    Nat.mul_le_mul (by omega) (by omega)
  have h2 : growth (decode env.w).n (decode env.w).K (decode env.w).D1 ≤ 4 + 4 * 2 ^ 20 + 7 * 49 + 2 ^ 20 * 49 := by
    unfold growth; omega
  have h3 : (decode env.w).D1 * growth (decode env.w).n (decode env.w).K (decode env.w).D1
      ≤ 9 * (4 + 4 * 2 ^ 20 + 7 * 49 + 2 ^ 20 * 49) := Nat.mul_le_mul hD h2
  unfold colGrow
  omega

variable (seg : Nat → BitVec 64) (mbit : Nat → Bool)

/-- **The compiled receiver's phases run `Plan.chain`** of the decoded plan at the model's
generator and basis, for every committed segment and mask: from the empty token, `bT29` (the
token before the result's pushes) holds exactly when `Plan.chain` accepts, and then the
evaluation claims are `finalAt`, with both batches' states in the scratch list. -/
theorem chain_runs :
    RunsAt ((decode env.w).chain seg env.g env.basis mbit) (t0 env) () (bT29 env (phase1Fn (t0 env))) (encFin env) := by
  have hc0 : (2 : Nat) ^ 30 ≤ 2 ^ 39 := Nat.pow_le_pow_right (by omega) (by omega)
  have hc1 : (2 : Nat) ^ 30 ≤ 2 ^ 40 := Nat.pow_le_pow_right (by omega) (by omega)
  have hc2 : (2 : Nat) ^ 39 ≤ 2 ^ 40 := Nat.pow_le_pow_right (by omega) (by omega)
  unfold Plan.chain
  exact RunsAt.comp (eB := encBit env) (RunsAt.comp (eB := encB2 env) (RunsAt.of_sameRun (RunsAt.comp (eB := encCol env) (RunsAt.comp
    (phase1_runs hW seg env.g (t0 env) (2 ^ 30) hc1 (cap0_bound hW))
    (fun bt hbt => RunsAt.weaken (col_runs hW seg env.g env.basis mbit (phase1Fn (t0 env)) bt (2 ^ 30) hc1 hbt)
      (fun co _ hco => ⟨bt, hbt, hco⟩))
    (colFn_mono' hW (phase1Fn (t0 env))))
    (fun co hco => by
      obtain ⟨bt, hbt, hco⟩ := hco
      subst hco
      have hL3 : (phase1Fn (t0 env)).s.length < 2 ^ 30 := by
        have := hbt.2.1; simp only [Nat.sub_self, Nat.zero_mul, Nat.add_zero] at this; exact this
      exact RunsAt.weaken (phase2b_runs hW seg env.g _ _ (phase1Fn (t0 env)) bt hbt.1 (by omega) (2 ^ 39) hc2
        (cap1_bound hW _ hL3)) (fun y _ hy => ⟨bt, hbt, hy.1.1, hy.1.2⟩))
    (fun hok => batch_mono _ _ _ _ _ hok)) (comp_assoc_sameRun _ _ _))
    (fun y hy => by
      obtain ⟨bt, hbt, hy1, hy2⟩ := hy
      obtain ⟨y1, y2⟩ := y
      simp only at hy1 hy2
      subst hy2
      exact RunsAt.weaken (bit_runs hW seg mbit (phase1Fn (t0 env)) bt y1 (2 ^ 39) (Nat.le_refl _) (encBT_mono hc0 hbt) hy1)
        (fun o hd ho => ⟨bt, y1, ho, hbt, hy1, by rw [hd, bitPhase_N]; rfl⟩))
    (bT29_mono (phase1Fn (t0 env))))
    (fun o ho => by
      obtain ⟨bt, bt1, ho, hbt, hbt1, hd⟩ := ho
      subst ho
      have hL3 : (phase1Fn (t0 env)).s.length < 2 ^ 30 := by
        have := hbt.2.1; simp only [Nat.sub_self, Nat.zero_mul, Nat.add_zero] at this; exact this
      have hLb : (b2Fn env (phase1Fn (t0 env))).s.length < 2 ^ 39 := by
        have := hbt1.2.1; simp only [Nat.sub_self, Nat.zero_mul, Nat.add_zero] at this; exact this
      refine ⟨id, fun hN0 => ?_⟩
      have hNm : (b2Fn env (phase1Fn (t0 env))).d + 7 + (decode env.w).m + (decode env.w).mm ≤ env.ch.length := by
        have h0 := hN0
        simp only [Red.step, Nat.add_zero] at h0
        omega
      have hN3 := b2_d_ge hW (phase1Fn (t0 env)) hbt.1 (by omega)
      exact (RunsAt.weaken (final_runs hW seg mbit (phase1Fn (t0 env)) hbt.1 (by omega) (by omega) (2 ^ 39) hc2 bt bt1
        (encBT_mono hc0 hbt) hbt1 hLb hNm _) (e' := encFin env) (fun f _ hf => ⟨bt, bt1, hf, hbt, hbt1, hd⟩)).run hN0)
    id

end Chain

/-- **`planOk` gives the plan's `OK`**, the hypothesis of `Plan.chain_sound` on the decoded plan. -/
theorem planOk_OK (hP : IntMulC.planOk (Model env) = true) : (decode env.w).OK :=
  decode_OK _ (planOk_words hP)

/-- **The compiled multiplier receiver runs `Plan.chain`.** For every model environment (statement
words `w`, generator, basis, strategy `env.P`, challenges `env.ch`) whose statement passes
`planOk`, every committed segment `seg` and mask `mbit`, on exactly `chain.N` challenges:
`IntMulC.receive` from the empty token accepts exactly when `Plan.chain` accepts on the
strategy's messages and the challenges, has then drawn all of them, and its scratch list ends in
the segment value, the mask value, `θ ++ ρ_w` (`6 + m` entries) and `θ ++ ρ_m` (`6 + mm`) of the
evaluation claims `Plan.chain` hands over (the last `2 + 12 + m + mm` entries
`IntMulCo::verify_in` reads).

Hypotheses: `hP` is what the receiver checks first (`IntMulCo::batch` refuses a statement that
fails `intmul_lean::plan_ok`); `hch` fixes the number of challenges the transcript supplies.
With `planOk_OK`, `Plan.chain_sound` (which also needs a characteristic-2 ring) then bounds the
probability that this run accepts a false statement. -/
theorem receive_chain (hP : IntMulC.planOk (Model env) = true) (seg : Nat → BitVec 64) (mbit : Nat → Bool)
    (hch : env.ch.length = ((decode env.w).chain seg env.g env.basis mbit).N) :
    ((IntMulC.receive (H := Model env) (t0 env)).ok = true ↔
        (((decode env.w).chain seg env.g env.basis mbit).run env.P () env.ch).isSome) ∧
      ∀ b, ((decode env.w).chain seg env.g env.basis mbit).run env.P () env.ch = some b →
        (IntMulC.receive (H := Model env) (t0 env)).d = env.ch.length ∧
        b.2.2.1.length = 6 + (decode env.w).m ∧ b.2.2.2.length = 6 + (decode env.w).mm ∧
        ∃ pre : List F, (IntMulC.receive (H := Model env) (t0 env)).s
          = pre ++ [b.1, b.2.1] ++ b.2.2.1 ++ b.2.2.2 := by
  have hW := planOk_words hP
  have hs : stratAt env 0 = env.P := by funext p; simp [stratAt]
  have hc : (env.ch.drop 0).take ((decode env.w).chain seg env.g env.basis mbit).N = env.ch := by
    rw [List.drop_zero, ← hch, List.take_length]
  obtain ⟨hok, hb⟩ := (chain_runs hW seg mbit).run (by show 0 + _ ≤ _; omega)
  simp only [hs, hc, Bool.true_and] at hok hb
  rw [receive_eq hP, resFn_ok, hok]
  refine ⟨Iff.rfl, fun b hrun => ?_⟩
  obtain ⟨hd, bt, bt1, hf, hbt, hbt1, hd'⟩ := hb b hrun
  subst hf
  have hL3 : (phase1Fn (t0 env)).s.length < 2 ^ 30 := by
    have := hbt.2.1; simp only [Nat.sub_self, Nat.zero_mul, Nat.add_zero] at this; exact this
  have hLb : (b2Fn env (phase1Fn (t0 env))).s.length < 2 ^ 39 := by
    have := hbt1.2.1; simp only [Nat.sub_self, Nat.zero_mul, Nat.add_zero] at this; exact this
  have hNm : (b2Fn env (phase1Fn (t0 env))).d + 7 + (decode env.w).m + (decode env.w).mm ≤ env.ch.length := by omega
  have hN3 := b2_d_ge hW (phase1Fn (t0 env)) hbt.1 (by omega)
  have hc0 : (2 : Nat) ^ 30 ≤ 2 ^ 39 := Nat.pow_le_pow_right (by omega) (by omega)
  rw [resFn_eq hW (phase1Fn (t0 env)) hbt.1 (by omega) (by omega) (2 ^ 39) (Nat.pow_le_pow_right (by omega) (by omega))
    bt bt1 (encBT_mono hc0 hbt) hbt1 hLb hNm]
  have hth := thv_length hW (phase1Fn (t0 env)) (by omega) (by omega)
  have hrw := rwv_length hW (phase1Fn (t0 env)) (by omega) (by omega)
  have hrm := rmv_length hW (phase1Fn (t0 env)) hbt.1 (by omega) (by omega) (2 ^ 39)
    (Nat.pow_le_pow_right (by omega) (by omega)) bt bt1 (encBT_mono hc0 hbt) hbt1 hLb hNm
  refine ⟨by rw [hd, hch]; omega, ?_, ?_, (bT29 env (phase1Fn (t0 env))).s, rfl⟩
  · show (thv env _ ++ rwv env _).length = _; simp [hth, hrw]
  · show (thv env _ ++ rmv env _).length = _; simp [hth, hrm]

end Dsig.Verifier.IntMulCReceiveRun

#assert_std_axioms Dsig.Verifier.IntMulCReceiveRun.receive_chain Dsig.Verifier.IntMulCReceiveRun.chain_runs
  Dsig.Verifier.IntMulCReceiveRun.receive_eq Dsig.Verifier.IntMulCReceiveRun.planOk_OK
  Dsig.Verifier.IntMulCReceiveRun.comp_assoc_sameRun
