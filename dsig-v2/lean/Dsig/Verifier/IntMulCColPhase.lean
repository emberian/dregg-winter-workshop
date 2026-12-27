import Dsig.Verifier.IntMulCColRun
import Dsig.Spine.IntMulSound.Compose

/-! # The compiled receiver's column phase runs `Plan.colPhase`, then the second batch

From the token `t3` the first batch leaves, `colFn` (the receiver's column phase, ending in the
Frobenius step's final check) runs the column phase of the decoded plan on the first batch's
leaf claims: `col_runs`. Its output claim is explicit (`colOutAt`): the first batch's state,
the sent columns `msg3`, `γ` (`gam`), `Q` (`qv`), `r2` (`r2v`) and message `5` (`msg5`), so the
later phases read every position through the token lemmas of `IntMulCColRun`.

* `colFn_eq`: the final check at the model is
  `c' = Σ_c W_c(r2) + Σ_k B_k (Âbar_k + 1)` on the Frobenius sum-check's last claim `c'`.
* `step3_runs`, `zero_runs`, `step4_runs`, `sc_runs`, `step5_runs`: the five steps of `colRed`,
  each a `RunsAt` between consecutive tokens; `col_runs` composes them.
* `colFn_d`, `colFn_len`: the challenges and entries the column phase takes (`colGrow`).
* `batch_grows` (and `loop_grows`, `layer_grows`, …): a batch only appends to the scratch list.
* `phase2b_runs`: the receiver's second batch (`b2Fn`) runs `toTree1` and then
  `batchTreeRed tree1` framed with the column phase's claim, ending in the second batch's state
  at its depth (`encBT`), the column phase's output, and a list extending `colFn`'s.
-/

namespace Dsig.Verifier.IntMulCColPhase

open Dsig.Spine.IntMulSound Dsig.Piop CommRingOps LawfulCommRing
open Dsig.Verifier.IntMulCSound Dsig.Verifier.IntMulCRun Dsig.Verifier.IntMulCTreeRun
open Dsig.Verifier.IntMulCBatchRun Dsig.Verifier.IntMulCWords Dsig.Verifier.IntMulCDyn
open Dsig.Verifier.IntMulCRootRun Dsig.Verifier.IntMulCColRun
open Dsig.BinField (sqIter)
open Dsig.Piop.Twist

set_option autoImplicit false
set_option linter.unusedSectionVars false

variable {F : Type} [LawfulIntegralDomain F] [DecidableEq F] {env : Env F}

/-! ## The final check at the model -/

section Final

variable (hW : WordsOk env.w) (t3 : Tok env) (h : SS env ≤ t3.s.length) (hL : t3.s.length < 2 ^ 40)
  (hN : (cT8 env t3).d + (decode env.w).n ≤ env.ch.length)
include hW h hL hN

theorem cT12_len : (cT12 env t3).s.length
    = (cT11 env t3).s.length + twLen env (decode env.w).G + (decode env.w).LB := by
  rw [cT12_eq hW t3 h hL hN]
  simp only [List.length_append, List.length_map, List.length_range, flatMap_len]
  rw [show blockOff (fun i => (twG env t3 i).length) (decode env.w).G = twLen env (decode env.w).G from
    blockOff_congr _ _ _ fun i _ => twG_length t3 i]

/-- **The Frobenius step's final check** at the model: the sum-check's last claim against
`Σ_c W_c(r2) + Σ_k B_k (Âbar_k + 1)`, the sent values read from message `5`. -/
theorem colFn_eq : colFn env t3 = St.mk (cT12 env t3).s ((cT8 env t3).d + (decode env.w).n)
    ((cT8 env t3).ok && decide (scRunC (frobQ env t3) 3 [] (add (twTot env t3) (qv env t3)) (r2v env t3)
      = add (sumTo (wcol env t3) (decode env.w).LB)
          (sumTo (fun k => mul (add ((msg5 env t3).getD k zero) one) ((msg5 env t3).getD ((decode env.w).K + k) zero))
            (decode env.w).K))) := by
  have hG := G_lt hW; have hn := n_le hW; have hK := K_le hW; have hLB := LB_le hW
  have h11 := len11_bd hW t3 h hL hN
  have hTW := twLen_le hW _ (Nat.le_refl _)
  have l11 := cT11_len hW t3 h hL hN
  have l9 := cT9_len hW t3 h hL hN
  have l8 := cT8_len hW t3 h hL
  have l10 : (cT10 env t3).s.length = (cT9 env t3).s.length + (decode env.w).n := by
    rw [cT10_eq hW t3 h hL hN]; simp [r2v_length (env := env) t3 hN]
  have e12 := cT12_eq hW t3 h hL hN
  have e11 := cT11_eq hW t3 h hL hN
  have p9 : (cT9 env t3).s <+: (cT12 env t3).s := by
    rw [e12, e11, cT10_eq hW t3 h hL hN, List.append_assoc, List.append_assoc, List.append_assoc]
    exact List.prefix_append _ _
  have p11 : (cT11 env t3).s <+: (cT12 env t3).s := by
    rw [e12, List.append_assoc]; exact List.prefix_append _ _
  -- the last claim
  have hc : (IntMulC.Ops.get (H := Model env) (cT12 env t3)
      (IntMulC.Ops.len (H := Model env) (cT9 env t3) - 1) : F)
      = scRunC (frobQ env t3) 3 [] (add (twTot env t3) (qv env t3)) (r2v env t3) := by
    rw [get_def, len_def, u_sub (by rw [u_ofNat (by omega)]; simp; omega), u_ofNat (by omega),
      show (1 : UInt64).toNat = 1 from rfl, getD_pre p9 (by omega),
      show (cT9 env t3).s.length - 1 = (cT8 env t3).s.length + 5 * (decode env.w).n by omega,
      cT9_claim hW t3 h hL hN]
  -- the sent values
  have hm : ∀ i, i < 2 * (decode env.w).K →
      (cT12 env t3).s.getD ((cT10 env t3).s.length + i) zero = (msg5 env t3).getD i zero := by
    intro i hi
    rw [getD_pre p11 (by omega), e11, getD_mid, IntMulCSound.getD_range_map _ _ _ hi]
  -- the weights
  have hw : ∀ c, c < (decode env.w).LB →
      (cT12 env t3).s.getD ((cT11 env t3).s.length + twLen env (decode env.w).G + c) zero = wcol env t3 c := by
    intro c hc
    have hl : ((cT11 env t3).s ++ (List.range (decode env.w).G).flatMap (twG env t3)).length
        = (cT11 env t3).s.length + twLen env (decode env.w).G := by
      rw [List.length_append, flatMap_len]
      exact congrArg _ (blockOff_congr _ _ _ fun i _ => twG_length t3 i)
    rw [e12, ← hl, getD_mid, IntMulCSound.getD_range_map _ _ _ hc]
  unfold colFn
  dsimp only
  rw [assertZero_def]
  rw [hc, sum_eq, sum_eq, lbTot_eq hW, kTot_eq hW, u_ofNat (by omega), u_ofNat (by omega), gOf_eq (env := env),
    len_def, twistPos_eq hW t3 _ (Nat.le_refl _), len_def]
  have hW' : sumTo (fun k => (IntMulC.Ops.get (H := Model env) (cT12 env t3)
      (UInt64.ofNat ((cT11 env t3).s.length + twLen env (decode env.w).G) + UInt64.ofNat k) : F)) (decode env.w).LB
      = sumTo (wcol env t3) (decode env.w).LB := by
    apply sumTo_congr
    intro c hc
    rw [get_def, ← UInt64.ofNat_add, u_ofNat (by omega), hw c hc]
  have hA : sumTo (fun k => (IntMulC.Ops.mul (H := Model env) (T := Tok env) (IntMulC.Ops.get (H := Model env) (cT12 env t3)
      (UInt64.ofNat (cT10 env t3).s.length + UInt64.ofNat (decode env.w).K + UInt64.ofNat k))
      (IntMulC.Ops.add (H := Model env) (T := Tok env) (IntMulC.Ops.get (H := Model env) (cT12 env t3) (UInt64.ofNat (cT10 env t3).s.length
        + UInt64.ofNat k)) (IntMulC.one (H := Model env) (T := Tok env))) : F)) (decode env.w).K
      = sumTo (fun k => mul (add ((msg5 env t3).getD k zero) one) ((msg5 env t3).getD ((decode env.w).K + k) zero))
          (decode env.w).K := by
    apply sumTo_congr
    intro k hk
    rw [mul_def, add_def, get_def, get_def, one_def, ← UInt64.ofNat_add, ← UInt64.ofNat_add, ← UInt64.ofNat_add,
      u_ofNat (by omega), u_ofNat (by omega), Nat.add_assoc, hm _ (by omega), hm _ (by omega), mul_comm]
  have hd : (cT12 env t3).d = (cT8 env t3).d + (decode env.w).n := by rw [e12, e11]
  have hok : (cT12 env t3).ok = (cT8 env t3).ok := by rw [e12, e11]
  rw [hW', hA, sub_def, decide_sub_eq, hd, hok, add_def]

end Final

/-! ## The verdict only conjoins -/

theorem wAll_ok (t : Tok env) (sb0 n D0 gb kb r2b : UInt64) :
    (IntMulC.wAll (H := Model env) t sb0 n D0 gb kb r2b).ok = t.ok := by
  unfold IntMulC.wAll
  dsimp only
  refine (loop_ok_eq (α := Tok env) _ _ St.ok (fun a i => loop_ok_eq (α := Tok env) _ _ St.ok
    (fun b k => pushAll_ok _ _ _) 0 a) 0 _).trans ?_
  exact loop_ok_eq (α := Tok env) _ _ St.ok (fun a i => by
    unfold IntMulC.twistTab; dsimp only
    exact loop_ok_eq (α := Tok env) _ _ St.ok (fun b j => by
      dsimp only [IntMulC.twistBlock]; rw [push_def]; exact pushAll_ok _ _ _) 0 a) 0 _

theorem colFn_mono (hW : WordsOk env.w) (t3 : Tok env) (h : SS env ≤ t3.s.length) (hL : t3.s.length < 2 ^ 40) :
    (colFn env t3).ok = true → t3.ok = true := by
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
  rw [cubicRounds_ok, (cT8_eq hW t3 h hL).2.1, cT7_ok, cT6_ok, cT5_eq hW t3 h hL] at h12
  exact h12

/-! ## The five steps of `colRed` -/

section Steps

variable (env)

/-- The columns' context: the first batch's state and the sent columns. -/
noncomputable def x3At (t3 : Tok env) (bt : BT F) : Ctx3 F := (bt, msg3 t3)

/-- What the column phase ends in. -/
noncomputable def colOutAt (t3 : Tok env) (bt : BT F) : ColC F :=
  (((x3At env t3 bt, gam env t3), qv env t3), r2v env t3, msg5 env t3)

end Steps

section Steps2

variable (hW : WordsOk env.w) (t3 : Tok env) (h : SS env ≤ t3.s.length) (hL : t3.s.length < 2 ^ 40)
  (hN : t3.d + ((decode env.w).kb + (decode env.w).n) ≤ env.ch.length)
include hW h hL hN

omit hN in
theorem cT5_d : (cT5 env t3).d = t3.d := by rw [cT5_eq hW t3 h hL]

theorem cT6_eq' : cT6 env t3 = St.mk ((cT5 env t3).s ++ (env.ch.drop t3.d).take (decode env.w).kb)
    (t3.d + (decode env.w).kb) t3.ok := by
  rw [cT6_eq hW t3 (by rw [cT5_d hW t3 h hL]; omega), cT5_d hW t3 h hL, cT5_eq hW t3 h hL]

theorem cT8_d' : (cT8 env t3).d = t3.d + (decode env.w).kb := by
  rw [cT8_d hW t3 h hL, cT6_eq' hW t3 h hL hN]

theorem hN8 : (cT8 env t3).d + (decode env.w).n ≤ env.ch.length := by rw [cT8_d' hW t3 h hL hN]; omega

theorem gam_eq : gam env t3 = (env.ch.drop t3.d).take (decode env.w).kb := by
  unfold gam
  rw [cT6_eq' hW t3 h hL hN, ← Nat.add_zero (cT5 env t3).s.length]
  simp only []
  have hl : ((env.ch.drop t3.d).take (decode env.w).kb).length = (decode env.w).kb := by simp; omega
  rw [vec_mid]
  have := vec_self ((env.ch.drop t3.d).take (decode env.w).kb)
  rwa [hl] at this

theorem cT10_d : (cT10 env t3).d = (cT8 env t3).d + (decode env.w).n := by
  rw [cT10_eq hW t3 h hL (hN8 hW t3 h hL hN), cT9_eq hW t3 h hL (hN8 hW t3 h hL hN)]; rfl

theorem cT10_ok : (cT10 env t3).ok = (cT8 env t3).ok := by
  rw [cT10_eq hW t3 h hL (hN8 hW t3 h hL hN), cT9_eq hW t3 h hL (hN8 hW t3 h hL hN)]; rfl

omit hN in
/-- Step `3`: the sent columns. -/
theorem step3_runs (inA : BT F → Bool) (bt : BT F) :
    RunsAt (Red.step 3 (fun o msg => some (o, msg)) inA : Red F (BT F) (Ctx3 F)) t3 bt (cT5 env t3)
      (fun _ x => x = x3At env t3 bt) where
  mono hok := by rwa [cT5_eq hW t3 h hL] at hok
  run _ := by
    refine ⟨by rw [cT5_eq hW t3 h hL]; simp [Red.step], fun b hb => ⟨by rw [cT5_d hW t3 h hL]; rfl, ?_⟩⟩
    simp only [Red.step, stratAt, List.append_nil, Option.some.injEq] at hb
    exact hb.symm

/-- `γ`: `kb` challenges. -/
theorem zero_runs (tab : Ctx3 F → Nat → F) (ok : Ctx3 F → Bool) (x : Ctx3 F) :
    RunsAt (zeroRed (decode env.w).kb tab ok) (cT5 env t3) x (cT6 env t3)
      (fun _ y => y = (x, gam env t3)) where
  mono hok := by rwa [cT6_ok] at hok
  run _ := by
    refine ⟨by rw [cT6_ok]; simp [zeroRed], fun b hb => ⟨by rw [cT6_eq' hW t3 h hL hN, cT5_d hW t3 h hL]; rfl, ?_⟩⟩
    simp only [zeroRed, Option.some.injEq] at hb
    rw [← hb, gam_eq hW t3 h hL hN, cT5_d hW t3 h hL]

omit hN in
/-- Step `4`: `Q` and the twisted claim. -/
theorem step4_runs (seg : Nat → BitVec 64) (gen : F) (inA : Ctx3 F × List F → Bool) (bt : BT F) :
    RunsAt (Red.step 4 (twistStep ((decode env.w).cols seg gen)) inA) (cT6 env t3) (x3At env t3 bt, gam env t3)
      (cT8 env t3) (fun _ y => y = (((x3At env t3 bt, gam env t3), qv env t3), add (twTot env t3) (qv env t3))) where
  mono hok := by rwa [cT8_ok hW t3 h hL] at hok
  run _ := by
    refine ⟨by rw [cT8_ok hW t3 h hL]; simp [Red.step, twistStep],
      fun b hb => ⟨by rw [cT8_d hW t3 h hL]; rfl, ?_⟩⟩
    simp only [Red.step, twistStep, stratAt, List.append_nil, Option.some.injEq] at hb
    rw [← hb]
    rfl

/-- The Frobenius sum-check: `r2` and its last claim. -/
theorem sc_runs (ts : Ctx4 F → List (Term F)) (ok : Ctx4 F → Bool) (c4 : Ctx4 F) :
    RunsAt (scRedC 6 (decode env.w).n 3 ts ok) (cT8 env t3) (c4, add (twTot env t3) (qv env t3)) (cT10 env t3)
      (fun _ y => y = (c4, r2v env t3, scRunC (frobQ env t3) 3 [] (add (twTot env t3) (qv env t3)) (r2v env t3))) where
  mono hok := by rwa [cT10_ok hW t3 h hL hN] at hok
  run _ := by
    refine ⟨by rw [cT10_ok hW t3 h hL hN]; simp [scRedC], fun b hb => ⟨cT10_d hW t3 h hL hN, ?_⟩⟩
    simp only [scRedC, Option.some.injEq] at hb
    rw [← hb]
    rfl

omit hW h hL hN in
/-- The Frobenius step's final check at the sent values is `colFn_eq`'s. -/
theorem frobCheck_eq (seg : Nat → BitVec 64) (gen : F) (bt : BT F)
    (hr1 : ∀ g, g < (decode env.w).G → ((bt.2.2 (2 * g)).1).take (decode env.w).n = r1G env t3 g) :
    frobCheck ((decode env.w).cols seg gen) (colPt ((decode env.w).cols seg gen) (decode env.w).n (x3At env t3 bt))
      (gam env t3) (r2v env t3) (fun k => (msg5 env t3).getD k zero)
      (fun k => (msg5 env t3).getD (((decode env.w).cols seg gen).K + k) zero)
    = add (sumTo (wcol env t3) (decode env.w).LB)
        (sumTo (fun k => mul (add ((msg5 env t3).getD k zero) one) ((msg5 env t3).getD ((decode env.w).K + k) zero))
          (decode env.w).K) := by
  unfold frobCheck
  congr 1
  apply sumTo_congr
  intro c hc
  have hg : ((decode env.w).colOf c).1 < (decode env.w).G := (blockOf_lt (decode env.w).LBg (decode env.w).G c hc).1
  unfold wCol wcol
  show mul (eqTab (gam env t3) c) (eqPoints (((bt.2.2 (2 * ((decode env.w).colOf c).1)).1.take (decode env.w).n).map
    fun r => sqIter r ((decode env.w).jcol c)) (r2v env t3)) = _
  rw [hr1 ((decode env.w).colOf c).1 hg]

/-- Step `5`: the sent `Âbar_k` and `B_k` and the final check. -/
theorem step5_runs (seg : Nat → BitVec 64) (gen : F) (inA : Ctx4 F × List F × F → Bool) (bt : BT F)
    (hr1 : ∀ g, g < (decode env.w).G → ((bt.2.2 (2 * g)).1).take (decode env.w).n = r1G env t3 g) :
    RunsAt (Red.step 5 (frobFinal ((decode env.w).cols seg gen) (decode env.w).n) inA) (cT10 env t3)
      (((x3At env t3 bt, gam env t3), qv env t3), r2v env t3,
        scRunC (frobQ env t3) 3 [] (add (twTot env t3) (qv env t3)) (r2v env t3))
      (colFn env t3) (fun _ co => co = colOutAt env t3 bt) where
  mono hok := by
    rw [colFn_eq hW t3 h hL (hN8 hW t3 h hL hN), Bool.and_eq_true] at hok
    rw [cT10_ok hW t3 h hL hN]; exact hok.1
  run _ := by
    have hrun : (Red.step 5 (frobFinal ((decode env.w).cols seg gen) (decode env.w).n) inA).run
        (stratAt env (cT10 env t3).d) (((x3At env t3 bt, gam env t3), qv env t3), r2v env t3,
          scRunC (frobQ env t3) 3 [] (add (twTot env t3) (qv env t3)) (r2v env t3))
          ((env.ch.drop (cT10 env t3).d).take
            (Red.step 5 (frobFinal ((decode env.w).cols seg gen) (decode env.w).n) inA).N)
        = if scRunC (frobQ env t3) 3 [] (add (twTot env t3) (qv env t3)) (r2v env t3)
            = add (sumTo (wcol env t3) (decode env.w).LB)
              (sumTo (fun k => mul (add ((msg5 env t3).getD k zero) one) ((msg5 env t3).getD ((decode env.w).K + k) zero))
                (decode env.w).K)
          then some (colOutAt env t3 bt) else none := by
      simp only [Red.step, frobFinal, stratAt, List.append_nil, cT10_d hW t3 h hL hN]
      rw [show env.P (env.ch.take ((cT8 env t3).d + (decode env.w).n)) 5 = msg5 env t3 from rfl,
        frobCheck_eq (env := env) t3 seg gen bt hr1, r2v_length (env := env) t3 (hN8 hW t3 h hL hN)]
      simp only [true_and]
      rfl
    rw [hrun, colFn_eq hW t3 h hL (hN8 hW t3 h hL hN), cT10_ok hW t3 h hL hN]
    refine ⟨?_, fun b hb => ⟨by rw [cT10_d hW t3 h hL hN]; rfl, ?_⟩⟩
    · by_cases hc : scRunC (frobQ env t3) 3 [] (add (twTot env t3) (qv env t3)) (r2v env t3)
          = add (sumTo (wcol env t3) (decode env.w).LB)
            (sumTo (fun k => mul (add ((msg5 env t3).getD k zero) one) ((msg5 env t3).getD ((decode env.w).K + k) zero))
              (decode env.w).K)
      · rw [ite_eq_left hc, decide_eq_true hc]; rfl
      · rw [ite_eq_right hc, decide_eq_false hc]; rfl
    · split at hb
      · exact (Option.some.inj hb).symm
      · cases hb

end Steps2

theorem colPhase_N (seg : Nat → BitVec 64) (gen : F) (basis : Nat → F) (mbit : Nat → Bool) :
    ((decode env.w).colPhase seg gen basis mbit).N = (decode env.w).kb + (decode env.w).n := by
  simp only [Plan.colPhase, colRed, Red.comp_N, Red.step, zeroRed, scRedC]; omega

/-- **The compiled column phase runs `Plan.colPhase`** of the decoded plan: from the token `t3`
the first batch leaves, with its state at its depth below `cap` (`encBT`, what `phase1_runs`
ends in), `colFn` accepts exactly when the column phase does, and its output claim is
`colOutAt t3 bt`. -/
theorem col_runs (hW : WordsOk env.w) (seg : Nat → BitVec 64) (gen : F) (basis : Nat → F) (mbit : Nat → Bool)
    (t3 : Tok env) (bt : BT F) (cap : Nat) (hcap : cap ≤ 2 ^ 40)
    (hbt : encBT cap (decode env.w).d0 (decode env.w).n (2 * (decode env.w).G) (decode env.w).D0 (decode env.w).D0 t3 bt) :
    RunsAt ((decode env.w).colPhase seg gen basis mbit) t3 bt (colFn env t3) (fun _ co => co = colOutAt env t3 bt) := by
  obtain ⟨hS, hcapL, _, _, hleaf⟩ := hbt
  have h : SS env ≤ t3.s.length := hS
  simp only [Nat.sub_self, Nat.zero_mul, Nat.add_zero] at hcapL
  have hL : t3.s.length < 2 ^ 40 := by omega
  have hr1 : ∀ g, g < (decode env.w).G → ((bt.2.2 (2 * g)).1).take (decode env.w).n = r1G env t3 g := by
    intro g hg
    have hd : (decode env.w).d0 (2 * g) ≤ (decode env.w).D0 := le_maxDepth _ _ _ (by omega)
    rw [(hleaf (2 * g) (by omega) hd).2, vec_add, List.take_left' (vec_length _ _ _)]
    unfold r1G lpN SS
    congr 1
    omega
  refine ⟨colFn_mono hW t3 h hL, fun hN => ?_⟩
  rw [colPhase_N] at hN
  have R : RunsAt ((decode env.w).colPhase seg gen basis mbit) t3 bt (colFn env t3)
      (fun _ co => co = colOutAt env t3 bt) := by
   unfold Plan.colPhase colRed
   exact RunsAt.comp (RunsAt.comp (RunsAt.comp (RunsAt.comp
    (step3_runs hW t3 h hL (colIn ((decode env.w).cols seg gen) (decode env.w).n (decode env.w).kbg
      ((decode env.w).carry0 seg gen)) bt)
    (fun b hb => by subst hb; exact zero_runs hW t3 h hL hN _ _ _)
    (fun hok => by rwa [cT6_ok] at hok))
    (fun b hb => by subst hb; exact step4_runs hW t3 h hL seg gen _ bt)
    (fun hok => by rwa [cT8_ok hW t3 h hL] at hok))
    (fun b hb => by subst hb; exact sc_runs hW t3 h hL hN _ _ _)
    (fun hok => by rwa [cT10_ok hW t3 h hL hN] at hok))
    (fun b hb => by subst hb; exact step5_runs hW t3 h hL hN seg gen _ bt hr1)
    (fun hok => (step5_runs hW t3 h hL hN seg gen (fun _ => true) bt hr1).mono hok)
  exact R.run (by rw [colPhase_N]; omega)

/-! ## The scratch list only grows -/

section Grows

theorem loop_grows (n : UInt64) (f : Tok env → UInt64 → Tok env) (hf : ∀ a i, a.s <+: (f a i).s) :
    ∀ i acc, acc.s <+: (IntMulC.loop n f i acc).s := by
  intro i acc
  induction i, acc using IntMulC.loop.induct n f with
  | case1 i acc h ih => rw [IntMulC.loop, dite_eq_left_of_eq_true (eq_true h)]; exact (hf acc i).trans ih
  | case2 i acc h => rw [IntMulC.loop, dite_eq_right_of_eq_false (eq_false h)]; exact List.prefix_refl _

theorem push_grows (t : Tok env) (x : Model env) : t.s <+: (IntMulC.Ops.push t x).s := by
  rw [push_def]; exact List.prefix_append _ _

theorem draw_grows (t : Tok env) : t.s <+: (IntMulC.Ops.draw (H := Model env) t).s := by
  rw [draw_def]; exact List.prefix_append _ _

theorem recv_grows (t : Tok env) (tag k : UInt64) : t.s <+: (IntMulC.Ops.recv (H := Model env) t tag k).s := by
  rw [recv_def]; exact List.prefix_append _ _

theorem assertZero_grows (t : Tok env) (x : Model env) : t.s <+: (IntMulC.Ops.assertZero t x).s := by
  rw [assertZero_def]; exact List.prefix_refl _

theorem pushAll_grows (t : Tok env) (n : UInt64) (f : Tok env → UInt64 → Model env) :
    t.s <+: (IntMulC.pushAll t n f).s := by
  unfold IntMulC.pushAll; exact loop_grows _ _ (fun a i => push_grows _ _) _ _

theorem cubicRounds_grows (t : Tok env) (c : Model env) (vars tag : UInt64) :
    t.s <+: (IntMulC.cubicRounds t c vars tag).s := by
  unfold IntMulC.cubicRounds
  exact (push_grows _ _).trans (loop_grows _ _ (fun a i => by
    dsimp only
    exact ((recv_grows _ _ _).trans (draw_grows _)).trans (push_grows _ _)) _ _)

theorem layer_grows (t : Tok env) (second : Bool) (n nt D l : UInt64) :
    t.s <+: (IntMulC.layer (H := Model env) t second n nt D l).s := by
  unfold IntMulC.layer
  dsimp only
  refine List.IsPrefix.trans ?_ (loop_grows _ _ (fun a i => pushAll_grows _ _ _) _ _)
  refine List.IsPrefix.trans ?_ (pushAll_grows _ _ _)
  refine List.IsPrefix.trans ?_ (pushAll_grows _ _ _)
  refine List.IsPrefix.trans ?_ (draw_grows _)
  refine List.IsPrefix.trans ?_ (assertZero_grows _ _)
  refine List.IsPrefix.trans ?_ (pushAll_grows _ _ _)
  refine List.IsPrefix.trans ?_ (recv_grows _ _ _)
  refine List.IsPrefix.trans ?_ (cubicRounds_grows _ _ _ _)
  refine List.IsPrefix.trans ?_ (pushAll_grows _ _ _)
  exact draw_grows _

theorem layers_grows (second : Bool) (n nt D : UInt64) :
    ∀ l (t : Tok env), t.s <+: (IntMulC.layers (H := Model env) second n nt D l t).s := by
  intro l t
  induction l, t using IntMulC.layers.induct (H := Model env) second n nt D with
  | case1 l t h ih => rw [IntMulC.layers, dite_eq_left_of_eq_true (eq_true h)]; exact (layer_grows _ _ _ _ _ _).trans ih
  | case2 l t h => rw [IntMulC.layers, dite_eq_right_of_eq_false (eq_false h)]; exact List.prefix_refl _

/-- **A batch only appends** to the scratch list. -/
theorem batch_grows (t : Tok env) (second : Bool) (pb yb div : UInt64) :
    t.s <+: (IntMulC.batch (H := Model env) t second pb yb div).s := by
  unfold IntMulC.batch
  dsimp only
  exact (((pushAll_grows _ _ _).trans (pushAll_grows _ _ _)).trans (pushAll_grows _ _ _)).trans (layers_grows _ _ _ _ _ _)

end Grows

/-! ## The challenge count the column phase leaves, on any challenges -/

section Count

theorem loop_val_eq {α β : Type} (n : UInt64) (f : α → UInt64 → α) (g : α → β)
    (hf : ∀ a i, g (f a i) = g a) : ∀ i acc, g (IntMulC.loop n f i acc) = g acc := by
  intro i acc
  induction i, acc using IntMulC.loop.induct n f with
  | case1 i acc h ih => rw [IntMulC.loop, dite_eq_left_of_eq_true (eq_true h), ih, hf]
  | case2 i acc h => rw [IntMulC.loop, dite_eq_right_of_eq_false (eq_false h)]

theorem pushAll_d (t : Tok env) (n : UInt64) (f : Tok env → UInt64 → Model env) : (IntMulC.pushAll t n f).d = t.d := by
  unfold IntMulC.pushAll
  exact loop_val_eq n (fun (t' : Tok env) i => IntMulC.Ops.push t' (f t' i)) St.d (fun _ _ => rfl) 0 t

theorem colFn_d (hW : WordsOk env.w) (t3 : Tok env) (h : SS env ≤ t3.s.length) (hL : t3.s.length < 2 ^ 40) :
    (colFn env t3).d = t3.d + (decode env.w).kb + (decode env.w).n := by
  have hkb := kb_le' hW; have hn := n_le hW
  have d6 : (cT6 env t3).d = t3.d + (decode env.w).kb := by
    unfold cT6; rw [kb_eq hW]
    exact loop_pred (decode env.w).kb _ (fun j (t : Tok env) => t.d = t3.d + j) (by omega) _
      (by rw [cT5_eq hW t3 h hL]; rfl) (fun j b _ hb => by rw [draw_def]; simp only []; omega)
  have d9 : (cT9 env t3).d = (cT8 env t3).d + (decode env.w).n := by
    unfold cT9 IntMulC.cubicRounds; rw [nOf_eq (env := env)]
    exact loop_pred (decode env.w).n _ (fun j (t : Tok env) => t.d = (cT8 env t3).d + j) (by omega) _ rfl
      (fun j b _ hb => by dsimp only; rw [push_def, draw_def, recv_def]; simp only []; omega)
  have d12 : (cT12 env t3).d = (cT9 env t3).d := by
    unfold cT12 IntMulC.wAll cT11 cT10 IntMulC.pointOf
    dsimp only
    refine (loop_val_eq (α := Tok env) _ _ St.d (fun a i => loop_val_eq (α := Tok env) _ _ St.d
      (fun b k => pushAll_d _ _ _) 0 a) 0 _).trans ?_
    refine (loop_val_eq (α := Tok env) _ _ St.d (fun a i => by
        unfold IntMulC.twistTab; dsimp only
        exact loop_val_eq (α := Tok env) _ _ St.d (fun b j => by
          dsimp only [IntMulC.twistBlock]; rw [push_def]; exact pushAll_d _ _ _) 0 a) 0 _).trans ?_
    rw [recv_def]
    exact pushAll_d _ _ _
  unfold colFn; dsimp only
  rw [assertZero_def]
  show (cT12 env t3).d = _
  rw [d12, d9, cT8_d hW t3 h hL, d6]

end Count

/-! ## The second batch -/

section Second

variable (env)

/-- The column phase's growth of the scratch list. -/
def colGrow : Nat :=
  (decode env.w).LB + 2 * (decode env.w).G + (decode env.w).kb + 3 + 4 * (decode env.w).K + 6 * (decode env.w).n
    + twLen env (decode env.w).G + (decode env.w).LB

/-- The second batch's start: the point `r2` and the sent `Âbar_k` as the base trees' claims. -/
def start1 (co : ColC F) : BT F := (co.2.1, fun k => co.2.2.getD k zero, fun k => (co.2.1, co.2.2.getD k zero))

/-- The receiver's second batch, from `r2` and the sent `Âbar_k`. -/
noncomputable def b2Fn (t3 : Tok env) : Tok env :=
  IntMulC.batch (H := Model env) (colFn env t3) true (IntMulC.Ops.len (H := Model env) (cT9 env t3))
    (IntMulC.Ops.len (H := Model env) (cT10 env t3)) 1

end Second

theorem colFn_len (hW : WordsOk env.w) (t3 : Tok env) (h : SS env ≤ t3.s.length) (hL : t3.s.length < 2 ^ 40)
    (hN : (cT8 env t3).d + (decode env.w).n ≤ env.ch.length) :
    (colFn env t3).s.length = t3.s.length + colGrow env := by
  rw [colFn_eq hW t3 h hL hN]
  show (cT12 env t3).s.length = _
  rw [cT12_len hW t3 h hL hN, cT11_len hW t3 h hL hN, cT9_len hW t3 h hL hN, cT8_len hW t3 h hL, cT7_len, cT6_len hW,
    cT5_len hW t3 h hL]
  unfold colGrow; omega

theorem K_lt20 (hW : WordsOk env.w) : (decode env.w).K < 2 ^ 20 := by
  have h1 := blockOff_le (decode env.w).Kg (2 ^ 10 - 1) (decode env.w).G fun g hg => by
    have := K_lt hW g hg; show ((decode env.w).grp g).K ≤ _; omega
  have := G_lt hW
  have h2 := Nat.mul_le_mul_left (2 ^ 10 - 1) (show (decode env.w).G ≤ 2 ^ 10 - 1 by omega)
  unfold Plan.K; omega

theorem RunsAt.frame {A B C : Type} {ρ : Red F A B} {t t' : Tok env} {a : A} {encB : Tok env → B → Prop}
    (hr : RunsAt ρ t a t' encB) (inC : C → Bool) (c : C) :
    RunsAt (ρ.frame inC) t (a, c) t' (fun t y => encB t y.1 ∧ y.2 = c) where
  mono := hr.mono
  run hN := by
    obtain ⟨hok, hb⟩ := hr.run hN
    refine ⟨by simp only [Red.frame, Option.isSome_map]; exact hok, fun y hy => ?_⟩
    simp only [Red.frame, Option.map_eq_some_iff] at hy
    obtain ⟨b, hb', rfl⟩ := hy
    exact ⟨(hb b hb').1, (hb b hb').2, rfl⟩

theorem RunsAt.and_at {A B : Type} {ρ : Red F A B} {t t' : Tok env} {a : A} {encB : Tok env → B → Prop}
    (hr : RunsAt ρ t a t' encB) (Q : Tok env → Prop) (hQ : Q t') :
    RunsAt ρ t a t' (fun t y => encB t y ∧ Q t) where
  mono := hr.mono
  run hN := ⟨(hr.run hN).1, fun b hb => ⟨((hr.run hN).2 b hb).1, ((hr.run hN).2 b hb).2, hQ⟩⟩

/-- **The second batch.** From the column phase's end, the receiver's start of the second
batch (`r2` and the sent `Âbar_k`, `Plan.toTree1`) and the second batch run
`Plan.toTree1` then `batchTreeRed tree1` framed with the column phase's claim: its output is the
second batch's state at its depth below `cap` and the column phase's output, and the scratch list
extends the column phase's. -/
theorem phase2b_runs (hW : WordsOk env.w) (seg : Nat → BitVec 64) (gen : F) (inA : ColC F → Bool)
    (inC : ColC F → Bool) (t3 : Tok env) (bt : BT F) (h : SS env ≤ t3.s.length) (hL : t3.s.length < 2 ^ 40)
    (cap : Nat) (hcap : cap ≤ 2 ^ 40)
    (hcap2 : t3.s.length + colGrow env + (decode env.w).n + (decode env.w).K
      + (decode env.w).K * ((decode env.w).n + (decode env.w).D1)
      + (decode env.w).D1 * growth (decode env.w).n (decode env.w).K (decode env.w).D1 < cap) :
    RunsAt ((Red.step 0 Plan.toTree1 inA).comp
        ((batchTreeRed ((decode env.w).tree1 seg gen) 12 13 0 (decode env.w).D1).frame inC))
      (colFn env t3) (colOutAt env t3 bt) (b2Fn env t3)
      (fun t y => (encBT cap (decode env.w).d1 (decode env.w).n (decode env.w).K (decode env.w).D1 (decode env.w).D1 t y.1
        ∧ y.2 = colOutAt env t3 bt) ∧ (colFn env t3).s <+: t.s) := by
  have hn := n_le hW; have hK := K_lt20 hW; have hD1 := D1_le hW
  have hB := batch_sim cap hcap ((decode env.w).tree1 seg gen) true (decode env.w).n (decode env.w).K (decode env.w).D1
    12 13 (cT9 env t3).s.length (cT10 env t3).s.length 1 rfl rfl
    (fun k hk => by rw [depthOf_true hW k hk, u_ofNat (by have := d1_le hW k hk; omega)]; rfl)
    (fun k hk => by show 1 ≤ (decode env.w).d1 k; unfold Plan.d1 Shape.ka; exact depth_pos _)
    (by omega) hK (by omega) nOf_eq (treesOf_true hW) (dMax_true hW) rfl rfl
  have hfn : b2Fn env t3 = IntMulC.batch (H := Model env) (colFn env t3) true (UInt64.ofNat (cT9 env t3).s.length)
      (UInt64.ofNat (cT10 env t3).s.length) (UInt64.ofNat 1) := rfl
  refine ⟨fun hok => hB.mono _ (by rw [← hfn]; exact hok), fun hN => ?_⟩
  have hN0 : (colFn env t3).d ≤ env.ch.length := by
    have := hN; rw [Red.comp_N] at this; omega
  rw [colFn_d hW t3 h hL] at hN0
  have hN8 := hN8 hW t3 h hL (by omega)
  have l12 := colFn_len hW t3 h hL hN8
  have e := colFn_eq hW t3 h hL hN8
  have l10 : (cT10 env t3).s.length = (cT9 env t3).s.length + (decode env.w).n := by
    rw [cT10_eq hW t3 h hL hN8]; simp [r2v_length (env := env) t3 hN8]
  have l11 := cT11_len hW t3 h hL hN8
  have p11 : (cT11 env t3).s <+: (colFn env t3).s := by
    rw [e, cT12_eq hW t3 h hL hN8, List.append_assoc]; exact List.prefix_append _ _
  have h12 : (cT11 env t3).s.length ≤ (colFn env t3).s.length := p11.length_le
  have hst : encStart cap (decode env.w).n (decode env.w).K (decode env.w).D1 (cT9 env t3).s.length
      (cT10 env t3).s.length 1 (colFn env t3) (start1 (colOutAt env t3 bt)) := by
    refine ⟨by omega, fun k hk => by omega, by rw [l12]; omega, ?_, fun k hk => ?_⟩
    · exact ((reads11 hW t3 h hL hN8 (colFn env t3) p11).2.2).symm
    · show (msg5 env t3).getD k zero = _
      rw [Nat.div_one, getD_pre p11 (by omega), cT11_eq hW t3 h hL hN8]
      show _ = ((cT10 env t3).s ++ _).getD _ zero
      rw [getD_mid, IntMulCSound.getD_range_map _ _ _ (by omega)]
  have R : RunsAt ((Red.step 0 Plan.toTree1 inA).comp
        ((batchTreeRed ((decode env.w).tree1 seg gen) 12 13 0 (decode env.w).D1).frame inC))
      (colFn env t3) (colOutAt env t3 bt) (b2Fn env t3)
      (fun t y => (encBT cap (decode env.w).d1 (decode env.w).n (decode env.w).K (decode env.w).D1 (decode env.w).D1 t y.1
        ∧ y.2 = colOutAt env t3 bt) ∧ (colFn env t3).s <+: t.s) :=
   RunsAt.comp (t₁ := colFn env t3) (eB := fun _ y => y = (start1 (colOutAt env t3 bt), colOutAt env t3 bt))
    ⟨id, fun _ => ⟨by simp [Red.step, Plan.toTree1], fun b hb => ⟨rfl, by
      simp only [Red.step, Plan.toTree1, Option.some.injEq] at hb; exact hb.symm⟩⟩⟩
    (fun y hy => by
      subst hy
      rw [hfn]
      exact RunsAt.and_at (RunsAt.frame (Sim.runsAt hB hst) inC (colOutAt env t3 bt)) _ (batch_grows _ _ _ _ _))
    (fun hok => hB.mono _ (by rw [← hfn]; exact hok))
  exact R.run hN

end Dsig.Verifier.IntMulCColPhase
