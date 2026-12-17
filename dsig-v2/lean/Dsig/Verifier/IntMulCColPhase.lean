import Dsig.Verifier.IntMulCColRun

/-! # The compiled receiver's column phase runs `Plan.colPhase`

From the token `t3` the first batch leaves, `colFn` (the receiver's column phase, ending in the
Frobenius step's final check) runs the column phase of the decoded plan on the first batch's
leaf claims: `col_runs`. Its output claim is explicit (`colOutAt`): the first batch's state,
the sent columns `msg3`, `γ` (`gam`), `Q` (`qv`), `r2` (`r2v`) and message `5` (`msg5`), so the
later phases read every position through the token lemmas of `IntMulCColRun`.

* `colFn_eq`: the final check at the model is
  `c' = Σ_c W_c(r2) + Σ_k B_k (Âbar_k + 1)` on the Frobenius sum-check's last claim `c'`.
* `step3_runs`, `zero_runs`, `step4_runs`, `sc_runs`, `step5_runs`: the five steps of `colRed`,
  each a `RunsAt` between consecutive tokens; `col_runs` composes them.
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
    rw [cT10_eq hW t3 h hL hN]; simp [r2v_length hW t3 h hL hN]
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
    len_def, twistPos_eq hW t3 h hL hN _ (Nat.le_refl _), len_def]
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

end Dsig.Verifier.IntMulCColPhase
