import Dsig.Verifier.IntMulCColRun
import Dsig.Spine.IntMulSound.Compose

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
  rw [cubicRounds_ok, (cT8_eq hW t3 h hL).2.1, cT7_ok, cT6_ok hW, cT5_eq hW t3 h hL] at h12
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

theorem cT5_d : (cT5 env t3).d = t3.d := by rw [cT5_eq hW t3 h hL]

theorem cT6_eq' : cT6 env t3 = St.mk ((cT5 env t3).s ++ (env.ch.drop t3.d).take (decode env.w).kb)
    (t3.d + (decode env.w).kb) t3.ok := by
  rw [cT6_eq hW t3 (by rw [cT5_d hW t3 h hL hN]; omega), cT5_d hW t3 h hL hN, cT5_eq hW t3 h hL]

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

/-- Step `3`: the sent columns. -/
theorem step3_runs (inA : BT F → Bool) (bt : BT F) :
    RunsAt (Red.step 3 (fun o msg => some (o, msg)) inA : Red F (BT F) (Ctx3 F)) t3 bt (cT5 env t3)
      (fun _ x => x = x3At env t3 bt) where
  mono hok := by rwa [cT5_eq hW t3 h hL] at hok
  run _ := by
    refine ⟨by rw [cT5_eq hW t3 h hL]; simp [Red.step], fun b hb => ⟨by rw [cT5_d hW t3 h hL hN]; rfl, ?_⟩⟩
    simp only [Red.step, stratAt, List.append_nil, Option.some.injEq] at hb
    exact hb.symm

/-- `γ`: `kb` challenges. -/
theorem zero_runs (tab : Ctx3 F → Nat → F) (ok : Ctx3 F → Bool) (x : Ctx3 F) :
    RunsAt (zeroRed (decode env.w).kb tab ok) (cT5 env t3) x (cT6 env t3)
      (fun _ y => y = (x, gam env t3)) where
  mono hok := by rwa [cT6_ok hW] at hok
  run _ := by
    refine ⟨by rw [cT6_ok hW]; simp [zeroRed], fun b hb => ⟨by rw [cT6_eq' hW t3 h hL hN, cT5_d hW t3 h hL hN]; rfl, ?_⟩⟩
    simp only [zeroRed, Option.some.injEq] at hb
    rw [← hb, gam_eq hW t3 h hL hN, cT5_d hW t3 h hL hN]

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
        frobCheck_eq hW t3 h hL hN seg gen bt hr1, r2v_length hW t3 h hL (hN8 hW t3 h hL hN)]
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
    (step3_runs hW t3 h hL hN (colIn ((decode env.w).cols seg gen) (decode env.w).n (decode env.w).kbg
      ((decode env.w).carry0 seg gen)) bt)
    (fun b hb => by subst hb; exact zero_runs hW t3 h hL hN _ _ _)
    (fun hok => by rwa [cT6_ok hW] at hok))
    (fun b hb => by subst hb; exact step4_runs hW t3 h hL hN seg gen _ bt)
    (fun hok => by rwa [cT8_ok hW t3 h hL] at hok))
    (fun b hb => by subst hb; exact sc_runs hW t3 h hL hN _ _ _)
    (fun hok => by rwa [cT10_ok hW t3 h hL hN] at hok))
    (fun b hb => by subst hb; exact step5_runs hW t3 h hL hN seg gen _ bt hr1)
    (fun hok => (step5_runs hW t3 h hL hN seg gen (fun _ => true) bt hr1).mono hok)
  exact R.run (by rw [colPhase_N]; omega)

end Dsig.Verifier.IntMulCColPhase
