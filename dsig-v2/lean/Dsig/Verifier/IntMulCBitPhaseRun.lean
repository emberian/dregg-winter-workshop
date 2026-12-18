import Dsig.Verifier.IntMulCMaskRun

/-! # The compiled receiver's bit phase runs `Plan.bitPhase`

From the token the second batch leaves (`b2Fn t3`), `IntMulC.receive` draws `η`, runs the bit
sum-check, the split, the segment's gather and check and the mask's gather and check, ending in
`t29` (`bT29`). `bit_runs`: this runs `Plan.bitPhase` of the decoded plan at the model's
generator and basis, from the claims `(bt1, colOutAt t3 bt)` the second batch leaves, and its
output claim is `bitOutAt t3 bt bt1`: `η`, `θ`, the mask part, `ρ_w`, the segment value, `ρ_m`
and the mask value as the receiver holds them.

* `omegaAt_ok`, `omegaMask_ok`, `bT29_mono`: the gathers keep the verdict; `t29` holds only if
  the second batch's token does, on any challenges.
* `batch_d_le`, `b2_d_ge`: a batch only draws, so the second batch ends at least `kb + n`
  challenges after `t3`.
* `lensH_true`, `final_runs`: the lengths `Plan.finalCheck` checks hold of every run, so the
  last step accepts and hands over `finalAt t3` (segment value, mask value, `θ ++ ρ_w`,
  `θ ++ ρ_m`).
* `resFn_eq`: `receive`'s last four steps append exactly those four values.
-/

namespace Dsig.Verifier.IntMulCBitPhaseRun

open Dsig.Spine.IntMulSound Dsig.Piop CommRingOps LawfulCommRing
open Dsig.Verifier.IntMulCSound Dsig.Verifier.IntMulCRun Dsig.Verifier.IntMulCTreeRun
open Dsig.Verifier.IntMulCBatchRun Dsig.Verifier.IntMulCWords Dsig.Verifier.IntMulCDyn
open Dsig.Verifier.IntMulCRootRun Dsig.Verifier.IntMulCColRun Dsig.Verifier.IntMulCColPhase
open Dsig.Verifier.IntMulCBitRun Dsig.Verifier.IntMulCOmegaRun Dsig.Verifier.IntMulCBitPhase
open Dsig.Verifier.IntMulCMaskRun
open Dsig.BinField (sqIter npow)
open Dsig.Piop.Twist

set_option autoImplicit false
set_option linter.unusedSectionVars false

variable {F : Type} [LawfulIntegralDomain F] [DecidableEq F] {env : Env F}

/-! ## The verdict through the gathers -/

section Ok

theorem push_ok (t : Tok env) (x : Model env) : (IntMulC.Ops.push t x).ok = t.ok := rfl

theorem runWeights_ok (t : Tok env) (sb0 sb1 wcB thB epB g r : UInt64) :
    (IntMulC.runWeights (H := Model env) t sb0 sb1 wcB thB epB g r).ok = t.ok := by
  unfold IntMulC.runWeights IntMulC.runA IntMulC.runB IntMulC.runC IntMulC.runFold IntMulC.powTab
  dsimp only
  split
  · split <;> simp only [pushAll_ok]
  · simp only [pushAll_ok]

theorem gatherRun_ok (t : Tok env) (sb0 sb1 r2B wcB thB epB rwB g r : UInt64) :
    (IntMulC.gatherRun (H := Model env) sb0 sb1 r2B wcB thB epB rwB t g r).ok = t.ok := by
  unfold IntMulC.gatherRun
  dsimp only
  rw [push_ok]
  split <;> simp only [IntMulC.gatherListed, IntMulC.gatherStrided, push_ok, runWeights_ok]

theorem omegaAt_ok (t : Tok env) (sb0 sb1 r2B wcB thB epB rwB : UInt64) :
    (IntMulC.omegaAt (H := Model env) t sb0 sb1 r2B wcB thB epB rwB).ok = t.ok := by
  unfold IntMulC.omegaAt
  rw [loop_ok_eq _ _ St.ok (fun a i => loop_ok_eq _ _ St.ok (fun b r => gatherRun_ok _ _ _ _ _ _ _ _ _ _) 0 a) 0 _]
  rfl

theorem omegaMask_ok (t : Tok env) (sb0 thB epB gB rmB : UInt64) :
    (IntMulC.omegaMask (H := Model env) t sb0 thB epB gB rmB).ok = t.ok := by
  unfold IntMulC.omegaMask IntMulC.maskGather IntMulC.maskCols IntMulC.basisTab
  dsimp only
  rw [push_ok, loop_ok_eq _ _ St.ok (fun a i => loop_ok_eq _ _ St.ok (fun b k =>
      loop_ok_eq _ _ St.ok (fun c j => pushAll_ok _ _ _) 0 b) 0 a) 0 _,
    loop_ok_eq _ _ St.ok (fun a j => pushAll_ok _ _ _) 0 _]

/-- **The mask check holds only if the second batch's token does**, on any challenges. -/
theorem bT29_mono (t3 : Tok env) : (bT29 env t3).ok = true → (b2Fn env t3).ok = true := by
  intro h
  simp only [bT29, bT28, bT27, bT26, bT25, bT24, bT23, bT22, bT21, bT20, bT19, bT18, bT17, bT16, bT15,
    assertZero_ok, omegaMask_ok, omegaAt_ok, recv_def, pointOf_ok, quadRounds_ok, pushAll_ok, draw_def,
    Bool.and_eq_true] at h
  exact h.1.1

end Ok

/-! ## A batch only draws -/

section Draws

theorem loop_d_le {α : Type} (n : UInt64) (f : α → UInt64 → α) (v : α → Nat)
    (hf : ∀ a i, v a ≤ v (f a i)) : ∀ i acc, v acc ≤ v (IntMulC.loop n f i acc) := by
  intro i acc
  induction i, acc using IntMulC.loop.induct n f with
  | case1 i acc h ih => rw [IntMulC.loop, dite_eq_left_of_eq_true (eq_true h)]; exact Nat.le_trans (hf acc i) ih
  | case2 i acc h => rw [IntMulC.loop, dite_eq_right_of_eq_false (eq_false h)]; exact Nat.le_refl _

theorem cubicRounds_d_le (t : Tok env) (c : Model env) (vars tag : UInt64) :
    t.d ≤ (IntMulC.cubicRounds t c vars tag).d := by
  unfold IntMulC.cubicRounds
  show (IntMulC.Ops.push t c).d ≤ _
  refine loop_d_le _ _ St.d ?_ _ _
  intro a i
  simp only [push_def, draw_def, recv_def]
  omega

theorem layer_d_le (t : Tok env) (second : Bool) (n nt D l : UInt64) :
    t.d ≤ (IntMulC.layer (H := Model env) t second n nt D l).d := by
  unfold IntMulC.layer
  dsimp only
  refine Nat.le_trans ?_ (loop_d_le _ _ St.d (fun a i => Nat.le_of_eq (pushAll_d _ _ _).symm) _ _)
  simp only [pushAll_d, draw_def, assertZero_def, recv_def, IntMulC.pointOf]
  refine Nat.le_trans ?_ (Nat.le_trans (cubicRounds_d_le _ _ _ _) (Nat.le_succ _))
  simp only [pushAll_d]
  omega

theorem layers_d_le (second : Bool) (n nt D : UInt64) :
    ∀ l (t : Tok env), t.d ≤ (IntMulC.layers (H := Model env) second n nt D l t).d := by
  intro l t
  induction l, t using IntMulC.layers.induct (H := Model env) second n nt D with
  | case1 l t h ih =>
    rw [IntMulC.layers, dite_eq_left_of_eq_true (eq_true h)]; exact Nat.le_trans (layer_d_le _ _ _ _ _ _) ih
  | case2 l t h => rw [IntMulC.layers, dite_eq_right_of_eq_false (eq_false h)]; exact Nat.le_refl _

theorem batch_d_le (t : Tok env) (second : Bool) (pb yb div : UInt64) :
    t.d ≤ (IntMulC.batch (H := Model env) t second pb yb div).d := by
  unfold IntMulC.batch
  dsimp only
  refine Nat.le_trans ?_ (layers_d_le _ _ _ _ _ _)
  rw [pushAll_d, pushAll_d, pushAll_d]; exact Nat.le_refl _

/-- The second batch ends at least `kb + n` challenges after `t3`, on any challenges. -/
theorem b2_d_ge (hW : WordsOk env.w) (t3 : Tok env) (h : SS env ≤ t3.s.length) (hL : t3.s.length < 2 ^ 40) :
    t3.d + ((decode env.w).kb + (decode env.w).n) ≤ (b2Fn env t3).d := by
  have := batch_d_le (colFn env t3) true (IntMulC.Ops.len (H := Model env) (cT9 env t3))
    (IntMulC.Ops.len (H := Model env) (cT10 env t3)) 1
  rw [colFn_d hW t3 h hL] at this
  unfold b2Fn; omega

end Draws

/-! ## The steps of `Plan.bitPhase` -/

section Out

variable (env)

/-- What the bit phase ends in: `η`, `θ`, the mask part, `ρ_w`, the segment value, `ρ_m` and the
mask value, as the receiver holds them. -/
noncomputable def bitOutAt (t3 : Tok env) (bt bt1 : BT F) : BitC F :=
  (((((((bt1, colOutAt env t3 bt), etv env t3), thv env t3), fmv env t3), rwv env t3, svv env t3)),
    rmv env t3, mvv env t3)

end Out

theorem headD_take1 (l : List F) (d : Nat) (h : d < l.length) : ((l.drop d).take 1).headD zero = l.getD d zero := by
  have e : l.drop d = l[d] :: l.drop (d + 1) := List.drop_eq_getElem_cons h
  rw [e, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]
  rfl

section Steps

variable (hW : WordsOk env.w) (seg : Nat → BitVec 64) (mbit : Nat → Bool) (t3 : Tok env)
  (h : SS env ≤ t3.s.length) (hL : t3.s.length < 2 ^ 40)
  (hN : t3.d + ((decode env.w).kb + (decode env.w).n) ≤ env.ch.length)
  (cap : Nat) (hcap : cap ≤ 2 ^ 40) (bt bt1 : BT F)
  (hbt : encBT cap (decode env.w).d0 (decode env.w).n (2 * (decode env.w).G) (decode env.w).D0 (decode env.w).D0 t3 bt)
  (hbt1 : encBT cap (decode env.w).d1 (decode env.w).n (decode env.w).K (decode env.w).D1 (decode env.w).D1 (b2Fn env t3) bt1)
  (hLb : (b2Fn env t3).s.length < 2 ^ 39)
  (hNm : (b2Fn env t3).d + 7 + (decode env.w).m + (decode env.w).mm ≤ env.ch.length)
include hW h hL hN hcap hbt hbt1 hLb hNm

/-- `η`: one challenge, and its powers. -/
theorem pow_runs (cs : LeafC F → List F) (ok : LeafC F → Bool) :
    RunsAt (powRed (2 * (decode env.w).K + 2 * (decode env.w).G + 1) cs ok) (b2Fn env t3) (bt1, colOutAt env t3 bt)
      (bT16 env t3) (fun _ c => c = ((bt1, colOutAt env t3 bt), etv env t3)) where
  mono hok := by rwa [bT16_eq hW t3 (by omega)] at hok
  run _ := by
    refine ⟨by rw [bT16_eq hW t3 (by omega)]; simp [powRed], fun b hb => ⟨bT16_d hW t3 (by omega) (by omega), ?_⟩⟩
    simp only [powRed, Option.some.injEq] at hb
    rw [← hb, headD_take1 _ _ (by omega)]
    rfl

/-- The batched target, a step without messages. -/
theorem target_runs (inA : LeafC F × F → Bool) :
    RunsAt (Red.step 0 (fun c (_ : List F) => some (c, Batch.target (decode env.w).batch c.1 c.2)) inA)
      (bT16 env t3) ((bt1, colOutAt env t3 bt), etv env t3) (bT16 env t3)
      (fun _ c => c = (((bt1, colOutAt env t3 bt), etv env t3), (tgtC env t3 : F))) where
  mono hok := hok
  run _ := by
    refine ⟨by simp [Red.step], fun b hb => ⟨rfl, ?_⟩⟩
    simp only [Red.step, Option.some.injEq] at hb
    rw [← hb, tgt_eq hW t3 h hL hN cap hcap bt bt1 hbt hbt1]
    rfl

/-- The bit sum-check: `θ` and its last claim. -/
theorem bitSc_runs (ts : LeafC F × F → List (Term F)) (ok : LeafC F × F → Bool) :
    RunsAt (scRedC 16 6 2 ts ok) (bT16 env t3) (((bt1, colOutAt env t3 bt), etv env t3), (tgtC env t3 : F))
      (bT18 env t3) (fun _ o => o = (((bt1, colOutAt env t3 bt), etv env t3), thv env t3,
        scRunC (bitQ env t3) 2 [] (tgtC env t3) (thv env t3))) where
  mono hok := by
    rw [bT18_eq hW t3 (by omega) (by omega), bT17_ok hW t3 (by omega) (by omega)] at hok
    rw [bT16_eq hW t3 (by omega)]; exact hok
  run _ := by
    have hd16 := bT16_d hW t3 (by omega) (by omega)
    refine ⟨?_, fun b hb => ⟨?_, ?_⟩⟩
    · rw [bT18_eq hW t3 (by omega) (by omega), bT17_ok hW t3 (by omega) (by omega)]
      simp only [scRedC, Option.isSome_some, Bool.and_true]
      rw [bT16_eq hW t3 (by omega)]
    · rw [bT18_eq hW t3 (by omega) (by omega), bT17_d hW t3 (by omega) (by omega), hd16]
      simp only [scRedC]
    · simp only [scRedC, Option.some.injEq] at hb
      rw [← hb, hd16]
      rfl

/-- The split: the sent mask part (message `19`). -/
theorem split_runs (inA : (LeafC F × F) × List F × F → Bool) :
    RunsAt (Red.step 19 splitStep inA) (bT18 env t3)
      (((bt1, colOutAt env t3 bt), etv env t3), thv env t3, scRunC (bitQ env t3) 2 [] (tgtC env t3) (thv env t3))
      (bT19 env t3) (fun _ o => o = (((((bt1, colOutAt env t3 bt), etv env t3), thv env t3), fmv env t3), fsv env t3)) where
  mono hok := by
    rw [bT19_eq hW t3 (by omega) (by omega)] at hok
    rw [bT18_eq hW t3 (by omega) (by omega), bT17_ok hW t3 (by omega) (by omega)]; exact hok
  run _ := by
    have hd18 : (bT18 env t3).d = (b2Fn env t3).d + 7 := by
      rw [bT18_eq hW t3 (by omega) (by omega), bT17_d hW t3 (by omega) (by omega)]
    refine ⟨?_, fun b hb => ⟨?_, ?_⟩⟩
    · rw [bT19_eq hW t3 (by omega) (by omega), bT18_eq hW t3 (by omega) (by omega), bT17_ok hW t3 (by omega) (by omega)]
      simp [Red.step, splitStep]
    · rw [bT19_eq hW t3 (by omega) (by omega), hd18]; rfl
    · simp only [Red.step, splitStep, stratAt, List.append_nil, Option.some.injEq, hd18] at hb
      rw [← hb]
      rfl

/-- The segment's gather: `ρ_w` and its last claim. -/
theorem segSc_runs (ts : ((LeafC F × F) × List F) × F → List (Term F)) (ok : ((LeafC F × F) × List F) × F → Bool) :
    RunsAt (scRedC 17 (decode env.w).m 2 ts ok) (bT19 env t3)
      (((((bt1, colOutAt env t3 bt), etv env t3), thv env t3), fmv env t3), fsv env t3) (bT21 env t3)
      (fun _ o => o = (((((bt1, colOutAt env t3 bt), etv env t3), thv env t3), fmv env t3), rwv env t3,
        scRunC (segQ env t3) 2 [] (fsv env t3) (rwv env t3))) where
  mono hok := by
    rw [bT21_eq hW t3 (by omega) (by omega), bT20_ok hW t3 (by omega) (by omega)] at hok
    rw [bT19_eq hW t3 (by omega) (by omega)]; exact hok
  run _ := by
    have hd19 : (bT19 env t3).d = (b2Fn env t3).d + 7 := by rw [bT19_eq hW t3 (by omega) (by omega)]
    refine ⟨?_, fun b hb => ⟨?_, ?_⟩⟩
    · rw [bT21_eq hW t3 (by omega) (by omega), bT20_ok hW t3 (by omega) (by omega), bT19_eq hW t3 (by omega) (by omega)]
      simp [scRedC]
    · rw [bT21_eq hW t3 (by omega) (by omega), bT20_d hW t3 (by omega) (by omega), hd19]
      simp only [scRedC]
    · simp only [scRedC, Option.some.injEq] at hb
      rw [← hb, hd19]
      rfl

/-- The segment's check on the sent segment value (message `18`). -/
theorem segCheck_runs (inA : (((LeafC F × F) × List F) × F) × List F × F → Bool) :
    RunsAt (Red.step 18 (segFinal ((decode env.w).words seg) ((decode env.w).segRuns env.g)) inA) (bT21 env t3)
      (((((bt1, colOutAt env t3 bt), etv env t3), thv env t3), fmv env t3), rwv env t3,
        scRunC (segQ env t3) 2 [] (fsv env t3) (rwv env t3))
      (bT24 env t3) (fun _ o => o = (((((bt1, colOutAt env t3 bt), etv env t3), thv env t3), fmv env t3), rwv env t3,
        svv env t3)) where
  mono hok := by
    obtain ⟨L, hL', _⟩ := bT24_eq hW t3 h hL hN cap hcap bt bt1 hbt hbt1 hLb (by omega) seg
    rw [hL', Bool.and_eq_true] at hok
    rw [bT21_eq hW t3 (by omega) (by omega), bT20_ok hW t3 (by omega) (by omega)]; exact hok.1
  run _ := by
    have hd21 : (bT21 env t3).d = (b2Fn env t3).d + 7 + (decode env.w).m := by
      rw [bT21_eq hW t3 (by omega) (by omega), bT20_d hW t3 (by omega) (by omega)]
    have hok21 : (bT21 env t3).ok = (b2Fn env t3).ok := by
      rw [bT21_eq hW t3 (by omega) (by omega), bT20_ok hW t3 (by omega) (by omega)]
    obtain ⟨L, hL', _⟩ := bT24_eq hW t3 h hL hN cap hcap bt bt1 hbt hbt1 hLb (by omega) seg
    have hrun : (Red.step 18 (segFinal ((decode env.w).words seg) ((decode env.w).segRuns env.g)) inA).run
        (stratAt env (bT21 env t3).d) (((((bt1, colOutAt env t3 bt), etv env t3), thv env t3), fmv env t3), rwv env t3,
          scRunC (segQ env t3) 2 [] (fsv env t3) (rwv env t3))
        ((env.ch.drop (bT21 env t3).d).take (Red.step 18 (segFinal ((decode env.w).words seg)
          ((decode env.w).segRuns env.g)) inA).N)
        = if scRunC (segQ env t3) 2 [] (fsv env t3) (rwv env t3) = mul (mle (((decode env.w).segRuns env.g).omega
            ((decode env.w).words seg) (bt1, colOutAt env t3 bt) (etv env t3) (thv env t3)) (rwv env t3)) (svv env t3)
          then some (((((bt1, colOutAt env t3 bt), etv env t3), thv env t3), fmv env t3), rwv env t3, svv env t3)
          else none := by
      simp only [Red.step, segFinal, stratAt, List.append_nil, hd21]
      rw [rwv_length hW t3 (by omega) (by omega)]
      rw [show ((decode env.w).words seg).m = (decode env.w).m from rfl]; simp only [eq_self, true_and]
      rfl
    rw [hrun, hL', hok21]
    refine ⟨?_, fun b hb => ⟨by rw [hd21]; rfl, ?_⟩⟩
    · by_cases hc : scRunC (segQ env t3) 2 [] (fsv env t3) (rwv env t3) = mul (mle (((decode env.w).segRuns env.g).omega
          ((decode env.w).words seg) (bt1, colOutAt env t3 bt) (etv env t3) (thv env t3)) (rwv env t3)) (svv env t3)
      · rw [ite_eq_left hc, decide_eq_true hc]; rfl
      · rw [ite_eq_right hc, decide_eq_false hc]; rfl
    · split at hb
      · exact (Option.some.inj hb).symm
      · cases hb

/-- The segment's claim becomes the mask gather's context; `f_mask` its claim. -/
theorem segOut_runs (inA : (((LeafC F × F) × List F) × F) × List F × F → Bool) :
    RunsAt (Red.step 0 (fun o (_ : List F) => some (o, o.1.2)) inA) (bT24 env t3)
      (((((bt1, colOutAt env t3 bt), etv env t3), thv env t3), fmv env t3), rwv env t3, svv env t3) (bT24 env t3)
      (fun _ o => o = ((((((bt1, colOutAt env t3 bt), etv env t3), thv env t3), fmv env t3), rwv env t3, svv env t3),
        fmv env t3)) where
  mono hok := hok
  run _ := ⟨by simp [Red.step], fun b hb => ⟨rfl, by simp only [Red.step, Option.some.injEq] at hb; rw [← hb]⟩⟩

/-- The mask's gather: `ρ_m` and its last claim. -/
theorem maskSc_runs (o6 : (((LeafC F × F) × List F) × F) × List F × F)
    (ts : ((((LeafC F × F) × List F) × F) × List F × F) → List (Term F))
    (ok : ((((LeafC F × F) × List F) × F) × List F × F) → Bool) :
    RunsAt (scRedC 20 (decode env.w).mm 2 ts ok) (bT24 env t3) (o6, fmv env t3) (bT26 env t3)
      (fun _ o => o = (o6, rmv env t3, scRunC (maskQ env t3) 2 [] (fmv env t3) (rmv env t3))) where
  mono hok := by
    rwa [bT26_eq hW t3 h hL hN cap hcap bt bt1 hbt hbt1 hLb hNm, bT25_ok hW t3 h hL hN cap hcap bt bt1 hbt hbt1 hLb hNm] at hok
  run _ := by
    obtain ⟨_, _, _, hd24⟩ := bT24_shape hW t3 h hL hN cap hcap bt bt1 hbt hbt1 hLb hNm
    refine ⟨?_, fun b hb => ⟨?_, ?_⟩⟩
    · rw [bT26_eq hW t3 h hL hN cap hcap bt bt1 hbt hbt1 hLb hNm, bT25_ok hW t3 h hL hN cap hcap bt bt1 hbt hbt1 hLb hNm]
      simp [scRedC]
    · rw [bT26_eq hW t3 h hL hN cap hcap bt bt1 hbt hbt1 hLb hNm, bT25_d hW t3 h hL hN cap hcap bt bt1 hbt hbt1 hLb hNm, hd24]
      simp only [scRedC]
    · simp only [scRedC, Option.some.injEq] at hb
      rw [← hb, hd24]
      rfl

/-- The mask's check on the sent mask value (message `21`). -/
theorem maskCheck_runs (o6 : (((LeafC F × F) × List F) × F) × List F × F)
    (ho6 : o6 = (((((bt1, colOutAt env t3 bt), etv env t3), thv env t3), fmv env t3), rwv env t3, svv env t3))
    (inA : ((((LeafC F × F) × List F) × F) × List F × F) × List F × F → Bool) :
    RunsAt (Red.step 21 (maskFinal ((decode env.w).maskWords mbit) ((decode env.w).maskRuns env.basis)) inA)
      (bT26 env t3) (o6, rmv env t3, scRunC (maskQ env t3) 2 [] (fmv env t3) (rmv env t3))
      (bT29 env t3) (fun _ o => o = bitOutAt env t3 bt bt1) where
  mono hok := by
    obtain ⟨L, hL', _⟩ := bT29_eq hW t3 h hL hN cap hcap bt bt1 hbt hbt1 hLb hNm mbit
    rw [hL', Bool.and_eq_true] at hok
    rw [bT26_eq hW t3 h hL hN cap hcap bt bt1 hbt hbt1 hLb hNm, bT25_ok hW t3 h hL hN cap hcap bt bt1 hbt hbt1 hLb hNm]
    exact hok.1
  run _ := by
    subst ho6
    have hd26 : (bT26 env t3).d = (b2Fn env t3).d + 7 + (decode env.w).m + (decode env.w).mm := by
      rw [bT26_eq hW t3 h hL hN cap hcap bt bt1 hbt hbt1 hLb hNm, bT25_d hW t3 h hL hN cap hcap bt bt1 hbt hbt1 hLb hNm]
    have hok26 : (bT26 env t3).ok = (bT24 env t3).ok := by
      rw [bT26_eq hW t3 h hL hN cap hcap bt bt1 hbt hbt1 hLb hNm, bT25_ok hW t3 h hL hN cap hcap bt bt1 hbt hbt1 hLb hNm]
    obtain ⟨L, hL', _⟩ := bT29_eq hW t3 h hL hN cap hcap bt bt1 hbt hbt1 hLb hNm mbit
    have hrun : (Red.step 21 (maskFinal ((decode env.w).maskWords mbit) ((decode env.w).maskRuns env.basis)) inA).run
        (stratAt env (bT26 env t3).d) ((((((bt1, colOutAt env t3 bt), etv env t3), thv env t3), fmv env t3), rwv env t3,
          svv env t3), rmv env t3, scRunC (maskQ env t3) 2 [] (fmv env t3) (rmv env t3))
        ((env.ch.drop (bT26 env t3).d).take (Red.step 21 (maskFinal ((decode env.w).maskWords mbit)
          ((decode env.w).maskRuns env.basis)) inA).N)
        = if scRunC (maskQ env t3) 2 [] (fmv env t3) (rmv env t3) = mul (mle (((decode env.w).maskRuns env.basis).omega
            ((decode env.w).maskWords mbit) (bt1, colOutAt env t3 bt) (etv env t3) (thv env t3)) (rmv env t3)) (mvv env t3)
          then some (bitOutAt env t3 bt bt1) else none := by
      simp only [Red.step, maskFinal, stratAt, List.append_nil, hd26]
      rw [rmv_length hW t3 h hL hN cap hcap bt bt1 hbt hbt1 hLb hNm,
        show ((decode env.w).maskWords mbit).m = (decode env.w).mm from rfl]
      simp only [eq_self, true_and]
      rfl
    rw [hrun, hL', hok26]
    refine ⟨?_, fun b hb => ⟨by rw [hd26]; rfl, ?_⟩⟩
    · by_cases hc : scRunC (maskQ env t3) 2 [] (fmv env t3) (rmv env t3) = mul (mle (((decode env.w).maskRuns env.basis).omega
          ((decode env.w).maskWords mbit) (bt1, colOutAt env t3 bt) (etv env t3) (thv env t3)) (rmv env t3)) (mvv env t3)
      · rw [ite_eq_left hc, decide_eq_true hc]; rfl
      · rw [ite_eq_right hc, decide_eq_false hc]; rfl
    · split at hb
      · exact (Option.some.inj hb).symm
      · cases hb

end Steps

/-! ## The last step: the lengths and the evaluation claims -/

section Final

variable (env)

/-- The two evaluation claims the receiver hands over: segment value, mask value, `θ ++ ρ_w`,
`θ ++ ρ_m`. -/
noncomputable def finalAt (t3 : Tok env) : Final F :=
  (svv env t3, mvv env t3, thv env t3 ++ rwv env t3, thv env t3 ++ rmv env t3)

end Final

section FinalLens

variable (hW : WordsOk env.w) (seg : Nat → BitVec 64) (mbit : Nat → Bool) (t3 : Tok env)
  (h : SS env ≤ t3.s.length) (hL : t3.s.length < 2 ^ 40)
  (hN : t3.d + ((decode env.w).kb + (decode env.w).n) ≤ env.ch.length)
  (cap : Nat) (hcap : cap ≤ 2 ^ 40) (bt bt1 : BT F)
  (hbt : encBT cap (decode env.w).d0 (decode env.w).n (2 * (decode env.w).G) (decode env.w).D0 (decode env.w).D0 t3 bt)
  (hbt1 : encBT cap (decode env.w).d1 (decode env.w).n (decode env.w).K (decode env.w).D1 (decode env.w).D1 (b2Fn env t3) bt1)
  (hLb : (b2Fn env t3).s.length < 2 ^ 39)
  (hNm : (b2Fn env t3).d + 7 + (decode env.w).m + (decode env.w).mm ≤ env.ch.length)
include hW h hL hN hcap hbt hbt1 hLb hNm

/-- **The lengths the last step checks hold** of every run: the batches' points, `γ`, `r2`, the
run points, `θ`, `ρ_w` and `ρ_m` have the lengths `Plan.lensH` asks for. -/
theorem lensH_true : (decode env.w).lensH seg env.g env.basis mbit (bitOutAt env t3 bt bt1) = true := by
  have hN8 := hN8 hW t3 h hL hN
  obtain ⟨_, _, hx1, _, hl1⟩ := id hbt1
  obtain ⟨_, _, hx0, _, hl0⟩ := id hbt
  have hp1 : bt1.1.length = (decode env.w).n + (decode env.w).D1 := by rw [hx1, vec_length]
  have hp0 : bt.1.length = (decode env.w).n + (decode env.w).D0 := by rw [hx0, vec_length]
  have hk1 : ∀ k, k < (decode env.w).K → (bt1.2.2 k).1.length = (decode env.w).n + (decode env.w).d1 k := fun k hk => by
    rw [(hl1 k hk (le_maxDepth _ _ _ hk)).2, vec_length]
  have hk0 : ∀ t, t < 2 * (decode env.w).G → (bt.2.2 t).1.length = (decode env.w).n + (decode env.w).d0 t := fun t ht => by
    rw [(hl0 t ht (le_maxDepth _ _ _ ht)).2, vec_length]
  have hgam : (gam env t3).length = (decode env.w).kb := vec_length _ _ _
  have hr2 := r2v_length hW t3 h hL hN8
  have hth := thv_length hW t3 (by omega) (by omega)
  have hrw := rwv_length hW t3 (by omega) (by omega)
  have hrm := rmv_length hW t3 h hL hN cap hcap bt bt1 hbt hbt1 hLb hNm
  have hY : (decode env.w).okY (bt1, colOutAt env t3 bt) = true := by
    simp only [Plan.okY, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range]
    refine ⟨⟨⟨hp1, fun k hk => hk1 k hk⟩, ⟨hp0, fun g hg => ⟨?_, ?_⟩⟩⟩, ⟨hgam, hr2⟩⟩
    · show (bt.2.2 (2 * g)).1.length = _
      rw [hk0 _ (by omega)]
      unfold Plan.d0; simp only [show 2 * g % 2 = 0 by omega, ite_true, show 2 * g / 2 = g by omega]
    · show (bt.2.2 (2 * g + 1)).1.length = _
      rw [hk0 _ (by omega)]
      unfold Plan.d0; simp only [show (2 * g + 1) % 2 = 1 by omega, show (2 * g + 1) / 2 = g by omega]; rfl
  have hA : ((decode env.w).segRuns env.g).ptsOK ((decode env.w).words seg) (bt1, colOutAt env t3 bt) = true := by
    simp only [Runs.ptsOK, List.all_eq_true, List.mem_range, decide_eq_true_eq]
    intro ρ hρ
    obtain ⟨hg, hr⟩ : ((decode env.w).runOf ρ).1 < (decode env.w).G ∧
        ((decode env.w).runOf ρ).2 < (decode env.w).Mg ((decode env.w).runOf ρ).1 :=
      blockOf_lt (decode env.w).Mg (decode env.w).G ρ (by exact hρ)
    show ((decode env.w).segPts (bt1, colOutAt env t3 bt) ((decode env.w).runOf ρ).1 ((decode env.w).runOf ρ).2).length
      = (decode env.w).n
    generalize ((decode env.w).runOf ρ).1 = g at hg hr
    generalize ((decode env.w).runOf ρ).2 = r at hr
    unfold Plan.segPts
    split
    next hlt =>
      split
      · have hk : (decode env.w).kOff g + r / 2 < (decode env.w).K := blockOff_lt (decode env.w).Kg hg (by
          unfold Plan.Kg; omega)
        show (List.take _ (bt1.2.2 _).1).length = _
        rw [List.length_take, hk1 _ hk]; omega
      · exact hr2
    next =>
      show (List.take _ (bt.2.2 (2 * g + 1)).1).length = _
      rw [List.length_take, hk0 _ (by omega)]; omega
  have hB : ((decode env.w).maskRuns env.basis).ptsOK ((decode env.w).maskWords mbit) (bt1, colOutAt env t3 bt) = true := by
    simp only [Runs.ptsOK, List.all_eq_true, List.mem_range, decide_eq_true_eq]
    intro ρ _; rfl
  unfold Plan.lensH bitOutAt
  simp only [okP, hY, hA, hB, hth, hrw, hrm, Bool.and_true, decide_true]

end FinalLens

local infixl:65 " ⊟ " => IntMulC.Ops.sub

section ResDefs

variable (env)

/-- The receiver's result after the mask check: the segment value, the mask value, `θ ++ ρ_w`,
`θ ++ ρ_m`, read back from where `receive` left them. -/
noncomputable def resFn (t3 : Tok env) : Tok env :=
  let t30 := IntMulC.Ops.push (bT29 env t3)
    (IntMulC.Ops.get (bT29 env t3) (IntMulC.Ops.len (H := Model env) (bT21 env t3)) : Model env)
  let t31 := IntMulC.Ops.push t30 (IntMulC.Ops.get t30 (IntMulC.Ops.len (H := Model env) (bT26 env t3)) : Model env)
  let t32 := IntMulC.pushAll (H := Model env) t31 (6 + IntMulC.mOf (Model env)) fun t' q =>
    if q < 6 then IntMulC.Ops.get t' (IntMulC.Ops.len (H := Model env) (bT17 env t3) + q)
    else IntMulC.Ops.get t' (IntMulC.Ops.len (H := Model env) (bT20 env t3) + (q - 6))
  IntMulC.pushAll (H := Model env) t32 (6 + IntMulC.depth (IntMulC.dOf (Model env) * IntMulC.lbTot (Model env))) fun t' q =>
    if q < 6 then IntMulC.Ops.get t' (IntMulC.Ops.len (H := Model env) (bT17 env t3) + q)
    else IntMulC.Ops.get t' (IntMulC.Ops.len (H := Model env) (bT25 env t3) + (q - 6))

end ResDefs

theorem getD_split (A B : List F) (l : List F) (hl : A ++ B <+: l) (k : Nat) (hk : k < B.length) :
    l.getD (A.length + k) zero = B.getD k zero := by
  rw [getD_pre hl (by simp; omega), getD_mid]

theorem res_read (P l : List F) (hp : P <+: l) (a b : Nat) (θ ρ : List F) (hθl : θ.length = 6)
    (hθ : ∀ q, q < 6 → P.getD (a + q) zero = θ.getD q zero)
    (hρ : ∀ q, q < ρ.length → P.getD (b + q) zero = ρ.getD q zero)
    (ha : a + 6 ≤ P.length) (hb : b + ρ.length ≤ P.length) (hP : P.length < 2 ^ 41) (q : Nat) (hq : q < 6 + ρ.length) :
    (if UInt64.ofNat q < 6 then l.getD (UInt64.ofNat a + UInt64.ofNat q).toNat zero
      else l.getD (UInt64.ofNat b + (UInt64.ofNat q - 6)).toNat zero) = (θ ++ ρ).getD q zero := by
  by_cases hq6 : q < 6
  · have hc : UInt64.ofNat q < 6 := by
      rw [UInt64.lt_iff_toNat_lt, u_ofNat (by omega)]; exact hq6
    rw [ite_eq_left hc, ← UInt64.ofNat_add, u_ofNat (by omega), getD_pre hp (by omega), hθ q hq6,
      getD_left _ _ _ (by omega)]
  · have hc : ¬ UInt64.ofNat q < 6 := by
      rw [UInt64.lt_iff_toNat_lt, u_ofNat (by omega)]; exact hq6
    rw [ite_eq_right hc, show (6 : UInt64) = UInt64.ofNat 6 from rfl, ← UInt64.ofNat_sub (by omega), ← UInt64.ofNat_add, u_ofNat (by omega), getD_pre hp (by omega),
      hρ _ (by omega), show q = θ.length + (q - 6) by omega, getD_mid]
    congr 1; omega

section Res

variable (hW : WordsOk env.w) (seg : Nat → BitVec 64) (mbit : Nat → Bool) (t3 : Tok env)
  (h : SS env ≤ t3.s.length) (hL : t3.s.length < 2 ^ 40)
  (hN : t3.d + ((decode env.w).kb + (decode env.w).n) ≤ env.ch.length)
  (cap : Nat) (hcap : cap ≤ 2 ^ 40) (bt bt1 : BT F)
  (hbt : encBT cap (decode env.w).d0 (decode env.w).n (2 * (decode env.w).G) (decode env.w).D0 (decode env.w).D0 t3 bt)
  (hbt1 : encBT cap (decode env.w).d1 (decode env.w).n (decode env.w).K (decode env.w).D1 (decode env.w).D1 (b2Fn env t3) bt1)
  (hLb : (b2Fn env t3).s.length < 2 ^ 39)
  (hNm : (b2Fn env t3).d + 7 + (decode env.w).m + (decode env.w).mm ≤ env.ch.length)
include hW h hL hN hcap hbt hbt1 hLb hNm

/-- The last step hands over the evaluation claims: `Plan.finalCheck` accepts the bit phase's
output (`lensH_true`) and leaves `finalAt t3`. -/
theorem final_runs (inA : BitC F → Bool) :
    RunsAt (Red.step 0 ((decode env.w).finalCheck seg env.g env.basis mbit) inA) (bT29 env t3) (bitOutAt env t3 bt bt1)
      (bT29 env t3) (fun _ f => f = finalAt env t3) where
  mono hok := hok
  run _ := by
    have hl := lensH_true hW seg mbit t3 h hL hN cap hcap bt bt1 hbt hbt1 hLb hNm
    refine ⟨by simp [Red.step, Plan.finalCheck, hl], fun b hb => ⟨rfl, ?_⟩⟩
    simp only [Red.step, Plan.finalCheck, hl, ite_true, Option.some.injEq] at hb
    rw [← hb]
    rfl

/-- **The result**: the receiver's last four steps append the segment value, the mask value,
`θ ++ ρ_w` and `θ ++ ρ_m`, keeping the verdict and the challenges. -/
theorem resFn_eq : resFn env t3 = St.mk ((bT29 env t3).s ++ [svv env t3, mvv env t3] ++ (thv env t3 ++ rwv env t3)
    ++ (thv env t3 ++ rmv env t3)) (bT29 env t3).d (bT29 env t3).ok := by
  have hm := m_le hW; have hmm := mm_le hW
  have hL40 : (b2Fn env t3).s.length < 2 ^ 40 := by omega
  have hNb : (b2Fn env t3).d + 7 + (decode env.w).m ≤ env.ch.length := by omega
  have hth := thv_length hW t3 hL40 (by omega)
  have hrw := rwv_length hW t3 hL40 hNb
  have hrm := rmv_length hW t3 h hL hN cap hcap bt bt1 hbt hbt1 hLb hNm
  obtain ⟨L, hL29, _⟩ := bT29_eq hW t3 h hL hN cap hcap bt bt1 hbt hbt1 hLb hNm (fun _ => false)
  obtain ⟨L', hs27, hl27, _, _⟩ := shape27 hW t3 h hL hN cap hcap bt bt1 hbt hbt1 hLb hNm
  have l22 := len22 hW t3 h hL hN cap hcap bt bt1 hbt hbt1 hLb hNb
  have p27 : (bT27 env t3).s <+: (bT29 env t3).s := by rw [hL29, List.append_assoc]; exact List.prefix_append _ _
  have p22 : (bT22 env t3).s <+: (bT29 env t3).s := by rw [hs27] at p27; exact (List.prefix_append _ _).trans p27
  have e22 := bT22_eq hW t3 hL40 hNb
  have e21 := bT21_eq hW t3 hL40 hNb
  have e18 := bT18_eq hW t3 hL40 (by omega)
  have e20 := bT20_s hW t3 hL40 hNb
  have e19 := bT19_eq hW t3 hL40 (by omega)
  have e27 := bT27_eq hW t3 h hL hN cap hcap bt bt1 hbt hbt1 hLb hNm
  have e26 := bT26_eq hW t3 h hL hN cap hcap bt bt1 hbt hbt1 hLb hNm
  have l29 : (bT29 env t3).s.length ≤ (b2Fn env t3).s.length + 2 ^ 22 + 2 ^ 38 + 2 ^ 8 + 2 ^ 38 + 1 := by
    rw [hL29, hs27]; simp only [List.length_append, List.length_singleton]; omega
  -- where each read sits
  have p18 : (bT17 env t3).s ++ thv env t3 <+: (bT29 env t3).s := by
    refine List.IsPrefix.trans ?_ p22
    rw [e22, e21, e20, e19, e18]; simp only [List.append_assoc]
    exact (List.prefix_append_right_inj _).2 (List.prefix_append _ _)
  have p21 : (bT20 env t3).s ++ rwv env t3 <+: (bT29 env t3).s := by
    refine List.IsPrefix.trans ?_ p22
    rw [e22, e21]; exact List.prefix_append _ _
  have p22' : (bT21 env t3).s ++ [svv env t3] <+: (bT29 env t3).s := by have := p22; rw [e22] at this; exact this
  have p26 : (bT25 env t3).s ++ rmv env t3 <+: (bT29 env t3).s := by
    refine List.IsPrefix.trans ?_ p27
    rw [e27, e26]; exact List.prefix_append _ _
  have p27' : (bT26 env t3).s ++ [mvv env t3] <+: (bT29 env t3).s := by have := p27; rw [e27] at this; exact this
  have g1 : (bT29 env t3).s.getD (bT21 env t3).s.length zero = svv env t3 := by
    rw [← Nat.add_zero (bT21 env t3).s.length, getD_split _ _ _ p22' 0 (by simp)]; rfl
  have g2 : (bT29 env t3).s.getD (bT26 env t3).s.length zero = mvv env t3 := by
    rw [← Nat.add_zero (bT26 env t3).s.length, getD_split _ _ _ p27' 0 (by simp)]; rfl
  have b21 := p22'.length_le; have b26 := p27'.length_le; have b18 := p18.length_le; have b20 := p21.length_le
  have b25 := p26.length_le
  simp only [List.length_append, List.length_singleton] at b21 b26 b18 b20 b25
  unfold resFn
  dsimp only
  rw [push_def, get_def, len_def, u_ofNat (by omega), g1, push_def, get_def, len_def, u_ofNat (by omega),
    getD_left _ _ _ (by omega), g2, mOf_eq (env := env), mm_eq hW]
  dsimp only
  rw [pushAll_eq (St.mk ((bT29 env t3).s ++ [svv env t3] ++ [mvv env t3]) (bT29 env t3).d (bT29 env t3).ok) _ _
    (fun q => (thv env t3 ++ rwv env t3).getD q zero) ?h1]
  case h1 =>
    intro q hq
    rw [show (6 : UInt64) = UInt64.ofNat 6 from rfl, ← UInt64.ofNat_add, u_ofNat (by omega)] at hq
    simp only [get_def, len_def]
    exact res_read (bT29 env t3).s _ (by simp only [List.append_assoc]; exact List.prefix_append _ _) _ _ _ _ hth
      (fun q hq => by rw [← hth] at hq; exact getD_split _ _ _ p18 q hq)
      (fun q hq => getD_split _ _ _ p21 q hq) (by omega) (by omega) (by omega) q (by omega)
  have h6m : (6 + UInt64.ofNat (decode env.w).m).toNat = 6 + (decode env.w).m := by
    rw [show (6 : UInt64) = UInt64.ofNat 6 from rfl, ← UInt64.ofNat_add, u_ofNat (by omega)]
  have h6mm : (6 + UInt64.ofNat (decode env.w).mm).toNat = 6 + (decode env.w).mm := by
    rw [show (6 : UInt64) = UInt64.ofNat 6 from rfl, ← UInt64.ofNat_add, u_ofNat (by omega)]
  dsimp only
  rw [h6m, show 6 + (decode env.w).m = (thv env t3 ++ rwv env t3).length by simp [hth, hrw], map_getD_range]
  rw [pushAll_eq _ _ _ (fun q => (thv env t3 ++ rmv env t3).getD q zero) ?h2]
  case h2 =>
    intro q hq
    rw [h6mm] at hq
    simp only [get_def, len_def]
    exact res_read (bT29 env t3).s _ (by simp only [List.append_assoc]; exact List.prefix_append _ _) _ _ _ _ hth
      (fun q hq => by rw [← hth] at hq; exact getD_split _ _ _ p18 q hq)
      (fun q hq => getD_split _ _ _ p26 q hq) (by omega) (by omega) (by omega) q (by omega)
  dsimp only
  rw [h6mm, show 6 + (decode env.w).mm = (thv env t3 ++ rmv env t3).length by simp [hth, hrm], map_getD_range]
  simp only [List.append_assoc, List.cons_append, List.nil_append]

end Res

theorem bitPhase_N (seg : Nat → BitVec 64) (gen : F) (basis : Nat → F) (mbit : Nat → Bool) :
    ((decode env.w).bitPhase seg gen basis mbit).N = 7 + (decode env.w).m + (decode env.w).mm := by
  have e1 : ((decode env.w).words seg).m = (decode env.w).m := rfl
  have e2 : ((decode env.w).maskWords mbit).m = (decode env.w).mm := rfl
  simp only [Plan.bitPhase, bitRed, Red.comp_N, Red.step, powRed, scRedC, e1, e2]
  omega

/-- **The compiled bit phase runs `Plan.bitPhase`** of the decoded plan at the model's generator
and basis: from the token the second batch leaves, with both batches' states below `cap`
(`encBT`, what `phase1_runs` and `phase2b_runs` end in), `bT29` accepts exactly when the bit
phase does, and its output claim is `bitOutAt t3 bt bt1`. -/
theorem bit_runs (hW : WordsOk env.w) (seg : Nat → BitVec 64) (mbit : Nat → Bool) (t3 : Tok env) (bt bt1 : BT F)
    (cap : Nat) (hcap : cap ≤ 2 ^ 39)
    (hbt : encBT cap (decode env.w).d0 (decode env.w).n (2 * (decode env.w).G) (decode env.w).D0 (decode env.w).D0 t3 bt)
    (hbt1 : encBT cap (decode env.w).d1 (decode env.w).n (decode env.w).K (decode env.w).D1 (decode env.w).D1 (b2Fn env t3) bt1) :
    RunsAt ((decode env.w).bitPhase seg env.g env.basis mbit) (b2Fn env t3) (bt1, colOutAt env t3 bt) (bT29 env t3)
      (fun _ o => o = bitOutAt env t3 bt bt1) := by
  have h : SS env ≤ t3.s.length := hbt.1
  have hL : t3.s.length < 2 ^ 40 := by have := hbt.2.1; simp only [Nat.sub_self, Nat.zero_mul, Nat.add_zero] at this; omega
  have hLb : (b2Fn env t3).s.length < 2 ^ 39 := by
    have := hbt1.2.1; simp only [Nat.sub_self, Nat.zero_mul, Nat.add_zero] at this; omega
  have hcap' : cap ≤ 2 ^ 40 := by omega
  refine ⟨bT29_mono t3, fun hN => ?_⟩
  rw [bitPhase_N] at hN
  have hNm : (b2Fn env t3).d + 7 + (decode env.w).m + (decode env.w).mm ≤ env.ch.length := by omega
  have hN3 : t3.d + ((decode env.w).kb + (decode env.w).n) ≤ env.ch.length := by
    have := b2_d_ge hW t3 h hL; omega
  have R : RunsAt ((decode env.w).bitPhase seg env.g env.basis mbit) (b2Fn env t3) (bt1, colOutAt env t3 bt) (bT29 env t3)
      (fun _ o => o = bitOutAt env t3 bt bt1) := by
    unfold Plan.bitPhase bitRed
    exact RunsAt.comp (RunsAt.comp (RunsAt.comp (RunsAt.comp (RunsAt.comp (RunsAt.comp
      (pow_runs hW t3 h hL hN3 cap hcap' bt bt1 hbt hbt1 hLb hNm _ _)
      (fun b hb => by subst hb; exact target_runs hW t3 h hL hN3 cap hcap' bt bt1 hbt hbt1 hLb hNm _)
      (fun hok => hok))
      (fun b hb => by subst hb; exact bitSc_runs hW t3 h hL hN3 cap hcap' bt bt1 hbt hbt1 hLb hNm _ _)
      (fun hok => (bitSc_runs hW t3 h hL hN3 cap hcap' bt bt1 hbt hbt1 hLb hNm (fun _ => []) (fun _ => true)).mono hok))
      (fun b hb => by subst hb; exact split_runs hW t3 h hL hN3 cap hcap' bt bt1 hbt hbt1 hLb hNm _)
      (fun hok => (split_runs hW t3 h hL hN3 cap hcap' bt bt1 hbt hbt1 hLb hNm (fun _ => true)).mono hok))
      (fun b hb => by
        subst hb
        exact RunsAt.comp (segSc_runs hW t3 h hL hN3 cap hcap' bt bt1 hbt hbt1 hLb hNm _ _)
          (fun b' hb' => by subst hb'; exact segCheck_runs hW seg t3 h hL hN3 cap hcap' bt bt1 hbt hbt1 hLb hNm _)
          (fun hok => (segCheck_runs hW seg t3 h hL hN3 cap hcap' bt bt1 hbt hbt1 hLb hNm (fun _ => true)).mono hok))
      (fun hok => (segSc_runs hW t3 h hL hN3 cap hcap' bt bt1 hbt hbt1 hLb hNm (fun _ => []) (fun _ => true)).mono
        ((segCheck_runs hW seg t3 h hL hN3 cap hcap' bt bt1 hbt hbt1 hLb hNm (fun _ => true)).mono hok)))
      (fun b hb => by subst hb; exact segOut_runs hW t3 h hL hN3 cap hcap' bt bt1 hbt hbt1 hLb hNm _)
      (fun hok => hok))
      (fun b hb => by
        subst hb
        exact RunsAt.comp (maskSc_runs hW t3 h hL hN3 cap hcap' bt bt1 hbt hbt1 hLb hNm _ _ _)
          (fun b' hb' => by subst hb'; exact maskCheck_runs hW mbit t3 h hL hN3 cap hcap' bt bt1 hbt hbt1 hLb hNm _ rfl _)
          (fun hok => (maskCheck_runs hW mbit t3 h hL hN3 cap hcap' bt bt1 hbt hbt1 hLb hNm _ rfl (fun _ => true)).mono hok))
      (fun hok => (maskSc_runs hW t3 h hL hN3 cap hcap' bt bt1 hbt hbt1 hLb hNm
        (((((bt1, colOutAt env t3 bt), etv env t3), thv env t3), fmv env t3), rwv env t3, svv env t3)
        (fun _ => []) (fun _ => true)).mono
        ((maskCheck_runs hW mbit t3 h hL hN3 cap hcap' bt bt1 hbt hbt1 hLb hNm _ rfl (fun _ => true)).mono hok))
  exact R.run (by rw [bitPhase_N]; omega)

end Dsig.Verifier.IntMulCBitPhaseRun

#assert_std_axioms Dsig.Verifier.IntMulCBitPhaseRun.bit_runs Dsig.Verifier.IntMulCBitPhaseRun.bT29_mono
  Dsig.Verifier.IntMulCBitPhaseRun.b2_d_ge Dsig.Verifier.IntMulCBitPhaseRun.lensH_true
  Dsig.Verifier.IntMulCBitPhaseRun.final_runs Dsig.Verifier.IntMulCBitPhaseRun.resFn_eq
