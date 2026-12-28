-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Tooth
import SolanaLift.Whole.RecordedWeightOps
import SolanaLift.LastProof.OpenSpec

/-!
# The closing batches of the emitted weight (`closingG`)

Using `OpenSpec.closingG_makes`, prove that the precomputed cubes (`cubeL`)
and each batch iteration (`batchL`) emit the exact `Kind.batch` terms matching
`Opening.batchTerm` in `Weight.expected`.
-/

namespace SolanaLift.LastProof.OpeningRun.Weight

open Dsig.LastProof.Ext Dsig.Piop Dsig.Piop.Twist
open SolanaLift.SolanaSquared.Whole (primitiveSteps afterSteps)
open SolanaLift.LastProof.OpenSpec (threesOf cubeL batchL noBatch)
open CommRingOps LawfulCommRing

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

/-! ## Horner equivalence with `UniPoly.evalCoeffs` -/

theorem evalCoeffs_append_singleton (ws : List Ext) (a g : Ext) :
    UniPoly.evalCoeffs (ws ++ [a]) g =
      add (UniPoly.evalCoeffs ws g) (CommRingOps.mul a (ringPow g ws.length)) := by
  induction ws with
  | nil =>
    simp only [List.nil_append, List.length_nil, UniPoly.evalCoeffs, ringPow, mul_one, zero_add, mul_zero, add_zero]
  | cons w ws ih =>
    simp only [List.cons_append, List.length_cons, UniPoly.evalCoeffs, ih, ringPow]
    field_alg

private theorem horner_step_rev (ws : List Ext) (g acc : Ext) :
    (List.range ws.length).reverse.foldl
      (fun m q => CommRingOps.mul (add m (ws.getD q zero)) g) acc =
    add (CommRingOps.mul (UniPoly.evalCoeffs ws g) g) (CommRingOps.mul acc (ringPow g ws.length)) := by
  induction ws generalizing acc with
  | nil =>
    simp only [List.length_nil, List.range_zero, List.reverse_nil, List.foldl_nil,
      UniPoly.evalCoeffs, ringPow, zero_mul, zero_add, mul_one]
  | cons w ws ih =>
    have hrev : (List.range (ws.length + 1)).reverse =
        ((List.range ws.length).reverse.map (· + 1)) ++ [0] := by
      rw [List.range_succ_eq_map, List.reverse_cons]
      simp [List.map_reverse]
    rw [List.length_cons, hrev, List.foldl_append, List.foldl_cons, List.foldl_nil, List.foldl_map]
    have hcongr : (List.range ws.length).reverse.foldl
        (fun m q => CommRingOps.mul (add m ((w :: ws).getD (q + 1) zero)) g) acc =
        (List.range ws.length).reverse.foldl
        (fun m q => CommRingOps.mul (add m (ws.getD q zero)) g) acc := rfl
    rw [hcongr, ih acc]
    simp only [List.getD_cons_zero, UniPoly.evalCoeffs, ringPow]
    field_alg

theorem horner_rev_zero (ws : List Ext) (g : Ext) :
    (List.range ws.length).reverse.foldl
      (fun m q => CommRingOps.mul (add m (ws.getD q zero)) g) zero =
    CommRingOps.mul (UniPoly.evalCoeffs ws g) g := by
  rw [horner_step_rev, zero_mul, add_zero]

/-! ## Cube products (`cubeL`) -/

def cubeVal (xs : List Ext) (idx : Nat) (m : Nat) : Ext :=
  let x0 := xs.getD idx zero
  let x1 := xs.getD (idx + 1) zero
  let x2 := xs.getD (idx + 2) zero
  let p0 := CommRingOps.sub one x0; let q0 := CommRingOps.sub x0 p0
  let p1 := CommRingOps.sub one x1; let q1 := CommRingOps.sub x1 p1
  let p2 := CommRingOps.sub one x2; let q2 := CommRingOps.sub x2 p2
  CommRingOps.mul (CommRingOps.mul (if m % 2 = 1 then q0 else p0) (if m / 2 % 2 = 1 then q1 else p1))
    (if m / 4 % 2 = 1 then q2 else p2)

theorem cubeL_val (E : Env) (I : Bytes) (w : Nat) (p : Plan) (xb N P j : Nat)
    (s : VSt) (xs : List Ext) (hlen : xs.length = p.n) (hj : j < threesOf p)
    (hxb : ∀ i, ∀ hi : i < p.n,
      s.elts (xb + 48 * i) = some (CommRingOps.sub one (xs[i]'(by omega))) ∧
      s.elts (xb + 48 * i + 24) = some (CommRingOps.sub (xs[i]'(by omega)) (CommRingOps.sub one (xs[i]'(by omega)))))
    (hxbN : xb + 48 * p.n ≤ N) (hNP : N + 192 * (j + 1) ≤ P)
    (hw : w + 24 ≤ N) :
    let steps := cubeL p xb N P j
    let s' := afterSteps E I s steps
    let idx := p.n - 3 * (threesOf p - j)
    (∀ m, m < 8 → s'.elts (N + 192 * j + 24 * m) = some (cubeVal xs idx m)) ∧
    KeptOut (N + 192 * j) (P + 96) s s' ∧
    inputs E I w steps s = [] := by
  have ht : 3 * threesOf p ≤ p.n := by unfold threesOf; omega
  let idx := p.n - 3 * (threesOf p - j)
  have hidx : idx + 3 ≤ p.n := by unfold idx; omega
  let x0 := xs[idx]'(by omega)
  let x1 := xs[idx + 1]'(by omega)
  let x2 := xs[idx + 2]'(by omega)
  let p0 := CommRingOps.sub one x0; let q0 := CommRingOps.sub x0 p0
  let p1 := CommRingOps.sub one x1; let q1 := CommRingOps.sub x1 p1
  let p2 := CommRingOps.sub one x2; let q2 := CommRingOps.sub x2 p2
  let at_ := xb + 48 * idx
  have hp0 : s.elts at_ = some p0 := (hxb idx (by omega)).1
  have hq0 : s.elts (at_ + 24) = some q0 := (hxb idx (by omega)).2
  have hp1 : s.elts (at_ + 48) = some p1 := by
    rw [show at_ + 48 = xb + 48 * (idx + 1) by unfold at_; omega]; exact (hxb (idx + 1) (by omega)).1
  have hq1 : s.elts (at_ + 72) = some q1 := by
    rw [show at_ + 72 = xb + 48 * (idx + 1) + 24 by unfold at_; omega]; exact (hxb (idx + 1) (by omega)).2
  have hp2 : s.elts (at_ + 96) = some p2 := by
    rw [show at_ + 96 = xb + 48 * (idx + 2) by unfold at_; omega]; exact (hxb (idx + 2) (by omega)).1
  have hq2 : s.elts (at_ + 120) = some q2 := by
    rw [show at_ + 120 = xb + 48 * (idx + 2) + 24 by unfold at_; omega]; exact (hxb (idx + 2) (by omega)).2
  have hatN : at_ + 144 ≤ N := by unfold at_; omega
  -- Helper: single op step preserves everything outside [lo, hi)
  have stepOp : ∀ (st : VSt) (d a b : Nat) (va vb : Ext),
      st.elts a = some va → st.elts b = some vb →
      (Step.val1 E I (.op .mul d a b) st).elts d = some (CommRingOps.mul va vb) ∧
      KeptOut d (d + 24) st (Step.val1 E I (.op .mul d a b) st) := fun st d a b va vb ha hb => by
    refine ⟨?_, keptOut_put_need st _ d _⟩
    simp only [Step.val1, FOp.val, VSt.put_self, VSt.val_of _ ha, VSt.val_of _ hb]
  -- Unfold the 12 explicit steps of cubeL
  have hsteps : cubeL p xb N P j =
      [.op .mul P at_ (at_ + 48), .op .mul (P + 24) (at_ + 24) (at_ + 48),
       .op .mul (P + 48) at_ (at_ + 72), .op .mul (P + 72) (at_ + 24) (at_ + 72),
       .op .mul (N + 192 * j + 0) P (at_ + 96), .op .mul (N + 192 * j + 96) P (at_ + 120),
       .op .mul (N + 192 * j + 24) (P + 24) (at_ + 96), .op .mul (N + 192 * j + 120) (P + 24) (at_ + 120),
       .op .mul (N + 192 * j + 48) (P + 48) (at_ + 96), .op .mul (N + 192 * j + 144) (P + 48) (at_ + 120),
       .op .mul (N + 192 * j + 72) (P + 72) (at_ + 96), .op .mul (N + 192 * j + 168) (P + 72) (at_ + 120)] := by
    simp [cubeL, at_, idx]
  -- Evaluate the 12 steps directly
  dsimp only
  rw [hsteps]
  have hflat : ∀ d a b, N ≤ d → ClosingFrame.flat 0 w (.op .mul d a b) = true := fun d a b hd =>
    away_flat_op (by omega)
  -- Track the 12 intermediate states
  let s1 := Step.val1 E I (.op .mul P at_ (at_ + 48)) s
  let s2 := Step.val1 E I (.op .mul (P + 24) (at_ + 24) (at_ + 48)) s1
  let s3 := Step.val1 E I (.op .mul (P + 48) at_ (at_ + 72)) s2
  let s4 := Step.val1 E I (.op .mul (P + 72) (at_ + 24) (at_ + 72)) s3
  let s5 := Step.val1 E I (.op .mul (N + 192 * j + 0) P (at_ + 96)) s4
  let s6 := Step.val1 E I (.op .mul (N + 192 * j + 96) P (at_ + 120)) s5
  let s7 := Step.val1 E I (.op .mul (N + 192 * j + 24) (P + 24) (at_ + 96)) s6
  let s8 := Step.val1 E I (.op .mul (N + 192 * j + 120) (P + 24) (at_ + 120)) s7
  let s9 := Step.val1 E I (.op .mul (N + 192 * j + 48) (P + 48) (at_ + 96)) s8
  let s10 := Step.val1 E I (.op .mul (N + 192 * j + 144) (P + 48) (at_ + 120)) s9
  let s11 := Step.val1 E I (.op .mul (N + 192 * j + 72) (P + 72) (at_ + 96)) s10
  let s12 := Step.val1 E I (.op .mul (N + 192 * j + 168) (P + 72) (at_ + 120)) s11
  have hk1 : KeptOut P (P + 24) s s1 := keptOut_put_need s _ P _
  have hk2 : KeptOut (P + 24) (P + 48) s1 s2 := keptOut_put_need s1 _ (P + 24) _
  have hk3 : KeptOut (P + 48) (P + 72) s2 s3 := keptOut_put_need s2 _ (P + 48) _
  have hk4 : KeptOut (P + 72) (P + 96) s3 s4 := keptOut_put_need s3 _ (P + 72) _
  have hk5 : KeptOut (N + 192 * j + 0) (N + 192 * j + 24) s4 s5 := keptOut_put_need s4 _ _ _
  have hk6 : KeptOut (N + 192 * j + 96) (N + 192 * j + 120) s5 s6 := keptOut_put_need s5 _ _ _
  have hk7 : KeptOut (N + 192 * j + 24) (N + 192 * j + 48) s6 s7 := keptOut_put_need s6 _ _ _
  have hk8 : KeptOut (N + 192 * j + 120) (N + 192 * j + 144) s7 s8 := keptOut_put_need s7 _ _ _
  have hk9 : KeptOut (N + 192 * j + 48) (N + 192 * j + 72) s8 s9 := keptOut_put_need s8 _ _ _
  have hk10 : KeptOut (N + 192 * j + 144) (N + 192 * j + 168) s9 s10 := keptOut_put_need s9 _ _ _
  have hk11 : KeptOut (N + 192 * j + 72) (N + 192 * j + 96) s10 s11 := keptOut_put_need s10 _ _ _
  have hk12 : KeptOut (N + 192 * j + 168) (N + 192 * j + 192) s11 s12 := keptOut_put_need s11 _ _ _
  have hk_pairs : KeptOut P (P + 96) s s4 :=
    keptOut_trans (keptOut_mono (Nat.le_refl _) (by omega) hk1)
      (keptOut_trans (keptOut_mono (by omega) (by omega) hk2)
        (keptOut_trans (keptOut_mono (by omega) (by omega) hk3)
          (keptOut_mono (by omega) (Nat.le_refl _) hk4)))
  have hk_cubes : KeptOut (N + 192 * j) (N + 192 * j + 192) s4 s12 :=
    keptOut_trans (keptOut_mono (by omega) (by omega) hk5)
      (keptOut_trans (keptOut_mono (by omega) (by omega) hk6)
        (keptOut_trans (keptOut_mono (by omega) (by omega) hk7)
          (keptOut_trans (keptOut_mono (by omega) (by omega) hk8)
            (keptOut_trans (keptOut_mono (by omega) (by omega) hk9)
              (keptOut_trans (keptOut_mono (by omega) (by omega) hk10)
                (keptOut_trans (keptOut_mono (by omega) (by omega) hk11)
                  (keptOut_mono (by omega) (Nat.le_refl _) hk12)))))))
  -- Pair values in s4
  have vp0 : s1.elts P = some (CommRingOps.mul p0 p1) := (stepOp s P at_ (at_ + 48) p0 p1 hp0 hp1).1
  have vp1 : s2.elts (P + 24) = some (CommRingOps.mul q0 p1) :=
    (stepOp s1 (P + 24) (at_ + 24) (at_ + 48) q0 p1 ((hk1.1 _ (by omega)).trans hq0) ((hk1.1 _ (by omega)).trans hp1)).1
  have vp2 : s3.elts (P + 48) = some (CommRingOps.mul p0 q1) :=
    (stepOp s2 (P + 48) at_ (at_ + 72) p0 q1
      ((hk2.1 _ (by omega)).trans ((hk1.1 _ (by omega)).trans hp0))
      ((hk2.1 _ (by omega)).trans ((hk1.1 _ (by omega)).trans hq1))).1
  have vp3 : s4.elts (P + 72) = some (CommRingOps.mul q0 q1) :=
    (stepOp s3 (P + 72) (at_ + 24) (at_ + 72) q0 q1
      ((hk3.1 _ (by omega)).trans ((hk2.1 _ (by omega)).trans ((hk1.1 _ (by omega)).trans hq0)))
      ((hk3.1 _ (by omega)).trans ((hk2.1 _ (by omega)).trans ((hk1.1 _ (by omega)).trans hq1)))).1
  have s4P0 : s4.elts P = some (CommRingOps.mul p0 p1) := (hk4.1 _ (by omega)).trans ((hk3.1 _ (by omega)).trans ((hk2.1 _ (by omega)).trans vp0))
  have s4P1 : s4.elts (P + 24) = some (CommRingOps.mul q0 p1) := (hk4.1 _ (by omega)).trans ((hk3.1 _ (by omega)).trans vp1)
  have s4P2 : s4.elts (P + 48) = some (CommRingOps.mul p0 q1) := (hk4.1 _ (by omega)).trans vp2
  have s4p2 : s4.elts (at_ + 96) = some p2 := (hk_pairs.1 _ (by omega)).trans hp2
  have s4q2 : s4.elts (at_ + 120) = some q2 := (hk_pairs.1 _ (by omega)).trans hq2
  -- Cube values in s5..s12
  have vc0 : s5.elts (N + 192 * j + 0) = some (CommRingOps.mul (CommRingOps.mul p0 p1) p2) :=
    (stepOp s4 _ P (at_ + 96) _ p2 s4P0 s4p2).1
  have vc4 : s6.elts (N + 192 * j + 96) = some (CommRingOps.mul (CommRingOps.mul p0 p1) q2) :=
    (stepOp s5 _ P (at_ + 120) _ q2 ((hk5.1 _ (by omega)).trans s4P0) ((hk5.1 _ (by omega)).trans s4q2)).1
  have vc1 : s7.elts (N + 192 * j + 24) = some (CommRingOps.mul (CommRingOps.mul q0 p1) p2) :=
    (stepOp s6 _ (P + 24) (at_ + 96) _ p2
      ((hk6.1 _ (by omega)).trans ((hk5.1 _ (by omega)).trans s4P1))
      ((hk6.1 _ (by omega)).trans ((hk5.1 _ (by omega)).trans s4p2))).1
  have vc5 : s8.elts (N + 192 * j + 120) = some (CommRingOps.mul (CommRingOps.mul q0 p1) q2) :=
    (stepOp s7 _ (P + 24) (at_ + 120) _ q2
      ((hk7.1 _ (by omega)).trans ((hk6.1 _ (by omega)).trans ((hk5.1 _ (by omega)).trans s4P1)))
      ((hk7.1 _ (by omega)).trans ((hk6.1 _ (by omega)).trans ((hk5.1 _ (by omega)).trans s4q2)))).1
  have vc2 : s9.elts (N + 192 * j + 48) = some (CommRingOps.mul (CommRingOps.mul p0 q1) p2) :=
    (stepOp s8 _ (P + 48) (at_ + 96) _ p2
      ((hk8.1 _ (by omega)).trans ((hk7.1 _ (by omega)).trans ((hk6.1 _ (by omega)).trans ((hk5.1 _ (by omega)).trans s4P2))))
      ((hk8.1 _ (by omega)).trans ((hk7.1 _ (by omega)).trans ((hk6.1 _ (by omega)).trans ((hk5.1 _ (by omega)).trans s4p2))))).1
  have vc6 : s10.elts (N + 192 * j + 144) = some (CommRingOps.mul (CommRingOps.mul p0 q1) q2) :=
    (stepOp s9 _ (P + 48) (at_ + 120) _ q2
      ((hk9.1 _ (by omega)).trans ((hk8.1 _ (by omega)).trans ((hk7.1 _ (by omega)).trans ((hk6.1 _ (by omega)).trans ((hk5.1 _ (by omega)).trans s4P2)))))
      ((hk9.1 _ (by omega)).trans ((hk8.1 _ (by omega)).trans ((hk7.1 _ (by omega)).trans ((hk6.1 _ (by omega)).trans ((hk5.1 _ (by omega)).trans s4q2)))))).1
  have vc3 : s11.elts (N + 192 * j + 72) = some (CommRingOps.mul (CommRingOps.mul q0 q1) p2) :=
    (stepOp s10 _ (P + 72) (at_ + 96) _ p2
      ((hk10.1 _ (by omega)).trans ((hk9.1 _ (by omega)).trans ((hk8.1 _ (by omega)).trans ((hk7.1 _ (by omega)).trans ((hk6.1 _ (by omega)).trans ((hk5.1 _ (by omega)).trans vp3))))))
      ((hk10.1 _ (by omega)).trans ((hk9.1 _ (by omega)).trans ((hk8.1 _ (by omega)).trans ((hk7.1 _ (by omega)).trans ((hk6.1 _ (by omega)).trans ((hk5.1 _ (by omega)).trans s4p2))))))).1
  have vc7 : s12.elts (N + 192 * j + 168) = some (CommRingOps.mul (CommRingOps.mul q0 q1) q2) :=
    (stepOp s11 _ (P + 72) (at_ + 120) _ q2
      ((hk11.1 _ (by omega)).trans ((hk10.1 _ (by omega)).trans ((hk9.1 _ (by omega)).trans ((hk8.1 _ (by omega)).trans ((hk7.1 _ (by omega)).trans ((hk6.1 _ (by omega)).trans ((hk5.1 _ (by omega)).trans vp3)))))))
      ((hk11.1 _ (by omega)).trans ((hk10.1 _ (by omega)).trans ((hk9.1 _ (by omega)).trans ((hk8.1 _ (by omega)).trans ((hk7.1 _ (by omega)).trans ((hk6.1 _ (by omega)).trans ((hk5.1 _ (by omega)).trans s4q2)))))))).1
  have hget0 : xs.getD idx zero = x0 := by simp [x0, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : idx < xs.length)]
  have hget1 : xs.getD (idx + 1) zero = x1 := by simp [x1, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : idx + 1 < xs.length)]
  have hget2 : xs.getD (idx + 2) zero = x2 := by simp [x2, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : idx + 2 < xs.length)]
  refine ⟨?_, ?_, ?_⟩
  · intro m hm
    change s12.elts (N + 192 * j + 24 * m) = some (cubeVal xs idx m)
    unfold cubeVal
    rw [hget0, hget1, hget2]
    rcases (show m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (hk12.1 _ (by omega)).trans ((hk11.1 _ (by omega)).trans ((hk10.1 _ (by omega)).trans
        ((hk9.1 _ (by omega)).trans ((hk8.1 _ (by omega)).trans ((hk7.1 _ (by omega)).trans
        ((hk6.1 _ (by omega)).trans vc0))))))
    · exact (hk12.1 _ (by omega)).trans ((hk11.1 _ (by omega)).trans ((hk10.1 _ (by omega)).trans
        ((hk9.1 _ (by omega)).trans ((hk8.1 _ (by omega)).trans vc1))))
    · exact (hk12.1 _ (by omega)).trans ((hk11.1 _ (by omega)).trans ((hk10.1 _ (by omega)).trans vc2))
    · exact (hk12.1 _ (by omega)).trans vc3
    · exact (hk12.1 _ (by omega)).trans ((hk11.1 _ (by omega)).trans ((hk10.1 _ (by omega)).trans
        ((hk9.1 _ (by omega)).trans ((hk8.1 _ (by omega)).trans ((hk7.1 _ (by omega)).trans vc4)))))
    · exact (hk12.1 _ (by omega)).trans ((hk11.1 _ (by omega)).trans ((hk10.1 _ (by omega)).trans
        ((hk9.1 _ (by omega)).trans vc5)))
    · exact (hk12.1 _ (by omega)).trans ((hk11.1 _ (by omega)).trans vc6)
    · exact vc7
  · exact keptOut_trans (keptOut_mono (by omega) (Nat.le_refl _) hk_pairs)
      (keptOut_mono (Nat.le_refl _) (by omega) hk_cubes)
  · simp only [inputs, hflat P _ _ (by omega), hflat (P + 24) _ _ (by omega), hflat (P + 48) _ _ (by omega),
      hflat (P + 72) _ _ (by omega), hflat (N + 192 * j + 0) _ _ (by omega), hflat (N + 192 * j + 96) _ _ (by omega),
      hflat (N + 192 * j + 24) _ _ (by omega), hflat (N + 192 * j + 120) _ _ (by omega),
      hflat (N + 192 * j + 48) _ _ (by omega), hflat (N + 192 * j + 144) _ _ (by omega),
      hflat (N + 192 * j + 72) _ _ (by omega), hflat (N + 192 * j + 168) _ _ (by omega), ↓reduceIte]

/-! ## Single batch (`batchL`) -/

theorem batchL_val (E : Env) (I : Bytes) (w : Nat) (p : Plan) (naughtA oneA xb N M : Nat)
    (bt : Batch) (s : VSt) (xs : List Ext) (g ood : Ext) (pts : List Nat)
    (hlen : xs.length = p.n) (hends : E.ends = N + 192 * threesOf p)
    (hstart : p.bound 1 ≤ bt.start) (hstart_le : bt.start ≤ p.n)
    (hpts_len : pts.length = bt.count)
    (hnaught : s.elts naughtA = some zero) (hone : s.elts oneA = some one)
    (hg : s.elts bt.g = some g) (hood : s.elts bt.ood = some ood)
    (hpts : ∀ q, ∀ hq : q < bt.count, s.wds (bt.points + 8 * q) = some (pts[q]'(by omega)))
    (hxb : ∀ i, ∀ hi : i < p.n,
      s.elts (xb + 48 * i) = some (CommRingOps.sub one (xs[i]'(by omega))) ∧
      s.elts (xb + 48 * i + 24) = some (CommRingOps.sub (xs[i]'(by omega)) (CommRingOps.sub one (xs[i]'(by omega)))))
    (hcubes : ∀ j, j < threesOf p → ∀ m, m < 8 →
      s.elts (N + 192 * j + 24 * m) = some (cubeVal xs (p.n - 3 * (threesOf p - j)) m))
    (h2 : oneA + 24 ≤ M) (h3 : bt.g + 24 ≤ M) (h4 : bt.ood + 24 ≤ M)
    (h5 : bt.points + 8 * bt.count ≤ M) (h6 : xb + 48 * p.n ≤ M)
    (h7 : N + 192 * threesOf p ≤ M) (hw : w + 24 ≤ M) :
    let steps := batchL p naughtA oneA xb w N bt M
    let s' := afterSteps E I s steps
    let tail_xs := xs.drop bt.start
    let ws := pts.map fun y => Opening.eqPow (natToRing y) tail_xs
    (∀ z, (z + 24 ≤ w ∨ w + 24 ≤ z) → (z + 24 ≤ M ∨ M + 144 ≤ z) → s'.elts z = s.elts z) ∧
    (∀ z, (z + 8 ≤ w ∨ w + 24 ≤ z) → (z + 8 ≤ M ∨ M + 144 ≤ z) → s'.wds z = s.wds z) ∧
    inputs E I w steps s = [(.batch, Opening.batchTerm g ws (Opening.eqPow ood tail_xs))] := by
  let rem := (p.n - bt.start) % 3
  let nb := (p.n - bt.start) / 3
  let tail_xs := xs.drop bt.start
  have hnb_le : nb ≤ threesOf p := by unfold nb threesOf; omega
  have hlen_tail : tail_xs.length = rem + 3 * nb := by
    simp only [tail_xs, List.length_drop, hlen, rem, nb]; omega
  let cbase := N + 192 * (threesOf p - nb)
  have hc_nb : (E.ends - cbase) / 192 = nb := by
    rw [hends]; unfold cbase; omega
  -- Evaluate the first copy: M := 0
  let s0 := Step.val1 E I (.copy M naughtA) s
  have hs0M : s0.elts M = some zero := by simp [s0, Step.val1, VSt.put_self, VSt.val_of _ hnaught]
  have hk0 : KeptOut M (M + 48) s s0 := keptOut_mono (Nat.le_refl _) (by omega) (keptOut_put_need s _ M _)
  -- Evaluate the Horner loop over (List.range bt.count).reverse
  let ws := pts.map fun y => Opening.eqPow (natToRing y) tail_xs
  have hws_len : ws.length = bt.count := by simp [ws, hpts_len]
  let body (q : Nat) : List Step :=
    [.eqPowers (M + 24) (bt.points + 8 * q) rem (xb + 48 * bt.start) cbase,
     .op .add M M (M + 24), .op .mul M M bt.g]
  have hloop : ∀ (qs : List Nat) (st : VSt) (acc : Ext),
      (∀ q ∈ qs, q < bt.count) →
      st.elts M = some acc → KeptOut M (M + 48) s st →
      let st' := afterSteps E I st (qs.flatMap body)
      st'.elts M = some (qs.foldl (fun m q => CommRingOps.mul (add m (ws.getD q zero)) g) acc) ∧
      KeptOut M (M + 48) s st' ∧
      inputs E I w (qs.flatMap body) st = [] := by
    intro qs
    induction qs with
    | nil =>
      intro st acc _ hM hK
      exact ⟨hM, hK, rfl⟩
    | cons q qs ih =>
      intro st acc hqs hM hK
      have hq : q < bt.count := hqs q List.mem_cons_self
      -- Step 1: eqPowers at M + 24
      let st1 := Step.val1 E I (.eqPowers (M + 24) (bt.points + 8 * q) rem (xb + 48 * bt.start) cbase) st
      have hk1 : KeptOut (M + 24) (M + 48) st st1 := keptOut_put_need st _ (M + 24) _
      have hwq : st.wds (bt.points + 8 * q) = some (pts[q]'(by omega)) :=
        (hK.2 _ (by omega)).trans (hpts q hq)
      have heqpow : st1.elts (M + 24) = some (ws.getD q zero) := by
        change ((st.need _).put (M + 24) (eqPowVal ((st.wds (bt.points + 8 * q)).getD 0)
          (fun j => st.val (xb + 48 * bt.start + 48 * j))
          (fun j => st.val (xb + 48 * bt.start + 48 * j + 24))
          (fun j m => st.val (cbase + 192 * j + 24 * m)) rem ((E.ends - cbase) / 192))).elts (M + 24) = _
        rw [VSt.put_self, hwq, Option.getD_some, hc_nb]
        congr 1
        have hws_q : ws.getD q zero = Opening.eqPow (natToRing (pts[q]'(by omega))) tail_xs := by
          simp [ws, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : q < pts.length)]
        rw [hws_q]
        refine eqPowVal_eq_eqPow (pts[q]'(by omega)) tail_xs _ _ _ rem nb hlen_tail ?_ ?_ ?_
        · intro i hi
          have h1' := (hK.1 _ (by omega)).trans (hxb (bt.start + i) (by omega)).1
          rw [show xb + 48 * bt.start + 48 * i = xb + 48 * (bt.start + i) by omega, VSt.val_of _ h1']
          simp [tail_xs]
        · intro i hi
          have h2' := (hK.1 _ (by omega)).trans (hxb (bt.start + i) (by omega)).2
          rw [show xb + 48 * bt.start + 48 * i + 24 = xb + 48 * (bt.start + i) + 24 by omega, VSt.val_of _ h2']
          simp [tail_xs]
        · intro j hj m hm
          have hc' := (hK.1 _ (by omega)).trans (hcubes (threesOf p - nb + j) (by omega) m hm)
          rw [show cbase + 192 * j + 24 * m = N + 192 * (threesOf p - nb + j) + 24 * m by unfold cbase; omega,
              VSt.val_of _ hc']
          have hidx_eq : p.n - 3 * (threesOf p - (threesOf p - nb + j)) = bt.start + (rem + 3 * j) := by
            unfold rem nb; omega
          have hi1 : bt.start + (rem + 3 * j) + 1 = bt.start + (rem + 3 * j + 1) := by omega
          have hi2 : bt.start + (rem + 3 * j) + 2 = bt.start + (rem + 3 * j + 2) := by omega
          unfold cubeVal
          rw [hidx_eq]
          simp only [tail_xs, List.getD_eq_getElem?_getD, List.getElem_drop, hi1, hi2,
            List.getElem?_eq_getElem (by omega : bt.start + (rem + 3 * j) < xs.length),
            List.getElem?_eq_getElem (by omega : bt.start + (rem + 3 * j + 1) < xs.length),
            List.getElem?_eq_getElem (by omega : bt.start + (rem + 3 * j + 2) < xs.length),
            Option.getD_some]
      -- Step 2: add M M (M + 24)
      let st2 := Step.val1 E I (.op .add M M (M + 24)) st1
      have hst2M : st2.elts M = some (add acc (ws.getD q zero)) := by
        have hM1 : st1.elts M = some acc := (hk1.1 _ (by omega)).trans hM
        simp [st2, Step.val1, FOp.val, VSt.put_self, VSt.val_of _ hM1, VSt.val_of _ heqpow]
      have hk2 : KeptOut M (M + 24) st1 st2 := keptOut_put_need st1 _ M _
      -- Step 3: mul M M bt.g
      let st3 := Step.val1 E I (.op .mul M M bt.g) st2
      have hK2 : KeptOut M (M + 48) s st2 :=
        keptOut_trans hK (keptOut_trans (keptOut_mono (by omega) (Nat.le_refl _) hk1)
          (keptOut_mono (Nat.le_refl _) (by omega) hk2))
      have hst3M : st3.elts M = some (CommRingOps.mul (add acc (ws.getD q zero)) g) := by
        have hg2 : st2.elts bt.g = some g := (hK2.1 _ (by omega)).trans hg
        simp [st3, Step.val1, FOp.val, VSt.put_self, VSt.val_of _ hst2M, VSt.val_of _ hg2]
      have hk3 : KeptOut M (M + 24) st2 st3 := keptOut_put_need st2 _ M _
      have hK3 : KeptOut M (M + 48) s st3 := keptOut_trans hK2 (keptOut_mono (Nat.le_refl _) (by omega) hk3)
      have hrest := ih st3 (CommRingOps.mul (add acc (ws.getD q zero)) g)
        (fun q' hq' => hqs q' (List.mem_cons_of_mem _ hq')) hst3M hK3
      rw [List.flatMap_cons, afterSteps_append, inputs_append']
      have hb_eval : afterSteps E I st (body q) = st3 := rfl
      have hb_inp : inputs E I w (body q) st = [] := by
        have hf1 : ClosingFrame.flat 0 w (.eqPowers (M + 24) (bt.points + 8 * q) rem (xb + 48 * bt.start) cbase) = true :=
          away_flat_eqPowers (by omega)
        have hf2 : ClosingFrame.flat 0 w (.op .add M M (M + 24)) = true := away_flat_op (by omega)
        have hf3 : ClosingFrame.flat 0 w (.op .mul M M bt.g) = true := away_flat_op (by omega)
        simp only [body, inputs, hf1, hf2, hf3, ↓reduceIte]
      rw [hb_eval, hb_inp, List.nil_append, List.foldl_cons]
      exact hrest
  -- Apply hloop to (List.range bt.count).reverse
  have hrev := hloop (List.range bt.count).reverse s0 zero
    (fun q hq => List.mem_range.mp (List.mem_reverse.mp hq)) hs0M hk0
  let s1 := afterSteps E I s0 ((List.range bt.count).reverse.flatMap body)
  have hs1M : s1.elts M = some (CommRingOps.mul (UniPoly.evalCoeffs ws g) g) := by
    have h := hrev.1
    change s1.elts M = _
    rw [h, ← hws_len, horner_rev_zero]
  have hk1 : KeptOut M (M + 48) s s1 := hrev.2.1
  -- Evaluate eqPowersExtL oneA bt.ood (xb + 48 * bt.start) (p.n - bt.start) (M + 48)
  have hm_ext := OpenSpec.makes_eqPowersExt false (M + 48) oneA bt.ood (xb + 48 * bt.start) (p.n - bt.start)
    (fun i hi => by omega)
  let b0 : Build := { next := M + 48, marks := false, top := M + 48 }
  have hrun_ext := step_eqPowersExt E I w oneA bt.ood (xb + 48 * bt.start) (p.n - bt.start)
    (b := b0) (s := s1) (z := ood) (xs := tail_xs) (by dsimp [b0]; omega)
    ((hk1.1 _ (by omega)).trans hone) ((hk1.1 _ (by omega)).trans hood)
    (by dsimp [b0]; omega) (by dsimp [b0]; omega)
    (by simp [tail_xs, hlen])
    (fun i hi => by
      have h1' := (hk1.1 _ (by omega)).trans (hxb (bt.start + i) (by omega)).1
      have h2' := (hk1.1 _ (by omega)).trans (hxb (bt.start + i) (by omega)).2
      rw [show xb + 48 * bt.start + 48 * i = xb + 48 * (bt.start + i) by omega]
      exact ⟨by simpa [tail_xs] using h1', by simpa [tail_xs] using h2'⟩)
    (fun i hi => by dsimp [b0]; omega)
  have hmk := (hm_ext b0 rfl rfl (Nat.le_refl _)).2
  unfold wpG at hrun_ext
  obtain ⟨text, hstext, hret_ext, _, _, hvext, hkext, hiext⟩ := hrun_ext
  have htext_eq : text = OpenSpec.eqPowersExtL oneA bt.ood (xb + 48 * bt.start) (p.n - bt.start) (M + 48) := by
    have hs1 := hmk.steps
    rw [hstext] at hs1
    exact List.append_cancel_left hs1
  have hprim_ext : primitiveSteps text = text := by
    rw [htext_eq]
    have haux : ∀ l : List Step, l.all (fun st => !st.isPart) = true → primitiveSteps l = l := by
      intro l hl
      induction l with
      | nil => rfl
      | cons st l ihl =>
        simp only [List.all_cons, Bool.and_eq_true, Bool.not_eq_true'] at hl
        have ht := ihl hl.2
        cases st with
        | part _ _ => simp [Step.isPart] at hl
        | _ => unfold primitiveSteps at ht ⊢; simp [ht]
    apply haux
    simp [OpenSpec.eqPowersExtL, List.all_flatMap, Step.isPart]
  rw [hprim_ext, htext_eq, hret_ext] at hvext
  rw [hprim_ext, htext_eq] at hkext hiext
  dsimp only [b0] at hvext hkext
  let s2 := afterSteps E I s1 (OpenSpec.eqPowersExtL oneA bt.ood (xb + 48 * bt.start) (p.n - bt.start) (M + 48))
  have hvext2 : s2.elts (M + 48) = some (Opening.eqPow ood tail_xs) := hvext
  have hk2 : KeptOut M (M + 144) s s2 :=
    keptOut_trans (keptOut_mono (Nat.le_refl _) (by omega) hk1)
      (keptOut_mono (by omega) (by omega) hkext)
  -- Final 3 steps: add M M (M+48), mul M M bt.g, add w w M
  let s3 := Step.val1 E I (.op .add M M (M + 48)) s2
  have hs3M : s3.elts M = some (add (CommRingOps.mul (UniPoly.evalCoeffs ws g) g) (Opening.eqPow ood tail_xs)) := by
    have hM2 : s2.elts M = some (CommRingOps.mul (UniPoly.evalCoeffs ws g) g) :=
      (hkext.1 _ (by omega)).trans hs1M
    simp [s3, Step.val1, FOp.val, VSt.put_self, VSt.val_of _ hM2, VSt.val_of _ hvext2]
  have hk3 : KeptOut M (M + 24) s2 s3 := keptOut_put_need s2 _ M _
  let s4 := Step.val1 E I (.op .mul M M bt.g) s3
  have hs4M : s4.elts M = some (Opening.batchTerm g ws (Opening.eqPow ood tail_xs)) := by
    have hg3 : s3.elts bt.g = some g := (hk3.1 _ (by omega)).trans ((hk2.1 _ (by omega)).trans hg)
    simp [s4, Opening.batchTerm, Step.val1, FOp.val, VSt.put_self, VSt.val_of _ hs3M, VSt.val_of _ hg3]
  have hk4 : KeptOut M (M + 24) s3 s4 := keptOut_put_need s3 _ M _
  let s5 := Step.val1 E I (.op .add w w M) s4
  have hk5 : KeptOut w (w + 24) s4 s5 := keptOut_put_need s4 _ w _
  -- Combine all pieces of batchL
  have hbatch_split : batchL p naughtA oneA xb w N bt M =
      [.copy M naughtA] ++ (List.range bt.count).reverse.flatMap body ++
        OpenSpec.eqPowersExtL oneA bt.ood (xb + 48 * bt.start) (p.n - bt.start) (M + 48) ++
        [.op .add M M (M + 48), .op .mul M M bt.g, .op .add w w M] := by
    simp [batchL, body, rem, nb, cbase, List.cons_append, List.append_assoc]
  dsimp only
  rw [hbatch_split]
  refine ⟨?_, ?_, ?_⟩
  · simp only [afterSteps_append]
    intro z hzw hzm
    change s5.elts z = s.elts z
    exact (hk5.1 z hzw).trans ((hk4.1 z (by omega)).trans ((hk3.1 z (by omega)).trans (hk2.1 z hzm)))
  · simp only [afterSteps_append]
    intro z hzw hzm
    change s5.wds z = s.wds z
    exact (hk5.2 z hzw).trans ((hk4.2 z (by omega)).trans ((hk3.2 z (by omega)).trans (hk2.2 z hzm)))
  · simp only [inputs_append', afterSteps_append]
    change inputs E I w [.copy M naughtA] s ++
      inputs E I w ((List.range bt.count).reverse.flatMap body) s0 ++
      inputs E I w (OpenSpec.eqPowersExtL oneA bt.ood (xb + 48 * bt.start) (p.n - bt.start) (M + 48)) s1 ++
      inputs E I w [.op .add M M (M + 48), .op .mul M M bt.g, .op .add w w M] s2 = _
    rw [inputs_flat_single E I w _ s (away_flat_copy (by omega)), hrev.2.2, hiext]
    simp only [List.nil_append]
    have hf_add : ClosingFrame.flat 0 w (.op .add M M (M + 48)) = true := away_flat_op (by omega)
    have hf_mul : ClosingFrame.flat 0 w (.op .mul M M bt.g) = true := away_flat_op (by omega)
    simp only [inputs, hf_add, hf_mul, ↓reduceIte]
    change inputs E I w [.op .add w w M] s4 = _
    rw [inputs_add_w, VSt.val_of _ hs4M]

/-- The first instruction still reads the zero source, even though its
address need not be below the scratch space for the value calculation. -/
#tooth tooth_batch_source : ∀ (p : Plan) (a b oneA xb w N M : Nat) (bt : Batch),
    a ≠ b → batchL p a oneA xb w N bt M ≠ batchL p b oneA xb w N bt M := by
  intro p a b oneA xb w N M bt ne eq
  have hit : some (Step.copy M a) = some (Step.copy M b) :=
    congrArg List.head? eq
  exact ne (Step.copy.inj (Option.some.inj hit)).2

end SolanaLift.LastProof.OpeningRun.Weight

#assert_std_axioms SolanaLift.LastProof.OpeningRun.Weight.tooth_batch_source
  SolanaLift.LastProof.OpeningRun.Weight.horner_rev_zero
  SolanaLift.LastProof.OpeningRun.Weight.cubeL_val
  SolanaLift.LastProof.OpeningRun.Weight.batchL_val
